//! A one-shot Lean job. The caller owns proof statements, evidence policy, and result formatting.
use std::{
    ffi::{OsStr, OsString},
    fs::File,
    io::{self, Read, Seek},
    path::Path,
    process::{Child, Command, ExitStatus, Stdio},
    time::{Duration, Instant},
};

pub fn workspace(prefix: &str, parent: Option<&Path>) -> io::Result<tempfile::TempDir> {
    let mut builder = tempfile::Builder::new();
    builder.prefix(prefix);
    match parent {
        Some(parent) => builder.tempdir_in(parent),
        None => builder.tempdir(),
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct Limits<'a> {
    pub wall_secs: Option<u64>,
    /// A cgroup memory cap on Linux when the user manager is available. The fallback
    /// passes the corresponding Lean allocation limit to the elaboration process.
    pub memory: Option<&'a str>,
    /// The scope deadline can differ from the outer wall deadline.
    pub scope_secs: Option<u64>,
    pub scope_name: Option<&'a str>,
    pub peak_memory: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Completion {
    Success,
    SpawnFailure,
    Timeout,
    MemoryLimit,
    Stopped,
    Failed,
}

pub struct Run {
    pub completion: Completion,
    pub rc: i32,
    pub out: String,
    pub secs: f64,
    pub scope: Option<String>,
    pub peak_kb: Option<u64>,
    stdout_len: usize,
}

impl Run {
    pub fn success(&self) -> bool {
        self.completion == Completion::Success
    }

    pub fn stdout(&self) -> &str {
        &self.out[..self.stdout_len]
    }

    pub fn diagnostic(&self) -> &str {
        self.out
            .lines()
            .find(|line| line.contains("error"))
            .filter(|line| !line.is_empty())
            .unwrap_or_else(|| self.out.trim())
    }
}

/// Lean already built: `lake env lean`. With build: `lake lean` builds the imports first.
#[derive(Clone, Copy)]
pub enum Mode {
    Env,
    /// Use a larger finite elaboration budget, without changing the input module.
    EnvHeartbeats(u32),
    Build,
}

pub fn run(dir: &Path, file: &Path, mode: Mode, limits: Limits<'_>) -> Run {
    run_with_tools(
        dir,
        file,
        mode,
        limits,
        "lake".as_ref(),
        "systemd-run".as_ref(),
    )
}

fn run_with_tools(
    dir: &Path,
    file: &Path,
    mode: Mode,
    limits: Limits<'_>,
    lake: &OsStr,
    systemd: &OsStr,
) -> Run {
    let started = Instant::now();
    // The caller can supply a relative filename, but Lake runs in the project directory.
    let file = match std::path::absolute(file) {
        Ok(file) => file,
        Err(error) => return failure(started, error.to_string()),
    };
    let invoke = |scope: Option<&str>, lean_memory: Option<u64>, timeout| {
        let mut args = Vec::<OsString>::new();
        if limits.peak_memory && cfg!(target_os = "linux") && Path::new("/usr/bin/time").is_file() {
            args.extend(["/usr/bin/time", "-f", "PEAK %M"].map(OsString::from));
        }
        args.push(lake.to_owned());
        if !matches!(mode, Mode::Build) {
            args.push("env".into());
        }
        args.push("lean".into());
        if let Mode::EnvHeartbeats(n) = mode {
            args.push(format!("-DmaxHeartbeats={n}").into());
        }
        args.push(file.as_os_str().to_owned());
        if let Some(mb) = lean_memory {
            if matches!(mode, Mode::Build) {
                args.push("--".into());
            }
            args.push(format!("-M{mb}").into());
        }
        if let (Some(scope), Some(memory)) = (scope, limits.memory) {
            let mut cmd = Command::new(systemd);
            cmd.args([
                "--user",
                "--scope",
                "--quiet",
                "-p",
                "MemorySwapMax=0",
                "-p",
            ])
            .arg(format!("MemoryMax={memory}"))
            .arg(format!("--unit={scope}"));
            if let Some(secs) = limits.scope_secs {
                cmd.arg("-p").arg(format!("RuntimeMaxSec={secs}"));
            }
            if let Some(path) = std::env::var_os("PATH") {
                let mut env = OsString::from("--setenv=PATH=");
                env.push(path);
                cmd.arg(env);
            }
            cmd.arg("--").args(args);
            execute(cmd, dir, started, timeout, Some(scope))
        } else {
            let mut cmd = Command::new(&args[0]);
            cmd.args(&args[1..]);
            execute(cmd, dir, started, timeout, None)
        }
    };
    if let Some(memory) = limits.memory {
        if cfg!(target_os = "linux") {
            use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
            static NEXT_SCOPE: AtomicU64 = AtomicU64::new(0);
            let name = format!(
                "{}-{}-{}",
                limits.scope_name.unwrap_or("nocompiler-lean"),
                std::process::id(),
                NEXT_SCOPE.fetch_add(1, Relaxed)
            );
            let timeout = limits.wall_secs.into_iter().chain(limits.scope_secs).min();
            match invoke(Some(&name), None, timeout) {
                Ok(job)
                    if job.rc != 0 && job.stdout().is_empty() && scope_unavailable(&job.out) => {}
                Err(e)
                    if matches!(
                        e.kind(),
                        io::ErrorKind::NotFound | io::ErrorKind::PermissionDenied
                    ) => {}
                result => return finish(result, started),
            }
        }
        let Some(mb) = memory_mib(memory) else {
            return failure(
                started,
                format!("cannot apply Lean memory limit {memory} without a systemd scope"),
            );
        };
        let timeout = limits.wall_secs.into_iter().chain(limits.scope_secs).min();
        return finish(invoke(None, Some(mb), timeout), started);
    }
    finish(invoke(None, None, limits.wall_secs), started)
}

fn scope_unavailable(out: &str) -> bool {
    let text = out.trim_start();
    text.starts_with("Failed to connect to bus:")
        || text.starts_with("Failed to connect to user bus:")
        || text.starts_with("System has not been booted with systemd")
}

pub fn memory_bytes(value: &str) -> Option<u64> {
    let (number, shift) = match value.as_bytes().last() {
        Some(b'K') => (&value[..value.len() - 1], 10),
        Some(b'M') => (&value[..value.len() - 1], 20),
        Some(b'G') => (&value[..value.len() - 1], 30),
        Some(b'T') => (&value[..value.len() - 1], 40),
        _ => (value, 0),
    };
    number.parse::<u64>().ok()?.checked_mul(1 << shift)
}

fn memory_mib(value: &str) -> Option<u64> {
    let mb = memory_bytes(value)? >> 20;
    (mb > 0).then_some(mb)
}

fn finish(result: io::Result<Run>, started: Instant) -> Run {
    result.unwrap_or_else(|error| failure(started, error.to_string()))
}

fn failure(started: Instant, message: String) -> Run {
    Run {
        completion: Completion::SpawnFailure,
        rc: 127,
        out: format!("error: {message}"),
        secs: seconds(started),
        scope: None,
        peak_kb: None,
        stdout_len: 0,
    }
}

fn seconds(started: Instant) -> f64 {
    (started.elapsed().as_secs_f64() * 10.0).round() / 10.0
}

fn execute(
    mut cmd: Command,
    dir: &Path,
    started: Instant,
    timeout: Option<u64>,
    scope: Option<&str>,
) -> io::Result<Run> {
    let mut stdout = tempfile::tempfile()?;
    let mut stderr = tempfile::tempfile()?;
    cmd.current_dir(dir)
        .stdin(Stdio::null())
        .stdout(stdout.try_clone()?)
        .stderr(stderr.try_clone()?);
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        cmd.process_group(0);
    }
    let mut child = cmd.spawn().map_err(|error| {
        io::Error::new(
            error.kind(),
            format!(
                "{} in {}: {error}",
                cmd.get_program().to_string_lossy(),
                dir.display()
            ),
        )
    })?;
    let (status, expired) = loop {
        match child.try_wait() {
            Ok(Some(status)) => break (status, false),
            Ok(None) => {}
            Err(error) => {
                stop(&mut child);
                let _ = child.wait();
                return Err(error);
            }
        }
        if timeout.is_some_and(|secs| started.elapsed() >= Duration::from_secs(secs)) {
            stop(&mut child);
            break (child.wait()?, true);
        }
        std::thread::sleep(Duration::from_millis(20));
    };
    let mut out = read(&mut stdout)?;
    let stdout_len = out.len();
    let stderr = read(&mut stderr)?;
    if !out.is_empty() && !out.ends_with('\n') && !stderr.is_empty() {
        out.push('\n');
    }
    out.push_str(&stderr);
    let (rc, completion) = if expired {
        (124, Completion::Timeout)
    } else {
        classify(status, &out)
    };
    if completion == Completion::Timeout && !out.contains("timed out") {
        if let Some(secs) = timeout {
            out.push_str(&format!("\nerror: timed out after {secs} s"));
        }
    }
    let peak_kb = out
        .lines()
        .find_map(|line| line.trim().strip_prefix("PEAK ")?.parse().ok());
    Ok(Run {
        completion,
        rc,
        out,
        secs: seconds(started),
        scope: scope.map(str::to_owned),
        peak_kb,
        stdout_len,
    })
}

fn stop(child: &mut Child) {
    #[cfg(unix)]
    {
        // The child was placed in its own process group by CommandExt::process_group.
        // Kill that group so a Lake driver cannot leave a Lean process behind.
        unsafe { libc::kill(-(child.id() as libc::pid_t), libc::SIGKILL) };
    }
    let _ = child.kill();
}

fn read(file: &mut File) -> io::Result<String> {
    file.rewind()?;
    let mut buf = Vec::new();
    file.read_to_end(&mut buf)?;
    Ok(String::from_utf8_lossy(&buf).into_owned())
}

fn classify(status: ExitStatus, out: &str) -> (i32, Completion) {
    let rc = status.code().unwrap_or(-9);
    let completion = match rc {
        124 => Completion::Timeout,
        126 | 127 => Completion::SpawnFailure,
        137 => Completion::MemoryLimit,
        143 | -9 => Completion::Stopped,
        _ if out.contains("excessive memory consumption") => Completion::MemoryLimit,
        0 if !out
            .lines()
            .any(|line| line.contains(": error:") || line.contains(": error(")) =>
        {
            Completion::Success
        }
        _ => Completion::Failed,
    };
    (rc, completion)
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use std::{fs, os::unix::fs::PermissionsExt, path::PathBuf, sync::Mutex};

    // A concurrent fork can inherit the writable script descriptor until exec,
    // making a test's attempt to execute that script fail with ETXTBSY.
    static SCRIPT_JOBS: Mutex<()> = Mutex::new(());

    fn tool(dir: &Path, name: &str, script: &str) -> PathBuf {
        let file = dir.join(name);
        fs::write(&file, format!("#!/bin/sh\n{script}\n")).unwrap();
        fs::set_permissions(&file, fs::Permissions::from_mode(0o700)).unwrap();
        file
    }

    #[test]
    fn fake_jobs_report_spawn_failure_timeout_and_lean_failure() {
        let _script_job = SCRIPT_JOBS.lock().unwrap();
        let dir = workspace("lean-runtime-test-", None).unwrap();
        let run = |tool: &Path, wall_secs| {
            run_with_tools(
                dir.path(),
                Path::new("Input.lean"),
                Mode::Env,
                Limits {
                    wall_secs,
                    ..Limits::default()
                },
                tool.as_os_str(),
                "unused".as_ref(),
            )
        };
        let missing = run(&dir.path().join("missing-lake"), None);
        assert_eq!(missing.completion, Completion::SpawnFailure);
        assert_eq!(missing.rc, 127);

        let tool = tool(
            dir.path(),
            "lake",
            "case \"$1\" in env) printf 'Input.lean:1:2: error: failed\\n' >&2; exit 1;; esac",
        );
        let failed = run(&tool, None);
        assert_eq!(
            failed.completion,
            Completion::Failed,
            "{}",
            failed.diagnostic()
        );
        assert!(failed.stdout().is_empty());
        assert_eq!(failed.diagnostic(), "Input.lean:1:2: error: failed");

        fs::write(&tool, "#!/bin/sh\nexec sleep 30\n").unwrap();
        let timed_out = run(&tool, Some(0));
        assert_eq!(timed_out.completion, Completion::Timeout);
        assert_eq!(timed_out.rc, 124);
        assert!(timed_out.diagnostic().contains("timed out"));

        fs::write(
            &tool,
            "#!/bin/sh\nprintf 'error: excessive memory consumption\\n' >&2\nexit 1\n",
        )
        .unwrap();
        assert_eq!(run(&tool, None).completion, Completion::MemoryLimit);
        fs::write(
            &tool,
            "#!/bin/sh\nprintf 'Input.lean:1:2: error: Lean failed\\n'\nexit 0\n",
        )
        .unwrap();
        assert_eq!(run(&tool, None).completion, Completion::Failed);

        let claim = crate::prove::Evidence {
            theorem: "checked",
            policy: crate::prove::AxiomPolicy::Kernel,
        };
        let report = r#"NOCOMPILER_AXIOMS {"theorem":"checked","axioms":["propext"]}"#;
        fs::write(
            &tool,
            format!("#!/bin/sh\nprintf '%s\\n' '{report}'\nexit 1\n"),
        )
        .unwrap();
        let failed = run(&tool, None);
        let axes = claim.report(&failed);
        assert_eq!(axes.as_deref(), Some(["propext".into()].as_slice()));
        assert!(!claim.accepts(&failed, axes.as_deref()));
        fs::write(&tool, format!("#!/bin/sh\nprintf '%s\\n' '{report}' >&2\n")).unwrap();
        let success = run(&tool, None);
        assert!(success.success());
        assert!(claim.report(&success).is_none());
    }

    #[test]
    fn unavailable_scope_uses_lean_memory_budget_and_project_directory() {
        let _script_job = SCRIPT_JOBS.lock().unwrap();
        let dir = workspace("lean-runtime-test-", None).unwrap();
        let lake = tool(dir.path(), "lake", "pwd; printf '%s\\n' \"$@\"");
        let scope = tool(
            dir.path(),
            "systemd-run",
            "echo 'Failed to connect to bus: test' >&2; exit 1",
        );
        let request = |mode| {
            run_with_tools(
                dir.path(),
                Path::new("Input.lean"),
                mode,
                Limits {
                    memory: Some("4G"),
                    wall_secs: Some(5),
                    ..Limits::default()
                },
                lake.as_os_str(),
                scope.as_os_str(),
            )
        };
        let check = |job: Run, expected: &[&str]| {
            assert!(job.success());
            assert!(job.scope.is_none());
            let mut args = job.stdout().lines();
            assert_eq!(
                std::fs::canonicalize(args.next().unwrap()).unwrap(),
                dir.path().canonicalize().unwrap()
            );
            assert_eq!(args.collect::<Vec<_>>(), expected);
        };
        let file = std::path::absolute("Input.lean").unwrap();
        let file = file.to_str().unwrap();
        check(request(Mode::Env), &["env", "lean", file, "-M4096"]);
        check(
            request(Mode::EnvHeartbeats(800000)),
            &["env", "lean", "-DmaxHeartbeats=800000", file, "-M4096"],
        );
        check(request(Mode::Build), &["lean", file, "--", "-M4096"]);

        // A failed Lean job in an established scope must not be retried.
        if cfg!(target_os = "linux") {
            fs::write(&scope, "#!/bin/sh\necho 'Lean failed' >&2\nexit 2\n").unwrap();
            let failed = request(Mode::Env);
            assert_eq!(
                failed.completion,
                Completion::Failed,
                "{}",
                failed.diagnostic()
            );
            assert!(failed.scope.is_some());
            assert_eq!(failed.diagnostic(), "Lean failed");
        }
    }
}

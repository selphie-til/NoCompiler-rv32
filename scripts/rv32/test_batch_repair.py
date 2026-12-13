"""Run from the repository root after building the release CLI and Lean."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


def adapter():
    request = json.load(sys.stdin)
    assert request["function"] == "nc_sum"
    text = request["annotation"]
    if "[at " not in text:
        text += "[at .Lnc_sum_4]\n#: inv [j] a5: int(j), a4: int where 0 <= j <= n decreases j\n"
    else:
        assert "decreases j" in text and request["blocker"]["rule"] == "rank"
        text = text.replace("decreases j", "decreases n - j")
    print(json.dumps({"annotation": text}))


class Repair(unittest.TestCase):
    def test_second_round_receives_the_failed_measure(self):
        fixtures = Path("tests/rv32/fixtures")
        with tempfile.TemporaryDirectory() as folder:
            tmp = Path(folder)
            text = (fixtures / "nc_sum.ann").read_text(encoding="utf8")
            (tmp / "nc_sum.ann").write_text(text.partition("[at ")[0], encoding="utf8")
            report = tmp / "result.json"
            subprocess.run([sys.executable, Path(__file__).with_name("batch-repair.py"),
                            fixtures / "esp32c61.elf", "--function", "nc_sum", "--ann-dir", tmp,
                            "--rounds", "2", "--report", report, "--model", sys.executable,
                            __file__, "--adapter"], check=True)
            row, = json.loads(report.read_bytes())["rows"]
            self.assertEqual(row["result"], "proved")
            self.assertTrue(row["sources"]["nc_sum"]["repair"])


if __name__ == "__main__":
    if sys.argv[1:] == ["--adapter"]:
        adapter()
    else:
        unittest.main()

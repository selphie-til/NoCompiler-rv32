"""A different contract or a second name for one entry is not a new proof."""

import unittest
from unittest.mock import patch

import sweep
from firmware import include_ledger, index, plan


class FirmwareTests(unittest.TestCase):
    names = {"foo": [4], "alias": [4], "ambiguous": [8, 12]}

    def test_baseline_requires_same_images_and_contracts(self):
        rows = [{"entry": hex(i * 2), "function": str(i), "result": "checked",
                 "annotations": {str(i): "contract\r\n"}} for i in range(851)]
        report = {"roots": "firmware", "mode": "check", "cli_sha256": "cli", "rows": rows,
                  "firmware_sha256": sweep.digest([sweep.FIRMWARE]),
                  "rom_sha256": sweep.digest([sweep.ROM])}
        old = [dict(row, result="proved", root_contract='"contract\\n"') for row in rows[:401]]
        self.assertEqual(len(index(report, old, "cli")[2]), 401)
        for key in ("cli_sha256", "firmware_sha256", "rom_sha256", "mode", "roots"):
            with self.subTest(key=key), self.assertRaises(ValueError):
                index({**report, key: "wrong"}, old, "cli")
        for change in ({"result": "proved_assuming"}, {"root_contract": '"other"'}):
            with self.subTest(change=change), self.assertRaises(ValueError):
                index(report, [dict(old[0], **change), *old[1:]], "cli")

    def test_unique_closed_entry(self):
        sets = {"foo.guard": ("proved_may_stop", ["rom:helper"])}
        self.assertEqual(plan(["foo.guard"], sets, self.names, {}), {4: "foo.guard"})
        with self.assertRaises(ValueError):
            plan(["foo.guard"], sets, self.names, {4: "proved"})

    def test_duplicates(self):
        sets = {name: ("proved", []) for name in ("foo", "foo.guard", "alias")}
        for root in sets:
            with self.subTest(root=root), self.assertRaises(ValueError):
                plan(["foo", root], sets, self.names, {})

    def test_reference_only(self):
        root = "prvNotifyQueueSetContainer.sched"
        with self.assertRaisesRegex(ValueError, "reference case"):
            plan([root], {root: ("proved_may_loop", [])}, {"prvNotifyQueueSetContainer": [4]}, {})

    @patch("sweep.run", return_value=("checked", ""))
    def test_carried_contracts_are_rechecked_and_not_counted_twice(self, run):
        import csv
        with (sweep.ROOT / "docs/rv32/u106-firmware.tsv").open(encoding="utf8", newline="") as f:
            names = {r["function"]: [int(r["entry"], 16)] for r in csv.DictReader(f, delimiter="\t")}
        seen = {}
        sets = sweep.cases()
        include_ledger(sets, names, seen, 106, 10, "nc")
        self.assertEqual(len(seen), 10)
        with self.assertRaisesRegex(ValueError, "already counted"):
            plan(["heap_caps_malloc.port"], sets, names, seen)

        with (sweep.ROOT / "docs/rv32/u113-firmware.tsv").open(encoding="utf8", newline="") as f:
            names.update({r["function"]: [int(r["entry"], 16)] for r in csv.DictReader(f, delimiter="\t")})
        include_ledger(sets, names, seen, 113, 19, "nc")
        self.assertEqual(len(seen), 29)
        with self.assertRaisesRegex(ValueError, "already counted"):
            plan(["regdma_link_get_instance.mode"], sets, names, seen)

        with (sweep.ROOT / "docs/rv32/u116-firmware.tsv").open(encoding="utf8", newline="") as f:
            names.update({r["function"]: [int(r["entry"], 16)] for r in csv.DictReader(f, delimiter="\t")})
        include_ledger(sets, names, seen, 116, 11, "nc")
        self.assertEqual(len(seen), 40)
        with self.assertRaisesRegex(ValueError, "already counted"):
            plan(["xQueueSemaphoreTake.empty"], sets, names, seen)

        with (sweep.ROOT / "docs/rv32/u118-firmware.tsv").open(encoding="utf8", newline="") as f:
            names.update({r["function"]: [int(r["entry"], 16)] for r in csv.DictReader(f, delimiter="\t")})
        include_ledger(sets, names, seen, 118, 5, "nc")
        self.assertEqual(len(seen), 45)
        with self.assertRaisesRegex(ValueError, "already counted"):
            plan(["strcmp.empty"], sets, names, seen)

        with (sweep.ROOT / "docs/rv32/u123-firmware.tsv").open(encoding="utf8", newline="") as f:
            names.update({r["function"]: [int(r["entry"], 16)] for r in csv.DictReader(f, delimiter="\t")})
        include_ledger(sets, names, seen, 123, 7, "nc")
        self.assertEqual(len(seen), 52)
        with self.assertRaisesRegex(ValueError, "already counted"):
            plan(["uxListRemove.task"], sets, names, seen)

        self.assertEqual(run.call_count, 52)
        run.return_value = ("FAIL", "rejected")
        with self.assertRaisesRegex(ValueError, "U116 regression"):
            include_ledger(sets, names, {}, 116, 11, "nc")

    def test_excluded(self):
        for root, result, deps in [
            ("ambiguous", "proved", []),
            ("rom:foo", "proved", []),
            ("foo", "proved_assuming", []),
            ("foo", "proved", ["?bar"]),
            ("foo", "checked", []),
        ]:
            with self.subTest(root=root, result=result, deps=deps), self.assertRaises(ValueError):
                plan([root], {root: (result, deps)}, self.names, {})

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

    @patch("firmware.subprocess.run")
    def test_address_before_padding_still_requires_matching_symbol(self, run):
        import subprocess
        from firmware import verify_address
        for status, parcel in [(1, "0000"), (1, "ffff"), (3, "0000")]:
            listing = f"f: 0x00000004, 4 bytes\n0x00000006  ?  {parcel}      (not in the RV32IMC profile)\n"
            run.return_value = subprocess.CompletedProcess([], status, stdout=listing)
            if status == 1 and parcel == "0000":
                verify_address("nc", "f", 4)
                with self.assertRaises(ValueError):
                    verify_address("nc", "f", 6)
            else:
                with self.assertRaises(subprocess.CalledProcessError):
                    verify_address("nc", "f", 4)

    def test_same_symbol_distinct_addresses(self):
        names = {"delay_us": [4, 8]}
        roots = ["delay_us.at_0x00000004", "delay_us.at_0x00000008"]
        sets = {n: ("proved_may_loop", []) for n in roots + ["delay_us", "delay_us.at_0x00000006"]}
        self.assertEqual(plan(roots, sets, names, {}), dict(zip([4, 8], roots)))
        for n in ("delay_us", "delay_us.at_0x00000006", roots[1]):
            with self.assertRaises(ValueError):
                plan([n], sets, names, {8: "proved"})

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
        names, seen = {}, {}
        sets = sweep.cases()
        total = 0
        for unit, count, duplicate in [
            (106, 10, "heap_caps_malloc.port"),
            (113, 19, "regdma_link_get_instance.mode"),
            (116, 11, "xQueueSemaphoreTake.empty"),
            (118, 5, "strcmp.empty"),
            (123, 7, "uxListRemove.task"),
            (125, 1, "vListInsert.task"),
            (126, 4, "get_flash_clock_divider.slice"),
            (127, 2, "__bufio_fill_locked.slice"),
            (128, 4, "tlsf_check_pool_impl.zero"),
            (129, 5, "_lock_try_acquire.empty"),
            (131, 1, "__retarget_lock_release_recursive.depth"),
            (132, 1, "__retarget_lock_release.full"),
            (133, 1, "prvNotifyQueueSetContainer.item"),
            (134, 1, "psa_wipe_key_slot.wipe"),
            (135, 2, "__dtoa_engine.words"),
            (136, 1, "mmu_hal_unmap_region.zero"),
            (137, 2, "esp_log.guard"),
            (138, 2, "delay_us.at_0x40807148"),
            (139, 1, "mmu_hal_map_region.zero"),
            (141, 2, "pxPortInitialiseStack.tls"),
            (142, 1, "__d_vfprintf.guard"),
        ]:
            with self.subTest(unit=unit):
                ledger = sweep.ROOT / f"docs/rv32/u{unit}-firmware.tsv"
                with ledger.open(encoding="utf8", newline="") as f:
                    names.update({r["function"]: [int(r["entry"], 16)]
                                  for r in csv.DictReader(f, delimiter="\t")})
                include_ledger(sets, names, seen, unit, count, "nc")
                total += count
                self.assertEqual(len(seen), total)
                with self.assertRaisesRegex(ValueError, "already counted"):
                    plan([duplicate], sets, names, seen)
        self.assertEqual(run.call_count, total)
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

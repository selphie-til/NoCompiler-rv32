"""Regression tests for the proof ledger checks in sweep.py."""

import unittest

from sweep import ROM, image_matches


class ImageTests(unittest.TestCase):
    def test_every_member_must_identify_the_same_image(self):
        members = ["caller", "rom:callee"]
        rom = {"name": ROM.name, "sha256": "abc"}
        row = {"set": members[::-1], "rom": rom}
        self.assertTrue(image_matches([row, row], members, "abc"))
        for change in [
            {"set": ["caller"]},
            {"set": members + ["caller"]},
            {"rom": None},
            {"rom": dict(rom, sha256="wrong")},
            {"rom": dict(rom, name="other.elf")},
        ]:
            with self.subTest(change=change):
                self.assertFalse(image_matches([row, row | change], members, "abc"))

    def test_only_firmware_can_omit_rom(self):
        for name, valid in [("nc_sum", True), ("__call_stub", False), ("rom:leaf", False)]:
            self.assertEqual(image_matches([{"set": [name]}], [name], "abc"), valid)

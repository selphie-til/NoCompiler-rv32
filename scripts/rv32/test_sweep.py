"""Regression tests for the proof ledger checks in sweep.py."""

import unittest

from sweep import ROM, image_matches, symbol


class ImageTests(unittest.TestCase):
    def test_contract_variants_preserve_image_and_dotted_symbols(self):
        for case, expected in [
            ("__retarget_lock_release_recursive.depth", "__retarget_lock_release_recursive"),
            ("rom:memset.tail12.rom", "rom:memset"),
            ("__dtoa_engine.words", "__dtoa_engine"),
            ("memcpy.tls", "memcpy"),
            ("psa_wipe_key_slot.wipe", "psa_wipe_key_slot"),
            ("rom:memset.tail8.rom", "rom:memset"),
            ("systimer_hal_init.rom", "rom:systimer_hal_init"),
            ("esp_app_format_init_elf_sha256.part.0", "esp_app_format_init_elf_sha256.part.0"),
            ("rom:__lshrdi3.pin.rom", "rom:__lshrdi3"),
            ("gpio_sleep_pullup_en.isra.0.pin", "gpio_sleep_pullup_en.isra.0"),
            ("esp_sleep_pd_config.part.0.hw", "esp_sleep_pd_config.part.0"),
            ("memcpy.elf-sha256", "memcpy"),
            ("spi_flash_hal_init.flash", "spi_flash_hal_init"),
            ("prvNotifyQueueSetContainer.sched", "prvNotifyQueueSetContainer"),
            ("prvNotifyQueueSetContainer.item", "prvNotifyQueueSetContainer"),
            ("prvCopyDataToQueue.queue", "prvCopyDataToQueue"),
            ("__ultoa_invert.digit", "__ultoa_invert"),
        ]:
            self.assertEqual(symbol(case), expected)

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

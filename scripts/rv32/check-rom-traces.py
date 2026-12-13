"""Match the U53 and U54 Lean test inputs against the pinned ROM ELF."""
import hashlib
import re
import runpy
import struct
from pathlib import Path


def main():
    links = runpy.run_path(str(Path(__file__).with_name("rom-links.py")))
    rom = links["ROM"].read_bytes()
    if hashlib.sha256(rom).hexdigest() != "c4ee94d3a8e335da4ef5f30a8a1ebb9691e639f1c773f484e9ba721aa1557c2e":
        raise ValueError("unexpected ROM image")
    sections = links["executable_sections"](rom)
    for unit, name, address, length in [
        (53, "shared", 0x40034F2E, 36),
        (54, "fragment", 0x400367B8, 112),
    ]:
        source = links["ROOT"] / "lean" / "TypedTests" / f"RV32U{unit}.lean"
        text = source.read_text(encoding="utf8")
        pattern = rf"private def {name} : Seg :=\s*⟨(0x[0-9a-f]+),\s*#\[([^\]]+)\]⟩"
        match = re.search(pattern, text)
        if not match or int(match[1], 16) != address:
            raise ValueError(f"unexpected Lean segment in {source}")
        data = b"".join(struct.pack("<H", int(x, 16)) for x in match[2].split(","))
        images = [code[address-base:address-base+length] for base, code in sections
                  if base <= address and address+length <= base+len(code)]
        if images != [data]:
            raise ValueError(f"U{unit}: ROM byte mismatch at {address:#x}")
        print(f"U{unit}: {address:#x}, {length} bytes match")


if __name__ == "__main__":
    main()

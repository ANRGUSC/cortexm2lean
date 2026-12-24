# Exact-byte ARM ELF ingestion (Campaign 1)

`tools/ingest.py` accepts a deliberately narrow class of already-linked
Cortex-M-style firmware binaries and returns exact function bytes. It does
not execute, disassemble or certify a binary. A separate decoder, architectural
model and proof must establish the behavior.

## Usage

```bash
python3 -m tools.ingest firmware.elf my_function
```

An extraction result reports `status: "extracted"`, the SHA-256 of the
entire input, its unique defined function symbol, normalized even virtual
address, file offset, byte size, code SHA-256, raw code hex, and little-endian
16-bit code units. These units may be individual Thumb-16 instructions or
halves of Thumb-32 instructions. They must not be naively treated as a list
of instructions.

A rejected input reports `status: "unsupported"` with a reason and exit
status 2. The Python interface uses `Image(data).extract(name)`, returning
an immutable `Function` record with `.code`, `.address`, `.offset`,
`.halfwords()`, and `.metadata()`. Unsupported inputs raise `ValueError`.

## Admission conditions

* ELF32, little-endian, EM_ARM, EABI5 (non-BE8), version 1, statically linked
  ET_EXEC, ordinary (non-extended) section and program tables.
* One static symbol table with a valid string table and one uniquely named
  defined STT_FUNC symbol. The symbol value must be Thumb-tagged (bit 0 set);
  the code address is obtained by clearing this tag, not by adding/subtracting
  an instruction.
* A nonempty even-sized range within file-backed, noncompressed, read-only
  executable PROGBITS.
* Exactly one load segment overlaps that range, and its executable, readable,
  non-writable file mapping agrees with the range's section mapping.
* If ARM mapping symbols are present for the function's section, the entry
  mapping must unambiguously be Thumb and no intervening mapping may indicate
  ARM code or data. Some legitimate firmware functions contain literal pools;
  such functions can be rejected. Preserved relocation records targeting the
  selected code section are also rejected.

ELF files with stripped symbols, ordinary ARM (A32) function symbols, mixed
known data/code within a function, dynamically linked binaries, relocatable
objects, PIE, and ambiguous load mappings are not within this initial scope.

The ELF header and Thumb bit **do not prove an MCU model or profile**.
This extractor does not validate all build attributes or establish that every
code unit is supported, that mapping symbols are complete, that addresses are
mapped on physical hardware, or that a program follows the ABI. It does not
model interrupt vectors, peripherals, runtime startup, hardware state or
behavior outside the extracted range. Any verification must state these
assumptions or explicitly support them in later stages. Extraction failures
must never be reported as successful verification.

## Reuse and licensing

The original implementation pattern and substantial code are reused directly
from [ANRGUSC/arm2lean, arm2lean/elf.py](https://github.com/ANRGUSC/arm2lean/blob/cb63519a961e3803688f5d6a5a04f45f884ab6f1/arm2lean/elf.py),
at commit `cb63519a961e3803688f5d6a5a04f45f884ab6f1`, source blob
`945d21c56f8401f601c8e5520877eaee228504d1`. The original project license at
that commit is BSD 3-Clause; the full original notice is retained in
`licenses/ARM2Lean-BSD-3-Clause.txt` (license blob
`7214d592fcadfead972be16b7d152da90a0091d8`).

The adaptation changes ELF64/AArch64 to ELF32/ARM field layouts, word alignment
to halfword alignment, and adds Thumb tagging, mapping-symbol checks,
relocation rejection, region bounds, and a standalone JSON extraction CLI.
RV2Lean's existing ELF machinery is coupled to its RISC-V firmware analysis
and pyelftools, so ARM2Lean is the more direct dependency-free starting point
for this component.

## Tests

```bash
python3 -m unittest discover -s tests -p test_ingest.py -v
```

The tests build synthetic benign ELF files locally using the standard library;
they check byte identity, address normalization, cryptographic digests, mapping
symbol conventions, rejected architectures, layouts, truncated images, invalid
symbol metadata, CLI status and buffer snapshot behavior. The good fixture has
also been inspected with GNU readelf. These are extraction tests, not a Lean
correctness proof of the Python parser or independent instruction-level tests.

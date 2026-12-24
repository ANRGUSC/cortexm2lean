#!/usr/bin/env python3
"""Differential concrete execution on Unicorn's independent Cortex-M CPU models.

Matches the deterministic generator against each emulator. Lean validates that
the same vectors agree with the executable model. No target hardware, external
programs, interrupts, or real device register accesses.
"""
from __future__ import annotations

import sys

from unicorn import Uc, UC_ARCH_ARM, UC_MODE_THUMB, UC_MODE_MCLASS, __version__
from unicorn.arm_const import (
    UC_CPU_ARM_CORTEX_M0, UC_CPU_ARM_CORTEX_M4,
    UC_ARM_REG_R0, UC_ARM_REG_R1, UC_ARM_REG_R2, UC_ARM_REG_R3,
    UC_ARM_REG_R4, UC_ARM_REG_R5, UC_ARM_REG_R6, UC_ARM_REG_R7,
    UC_ARM_REG_APSR, UC_ARM_REG_PC,
)

from generate_vectors import programs, vectors

REGS = (UC_ARM_REG_R0, UC_ARM_REG_R1, UC_ARM_REG_R2, UC_ARM_REG_R3,
        UC_ARM_REG_R4, UC_ARM_REG_R5, UC_ARM_REG_R6, UC_ARM_REG_R7)
CODE_ADDRESS = 0x1000


def check_profile(profile: str, cpu: int) -> int:
    vm = Uc(UC_ARCH_ARM, UC_MODE_THUMB | UC_MODE_MCLASS)
    vm.ctl_set_cpu_model(cpu)
    vm.mem_map(CODE_ADDRESS, 0x1000)
    vm.reg_write(UC_ARM_REG_APSR, 0)
    baseline = vm.context_save()
    count = 0
    for form, cases in vectors():
        for idx, (word, before, before_flags, _, after, after_flags) in enumerate(cases):
            vm.context_restore(baseline)
            vm.mem_write(CODE_ADDRESS, word.to_bytes(2, "little"))
            # The bytes at the fixed code address change for every test.
            vm.ctl_remove_cache(CODE_ADDRESS, CODE_ADDRESS + 2)
            for reg, value in zip(REGS, before):
                vm.reg_write(reg, value)
            vm.reg_write(UC_ARM_REG_APSR, before_flags << 28)
            vm.emu_start(CODE_ADDRESS | 1, CODE_ADDRESS + 2, count=1)
            actual = [vm.reg_read(reg) for reg in REGS]
            actual_flags = vm.reg_read(UC_ARM_REG_APSR) >> 28
            pc = vm.reg_read(UC_ARM_REG_PC)
            if (actual, actual_flags, pc) != (after, after_flags, CODE_ADDRESS + 2):
                raise AssertionError(
                    f"{profile} {form} case {idx}, encoding {word:#06x}: "
                    f"before={before} NZCV={before_flags:#x}; "
                    f"expected={after} NZCV={after_flags:#x}; "
                    f"actual={actual} NZCV={actual_flags:#x}, pc={pc:#x}"
                )
            count += 1
    program_count = 0
    for idx, (words, before, before_flags, _, after, after_flags) in enumerate(programs()):
        vm.context_restore(baseline)
        program = b"".join(word.to_bytes(2, "little") for word in words)
        vm.mem_write(CODE_ADDRESS, program)
        vm.ctl_remove_cache(CODE_ADDRESS, CODE_ADDRESS + len(program))
        for reg, value in zip(REGS, before):
            vm.reg_write(reg, value)
        vm.reg_write(UC_ARM_REG_APSR, before_flags << 28)
        vm.emu_start(CODE_ADDRESS | 1, CODE_ADDRESS + len(program), count=len(words))
        actual = [vm.reg_read(reg) for reg in REGS]
        actual_flags = vm.reg_read(UC_ARM_REG_APSR) >> 28
        pc = vm.reg_read(UC_ARM_REG_PC)
        if (actual, actual_flags, pc) != (after, after_flags, CODE_ADDRESS + len(program)):
            raise AssertionError(
                f"{profile} sequence {idx}: {words!r}, "
                f"expected={after} NZCV={after_flags:#x}; "
                f"actual={actual} NZCV={actual_flags:#x}, pc={pc:#x}"
            )
        program_count += 1
    print(f"{profile}: {count} / {count} single-instruction and "
          f"{program_count} / {program_count} sequence comparisons passed")
    return count + program_count


def main() -> int:
    if __version__ != "2.1.4":
        raise SystemExit(f"expected Unicorn 2.1.4, found {__version__}")
    total = check_profile("Cortex-M0", UC_CPU_ARM_CORTEX_M0)
    total += check_profile("Cortex-M4", UC_CPU_ARM_CORTEX_M4)
    print(f"Total: {total} concrete comparisons, Unicorn {__version__}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

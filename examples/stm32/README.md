# STM32 programs proved from reset

| Folder | Program | Code | Theorem |
|---|---|---|---|
| `blinky` | LED on pin PB7 blinks by a delay loop | ARMv6-M, 57 instructions | `Blinky.blinky` |
| `systick` | the same, every 500 SysTick interrupts | ARMv7-M, 83 instructions | `Systick.systick` |

Each folder has the C source (`src`, MIT, Copyright 2022 Cesanta Software Limited, unchanged, steps 1 and 2 of
https://github.com/cpq/bare-metal-programming-guide at commit 4f6b45ba25eec45bb50cb027365fa381465bb9e8), `build.sh`, the linked ELF,
its bytes as a Lean value (`Image.lean`), its instructions (`Code.lean`) and the proof (`Proof.lean`).

`src/libc/inttypes.h` is a one-line stand-in for a C library header, and the build empties the attribute `naked`, which clang does
not accept on a function with C statements.

What the theorems say, and what they assume about the board, is in [docs/embedded.md](../../docs/embedded.md).

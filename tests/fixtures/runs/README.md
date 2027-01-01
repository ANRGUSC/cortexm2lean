`writable.elf`: `examples/functions/src/runs/tier_staged.c` with the first table `static` without `const`, and a function `tier_staged_patch` that writes
to it, compiled as the examples for ARMv7-M. The table is then in `.data`.

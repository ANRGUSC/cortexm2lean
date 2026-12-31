/* A function with a long run, for the refutation of a false contract in tests/test_prove.py. Built for PROFILE armv6m and armv7m with
   clang -Os -ffreestanding -fno-builtin -ffunction-sections --target=thumbvXm-none-eabi -c reverse_sum.c -o reverse_sum.o
   ld.lld -static --gc-sections --build-id=none -T bench/image.ld -e reverse_sum -u reverse_sum reverse_sum.o -o reverse_sum-PROFILE.elf
   SPDX: same licence as the repository. */
#include <stdint.h>
/* Reverses n bytes in place and returns their sum. */
uint32_t reverse_sum(uint8_t *p, uint32_t n) {
  uint32_t s = 0;
  for (uint32_t i = 0, j = n; i + 1 < j; i++) { uint8_t t = p[i]; p[i] = p[--j]; p[j] = t; }
  for (uint32_t i = 0; i < n; i++) s += p[i];
  return s;
}

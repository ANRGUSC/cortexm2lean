/* Review of pull request 24, written from scratch: a 64-bit result whose low word is the same on both paths. Not for merging. */
#include <stdint.h>
__attribute__((noinline)) static uint64_t wide2(uint32_t x) { uint32_t h = 3; if (x >= 100) h = 11; return ((uint64_t)h << 32) | 6; }
uint32_t high2_ok(uint32_t x) { uint64_t v = wide2(x); return (uint32_t)(v >> 32) + (uint32_t)v; }

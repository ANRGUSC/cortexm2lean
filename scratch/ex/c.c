/* Delta review of pull request 24, written from scratch, not for merging: more than 16 paths, so that the second run starts. */
#include <stdint.h>
/* count of leading zeros below 64, one path for each count */
__attribute__((noinline)) static uint32_t six(uint32_t x) {
  if (x >= 32) return 26; if (x >= 16) return 27; if (x >= 8) return 28; if (x >= 4) return 29; if (x >= 2) return 30; if (x >= 1) return 31; return 32; }
/* the same with a wrong count for 5 only */
__attribute__((noinline)) static uint32_t sixw(uint32_t x) {
  if (x >= 32) return 26; if (x >= 16) return 27; if (x >= 8) return 28; if (x == 5) return 30; if (x >= 4) return 29; if (x >= 2) return 30; if (x >= 1) return 31; return 32; }
uint32_t many_ok(uint32_t a, uint32_t b) { return (six(a & 63) >= 29) + 2 * (six(b & 63) >= 30); }
uint32_t many_bad(uint32_t a, uint32_t b) { return (six(a & 63) >= 29) + 2 * (six(b & 63) >= 30); }
uint32_t manyw_ok(uint32_t a, uint32_t b) { return (sixw(a & 63) >= 30) + 2 * (sixw(b & 63) >= 30); }
uint32_t manyw_bad(uint32_t a, uint32_t b) { return (sixw(a & 63) >= 30) + 2 * (sixw(b & 63) >= 30); }
/* two calls of which the last path (both words 0) alone breaks the contract */
uint32_t last_bad(uint32_t a, uint32_t b) { uint32_t s = six(a & 63) + six(b & 63); return s == 64 ? 1 : 0; }

/* Delta review of pull request 24, written from scratch, not for merging: one branch can't be proved with joined calls and fails fast, the other can and takes long. */
#include <stdint.h>
__attribute__((noinline)) static uint32_t six(uint32_t x) {
  if (x >= 32) return 26; if (x >= 16) return 27; if (x >= 8) return 28; if (x >= 4) return 29; if (x >= 2) return 30; if (x >= 1) return 31; return 32; }
#define SLOW ((six(a >> 1 & 63) >= 29) + 2 * (six(a >> 7 & 63) >= 29) + 4 * (six(a >> 13 & 63) >= 29))
#define FAST (six(a >> 1 & 63) + 64)
uint32_t fork1(uint32_t a) { if (a & 1) return SLOW; return FAST; }
uint32_t fork2(uint32_t a) { if (a & 1) return FAST; return SLOW; }

/* Review of pull request 29, own functions, not for merging. */
#include <stdint.h>
/* Six keys in order; the first wrong one ends the check early, on another path for each round. */
uint32_t keys(const uint8_t *k) {
  for (uint32_t i = 0; i < 6; i++) if (k[i] == (uint8_t)(64 + i)) return 3 * i + 1;
  return 200;
}
/* A filled part of unknown length: needs a loop summary, so the function runs a second time. */
void coat(uint8_t *p, uint32_t n, uint8_t k) { for (uint32_t i = 0; i < n; i++) p[i] = k ^ 21; }
/* A small routine with five results that are no common value and no zero count, called twice: 25 paths, the run with joins fails. */
static __attribute__((noinline)) uint32_t band(uint32_t x) {
  if (x < 10) return 1; if (x < 30) return x + 2; if (x < 70) return 77; if (x < 1000) return x ^ 5; return 0;
}
uint32_t bands(uint32_t a, uint32_t b) { return band(a) + 3 * band(b); }

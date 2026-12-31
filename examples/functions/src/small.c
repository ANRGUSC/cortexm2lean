/* Small functions of our own, compiled with clang -Os. SPDX: same licence as the repository. */
#include <stdint.h>
uint32_t clamp_u32(uint32_t x, uint32_t lo, uint32_t hi) { return x < lo ? lo : x > hi ? hi : x; }
uint32_t is_digit(uint8_t c) { return c >= '0' && c <= '9'; }
uint32_t abs_diff(uint32_t a, uint32_t b) { return a > b ? a - b : b - a; }
uint64_t add64(uint64_t a, uint64_t b) { return a + b; }
uint32_t load_be16(const uint8_t *p) { return (uint32_t)p[0] << 8 | p[1]; }
void store_le32(uint8_t *p, uint32_t v) { for (int i = 0; i < 4; i++) p[i] = (uint8_t)(v >> 8 * i); }
void clear16(uint8_t *p) { for (int i = 0; i < 16; i++) p[i] = 0; }
uint32_t sum8(const uint8_t *p) { uint32_t s = 0; for (int i = 0; i < 8; i++) s += p[i]; return s; }
/* The middle 32 bits of a 64-bit value, which comes in two registers. */
uint32_t mid_word(uint64_t v) { return (uint32_t)(v >> 16); }
/* Sets the byte to 1 and returns what it was. ARMv7-M only: LDREXB and STREXB. */
#if defined(__ARM_ARCH) && __ARM_ARCH >= 7
uint32_t flag_swap(uint8_t *p) { return __atomic_exchange_n(p, 1, __ATOMIC_SEQ_CST); }
#endif
/* An exclusive or of four words, cut off at 70000. The contract names the operands in another order than the code. */
uint32_t mix4_cap(uint32_t a, uint32_t b, uint32_t c, uint32_t d) { uint32_t x = a ^ b ^ c ^ d; return x > 70000 ? 70000 : x; }
/* Whether one of four bytes is below its limit (33, 12, 200, 77): the sign bit of an or of four differences.
   The contract has a precondition: none is below its limit, so the result is 0. It says nothing about other inputs. */
uint32_t any_below(uint8_t a, uint8_t b, uint8_t c, uint8_t d) {
  return (((uint32_t)a - 33) | ((uint32_t)b - 12) | ((uint32_t)c - 200) | ((uint32_t)d - 77)) >> 31;
}
/* 2^n - 1 for n up to 8. The code tells the multiples of 4 apart and ends their loop on another counter than n, so a path is known to
   fit some n only by its facts about the low bits. */
uint32_t ones_groups(uint32_t n) {
  uint32_t r = 0;
  if ((n & 3) == 0) { for (uint32_t i = 0; i != n; i += 4) r = r << 4 | 15; }
  else { for (uint32_t i = 0; i != n; i++) r = r << 1 | 1; }
  return r;
}
/* Loops over buffers of any length: the number of iterations is an argument. */
void fill_from(uint8_t *p, uint32_t n, uint32_t k, uint8_t v) { while (k < n) p[k++] = v; }
void invert_into(const uint8_t *from, uint8_t *to, uint32_t n) { for (uint32_t i = 0; i != n; i++) to[i] = 255 - from[i]; }
void flip_bytes(uint8_t *p, uint32_t n, uint8_t k) { for (uint32_t i = 0; i < n; i++) p[i] ^= k; }
/* 512 if one of four readings has reached its limit (100, 200, 50, 10), else 0: bit 9 of an or of four sums. */
uint32_t any_over(uint8_t a, uint8_t b, uint8_t c, uint8_t d) { return ((a + 412u) | (b + 312u) | (c + 462u) | (d + 502u)) & 512; }
/* A loop that the data ends: every byte before the first 0 changes. */
void flip_text(uint8_t *s) { while (*s) { *s = *s ^ 0x55; s++; } }
/* Counts the byte up until it is stop, and returns what it was told to return then. The number of rounds is not known. */
uint32_t count_to(volatile uint8_t *t, volatile uint8_t *done, uint8_t stop, uint8_t value) {
  do { *t = *t + 1; if (*t == stop) *done = value; } while (*done == 0);
  return *done;
}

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
/* A lamp's record in memory: mode, channel, brightness, spare. The brightness is at its maximum 255 and is lowered one notch at a time to the night level,
   which takes 20 ms a notch. Returns the milliseconds. The only count of the notches is the byte in the record, which nothing else changes. */
uint32_t dim_lamp(volatile uint8_t *lamp, uint8_t night) {
  uint32_t ms = 0;
  do { ms += 20; lamp[2] = lamp[2] - 1; } while (lamp[2] != night);
  return ms;
}
/* Seconds, given as four little-endian bytes, in microseconds as eight. No wide multiply is used: the factor 1000000 is
   15 * 65536 + 16960, and the product is put together from 16-bit halves with their carry, as a core without a wide multiply does. */
void to_micros(uint8_t *out, const uint8_t *in) {
  uint32_t s = in[0] | (uint32_t)in[1] << 8 | (uint32_t)in[2] << 16 | (uint32_t)in[3] << 24;
  uint32_t lo = s & 0xffff, hi = s >> 16;
  uint32_t mid = lo * 15 + hi * 16960;
  uint32_t low = lo * 16960 + (mid << 16);
  uint32_t high = hi * 15 + (mid >> 16) + (low < mid << 16);
  for (int i = 0; i < 4; i++) { out[i] = (uint8_t)(low >> 8 * i); out[4 + i] = (uint8_t)(high >> 8 * i); }
}
/* A 64-bit count of seconds, given as eight little-endian bytes, in microseconds as twelve. As in to_micros there is no wide multiply:
   the count is read in 16-bit digits, each is multiplied by the two digits of 1000000, and three words are put together with their carries. */
void micros96(uint8_t *out, const uint8_t *in) {
  uint32_t d[4], c[5];
  for (int i = 0; i < 4; i++) d[i] = in[2 * i] | (uint32_t)in[2 * i + 1] << 8;
  c[0] = d[0] * 16960; c[4] = d[3] * 15;
  for (int j = 1; j < 4; j++) c[j] = d[j] * 16960 + d[j - 1] * 15;
  uint32_t w0 = c[0] + (c[1] << 16), k = w0 < c[0];
  uint32_t t = (c[1] >> 16) + k, u = t + c[2];
  k = u < t;
  uint32_t w1 = u + (c[3] << 16);
  k += w1 < u;
  uint32_t w2 = (c[3] >> 16) + c[4] + k;
  for (int i = 0; i < 4; i++) { out[i] = (uint8_t)(w0 >> 8 * i); out[4 + i] = (uint8_t)(w1 >> 8 * i); out[8 + i] = (uint8_t)(w2 >> 8 * i); }
}
/* A 96-bit number, given as twelve little-endian bytes, times 10^19 (the largest power of ten below 2^64), as twenty bytes. Again without a
   wide multiply: 10^19 = 0x8ac7 * 2^48 + 0x2304 * 2^32 + 0x89e8 * 2^16, the number is read in 16-bit digits, and each 16-bit column of the
   result is the sum of its products and the carry of the column before. The carries run through all five words of the result.
   ARMv6-M only: on ARMv7-M the compiler stores the bytes of the columns in a form whose goals stay open, with or without this route. */
#define DIGIT(i) (in[2 * (i)] | (uint32_t)in[2 * (i) + 1] << 8)
#define COLUMN(j) out[2 * (j)] = (uint8_t)a; out[2 * (j) + 1] = (uint8_t)(a >> 8); a >>= 16;
void scale_e19(uint8_t *out, const uint8_t *in) {
  const uint32_t k1 = 0x89e8, k2 = 0x2304, k3 = 0x8ac7;
  uint32_t d0 = DIGIT(0), d1 = DIGIT(1), d2 = DIGIT(2), d3 = DIGIT(3), d4 = DIGIT(4), d5 = DIGIT(5);
  uint64_t a = 0;
  COLUMN(0)
  a += (uint64_t)(d0 * k1); COLUMN(1)
  a += (uint64_t)(d0 * k2); a += (uint64_t)(d1 * k1); COLUMN(2)
  a += (uint64_t)(d0 * k3); a += (uint64_t)(d1 * k2); a += (uint64_t)(d2 * k1); COLUMN(3)
  a += (uint64_t)(d1 * k3); a += (uint64_t)(d2 * k2); a += (uint64_t)(d3 * k1); COLUMN(4)
  a += (uint64_t)(d2 * k3); a += (uint64_t)(d3 * k2); a += (uint64_t)(d4 * k1); COLUMN(5)
  a += (uint64_t)(d3 * k3); a += (uint64_t)(d4 * k2); a += (uint64_t)(d5 * k1); COLUMN(6)
  a += (uint64_t)(d4 * k3); a += (uint64_t)(d5 * k2); COLUMN(7)
  a += (uint64_t)(d5 * k3);
  out[16] = (uint8_t)a; out[17] = (uint8_t)(a >> 8); out[18] = (uint8_t)(a >> 16); out[19] = (uint8_t)(a >> 24);
}
/* Constant tables, written by tables.py. The first two answers come from a table at an index of 13 bits, for every argument. */
#include "tables.h"
/* Volume in a tank by the height of its float: one long table, and a mark for a height that the gauge does not have. */
uint32_t gauge_volume(uint32_t height) { return height < 5000 ? gauge_curve[height] : 0xffff; }
/* Price of a seat: the first table names the zone of the seat, the second one the price of the zone. Seats that don't exist cost nothing. */
uint32_t seat_price(uint32_t seat) { return seat < 5888 ? zone_price[seat_zone[seat]] : 0; }
/* Controls: a table of 64 entries, and comparisons without a table. They need no rule for long tables. */
uint32_t latch_of(uint32_t key) { return key < 64 ? latch_code[key] : 99; }
uint32_t frost_level(int32_t tenths) { return tenths < -150 ? 3 : tenths < -50 ? 2 : tenths < 0 ? 1 : 0; }

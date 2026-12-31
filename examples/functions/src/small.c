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
/* A 64-bit number, given as eight little-endian bytes, times 10^19 (the largest power of ten below 2^64), as sixteen bytes. Again without a
   wide multiply: 10^19 = 0x8ac7 * 2^48 + 0x2304 * 2^32 + 0x89e8 * 2^16, the number is read in 16-bit digits, and each 16-bit column of the
   result is the sum of its products and the carry of the column before. The carries run through all four words of the result. */
void scale_e19(uint8_t *out, const uint8_t *in) {
  uint32_t d0 = in[0] | (uint32_t)in[1] << 8, d1 = in[2] | (uint32_t)in[3] << 8, d2 = in[4] | (uint32_t)in[5] << 8, d3 = in[6] | (uint32_t)in[7] << 8;
  uint64_t a;
  out[0] = 0; out[1] = 0;
  a = (uint64_t)(d0 * 0x89e8u);
  out[2] = (uint8_t)a; out[3] = (uint8_t)(a >> 8); a >>= 16;
  a += (uint64_t)(d0 * 0x2304u); a += (uint64_t)(d1 * 0x89e8u);
  out[4] = (uint8_t)a; out[5] = (uint8_t)(a >> 8); a >>= 16;
  a += (uint64_t)(d0 * 0x8ac7u); a += (uint64_t)(d1 * 0x2304u); a += (uint64_t)(d2 * 0x89e8u);
  out[6] = (uint8_t)a; out[7] = (uint8_t)(a >> 8); a >>= 16;
  a += (uint64_t)(d1 * 0x8ac7u); a += (uint64_t)(d2 * 0x2304u); a += (uint64_t)(d3 * 0x89e8u);
  out[8] = (uint8_t)a; out[9] = (uint8_t)(a >> 8); a >>= 16;
  a += (uint64_t)(d2 * 0x8ac7u); a += (uint64_t)(d3 * 0x2304u);
  out[10] = (uint8_t)a; out[11] = (uint8_t)(a >> 8); a >>= 16;
  a += (uint64_t)(d3 * 0x8ac7u);
  out[12] = (uint8_t)a; out[13] = (uint8_t)(a >> 8); out[14] = (uint8_t)(a >> 16); out[15] = (uint8_t)(a >> 24);
}

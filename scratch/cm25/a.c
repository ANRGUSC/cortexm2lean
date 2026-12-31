#include <stdint.h>
/* own attacks for the review of pull request 25; not for merging */
#define NI __attribute__((noinline))
static NI void mirror(uint8_t *d, const uint8_t *s, uint32_t n) { for (uint32_t i = 0; i < n; i++) d[i] = s[i] ^ 0x21; }
static const uint8_t tag[5] = {9, 8, 7, 6, 5};
void stamp(const uint8_t *s, uint8_t *d) { mirror(d, tag, 5); mirror(d + 5, s, 40); mirror(d + 45, s + 40, 56); }
void lop(const uint8_t *s, uint32_t n, uint8_t *d) { uint32_t m = n - 1; for (uint32_t i = 0; i < m; i++) d[i] = s[i]; }
uint32_t pick(const uint8_t *s, uint32_t n, uint32_t k) { return k < n - 1 ? s[k] : 0; }
uint32_t skip(const uint8_t *s, uint32_t n, uint32_t k) { return k + 3 < n ? s[k + 3] : 0; }
uint32_t join(const uint8_t *a, uint32_t n, const uint8_t *b, uint32_t m, uint32_t k) { return k < n ? a[k] : k - n < m ? b[k - n] : 0; }
uint32_t turned(const uint8_t *s, uint32_t n, uint32_t k) { return k < n ? s[k] ^ 0x21 : 0; }
static NI uint32_t len0(const uint8_t *s) { uint32_t i = 0; while (s[i]) i++; return i; }
uint32_t both(const uint8_t *a, const uint8_t *b) { return len0(a) + len0(b); }
uint32_t late(const uint8_t *s) { uint32_t i = 2; while (s[i]) i++; return i; }
static NI uint32_t acc(const uint8_t *s, uint32_t n) { uint32_t r = 0; for (uint32_t i = 0; i < n; i++) r = r * 3 + s[i]; return r; }
uint32_t folds(const uint8_t *s) { return acc(s, 2) + acc(s + 2, 2) + acc(s + 4, 2) + acc(s + 6, 2) + acc(s + 8, 2) + acc(s + 10, 2); }

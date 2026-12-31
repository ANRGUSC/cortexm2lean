/* Own loops of the independent review of pull request 27. Scratch, not for merging. */
#include <stdint.h>
typedef volatile uint8_t vb;
uint32_t drain(vb *l, uint8_t f) { uint32_t s = 0; do { *l = *l - 1; s += 3; } while (*l != f); return s; }
uint32_t drain2(vb *l, uint8_t f) { uint32_t s = 0; do { *l = *l - 2; s += 3; } while (*l != f); return s; }
uint32_t drain_top(vb *l, uint8_t f) { uint32_t s = 0; while (*l != f) { *l = *l - 1; s += 3; } return s; }
uint32_t wide(vb *l, uint32_t n) { uint32_t s = 0; do { *l = *l + 1; s += 3; } while (*l != n); return s; }
uint32_t over(uint32_t x) { static volatile uint32_t u; u = x; do { u = u + 1; } while ((uint8_t)u != ((vb *)&u)[1]); return u; }
uint32_t alias(vb *t, uint32_t k, uint8_t n) { uint32_t s = 0; do { t[0] = t[0] + 1; t[k] = 7; s += 3; } while (t[0] != n); return s; }
uint32_t pace(vb *c, vb *e) { uint32_t s = 0; do { *c = *c + 1; *e = *e + 1; s += 3; } while (*c != *e); return s; }
uint32_t chase(vb *c, vb *e) { uint32_t s = 0; do { *c = *c + 1; *e = *e + 2; s += 3; } while (*c != *e); return s; }
uint32_t flipback(vb *c, uint8_t n) { uint32_t s = 0; do { *c = *c + 1; s += 3; *c = *c ^ 1; } while (*c != n); return s; }
uint32_t climb(vb *l, uint8_t f) { uint32_t s = 0; do { *l = *l + 1; s += 3; } while (*l != f); return s; }
uint32_t climb2(vb *l, uint8_t f) { uint32_t s = 0; do { *l = *l + 2; s += 3; } while (*l != f); return s; }
uint32_t near(vb *t) { uint32_t s = 0; do { t[0] = t[0] + 1; s += 3; } while (t[0] != t[1]); return s; }
uint32_t near_move(vb *t) { uint32_t s = 0; do { t[0] = t[0] + 1; t[1] = t[1] + 1; s += 3; } while (t[0] != t[1]); return s; }

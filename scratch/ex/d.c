/* Own functions that divide, not for merging in this form. */
#include <stdint.h>
/* Sweets for child i when the bag is shared out as evenly as possible: the first ones get the rest. */
uint32_t sweets(uint32_t bag, uint32_t children, uint32_t i) { return bag / children + (i < bag % children); }
/* A signed balance split over some accounts, towards zero; what is left over keeps the sign. */
void settle(int32_t balance, int32_t accounts, int32_t *out) { out[0] = balance / accounts; out[1] = balance % accounts; }
/* Bucket of a hash value. */
uint32_t bucket(uint32_t hash, uint32_t buckets) { return hash % buckets; }
/* Litres for 100 km, 0 if the car has not moved. */
uint32_t usage(uint32_t ml, uint32_t hm) { return hm == 0 ? 0 : ml / hm; }
/* Controls with few quotients: egg boxes of a dozen, hours and minutes of a day, seats in rows of nine. */
uint32_t dozens(uint8_t eggs) { return eggs / 12u; }
uint32_t clock24(uint16_t min) { return (min / 60u) << 8 | min % 60u; }
uint32_t rows9(uint16_t seats) { return seats / 9u * 2u + (seats % 9u != 0); }
/* Few quotients by an unknown divisor: shelves for books, and the same for two rooms. */
uint32_t shelves(uint8_t books, uint8_t per) { return (uint32_t)books / per; }
uint32_t rooms(uint8_t a, uint8_t b, uint8_t per) { return (uint32_t)a / per + (uint32_t)b / per; }
/* A constant divisor: lockers in blocks of five, with the place in the block mirrored by an exclusive or; and a scaled quotient that may be too large. */
uint32_t locker(uint32_t n) { uint32_t r = n % 5u; return n / 5u * 2u + (r ? r ^ 6u : 0); }
uint32_t octets(uint32_t n) { uint32_t q = n / 7u; return q >> 29 ? 0 : q * 8u + 1u; }
/* The storey of a height in centimetres; below the ground it is negative: 1 cm below is storey -1. */
int32_t storey(int32_t cm, uint8_t per) { int32_t s = cm / per; if (cm < 0 && s * per != cm) s--; return s; }
/* A debt shared out, towards zero. */
int32_t quota(int32_t cents, int32_t people) { return cents / people; }

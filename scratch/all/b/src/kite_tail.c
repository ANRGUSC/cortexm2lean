/* Kite: dye of each bow on the tail; the reel number picks the line price. */
#ifdef __clang__
#define ONE_ROUND _Pragma("clang loop unroll(disable)")
#else
#define ONE_ROUND
#endif

static __attribute__((noinline)) unsigned int kite_line(unsigned int reel)
{
    unsigned int grade = reel & 7u;

    if (grade == 0)
        return 94;
    if (grade == 5u)
        return 223;
    return 161;
}

unsigned int kite_tail(unsigned int bows, unsigned int wind,
                       unsigned int reel, unsigned char *tail)
{
    unsigned int dye, i;

    if (wind < 12u)
        dye = 0x1D;                 /* breeze */
    else if (wind < 45u)
        dye = 0xA2;                 /* fresh */
    else
        dye = 0x74;                 /* gale */
    ONE_ROUND
    for (i = 0; i < bows; i++)
        tail[i] = (unsigned char)((reel + 3u * i) ^ dye);
    return kite_line(reel);
}

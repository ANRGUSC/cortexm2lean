/* Jam: crate = 4 * jars + jar size; each label is inked for the season. */
#ifdef __clang__
#define ONE_ROUND _Pragma("clang loop unroll(disable)")
#else
#define ONE_ROUND
#endif

static __attribute__((noinline)) unsigned int jam_size(unsigned int crate)
{
    return crate & 3u;
}

unsigned int jam_shelf(unsigned int crate, unsigned int season,
                       const unsigned char *plain, unsigned char *label)
{
    unsigned int jars = crate >> 2, ink, size, i;

    if (season < 4u)
        ink = 0x35;                 /* strawberry */
    else if (season < 19u)
        ink = 0xC6;                 /* plum */
    else
        ink = 0x5B;                 /* quince */
    ONE_ROUND
    for (i = 0; i < jars; i++)
        label[i] = (unsigned char)(plain[i] ^ ink);
    size = jam_size(crate);
    if (size < 2u) {
        if (size == 0)
            return 212;
        return 47;
    }
    if (size == 2u)
        return 139;
    return 6;
}

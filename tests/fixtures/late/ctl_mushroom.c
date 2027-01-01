/* Mushrooms: first one in the basket wider than least, scored by weather. */
#ifdef __clang__
#define ONE_ROUND _Pragma("clang loop unroll(disable)")
#else
#define ONE_ROUND
#endif

unsigned int ctl_mushroom(const unsigned char *width, unsigned int least,
                          unsigned int rain, unsigned int moon)
{
    unsigned int score = 211, i;

    if (rain < 6u)
        score = 37;
    ONE_ROUND
    for (i = 0; i < 16u; i++) {
        if (width[i] > least) {
            if (moon >= 15u)
                return score + i + 90u;
            return score + i + 13u;
        }
    }
    return score;
}

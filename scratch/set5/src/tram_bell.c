/* Tram: ride = 8 * stops + ticket kind; bell tones are raised by zone. */
#ifdef __clang__
#define ONE_ROUND _Pragma("clang loop unroll(disable)")
#else
#define ONE_ROUND
#endif

static __attribute__((noinline)) unsigned int tram_ticket(unsigned int ride)
{
    return ride & 7u;
}

unsigned int tram_bell(unsigned int ride, unsigned int zone,
                       const unsigned char *tone, unsigned char *bell)
{
    unsigned int stops = ride >> 3, lift, fare, kind, i;

    if (zone == 0) {                /* old town */
        lift = 9;
        fare = 130;
    } else if (zone < 7u) {         /* ring */
        lift = 52;
        fare = 175;
    } else if (zone < 60u) {        /* suburbs */
        lift = 117;
        fare = 31;
    } else {                        /* airport */
        lift = 203;
        fare = 248;
    }
    ONE_ROUND
    for (i = 0; i < stops; i++)
        bell[i] = (unsigned char)(tone[i] + lift);
    kind = tram_ticket(ride);
    if (kind == 0)
        return fare + 14u;
    if (kind < 5u)
        return fare + 83u;
    if (kind == 5u)
        return fare + 201u;
    return fare + 2u;
}

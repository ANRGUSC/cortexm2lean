#include <stdint.h>

/* Board game: the move count plus even bonuses, so that the parity of the
   score still tells whose turn it is. */
uint32_t board_turn(uint32_t moves, uint32_t pawns, uint32_t die,
                    uint32_t cards, uint32_t coins, uint32_t rank)
{
    uint32_t score = moves;
    if (pawns > 4u)   score += 2u;
    if (die == 6u)    score += 4u;
    if (cards < 3u)   score += 6u;
    if (coins >= 10u) score += 8u;
    if (rank != 0u)   score += 10u;
    return score;
}

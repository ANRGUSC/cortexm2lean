/* Functions of a ferry that need the start values of the image's writable data, for tests/test_prove.py. Written for these tests.
   `python3 build.py` builds the ELFs. */

/* free_seats: `seats` is initialised, `aboard` starts at zero, and `ropes` shares the section of `seats` although no code names it. So the
   start data has more bytes than the function reaches. The first call returns 9, the second one 8. */
unsigned seats = 9;
unsigned ropes[3] = {4, 4, 6};
unsigned aboard;
unsigned free_seats(void) { unsigned r = seats - aboard; aboard = aboard + 1; return r; }

/* crossing_time: one parameter, as the row driver bench/prove.py needs it. The first crossing takes 12 minutes more than the wait. */
unsigned minutes = 12;
unsigned crossing_time(unsigned wait) { unsigned r = wait + minutes; minutes = 15; return r; }

/* ramp_state: a byte in .data and a word in .bss, three bytes apart. The importer joins the two into one range, and those three bytes
   are in no section. */
unsigned char ramp = 2;
unsigned cars;
unsigned ramp_state(void) { unsigned r = ramp + cars; cars = 1; return r; }

/* An ELF without a usable list of start data: `berth` is thread-local, in a writable section of its own, and no code names it.
   depth_after_sounding writes the global first, so it holds for any start data. depth_below_keel needs its start value. */
#ifdef LOCAL
_Thread_local unsigned berth = 3;
#endif
unsigned depth = 6;
unsigned depth_after_sounding(unsigned x) { *(volatile unsigned *)&depth = x; return *(volatile unsigned *)&depth + 1; }
unsigned depth_below_keel(unsigned x) { unsigned r = x + depth; depth = 2; return r; }

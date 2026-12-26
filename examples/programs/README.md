# Programs that talk to a host through a mailbox

`echo` is the tool of [sbase](https://github.com/michaelforney/sbase) at commit b30fb56804bfed69b45ef0e944d2e029e4d26258 (MIT, see
`echo/src/LICENSE`). `echo/src` has its unchanged files `echo.c`, `eprintf.c`, `fshut.c` and `putword.c`. The images also hold the small C runtime of
the shared program set (startup code, mailbox, unbuffered stdio, string functions). That runtime is not in this repository yet, so
the ELF files can't be rebuilt from here. They were built with clang and lld 18.1.3 at `-Os`.

| File | Content |
|---|---|
| `echo.v6m.elf`, `echo.v7m.elf` | the linked images for ARMv6-M and ARMv7-M |
| `ImageV6m.lean`, `CodeV6m.lean`, same for `V7m` | their bytes, and the instructions that `echo` reaches |
| `Spec.lean` | strings, output and mailbox in memory, and `echo`, the function that the output has to be |
| `FunctionsV6m.lean`, `MainV6m.lean`, `ProofV6m.lean` | contracts of the functions, `main`, and the program from reset |
| `ProofV7m.lean` | the same for ARMv7-M |

What the theorems say is in [docs/embedded.md](../../docs/embedded.md).

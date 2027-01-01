# Install and use

You need Python 3.11 or later and [elan](https://lean-lang.org/install/), which fetches the Lean version of `lean-toolchain` by
itself. On Ubuntu 24.04, `sudo apt-get install elan` is enough. The CI job `clean-install` runs the commands of the README's
quick start and of this page on a new machine.

## The command

`pip install git+https://github.com/ANRGUSC/cortexm2lean` gives you `cortexm2lean`:

| Command | What it does |
|---|---|
| `setup` | builds the Lean library once, in `~/.cache/cortexm2lean/<version>` (or `CORTEXM2LEAN_HOME`), about half a minute |
| `doctor` | checks Lean, the Python packages and the library |
| `example DIR` | copies a small ELF with its signature and contract |
| `inspect ELF --profile P` | shows what the entry point can reach: functions, instruction forms, data, indirect calls |
| `import ELF --profile P -o Image.lean` | writes that code as a Lean value with the hash of the ELF |
| `check Image.lean ELF` | compares the two byte by byte, with a reader that shares no code with `import` |
| `prove ...` | proves that the entry function meets a contract ([how](proofs.md)) |

`P` is `armv6m` or `armv7m`. The function to prove is the entry point of a linked ELF that still has its symbols
(`ld.lld -e my_function -u my_function`). The exit code is 0 only if Lean accepted the theorem. `prove` prints one of these:

- `unconditional`: proved for all inputs of the contract, under the [assumptions](cohort.md#the-call-contract) of every call.
  Show yourself that some input meets the precondition, as the theorem `witness` in the example contract does. `prove` doesn't check it.
- `start-data`: proved with one premise, that every writable section of the ELF holds its start values at the call. The exit code is 1.
- `conditional`: proved for the start values of the globals that the function reaches only. The exit code is 1.
- `contradicted`: Lean checked that the code breaks the contract on some input.
- `inconclusive`: no result, with the cause. This says nothing about the code.
- `unsupported`: the ELF was refused, with the reason.

## The Lean library in your own project

Copy this repository's `lean-toolchain`, and add the library to your `lakefile.toml`:

<!-- file: lakefile.toml -->
```toml
name = "my_firmware"
defaultTargets = ["Firmware"]

[[require]]
name = "cortexm2lean"
git = "https://github.com/ANRGUSC/cortexm2lean"
rev = "main"

[[lean_lib]]
name = "Firmware"
globs = ["Firmware.+"]
```

Import the ELF and put the contract next to it:

<!-- commands -->
```sh
mkdir -p Firmware
cortexm2lean import demo/clamp_u32.elf --profile armv7m --signature demo/clamp_u32.json --namespace Firmware.Image -o Firmware/Image.lean
cp demo/clamp_u32.lean Firmware/Contract.lean
```

<!-- file: Firmware/Clamp.lean -->
```lean
import CortexM.Prove
import Firmware.Image
import Firmware.Contract
open CortexM.Machine

theorem clamp_correct : MeetsContract Firmware.Image.image Firmware.Image.signature clamp_u32.contract := by
  prove_contract

#print axioms clamp_correct
```

`lake build` checks the theorem. Run `cortexm2lean check Firmware/Image.lean demo/clamp_u32.elf` in your own CI, so that the
Lean value and the ELF stay the same.

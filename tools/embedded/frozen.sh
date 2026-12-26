#!/bin/sh
# Prove the frozen contracts of the board programs and of echo from the public theorems.
# usage: frozen.sh PROGRAMS_DIR PRIVATE_DIR    (needs lake and python3; run `lake build Stm32 Programs` first)
# PROGRAMS_DIR holds lean/CC2LeanCortex.lean and programs/development/CD1, CD2 with Contract.lean and
# entry.json. PRIVATE_DIR holds connect_cd1.lean and connect_cd2.lean, which derive those contracts from
# `Blinky.blinky` and `Systick.systick`, and connect_pd1.lean for `echo`. Neither is public, so nothing from there is in this repository.
set -e
repo=$(cd "$(dirname "$0")/../.." && pwd); src=$(cd "$1" && pwd); mkdir -p "$2"; work=$(cd "$2" && pwd)
cd "$repo"
one() { # program, example
  p=$src/programs/development/$1; w=$work/$1
  [ -f "$work/connect_$3.lean" ] || { echo "$1: no connection file"; return 0; }
  mkdir -p "$w"; cp "$src/lean/CC2LeanCortex.lean" "$p/Contract.lean" "$w/"
  sha=$(python3 -c "import json,sys; print(json.load(open(sys.argv[1]))['platforms']['cortexm']['sha256'])" "$p/entry.json")
  echo "$sha  examples/stm32/$2/$2.elf" | sha256sum -c -
  python3 tools/embedded/image.py --check "examples/stm32/$2/Image.lean" "examples/stm32/$2/$2.elf"
  sed "s/\"SHA\"/\"$sha\"/" "$work/connect_$3.lean" > "$w/Connect.lean"
  P=$(lake env printenv LEAN_PATH):$w
  LEAN_PATH=$P lake env sh -c "LEAN_PATH=$P lean -R $w -o $w/CC2LeanCortex.olean $w/CC2LeanCortex.lean &&
    LEAN_PATH=$P lean -R $w -o $w/Contract.olean $w/Contract.lean &&
    LEAN_PATH=$P lean $w/Connect.lean" | tee "$w/result.txt"
  grep -q "depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$w/result.txt"
  ! grep -qE "sorryAx|ofReduceBool|_native|error" "$w/result.txt"
  echo "$1 proved for $sha"
}
one CD1 blinky cd1
one CD2 systick cd2
echo_() { # profile, namespace, theorem
  p=$src/programs/development/PD1; w=$work/PD1_$1
  mkdir -p "$w"; cp "$src/lean/CC2LeanProgram.lean" "$p/Contract.lean" "$w/"
  elf=examples/programs/echo/echo.$1.elf
  cmp "$p/final/PD1.cortexm_$1.elf" "$elf"
  python3 tools/embedded/image.py --check "examples/programs/echo/Image$2.lean" "$elf"
  sha=$(sha256sum "$elf" | cut -d' ' -f1)
  sed "s/\"SHA\"/\"$sha\"/; s/echo.PROOF/echo.Proof$2/; s/NS\./Echo$2./g; s/THEOREM/echo_$1/; s/PROFILE/$1/g" "$work/connect_pd1.lean" > "$w/Connect.lean"
  P=$(lake env printenv LEAN_PATH):$w
  LEAN_PATH=$P lake env sh -c "LEAN_PATH=$P lean -R $w -o $w/CC2LeanProgram.olean $w/CC2LeanProgram.lean &&
    LEAN_PATH=$P lean -R $w -o $w/Contract.olean $w/Contract.lean &&
    LEAN_PATH=$P lean $w/Connect.lean" | tee "$w/result.txt"
  grep -q "PD1_holds' depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$w/result.txt"
  ! grep -qE "sorryAx|ofReduceBool|_native|error" "$w/result.txt"
  echo "PD1 on $1 proved for $sha"
}
echo_ v7m V7m
echo_ v6m V6m

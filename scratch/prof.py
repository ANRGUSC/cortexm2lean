"""Measurement only, not for merging: put clocks around the prover's functions. The events go to the file CMPROF; prof2.py adds them up."""
import re, sys, pathlib
P = pathlib.Path('CortexM/Prove')
var = sys.argv[1]
def sub(f, a, b, n=1):
    t = (P / f).read_text()
    if t.count(a) < 1: print('no place for a clock:', f, a[:50]); return
    (P / f).write_text(t.replace(a, b, n))
sub('Values.lean', '/-- Debug output, to the file', '''initialize profEv : IO.Ref (Array (UInt64 × String × Nat × Bool)) ← IO.mkRef #[]
def timed {m : Type → Type} {α : Type} [Monad m] [MonadFinally m] [MonadLiftT BaseIO m] (n : String) (act : m α) : m α := do
  let tid ← (IO.getTID : BaseIO _)
  let t ← (IO.monoNanosNow : BaseIO _)
  (profEv.modify (·.push (tid, n, t, true)) : BaseIO _)
  try act finally
    let t ← (IO.monoNanosNow : BaseIO _)
    (profEv.modify (·.push (tid, n, t, false)) : BaseIO _)

/-- Debug output, to the file''')
def clock(f, name, label=None):
    t = (P / f).read_text(); label = label or name
    m = re.search(r'(?:def |\n  )' + re.escape(name) + r' [^\n]*?', t)
    m = m and re.compile(r':= (?=(?:g\.withContext )?do\n)').search(t, m.start())
    if not m: print('no place for a clock:', f, name); return
    (P / f).write_text(t[:m.end()] + f'timed "{label}" <| ' + t[m.end():])
for f, ns in {'Drive.lean': ['omegaProve', 'decideP', 'decideTT', 'decideBounds', 'next', 'resolve', 'natFacts', 'boundsOf', 'evAbs', 'symLoad'],
              'TruthTac.lean': ['truthProve'], 'Exec.lean': ['normRegs', 'normC', 'normFlags', 'evC', 'sv'],
              'Main.lean': ['absorb', 'renorm', 'dropClosed', 'refuteFacts', 'splitFor', 'exponents', 'adopt', 'outList', 'prepare', 'solveValue', 'truth', 'wordStep',
                            'bitwise', 'refuteCases', 'clean', 'solveMout', 'solveList', 'omegaWords', 'oneIndex']}.items():
    for n in ns: clock(f, n)
M = 'Main.lean'
sub(M, 'elab "cm_post" : tactic => do', 'elab "cm_post" : tactic => timed "cm_post" do')
sub(M, 'elab "cm_solve" : tactic => do', 'elab "cm_solve" : tactic => timed "cm_solve" do')
sub(M, '(← stepWP g w)', '(← timed "step" (stepWP g w))')
sub(M, "  let (ty, h) := ShareCommon.shareCommon' (ty, h)\n", "  let (ty, h) ← timed \"iso share\" (do let r := ShareCommon.shareCommon' (ty, h); if r.1.isSort then return r else return r)\n")
sub(M, 'let h ← g.withContext <| mkAuxTheorem ty h (zetaDelta := true)', 'let h ← timed "iso theorem" (g.withContext <| mkAuxTheorem ty h (zetaDelta := true))')
sub(M, 'match ← IO.wait t with', 'match ← timed "wait for path" (IO.wait t) with')
sub(M, '    let finish (g : MVarId) : X Unit := do\n', '    let finish (g : MVarId) : X Unit := timed "leaf" do\n')
sub(M, 'let (_, st) ← try ((runAll finish g).run cx).run {}', 'let (_, st) ← try timed "run" (((runAll finish g).run cx).run {})')
sub(M, '    let ls ← loopStat.get\n', '''    if let some f := ← IO.getEnv "CMPROF" then
      let h ← IO.FS.Handle.mk f .append
      h.putStrLn s!"done {st.steps} {st.paths} {st.omegas}"
      for (a, n, t, b) in ← profEv.get do h.putStrLn s!"{a}|{n}|{t}|{if b then 1 else 0}"
      h.flush
    let ls ← loopStat.get
''')
if var == 'seq':
    sub(M, 'if (← get).inThread then return ← here', 'if (← get).inThread || true then return ← here')
c = pathlib.Path('tools/prove/core.py'); t = c.read_text()
t = t.replace('LIMIT_S, LIMIT_MB, CORES = 300,', 'LIMIT_S, LIMIT_MB, CORES = 700,').replace("f'-M{LIMIT_MB}', *args", "f'-M{LIMIT_MB}', '-Dprofiler=true', '-Dprofiler.threshold=1000000', *args")
c.write_text(t)

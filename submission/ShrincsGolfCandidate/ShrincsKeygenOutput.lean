import ShrincsGolfCandidate.ShrincsKeygenBounds
import ShrincsGolfCandidate.ShrincsSignWotsRecoveryStore

/-! The public-key output of the complete compiled key-generation run. -/
namespace ShrincsGolfCandidate.ShrincsKeygenOutput
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignWotsRecoveryStore (storedExpr storedExpr_eval)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

private theorem read_low :
    readMem {} ⟨none, 160⟩ ShrincsKeygenExit.output.res.st.mem =
      some (storedExpr 160 .x10, []) := by rfl

private theorem read_high :
    readMem {} ⟨none, 168⟩ ShrincsKeygenExit.output.res.st.mem =
      some (storedExpr 168 .x11, []) := by rfl

theorem output_low (s : MachineState) :
    (ShrincsKeygenExit.output.res.toState s).getMem 160 = s.getReg .x10 := by
  have h := Result.toState_getMem_of_read ShrincsKeygenExit.output.res s read_low
    (by simp [Oblig.all])
  change (ShrincsKeygenExit.output.res.toState s).getMem 160 =
    (storedExpr 160 .x10).eval s at h
  rw [h, storedExpr_eval]

theorem output_high (s : MachineState) :
    (ShrincsKeygenExit.output.res.toState s).getMem 168 = s.getReg .x11 := by
  have h := Result.toState_getMem_of_read ShrincsKeygenExit.output.res s read_high
    (by simp [Oblig.all])
  change (ShrincsKeygenExit.output.res.toState s).getMem 168 =
    (storedExpr 168 .x11).eval s at h
  rw [h, storedExpr_eval]

private theorem two_words (lo hi : Word) :
    BitVec.ofNat 128 (ShrincsRv.wordsToNat [lo, hi]) = hi ++ lo := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt lo.isLt, Nat.shiftLeft_eq]
  simp only [ShrincsRv.wordsToNat, Nat.mul_zero, Nat.add_zero, BitVec.toNat_ofNat]
  have hlo := lo.isLt
  have hhi := hi.isLt
  norm_num at hlo hhi ⊢
  omega

theorem output_buffer (s : MachineState) :
    readBuffer (ShrincsKeygenExit.output.res.toState s) 160 16 =
      s.getReg .x11 ++ s.getReg .x10 := by
  change readBuffer (ShrincsKeygenExit.output.res.toState s) (160 : Word).toNat (8*2) = _
  rw [readBuffer_eq_words _ (160 : Word) 2 (by decide) (by decide)]
  change BitVec.ofNat 128 (wordsToNat
    [(ShrincsKeygenExit.output.res.toState s).getMem 160,
     (ShrincsKeygenExit.output.res.toState s).getMem 168]) = _
  rw [output_low, output_high, two_words]

theorem terminal_buffer (s : MachineState) :
    readBuffer (ShrincsKeygenExit.terminalState s) 160 16 =
      s.getReg .x11 ++ s.getReg .x10 := by
  exact output_buffer s

private theorem run_output (hash : Hash) (sub : Submission) (p : Program)
    (input : Input sub.sizes p) :
    (evalWithAnswerFn hash (sub.run p input)).output =
      let e := evalWithAnswerFn hash (execute (sub.image p) CYCLE_LIMIT (initialState sub p input))
      if e.exit = .success then some (readOutput sub.sizes sub.layout p e.state) else none := by
  simp only [Submission.run, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

/-- The machine returns the two root words produced by its recursive tree call. -/
theorem keygen_output (hash : Hash) (sk : SecretKey) :
    (evalWithAnswerFn hash (ShrincsMachine.submission.run .keygen sk)).output =
      let root := ShrincsKeygenTerminal.tree hash (initialState ShrincsMachine.submission .keygen sk)
      some (root.getReg .x11 ++ root.getReg .x10) := by
  rw [run_output]
  change (let e := evalWithAnswerFn hash (execute ShrincsMachine.keygenImage CYCLE_LIMIT
    (initialState ShrincsMachine.submission .keygen sk))
    if e.exit = .success then some (readBuffer e.state 160 16) else none) = _
  rw [ShrincsKeygenBounds.execution]
  change some (readBuffer (ShrincsKeygenExit.terminalState _) 160 16) = _
  rw [terminal_buffer]

end ShrincsGolfCandidate.ShrincsKeygenOutput
#print axioms ShrincsGolfCandidate.ShrincsKeygenOutput.keygen_output

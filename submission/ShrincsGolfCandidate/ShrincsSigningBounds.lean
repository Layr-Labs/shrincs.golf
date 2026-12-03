import ShrincsGolfCandidate.ShrincsSignLayerTermination
import ShrincsGolfCandidate.ShrincsSignLayerEntry

/-! Uniform signing resource bounds from the real program entry through HALT. -/
namespace ShrincsGolfCandidate.ShrincsSigningBounds
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem execute_entry (hash : Hash) (s : MachineState) (fuel : Nat) :
    ∃ r : Execution,
      evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+2805939133)
        (ShrincsSignEntry.entry.toState s 4096)) = r ∧
      r.exit = .success ∧ r.cycles ≤ 3809275564 ∧ r.compressions ≤ 3329594 := by
  generalize htdef : ShrincsSignForsRecovery.recovery hash (ShrincsSignForsRecovery.afterGeneration hash s) = t
  have ht := ShrincsSignForsRecoveryLoop.ten_bounds hash
    (ShrincsSignForsRecovery.prepare.res.toState (ShrincsSignForsRecovery.afterGeneration hash s))
  change (ShrincsSignForsRecovery.recovery hash (ShrincsSignForsRecovery.afterGeneration hash s)).steps ≤ 147328 ∧
    (ShrincsSignForsRecovery.recovery hash (ShrincsSignForsRecovery.afterGeneration hash s)).cycles ≤ 187992 at ht
  rw [htdef] at ht
  generalize hudef : ShrincsSignForsRecovery.result hash s = u
  have hu := ShrincsSignLayerEntry.invariant hash s
  rw [hudef] at hu
  have he := ShrincsSignForsRecovery.execute_entry hash s (fuel+1182574880)
  rw [htdef, hudef] at he
  rw [show fuel+1182574880+1623364253 = fuel+2805939133 by omega] at he
  obtain ⟨r,hr,hx,hc,hb⟩ := ShrincsSignLayerTermination.finish hash 5 0 u
    (by decide) (by decide) (by decide) hu (fuel+147328-t.steps)
  rw [show fuel+1182574880+147328-t.steps = (fuel+147328-t.steps)+236514972*5+20 by omega] at he
  refine ⟨r.charge (t.cycles+2180879907) 1865214,
    he.trans (congrArg (fun r : Execution => r.charge (t.cycles+2180879907) 1865214) hr), hx, ?_, ?_⟩
  · change (t.cycles+2180879907)+r.cycles ≤ 3809275564
    omega
  · change 1865214+r.compressions ≤ 3329594
    omega

private theorem entry_eq (s : MachineState) (hp : s.pc = 4096) (hsp : s.getReg .x2 = 16777216) :
    ShrincsSignEntry.entry.toState s 4096 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | rfl
  · exact hp.symm

theorem execution (hash : Hash) (input : Input ShrincsMachine.submission.sizes .sign) :
    ∃ r : Execution,
      evalWithAnswerFn hash (execute ShrincsMachine.signImage CYCLE_LIMIT
        (initialState ShrincsMachine.submission .sign input)) = r ∧
      r.exit = .success ∧ r.cycles ≤ 3809275564 ∧ r.compressions ≤ 3329594 := by
  have h := execute_entry hash (initialState ShrincsMachine.submission .sign input) (CYCLE_LIMIT-2805939133)
  rw [Nat.sub_add_cancel (by decide : 2805939133 ≤ CYCLE_LIMIT)] at h
  have hp : (initialState ShrincsMachine.submission .sign input).pc = 4096 := by
    rcases input with ⟨sk,msg⟩
    simp [initialState, inputBuffers, MachineState.pc_writeBytesAsWords, initialMachine]
  rw [entry_eq _ hp rfl] at h
  exact h

private theorem run_cycles (hash : Hash) (sub : Submission) (p : Program) (input : Input sub.sizes p) :
    (evalWithAnswerFn hash (sub.run p input)).cycles =
      (evalWithAnswerFn hash (execute (sub.image p) CYCLE_LIMIT (initialState sub p input))).cycles := by
  simp only [Submission.run, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem run_blocks (hash : Hash) (sub : Submission) (p : Program) (input : Input sub.sizes p) :
    (evalWithAnswerFn hash (sub.run p input)).compressions =
      (evalWithAnswerFn hash (execute (sub.image p) CYCLE_LIMIT (initialState sub p input))).compressions := by
  simp only [Submission.run, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem run_bounds (hash : Hash) (input : Input ShrincsMachine.submission.sizes .sign) :
    (evalWithAnswerFn hash (ShrincsMachine.submission.run .sign input)).cycles ≤ 3809275564 ∧
    (evalWithAnswerFn hash (ShrincsMachine.submission.run .sign input)).compressions ≤ 3329594 := by
  obtain ⟨r,hr,_,hc,hb⟩ := execution hash input
  have hrc := congrArg (fun e : Execution => e.cycles) hr
  have hrb := congrArg (fun e : Execution => e.compressions) hr
  exact ⟨((run_cycles hash ShrincsMachine.submission .sign input).trans hrc).le.trans hc,
    ((run_blocks hash ShrincsMachine.submission .sign input).trans hrb).le.trans hb⟩

theorem compression_bound (hash : Hash) (input : Input ShrincsMachine.submission.sizes .sign) :
    (evalWithAnswerFn hash (ShrincsMachine.submission.run .sign input)).compressions ≤
      ShrincsContract.blockLimit .sign :=
  Nat.le_trans (run_bounds hash input).2 (by decide)

theorem termination (hash : Hash) (input : Input ShrincsMachine.submission.sizes .sign) :
    (evalWithAnswerFn hash (ShrincsMachine.submission.run .sign input)).cycles < CYCLE_LIMIT :=
  Nat.lt_of_le_of_lt (run_bounds hash input).1 (by decide)

end ShrincsGolfCandidate.ShrincsSigningBounds
#print axioms ShrincsGolfCandidate.ShrincsSigningBounds.compression_bound
#print axioms ShrincsGolfCandidate.ShrincsSigningBounds.termination

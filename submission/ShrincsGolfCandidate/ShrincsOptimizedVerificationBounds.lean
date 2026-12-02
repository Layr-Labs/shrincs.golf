import ShrincsGolfCandidate.ShrincsVerificationCycles
import ShrincsGolfCandidate.LegacyGolfBridge
import ShrincsGolfCandidate.ShrincsLegacyKeygenHashReturn

/-!
# Correlated costs for the optimized verifier

The WOTS helper's ordinary work is bounded per actual chain hash. Keeping that
count in the bound permits the historical HASH price to be replaced by the
trusted price without subtracting the maximum block count from an unrelated
maximum cycle count.
-/

namespace ShrincsGolfCandidate.ShrincsOptimizedVerificationBounds
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- The optimized WOTS helper, its call, and loop advance cost at most 403
historical cycles for each hash that is actually executed. -/
theorem chain_cycles (hash : Hash) (n i : Nat) (s : MachineState)
    (h : i+n ≤ 15) :
    (ShrincsWotsChainLoop.run hash n i s).cycles ≤ 403*n := by
  induction n generalizing i s with
  | zero => simp [ShrincsWotsChainLoop.run]
  | succ n ih =>
    have hi : i < 15 := by omega
    have hr := ih (i+1) (ShrincsWotsChainLoop.nextState hash s ⟨i, hi⟩) (by omega)
    have hc := ShrincsWotsChainLoop.costs ⟨i, hi⟩
    simp only [ShrincsWotsChainLoop.run, dif_pos hi]
    omega

/-- Fixed load/store work is charged per digit; hash work follows the actual
remaining chain lengths, including zero-length chains. -/
theorem wots_cycles (hash : Hash) (n i : Nat) (s : MachineState)
    (hs : ShrincsWotsOuterInvariant.Invariant i s) (h : i+n ≤ 35) :
    (ShrincsWotsOuterLoop.run hash n i s hs).cycles ≤
      403*(ShrincsWotsOuterLoop.run hash n i s hs).blocks+42*n := by
  induction n generalizing i s with
  | zero => simp [ShrincsWotsOuterLoop.run]
  | succ n ih =>
    have hi : i < 35 := by omega
    let j : Fin 35 := ⟨i, hi⟩
    have hr := ih (i+1) (ShrincsWotsIteration.next hash s j (hs.digits j))
      (ShrincsWotsOuterInvariant.next_invariant hash s j hs) (by omega)
    have hd := (ShrincsWotsLoadedChain.digit s j (hs.digits j)).isLt
    have ht := chain_cycles hash
      (15-(ShrincsWotsLoadedChain.digit s j (hs.digits j)).val)
      (ShrincsWotsLoadedChain.digit s j (hs.digits j)).val
      (ShrincsWotsChainExecution.branchState (ShrincsWotsLoadedChain.loaded s j)
        (ShrincsWotsLoadedChain.digit s j (hs.digits j))) (by omega)
    change (ShrincsWotsIteration.trace hash s j (hs.digits j)).cycles ≤
      403*(15-(ShrincsWotsLoadedChain.digit s j (hs.digits j)).val) at ht
    simp only [ShrincsWotsOuterLoop.run, dif_pos hi]
    dsimp only [j] at hr ht
    omega

theorem layer_chains_cycles (hash : Hash) (s : MachineState) (i : Fin 5) :
    (ShrincsLayerChains.trace hash s i).cycles ≤
      403*(ShrincsLayerChains.trace hash s i).blocks+1470 :=
  wots_cycles hash 35 0 (ShrincsLayerChains.prepared s i)
    (ShrincsLayerPrepare.outer_invariant s i) (by decide)

/-- Existing conservative bounds cover all non-WOTS work in each layer. -/
theorem layer_cycles (hash : Hash) (s : MachineState) (i : Fin 5) :
    (ShrincsLayerIteration.trace hash s i).cycles ≤
      403*(ShrincsLayerIteration.trace hash s i).blocks+25245 := by
  have hw := layer_chains_cycles hash s i
  have ha := ShrincsXmssAuthExecution.bounds hash (ShrincsLayerExecution.compressed hash s i)
  dsimp only [ShrincsLayerIteration.trace]
  omega

theorem hypertree_cycles (hash : Hash) (n i : Nat) (s : MachineState)
    (h : i+n ≤ 5) :
    (ShrincsHypertreeLoop.run hash n i s).cycles ≤
      403*(ShrincsHypertreeLoop.run hash n i s).blocks+25245*n := by
  induction n generalizing i s with
  | zero => simp [ShrincsHypertreeLoop.run]
  | succ n ih =>
    have hi : i < 5 := by omega
    have ht := layer_cycles hash s ⟨i, hi⟩
    have hr := ih (i+1) (ShrincsLayerIteration.trace hash s ⟨i, hi⟩).state (by omega)
    simp only [ShrincsHypertreeLoop.run, dif_pos hi]
    omega

theorem hypertree_result_cycles (hash : Hash) (s : MachineState) :
    (ShrincsHypertreeTerminal.result hash s).cycles ≤
      403*(ShrincsHypertreeTerminal.result hash s).compressions+126315 := by
  have h := hypertree_cycles hash 5 0 (ShrincsHypertreeEntry.setup.res.toState s) (by decide)
  change (ShrincsHypertreeEntry.trace hash s).cycles ≤
    403*(ShrincsHypertreeEntry.trace hash s).blocks+126225 at h
  change (ShrincsHypertreeEntry.trace hash s).cycles+90 ≤
    403*(ShrincsHypertreeEntry.trace hash s).blocks+126315
  omega

theorem result_cycles (hash : Hash) (message : Message) (pk : PublicKey)
    (sig : Bytes 5776) :
    (ShrincsVerifyTerminal.result hash message pk sig).cycles ≤
      403*(ShrincsVerifyTerminal.result hash message pk sig).compressions+326518 := by
  have hf := ShrincsForsLoopExecution.ten_bounds hash
    (ShrincsVerifyBody.forsStart hash message pk sig)
  have ht := hypertree_result_cycles hash
    (ShrincsForsExecution.result hash (ShrincsVerifyBody.forsStart hash message pk sig))
  change (ShrincsVerifyBody.forsTrace hash message pk sig).steps ≤ 145080 ∧
    (ShrincsVerifyBody.forsTrace hash message pk sig).cycles ≤ 186940 at hf
  change (ShrincsVerifyBody.forsTrace hash message pk sig).cycles+5266+
      (ShrincsHypertreeTerminal.result hash
        (ShrincsForsExecution.result hash (ShrincsVerifyBody.forsStart hash message pk sig))).cycles ≤
    403*(145+(ShrincsHypertreeTerminal.result hash
      (ShrincsForsExecution.result hash (ShrincsVerifyBody.forsStart hash message pk sig))).compressions)+326518
  omega

/-- A universal bound correlated with this exact run's compression count. -/
theorem legacy_run_cycles (hash : Hash)
    (input : Input ShrincsMachine.submission.sizes .verify) :
    (evalWithAnswerFn hash (LegacyGolf.Submission.run ShrincsMachine.submission .verify input)).cycles ≤
      403*(evalWithAnswerFn hash
        (LegacyGolf.Submission.run ShrincsMachine.submission .verify input)).compressions+326518 := by
  rcases input with ⟨message, pk, sig⟩
  simp only [LegacyGolf.Submission.run, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  change (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage CYCLE_LIMIT
      (initialState ShrincsMachine.submission .verify (message, pk, sig)))).cycles ≤
    403*(evalWithAnswerFn hash (execute ShrincsMachine.verifyImage CYCLE_LIMIT
      (initialState ShrincsMachine.submission .verify (message, pk, sig)))).compressions+326518
  rw [ShrincsVerificationCycles.execution]
  exact result_cycles hash message pk sig

/-- The trusted price is applied to the same run and the same block count. -/
theorem current_run_bounds (hash : Hash)
    (input : Input ShrincsMachine.submission.sizes .verify) :
    (evalWithAnswerFn hash (ShrincsGolf.Submission.run ShrincsMachine.submission .verify input)).cycles
      ≤ 994063 ∧
    (evalWithAnswerFn hash (ShrincsGolf.Submission.run ShrincsMachine.submission .verify input)).compressions
      ≤ 2865 := by
  have hl := legacy_run_cycles hash input
  have hb := (ShrincsVerificationCycles.run_bounds hash input).2
  have he := congrArg (evalWithAnswerFn hash)
    (LegacyGolf.Submission.run_eq_current ShrincsMachine.submission .verify input)
  simp only [evalWithAnswerFn_map] at he
  have hc := congrArg (fun result => result.cycles) he
  have hblocks := congrArg (fun result => result.compressions) he
  simp only [LegacyGolf.inflateRunResult_cycles] at hc
  simp only [LegacyGolf.inflateRunResult_compressions] at hblocks
  rw [hc, hblocks] at hl
  rw [hblocks] at hb
  exact ⟨by omega, hb⟩

theorem verification_cycles :
    ShrincsGolf.Submission.VerificationCycles ShrincsMachine.submission 1155200 := by
  intro hash input
  exact Nat.le_trans (current_run_bounds hash input).1 (by decide)

theorem verification_compressions :
    ShrincsGolf.Submission.VerificationCompressionLimit ShrincsMachine.submission := by
  intro hash input
  have hb := (current_run_bounds hash input).2
  change 5024*(evalWithAnswerFn hash
    (ShrincsGolf.Submission.run ShrincsMachine.submission .verify input)).compressions ≤ 4121*5776
  omega

end ShrincsGolfCandidate.ShrincsOptimizedVerificationBounds

#print axioms ShrincsGolfCandidate.ShrincsOptimizedVerificationBounds.verification_cycles
#print axioms ShrincsGolfCandidate.ShrincsOptimizedVerificationBounds.verification_compressions

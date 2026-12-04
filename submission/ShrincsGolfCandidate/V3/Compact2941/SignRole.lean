import ShrincsGolfCandidate.V3.Selective2940Wire
import ShrincsGolfCandidate.V3.Compact2941.SignMirror
import ShrincsGolfCandidate.V3.Compact2941.SignExit
import ShrincsGolfCandidate.V3.Compact2941.SignOldExit
import ShrincsGolfCandidate.V3.Compact2941.Wire

namespace ShrincsGolfCandidate.V3.Compact2941.SignRole
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon OracleComp SignCommon
set_option maxRecDepth 8192

def output (h : Hash) (sk : SecretKey) (msg : Message) : Option Selective2940.Public :=
  (Spec.v3SignStructF h sk msg).bind (fun sig => Selective2940.reduceWire (Spec.encodeSig sig))

def Good (h : Hash) (sk : SecretKey) (msg : Message) : Prop :=
  let program := SignImage.submission.run .sign (sk, msg)
  let result := evalWithAnswerFn h program
  result.output = output h sk msg ∧ result.compressions ≤ Spec.signCompBoundF h sk msg ∧
    Spec.signCallsF h sk msg ≤ Spec.hashCalls h program ∧ result.cycles < CYCLE_LIMIT ∧
    Spec.hashCalls h (LongImages.submission.run .sign (sk,msg)) = Spec.hashCalls h program

private def machine (sk : SecretKey) (msg : Message) : OracleComp HashSpec Execution :=
  execute SignImage.image CYCLE_LIMIT (initialState LongImages.submission .sign (sk, msg))

private def result (e : Execution) : RunResult (Bytes 2939) :=
  ⟨if e.exit = .success then some (readBuffer e.state 128 2939) else none, e.cycles, e.compressions⟩

private theorem runEval (h : Hash) (sk : SecretKey) (msg : Message) :
    evalWithAnswerFn h (SignImage.submission.run .sign (sk, msg)) =
      result (evalWithAnswerFn h (machine sk msg)) := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  rfl

private theorem runCalls (h : Hash) (sk : SecretKey) (msg : Message) :
    Spec.hashCalls h (SignImage.submission.run .sign (sk, msg)) = Spec.hashCalls h (machine sk msg) := by
  unfold Submission.run
  rw [Spec.hashCalls_bind, Spec.hashCalls_pure, Nat.add_zero]
  rfl

theorem of_trace {h : Hash} {sk : SecretKey} {msg : Message} {s t : MachineState} {c : Cost} {k cy : Nat}
    (donor : Segment h (initialState LongImages.submission .sign (sk,msg)) s c) (pc : SignOldExit.expected s) (room : c.steps+43 ≤ CYCLE_LIMIT)
    (fuel : c.steps + k + 1 ≤ CYCLE_LIMIT) (cycles : c.cycles + cy + 1 < CYCLE_LIMIT)
    (comp : c.blocks ≤ Spec.signCompBoundF h sk msg) (calls : Spec.signCallsF h sk msg ≤ c.calls)
    (suffix : Steps SignImage.image s k cy t) (halt : SignExit.terminal t (output h sk msg)) :
    Good h sk msg := by
  have old := SignOldExit.prefix_only h sk msg donor pc room
  have head : s.pc.toNat ≤ 0x21f0 := by rcases pc with eq|eq|eq <;> rw [eq] <;> decide
  obtain ⟨hf,hs,value⟩ := halt
  let extra := CYCLE_LIMIT - (c.steps+k+1)
  have total : CYCLE_LIMIT = (extra+1+k)+c.steps := by dsimp only [extra]; omega
  obtain ⟨he,hq⟩ := SignMirror.segment donor head (extra+1+k)
  rw [← total, suffix.execute (extra+1), RvCommon.evalWithAnswerFn_map',
    RvCommon.execute_halt extra hf hs, evalWithAnswerFn_pure] at he
  rw [← total, suffix.execute (extra+1), RvCommon.hashCalls_map,
    RvCommon.execute_halt extra hf hs, Spec.hashCalls_pure] at hq
  change evalWithAnswerFn h (machine sk msg) = _ at he
  change Spec.hashCalls h (machine sk msg) = _ at hq
  unfold Good
  dsimp only
  rw [runEval,runCalls,he,hq]
  refine ⟨?_, comp, ?_, ?_, ?_⟩
  · by_cases x : t.getReg .x10 = 0
    · simp [result,Execution.charge,x] at value ⊢
      exact value
    · simp [result,Execution.charge,x] at value ⊢
      exact value
  · simpa only [Nat.add_zero] using calls
  · change c.cycles + (cy + 1) < CYCLE_LIMIT
    omega
  · simpa only [Nat.add_zero] using old

end ShrincsGolfCandidate.V3.Compact2941.SignRole

import ShrincsGolfCandidate.BigRung.M.Grouped.WireBridge
import ShrincsGolfCandidate.BigRung.M.Main.SignPrefix
import ShrincsGolfCandidate.BigRung.Skeleton.Trace

namespace ShrincsGolfCandidate.BigRung.M.Main.SignStart

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches)

theorem signOutput_congr {s t : MachineState} (mem : ∀ a, t.getMem a = s.getMem a) : Sig.signOutput t = Sig.signOutput s := by
  have read (u : MachineState) : Sig.signOutput u = BitVec.ofNat (8*SIGNATURE_BYTES) (wordsToNat (u.readWords 2048 414)) :=
    readBuffer_eq_words u 2048 414 (by decide) (by decide)
  rw [read,read,Rv.readWords_congr _ _ (fun j _ => mem _)]

theorem successHalt (H : Hash) (s : MachineState) (pc : s.pc = Blocks.Sign.start.search.entry + 488) :
    ∃ t, Reaches H Image.signImage s t 88 115 [] ∧ fetch Image.signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1 ∧ t.getReg .x10 = 0 ∧ readBuffer t 2048 3307 = GroupedWire.pack (Sig.signOutput s) := by
  obtain ⟨t,run,ec,sys,ret,mem⟩ := Grouped.compress_run s pc
  exact ⟨t,Reaches.of_steps run,ec,sys,ret,Grouped.compress_buffer mem⟩

theorem boundary (H : Hash) (sk : SecretKey) (msg : Message) {t : MachineState} {k cy : ℕ} {qs : List Query}
    (run : Reaches H Image.signImage (Sig.signInitial sk msg) t k cy qs) (gas : k < CYCLE_LIMIT)
    (ec : fetch Image.signImage t = some (.base .ECALL)) (sys : t.getReg .x5 = 1) :
    let result := evalWithAnswerFn H (Image.groupedSubmission.run .sign (sk,msg))
    result.output = (if t.getReg .x10 = 0 then some (readBuffer t 2048 3307) else none) ∧
      Skeleton.queryTrace H (Image.groupedSubmission.run .sign (sk,msg)) = qs ∧ result.cycles = cy+1 := by
  intro result
  let fuel := CYCLE_LIMIT - 1 - k
  have eq : fuel+1+k = CYCLE_LIMIT := by dsimp [fuel]; omega
  have val := run.run (fuel+1); rw [eq, Rv.Reaches.halt_eval ec sys] at val
  have trace := run.trace (fuel+1); rw [eq,Rv.Reaches.halt_trace ec sys,List.append_nil] at trace
  have program : Image.groupedSubmission.run .sign (sk,msg) = (do
      let r ← Riscv.execute Image.signImage CYCLE_LIMIT (Sig.signInitial sk msg)
      return ⟨if r.exit = .success then some (readBuffer r.state 2048 3307) else none, r.cycles, r.compressions⟩) := rfl
  have observed : Skeleton.queryTrace H (Image.groupedSubmission.run .sign (sk,msg)) = qs := by
    rw [program,Skeleton.queryTrace_bind,Skeleton.queryTrace_pure,List.append_nil]; exact trace
  refine ⟨?_,observed,?_⟩ <;> dsimp only [result] <;> rw [program,evalWithAnswerFn_bind,val,evalWithAnswerFn_pure]
  · by_cases code : t.getReg .x10 = 0 <;> simp only [Execution.charge,code,if_true,if_false,reduceCtorEq] <;> rfl
  · rfl

theorem digestFailure (H : Hash) (sk : SecretKey) (msg : Message)
    (reject : eval H (digestProg (randomizer H sk msg) msg) = none) :
    (evalWithAnswerFn H (Image.groupedSubmission.run .sign (sk,msg))).output = none ∧
    evalWithAnswerFn H (Skeleton.Spec.program .sign (sk,msg)) = none ∧
    Skeleton.queryTrace H (Image.groupedSubmission.run .sign (sk,msg)) = Skeleton.queryTrace H (Skeleton.Spec.program .sign (sk,msg)) ∧
    (evalWithAnswerFn H (Image.groupedSubmission.run .sign (sk,msg))).cycles ≤ 2^34+1664 := by
  obtain ⟨t,k,cy,run,ks,cs,h⟩ := signPrefix H sk msg
  rcases h with ⟨_,fail⟩ | ⟨n,_,value,_⟩
  · obtain ⟨out,trace,cost⟩ := boundary H sk msg run (by change k < 2^36; omega) fail.fetch fail.t0
    rw [fail.a0,if_neg (by decide)] at out
    refine ⟨out,?_,trace.trans ?_,by omega⟩
    · change eval H (sign frozen sk msg) = _
      simp only [sign,eval_bind,eval_ask]; rw [show eval H (search _ _ _ _) = none from reject]; rfl
    · change _ = qtrace H (sign frozen sk msg)
      simp only [sign,qtrace_bind,qtrace_ask,eval_ask]; rw [show eval H (search _ _ _ _) = none from reject]
      simp only [qtrace_pure,List.append_nil]; rfl
  · rw [reject] at value; contradiction

end ShrincsGolfCandidate.BigRung.M.Main.SignStart

#print axioms ShrincsGolfCandidate.BigRung.M.Main.SignStart.successHalt
#print axioms ShrincsGolfCandidate.BigRung.M.Main.SignStart.boundary
#print axioms ShrincsGolfCandidate.BigRung.M.Main.SignStart.digestFailure

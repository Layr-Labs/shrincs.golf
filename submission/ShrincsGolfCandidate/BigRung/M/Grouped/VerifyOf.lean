import ShrincsGolfCandidate.BigRung.M.Grouped.VerifyCore
import ShrincsGolfCandidate.BigRung.M.Grouped.FastJoin
import ShrincsGolfCandidate.BigRung.M.Grouped.LoaderData
import ShrincsGolfCandidate.BigRung.GroupedMachine

namespace ShrincsGolfCandidate.BigRung.M.Grouped.VerifyOf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open Ver.Start (Inputs Keep Finish Blocks TreeHyp)
open Image (verifyImage groupedSubmission)
set_option backward.isDefEq.respectTransparency false

def Loader : Prop := ∀ msg pk short, ∃ t, Steps verifyImage (shortInit msg pk short) 1405 1405 t ∧
  t.pc=0x1014 ∧ t.getReg .x9=5328 ∧ Keep (VerifyCore.input msg pk short) t

def ExitOf (b : Bool) : Exit := if b then .success else .failure

private theorem run_unfold (m : Message) (pk : PublicKey) (short : GroupedWire.Short) :
    groupedSubmission.run .verify (m,pk,short) = (do
      let e ← Riscv.execute verifyImage CYCLE_LIMIT (shortInit m pk short)
      return ⟨if e.exit=.success then some () else none,e.cycles,e.compressions⟩) := rfl

theorem run (B : Blocks verifyImage) (entry : B.entry=0x1000) (hashEntry : B.hn.entry=0x1138)
    (tree : TreeHyp verifyImage B.vtree) (load : Loader) (H : Hash) (inner : Layers.LayerStep B H)
    (m : Message) (pk : PublicKey) (short : GroupedWire.Short) : ∃ t c,
    evalWithAnswerFn H (Riscv.execute verifyImage CYCLE_LIMIT (shortInit m pk short)) =
      { exit := ExitOf (Spec.eval H (GroupedSpec.fast m pk short)), state := t, cycles := c,
        compressions := Base.traceBlocks (Spec.qtrace H (GroupedSpec.fast m pk short)) } ∧
    Base.queryTrace H (Riscv.execute verifyImage CYCLE_LIMIT (shortInit m pk short)) =
      Spec.qtrace H (GroupedSpec.fast m pk short) ∧ c ≤ 494370 := by
  obtain ⟨flat,hu⟩ := VerifyCore.logical_input m pk short
  obtain ⟨s,rs,ps,reg,keep⟩ := load m pk short
  have done := VerifyCore.finish B H entry hashEntry inner tree m pk short flat hu _ s rs ps reg keep
  have finished : Finish B H (shortInit m pk short) 494369 (GroupedSpec.fast m pk short) := by
    rw [FastJoin.fast_eq m pk short flat hu]
    exact done
  obtain ⟨t,⟨k,c,r,hk,hc⟩,pc,x5,x10⟩ := finished
  have halt := B.halt t pc
  let rest := CYCLE_LIMIT-(1+k)
  have fuel : CYCLE_LIMIT=rest+1+k := by unfold rest CYCLE_LIMIT; omega
  have out : (if t.getReg .x10=0 then Exit.success else .failure) = ExitOf (Spec.eval H (GroupedSpec.fast m pk short)) := by
    rw [x10]
    cases Spec.eval H (GroupedSpec.fast m pk short) <;> rfl
  refine ⟨t,c+1,?_,?_,by omega⟩
  · rw [fuel,r.run,Rv.Reaches.halt_eval halt x5,out]; simp only [Execution.charge,Nat.add_zero]
  · rw [fuel,r.trace,Rv.Reaches.halt_trace halt x5,List.append_nil]

theorem facts_of_machine (B : Blocks verifyImage) (entry : B.entry=0x1000) (hashEntry : B.hn.entry=0x1138)
    (tree : TreeHyp verifyImage B.vtree) (load : Loader) (inner : ∀ H, Layers.LayerStep B H) :
    GroupedCertificate.VerifierFacts := by
  apply GroupedCertificate.verifierFacts_of
  · rintro H ⟨m,pk,s⟩
    obtain ⟨t,c,executed,_,_⟩ := run B entry hashEntry tree load H (inner H) m pk s
    erw [run_unfold m pk s,evalWithAnswerFn_bind,executed,evalWithAnswerFn_pure,GroupedSpec.verify_fast m pk s]
    erw [map_eq_bind_pure_comp,evalWithAnswerFn_bind]
    simp only [Function.comp_apply,evalWithAnswerFn_pure]
    change (if ExitOf (Spec.eval H (GroupedSpec.fast m pk s))=.success then some () else none) =
      GroupedSpec.result (Spec.eval H (GroupedSpec.fast m pk s))
    cases Spec.eval H (GroupedSpec.fast m pk s) <;> rfl
  · rintro H ⟨m,pk,s⟩
    obtain ⟨_,_,_,tr,_⟩ := run B entry hashEntry tree load H (inner H) m pk s
    erw [run_unfold m pk s,Skeleton.queryTrace_bind,Skeleton.queryTrace_pure,List.append_nil,GroupedSpec.verify_fast m pk s,
      map_eq_bind_pure_comp,Skeleton.queryTrace_bind,Skeleton.queryTrace_pure,List.append_nil]
    exact tr
  · rintro H ⟨m,pk,s⟩
    obtain ⟨t,c,executed,_,bound⟩ := run B entry hashEntry tree load H (inner H) m pk s
    erw [run_unfold m pk s,evalWithAnswerFn_bind,executed,evalWithAnswerFn_pure]
    exact bound.trans (by decide)

end ShrincsGolfCandidate.BigRung.M.Grouped.VerifyOf
#print axioms ShrincsGolfCandidate.BigRung.M.Grouped.VerifyOf.facts_of_machine

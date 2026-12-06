import ShrincsGolfCandidate.Caps2833.KG.LeafStep
import ShrincsGolfCandidate.Caps2833.KG.RowsAfter

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.KG.Whole
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical Signer OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
/- Monadic composition follows the benchmark parent F5_2871.Machine.HtSignProof. -/
private theorem SimRun.bind_flat {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat} {P₁ : MachineState → α → ExecCost → Prop}
    {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SimRun image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SimRun image t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    SimRun image s (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl (by rintro u b c ⟨_, _, _, _, _, _, hq, _, rfl⟩ _; exact hq)


attribute [local irreducible] SimRun rowsProgram batch

/-- Full physical key generation on the admitted image. The chronological tape,
    318 leaves, 317 mixed-tree parents and complete root return all occur on
    the official RV64IM semantics under arbitrary oracle replies. -/
theorem physical (sk:SecretKey) : Terminal.PhysicalTree sk :=by
  refine ⟨50000000+(44000*318+64694),by decide,?_⟩
  change SimRun keygenImage (Call.entered sk)
    ((batch (fun k=>ask (privateQuery sk 45 3 0 k)) 3270 0) >>= fun tape=>do
      let ls←batch (leafProgram (startsFrom tape) false 3 0) 318 0
      let rs←rowsProgram false 3 0 ls 9
      pure (⟨rs 9 0,[],[]⟩:TreeResult)) _ _
  apply SimRun.bind_flat (CohortMachine.all_groups sk)
  rintro t tape first ⟨pc,cur,saved,price⟩ _
  apply (leaf_rows t tape pc cur saved).conseq le_rfl
  rintro u a fee ⟨result,cost⟩ _
  exact ⟨result,by change first.cycles+fee.cycles+50 < 68719476736;omega⟩

theorem execution (sk:SecretKey) :
   ExecSim Terminal.Output (Riscv.execute keygenImage CYCLE_LIMIT (KeygenState.start sk)) (treeProgram sk false 3 0 none) :=
  Terminal.execution sk (physical sk)
theorem output (sk:SecretKey)(h:Hash) :
  (evalWithAnswerFn h (submission.run .keygen sk)).output=some (Logical.keygen h sk) :=
  Terminal.output sk (physical sk) h
theorem blocks (sk:SecretKey)(h:Hash) :
  (evalWithAnswerFn h (submission.run .keygen sk)).compressions=395087 :=
  Terminal.blocks sk (physical sk) h
theorem calls (sk:SecretKey)(h:Hash) : Spec.hashCalls h (submission.run .keygen sk)=393497 :=
  Terminal.calls sk (physical sk) h
theorem bounded (sk:SecretKey) : Spec.AllQueriesBounded (submission.run .keygen sk) :=
  Terminal.bounded sk (physical sk)
#print axioms physical
#print axioms execution
#print axioms output
#print axioms blocks
#print axioms calls
#print axioms bounded
end ShrincsGolfCandidate.Caps2833.KG.Whole

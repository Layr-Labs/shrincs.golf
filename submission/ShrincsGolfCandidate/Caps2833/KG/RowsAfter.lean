import ShrincsGolfCandidate.Caps2833.KG.RowsFinal
import ShrincsGolfCandidate.Caps2833.KG.LeafStep

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.KG.Whole
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical Signer Signer.TreeNodes OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open TreeHash.RowGates LeafCallBlock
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

private theorem SimRun.bind_pure {image : Image} {s : MachineState} {α β : Type}
    {ideal : OracleComp HashSpec α} {m : Nat} {P : MachineState → α → ExecCost → Prop}
    (f : α → β) (h : SimRun image s ideal m P) :
    SimRun image s (ideal >>= fun a => pure (f a)) m (fun t b c => ∃ a, P t a c ∧ b = f a) := by
  simpa only [← map_eq_pure_bind] using h.map f


theorem rows (s:MachineState)(tape:List Dig)(ls:List LeafResult)(pc:s.pc=0x1440#64)
    (cur:LeafCaller.Cursor s 318)(saved:LeafLive.Saved s tape)(heap:Heap.Loaded s ls) :
    SimRun keygenImage s (do let rs←rowsProgram false 3 0 ls 9;pure (rs 9 0)) 64694
    (fun t raw fee=>Terminal.Returned t raw ∧ fee.cycles≤801013):=by
  have stable:Stable s:=⟨cur.tree,cur.stack,saved.root,cur.skip,saved.returnPC,saved.outerPC⟩
  obtain ⟨step,initial,keep⟩:=first s pc stable saved.level
  have h:Heap.Loaded (b1470 (b1440 s)) ls:=fun i hi=>by simpa only [has,keep] using heap i hi
  apply (SimRun.steps_then step (rows_root _ ls initial h)).conseq le_rfl
  rintro t a z ⟨c,⟨out,price⟩,_,rfl⟩ _
  exact ⟨out,by change 13+c.cycles≤801013;omega⟩

private theorem root_map (ls:List LeafResult) :
    (do let rs←rowsProgram false 3 0 ls 9;pure (⟨rs 9 0,[],[]⟩:TreeResult))=
    ((do let rs←rowsProgram false 3 0 ls 9;pure (rs 9 0)) >>= fun raw=>pure (⟨raw,[],[]⟩:TreeResult)):=by
  simp only [bind_assoc,pure_bind]

attribute [local irreducible] rowsProgram SimRun

theorem leaf_rows (s:MachineState)(tape:List Dig)(pc:s.pc=0x13dc#64)
    (cur:LeafCaller.Cursor s 0)(saved:LeafLive.Saved s tape) :
    SimRun keygenImage s (do
      let ls←batch (leafProgram (startsFrom tape) false 3 0) 318 0
      let rs←rowsProgram false 3 0 ls 9
      pure (⟨rs 9 0,[],[]⟩:TreeResult)) (44000*318+64694)
    (fun t x fee=>Terminal.Returned t x.root ∧ fee.cycles≤318809917):=by
  apply SimRun.bind_flat (LeafCaller.all_leaves s tape pc cur saved)
  rintro u ls prior ⟨pc,live,index,heap,cost⟩ _
  rw [root_map ls]
  apply (SimRun.bind_pure (fun r=>(⟨r,[],[]⟩:TreeResult)) (rows u tape ls pc index live heap)).conseq le_rfl
  rintro v a fee ⟨raw,⟨out,price⟩,rfl⟩ _
  exact ⟨out,by change prior.cycles+fee.cycles≤318809917;omega⟩
#print axioms rows
#print axioms leaf_rows
end ShrincsGolfCandidate.Caps2833.KG.Whole

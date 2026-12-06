import ShrincsGolfCandidate.Caps2833.KG.RowExit
import ShrincsGolfCandidate.Caps2833.KG.LeafStore

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.KG.TreeHash.RowGates
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer Signer.TreeNodes OracleComp OracleSpec Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open LeafCallBlock
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 8192

theorem lastMerge (s:MachineState) (ls:List LeafResult)(rs:Rows)(atLast:At s 8 ls rs) :
  SimRun keygenImage s (ask (Row.message 3 0 9 (rs 8) 0)) 89 (fun t raw fee=>Terminal.Returned t raw ∧ fee.cycles≤1000) :=by
  obtain ⟨a,setup,body,mem⟩:=enter s 8 atLast.enter
  have old:Heap.Ready s 8 (rs 8):=atLast.heap
  have ha:Heap.Ready a 8 (rs 8):=fun i h=>by simpa only [has,mem] using old i h
  obtain ⟨left,right⟩:=Heap.children (d:=(8:Fin 9)) ha 0 (by decide)
  have f:=body.toFixed
  have round:=merge_round a body.pc 3 9 0 0 f 2 1 body.index.first body.index.parent body.index.domain _ _ left right
  have started:=SimRun.steps_then setup round
  apply started.then_steps_var (M:=19)
  rintro t raw billed ⟨c,⟨rfl,_,side,pc,rfl⟩,_,rfl⟩ _
  let u:=finalState a raw
  have fram:Row.frame a u 1 1:=Row.single side
  have rawAtU : rawAt u rootBuffer raw:=final_raw a raw 0 f 1 body.index.parent
  have registers:=Row.merge_regs a raw
  have depthU:u.getReg .x29=0#64:=(registers .x29 (by decide)).trans body.depth
  have endPC:u.pc=0x1594#64:=by rw [pc,body.index.left];rfl
  obtain ⟨three,toExit,rest,keep⟩:=last u endPC depthU
  have rawV:rawAt (b1594 u) rootBuffer raw:=by simpa only [rawAt,keep] using rawAtU
  have stack:(b1594 u).getReg .x2=TreeReturn.stack:=(rest .x2 (by decide)).trans ((registers .x2 (by decide)).trans body.stack)
  have skip:(b1594 u).getReg .x24=0xffffffffffffffff#64:=(rest .x24 (by decide)).trans ((registers .x24 (by decide)).trans body.skip)
  have save1: (b1594 u).getMem 0xdfffc8#64=0x1038#64:=(keep _).trans ((sideLink (by decide) fram _ (Or.inl rfl)).trans body.skipLink)
  have save2: (b1594 u).getMem 0xdffff8#64=0x100c#64:=(keep _).trans ((sideLink (by decide) fram _ (Or.inr rfl)).trans body.outerLink)
  obtain ⟨z,done,terminal⟩:=return_result (b1594 u) raw toExit skip stack save1 save2 rawV
  exact ⟨19,19,z,by decide,three.trans done,terminal,by decide⟩

private theorem rootForm (ls:List LeafResult)(rs:Rows) :
  (do
    let vals ← batch (fun j=>ask (Row.message 3 0 9 (rs 8) j)) (rowWidth false 3 9) 0
    pure ((storeRow rs 9 (fun i=>if (3=3 ∧ 8=0 ∧ 62 ≤ i) then ((ls[i+62]?).getD default).raw else vals[i]?.getD 0)) 9 0))
    = ask (Row.message 3 0 9 (rs 8) 0) :=by
  change (do
    let vals← batch (fun j=>ask (Row.message 3 0 9 (rs 8) j)) 1 0
    pure ((storeRow rs 9 (fun i=>if (3=3 ∧ 8=0 ∧ 62 ≤ i) then ((ls[i+62]?).getD default).raw else vals[i]?.getD 0)) 9 0))=_
  simp [batch,storeRow,bind_assoc]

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

private theorem shape (ls:List LeafResult):(do let rs ← rowsProgram false 3 0 ls 9;pure (rs 9 0))=
       (rowsProgram false 3 0 ls 8 >>= fun rs=>ask (Row.message 3 0 9 (rs 8) 0)):=by
  change ((rowsProgram false 3 0 ls (8+1)) >>= _)=_
  rw [rowsProgram,bind_assoc]
  apply congrArg (fun k=>rowsProgram false 3 0 ls 8 >>= k);funext rs
  rw [bind_assoc]
  simpa only [pure_bind] using rootForm ls rs

attribute [local irreducible] rowsProgram ShrincsGolfCandidate.F5_2871.Machine.Base.SimRun

theorem rows_root (s:MachineState) (ls:List LeafResult) (initial:StartRow s 0) (heap:Heap.Loaded s ls) :
    SimRun keygenImage s (do let rs ← rowsProgram false 3 0 ls 9;pure (rs 9 0)) 64681
      (fun t raw fee=>Terminal.Returned t raw ∧ fee.cycles≤801000) :=by
  rw [shape ls]
  change SimRun keygenImage s _ (8074*8+89) _
  apply SimRun.bind_flat (firstRows s ls initial heap 8 (by decide))
  rintro t rs c ⟨atLast,bound⟩ _
  have saved:At t 8 ls rs:=atLast
  apply (lastMerge t ls rs saved).conseq le_rfl
  rintro u raw b ⟨out,h⟩ _
  exact ⟨out,by change c.cycles+b.cycles≤801000;omega⟩
#print axioms lastMerge
#print axioms rows_root
end ShrincsGolfCandidate.Caps2833.KG.TreeHash.RowGates

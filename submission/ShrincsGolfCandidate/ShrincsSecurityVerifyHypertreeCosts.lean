import ShrincsGolfCandidate.ShrincsSecurityVerifyLayerCosts
import ShrincsGolfCandidate.ShrincsSecuritySignReferenceLayer
import ShrincsGolfCandidate.ShrincsHypertreeLoaded

namespace ShrincsGolfCandidate.ShrincsSecurityVerifyHypertreeCosts
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 SLHDSA OracleComp
open ShrincsSecurityFixedCosts (calls)
open ShrincsSecuritySignReferenceLayer (typed core bind_typed pure_typed bound_typed recover_bound)
open ShrincsFullOracle (publicProgram)
open ShrincsHypertreePosition (Position)
open ShrincsForsAuthStep (currentNode)
open ShrincsHypertreeStep (signatures signatures_head signatures_tail iteration_root iteration_position signature_memory)
open SLHDSA.GeneralHypertree (recoverFromPositionM recoverFromPositionWith)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 250000
abbrev vp := ShrincsSha2.validated
abbrev pk := ShrincsMachine.publicSeed
abbrev Public (α : Type) := OracleComp (publicHashSpec core) α
abbrev cost {α : Type} (h : Hash) (p : Public α) := typed h (publicProgram core p)
abbrev value {α : Type} (h : Hash) (p : Public α) := simulateQ (ShrincsRawOracle.answers h) (publicProgram core p)

theorem bind_cost {α β : Type} (h : Hash) (p : Public α) (f : α → Public β) : cost h (p >>= f) = cost h p + cost h (f (value h p)) := by
  unfold cost value publicProgram
  rw [simulateQ_bind,bind_typed]

theorem pure_cost {α : Type} (h : Hash) (x : α) : cost h (pure x) = 0 := by
  unfold cost publicProgram; rw [simulateQ_pure,pure_typed]

abbrev single (s : MachineState) (pos : Position) (sig : XmssSig ShrincsSha2.params core) : Public ShrincsSha2.Node :=
  xmssPkFromSigM core pos.leaf.val sig (ShrincsBytes.unpack (currentNode s)) pk pos.toAdrs

abbrev program (source : MachineState) (pos : Position) (n : Nat) (hr : pos.layer.val+n=5) (m : ShrincsSha2.Node) : Public ShrincsSha2.Node :=
  recoverFromPositionM vp core pk pos n hr m (signatures source pos n hr)

private theorem step_value (h : Hash) (s source : MachineState) (pos : Position)
    (ht : s.getReg .x8=BitVec.ofNat 64 pos.tree.val) (hk : s.getReg .x9=BitVec.ofNat 64 pos.leaf.val)
    (hm : ∀ a : Word,a.toNat<6000 → s.getMem a = source.getMem a) :
    value h (single s pos (ShrincsLayerRefinement.signature source pos.layer)) = ShrincsBytes.unpack (currentNode (ShrincsLayerIteration.trace h s pos.layer).state) := by
  unfold value single
  rw [ShrincsFullOracle.FixedAnswer.public_interpret,simulateQ_xmssPkFromSigM_withPublicHash,PublicHash.impl_withPublicHash,←signature_memory s source pos.layer hm]
  exact (iteration_root h s pos ht hk).symm

private theorem read_one (h : Hash) (s : MachineState) (pos : Position) (sig : XmssSig ShrincsSha2.params core) :
    cost h (single s pos sig) ≤ ShrincsSecurityVerifyLayerCosts.price (ShrincsBytes.unpack (currentNode s)) :=
  bound_typed h _ _ (recover_bound _ pk pos.toAdrs pos.leaf.val sig)

attribute [local irreducible] calls execute

theorem loop (h : Hash) (source : MachineState) (n : Nat) (s : MachineState) (pos : Position) (hr : pos.layer.val+n=5)
    (hs : ShrincsLayerInvariant.Invariant pos.layer.val s) (hp : s.pc=5348)
    (ht : s.getReg .x8=BitVec.ofNat 64 pos.tree.val) (hk : s.getReg .x9=BitVec.ofNat 64 pos.leaf.val)
    (hm : ∀ a : Word,a.toNat<6000 → s.getMem a = source.getMem a) (fuel : Nat) (hf : 443230*n≤fuel) :
    cost h (program source pos n hr (ShrincsBytes.unpack (currentNode s))) ≤ calls h (execute ShrincsMachine.verifyImage fuel s) := by
  induction n using Nat.twoStepInduction generalizing s pos fuel with
  | zero => have hp : pos.layer.val < 5 := pos.layer.isLt; omega
  | one =>
    have hc := ShrincsSecurityVerifyLayerCosts.layer h s pos.layer hs hp fuel (by omega)
    simp only [program,recoverFromPositionM,recoverFromPositionWith]
    rw [signatures_head source pos 0 hr]
    change cost h (single s pos (ShrincsLayerRefinement.signature source pos.layer)) ≤ _
    rw [hc]
    exact (read_one h s pos _).trans (Nat.le_add_right _ _)
  | more n _ ih =>
    let t := ShrincsLayerIteration.trace h s pos.layer
    have hnext : pos.layer.val+1<5 := by omega
    let q := pos.next hnext
    have hqr : q.layer.val+(n+1)=5 := by simp only [q,LayerPosition.next_layer_val]; omega
    have hq := iteration_position h s pos hnext ht
    have hm' (a : Word) (ha : a.toNat<6000) : t.state.getMem a=source.getMem a := (ShrincsHypertreeInputMemory.iteration_input h s pos.layer a ha).trans (hm a ha)
    have hv := ShrincsSecurityVerifyLayerCosts.layer h s pos.layer hs hp fuel (by omega)
    have hp' : t.state.pc=5348 := by
      change (ShrincsLayerInvariant.next h s pos.layer).pc=5348
      rw [ShrincsLayerInvariant.next_pc]; unfold ShrincsLayerAdvance.nextPc; rw [if_neg]; omega
    have hi := (ShrincsLayerIteration.bounds h s pos.layer).1
    change t.steps≤443230 at hi
    have hn := ih t.state q hqr (ShrincsLayerInvariant.next_invariant h s pos.layer) hp' hq.1 hq.2 hm' (fuel-t.steps) (by omega)
    have hx := step_value h s source pos ht hk hm
    simp only [program,recoverFromPositionM,recoverFromPositionWith,bind_cost]
    rw [signatures_head source pos (n+1) hr]
    rw [signatures_tail source pos n hr]
    change cost h (single s pos (ShrincsLayerRefinement.signature source pos.layer)) + cost h (program source q (n+1) hqr (value h (single s pos (ShrincsLayerRefinement.signature source pos.layer)))) ≤ _
    rw [hx,hv]
    exact Nat.add_le_add (read_one h s pos _) hn
end ShrincsGolfCandidate.ShrincsSecurityVerifyHypertreeCosts
#print axioms ShrincsGolfCandidate.ShrincsSecurityVerifyHypertreeCosts.loop

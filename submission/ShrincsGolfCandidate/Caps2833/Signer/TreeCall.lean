import ShrincsGolfCandidate.Caps2833.Signer.TreeReturn

set_option Elab.async false
noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical SignLeaf TreeHash RowsArena OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
abbrev ideal (sk:SecretKey)(p:Logical.Position)(k:Fin 4):=treeProgram sk (route p) k.val (treeId p k) (some (leafId p k))

/-- The selected WOTS tree call after private packet staging. Its postcondition retains the
projected sibling nodes and every captured chain opening, the full root, and the caller's frame. -/
theorem tree_call (stage:Run) (s:MachineState) (sk:SecretKey) (p:Logical.Position) (k:Fin 4) (inp:Input s sk p k):
    SimRun signImage s (ideal sk p k) 270000000
      (fun t ans fee=>Complete s t p k ans ∧ fee.cycles≤1400000000):=by
  let r:=route p
  let bound:=51000*leafCount r k.val+15+65000*height r k.val
  let cont(tape:List Dig):OracleComp HashSpec TreeResult:=do
    let x ← grow (startsFrom tape) r k (treeId p k)
    pure (output p k x)
  have both:=(stage s sk p k inp).bind (ideal₂:=cont) (m₂:=bound+225)
    (P₂:=fun _ _ c t val fee=>Complete s t p k val ∧ c.cycles+fee.cycles≤1400000000)
    (fun t tape a st _=>by
      have growth:=grow_run t (startsFrom tape) r k (treeId p k) (.ofNat 64 (leafId p k)) st.pc st.ready st.material
      have full:=growth.then_steps_var (M:=225) (Q:=fun u vals c=>Complete s u p k (output p k vals) ∧ a.cycles+c.cycles≤1400000000)
        (fun u x b grown _=>by
          obtain ⟨n,c,v,smax,cmax,steps,out⟩:=end_tree s t u sk p k tape x a b inp st grown
          exact ⟨n,c,v,smax,steps,out,by change a.cycles+(b.cycles+c)≤_;have s:=st.time;have g:=grown.time;omega⟩)
      have mapped:=full.map (output p k)
      rw [map_eq_bind_pure_comp] at mapped
      apply mapped.conseq (Nat.le_refl _)
      rintro u val cost ⟨x,ok,rfl⟩ _
      exact ok)
  rw [ideal,chronological]
  apply both.conseq (by have a:=LeafSite.leaf_limit r k;have b:=(capacity r k).1;dsimp [bound];omega)
  rintro t val c ⟨m,raw,a,b,_,_,ready,_,rfl⟩ _
  exact ready
#print axioms tree_call
end ShrincsGolfCandidate.Caps2833.Signer.Stage

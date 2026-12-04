import ShrincsGolfCandidate.BigRung.M.Main.SignLayersSpec
import ShrincsGolfCandidate.BigRung.M.Main.Blocks.SignLayers

namespace ShrincsGolfCandidate.BigRung.M.Main.Layers

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches)
open SignContracts

/-- Successful exit: the final root is in DB, each remaining layer is packed, and the prefix is intact. -/
structure Done (H : Hash) (base : Word) (sk : SecretKey) (idx start : ℕ) (msg : BitVec 128)
    (s t : MachineState) (ls : List Part) : Prop where
  exit : Inv base sk idx LAYERS (exitMessage H sk start msg) t
  length : ls.length = LAYERS-start
  parts : ∀ j : Fin LAYERS, start ≤ j.val → Packed j (ls.getD (j.val-start) (0,[],[])) t
  frame : RestFrame start s t

private theorem Done.cons {H base sk idx} {i : Fin LAYERS} {msg root s r t xs part}
    (closed : exitMessage H sk (i.val+1) root = exitMessage H sk i.val msg)
    (frame : LayerFrame i s r) (packed : Packed i part r) (post : Done H base sk idx (i.val+1) root r t xs) :
    Done H base sk idx i.val msg s t (part::xs) := by
  refine ⟨closed ▸ post.exit, ?_, ?_, frame_cons frame post.frame⟩
  · rw [List.length_cons,post.length]; have := i.isLt; omega
  · intro j hj
    by_cases h : j.val = i.val
    · obtain rfl := Fin.ext h
      rw [Nat.sub_self,List.getD_cons_zero]; exact packed.after post.frame
    · rw [show j.val-i.val = (j.val-(i.val+1))+1 by omega,List.getD_cons_succ]
      exact post.parts j (by omega)

private def Segment (H : Hash) (base : Word) (sk : SecretKey) (idx start : ℕ) (msg : BitVec 128)
    (s : MachineState) (fuel : ℕ) : Prop :=
  let p := layersSign frozen sk idx start msg fuel
  ∃ t k c, Reaches H Image.signImage s t k c (qtrace H p) ∧ k ≤ fuel*2^32 ∧ c ≤ fuel*2^33 ∧
    ((eval H p = none ∧ LSearch.Fail (image := Image.signImage) t) ∨
      ∃ ls, eval H p = some ls ∧ Done H base sk idx start msg s t ls)

private theorem partial_bound {a cap : ℕ} (f : ℕ) (ha : a ≤ cap) : a ≤ (f+1)*cap := by rw [Nat.succ_mul]; omega

private theorem full_bound {a b d cap f : ℕ} (hab : a+b ≤ cap) (hd : d ≤ f*cap) : a+b+d ≤ (f+1)*cap := by
  rw [Nat.succ_mul]; omega

private theorem suffix (B : Blocks Image.signImage) (H : Hash) (sk : SecretKey) (tree : StreeSpec H B.tree sk)
    (idx fuel : ℕ) : ∀ start msg s, start+fuel=LAYERS → Inv B.search.entry sk idx start msg s →
    Segment H B.search.entry sk idx start msg s fuel := by
  induction fuel with
  | zero =>
    intro start msg s last inv
    have eq : start = LAYERS := by omega
    subst start
    refine ⟨s,0,0,(Reaches.refl s).of_eq rfl rfl rfl,le_rfl,le_rfl,Or.inr ⟨[],rfl,?_,by simp,?_,?_,?_⟩⟩
    · exact inv
    · intro j hj; exact False.elim (Nat.not_le_of_lt j.isLt hj)
    · exact fun _ _ _ => rfl
    · exact fun _ _ _ => rfl
  | succ fuel ih =>
    intro start msg s last inv
    let i : Fin LAYERS := ⟨start,by omega⟩
    obtain ⟨r,k1,c1,rs,hk1,hc1,hres⟩ := head_search B H sk idx i msg s inv
    have sk1 : k1 ≤ 2^32-(2^31+38) := hk1.trans (by decide)
    have sc1 : c1 ≤ 2^33-(2^32+38) := hc1.trans (by decide)
    rcases hres with ⟨ef,fail⟩ | ⟨n,digits,ef,found⟩
    · obtain ⟨ev,tr⟩ := spec_fail H sk idx i msg fuel ef
      exact ⟨r,k1,c1,rs.of_eq rfl rfl tr.symm, partial_bound fuel (sk1.trans (Nat.sub_le ..)),
        partial_bound fuel (sc1.trans (Nat.sub_le ..)),Or.inl ⟨ev,fail⟩⟩
    · obtain ⟨u,k2,c2,rt,hk2,hc2,next,frame,packed⟩ := found_step B H sk tree inv found
      obtain ⟨t,k3,c3,rr,hk3,hc3,result⟩ := ih (i.val+1) _ u (by change start+1+fuel=LAYERS; omega) next
      obtain ⟨ev,tr⟩ := spec_found H sk idx i msg fuel n digits ef
      refine ⟨t,k1+k2+k3,c1+c2+c3,((rs.trans rt).trans rr).of_eq rfl rfl tr.symm,
        full_bound ((Nat.add_le_add sk1 hk2).trans (by decide)) hk3,
        full_bound ((Nat.add_le_add sc1 hc2).trans (by decide)) hc3, ?_⟩
      rcases result with ⟨none',halt⟩ | ⟨xs,some',post⟩
      · exact Or.inl ⟨ev.trans (by rw [none']; rfl),halt⟩
      · exact Or.inr ⟨_,ev.trans (by rw [some']; rfl), Done.cons (exitMessage_next H sk inv.fixed.idxBound i msg digits found.valid) frame packed post⟩

/-- The sign image's layer loop, from any suffix (including the empty suffix at loop exit).
The only callee hypothesis is STREE. Failure is at the HALT ecall and includes exactly the failed
search's queries. Success returns all layer fields in place and the keygen root for a nonempty suffix. -/
theorem run (H : Hash) (sk : SecretKey) (tree : StreeSpec H Main.Blocks.Sign.layers.tree sk)
    (idx start : ℕ) (msg : BitVec 128) (s : MachineState) (le : start ≤ LAYERS)
    (inv : Inv Main.Blocks.Sign.layers.search.entry sk idx start msg s) :
    let fuel := LAYERS-start
    let p := layersSign frozen sk idx start msg fuel
    ∃ t k c, Reaches H Image.signImage s t k c (qtrace H p) ∧ k ≤ fuel*2^32 ∧ c ≤ fuel*2^33 ∧
      ((eval H p = none ∧ LSearch.Fail (image := Image.signImage) t) ∨
       ∃ ls, eval H p = some ls ∧ Done H Main.Blocks.Sign.layers.search.entry sk idx start msg s t ls) :=
  suffix Main.Blocks.Sign.layers H sk tree idx (LAYERS-start) start msg s (by omega) inv

end ShrincsGolfCandidate.BigRung.M.Main.Layers

#print axioms ShrincsGolfCandidate.BigRung.M.Main.Layers.run

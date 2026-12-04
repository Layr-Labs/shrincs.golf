import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignTree
import Mathlib.Data.Nat.Bitwise

namespace ShrincsGolfCandidate.Sparse2928.PublicSign
open ShrincsGolf OracleComp V3.Requests PublicVerify
set_option maxHeartbeats 700000
abbrev run (h : Hash) {α : Type} (p : M α) := evalWithAnswerFn h p

theorem parent_pair (kind layer index level : Nat) (addr : BitVec 64) (xs : Table) :
    parent kind layer index level addr (xs index) (xs (index^^^1)) =
    parent kind layer (2*(index/2)) level addr (xs (2*(index/2))) (xs (2*(index/2)+1)) := by
  by_cases even : index%2=0
  · have a : index=2*(index/2) := by omega
    rw [Nat.xor_one_of_even (Nat.even_iff.mpr even)]
    conv_lhs => rw [a]
  · have odd : index%2=1 := by omega
    rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr odd)]
    unfold parent ordered
    simp only [if_neg even,Nat.mul_mod_right,if_true, Nat.mul_div_cancel_left _ (by decide : 0<2)]
    have a : index-1=2*(index/2) := by omega
    conv_lhs => rw [a,show index=2*(index/2)+1 by omega]
    simp only [Nat.mul_add_div (by decide : 0<2), Nat.reduceDiv,Nat.add_zero,if_true]

def climb (h : Hash) (kind layer : Nat) (addr : Word) (level index : Nat) (x : Label) : List Label → Label
  | [] => x
  | sib::rest => climb h kind layer addr (level+1) (index/2) (run h (parent kind layer index level addr x sib)) rest

theorem eval_merkle (h : Hash) (kind layer : Nat) (addr : Word) (level height index : Nat) (xs : Table)
    (range : index<2^height) :
    let result := run h (merkle kind layer addr level height index xs)
    result.2.length=height ∧ climb h kind layer addr level index (xs index) result.2=result.1 := by
  induction height generalizing level index xs with
  | zero =>
    have iz : index=0 := by simpa using range
    subst index
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    let next := fun j : Fin (2^n) => run h (parent kind layer (2*j.val) level addr (xs (2*j.val)) (xs (2*j.val+1)))
    have bound : index/2<2^n := by rw [pow_succ] at range;omega
    have e := ih (level+1) (index/2) (extend zero next) bound
    simp only [run,merkle,evalWithAnswerFn_bind,evalWithAnswerFn_pure,PublicKeygen.eval_gather,List.length_cons,climb]
    refine ⟨congrArg Nat.succ e.1,?_⟩
    rw [parent_pair]
    have en : (extend zero next) (index/2)=next ⟨index/2,bound⟩ := dif_pos bound
    exact (congrArg (fun start=>climb h kind layer addr (level+1) (index/2) start
      (run h (merkle kind layer addr (level+1) n (index/2) (extend zero next))).2) en.symm).trans e.2

def authPath (kind layer : Nat) (addr : Word) (level index : Nat) (n : Nat)
    (x : Label) (siblings : Nat→Label) : M Label :=
  (List.finRange n).foldlM (fun cur j=>parent kind layer (index/2^j.val) (level+j.val) addr cur (siblings j.val)) x

theorem auth_climb (h : Hash) (kind layer : Nat) (addr : Word) (level index : Nat) (x : Label)
    (path : List Label) (siblings : Nat→Label) (same : ∀ k<path.length,siblings k=path.getD k zero) :
    run h (authPath kind layer addr level index path.length x siblings) = climb h kind layer addr level index x path := by
  induction path generalizing level index x siblings with
  | nil => rfl
  | cons s rest ih =>
    have hd:=same 0 (by simp); change siblings 0=s at hd
    have tl : ∀ k<rest.length, siblings (k+1)=rest.getD k zero := by
      intro k hk;exact same (k+1) (by simpa)
    simp only [run,authPath,List.length_cons,List.finRange_succ,List.foldlM_cons,List.foldlM_map,
      evalWithAnswerFn_bind,Fin.val_zero,Nat.pow_zero,Nat.div_one,Nat.add_zero,hd,climb]
    have eq := ih (level+1) (index/2) (run h (parent kind layer index level addr x s)) _ tl
    unfold run authPath at eq
    simpa only [Function.comp_apply,Fin.val_succ,Nat.div_div_eq_div_mul,pow_succ',
      Nat.add_right_comm level 1,Nat.add_assoc] using eq

end ShrincsGolfCandidate.Sparse2928.PublicSign

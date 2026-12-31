import ShrincsGolfCandidate.S54W.Moments10
import ShrincsGolfCandidate.Match.CodeWSheet
import ShrincsGolfCandidate.Match.CodeWSplitDef
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.CodeW.Route
def SplitLe (U q : Nat) [NeZero U] (a b c : ℚ) : Prop :=
  ∃ wt : (Fin q → Choice) → Pth U → ℚ,
    (∀ H p, 0 ≤ wt H p ∧ wt H p ≤ 1) ∧
    umean (Fin q → Choice) (fun H => umean (Pth U) fun p => (1 - wt H p) * pathCov U (Set.range H) p) ≤ a ∧
    umean (Fin q → Choice) (fun H => umean (Pth U) fun p => (wt H p * pathCov U (Set.range H) p) ^ 2) ≤ b ∧
    umean (Fin q → Choice) (fun H => umean (Pth U) fun p => ∑ p' : Pth U,
      if p' = p then 0 else (wt H p * pathCov U (Set.range H) p) * (wt H p' * pathCov U (Set.range H) p')) ≤ c
end ShrincsGolfCandidate.CodeW.Route
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
namespace Pair54.Row
open ShrincsGolfCandidate.CodeW Finset
variable {U q : Nat}
def fromChoice17 (c : Choice) : Pth 64 × Tape :=
  ((c.u,fun r => c.lf ⟨r.val, by omega⟩),
    fun r => (if h : r.val < 14 then ⟨0, by simp [h]⟩
      else ⟨(c.lf 14).val, by rw [if_neg h]; exact (c.lf 14).isLt⟩,c.wd r))
def toChoice17 (p : Pth 64 × Tape) : Choice :=
  ⟨p.1.1,fun r => if h : r.val < 14 then p.1.2 ⟨r.val,h⟩ else
    ⟨(p.2 14).1.val, by have hr : r = 14 := Fin.ext (by change r.val = 14; omega)
                        rw [hr]; exact (p.2 14).1.isLt⟩,
    fun r => (p.2 r).2⟩
def bijection17 : Choice ≃ Pth 64 × Tape where
  toFun := fromChoice17
  invFun := toChoice17
  left_inv c := by
    obtain ⟨u,l,w⟩ := c
    unfold toChoice17 fromChoice17
    congr 1
    funext r
    by_cases h : r.val < 14
    · simp [h]
    · have hr : r = 14 := Fin.ext (by change r.val = 14; omega)
      subst r; rfl
  right_inv p := by
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · funext r
      simp [fromChoice17,toChoice17]
    · funext r
      refine Prod.ext (Fin.ext ?_) rfl
      by_cases h : r.val < 14
      · have b : (p.2 r).1.val < 1 := lt_of_lt_of_eq (p.2 r).1.isLt (if_pos h)
        simp [fromChoice17,h]
        omega
      · have hr : r = 14 := Fin.ext (by change r.val = 14; omega)
        subst r; rfl
structure Trace17 (c : Choice) (p : Pth U) (a : Tape) : Prop where
  start : c.u.val % U = p.1.val
  leaves : ∀ r : Fin 15, c.leaf r.val = leaf p r (a r)
  ranks : ∀ r : Fin 15, (c.wd r).val = (a r).2.val
variable {c t : Choice} {p v : Pth U} {a b : Tape}
theorem Trace17.owners (h : Trace17 c p a) (r : Nat) (hr : r ≤ 14) :
    owner U c r = own p r := by
  induction r with
  | zero => exact h.start
  | succ r ih =>
    have lt : r < 15 := by omega
    rw [owner, dif_pos lt, own, ih (by omega)]
    have l := h.leaves ⟨r,lt⟩
    simp only [Choice.leaf, dif_pos lt, leaf, if_pos (show r < 14 by omega)] at l
    rw [l]
variable {s : Fin q → Choice} {H : Draw U q}
def visitors17 (s : Fin q → Choice) (H : Draw U q) :=
  ∀ i, Trace17 (s i) (H.1 i) (fun r => H.2 r i)
def path17 [NeZero U] (c : Choice) : Pth U :=
  (⟨c.u.val % U,Nat.mod_lt _ (NeZero.pos _)⟩,(fromChoice17 c).1.2)
theorem pathTrace17 [NeZero U] (c : Choice) : Trace17 c (path17 (U:=U) c) (fromChoice17 c).2 where
  start := rfl
  ranks _ := rfl
  leaves r := by
    by_cases h : r.val < 14
    · simp [Choice.leaf,leaf,h,lf,path17,fromChoice17]
    · have eq : r = 14 := Fin.ext (by change r.val = 14; omega)
      subst r; rfl
def draw17 [NeZero U] (s : Fin q → Choice) : Draw U q :=
  (fun i => path17 (s i),fun r i => (fromChoice17 (s i)).2 r)
end Pair54.Row
namespace Pair54.Row
open ShrincsGolfCandidate.CodeW Finset
variable {U q : Nat}
noncomputable section
attribute [local instance 10] Classical.propDecidable
abbrev Tail17 := Fin 4 × ((r : Fin 15) → Fin (roundN r))
def tape17 : Tail17 ≃ Tape where
  toFun z r := (if h : r.val < 14 then ⟨0,by simp [h]⟩
      else ⟨z.1.val, by rw [if_neg h]; exact z.1.isLt⟩,z.2 r)
  invFun a := ((a 14).1,fun r => (a r).2)
  left_inv z := rfl
  right_inv a := by
    funext r
    refine Prod.ext (Fin.ext ?_) rfl
    by_cases h : r.val < 14
    · have b : (a r).1.val < 1 := lt_of_lt_of_eq (a r).1.isLt (if_pos h)
      simp [h]
      omega
    · have eq : r = 14 := Fin.ext (by change r.val = 14; omega)
      subst r; rfl
variable [NeZero U]
end
end Pair54.Row

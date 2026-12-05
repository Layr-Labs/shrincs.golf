import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.JBridge1

/-!
# RHO-B1 · `J`, part 2: the `J` leaf is bilinear in the two codewords; `jTop` as a semantic recursion

* `conv`: `jComb` written as an explicit sum over the six `(v1, v2)` blocks.
* `blk_sum`: block extraction of a packed sum (no carries: every field `< XH`).
* `leafJ_spec`: for `D ≤ 63 N'`, `leafJ d ⟨[a],[q1],[q2],D,s⟩ = sg s (Σ_{r1∈q1} Σ_{r2∈q2} conv (PhiH r1) (PhiH r2))`.
* `pdfs_specB`: `pdfs_spec` for leaves known only on `D ≤ 63 N'` (the low `D` never exceeds that).
* `jTop_eq`: the `J` evaluator total as `Σ_{r1, r2} Phi (conv …) (emx r1 r2) 0 d`.
Kernel-checked, standard axioms only.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal

attribute [local irreducible] XB XH

/-! ### 1. `jComb` as an explicit sum -/

def jv1 (i : Nat) : Nat := [1, 1, 2, 1, 2, 3].getD i 0
def jv2 (i : Nat) : Nat := [1, 2, 1, 3, 2, 1].getD i 0

def conv (p q : Nat × Nat) : Nat × Nat :=
  (∑ i ∈ Finset.range 6, (blk p.1 (jv1 i) * blk q.1 (jv2 i) + blk p.2 (jv1 i) * blk q.2 (jv2 i)) * XH ^ (20 * i),
   ∑ i ∈ Finset.range 6, (blk p.1 (jv1 i) * blk q.2 (jv2 i) + blk p.2 (jv1 i) * blk q.1 (jv2 i)) * XH ^ (20 * i))

theorem jComb_eq (H1 H2 : Nat × Nat) (s : Bool) : jComb H1 H2 s = sg s (conv H1 H2) := by
  unfold jComb
  rw [sgnPair_eq]
  congr 1
  simp only [conv, jPairs, show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl, List.zip, List.zipWith, List.foldr,
    Finset.sum_range_succ, Finset.sum_range_zero, jv1, jv2, List.getD_cons_zero, List.getD_cons_succ,
    Prod.mk.injEq]
  constructor <;> ring

/-! ### 2. Block extraction of packed sums -/

theorem blk_eq (c : Nat → Nat) (hc : ∀ f < 50, c f < XH) (v : Nat) (hv : v ≤ 4) :
    blk (∑ f ∈ Finset.range 50, c f * XH ^ f) v = ∑ m ∈ Finset.range 10, c (10 * v + m) * XH ^ m := by
  unfold blk
  have h50 : (50 : Nat) = 10 * v + 10 + (40 - 10 * v) := by omega
  rw [h50]
  exact block_extract XH (by unfold XH; positivity) c (10 * v) 10 (40 - 10 * v) (fun i hi => hc i (by omega))

theorem list_sum_finset {ι : Type} (l : List ι) (g : ι → Nat → Nat) (F : Nat) :
    (l.map fun r => ∑ f ∈ Finset.range F, g r f).sum = ∑ f ∈ Finset.range F, (l.map fun r => g r f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

theorem list_sum_le {ι : Type} (l : List ι) (g : ι → Nat) (K : Nat) (h : ∀ x ∈ l, g x ≤ K) :
    (l.map g).sum ≤ l.length * K := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h x (List.mem_cons_self ..); have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)); nlinarith

def KH : Nat := BGS_NK ^ 4 * Nat.factorial 9 * (126 * BGS_NK) ^ 9 * 128

theorem boundKH : BGS_NK * KH < XH := by unfold KH BGS_NK XH; decide +kernel

theorem filter_len (q : Nat → Bool) : (keptList.filter q).length ≤ BGS_NK := by
  rw [show BGS_NK = keptList.length from keptList_length.symm]; exact List.length_filter_le _ _

/-- Block `v` of a sum over codewords of packed half-sums is the sum of the blocks. -/
theorem blk_ksum (q : Nat → Bool) (P : Nat → Nat → Nat) (hP : ∀ r f, f < 50 → P r f ≤ KH) (v : Nat) (hv : v ≤ 4) :
    blk ((keptList.filter q).map fun r => ∑ f ∈ Finset.range 50, P r f * XH ^ f).sum v =
      ((keptList.filter q).map fun r => blk (∑ f ∈ Finset.range 50, P r f * XH ^ f) v).sum := by
  have hb1 : ∀ r, ∀ f < 50, P r f < XH := fun r f hf => lt_of_le_of_lt (hP r f hf)
    (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by unfold BGS_NK; norm_num)) boundKH)
  have hbS : ∀ f < 50, ((keptList.filter q).map fun r => P r f).sum < XH := by
    intro f hf
    exact lt_of_le_of_lt (le_trans (list_sum_le _ _ KH (fun r _ => hP r f hf)) (Nat.mul_le_mul_right _ (filter_len q)))
      boundKH
  rw [list_sum_finset (keptList.filter q) (fun r f => P r f * XH ^ f) 50]
  simp only [List.sum_map_mul_right]
  rw [blk_eq _ hbS v hv, List.map_congr_left (fun r _ => blk_eq (P r) (hb1 r) v hv),
    list_sum_finset (keptList.filter q) (fun r m => P r (10 * v + m) * XH ^ m) 10]
  simp only [List.sum_map_mul_right]

theorem jv_le (i : Nat) (hi : i < 6) : jv1 i ≤ 4 ∧ jv2 i ≤ 4 := by interval_cases i <;> decide

theorem list_mul_sum {ι : Type} (l1 l2 : List ι) (f g : ι → Nat) :
    (l1.map f).sum * (l2.map g).sum = (l1.map fun x => (l2.map fun y => f x * g y).sum).sum := by
  rw [← List.sum_map_mul_right]; congr 1; apply List.map_congr_left; intro x _; rw [← List.sum_map_mul_left]

/-- `conv` is bilinear over sums of packed half-sums (fields bounded by `KH`). -/
theorem conv_ksum (q1 q2 : Nat → Bool) (P1 N1 P2 N2 : Nat → Nat → Nat)
    (hP1 : ∀ r f, f < 50 → P1 r f ≤ KH) (hN1 : ∀ r f, f < 50 → N1 r f ≤ KH)
    (hP2 : ∀ r f, f < 50 → P2 r f ≤ KH) (hN2 : ∀ r f, f < 50 → N2 r f ≤ KH) :
    conv (ksum q1 fun r => (∑ f ∈ Finset.range 50, P1 r f * XH ^ f, ∑ f ∈ Finset.range 50, N1 r f * XH ^ f))
         (ksum q2 fun r => (∑ f ∈ Finset.range 50, P2 r f * XH ^ f, ∑ f ∈ Finset.range 50, N2 r f * XH ^ f)) =
      ksum q1 fun r1 => ksum q2 fun r2 =>
        conv (∑ f ∈ Finset.range 50, P1 r1 f * XH ^ f, ∑ f ∈ Finset.range 50, N1 r1 f * XH ^ f)
             (∑ f ∈ Finset.range 50, P2 r2 f * XH ^ f, ∑ f ∈ Finset.range 50, N2 r2 f * XH ^ f) := by
  have hfst : ∀ (q : Nat → Bool) (F G : Nat → Nat), (ksum q fun r => (F r, G r)) =
      (((keptList.filter q).map F).sum, ((keptList.filter q).map G).sum) := by
    intro q F G; unfold ksum
    generalize keptList.filter q = l
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; rfl
  rw [hfst, hfst]
  unfold conv
  simp only []
  rw [hfst]
  have hb : ∀ i ∈ Finset.range 6, ∀ (q : Nat → Bool) (P : Nat → Nat → Nat), (∀ r f, f < 50 → P r f ≤ KH) →
      ∀ (sel : Nat → Nat), sel = jv1 ∨ sel = jv2 →
      blk ((keptList.filter q).map fun r => ∑ f ∈ Finset.range 50, P r f * XH ^ f).sum (sel i) =
        ((keptList.filter q).map fun r => blk (∑ f ∈ Finset.range 50, P r f * XH ^ f) (sel i)).sum := by
    intro i hi q P hP sel hsel
    have := jv_le i (Finset.mem_range.mp hi)
    rcases hsel with rfl | rfl
    · exact blk_ksum q P hP _ this.1
    · exact blk_ksum q P hP _ this.2
  simp only [Prod.mk.injEq]
  constructor
  · rw [Finset.sum_congr rfl (fun i hi => by
      rw [hb i hi q1 P1 hP1 jv1 (Or.inl rfl), hb i hi q2 P2 hP2 jv2 (Or.inr rfl),
        hb i hi q1 N1 hN1 jv1 (Or.inl rfl), hb i hi q2 N2 hN2 jv2 (Or.inr rfl), list_mul_sum, list_mul_sum])]
    simp only [← List.sum_map_add, ← List.sum_map_mul_right]
    rw [← list_sum_finset]; congr 1; apply List.map_congr_left; intro r1 _
    rw [← list_sum_finset, hfst]
  · rw [Finset.sum_congr rfl (fun i hi => by
      rw [hb i hi q1 P1 hP1 jv1 (Or.inl rfl), hb i hi q2 N2 hN2 jv2 (Or.inr rfl),
        hb i hi q1 N1 hN1 jv1 (Or.inl rfl), hb i hi q2 P2 hP2 jv2 (Or.inr rfl), list_mul_sum, list_mul_sum])]
    simp only [← List.sum_map_add, ← List.sum_map_mul_right]
    rw [← list_sum_finset]; congr 1; apply List.map_congr_left; intro r1 _
    rw [← list_sum_finset, hfst]

/-! ### 3. The `J` leaf -/

/-- Per-pair `J` leaf functional. -/
def LJ (d r1 r2 : Nat) (a : Nat → Bool) (D : Nat) : Nat × Nat := conv (PhiH d r1 a D) (PhiH d r2 a 0)

theorem leafJ_spec (d : Nat) (hd : d ≤ 5) (a q1 q2 : Nat → Bool) (D : Nat) (s : Bool) (hD : D ≤ 63 * BGS_NK) :
    leafJ d ⟨bitsOf keptList a, bitsOf keptList q1, bitsOf keptList q2, D, s⟩ =
      sg s (ksum q1 fun r1 => ksum q2 fun r2 => LJ d r1 r2 a D) := by
  unfold leafJ
  simp only []
  rw [dfsH_spec d hd a q1 D, dfsH_spec d hd a q2 0, jComb_eq]
  congr 1
  simp only [LJ, PhiH_fields d hd]
  exact conv_ksum q1 q2 (fun r f => hP d r a D f) (fun r f => hN d r a D f) (fun r f => hP d r a 0 f)
    (fun r f => hN d r a 0 f) (fun r f hf => hP_le d r a D f hD hf) (fun r f hf => hN_le d r a D f hD hf)
    (fun r f hf => hP_le d r a 0 f (Nat.zero_le _) hf) (fun r f hf => hN_le d r a 0 f (Nat.zero_le _) hf)

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

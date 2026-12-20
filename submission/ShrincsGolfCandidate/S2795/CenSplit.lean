-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.CenGame

/-!
# Coverage by class and load (`CenSplit.lean`)

Means of the table parts at one position, then over all positions. `y = 1` is the strong tier, `y = 2` the weak one.
-/

namespace ShrincsGolfCandidate.S2795.Cen

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Security
open scoped BigOperators ENNReal

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

/-! ### Table parts as functions of a list -/

theorem get_ofFn {G : (q : Nat) → (Fin q → Choice) → ℚ} {q : Nat} (H : Fin q → Choice) : G (List.ofFn H).length (List.ofFn H).get = G q H := by
  have h : ∀ (l : List Choice) (e : l.length = q), G l.length l.get = G q fun i => l.get (i.cast e.symm) := fun l e => by subst e; rfl
  rw [h _ List.length_ofFn]; congr 1; funext i; simp

/-- Bound on the mean coverage at load `i`, and the table load that it comes from. -/
def mB (k i : Nat) : ℚ := (if i ≤ 64 then Sheet.at2 Sheet.Mt k i else if i ≤ 80 then Sheet.at2 Sheet.Mf k 0 else if i ≤ 96 then Sheet.at2 Sheet.Mf k 1 else
  Sheet.at2 Sheet.Mf k 2 : Nat) / 2 ^ 200
theorem avg_mono (U : Nat) : Monotone fun q => avgSig q (covDir U) := monotone_nat_of_le_succ fun q => by
  unfold avgSig
  rw [← umean_equiv (Fin.consEquiv fun _ : Fin (q + 1) => Choice), umean_prod, ← umean_const Choice (umean _ _)]
  refine umean_mono fun b => umean_mono fun H => covDir_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨i.succ, rfl⟩

theorem mean_le (hT : TableFacts) {k i : Nat} (hk : k < 3) (hi : i ≤ 128) :
    umean (Fin i → Choice) (fun H => covDir (Sheet.own k) (lst (List.ofFn H))) ≤ mB k i := by
  simp only [lst_ofFn]
  change avgSig i (covDir (Sheet.own k)) ≤ _
  unfold mB
  split_ifs with h1 h2 h3
  · exact hT.mean k hk i h1
  · exact (avg_mono _ h2).trans (hT.far k hk 0 (by decide))
  · exact (avg_mono _ h3).trans (hT.far k hk 1 (by decide))
  · exact (avg_mono _ hi).trans (hT.far k hk 2 (by decide))

/-! ### One position -/

/-- Load weights over `2^120`. -/
def wy (y k i : Nat) : Nat := max (Sheet.pe 0 k i) (Sheet.pe y k i)

variable {S : Finset HTPos} {P : Prm Salt GoodDigest} {y : Nat}

theorem wgt_le (S : Finset HTPos) : wgt S ≤ Sheet.Z := by
  have h : ∑ p : HTPos, p.slot = Sheet.Z := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range 3) (g := HTPos.sh) fun p _ => Finset.mem_range.mpr (sh_lt p)]
    have e : ∀ k ∈ Finset.range 3, ∑ p ∈ Finset.univ.filter (fun p : HTPos => p.sh = k), p.slot = Sheet.npos k * Sheet.slot k := fun k hk => by
      rw [Finset.sum_congr rfl fun p hp => show p.slot = Sheet.slot k by rw [← slot_sh, (Finset.mem_filter.mp hp).2], Finset.sum_const,
        card_class k (Finset.mem_range.mp hk), smul_eq_mul]
    rw [Finset.sum_congr rfl e]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    exact Sheet.digest.2.2.2.2.2.2
  rw [← h]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)

theorem rr_cases (S : Finset HTPos) (p : HTPos) : rr S p = ENNReal.ofReal ((Sheet.slot p.sh : ℝ) / (wgt S : Nat)) ∨ rr S p = 0 := by
  unfold rr; rw [slot_sh]; split_ifs; exacts [Or.inl rfl, Or.inr rfl]

/-! ### All positions -/

theorem s3_eq (f : Nat → ℚ) : ∑ k ∈ Finset.range 3, f k = Sheet.s3 f := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; rfl
theorem sh_nonneg (y k : Nat) : 0 ≤ Sheet.sh y k := by unfold Sheet.sh; positivity

/-- **Diagonal** of the second moment over all positions. -/
theorem ev_diag (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) (f : HTPos → List GoodDigest → ℝ≥0∞) (X : Nat → ℚ) (hX : ∀ k < 3, 0 ≤ X k)
    (h : ∀ p, expectedValue (tape P) (f p) ≤ ofQ (X p.sh)) :
    ∑ p, rr S p ^ 2 * expectedValue (tape P) (f p) ≤ ofQ (Sheet.s3 fun k => Sheet.sh y k * (Sheet.slot k / Sheet.Y y * X k)) := by
  have e : ∀ p, rr S p ^ 2 * expectedValue (tape P) (f p) ≤ rr S p * ofQ (Sheet.slot p.sh / Sheet.Y y * X p.sh) := fun p => by
    rw [sq, mul_assoc, qmul (by positivity)]
    exact mul_le_mul' le_rfl (mul_le_mul' (rr_le hy hS p) (h p))
  refine (Finset.sum_le_sum fun p _ => e p).trans ((sum_class hy hS fun k => ofQ (Sheet.slot k / Sheet.Y y * X k)).trans (le_of_eq ?_))
  rw [← s3_eq, qsum _ _ fun k hk => mul_nonneg (sh_nonneg y k) (mul_nonneg (by positivity) (hX k (Finset.mem_range.mp hk)))]
  exact Finset.sum_congr rfl fun k _ => (qmul (sh_nonneg y k) _).symm

/-! ### Coverage of a tape -/

/-- Coverage that is not direct. -/
noncomputable def nd (P : Prm Salt GoodDigest) (t : List GoodDigest) : ℝ≥0∞ := Pr[fun g => covL t g ∧ ¬ covDL t g | P.dist]

end ShrincsGolfCandidate.S2795.Cen

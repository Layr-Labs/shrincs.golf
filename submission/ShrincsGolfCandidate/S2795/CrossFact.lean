import ShrincsGolfCandidate.S2795.CenSecond
import ShrincsGolfCandidate.S2795.FireLoad
import ShrincsGolfCandidate.S2795.CrossCount

/-!
# `CrossFact` (`CrossFact.lean`)

Coverage that is not direct enters the second moment at one position times at most twice the true coverage. That is small unless some round has four
full groups, and then `f4_le` pays.
-/

namespace ShrincsGolfCandidate.S2795.Cross

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Security
open ShrincsGolfCandidate.S2795.Cen
open scoped BigOperators ENNReal

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

theorem sum_true (U : Nat) (l : List Choice) : covDir U (lst l) + ndL U l = covTrue U (lst l) := by
  unfold covDir ndL covTrue
  rw [← umean_add]
  refine umean_congr fun t => ?_
  by_cases h : coveredD U (lst l) t
  · simp [h, covered_of_direct h]
  · by_cases h' : covered U (lst l) t <;> simp [h, h']

theorem ndL_gap (U : Nat) (l : List Choice) : ndL U l = Fire.gap U (lst l) := by
  unfold ndL Fire.gap; exact umean_congr fun t => by split_ifs <;> rfl

theorem cT_nonneg (q : Nat) : 0 ≤ cT q := by unfold cT; positivity

open Classical in
theorem cross_pt {k : Nat} (hk : k < 3) (l : List Choice) :
    cross k l ≤ Fire.gap (Sheet.own k) (lst l) * (2 * cT l.length) + (if Fire.F4 (Sheet.own k) (lst l) then 1 else 0) * ((l.length : ℚ) / 512) ^ 2 := by
  have hU : 2 * (Sheet.own k / 2) = Sheet.own k := (by decide : ∀ k < 3, 2 * (Sheet.own k / 2) = Sheet.own k) k hk
  have h1 := covDir_nonneg (Sheet.own k) (lst l)
  have h2 := ndL_nonneg (Sheet.own k) l
  have h3 := sum_true (Sheet.own k) l
  have h0 := cT_nonneg l.length
  rw [← ndL_gap]
  unfold cross
  split_ifs with hl hF hF
  · have h4 : covTrue (Sheet.own k) (lst l) ≤ _ := covTrue_last hU l
    have h5 := pow_le_pow_left₀ (by linarith) h4 2
    rw [← h3] at h5
    have := mul_nonneg h2 (mul_nonneg zero_le_two h0)
    nlinarith
  · have h4 : covTrue (Sheet.own k) (lst l) ≤ _ := covTrue_le hU hF
    rw [zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_left (by linarith) h2
  · exact add_nonneg (mul_nonneg h2 (mul_nonneg zero_le_two h0)) (mul_nonneg zero_le_one (sq_nonneg _))
  · exact add_nonneg (mul_nonneg h2 (mul_nonneg zero_le_two h0)) (mul_nonneg le_rfl (sq_nonneg _))

/-- Mean per load. -/
def xB (k q : Nat) : ℚ := Fire.gB k q * (2 * cT q) + Fire.f4b q * ((q : ℚ) / 512) ^ 2
def xK (k : Nat) : ℚ := (List.range 128).foldl (fun s i => s + Fire.wF k (i + 1) * xB k (i + 1)) 0

/-- **The sum**: 2^-170.17. -/
theorem x_num : (Sheet.s3 fun k => Sheet.sh 2 k * (Sheet.slot k / Sheet.Y 2 * xK k)) ≤ 57 / 2 ^ 176 := by decide +kernel

theorem cross_mean (hT : TableFacts) {k q : Nat} (hk : k < 3) (hq : q ≤ 128) : umean (Fin q → Choice) (fun H => cross k (List.ofFn H)) ≤ xB k q := by
  classical
  have own : ∀ k < 3, Sheet.own k = 2 ^ (4 + k) := by decide
  have hM : ∀ q ≤ 104, avgSig q (covDir (2 ^ (4 + k))) ≤ (Fire.mN k q : ℚ) / 2 ^ 200 := fun q hq => by
    rw [← own k hk]; unfold Fire.mN
    split_ifs with h1 h2 h3
    · exact hT.mean k hk q h1
    · exact (avg_mono _ h2).trans (hT.far k hk 0 (by decide))
    · exact (avg_mono _ h3).trans (hT.far k hk 1 (by decide))
    · exact (avg_mono _ (show q ≤ 128 by omega)).trans (hT.far k hk 2 (by decide))
  have g := Fire.gap_tab (q := q) hk hM
  have f := Fire.f4_le (4 + k) q
  rw [Fire.pb_eq] at f
  rw [← own k hk] at g f
  refine (umean_mono fun H => cross_pt hk (List.ofFn H)).trans ?_
  simp only [List.length_ofFn, lst_ofFn]
  rw [umean_add, umean_mul_right, umean_mul_right]
  unfold xB
  refine add_le_add (mul_le_mul_of_nonneg_right g (mul_nonneg zero_le_two (cT_nonneg q))) (mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) f) (by positivity))
  exact umean_congr fun H => by split_ifs <;> rfl

theorem cross_nil (k : Nat) : cross k [] = 0 := by unfold cross; rw [ndL_nil, zero_mul, ite_self]

theorem crossSum_le (hT : TableFacts) {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : IsKey S P) (hw : Sheet.Zw ≤ wgt S) : crossSum S P ≤ ofQ (57 / 2 ^ 176) := by
  have hS : Sheet.Y 2 ≤ wgt S := hw
  have hB : ∀ k < 3, ∀ i < 128, 0 ≤ xB k (i + 1) := fun k hk i hi => (umean_nonneg fun H => cross_nonneg k _).trans (cross_mean hT hk (by omega))
  refine qle x_num (ev_diag (by decide) hS (fun p t => ofQ (cross p.sh (chs p t))) xK (fun k hk => ?_) fun p => ?_)
  · unfold xK; rw [Fire.foldl_sum]
    exact Finset.sum_nonneg fun i hi => mul_nonneg (Fire.wF_nonneg _ _) (hB k hk i (Finset.mem_range.mp hi))
  · unfold xK; rw [Fire.foldl_sum]
    exact Fire.ev_loadF hP hS p (cross p.sh) (cross_nonneg _) (cross_nil _) (fun l hl => by unfold cross; rw [if_neg (by omega)]) _
      fun i hi => cross_mean hT (sh_lt p) (by omega)

/-- **`CrossFact`.** -/
theorem CrossFact_proof (hT : TableFacts) : CrossFact := fun _ _ hP hw => qle (by norm_num) (crossSum_le hT hP hw)

/-! ### A smaller second moment, and the closing sum -/

/-- Second moment `2^-167.72`, below `m2S`. -/
def m2C : ℚ := 121 / 100 / 2 ^ 168

theorem m2C_nums : m2X 1 (57 / 2 ^ 176) ≤ m2C ∧ m2X 2 (57 / 2 ^ 176) ≤ 5 * m2C ∧ m2C ≤ m2S := by decide +kernel

theorem strong_second_cross (hT : TableFacts) (hF : FireFact) (S : Finset HTPos) (P : Prm Salt GoodDigest) (hP : IsKey S P) (hM : Sheet.Zm ≤ wgt S) :
    Cov2Hyp P covL LIFETIME EARLY_CAP (ofQ m2C) :=
  qle m2C_nums.1 (second_core hT hF hP (y := 1) (by decide) hM (Zw_le.trans hM) (by positivity) (crossSum_le hT hP (Zw_le.trans hM)))

theorem weak_facts_cross (hT : TableFacts) (hF : FireFact) : WFacts Sheet.Zw (ofQ (3 * Sheet.c)) (ofQ (5 * m2C)) := fun S P hP hM =>
  ⟨weak_value hT hF hP hM, qle m2C_nums.2.1 (second_core hT hF hP (y := 2) (by decide) hM hM (by positivity) (crossSum_le hT hP hM))⟩

/-- The closing sum (last part of `numbers` in `Closing.lean`) with second moment `m` and the constants `2^-e`, `2^-101`. -/
def closes (e : Nat) (m b : ℚ) : Prop :=
  ∀ r ∈ ([Sheet.Bs + Sheet.fire + Sheet.half + 2 / 2 ^ (96 + e) + (2 ^ e * m + 1 / 2 ^ 367) / ((KEYGEN_COMPS / 6 : Nat) : ℚ),
      Sheet.Bs + Sheet.fire + Sheet.half + (1 + 2 ^ 31) / 2 ^ 197 + (2 ^ 101 * m + 1 / 2 ^ 367) / 2 ^ 96] : List ℚ),
    (1 + 1 / 2 ^ 80) * ((1 + 5 * (1 / 2 ^ 20)) * r + 4 * (1 / 2 ^ 160) / ((KEYGEN_COMPS / 6 : Nat) : ℚ)) + 1 / 2 ^ 145 / ((KEYGEN_COMPS / 6 : Nat) : ℚ) ≤ b * (1 / 2 ^ 127)

/-- **Closing sum** with `m2C`. -/
theorem closing_cross : closes 44 m2C (9995 / 10000) := by unfold closes; decide +kernel
/-- The same with `m2S`. -/
theorem closing_m2S : closes 44 m2S (9995 / 10000) := by unfold closes; decide +kernel

end ShrincsGolfCandidate.S2795.Cross

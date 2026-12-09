import ShrincsGolfCandidate.M167_2832.SplitProg
import ShrincsGolfCandidate.M167_2832.SplitPath
import ShrincsGolfCandidate.M167_2832.SplitPack

/-!
# Heavy-path split: the packed path DP and its soundness (`SplitDP.lean`)

A state `(z, m)` holds 700 slots of 320 bits. Slot `s` bounds the mean cost, scale `2 ^ 160`, of every path whose earlier
rounds give `y ^ 20 ≤ 2 ^ -s`. Slots from 480 on come from the price row `D`.
-/

namespace ShrincsGolfCandidate.M167_2832.SplitDP

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.OccFirewall
open ShrincsGolfCandidate.M167_2832.OccDPBridge
open ShrincsGolfCandidate.M167_2832.PairDPBridge
open ShrincsGolfCandidate.M167_2832.PairDPKernel (k2Entry b16Exact k2Entry_le_b16)
open ShrincsGolfCandidate.M167_2832.PairDPLocalData (MCAP PUNIT Q_PAIR tvL1_256 tvL2_256)
open ShrincsGolfCandidate.M167_2832.SplitDefs
open ShrincsGolfCandidate.M167_2832.SplitLaw
open ShrincsGolfCandidate.M167_2832.SplitStep
open ShrincsGolfCandidate.M167_2832.SplitPath
open ShrincsGolfCandidate.M167_2832.SplitPack
open Finset

theorem le_cd (a k : ℕ) : (a : ℚ) / 2 ^ k ≤ (cd a k : ℚ) := by
  rw [div_le_iff₀ (by positivity)]
  have h : a ≤ cd a k * 2 ^ k := by
    unfold cd
    have h1 := Nat.div_add_mod (a + (2 ^ k - 1)) (2 ^ k)
    have h2 := Nat.mod_lt (a + (2 ^ k - 1)) (show 0 < 2 ^ k by positivity)
    rw [mul_comm] at h1; omega
  exact_mod_cast h

theorem cd_le {a k B : ℕ} (h : a ≤ B * 2 ^ k) : cd a k ≤ B := by
  unfold cd
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by positivity), Nat.succ_mul]
  have : 0 < 2 ^ k := by positivity
  omega

/-- `e s ≥ 2 ^ 32 * 2 ^ (24 - s / 20)`. -/
def EOK (e : ℕ → ℕ) : Prop := ∀ s < 700, 2 ^ 1120 ≤ e s ^ 20 * 2 ^ s ∧ (480 ≤ s → e s ≤ 2 ^ 32)

theorem price_le {e : ℕ → ℕ} (he : EOK e) {y : ℚ} {s : ℕ} (hs : s < 700) (hys : y ^ 20 * 2 ^ s ≤ 1) :
    (KAP : ℚ) * y ≤ (e s : ℚ) / 2 ^ 32 := by
  rw [le_div_iff₀ (by positivity)]
  have h1 : (2 : ℚ) ^ 1120 ≤ (e s : ℚ) ^ 20 * 2 ^ s := by exact_mod_cast (he s hs).1
  refine le_of_pow_le_pow_left₀ (n := 20) (by norm_num) (Nat.cast_nonneg _) ?_
  refine le_of_mul_le_mul_right (le_trans ?_ h1) (show (0 : ℚ) < 2 ^ s by positivity)
  calc ((KAP : ℚ) * y * 2 ^ 32) ^ 20 * 2 ^ s = 2 ^ 1120 * (y ^ 20 * 2 ^ s) := by
        rw [show (KAP : ℚ) = 2 ^ 24 by norm_num [KAP], show (2 : ℚ) ^ 1120 = 2 ^ (24 * 20) * 2 ^ (32 * 20) by
          rw [← pow_add], mul_pow, mul_pow, ← pow_mul, ← pow_mul]
        generalize (2 : ℚ) ^ (24 * 20) = a
        generalize (2 : ℚ) ^ (32 * 20) = b
        ring
    _ ≤ 2 ^ 1120 * 1 := by gcongr
    _ = _ := mul_one _

/-- Price row of one round. -/
def nD (is0 : Bool) (q : ℕ) (D : ℕ → ℕ → ℕ) (z m : ℕ) : ℕ :=
  if m ≤ z then cd (∑ j ∈ range (z + 1), k2Entry is0 z m j * ESN (q - z) (fun n => D n (min j 7)) j)
    (256 + 4 * (q - z)) else 0

/-- Bucket law with the row `m = 7`, where the covered fraction counts as 1. -/
def w7 (w : ℕ → ℕ → ℕ → ℕ → ℕ) (z m j b : ℕ) : ℕ :=
  if m = 7 then (if b = 0 then z.choose j * 15 ^ (z - j) * 2 ^ 77 else 0) else w z m j b

/-- Value slots of one round. -/
def nV (w : ℕ → ℕ → ℕ → ℕ → ℕ) (e : ℕ → ℕ) (q : ℕ) (V : ℕ → ℕ → ℕ → ℕ) (D' : ℕ → ℕ → ℕ) (z m s : ℕ) : ℕ :=
  if m ≤ z then
    if s < 480 then cd (∑ j ∈ range (z + 1), ∑ b ∈ range (220 + 1), w7 w z m j b *
      ESN (q - z) (fun n => V n (min j 7) (s + b)) j) (77 + 4 * q)
    else cd (e s * D' z m) 32
  else 0

/-- `w` is the bucket law of the round, loads up to `q`. -/
def WOK (is0 : Bool) {Rk : Type} [Fintype Rk] (word : Rk → ValidCW (if is0 then shape0 else shapeM)) (q : ℕ)
    (w : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ z m, z ≤ q → m ≤ z → m ≤ 6 → ∀ j ≤ z, ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : Nibble),
    Fintype.card Z = z → M.card = m →
      (∀ b, b ≤ DM → wgt is0 word M l j b = (w z m j b : ℚ) / 2 ^ (77 + 4 * z)) ∧
      ∀ b, DM < b → wgt is0 word M l j b = 0

section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Both bounds of a mean cost. -/
structure StOK (F : (I → Owner) → Owner → ℚ → ℚ) (V : ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ) : Prop where
  slot : SlotB F V
  price : ∀ p t y, 0 ≤ y →
    F p t y * 2 ^ 160 ≤ (KAP : ℚ) * y * (D (sameRecent p t).card (min (sameOwner p t).card 7) : ℚ)

theorem min_le_rec (p : I → Owner) (t : Owner) : min (sameOwner p t).card 7 ≤ (sameRecent p t).card :=
  (min_le_left _ _).trans (card_le_card (sameOwner_subset p t))

/-- **One round of the DP is sound.** -/
theorem step_ok (is0 : Bool) {Rk : Type} [Fintype Rk] [Nonempty Rk]
    (word : Rk → ValidCW (if is0 then shape0 else shapeM)) (hloc : PairLocal is0 word)
    (hq : Fintype.card I ≤ Q_PAIR) {w : ℕ → ℕ → ℕ → ℕ → ℕ} (hw : WOK is0 word (Fintype.card I) w)
    {e : ℕ → ℕ} (he : EOK e) {F : (I → Owner) → Owner → ℚ → ℚ} {V : ℕ → ℕ → ℕ → ℕ} {D : ℕ → ℕ → ℕ} (h : StOK F V D) :
    StOK (roundG is0 word F) (nV w e (Fintype.card I) V (nD is0 (Fintype.card I) D)) (nD is0 (Fintype.card I) D) := by
  have hpr : ∀ p t y, 0 ≤ y → roundG is0 word F p t y * 2 ^ 160 ≤ (KAP : ℚ) * y *
      (nD is0 (Fintype.card I) D (sameRecent p t).card (min (sameOwner p t).card 7) : ℚ) := fun p t y hy => by
    refine (round_D is0 word hloc hq D h.price p t hy).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [nD, if_pos (min_le_rec p t)]
    refine le_trans (le_of_eq ?_) (le_cd _ _)
    rw [pow_add, pow_mul]; norm_num
  refine ⟨fun p t y s hy hs hys => ?_, hpr⟩
  rw [nV, if_pos (min_le_rec p t)]
  split_ifs with hs4
  · refine le_trans ?_ (le_cd _ _)
    by_cases hm : 7 ≤ (sameOwner p t).card
    · refine (round_V7 is0 word h.slot p t hy hs hys).trans (le_of_eq ?_)
      rw [min_eq_right hm, pow_add, pow_mul, div_eq_div_iff (by positivity) (by positivity)]
      have : ∀ j ∈ range ((sameRecent p t).card + 1), ∑ b ∈ range (220 + 1), w7 w (sameRecent p t).card 7 j b *
          ESN (Fintype.card I - (sameRecent p t).card) (fun n => V n (min j 7) (s + b)) j =
          (sameRecent p t).card.choose j * 15 ^ ((sameRecent p t).card - j) *
            ESN (Fintype.card I - (sameRecent p t).card) (fun n => V n (min j 7) s) j * 2 ^ 77 := fun j _ => by
        rw [sum_eq_single 0]
        · simp only [w7, if_true, add_zero]; ring
        · intro b _ hb; simp [w7, hb]
        · simp
      rw [sum_congr rfl this, ← sum_mul]
      push_cast; norm_num; ring
    · have hm6 : (sameOwner p t).card ≤ 6 := by omega
      rw [min_eq_left (by omega)]
      have hz : (sameOwner p t).card ≤ (sameRecent p t).card := card_le_card (sameOwner_subset p t)
      have h1 := round_V is0 word h.slot p t hy hs4 hys (w (sameRecent p t).card (sameOwner p t).card)
        fun l j hj => hw _ _ (card_le_univ _) hz hm6 j hj (MZ p t) l (Fintype.card_coe _) (card_MZ p t)
      refine h1.trans (le_of_eq ?_)
      simp only [w7, show (sameOwner p t).card ≠ 7 by omega, if_false]
  · refine (hpr p t y hy).trans ?_
    refine le_trans ?_ (le_cd _ _)
    push_cast
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (price_le he hs hys) (Nat.cast_nonneg _)

/-- Terminal values. -/
def tV (e : ℕ → ℕ) (m s : ℕ) : ℕ := min (cd (tvL1_256 m) 96) (cd (e s * tvL2_256 m) 128)
def tD (m : ℕ) : ℕ := cd (tvL2_256 m) 96

theorem term_ok {e : ℕ → ℕ} (he : EOK e) : StOK (I := I) (GS 0) (fun _ m s => tV e m s) fun _ m => tD m := by
  have h256 : ∀ x : ℚ, x / 2 ^ 256 * 2 ^ 160 = x / 2 ^ 96 := fun x => by
    rw [show (2 : ℚ) ^ 256 = 2 ^ 96 * 2 ^ 160 by norm_num]; field_simp
  constructor
  · intro p t y s hy hs hys
    obtain ⟨h1, h2⟩ := GS_zero p t y hy
    simp only [tV]
    rw [show min (sameOwner p t).card 7 = min (sameOwner p t).card MCAP from rfl, tvL1_256_min_mcap, tvL2_256_min_mcap,
      Nat.cast_min]
    refine le_min ?_ ?_
    · exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ((h256 _).le.trans (le_cd _ _))
    · refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (le_trans ?_ (le_cd _ _))
      rw [mul_assoc, h256]
      refine (mul_le_mul_of_nonneg_right (price_le he hs hys) (by positivity)).trans (le_of_eq ?_)
      push_cast
      rw [show (2 : ℚ) ^ 128 = 2 ^ 32 * 2 ^ 96 by norm_num]; field_simp
  · intro p t y hy
    simp only [tD]
    rw [show min (sameOwner p t).card 7 = min (sameOwner p t).card MCAP from rfl, tvL2_256_min_mcap]
    refine (mul_le_mul_of_nonneg_right (GS_zero p t y hy).2 (by positivity)).trans ?_
    rw [mul_assoc, h256]
    exact mul_le_mul_of_nonneg_left (le_cd _ _) (by positivity)

end
end ShrincsGolfCandidate.M167_2832.SplitDP

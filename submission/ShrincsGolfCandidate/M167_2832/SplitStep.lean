import ShrincsGolfCandidate.M167_2832.SplitLaw

/-!
# Heavy-path split: one round of the path DP (`SplitStep.lean`)

`roundG F` is the mean of `f * F (y * f)` over one round, `f` the covered fraction. A bound `V` of `F` by slots of `y`
gives a bound of `roundG F` (`round_V`, `round_V7`), and a bound `F ≤ KAP * y * D` gives one of the same form (`round_D`).
The first lemmas are copies of private lemmas in `PairDPBridge.lean`.
-/

namespace ShrincsGolfCandidate.M167_2832.SplitStep

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.OccFirewall
open ShrincsGolfCandidate.M167_2832.OccDPBridge
open ShrincsGolfCandidate.M167_2832.OccDP (binom16Q)
open ShrincsGolfCandidate.M167_2832.PairDPBridge
open ShrincsGolfCandidate.M167_2832.PairDPKernel (k2Entry)
open ShrincsGolfCandidate.M167_2832.PairDPLocalData (MCAP PUNIT Q_PAIR)
open ShrincsGolfCandidate.M167_2832.SplitDefs
open ShrincsGolfCandidate.M167_2832.SplitLaw

section
attribute [local instance] Classical.propDecidable

private theorem covGL_iff_covLocalZ {I : Type} [Fintype I] [DecidableEq I]
    {sh : BgsShape} (hm : sh.m = 4) (p : I → Owner) (t : Owner)
    (l : Nibble) (r : I → Nibble) (w : ValidCW sh) (wi : I → ValidCW sh) :
    covGL hm p t l r w wi ↔
      covLocalZ hm (Finset.univ.filter fun i : sameRecent p t => p i.val = t) l
        (fun i : sameRecent p t => r i.val) w
        (fun i : (Finset.univ.filter fun j : sameRecent p t => p j.val = t) => wi i.val.val) := by
  apply forall_congr'; intro d
  apply or_congr
  · constructor
    · rintro ⟨i, hi, hme⟩
      have hiz : i ∈ sameRecent p t := sameOwner_subset p t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      exact ⟨⟨⟨i, hiz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩, hme⟩
    · rintro ⟨⟨⟨i, _⟩, hiM⟩, hme⟩
      exact ⟨i, (Finset.mem_filter.mp hiM).2, hme⟩
  · apply forall_congr'; intro x; apply imp_congr_right; intro _
    constructor
    · rintro ⟨i, hrec, hne, hri⟩
      have hiz : i ∈ sameRecent p t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrec⟩
      refine ⟨⟨i, hiz⟩, ?_, hri⟩
      intro hM; exact hne (Finset.mem_filter.mp hM).2
    · rintro ⟨⟨i, hiz⟩, hnM, hri⟩
      refine ⟨i, (Finset.mem_filter.mp hiz).2, ?_, hri⟩
      intro heq; exact hnM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)

private theorem card_MZ_eq_sameOwner {I : Type} [Fintype I] [DecidableEq I]
    (p : I → Owner) (t : Owner) :
    (Finset.univ.filter fun i : sameRecent p t => p i.val = t).card = (sameOwner p t).card := by
  refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro i hi
    have hiz : i ∈ sameRecent p t := sameOwner_subset p t hi
    exact ⟨⟨i, hiz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩

private theorem sum_hit_single_ind_eq_one {Z : Type} [Fintype Z] [DecidableEq Z]
    (l : Nibble) (rZ : Z → Nibble) :
    ∑ j ∈ Finset.range (Fintype.card Z + 1),
      (if (Finset.univ.filter fun i : Z => rZ i = l).card = j then (1 : ℚ) else 0) = 1 := by
  let j0 := (Finset.univ.filter fun i : Z => rZ i = l).card
  have hj0 : j0 ≤ Fintype.card Z := Finset.card_le_univ _
  rw [Finset.sum_eq_single j0]
  · simp [j0]
  · intro j _ hj; simp [j0, hj.symm]
  · intro hj; exact absurd (Finset.mem_range.mpr (by omega)) hj

private theorem hit_split_card {I : Type} [Fintype I] [DecidableEq I]
    (Z : Finset I) (rZ : Z → Nibble) (rIZ : {i : I // i ∉ Z} → Nibble) (l : Nibble) :
    let r : I → Nibble := fun i => if hi : i ∈ Z then rZ ⟨i, hi⟩ else rIZ ⟨i, hi⟩
    (Z ∩ hitSet r l).card = (Finset.univ.filter fun i : Z => rZ i = l).card ∧
    (hitSet r l).card =
      (Finset.univ.filter fun i : Z => rZ i = l).card +
      (Finset.univ.filter fun i : {i : I // i ∉ Z} => rIZ i = l).card := by
  intro r
  have h1 : (Z ∩ hitSet r l).card = (Finset.univ.filter fun i : Z => rZ i = l).card := by
    refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_inter.mp hi).1⟩) ?_ ?_ ?_
    · intro i hi
      have hm := (Finset.mem_inter.mp hi).1
      have hl := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
      simp only [r, hm, ↓reduceDIte] at hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
    · intro a _ b _ h; exact congrArg Subtype.val h
    · intro ⟨i, hi⟩ h
      have hl := (Finset.mem_filter.mp h).2
      exact ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [r, hi, hl]⟩⟩, rfl⟩
  have h2 : ((Finset.univ \ Z) ∩ hitSet r l).card =
      (Finset.univ.filter fun i : {i : I // i ∉ Z} => rIZ i = l).card := by
    refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_sdiff.mp (Finset.mem_inter.mp hi).1).2⟩) ?_ ?_ ?_
    · intro i hi
      have hnm := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hi).1).2
      have hl := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
      simp only [r, hnm, ↓reduceDIte] at hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
    · intro a _ b _ h; exact congrArg Subtype.val h
    · intro ⟨i, hi⟩ h
      have hl := (Finset.mem_filter.mp h).2
      exact ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [r, hi, hl]⟩⟩, rfl⟩
  have hpart := (hit_partition Z Z (hitSet r l) (Finset.Subset.refl Z)).2
  simp only [Finset.sdiff_self, Finset.empty_inter, Finset.card_empty, add_zero] at hpart
  exact ⟨h1, by rw [hpart, h1, h2]⟩

/-- Binomial sum over `rem` other signatures, denominator `16 ^ rem`. -/
def ESN (rem : Nat) (v : Nat → Nat) (a : Nat) : Nat :=
  ∑ h ∈ Finset.range (rem + 1), rem.choose h * 15 ^ (rem - h) * v (a + h)

noncomputable def ESQ (rem : Nat) (g : Nat → ℚ) (a : Nat) : ℚ :=
  ∑ h ∈ Finset.range (rem + 1), binom16Q rem h * g (a + h)

theorem ESQ_nat (rem : Nat) (v : Nat → Nat) (a : Nat) :
    ESQ rem (fun n => (v n : ℚ)) a = (ESN rem v a : ℚ) / 16 ^ rem := by
  unfold ESQ ESN binom16Q
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun h _ => by ring

theorem ESQ_mul (rem : Nat) (c : ℚ) (g : Nat → ℚ) (a : Nat) : ESQ rem (fun n => c * g n) a = c * ESQ rem g a := by
  unfold ESQ; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ => by ring

theorem ESQ_sum (rem : Nat) {J : Type*} (s : Finset J) (g : J → Nat → ℚ) (a : Nat) :
    ESQ rem (fun n => ∑ b ∈ s, g b n) a = ∑ b ∈ s, ESQ rem (g b) a := by
  unfold ESQ; simp_rw [Finset.mul_sum]; exact Finset.sum_comm

variable {I : Type} [Fintype I] [DecidableEq I] (is0 : Bool) {Rk : Type} [Fintype Rk] [Nonempty Rk]
  (word : Rk → ValidCW (if is0 then shape0 else shapeM))

/-- Signatures with the target's owner, inside `sameRecent`. -/
def MZ (p : I → Owner) (t : Owner) : Finset (sameRecent p t) := Finset.univ.filter fun i => p i.val = t

omit [Nonempty Rk] [Fintype Rk] in
theorem card_MZ (p : I → Owner) (t : Owner) : (MZ p t).card = (sameOwner p t).card := card_MZ_eq_sameOwner p t

omit [Nonempty Rk] in
theorem frc_eq (p : I → Owner) (t : Owner) (l : Nibble) (r : I → Nibble) (wi : I → Rk) :
    frc is0 word p t l r wi =
      covProbZ is0 word (MZ p t) l (fun i => r i.val) (fun i => wi i.val.val) := by
  unfold frc covProbZ
  exact umean_congr fun w => if_congr (covGL_iff_covLocalZ _ p t l r (word w) fun i => word (wi i)) rfl rfl

/-- Mean of `f * F (y * f)` over one round. -/
noncomputable def roundG (F : (I → Owner) → Owner → ℚ → ℚ) (p : I → Owner) (t : Owner) (y : ℚ) : ℚ :=
  umean Nibble fun l => umean (I → Nibble) fun r => umean (I → Rk) fun wi =>
    frc is0 word p t l r wi * F (fun i => (p i).shift (r i)) (t.shift l) (y * frc is0 word p t l r wi)

/-- Bound by a function of the covered fraction and the two hit counts. -/
theorem round_red {F : (I → Owner) → Owner → ℚ → ℚ} {p : I → Owner} {t : Owner} {y c : ℚ} (Φ : ℚ → Nat → Nat → ℚ)
    (h : ∀ l r wi, frc is0 word p t l r wi *
        F (fun i => (p i).shift (r i)) (t.shift l) (y * frc is0 word p t l r wi) ≤
      Φ (frc is0 word p t l r wi) (sameRecent p t ∩ hitSet r l).card (hitSet r l).card)
    (hc : ∀ l, umean (sameRecent p t → Nibble) (fun rZ => umean (MZ p t → Rk) fun wi =>
        ESQ (Fintype.card I - (sameRecent p t).card)
          (Φ (covProbZ is0 word (MZ p t) l rZ wi) (Finset.univ.filter fun i => rZ i = l).card)
          (Finset.univ.filter fun i => rZ i = l).card) ≤ c) :
    roundG is0 word F p t y ≤ c := by
  refine (umean_mono fun l => ?_).trans_eq (umean_const Nibble c)
  refine le_trans ?_ (hc l)
  refine (umean_mono fun r => umean_mono fun wi => h l r wi).trans ?_
  simp_rw [frc_eq is0 word]
  have hw : ∀ r : I → Nibble, umean (I → Rk) (fun wi =>
      Φ (covProbZ is0 word (MZ p t) l (fun i => r i.val) fun i => wi i.val.val)
        (sameRecent p t ∩ hitSet r l).card (hitSet r l).card) =
      umean (MZ p t → Rk) fun wi => Φ (covProbZ is0 word (MZ p t) l (fun i => r i.val) wi)
        (sameRecent p t ∩ hitSet r l).card (hitSet r l).card := fun r => by
    rw [← umean_restrict_finset (MZ p t) (A := Rk), ← umean_restrict_finset (sameRecent p t) (A := Rk)]
  simp_rw [hw]
  rw [umean_split_finset (sameRecent p t)]
  refine umean_mono fun rZ => ?_
  rw [umean_comm]
  refine umean_mono fun wi => le_of_eq ?_
  have harg : ∀ rI : {i : I // i ∉ sameRecent p t} → Nibble,
      (fun i : sameRecent p t => if hi : i.val ∈ sameRecent p t then rZ ⟨i.val, hi⟩ else rI ⟨i.val, hi⟩) = rZ :=
    fun _ => by funext ⟨i, hi⟩; simp [hi]
  have hs := fun rI => hit_split_card (sameRecent p t) rZ rI l
  simp only at hs
  simp_rw [harg, (hs _).1, (hs _).2]
  rw [umean_hit_count16 l fun n => Φ (covProbZ is0 word (MZ p t) l rZ wi)
    (Finset.univ.filter fun i => rZ i = l).card ((Finset.univ.filter fun i => rZ i = l).card + n)]
  unfold ESQ
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

omit [Nonempty Rk] in
theorem frc_nonneg (p : I → Owner) (t : Owner) (l : Nibble) (r : I → Nibble) (wi : I → Rk) :
    0 ≤ frc is0 word p t l r wi := by
  rw [frc_eq]; exact covProbZ_nonneg is0 word _ _ _ _

theorem frc_le_one (p : I → Owner) (t : Owner) (l : Nibble) (r : I → Nibble) (wi : I → Rk) :
    frc is0 word p t l r wi ≤ 1 := by
  rw [frc_eq]; exact covProbZ_le_one is0 word _ _ _ _

/-- Split of a mean over the hit count `j`. -/
theorem sum_hits {Z : Type} [Fintype Z] [DecidableEq Z] (l : Nibble) (g : (Z → Nibble) → ℚ) (E : Nat → ℚ) :
    umean (Z → Nibble) (fun r => g r * E (Finset.univ.filter fun i => r i = l).card) =
      ∑ j ∈ Finset.range (Fintype.card Z + 1),
        umean (Z → Nibble) (fun r => (if (Finset.univ.filter fun i => r i = l).card = j then (1 : ℚ) else 0) * g r) *
          E j := by
  simp_rw [← umean_mul_right, ← umean_sum]
  refine umean_congr fun r => ?_
  rw [Finset.sum_eq_single (Finset.univ.filter fun i => r i = l).card]
  · rw [if_pos rfl, one_mul]
  · intro j _ hj; rw [if_neg (Ne.symm hj)]; ring
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _))) h

variable {F : (I → Owner) → Owner → ℚ → ℚ}

/-- **Price row**: `F ≤ KAP * y * D` goes through one round with the second-moment kernel. -/
theorem round_D (hloc : PairLocal is0 word) (hq : Fintype.card I ≤ Q_PAIR) (D : Nat → Nat → Nat)
    (hF : ∀ p t y, 0 ≤ y →
      F p t y * 2 ^ 160 ≤ (KAP : ℚ) * y * (D (sameRecent p t).card (min (sameOwner p t).card 7) : ℚ))
    (p : I → Owner) (t : Owner) {y : ℚ} (hy : 0 ≤ y) :
    roundG is0 word F p t y * 2 ^ 160 ≤ (KAP : ℚ) * y *
      (((∑ j ∈ Finset.range ((sameRecent p t).card + 1), k2Entry is0 (sameRecent p t).card (min (sameOwner p t).card 7) j *
        ESN (Fintype.card I - (sameRecent p t).card) (fun n => D n (min j 7)) j : Nat) : ℚ) /
          (2 ^ 256 * 16 ^ (Fintype.card I - (sameRecent p t).card))) := by
  rw [← le_div_iff₀ (by positivity)]
  refine round_red is0 word (fun f j n => (KAP : ℚ) * y / 2 ^ 160 * f ^ 2 * (D n (min j 7) : ℚ)) ?_ ?_
  · intro l r wi
    have h := hF (fun i => (p i).shift (r i)) (t.shift l) _ (mul_nonneg hy (frc_nonneg is0 word p t l r wi))
    rw [recent_shift, owner_shift] at h
    have h2 := mul_le_mul_of_nonneg_left h (frc_nonneg is0 word p t l r wi)
    rw [← sub_nonneg] at h2 ⊢
    have : (0 : ℚ) ≤ 1 / 2 ^ 160 := by positivity
    have h3 := mul_nonneg this h2
    refine h3.trans_eq ?_
    field_simp
  · intro l
    simp_rw [ESQ_mul, ESQ_nat, umean_mul_right, umean_mul_left]
    simp_rw [mul_assoc, umean_mul_left]
    rw [sum_hits l (fun rZ => umean (MZ p t → Rk) fun wi => covProbZ is0 word (MZ p t) l rZ wi ^ 2)
      fun j => (ESN (Fintype.card I - (sameRecent p t).card) (fun n => D n (min j 7)) j : ℚ) /
        16 ^ (Fintype.card I - (sameRecent p t).card)]
    have hz : Fintype.card (sameRecent p t) = (sameRecent p t).card := Fintype.card_coe _
    rw [hz]
    have hk : ∀ j ∈ Finset.range ((sameRecent p t).card + 1),
        umean (sameRecent p t → Nibble) (fun r =>
          (if (Finset.univ.filter fun i => r i = l).card = j then (1 : ℚ) else 0) *
            umean (MZ p t → Rk) fun wi => covProbZ is0 word (MZ p t) l r wi ^ 2) ≤
        (k2Entry is0 (sameRecent p t).card (min (sameOwner p t).card 7) j : ℚ) / 2 ^ 256 := fun j hj => by
      have h := k2_hit_bound is0 word hloc (MZ p t) l (j := j)
        (by rw [hz]; exact (Finset.card_le_univ _).trans hq) (by rw [hz]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      simp only [umean_mul_left, hz] at h
      rw [show (MZ p t).card = (sameOwner p t).card from card_MZ_eq_sameOwner p t] at h
      exact h.trans_eq (by norm_num [PUNIT, MCAP, PairDPLocalData.PBITS])
    have hsum := Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hk j hj)
      (show (0 : ℚ) ≤ (ESN (Fintype.card I - (sameRecent p t).card) (fun n => D n (min j 7)) j : ℚ) /
        16 ^ (Fintype.card I - (sameRecent p t).card) by positivity)
    have hc : (0 : ℚ) ≤ (KAP : ℚ) * y / 2 ^ 160 := by positivity
    refine (mul_le_mul_of_nonneg_left hsum hc).trans_eq ?_
    push_cast
    simp only [Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by field_simp

/-- Slot bound: `y ^ 20 ≤ 2 ^ -s` gives the value in slot `s`. -/
def SlotB (F : (I → Owner) → Owner → ℚ → ℚ) (V : Nat → Nat → Nat → Nat) : Prop :=
  ∀ p t y s, 0 ≤ y → s < JS + DM → y ^ RB * 2 ^ s ≤ 1 →
    F p t y * 2 ^ 160 ≤ (V (sameRecent p t).card (min (sameOwner p t).card 7) s : ℚ)

/-- **Row `m = 7`**: the covered fraction is bounded by 1. -/
theorem round_V7 {V : Nat → Nat → Nat → Nat} (hF : SlotB F V) (p : I → Owner) (t : Owner) {y : ℚ} (hy : 0 ≤ y)
    {s : Nat} (hs : s < JS + DM) (hys : y ^ RB * 2 ^ s ≤ 1) :
    roundG is0 word F p t y * 2 ^ 160 ≤
      ((∑ j ∈ Finset.range ((sameRecent p t).card + 1), (sameRecent p t).card.choose j *
        15 ^ ((sameRecent p t).card - j) *
        ESN (Fintype.card I - (sameRecent p t).card) (fun n => V n (min j 7) s) j : Nat) : ℚ) / 16 ^ Fintype.card I := by
  have hzI : (sameRecent p t).card ≤ Fintype.card I := Finset.card_le_univ _
  rw [← le_div_iff₀ (by positivity)]
  refine round_red is0 word (fun _ j n => 1 / 2 ^ 160 * (V n (min j 7) s : ℚ)) ?_ ?_
  · intro l r wi
    have h0 := frc_nonneg is0 word p t l r wi
    have h1 := frc_le_one is0 word p t l r wi
    have h := hF (fun i => (p i).shift (r i)) (t.shift l) (y * frc is0 word p t l r wi) s (mul_nonneg hy h0) hs
      (le_trans (by gcongr; exact mul_le_of_le_one_right hy h1) hys)
    rw [recent_shift, owner_shift] at h
    have hV : (0 : ℚ) ≤ (V (hitSet r l).card (min (sameRecent p t ∩ hitSet r l).card 7) s : ℚ) := Nat.cast_nonneg _
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_assoc]
    exact (mul_le_mul_of_nonneg_left h h0).trans (mul_le_of_le_one_left hV h1)
  · intro l
    simp_rw [ESQ_mul, ESQ_nat, umean_const]
    rw [umean_hit_count16 l fun j => 1 / 2 ^ 160 *
      ((ESN (Fintype.card I - (sameRecent p t).card) (fun n => V n (min j 7) s) j : ℚ) /
        16 ^ (Fintype.card I - (sameRecent p t).card)), Fintype.card_coe]
    apply le_of_eq
    push_cast
    rw [Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold binom16Q
    rw [show (16 : ℚ) ^ Fintype.card I = 16 ^ (sameRecent p t).card * 16 ^ (Fintype.card I - (sameRecent p t).card) by
      rw [← pow_add, Nat.add_sub_cancel' hzI]]
    push_cast; field_simp

/-- Every covered fraction in `(0, 1]` has a bucket. -/
theorem exists_bucket {f : ℚ} (h0 : 0 < f) (h1 : f ≤ 1) : ∃ b, InB f b := by
  have hp : 0 < f ^ RB := pow_pos h0 _
  have hex : ∃ b : Nat, 1 < f ^ RB * 2 ^ (b + 1) := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / f ^ RB) (by norm_num : (1 : ℚ) < 2)
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ hp] at hn
    calc (1 : ℚ) < 2 ^ n * f ^ RB := hn
      _ ≤ 2 ^ (n + 1) * f ^ RB := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) n.le_succ) hp.le
      _ = _ := mul_comm _ _
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h, pow_zero, mul_one]; exact pow_le_one₀ h0.le h1
  · have := Nat.find_min hex (Nat.sub_lt h one_pos)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega, not_lt] at this; exact this

/-- **Rows `m ≤ 6`**: one round with the bucket law `w`. -/
theorem round_V {V : Nat → Nat → Nat → Nat} (hF : SlotB F V) (p : I → Owner) (t : Owner) {y : ℚ} (hy : 0 ≤ y)
    {s : Nat} (hs : s < JS) (hys : y ^ RB * 2 ^ s ≤ 1) (w : Nat → Nat → Nat)
    (hw : ∀ l j, j ≤ (sameRecent p t).card →
      (∀ b, b ≤ DM → wgt is0 word (MZ p t) l j b = (w j b : ℚ) / 2 ^ (77 + 4 * (sameRecent p t).card)) ∧
      ∀ b, DM < b → wgt is0 word (MZ p t) l j b = 0) :
    roundG is0 word F p t y * 2 ^ 160 ≤
      ((∑ j ∈ Finset.range ((sameRecent p t).card + 1), ∑ b ∈ Finset.range (DM + 1), w j b *
        ESN (Fintype.card I - (sameRecent p t).card) (fun n => V n (min j 7) (s + b)) j : Nat) : ℚ) /
          2 ^ (77 + 4 * Fintype.card I) := by
  have hzI : (sameRecent p t).card ≤ Fintype.card I := Finset.card_le_univ _
  -- buckets above `DM` do not occur
  have hbk : ∀ (l : Nibble) (rZ : sameRecent p t → Nibble) (wi : MZ p t → Rk) (b : Nat), DM < b →
      InB (covProbZ is0 word (MZ p t) l rZ wi) b → covProbZ is0 word (MZ p t) l rZ wi = 0 := by
    intro l rZ wi b hb hin
    have hj : (Finset.univ.filter fun i => rZ i = l).card ≤ (sameRecent p t).card :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_coe _)
    have h0 := (hw l _ hj).2 b hb
    unfold wgt umean at h0
    have hnn : ∀ (r : sameRecent p t → Nibble) (wi' : MZ p t → Rk), (0 : ℚ) ≤
        if (Finset.univ.filter fun i => r i = l).card = (Finset.univ.filter fun i => rZ i = l).card ∧
          InB (covProbZ is0 word (MZ p t) l r wi') b then covProbZ is0 word (MZ p t) l r wi' else 0 :=
      fun r wi' => by split_ifs; exacts [covProbZ_nonneg is0 word _ _ _ _, le_rfl]
    rw [div_eq_zero_iff, or_iff_left (by positivity),
      Finset.sum_eq_zero_iff_of_nonneg fun r _ => div_nonneg (Finset.sum_nonneg fun _ _ => hnn r _) (by positivity)] at h0
    have h1 := h0 rZ (Finset.mem_univ _)
    rw [div_eq_zero_iff, or_iff_left (by positivity),
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ => hnn rZ _] at h1
    have h2 := h1 wi (Finset.mem_univ _)
    rwa [if_pos ⟨rfl, hin⟩] at h2
  rw [← le_div_iff₀ (by positivity)]
  refine round_red is0 word (fun f j n => ∑ b ∈ Finset.range (DM + 1),
    (1 / 2 ^ 160 * if InB f b then f else 0) * (V n (min j 7) (s + b) : ℚ)) ?_ ?_
  · intro l r wi
    have h0 := frc_nonneg is0 word p t l r wi
    have hnn : ∀ b ∈ Finset.range (DM + 1), (0 : ℚ) ≤
        (1 / 2 ^ 160 * if InB (frc is0 word p t l r wi) b then frc is0 word p t l r wi else 0) *
          (V (hitSet r l).card (min (sameRecent p t ∩ hitSet r l).card 7) (s + b) : ℚ) :=
      fun b _ => mul_nonneg (mul_nonneg (by positivity) (by split_ifs; exacts [h0, le_rfl])) (Nat.cast_nonneg _)
    rcases h0.eq_or_lt with hz | hpos
    · refine le_trans ?_ (Finset.sum_nonneg hnn); rw [← hz, zero_mul]
    obtain ⟨b, hb⟩ := exists_bucket hpos (frc_le_one is0 word p t l r wi)
    have hbD : b ≤ DM := by
      by_contra hlt
      have := hbk l (fun i => r i.val) (fun i => wi i.val.val) b (not_le.mp hlt) (by rw [← frc_eq]; exact hb)
      rw [← frc_eq] at this; exact hpos.ne' this
    refine le_trans ?_ (Finset.single_le_sum hnn (Finset.mem_range.mpr (Nat.lt_succ_of_le hbD)))
    have h := hF (fun i => (p i).shift (r i)) (t.shift l) (y * frc is0 word p t l r wi) (s + b) (mul_nonneg hy h0)
      (by omega) (by
        calc (y * frc is0 word p t l r wi) ^ RB * 2 ^ (s + b)
            = (y ^ RB * 2 ^ s) * (frc is0 word p t l r wi ^ RB * 2 ^ b) := by rw [mul_pow, pow_add]; ring
          _ ≤ 1 * 1 := mul_le_mul hys hb.1 (by positivity) zero_le_one
          _ = 1 := one_mul _)
    rw [recent_shift, owner_shift] at h
    rw [if_pos hb]
    have h3 := mul_le_mul_of_nonneg_left h h0
    rw [one_div, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_assoc]
    exact h3
  · intro l
    simp_rw [ESQ_sum, ESQ_mul, ESQ_nat, umean_sum, umean_mul_right]
    have hb : ∀ b ∈ Finset.range (DM + 1),
        umean (sameRecent p t → Nibble) (fun rZ => umean (MZ p t → Rk) (fun wi =>
          1 / 2 ^ 160 * if InB (covProbZ is0 word (MZ p t) l rZ wi) b then covProbZ is0 word (MZ p t) l rZ wi else 0) *
            ((ESN (Fintype.card I - (sameRecent p t).card)
              (fun n => V n (min (Finset.univ.filter fun i => rZ i = l).card 7) (s + b))
              (Finset.univ.filter fun i => rZ i = l).card : ℚ) / 16 ^ (Fintype.card I - (sameRecent p t).card))) =
        ∑ j ∈ Finset.range ((sameRecent p t).card + 1), 1 / 2 ^ 160 * ((w j b : ℚ) / 2 ^ (77 + 4 * (sameRecent p t).card)) *
          ((ESN (Fintype.card I - (sameRecent p t).card) (fun n => V n (min j 7) (s + b)) j : ℚ) /
            16 ^ (Fintype.card I - (sameRecent p t).card)) := fun b hb => by
      rw [sum_hits l (fun rZ => umean (MZ p t → Rk) (fun wi =>
          1 / 2 ^ 160 * if InB (covProbZ is0 word (MZ p t) l rZ wi) b then covProbZ is0 word (MZ p t) l rZ wi else 0))
        fun j => (ESN (Fintype.card I - (sameRecent p t).card) (fun n => V n (min j 7) (s + b)) j : ℚ) /
          16 ^ (Fintype.card I - (sameRecent p t).card), Fintype.card_coe]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← (hw l j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).1 b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))]
      congr 1
      unfold wgt
      rw [← umean_mul_left]
      refine umean_congr fun r => ?_
      rw [← umean_mul_left, ← umean_mul_left]
      refine umean_congr fun wi => ?_
      by_cases h1 : (Finset.univ.filter fun i => r i = l).card = j
      · rw [if_pos h1, one_mul]; exact congrArg _ (if_congr (by simp only [h1, true_and]) rfl rfl)
      · rw [if_neg h1, zero_mul, if_neg fun h : _ ∧ _ => h1 h.1, mul_zero]
    rw [Finset.sum_congr rfl hb, Finset.sum_comm]
    apply le_of_eq
    have h16 : (2 : ℚ) ^ (77 + 4 * Fintype.card I) =
        2 ^ (77 + 4 * (sameRecent p t).card) * 16 ^ (Fintype.card I - (sameRecent p t).card) := by
      rw [show (16 : ℚ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_add]; congr 1; omega
    push_cast
    rw [h16]
    simp only [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by field_simp

end
end ShrincsGolfCandidate.M167_2832.SplitStep

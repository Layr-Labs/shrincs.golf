import ShrincsGolfCandidate.M167_2832.MergeLocal
import ShrincsGolfCandidate.M167_2832.SplitPath

/-!
# Pair recursion with the exact merge table (`MergeStep.lean`)

`stepV1J` replaces `PairDPKernel.stepV1Def`: for owner loads below `MCAP` the same-leaf term uses the exact table `J` in place
of the product of two square roots. `stepV1J_round_bound` replaces `PairDPBridge.stepV1_round_bound`, `stepJ_bound` replaces
`stepPairDef_bound` and `passSuf_bound` replaces `passSuf_pair_bound`. Large parts of `stepV1J_raw` are copied from
`PairDPBridge.stepV1Raw_round_bound`.
-/

namespace ShrincsGolfCandidate.M167_2832.MergeStep

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.OccLocal
open ShrincsGolfCandidate.M167_2832.OccDP (cdiv cdiv_le_rat binom16Q)
open ShrincsGolfCandidate.M167_2832.OccFirewall
open ShrincsGolfCandidate.M167_2832.OccDPBridge
open ShrincsGolfCandidate.M167_2832.PairDPLocalData
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPBridge
open ShrincsGolfCandidate.M167_2832.SplitLocal (wd cov_mass)
open ShrincsGolfCandidate.M167_2832.MergeLocal (mc merge15 merge_mean)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false

/-! ### Definitions -/

/-- Same last symbol, different owners, owner loads `m1`, `m2` below `MCAP`. -/
def stepV1JRaw (J : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (q : Nat) (st : PairState) (z m1 m2 : Nat) : Nat :=
  if m1 + m2 ≤ z then
    let rem := q - z
    let c := z - m1 - m2
    let sSame := cdiv (∑ v1 ∈ Finset.range (m1 + 1), ∑ v2 ∈ Finset.range (m2 + 1), ∑ jc ∈ Finset.range (c + 1),
        m1.choose v1 * m2.choose v2 * c.choose jc * 15 ^ (z - (v1 + v2 + jc)) *
          J v1 (m1 - v1) v2 (m2 - v2) (c - jc) * esStep st.vs rem (v1 + v2 + jc) (min (v1 + v2 + jc) MCAP)) (16 ^ z)
    let sDiff := ∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z - a + 1),
      pRnd1 (sqSEntry false z m1 a b * sqSEntry false z m2 b a) * e2Step st.v2 rem a (min a MCAP) b (min b MCAP)
    min PUNIT (cdiv (sSame + 15 * sDiff) (16 * PUNIT))
  else PUNIT

def stepV1J (J : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (q : Nat) (st : PairState) (z m1 m2 : Nat) : Nat :=
  if m1 < MCAP ∧ m2 < MCAP then (if m1 ≤ m2 then stepV1JRaw J q st z m1 m2 else stepV1JRaw J q st z m2 m1)
  else stepV1Def q st z m1 m2

def stepJ (J : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (q : Nat) (is0 : Bool) (st : PairState) : PairState where
  vs z m := stepVsDef q is0 st z m
  v1 z m1 m2 := if is0 then PUNIT else stepV1J J q st z m1 m2
  v2 z1 m1 z2 m2 := stepV2Def q is0 st z1 m1 z2 m2

def stateJ (J : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (q : Nat) : Nat → PairState
  | 0 => initPairState
  | d + 1 => stepJ J q (d == 10) (stateJ J q d)

/-- `J` bounds the exact merge table in units of `PUNIT`, for at most `Q` signatures. -/
def MergeHyp (Q : ℕ) {Rk : Type} [Fintype Rk] (word : Rk → ValidCW shapeM) (J : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∃ c : Fin 4 → ℕ, (∀ x d, wd false word x d ≤ c d) ∧ ∃ ν : FracCell.G c → ℚ,
    (∀ s, FracCell.mass (wd false word) s = ∑ t, if s ≤ t then ν t else 0) ∧
    ∀ v1 o1 v2 o2 u, v1 + o1 < MCAP → v2 + o2 < MCAP → v1 + o1 + (v2 + o2) + u ≤ Q →
      merge15 (wd false word) ν v1 o1 v2 o2 u ≤ (J v1 o1 v2 o2 u : ℚ) / (PUNIT : ℚ)

/-! ### Independence of the two owners -/

theorem indep {α A : Type*} [Fintype α] [DecidableEq α] [Fintype A] [Nonempty A] (S1 S2 : Finset α)
    (hd : Disjoint S1 S2) (f : (S1 → A) → ℚ) (g : (S2 → A) → ℚ) :
    umean (α → A) (fun w => f (fun i => w i) * g (fun i => w i)) = umean (S1 → A) f * umean (S2 → A) g := by
  rw [umean_split3_finset S1 S2 hd]
  have h1 : ∀ (a : S1 → A) (b : S2 → A) (x : {i : α // i ∉ S1 ∧ i ∉ S2} → A),
      (fun i : S1 => (funSplit3Equiv S1 S2 hd).symm (a, b, x) i) = a := fun a b x => by
    funext i; simp [funSplit3Equiv]
  have h2 : ∀ (a : S1 → A) (b : S2 → A) (x : {i : α // i ∉ S1 ∧ i ∉ S2} → A),
      (fun i : S2 => (funSplit3Equiv S1 S2 hd).symm (a, b, x) i) = b := fun a b x => by
    funext i; simp [funSplit3Equiv, Finset.disjoint_right.mp hd i.2]
  simp_rw [h1, h2, umean_const, umean_mul_left, umean_mul_right]

section
attribute [local instance] Classical.decEq Classical.propDecidable

theorem umean_cov {Rk : Type} [Fintype Rk] (word : Rk → ValidCW shapeM) {c : Fin 4 → ℕ}
    (hcap : ∀ x d, wd false word x d ≤ c d) {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : Nibble)
    (r : Z → Nibble) : umean (M → Rk) (fun w => covProbZ false word M l r w) = mc (wd false word) c l r M := by
  simp_rw [cov_mass false word hcap M l r]
  unfold umean mc
  rw [Fintype.card_fun, Nat.cast_pow]

theorem two_owners {I Rk : Type} [Fintype I] [DecidableEq I] [Fintype Rk] [Nonempty Rk] (word : Rk → ValidCW shapeM)
    {c : Fin 4 → ℕ} (hcap : ∀ x d, wd false word x d ≤ c d) (Z : Finset I) (M1 M2 : Finset Z) (hd : Disjoint M1 M2)
    (l : Nibble) (r : Z → Nibble) :
    umean (I → Rk) (fun wi => covProbZ false word M1 l r (fun i : M1 => wi i.val.val) *
      covProbZ false word M2 l r (fun i : M2 => wi i.val.val)) =
      mc (wd false word) c l r M1 * mc (wd false word) c l r M2 := by
  rw [umean_restrict_finset Z (fun w : Z → Rk => covProbZ false word M1 l r (fun i : M1 => w i.val) *
    covProbZ false word M2 l r (fun i : M2 => w i.val)), indep M1 M2 hd, umean_cov word hcap, umean_cov word hcap]

/-! ### The step -/

theorem stepV1J_raw {I : Type} [Fintype I] [DecidableEq I] {Rk : Type} [Fintype Rk] [Nonempty Rk]
    (word : Rk → ValidCW shapeM) (hloc : PairLocal false word) {J : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {Q : ℕ}
    (hJ : MergeHyp Q word J) (hQ : Fintype.card I ≤ Q) (st : PairState)
    (hst_mcap : pairStateMinMcapInv st) (hq : Fintype.card I ≤ Q_PAIR)
    {F : (I → Owner) → Owner → Owner → ℚ} (hF : PairStateBound st F)
    (p : I → Owner) (t1 t2 : Owner) (hne : t1 ≠ t2) (hrec : t1.recent = t2.recent)
    (hl1 : (sameOwner p t1).card < MCAP) (hl2 : (sameOwner p t2).card < MCAP) :
    roundStepF false word F p t1 t2 ≤
      (stepV1JRaw J (Fintype.card I) st (sameRecent p t1).card (sameOwner p t1).card (sameOwner p t2).card : ℚ) /
        (PUNIT : ℚ) := by
  obtain ⟨cp, hcap, ν, hν, hJ⟩ := hJ
  let q := Fintype.card I
  let Z := sameRecent p t1
  have hZ2 : sameRecent p t2 = Z := by ext i; simp [Z, sameRecent, hrec]
  let z := Z.card
  let m1 := (sameOwner p t1).card
  let m2 := (sameOwner p t2).card
  let rem := q - z
  have hz_card : Fintype.card Z = z := Fintype.card_coe Z
  have hrem_card : Fintype.card {i : I // i ∉ Z} = rem := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  let M1Z : Finset Z := Finset.univ.filter fun i : Z => p i.val = t1
  let M2Z : Finset Z := Finset.univ.filter fun i : Z => p i.val = t2
  have hM1c : M1Z.card = m1 := card_MZ_eq_sameOwner p t1
  have hM2c : M2Z.card = m2 := by
    have := card_MZ_eq_sameOwner p t2
    refine (Finset.card_bij (fun i _ => ⟨i.val, hZ2.symm ▸ i.property⟩) ?_ ?_ ?_).trans this
    · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro a _ b _ h; exact Subtype.ext (congrArg (Subtype.val : sameRecent p t2 → I) h)
    · intro ⟨i, hi⟩ h; exact ⟨⟨i, hZ2 ▸ hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩, rfl⟩
  have hdisjM : Disjoint M1Z M2Z := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hm12_le_z : m1 + m2 ≤ z := by
    rw [← hM1c, ← hM2c, ← Finset.card_union_of_disjoint hdisjM, ← hz_card]
    exact Finset.card_le_univ _
  let c := z - m1 - m2
  have h1 : roundStepF false word F p t1 t2 ≤ 1 := (roundStepF_bounds false word hF.1 p t1 t2).2
  have hsplit : roundStepF false word F p t1 t2 =
      (1 / 16 : ℚ) * umean Nibble (fun l =>
        umean (I → Nibble) fun r => umean (Rk) fun w1 => umean (Rk) fun w2 =>
          umean (I → Rk) fun wi =>
            (if covGL (sh := shapeM) shapeM_m p t1 l r (word w1) (fun i => word (wi i)) ∧
                covGL (sh := shapeM) shapeM_m p t2 l r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
              F (fun i => (p i).shift (r i)) (t1.shift l) (t2.shift l)) +
      (15 / 16 : ℚ) * umean NePair (fun lp =>
        umean (I → Nibble) fun r => umean (Rk) fun w1 => umean (Rk) fun w2 =>
          umean (I → Rk) fun wi =>
            (if covGL (sh := shapeM) shapeM_m p t1 lp.val.1 r (word w1) (fun i => word (wi i)) ∧
                covGL (sh := shapeM) shapeM_m p t2 lp.val.2 r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
              F (fun i => (p i).shift (r i)) (t1.shift lp.val.1) (t2.shift lp.val.2)) :=
    umean_nibble_pair_split _
  have hSame : umean Nibble (fun l =>
      umean (I → Nibble) fun r => umean (Rk) fun w1 => umean (Rk) fun w2 =>
        umean (I → Rk) fun wi =>
          (if covGL (sh := shapeM) shapeM_m p t1 l r (word w1) (fun i => word (wi i)) ∧
              covGL (sh := shapeM) shapeM_m p t2 l r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
            F (fun i => (p i).shift (r i)) (t1.shift l) (t2.shift l)) ≤
      ((cdiv (∑ v1 ∈ Finset.range (m1 + 1), ∑ v2 ∈ Finset.range (m2 + 1), ∑ jc ∈ Finset.range (c + 1),
          m1.choose v1 * m2.choose v2 * c.choose jc * 15 ^ (z - (v1 + v2 + jc)) *
            J v1 (m1 - v1) v2 (m2 - v2) (c - jc) *
              esStep st.vs rem (v1 + v2 + jc) (min (v1 + v2 + jc) MCAP)) (16 ^ z) : Nat) : ℚ) /
        ((PUNIT : ℚ) * (PUNIT : ℚ)) := by
    let CZ := {i : Z // i ∉ M1Z ∧ i ∉ M2Z}
    have hM1Zc : Fintype.card M1Z = m1 := by rw [Fintype.card_coe, hM1c]
    have hM2Zc : Fintype.card M2Z = m2 := by rw [Fintype.card_coe, hM2c]
    have hCZc : Fintype.card {i : Z // i ∉ M1Z ∧ i ∉ M2Z} = c := by
      have heq : {i : Z // i ∉ M1Z ∧ i ∉ M2Z} ≃ {i : Z // i ∉ M1Z ∪ M2Z} :=
        { toFun := fun x => ⟨x.val, by simp [x.property.1, x.property.2]⟩
          invFun := fun x => ⟨x.val, by have h := x.property; simp only [Finset.mem_union, not_or] at h; exact h⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr heq, Fintype.card_subtype_compl, Fintype.card_coe (M1Z ∪ M2Z),
          Finset.card_union_of_disjoint hdisjM, hz_card, hM1c, hM2c]
      omega
    refine (umean_mono fun l => ?_).trans_eq (umean_const _ _)
    have ht_eq : t1.shift l = t2.shift l := Owner.shift_eq.mpr ⟨hrec, rfl⟩
    have hFstep (r : I → Nibble) :
        umean (Rk) (fun w1 => umean (Rk) fun w2 => umean (I → Rk) fun wi =>
          (if covGL (sh := shapeM) shapeM_m p t1 l r (word w1) (fun i => word (wi i)) ∧
              covGL (sh := shapeM) shapeM_m p t2 l r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
            F (fun i => (p i).shift (r i)) (t1.shift l) (t2.shift l)) ≤
        (umean (I → Rk) fun wi =>
          covProbZ false word M1Z l (fun i : Z => r i.val) (fun i : M1Z => wi i.val.val) *
          covProbZ false word M2Z l (fun i : Z => r i.val) (fun i : M2Z => wi i.val.val)) *
        ((st.vs (hitSet r l).card (min (Z ∩ hitSet r l).card MCAP) : ℚ) / (PUNIT : ℚ)) := by
      simp_rw [umean_mul_right]
      have hF' : F (fun i => (p i).shift (r i)) (t1.shift l) (t2.shift l) ≤
          (st.vs (hitSet r l).card (min (Z ∩ hitSet r l).card MCAP) : ℚ) / (PUNIT : ℚ) := by
        rw [← ht_eq]
        have h := hF.2.1 (fun i => (p i).shift (r i)) (t1.shift l)
        simp only [recent_shift, owner_shift] at h
        rwa [← hst_mcap.1] at h
      have hcov : umean (Rk) (fun w1 => umean (Rk) fun w2 => umean (I → Rk) fun wi =>
            if covGL (sh := shapeM) shapeM_m p t1 l r (word w1) (fun i => word (wi i)) ∧
               covGL (sh := shapeM) shapeM_m p t2 l r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) =
          umean (I → Rk) (fun wi =>
            covProbZ false word M1Z l (fun i : Z => r i.val) (fun i : M1Z => wi i.val.val) *
            covProbZ false word M2Z l (fun i : Z => r i.val) (fun i : M2Z => wi i.val.val)) := by
        conv_lhs => enter [2, w1]; rw [umean_comm]
        rw [umean_comm]
        refine umean_congr fun wi => ?_
        unfold covProbZ; dsimp only
        rw [← umean_mul_right]
        refine umean_congr fun w1 => ?_
        rw [← umean_mul_left]
        refine umean_congr fun w2 => ?_
        have e1 := covGL_iff_covLocalZR (sh := shapeM) shapeM_m word p t1 l r w1 wi
        have e2 : covGL (sh := shapeM) shapeM_m p t2 l r (word w2) (fun i => word (wi i)) ↔
            covLocalZ (sh := shapeM) shapeM_m M2Z l (fun i : Z => r i.val) (word w2) (fun i : M2Z => word (wi i.val.val)) := by
          rw [covGL_iff_covLocalZR (sh := shapeM) shapeM_m word p t2 l r w2 wi]
          apply forall_congr'; intro d; apply or_congr
          · constructor
            · rintro ⟨⟨⟨i, hi⟩, hiM⟩, hme⟩
              exact ⟨⟨⟨i, hZ2 ▸ hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hiM).2⟩⟩, hme⟩
            · rintro ⟨⟨⟨i, hi⟩, hiM⟩, hme⟩
              exact ⟨⟨⟨i, hZ2.symm ▸ hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hiM).2⟩⟩, hme⟩
          · apply forall_congr'; intro x; apply imp_congr_right; intro _
            constructor
            · rintro ⟨⟨i, hi⟩, hnM, hri⟩
              exact ⟨⟨i, hZ2 ▸ hi⟩, fun hM => hnM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hM).2⟩), hri⟩
            · rintro ⟨⟨i, hi⟩, hnM, hri⟩
              exact ⟨⟨i, hZ2.symm ▸ hi⟩, fun hM => hnM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hM).2⟩), hri⟩
        exact (ind_mul_ind_iff e1.symm e2.symm).symm
      rw [hcov]
      exact mul_le_mul_of_nonneg_left hF' (umean_nonneg fun wi =>
        mul_nonneg (covProbZ_nonneg _ _ _ _ _ _) (covProbZ_nonneg _ _ _ _ _ _))
    refine (umean_mono hFstep).trans ?_
    rw [umean_split_finset Z]
    -- Average over `rIZ` via `esStep_sound`
    have hIZ (rZ : Z → Nibble) :
        umean ({i : I // i ∉ Z} → Nibble) (fun rIZ =>
          (umean (I → Rk) fun wi =>
            covProbZ false word M1Z l (fun i : Z => if hi : i.val ∈ Z then rZ ⟨i.val, hi⟩ else rIZ ⟨i.val, hi⟩)
              (fun i : M1Z => wi i.val.val) *
            covProbZ false word M2Z l (fun i : Z => if hi : i.val ∈ Z then rZ ⟨i.val, hi⟩ else rIZ ⟨i.val, hi⟩)
              (fun i : M2Z => wi i.val.val)) *
          ((st.vs (hitSet (fun i => if hi : i ∈ Z then rZ ⟨i, hi⟩ else rIZ ⟨i, hi⟩) l).card
                  (min (Z ∩ hitSet (fun i => if hi : i ∈ Z then rZ ⟨i, hi⟩ else rIZ ⟨i, hi⟩) l).card MCAP) : ℚ) /
            (PUNIT : ℚ))) ≤
        (umean (I → Rk) fun wi =>
          covProbZ false word M1Z l rZ (fun i : M1Z => wi i.val.val) *
          covProbZ false word M2Z l rZ (fun i : M2Z => wi i.val.val)) *
        ((esStep st.vs rem (Finset.univ.filter fun i : Z => rZ i = l).card
            (min (Finset.univ.filter fun i : Z => rZ i = l).card MCAP) : ℚ) / (PUNIT : ℚ)) := by
      have harg : ∀ (rIZ : {i : I // i ∉ Z} → Nibble),
          (fun i : Z => if hi : i.val ∈ Z then rZ ⟨i.val, hi⟩ else rIZ ⟨i.val, hi⟩) = rZ := fun _ => by
        funext ⟨i, hi⟩; simp [hi]
      simp_rw [harg, umean_mul_left]
      refine mul_le_mul_of_nonneg_left ?_ (umean_nonneg fun wi =>
        mul_nonneg (covProbZ_nonneg _ _ _ _ _ _) (covProbZ_nonneg _ _ _ _ _ _))
      have hc : ∀ rIZ : {i : I // i ∉ Z} → Nibble,
          (st.vs (hitSet (fun i => if hi : i ∈ Z then rZ ⟨i, hi⟩ else rIZ ⟨i, hi⟩) l).card
                 (min (Z ∩ hitSet (fun i => if hi : i ∈ Z then rZ ⟨i, hi⟩ else rIZ ⟨i, hi⟩) l).card MCAP) : ℚ) /
            (PUNIT : ℚ) =
          (st.vs ((Finset.univ.filter fun i : Z => rZ i = l).card +
                  (Finset.univ.filter fun i : {i : I // i ∉ Z} => rIZ i = l).card)
                 (min (Finset.univ.filter fun i : Z => rZ i = l).card MCAP) : ℚ) /
            (PUNIT : ℚ) := fun rIZ => by
        have hs := hit_split_card Z rZ rIZ l
        rw [hs.1, hs.2]
      rw [umean_congr hc]
      simpa only [hrem_card] using esStep_sound (R := {i : I // i ∉ Z}) st.vs l
        (Finset.univ.filter fun i : Z => rZ i = l).card
        (min (Finset.univ.filter fun i : Z => rZ i = l).card MCAP)
    refine (umean_mono hIZ).trans ?_
    simp_rw [two_owners word hcap Z M1Z M2Z hdisjM l]
    rw [umean_split3_finset M1Z M2Z hdisjM]
    rw [umean_hit_fiber16 (α := M1Z) l]
    simp_rw [umean_hit_fiber16 (α := M2Z) l, umean_sum, umean_mul_left]
    simp_rw [umean_hit_fiber16 (α := {i : Z // i ∉ M1Z ∧ i ∉ M2Z}) l, umean_sum, umean_mul_left]
    have hfib (H1 : Finset M1Z) (H2 : Finset M2Z) (HC : Finset CZ) :
        umean ({i : M1Z // i ∉ H1} → {x : Nibble // x ≠ l}) (fun g1 =>
          umean ({i : M2Z // i ∉ H2} → {x : Nibble // x ≠ l}) fun g2 =>
            umean ({i : CZ // i ∉ HC} → {x : Nibble // x ≠ l}) fun gC =>
              let rZ := (funSplit3Equiv M1Z M2Z hdisjM).symm
                (fun i => if h : i ∈ H1 then l else (g1 ⟨i, h⟩).val,
                 fun i => if h : i ∈ H2 then l else (g2 ⟨i, h⟩).val,
                 fun i => if h : i ∈ HC then l else (gC ⟨i, h⟩).val)
              (mc (wd false word) cp l rZ M1Z * mc (wd false word) cp l rZ M2Z) *
              ((esStep st.vs rem (Finset.univ.filter fun i : Z => rZ i = l).card
                  (min (Finset.univ.filter fun i : Z => rZ i = l).card MCAP) : ℚ) / (PUNIT : ℚ))) ≤
        ((J H1.card (m1 - H1.card) H2.card (m2 - H2.card) (c - HC.card) : ℚ) / (PUNIT : ℚ)) *
          ((esStep st.vs rem (H1.card + H2.card + HC.card) (min (H1.card + H2.card + HC.card) MCAP) : ℚ) / (PUNIT : ℚ)) := by
      let j := H1.card + H2.card + HC.card
      let O1 := {i : M1Z // i ∉ H1}
      let O2 := {i : M2Z // i ∉ H2}
      let OC := {i : CZ // i ∉ HC}
      let mkR : (O1 → {x : Nibble // x ≠ l}) → (O2 → {x : Nibble // x ≠ l}) →
          (OC → {x : Nibble // x ≠ l}) → (Z → Nibble) := fun g1 g2 gC =>
        (funSplit3Equiv M1Z M2Z hdisjM).symm
          (fun i => if h : i ∈ H1 then l else (g1 ⟨i, h⟩).val,
           fun i => if h : i ∈ H2 then l else (g2 ⟨i, h⟩).val,
           fun i => if h : i ∈ HC then l else (gC ⟨i, h⟩).val)
      have hcnt (g1 : O1 → {x : Nibble // x ≠ l}) (g2 : O2 → {x : Nibble // x ≠ l})
          (gC : OC → {x : Nibble // x ≠ l}) :
          (Finset.univ.filter fun i : Z => mkR g1 g2 gC i = l).card = j := by
        have h3 := (hit_split3_card M1Z M2Z hdisjM
          (fun i => if h : i ∈ H1 then l else (g1 ⟨i, h⟩).val)
          (fun i => if h : i ∈ H2 then l else (g2 ⟨i, h⟩).val)
          (fun i => if h : i ∈ HC then l else (gC ⟨i, h⟩).val) l).2.2
        have hH1 : (Finset.univ.filter fun i : M1Z => (if h : i ∈ H1 then l else (g1 ⟨i, h⟩).val) = l) = H1 := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h : i ∈ H1
          · simp [h]
          · simp [h, (g1 ⟨i, h⟩).property]
        have hH2 : (Finset.univ.filter fun i : M2Z => (if h : i ∈ H2 then l else (g2 ⟨i, h⟩).val) = l) = H2 := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h : i ∈ H2
          · simp [h]
          · simp [h, (g2 ⟨i, h⟩).property]
        have hHC : (Finset.univ.filter fun i : CZ => (if h : i ∈ HC then l else (gC ⟨i, h⟩).val) = l) = HC := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h : i ∈ HC
          · simp [h]
          · simp [h, (gC ⟨i, h⟩).property]
        change (hitSet (mkR g1 g2 gC) l).card = j
        rw [h3, hH1, hH2, hHC]
      dsimp only [mkR] at hcnt
      simp_rw [hcnt, umean_mul_right]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hm := merge_mean hcap ν hν l M1Z M2Z hdisjM H1 H2 HC
      have hv1 : H1.card ≤ m1 := hM1Zc ▸ Finset.card_le_univ H1
      have hv2 : H2.card ≤ m2 := hM2Zc ▸ Finset.card_le_univ H2
      rw [hM1Zc, hM2Zc, hCZc] at hm
      refine (le_of_eq hm).trans (hJ _ _ _ _ _ (by omega) (by omega) ?_)
      have : z ≤ q := Finset.card_le_univ Z
      omega
    -- Sum `hfib` over `(H1, H2, HC)` by cardinalities `(v1, v2, jc)`!
    let G (v1 v2 jc : Nat) : ℚ :=
      ((J v1 (m1 - v1) v2 (m2 - v2) (c - jc) : ℚ) / (PUNIT : ℚ)) *
        ((esStep st.vs rem (v1 + v2 + jc) (min (v1 + v2 + jc) MCAP) : ℚ) / (PUNIT : ℚ))
    calc _ ≤ ∑ H1 ∈ (Finset.univ : Finset M1Z).powerset,
            ((15 : ℚ) ^ (Fintype.card M1Z - H1.card) / (16 : ℚ) ^ Fintype.card M1Z) *
            ∑ H2 ∈ (Finset.univ : Finset M2Z).powerset,
              ((15 : ℚ) ^ (Fintype.card M2Z - H2.card) / (16 : ℚ) ^ Fintype.card M2Z) *
              ∑ HC ∈ (Finset.univ : Finset CZ).powerset,
                ((15 : ℚ) ^ (Fintype.card CZ - HC.card) / (16 : ℚ) ^ Fintype.card CZ) *
                G H1.card H2.card HC.card := by
          refine Finset.sum_le_sum fun H1 _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun H2 _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun HC _ => mul_le_mul_of_nonneg_left (hfib H1 H2 HC) (by positivity))
              (by positivity)) (by positivity)
      _ = ∑ v1 ∈ Finset.range (m1 + 1), ∑ v2 ∈ Finset.range (m2 + 1), ∑ jc ∈ Finset.range (c + 1),
            (binom16Q m1 v1 * binom16Q m2 v2 * binom16Q c jc) * G v1 v2 jc := by
          have hfold {α : Type} [Fintype α] [DecidableEq α] {n : Nat} (hn : Fintype.card α = n) (h : Nat → ℚ) :
              ∑ S ∈ (Finset.univ : Finset α).powerset,
                ((15 : ℚ) ^ (Fintype.card α - S.card) / (16 : ℚ) ^ Fintype.card α) * h S.card =
              ∑ k ∈ Finset.range (n + 1), binom16Q n k * h k := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (Fintype.card α + 1))
              (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ S))), hn]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.powersetCard_eq_filter]
            have hc : ∑ S ∈ (Finset.univ : Finset α).powersetCard k,
                ((15 : ℚ) ^ (n - S.card) / (16 : ℚ) ^ n) * h S.card =
                ((Finset.univ : Finset α).powersetCard k).card •
                  (((15 : ℚ) ^ (n - k) / (16 : ℚ) ^ n) * h k) := by
              rw [Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]), Finset.sum_const]
            rw [hc, Finset.card_powersetCard, Finset.card_univ, hn, nsmul_eq_mul, binom16Q]
            push_cast; ring
          dsimp only [CZ]
          have h1_fold (H1 : Finset M1Z) (H2 : Finset M2Z) := hfold hCZc (G H1.card H2.card)
          have h2_fold (H1 : Finset M1Z) :=
            hfold hM2Zc (fun v2 => ∑ jc ∈ Finset.range (c + 1), binom16Q c jc * G H1.card v2 jc)
          simp_rw [h1_fold, h2_fold]
          rw [hfold hM1Zc (fun v1 => ∑ v2 ∈ Finset.range (m2 + 1), binom16Q m2 v2 *
            ∑ jc ∈ Finset.range (c + 1), binom16Q c jc * G v1 v2 jc)]
          refine Finset.sum_congr rfl fun v1 _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v2 _ => ?_
          rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun jc _ => by ring
      _ ≤ _ := by
          have hterm (v1 : Nat) (hv1 : v1 ∈ Finset.range (m1 + 1))
              (v2 : Nat) (hv2 : v2 ∈ Finset.range (m2 + 1))
              (jc : Nat) (hjc : jc ∈ Finset.range (c + 1)) :
              (binom16Q m1 v1 * binom16Q m2 v2 * binom16Q c jc) * G v1 v2 jc =
              ((m1.choose v1 * m2.choose v2 * c.choose jc * 15 ^ (z - (v1 + v2 + jc)) *
                   J v1 (m1 - v1) v2 (m2 - v2) (c - jc) *
                   esStep st.vs rem (v1 + v2 + jc) (min (v1 + v2 + jc) MCAP) : Nat) : ℚ) /
                (((16 ^ z : Nat) : ℚ) * ((PUNIT : ℚ) * (PUNIT : ℚ))) := by
            have hv1' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv1)
            have hv2' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv2)
            have hjc' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjc)
            have hsumz : m1 + m2 + c = z := by omega
            have h15 : (m1 - v1) + (m2 - v2) + (c - jc) = z - (v1 + v2 + jc) := by omega
            have h16 : (16 : ℚ) ^ m1 * (16 : ℚ) ^ m2 * (16 : ℚ) ^ c = (16 : ℚ) ^ z := by
              rw [← pow_add, ← pow_add, hsumz]
            dsimp only [G, binom16Q]
            push_cast
            rw [div_mul_div_comm, div_mul_div_comm, h16, div_mul_div_comm, div_mul_div_comm]
            congr 1
            rw [← h15, pow_add, pow_add]; ring
          rw [Finset.sum_congr rfl fun v1 hv1 => Finset.sum_congr rfl fun v2 hv2 =>
            Finset.sum_congr rfl fun jc hjc => hterm v1 hv1 v2 hv2 jc hjc]
          simp_rw [← Finset.sum_div, ← Nat.cast_sum]
          rw [← div_div]
          exact div_le_div_of_nonneg_right (cdiv_le_rat _ (16 ^ z) (by positivity)) (by positivity)
  have hc1 : min (sameOwner p t1).card MCAP = m1 := Nat.min_eq_left hl1.le
  have hc2 : min (sameOwner p t2).card MCAP = m2 := Nat.min_eq_left hl2.le
  have hDiff := step_sDiff_sameRecent_bound false word hloc st hst_mcap hq hF p t1 t2 hrec
  dsimp only at hDiff
  rw [hc1, hc2] at hDiff
  unfold stepV1JRaw; rw [if_pos hm12_le_z]; dsimp only
  refine min_one_le_cdiv_16PUNIT h1 ?_
  rw [hsplit]
  refine (add_le_add (mul_le_mul_of_nonneg_left hSame (by norm_num))
    (mul_le_mul_of_nonneg_left hDiff (by norm_num))).trans (le_of_eq ?_)
  push_cast; ring

/-- Replaces `PairDPBridge.stepV1_round_bound`. -/
theorem stepV1J_round_bound {I : Type} [Fintype I] [DecidableEq I] {Rk : Type} [Fintype Rk] [Nonempty Rk]
    (word : Rk → ValidCW shapeM) (hloc : PairLocal false word) {J : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {Q : ℕ}
    (hJ : MergeHyp Q word J) (hQ : Fintype.card I ≤ Q) (st : PairState)
    (hst_mcap : pairStateMinMcapInv st) (hq : Fintype.card I ≤ Q_PAIR)
    {F : (I → Owner) → Owner → Owner → ℚ} (hF : PairStateBound st F) (hF_symm : ∀ p t1 t2, F p t1 t2 = F p t2 t1)
    (p : I → Owner) (t1 t2 : Owner) (hne : t1 ≠ t2) (hrec : t1.recent = t2.recent) :
    roundStepF false word F p t1 t2 ≤
      (stepV1J J (Fintype.card I) st (sameRecent p t1).card (sameOwner p t1).card (sameOwner p t2).card : ℚ) /
        (PUNIT : ℚ) := by
  unfold stepV1J
  split_ifs with h hle
  · exact stepV1J_raw word hloc hJ hQ st hst_mcap hq hF p t1 t2 hne hrec h.1 h.2
  · rw [roundStepF_symm false word hF_symm p t1 t2]
    have hZeq : sameRecent p t2 = sameRecent p t1 := by ext i; simp [sameRecent, hrec]
    rw [← hZeq]
    exact stepV1J_raw word hloc hJ hQ st hst_mcap hq hF p t2 t1 hne.symm hrec.symm h.2 h.1
  · exact stepV1_round_bound word hloc st hst_mcap hq hF hF_symm p t1 t2 hne hrec

/-- Replaces `PairDPBridge.stepPairDef_bound` in the middle rounds; round 0 does not change. -/
theorem stepJ_bound {I : Type} [Fintype I] [DecidableEq I] {Rk : Type} [Fintype Rk] [Nonempty Rk]
    (word : Rk → ValidCW shapeM) (hloc : PairLocal false word) {J : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {Q : ℕ}
    (hJ : MergeHyp Q word J) (hQ : Fintype.card I ≤ Q) (st : PairState)
    (hst_unit : st.leUnit) (hst_mcap : pairStateMinMcapInv st) (hq : Fintype.card I ≤ Q_PAIR)
    {F : (I → Owner) → Owner → Owner → ℚ} (hF : PairStateBound st F) (hF_symm : ∀ p t1 t2, F p t1 t2 = F p t2 t1) :
    PairStateBound (stepJ J (Fintype.card I) false st) (roundStepF false word F) :=
  ⟨roundStepF_bounds false word hF.1, stepVs_round_bound false word hloc st hst_mcap hq hF,
    stepV1J_round_bound word hloc hJ hQ st hst_mcap hq hF hF_symm,
    stepV2_round_bound false word hloc st hst_unit hst_mcap hq hF hF_symm⟩

/-! ### The recursion -/

theorem stepV1JRaw_le (J : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (q : Nat) (st : PairState) (z a b : Nat) :
    stepV1JRaw J q st z a b ≤ PUNIT := by
  unfold stepV1JRaw; split_ifs
  · exact Nat.min_le_left _ _
  · exact Nat.le_refl _

theorem stepV1J_le (J : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (q : Nat) (st : PairState) (z m1 m2 : Nat) :
    stepV1J J q st z m1 m2 ≤ PUNIT := by
  have h := (stepPairDef_leUnit q false st).2.1 z m1 m2
  simp only [stepPairDef, Bool.false_eq_true, if_false] at h
  unfold stepV1J
  split_ifs
  · exact stepV1JRaw_le ..
  · exact stepV1JRaw_le ..
  · exact h

theorem stepJ_leUnit (J : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (q : Nat) (is0 : Bool) (st : PairState) : (stepJ J q is0 st).leUnit := by
  have h := stepPairDef_leUnit q is0 st
  refine ⟨h.1, fun z m1 m2 => ?_, h.2.2⟩
  simp only [stepJ]
  split_ifs
  · exact Nat.le_refl _
  · exact stepV1J_le ..

theorem stateJ_leUnit (J : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (q : Nat) : ∀ d, (stateJ J q d).leUnit
  | 0 => initPairState_leUnit
  | _ + 1 => stepJ_leUnit J q _ _

theorem stepJ_min (J : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (q : Nat) (is0 : Bool) (st : PairState) :
    pairStateMinMcapInv (stepJ J q is0 st) := by
  have h := stepPairDef_minMcapInv q is0 st
  refine ⟨h.1, fun z m1 m2 => ?_, h.2.2⟩
  simp only [stepJ]
  split_ifs
  · rfl
  · have h' := (stepPairDef_minMcapInv q false st).2.1 z m1 m2
    simp only [stepPairDef, Bool.false_eq_true, if_false] at h'
    unfold stepV1J
    by_cases hm : m1 < MCAP ∧ m2 < MCAP
    · rw [Nat.min_eq_left hm.1.le, Nat.min_eq_left hm.2.le]
    · rw [if_neg hm, if_neg (by omega)]
      exact h'

theorem stateJ_min (J : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (q : Nat) : ∀ d, pairStateMinMcapInv (stateJ J q d)
  | 0 => initPairState_minMcapInv
  | d + 1 => stepJ_min J q (d == 10) (stateJ J q d)

/-- Replaces `PairDPBridge.passSuf_pair_bound`. -/
theorem passSuf_bound {I : Type} [Fintype I] [DecidableEq I] {J : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {Q : ℕ}
    (hJ : MergeHyp Q rkWordM J) (hQ : Fintype.card I ≤ Q) (hq : Fintype.card I ≤ Q_PAIR) :
    ∀ k ≤ 10, PairStateBound (stateJ J (Fintype.card I) k) (pairSufF (I := I) k)
  | 0, _ => initPairState_bound SplitPath.pairTermCertHypR
  | k + 1, hk => by
    have h10 : (k == 10) = false := by simp; omega
    have hfn : pairSufF (I := I) (k + 1) = roundStepF false rkWordM (pairSufF (I := I) k) := by
      funext p t1 t2; exact pairSufF_succ k p t1 t2
    have : Nonempty BgsRankM := ⟨⟨0, by decide⟩⟩
    rw [hfn, stateJ, h10]
    exact stepJ_bound rkWordM (pairLocalM_of_hypR SplitPath.pairLocalCertHypR) hJ hQ _
      (stateJ_leUnit J _ k) (stateJ_min J _ k) hq (passSuf_bound hJ hQ hq k (by omega)) (pairSufF_symm k)

end
end ShrincsGolfCandidate.M167_2832.MergeStep

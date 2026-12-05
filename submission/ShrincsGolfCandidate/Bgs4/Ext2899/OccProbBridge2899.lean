import ShrincsGolfCandidate.Bgs4.Ext2899.OccLayer2899
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsOccupancyBase_D180
import ShrincsGolfCandidate.Bgs4.Ext2899.ConvolvedOccupancy97

/-!
# EXT-9: `ProbComp` first-moment occupancy bridge for `S = 2,883 B` (`9L5` butterfly, `bgs9l5-2883`)

Ported onto EXT-6's core `Codebook.GoodDigest` (`pos < POS_LIMIT = HT_INST`,
`uIdx : Fin 16`, `leaves : Fin 9 → Fin 32`, `ranks : Fin 9 → Fin 2300` unranked, digits `d180Unrank` = `Scheme.layerCw`).

**Definitions the theorems are about** (all in this file / `OccLayer2899`):
* `bgsLayerCovered history gd s` : every requirement `i : Fin 6` of layer `s` is covered by some `h ∈ history` with
  `h.pos = gd.pos`, `openOwner h s = openOwner gd s`, and EXT-4's `D180.BgsLocal.priorCoversReq` on
  `(leaves s, d180Unrank (ranks s))`; `bgsDigestCovered := ∀ s : Fin 9, bgsLayerCovered`.
* `coverageDensity history := Pr[hMsgCovered history | $ᵗ BitVec 256]` with `hMsgCovered` = `decodeHMsg` accepts and
  the decoded digest is `bgsDigestCovered` (EXT-6's `decodeHMsg`, 40-bit gate `T_GATE = 15,460,000`).
* `exactBgsCover q` (`OccLayer2899`) : probability that a uniform body is covered by `q` i.i.d. uniform bodies at the
  same position; `exactBgsCover_D180 q := (exactBgsCover q).toReal`.

Main results (section 7): `exactBgsCover_D180_le` (`≤ clampedC160 fuD180 q / 2^160`, `1 ≤ q ≤ 100`) with
monotonicity/range; `expected_coverageDensity_r97_D180_le` (EXT-2's convolved r97 load,
`E[coverageDensity] ≤ 125662702/10^8/2^129 < 2^-128`), its `rt3` form, the i.i.d. coupling lemma
`cover_iid_at_pos`; and the base-load bonus `expected_coverageDensity_wideR_D180_le`.
No `sorry`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ2899
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ (average average_nonneg bgsCoverUb bgsCoverUb_nonneg)
open scoped BigOperators ENNReal

set_option maxHeartbeats 800000
attribute [local irreducible] ShrincsGolfCandidate.Bgs4.Codebook.bgsUnrank
  ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook.bgsUnrank

/-! ### 3. Scheme-facing coverage predicates and the uniform digest sampler (2,883 B `GoodDigest`) -/

instance : NeZero HT_INST := ⟨by unfold HT_INST; decide⟩

theorem htInst_pos : 0 < HT_INST := by unfold HT_INST; decide

theorem inv_htInst_nonneg : (0 : ℚ) ≤ 1 / (HT_INST : ℚ) := by positivity

theorem inv_htInst_le_one : 1 / (HT_INST : ℚ) ≤ 1 := by unfold HT_INST; norm_num

theorem one_sub_inv_htInst :
    (1 - (1 : ℚ) / (HT_INST : ℚ)) = ((HT_INST - 1 : Nat) : ℚ) / ((HT_INST : Nat) : ℚ) := by
  unfold HT_INST; norm_num

theorem one_sub_inv_htInst_nonneg : (0 : ℚ) ≤ 1 - (1 : ℚ) / (HT_INST : ℚ) := by
  unfold HT_INST; norm_num

/-- Layer `s` of target `gd` is covered by `history` iff every depth requirement `i ∈ Fin 6`
    (sibling edge guards `i < 5` and leaf guard `i = 5`) is covered by some prior colliding
    at `(gd.pos, openOwner gd s)`. -/
def bgsLayerCovered (history : List GoodDigest) (gd : GoodDigest) (s : Fin BGS_R) : Prop :=
  ∀ i : Fin 6, ∃ h ∈ history,
    h.pos = gd.pos ∧ openOwner h s = openOwner gd s ∧
    D180.BgsLocal.priorCoversReq (gd.leaves s, d180Unrank (gd.ranks s)) (h.leaves s, d180Unrank (h.ranks s)) i

instance (history : List GoodDigest) (gd : GoodDigest) (s : Fin BGS_R) :
    Decidable (bgsLayerCovered history gd s) := by
  unfold bgsLayerCovered; infer_instance

/-- A `GoodDigest` is covered by `history` iff all `r = 9` BGS layers are covered. -/
def bgsDigestCovered (history : List GoodDigest) (gd : GoodDigest) : Prop :=
  ∀ s : Fin BGS_R, bgsLayerCovered history gd s

instance (history : List GoodDigest) (gd : GoodDigest) :
    Decidable (bgsDigestCovered history gd) := by
  unfold bgsDigestCovered; infer_instance

/-- Fresh 256-bit `H_msg` answer decodes and is covered by `history`. -/
def hMsgCovered (history : List GoodDigest) (ans : BitVec 256) : Prop :=
  match decodeHMsg ans with
  | none => False
  | some gd => bgsDigestCovered history gd

instance (history : List GoodDigest) (ans : BitVec 256) :
    Decidable (hMsgCovered history ans) := by
  unfold hMsgCovered
  cases decodeHMsg ans <;> infer_instance

theorem bgsDigestCovered_mono {h1 h2 : List GoodDigest} (hsub : ∀ x ∈ h1, x ∈ h2)
    {gd : GoodDigest} (hc : bgsDigestCovered h1 gd) : bgsDigestCovered h2 gd := by
  intro s i
  rcases hc s i with ⟨h, hh, hpos, hown, hcov⟩
  exact ⟨h, hsub h hh, hpos, hown, hcov⟩

theorem hMsgCovered_mono {h1 h2 : List GoodDigest} (hsub : ∀ x ∈ h1, x ∈ h2)
    {ans : BitVec 256} (hc : hMsgCovered h1 ans) : hMsgCovered h2 ans := by
  unfold hMsgCovered at hc ⊢
  cases hdec : decodeHMsg ans with
  | none => simp [hdec] at hc
  | some gd => simp only [hdec] at hc ⊢; exact bgsDigestCovered_mono hsub hc

/-- Helper matching `GoodVerificationRun`'s leaf & edge disclosure fields (`9L5`: 5 edges + leaf 5). -/
theorem bgsLayerCovered_of_leaf_and_edges (history : List GoodDigest) (gd : GoodDigest) (s : Fin BGS_R)
    (hLeaf : ∃ h ∈ history, h.pos = gd.pos ∧ openOwner h s = openOwner gd s ∧
      h.leaves s = gd.leaves s ∧
      bgsCap 5 - (d180Unrank (h.ranks s) ⟨5, by decide⟩).val ≤ bgsCap 5 - (d180Unrank (gd.ranks s) ⟨5, by decide⟩).val)
    (hEdge : ∀ d : Fin 5, ∃ h ∈ history, h.pos = gd.pos ∧ openOwner h s = openOwner gd s ∧
      ((h.leaves s).val / 2 ^ (4 - d.val) = ((gd.leaves s).val / 2 ^ (4 - d.val)) ^^^ 1 ∨
        ((h.leaves s).val / 2 ^ (4 - d.val) = (gd.leaves s).val / 2 ^ (4 - d.val) ∧
          bgsCap d.val - (d180Unrank (h.ranks s) ⟨d.val, by omega⟩).val ≤
          bgsCap d.val - (d180Unrank (gd.ranks s) ⟨d.val, by omega⟩).val))) :
    bgsLayerCovered history gd s := by
  intro i
  by_cases hi5 : i.val < 5
  · rcases hEdge ⟨i.val, hi5⟩ with ⟨h, hh, hpos, hown, hor⟩
    refine ⟨h, hh, hpos, hown, ?_⟩
    unfold D180.BgsLocal.priorCoversReq
    simp only [hi5, ↓reduceDIte]
    rcases hor with hxor | ⟨hsp, hle⟩
    · left
      unfold D180.BgsLocal.divergesAt D180.BgsLocal.sharesPrefix
      have h2s : 2 ^ (5 - i.val) = 2 ^ (4 - i.val) * 2 := by
        rw [show 5 - i.val = (4 - i.val) + 1 by omega, pow_succ]
      rw [show 5 - (i.val + 1) = 4 - i.val by omega, h2s, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hxor]
      have hx1 : ∀ a : Nat, (a ^^^ 1) / 2 = a / 2 ∧ (a ^^^ 1) ≠ a := by
        intro a
        have hbit0 : (a ^^^ 1) % 2 = 1 - a % 2 := by
          have := Nat.testBit_xor a 1 0
          simp only [Nat.testBit_zero] at this
          rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
            rcases Nat.mod_two_eq_zero_or_one (a ^^^ 1) with hb | hb <;>
            simp [ha, hb] at this ⊢
        have hdiv : (a ^^^ 1) / 2 = a / 2 := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_div_two, Nat.testBit_div_two, Nat.testBit_xor]
          have : (1 : Nat).testBit (k + 1) = false := by
            rw [Nat.testBit_succ]; simp
          rw [this, Bool.xor_false]
        exact ⟨hdiv, fun h => by rw [h] at hbit0; omega⟩
      exact hx1 _
    · right
      refine ⟨?_, ?_⟩
      · unfold D180.BgsLocal.sharesPrefix
        rwa [show 5 - (i.val + 1) = 4 - i.val by omega]
      · have hc1 := d180Unrank_cap (h.ranks s) i
        have hc2 := d180Unrank_cap (gd.ranks s) i
        have heq : (⟨i.val, by omega⟩ : Fin 6) = i := Fin.ext rfl
        dsimp only at hle
        rw [heq] at hle
        omega
  · have hiEq : i = ⟨5, by decide⟩ := Fin.ext (by dsimp only; have := i.isLt; omega)
    subst hiEq
    rcases hLeaf with ⟨h, hh, hpos, hown, hlf, hle⟩
    refine ⟨h, hh, hpos, hown, ?_⟩
    unfold D180.BgsLocal.priorCoversReq
    simp only [lt_self_iff_false, ↓reduceDIte]
    have hc1 := d180Unrank_cap (h.ranks s) ⟨5, by decide⟩
    have hc2 := d180Unrank_cap (gd.ranks s) ⟨5, by decide⟩
    simp only [bgsCap] at hc1 hc2 hle
    exact ⟨hlf, by omega⟩


/-- Accepted positions `pos < POS_LIMIT = HT_INST` enumerated as `Fin HT_INST` (`Codebook.goodPosEquiv`). -/
def posEquiv : Fin HT_INST ≃ GoodPos := goodPosEquiv.symm

/-- Assemble a `GoodDigest` from a position index and a body (the ranks are the unranked indices). -/
noncomputable def toGD (p : Fin HT_INST) (b : BgsBody) : GoodDigest :=
  ⟨(posEquiv p).1, b.1, b.2.1, b.2.2, (posEquiv p).2⟩

/-- Uniform accepted digest: position uniform over `GoodPos` (`1/inst` each), body uniform. -/
noncomputable def sampleGoodDigest : ProbComp GoodDigest := do
  let pos ← ($ᵗ Fin HT_INST : ProbComp (Fin HT_INST))
  let body ← sampleBgsBody
  pure (toGD pos body)

@[simp] theorem probFailure_sampleGoodDigest : Pr[⊥ | sampleGoodDigest] = 0 := by
  simp [sampleGoodDigest]

theorem toGD_inj {p1 p2 : Fin HT_INST} {b1 b2 : BgsBody} (h : toGD p1 b1 = toGD p2 b2) :
    p1 = p2 ∧ b1 = b2 := by
  have h1 := congrArg GoodDigest.pos h
  have h2 := congrArg GoodDigest.uIdx h
  have h3 := congrArg GoodDigest.leaves h
  have h4 := congrArg GoodDigest.ranks h
  simp only [toGD] at h1 h2 h3 h4
  exact ⟨posEquiv.injective (Subtype.ext h1),
    Prod.ext h2 (Prod.ext h3 h4)⟩

/-- The unique position index of a digest. -/
noncomputable def posIdx (gd : GoodDigest) : Fin HT_INST := posEquiv.symm ⟨gd.pos, gd.inRange⟩

/-- The unique body of a digest. -/
noncomputable def bodyOf (gd : GoodDigest) : BgsBody :=
  (gd.uIdx, gd.leaves, gd.ranks)

theorem toGD_bodyOf (gd : GoodDigest) : toGD (posIdx gd) (bodyOf gd) = gd := by
  refine GoodDigest.ext' ?_ rfl rfl ?_
  · simp only [toGD, posIdx, Equiv.apply_symm_apply]
  · rfl

theorem probOutput_sampleGoodDigest (gd : GoodDigest) :
    Pr[= gd | sampleGoodDigest] = ((HT_INST : ENNReal) * 2 ^ 49 * (D180.BGS_NK : ENNReal) ^ 9)⁻¹ := by
  unfold sampleGoodDigest
  simp only [probOutput_bind_eq_tsum, probOutput_uniformSample, Fintype.card_fin, probOutput_pure]
  rw [tsum_eq_single (posIdx gd) (fun p' hp' => by
    have h0 : (∑' b' : BgsBody, Pr[= b' | sampleBgsBody] *
        (if gd = toGD p' b' then (1 : ENNReal) else 0)) = 0 :=
      ENNReal.tsum_eq_zero.mpr fun b' => by
        have hne : gd ≠ toGD p' b' := fun h => hp' ((toGD_inj ((toGD_bodyOf gd).trans h)).1.symm)
        simp [hne]
    rw [h0, mul_zero])]
  rw [tsum_eq_single (bodyOf gd) (fun b' hb' => by
    have hne : gd ≠ toGD (posIdx gd) b' := fun h => hb' ((toGD_inj ((toGD_bodyOf gd).trans h)).2.symm)
    simp [hne])]
  rw [if_pos (toGD_bodyOf gd).symm]
  simp only [mul_one, probOutput_sampleBgsBody]
  rw [← ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (ne_of_gt htInst_pos))) (Or.inl (ENNReal.natCast_ne_top _))]
  congr 1; ring

noncomputable def sampleTape : Nat → ProbComp (List GoodDigest)
  | 0 => pure []
  | n + 1 => do
      let x ← sampleGoodDigest
      let xs ← sampleTape n
      pure (x :: xs)

@[simp] theorem probFailure_sampleTape : ∀ n, Pr[⊥ | sampleTape n] = 0
  | 0 => by simp [sampleTape]
  | n + 1 => by simp [sampleTape]

noncomputable def coverageDensity (history : List GoodDigest) : ENNReal :=
  Pr[hMsgCovered history | ($ᵗ BitVec 256 : ProbComp (BitVec 256))]



/-- The scheme's coverage relation on `toGD`-assembled digests is EXT-4's relation on the bodies
    (`d180Unrank = bgsUnrank ∘ kr9`, `OccDigits2899.d180Unrank_eq_kr9`). -/
theorem priorCovers_toGD (pos : Fin HT_INST) (b t : BgsBody) (s : Fin BGS_R) (i : Fin 6) :
    D180.BgsLocal.priorCoversReq ((toGD pos t).leaves s, d180Unrank ((toGD pos t).ranks s))
        ((toGD pos b).leaves s, d180Unrank ((toGD pos b).ranks s)) i ↔
      D180.BgsLocal.priorCoversReq (t.2.1 s, D180.Codebook.bgsUnrank (kr9 (t.2.2 s)))
        (b.2.1 s, D180.Codebook.bgsUnrank (kr9 (b.2.2 s))) i := by
  have h1 := d180Unrank_eq_kr9 (t.2.2 s)
  have h2 := d180Unrank_eq_kr9 (b.2.2 s)
  simp only [toGD]
  rw [h1, h2]

theorem openOwnerNat_toGD (pos : Fin HT_INST) (b : BgsBody) :
    ∀ s : Nat, openOwnerNat (toGD pos b) s = bodyOwnerNat b s
  | 0 => rfl
  | s + 1 => by
    unfold openOwnerNat bodyOwnerNat
    split_ifs with hs
    · rw [openOwnerNat_toGD pos b s]; rfl
    · rfl

theorem openOwner_toGD (pos : Fin HT_INST) (b : BgsBody) (s : Fin BGS_R) :
    openOwner (toGD pos b) s = bodyOwner b s :=
  Fin.ext (openOwnerNat_toGD pos b s.val)

/-! ### 6. Outer `Bin(n, 1/inst)` Thinning, `coverageDensity_eq_div_gate`, and Main Theorem -/

/-- Exact `ENNReal` binomial expectation recurrence for thinning `sampleTape n` by `pos = gd.pos`. -/
noncomputable def ennAverage (p q : ENNReal) : Nat → (Nat → ENNReal) → ENNReal
  | 0, f => f 0
  | n + 1, f => q * ennAverage p q n f + p * ennAverage p q n (fun r => f (r + 1))

theorem ennAverage_mono_fun (p q : ENNReal) (n : Nat) {f g : Nat → ENNReal}
    (h : ∀ r, f r ≤ g r) : ennAverage p q n f ≤ ennAverage p q n g := by
  induction n generalizing f g with
  | zero => exact h 0
  | succ n ih => exact add_le_add (mul_le_mul' le_rfl (ih h)) (mul_le_mul' le_rfl (ih fun r => h (r + 1)))

theorem ennAverage_step_le {p q : ENNReal} (hpq : q + p = 1) (n : Nat) {f : Nat → ENNReal}
    (hf : ∀ r, f r ≤ f (r + 1)) : ennAverage p q n f ≤ ennAverage p q (n + 1) f := by
  rw [ennAverage]
  calc ennAverage p q n f = (q + p) * ennAverage p q n f := by rw [hpq, one_mul]
    _ = q * ennAverage p q n f + p * ennAverage p q n f := add_mul _ _ _
    _ ≤ q * ennAverage p q n f + p * ennAverage p q n (fun r => f (r + 1)) :=
        add_le_add le_rfl (mul_le_mul' le_rfl (ennAverage_mono_fun p q n hf))

theorem ennAverage_mono_n {p q : ENNReal} (hpq : q + p = 1) {n1 n2 : Nat} (hn : n1 ≤ n2)
    {f : Nat → ENNReal} (hf : ∀ r, f r ≤ f (r + 1)) :
    ennAverage p q n1 f ≤ ennAverage p q n2 f := by
  induction hn with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (ennAverage_step_le hpq _ hf)

theorem ennAverage_eq_ratToENNReal (p : ℚ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (n : Nat) (f : Nat → ℚ) (hf : ∀ r, 0 ≤ f r) :
    ennAverage (ratToENNReal p) (ratToENNReal (1 - p)) n (fun r => ratToENNReal (f r)) =
      ratToENNReal (average p n f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [ennAverage, average, ih f hf, ih (fun r => f (r + 1)) (fun r => hf (r + 1))]
    rw [← ratToENNReal_mul (sub_nonneg.mpr hp'), ← ratToENNReal_mul hp,
        ← ratToENNReal_add
          (mul_nonneg (sub_nonneg.mpr hp') (average_nonneg hp hp' n hf))
          (mul_nonneg hp (average_nonneg hp hp' n fun r => hf (r + 1)))]

theorem expectedValue_posIdx_ite (pos : Fin HT_INST) (A B : ENNReal) :
    expectedValue ($ᵗ Fin HT_INST : ProbComp (Fin HT_INST)) (fun p => if p = pos then A else B) =
      (HT_INST : ENNReal)⁻¹ * A + ((HT_INST - 1 : Nat) : ENNReal) * (HT_INST : ENNReal)⁻¹ * B := by
  rw [expectedValue_def]
  have hite : ∀ p : Fin HT_INST, Pr[= p | ($ᵗ Fin HT_INST : ProbComp (Fin HT_INST))] * (if p = pos then A else B) =
      (if p = pos then (HT_INST : ENNReal)⁻¹ * A else 0) + (if p ≠ pos then (HT_INST : ENNReal)⁻¹ * B else 0) := by
    intro p
    rw [probOutput_uniformSample, Fintype.card_fin]
    by_cases hp : p = pos <;> simp [hp]
  simp_rw [hite, ENNReal.tsum_add]
  congr 1
  · rw [tsum_eq_single pos (fun p hp => if_neg hp), if_pos rfl]
  · have hsub : (∑' p : Fin HT_INST, if p ≠ pos then (HT_INST : ENNReal)⁻¹ * B else 0) =
        ∑' _ : ({p : Fin HT_INST | p ≠ pos} : Set (Fin HT_INST)), ((HT_INST : ENNReal)⁻¹ * B) := by
      rw [tsum_subtype ({p : Fin HT_INST | p ≠ pos}) (fun _ => (HT_INST : ENNReal)⁻¹ * B)]
      apply tsum_congr; intro p; by_cases hp : p ≠ pos <;> simp [hp]
    rw [hsub, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    apply congrArg (· * (HT_INST : ENNReal)⁻¹ * B)
    apply congrArg (Nat.cast (R := ENNReal))
    have hne : Fintype.card ({p : Fin HT_INST | p ≠ pos} : Set (Fin HT_INST)) =
        Fintype.card (Fin HT_INST) - Fintype.card {p : Fin HT_INST // p = pos} :=
      Fintype.card_subtype_compl (fun p => p = pos)
    rw [hne, Fintype.card_fin, Fintype.card_unique]

/-- Sample a list of `k` i.i.d. `BgsBody`s. -/
noncomputable def sampleBgsBodyList : Nat → ProbComp (List BgsBody)
  | 0 => pure []
  | k + 1 => do
      let x ← sampleBgsBody
      let xs ← sampleBgsBodyList k
      pure (x :: xs)

@[simp] theorem probFailure_sampleBgsBodyList : ∀ k, Pr[⊥ | sampleBgsBodyList k] = 0
  | 0 => by simp [sampleBgsBodyList]
  | k + 1 => by simp [sampleBgsBodyList]

/-- Convert a `List BgsBody` at position `pos` into `List GoodDigest`. -/
noncomputable def mkDigestsAt (pos : Fin HT_INST) (bs : List BgsBody) : List GoodDigest :=
  bs.map (toGD pos)

theorem exactBgsCover_eq_list (pos : Fin HT_INST) (k : Nat) :
    expectedValue (sampleBgsBodyList k) (fun pref =>
      Pr[fun tgt : BgsBody => bgsDigestCovered (mkDigestsAt pos pref) (toGD pos tgt)
        | sampleBgsBody]) =
    exactBgsCover k := by
  have hlink : ∀ (k : Nat) (F : List BgsBody → ENNReal),
      expectedValue (sampleBgsBodyList k) F =
        expectedValue (sampleVec sampleBgsBody k) (fun v => F (List.ofFn v)) := by
    intro m; induction m with
    | zero => intro F; simp [sampleBgsBodyList, sampleVec, expectedValue_pure]
    | succ m ih =>
      intro F
      simp only [sampleBgsBodyList, sampleVec, expectedValue_bind, expectedValue_pure]
      apply expectedValue_congr_fun; intro x
      rw [ih (fun xs => F (x :: xs))]
      apply expectedValue_congr_fun; intro v
      rw [List.ofFn_succ, Fin.cons_zero]
      congr 2
  rw [hlink]
  unfold exactBgsCover
  apply expectedValue_congr_fun; intro v
  rw [probEvent_eq_tsum_indicator, expectedValue_def]
  apply tsum_congr; intro tgt
  have hiff : bgsDigestCovered (mkDigestsAt pos (List.ofFn v)) (toGD pos tgt) ↔
      ∀ s : Fin BGS_R, ∀ i : Fin 6, ∃ a : Fin k,
        bodyOwner (v a) s = bodyOwner tgt s ∧
        D180.BgsLocal.priorCoversReq (tgt.2.1 s, D180.Codebook.bgsUnrank (kr9 (tgt.2.2 s)))
          ((v a).2.1 s, D180.Codebook.bgsUnrank (kr9 ((v a).2.2 s))) i := by
    unfold bgsDigestCovered bgsLayerCovered mkDigestsAt
    apply forall_congr'; intro s; apply forall_congr'; intro i
    constructor
    · rintro ⟨h, hh, _, hown, hc⟩
      rcases List.mem_map.mp hh with ⟨b, hb, rfl⟩
      rcases List.mem_ofFn.mp hb with ⟨a, rfl⟩
      rw [openOwner_toGD, openOwner_toGD] at hown
      exact ⟨a, hown, (priorCovers_toGD pos (v a) tgt s i).mp hc⟩
    · rintro ⟨a, hown, hc⟩
      refine ⟨toGD pos (v a),
        List.mem_map.mpr ⟨v a, List.mem_ofFn.mpr ⟨a, rfl⟩, rfl⟩, rfl, ?_, (priorCovers_toGD pos (v a) tgt s i).mpr hc⟩
      simpa only [openOwner_toGD] using hown
  by_cases hc : bgsDigestCovered (mkDigestsAt pos (List.ofFn v)) (toGD pos tgt)
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, if_pos hc, if_pos (hiff.mp hc), mul_one]
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, if_neg hc, if_neg (fun h => hc (hiff.mpr h)), mul_zero]

theorem expected_tape_with_prefix (pos : Fin HT_INST) :
    ∀ (n k : Nat),
      expectedValue (sampleBgsBodyList k) (fun pref =>
        expectedValue (sampleTape n) (fun history =>
          Pr[fun tgt : BgsBody =>
            bgsDigestCovered (mkDigestsAt pos pref ++ history) (toGD pos tgt)
            | sampleBgsBody])) =
      ennAverage (ratToENNReal (1 / (HT_INST : ℚ))) (ratToENNReal (1 - 1 / (HT_INST : ℚ))) n
        (fun r => exactBgsCover (k + r)) := by
  intro n
  have hp1 : ratToENNReal (1 / (HT_INST : ℚ)) = (HT_INST : ENNReal)⁻¹ := by
    rw [show (1 / (HT_INST : ℚ)) = ((1 : Nat) : ℚ) / ((HT_INST : Nat) : ℚ) by rw [Nat.cast_one],
        ratToENNReal_div_nat _ _ htInst_pos, div_eq_mul_inv, Nat.cast_one, one_mul]
  have hp0 : ratToENNReal (1 - 1 / (HT_INST : ℚ)) = ((HT_INST - 1 : Nat) : ENNReal) * (HT_INST : ENNReal)⁻¹ := by
    rw [one_sub_inv_htInst, ratToENNReal_div_nat _ _ htInst_pos, div_eq_mul_inv]
  induction n with
  | zero =>
    intro k
    simp only [sampleTape, expectedValue_pure, List.append_nil, ennAverage, Nat.add_zero]
    exact exactBgsCover_eq_list pos k
  | succ n ih =>
    intro k
    have hperm : ∀ (pref : List BgsBody) (b : BgsBody) (rest : List GoodDigest) (tgt : BgsBody),
        bgsDigestCovered (mkDigestsAt pos pref ++ (toGD pos b) :: rest) (toGD pos tgt) ↔
        bgsDigestCovered (mkDigestsAt pos (b :: pref) ++ rest) (toGD pos tgt) := by
      intro pref b rest tgt
      constructor
      · apply bgsDigestCovered_mono; intro x hx
        simp only [mkDigestsAt, List.map_cons, List.mem_append, List.mem_cons] at hx ⊢
        rcases hx with hx | (rfl | hx)
        · exact Or.inl (Or.inr hx)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hx
      · apply bgsDigestCovered_mono; intro x hx
        simp only [mkDigestsAt, List.map_cons, List.mem_append, List.mem_cons] at hx ⊢
        rcases hx with (rfl | hx) | hx
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hx
        · exact Or.inr (Or.inr hx)
    have hdrop : ∀ (pref : List BgsBody) (p' : Fin HT_INST), p' ≠ pos →
        ∀ (b : BgsBody) (rest : List GoodDigest) (tgt : BgsBody),
        bgsDigestCovered (mkDigestsAt pos pref ++ (toGD p' b) :: rest) (toGD pos tgt) ↔
        bgsDigestCovered (mkDigestsAt pos pref ++ rest) (toGD pos tgt) := by
      intro pref p' hne b rest tgt
      constructor
      · intro hc s i
        rcases hc s i with ⟨h, hh, hpos, hown, hcov⟩
        simp only [List.mem_append, List.mem_cons] at hh
        rcases hh with hh | rfl | hh
        · exact ⟨h, List.mem_append_left _ hh, hpos, hown, hcov⟩
        · exact absurd (posEquiv.injective (Subtype.ext hpos)) hne
        · exact ⟨h, List.mem_append_right _ hh, hpos, hown, hcov⟩
      · apply bgsDigestCovered_mono; intro x hx
        simp only [List.mem_append, List.mem_cons] at hx ⊢
        rcases hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr (Or.inr hx)
    have hinner : ∀ pref : List BgsBody,
        expectedValue (sampleTape (n + 1)) (fun history =>
          Pr[fun tgt : BgsBody =>
            bgsDigestCovered (mkDigestsAt pos pref ++ history) (toGD pos tgt)
            | sampleBgsBody]) =
        ((HT_INST - 1 : Nat) : ENNReal) * (HT_INST : ENNReal)⁻¹ *
          expectedValue (sampleTape n) (fun history =>
            Pr[fun tgt : BgsBody =>
              bgsDigestCovered (mkDigestsAt pos pref ++ history) (toGD pos tgt)
              | sampleBgsBody]) +
        (HT_INST : ENNReal)⁻¹ *
          expectedValue sampleBgsBody (fun b =>
            expectedValue (sampleTape n) (fun history =>
              Pr[fun tgt : BgsBody =>
                bgsDigestCovered (mkDigestsAt pos (b :: pref) ++ history) (toGD pos tgt)
                | sampleBgsBody])) := by
      intro pref
      simp only [sampleTape, sampleGoodDigest, expectedValue_bind, expectedValue_pure]
      have hite : ∀ p' : Fin HT_INST,
          expectedValue sampleBgsBody (fun b =>
            expectedValue (sampleTape n) (fun history =>
              Pr[fun tgt : BgsBody =>
                bgsDigestCovered (mkDigestsAt pos pref ++ (toGD p' b) :: history) (toGD pos tgt)
                | sampleBgsBody])) =
          if p' = pos then
            expectedValue sampleBgsBody (fun b =>
              expectedValue (sampleTape n) (fun history =>
                Pr[fun tgt : BgsBody =>
                  bgsDigestCovered (mkDigestsAt pos (b :: pref) ++ history) (toGD pos tgt)
                  | sampleBgsBody]))
          else
            expectedValue (sampleTape n) (fun history =>
              Pr[fun tgt : BgsBody =>
                bgsDigestCovered (mkDigestsAt pos pref ++ history) (toGD pos tgt)
                | sampleBgsBody]) := by
        intro p'
        by_cases heq : p' = pos
        · subst heq; rw [if_pos rfl]
          apply expectedValue_congr_fun; intro b
          apply expectedValue_congr_fun; intro history
          exact probEvent_ext fun tgt _ => hperm pref b history tgt
        · rw [if_neg heq]
          have hconst : ∀ b : BgsBody,
              expectedValue (sampleTape n) (fun history =>
                Pr[fun tgt : BgsBody =>
                  bgsDigestCovered (mkDigestsAt pos pref ++ (toGD p' b) :: history) (toGD pos tgt)
                  | sampleBgsBody]) =
              expectedValue (sampleTape n) (fun history =>
                Pr[fun tgt : BgsBody =>
                  bgsDigestCovered (mkDigestsAt pos pref ++ history) (toGD pos tgt)
                  | sampleBgsBody]) := fun b =>
            expectedValue_congr_fun fun history => probEvent_ext fun tgt _ => hdrop pref p' heq b history tgt
          simp_rw [hconst]
          exact expectedValue_const (by simp) _
      simp_rw [hite]
      rw [expectedValue_posIdx_ite, add_comm]
    simp_rw [hinner, expectedValue_add, expectedValue_const_mul]
    rw [ih k, ← hp0, ← hp1]
    have hnext :
        expectedValue (sampleBgsBodyList k) (fun pref =>
          expectedValue sampleBgsBody (fun b =>
            expectedValue (sampleTape n) (fun history =>
              Pr[fun tgt : BgsBody =>
                bgsDigestCovered (mkDigestsAt pos (b :: pref) ++ history) (toGD pos tgt)
                | sampleBgsBody]))) =
        ennAverage (ratToENNReal (1 / (HT_INST : ℚ))) (ratToENNReal (1 - 1 / (HT_INST : ℚ))) n
          (fun r => exactBgsCover (k + (r + 1))) := by
      have hcomm :
          expectedValue (sampleBgsBodyList k) (fun pref =>
            expectedValue sampleBgsBody (fun b =>
              expectedValue (sampleTape n) (fun history =>
                Pr[fun tgt : BgsBody =>
                  bgsDigestCovered (mkDigestsAt pos (b :: pref) ++ history) (toGD pos tgt)
                  | sampleBgsBody]))) =
          expectedValue (sampleBgsBodyList (k + 1)) (fun pref =>
            expectedValue (sampleTape n) (fun history =>
              Pr[fun tgt : BgsBody =>
                bgsDigestCovered (mkDigestsAt pos pref ++ history) (toGD pos tgt)
                | sampleBgsBody])) := by
        rw [sampleBgsBodyList, expectedValue_bind]
        simp_rw [expectedValue_bind, expectedValue_pure]
        exact expectedValue_comm' _ _ _
      rw [hcomm, ih (k + 1)]
      congr 1; funext r; congr 1; omega
    rw [hnext]; rfl

/-- Exact link between `coverageDensity` (over `$ᵗ BitVec 256`) and `sampleGoodDigest` via `Codebook.sum_decodeHMsg_eq`. -/
theorem coverageDensity_eq_div_gate (history : List GoodDigest) :
    coverageDensity history =
      ((HMSG_MULT : ENNReal) * (D180.BGS_NK : ENNReal) ^ 8 * (2 ^ 51 : ENNReal) * (HT_INST : ENNReal) / (2 ^ 256 : ENNReal)) *
        Pr[bgsDigestCovered history | sampleGoodDigest] := by
  unfold coverageDensity
  rw [probEvent_eq_tsum_indicator, probEvent_eq_tsum_indicator, tsum_fintype, tsum_fintype]
  have hu256 : ∀ a : BitVec 256,
      Set.indicator {a | hMsgCovered history a} (fun a => Pr[= a | ($ᵗ BitVec 256 : ProbComp (BitVec 256))]) a =
        match decodeHMsg a with
        | some gd => if bgsDigestCovered history gd then ((2 ^ 256 : ENNReal))⁻¹ else 0
        | none => 0 := by
    intro a
    rw [Set.indicator_apply]
    simp only [Set.mem_ofPred_eq, probOutput_uniformSample, card_bitVec_any 256, Nat.cast_pow, Nat.cast_ofNat]
    rcases hd : decodeHMsg a with _ | gd
    · have hn : ¬ hMsgCovered history a := by unfold hMsgCovered; rw [hd]; exact id
      rw [if_neg hn]
    · by_cases hc : bgsDigestCovered history gd
      · have hy : hMsgCovered history a := by unfold hMsgCovered; rw [hd]; exact hc
        rw [if_pos hy]; simp [hc]
      · have hn : ¬ hMsgCovered history a := by unfold hMsgCovered; rw [hd]; exact hc
        rw [if_neg hn]; simp [hc]
  simp_rw [hu256]
  refine (sum_decodeHMsg_eq (fun gd => if bgsDigestCovered history gd then ((2 ^ 256 : ENNReal))⁻¹ else 0)).trans ?_
  rw [nsmul_eq_mul, Finset.mul_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro gd _
  rw [Set.indicator_apply]
  simp only [Set.mem_ofPred_eq]
  by_cases hc : bgsDigestCovered history gd
  · rw [if_pos hc, if_pos hc, probOutput_sampleGoodDigest]
    have hD0 : (HT_INST : ENNReal) * 2 ^ 49 * (D180.BGS_NK : ENNReal) ^ 9 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (ne_of_gt htInst_pos)) (pow_ne_zero _ two_ne_zero))
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by unfold D180.BGS_NK; decide)))
    have hDtop : (HT_INST : ENNReal) * 2 ^ 49 * (D180.BGS_NK : ENNReal) ^ 9 ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
        (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
    have hcancel : ((HT_INST : ENNReal) * 2 ^ 49 * (D180.BGS_NK : ENNReal) ^ 9) *
        ((HT_INST : ENNReal) * 2 ^ 49 * (D180.BGS_NK : ENNReal) ^ 9)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel hD0 hDtop
    have hfm : (HMSG_FIBER : ENNReal) * ((HT_INST : ENNReal) * 2 ^ 49 * (D180.BGS_NK : ENNReal) ^ 9) =
        (HMSG_MULT : ENNReal) * (D180.BGS_NK : ENNReal) ^ 8 * (2 ^ 51 : ENNReal) * (HT_INST : ENNReal) := by
      have hnk : (D180.BGS_NK : ENNReal) = (BGS_NP : ENNReal) := congrArg Nat.cast (by decide : D180.BGS_NK = BGS_NP)
      have h4 : (4 : ENNReal) * 2 ^ 49 = 2 ^ 51 := by norm_num
      calc (HMSG_FIBER : ENNReal) * ((HT_INST : ENNReal) * 2 ^ 49 * (D180.BGS_NK : ENNReal) ^ 9)
          = ((4 * T_GATE * BGS_Q5 * BGS_Q4 : ℕ) : ENNReal) *
              ((HT_INST : ENNReal) * 2 ^ 49 * ((D180.BGS_NK : ENNReal) ^ 8 * (D180.BGS_NK : ENNReal))) := by
            rw [show HMSG_FIBER = 4 * T_GATE * BGS_Q5 * BGS_Q4 from rfl, pow_succ _ 8]
        _ = (T_GATE : ENNReal) * (BGS_Q5 : ENNReal) * (BGS_Q4 : ENNReal) * (BGS_NP : ENNReal) *
              (D180.BGS_NK : ENNReal) ^ 8 * ((4 : ENNReal) * 2 ^ 49) * (HT_INST : ENNReal) := by
            push_cast; rw [hnk]; ring
        _ = (HMSG_MULT : ENNReal) * (D180.BGS_NK : ENNReal) ^ 8 * (2 ^ 51 : ENNReal) * (HT_INST : ENNReal) := by
            rw [h4, show HMSG_MULT = T_GATE * BGS_Q5 * BGS_Q4 * BGS_NP from rfl]; push_cast; ring
    rw [div_eq_mul_inv]
    calc (HMSG_FIBER : ENNReal) * ((2 ^ 256 : ENNReal))⁻¹
        = (HMSG_FIBER : ENNReal) * ((2 ^ 256 : ENNReal))⁻¹ *
            (((HT_INST : ENNReal) * 2 ^ 49 * (D180.BGS_NK : ENNReal) ^ 9) *
              ((HT_INST : ENNReal) * 2 ^ 49 * (D180.BGS_NK : ENNReal) ^ 9)⁻¹) := by
          rw [hcancel, mul_one]
      _ = ((HMSG_FIBER : ENNReal) * ((HT_INST : ENNReal) * 2 ^ 49 * (D180.BGS_NK : ENNReal) ^ 9)) *
            ((2 ^ 256 : ENNReal))⁻¹ * ((HT_INST : ENNReal) * 2 ^ 49 * (D180.BGS_NK : ENNReal) ^ 9)⁻¹ := by ring
      _ = (HMSG_MULT : ENNReal) * (D180.BGS_NK : ENNReal) ^ 8 * (2 ^ 51 : ENNReal) * (HT_INST : ENNReal) *
            ((2 ^ 256 : ENNReal))⁻¹ * ((HT_INST : ENNReal) * 2 ^ 49 * (D180.BGS_NK : ENNReal) ^ 9)⁻¹ := by
          rw [hfm]
  · rw [if_neg hc, if_neg hc, mul_zero, mul_zero]


/-! ### 7. EXT-9: the `ProbComp` first-moment occupancy bridge for `S = 2,883 B` (`9L5`) -/

open ShrincsGolfCandidate.Bgs4.Ext2899.AdaptivePoissonDom (AdaptiveEarlyHitBound GTree Ans νA P0 qb earlyHitsL)

/-- `Pr` over a uniform 2,883 B digest = average over the `HT_INST` positions of `Pr` over a uniform body there. -/
theorem probCover_eq_pos_avg (history : List GoodDigest) :
    Pr[bgsDigestCovered history | sampleGoodDigest] =
      expectedValue ($ᵗ Fin HT_INST : ProbComp (Fin HT_INST)) (fun pos =>
        Pr[fun tgt : BgsBody => bgsDigestCovered history (toGD pos tgt) | sampleBgsBody]) := by
  unfold sampleGoodDigest
  rw [probEvent_bind_eq_expectedValue]
  apply expectedValue_congr_fun; intro pos
  simp only [probEvent_bind_eq_expectedValue, probEvent_pure]
  rw [probEvent_eq_expectedValue_indicator]
  apply expectedValue_congr_fun; intro tgt
  by_cases h : bgsDigestCovered history (toGD pos tgt) <;> simp [Set.indicator, h]

/-- **i.i.d. coupling at one position (for EXT-3).** If the digests at the target's position are `k` i.i.d.
    uniform bodies and every other digest of the history sits at another position, the coverage probability of a
    fresh uniform body at that position is exactly `exactBgsCover k`. -/
theorem cover_iid_at_pos (pos : Fin HT_INST) (k : Nat) (rest : List GoodDigest)
    (hrest : ∀ g ∈ rest, g.pos ≠ (posEquiv pos).1) :
    expectedValue (sampleBgsBodyList k) (fun pref =>
      Pr[fun tgt : BgsBody => bgsDigestCovered (mkDigestsAt pos pref ++ rest) (toGD pos tgt) | sampleBgsBody]) =
      exactBgsCover k := by
  have hdrop : ∀ (pref : List BgsBody) (tgt : BgsBody),
      bgsDigestCovered (mkDigestsAt pos pref ++ rest) (toGD pos tgt) ↔
        bgsDigestCovered (mkDigestsAt pos pref) (toGD pos tgt) := by
    intro pref tgt
    constructor
    · intro hc s i
      rcases hc s i with ⟨h, hh, hpos, hown, hcov⟩
      rcases List.mem_append.mp hh with hh | hh
      · exact ⟨h, hh, hpos, hown, hcov⟩
      · exact absurd hpos (hrest h hh)
    · exact bgsDigestCovered_mono (fun x hx => List.mem_append_left _ hx)
  rw [← exactBgsCover_eq_list pos k]
  apply expectedValue_congr_fun; intro pref
  exact probEvent_ext fun tgt _ => hdrop pref tgt

/-! #### 7a. `exactBgsCover` is a valid coverage function `C` for EXT-2 -/

/-- Exact coverage probability for `q` colliding priors, as a real number: EXT-2's coverage function `C`. -/
noncomputable def exactBgsCover_D180 (q : Nat) : ℝ := (exactBgsCover q).toReal

theorem exactBgsCover_ne_top (q : Nat) : exactBgsCover q ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (exactBgsCover_le_one q)

theorem exactBgsCover_monotone : Monotone exactBgsCover := monotone_nat_of_le_succ exactBgsCover_mono

theorem exactBgsCover_eq_ofReal (q : Nat) : exactBgsCover q = ENNReal.ofReal (exactBgsCover_D180 q) :=
  (ENNReal.ofReal_toReal (exactBgsCover_ne_top q)).symm

/-- `Monotone exactBgsCover_D180`. -/
theorem exactBgsCover_D180_mono : Monotone exactBgsCover_D180 := fun _ b h =>
  ENNReal.toReal_mono (exactBgsCover_ne_top b) (exactBgsCover_monotone h)

/-- `0 ≤ exactBgsCover_D180 q`. -/
theorem exactBgsCover_D180_nonneg (q : Nat) : 0 ≤ exactBgsCover_D180 q := ENNReal.toReal_nonneg

/-- `exactBgsCover_D180 q ≤ 1`. -/
theorem exactBgsCover_D180_le_one (q : Nat) : exactBgsCover_D180 q ≤ 1 := by
  have h := ENNReal.toReal_mono ENNReal.one_ne_top (exactBgsCover_le_one q)
  simpa [exactBgsCover_D180] using h

/-- `exactBgsCover_D180 0 = 0`. -/
theorem exactBgsCover_D180_zero : exactBgsCover_D180 0 = 0 := by
  simp [exactBgsCover_D180, exactBgsCover_zero]

/-- **`exactBgsCover_D180_le`** (`9L5`, `S = 2,883 B`). For every `1 ≤ q ≤ 100`:
    `exactBgsCover_D180 q ≤ clampedC160 fuD180 q / 2^160` (EXT-2's table). -/
theorem exactBgsCover_D180_le (q : Nat) (_h1 : 1 ≤ q) (h2 : q ≤ 100) :
    exactBgsCover_D180 q ≤ (ConvOcc.clampedC160 ConvOcc.fuD180 q : ℝ) / ConvOcc.SCALE := by
  have hub := exactBgsCover_le_ub q
  have hq0 : q ≠ 0 := by omega
  have hqM : q ≤ D180.Occ.Q_MAX := by unfold D180.Occ.Q_MAX; omega
  rw [D180.Occ.bgsCoverUb, if_neg hq0, if_pos hqM, ratToENNReal] at hub
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hub
  have hS : (D180.Occ.SCALE_160 : ℝ) = (ConvOcc.SCALE : ℝ) := by
    exact_mod_cast D180.Occ.scale160_eq_convOcc
  have hSpos : (0 : ℝ) < (D180.Occ.SCALE_160 : ℝ) := by rw [hS]; exact ConvOcc.SCALE_pos
  have hnn : (0 : ℝ) ≤ (((ConvOcc.clampedC160 ConvOcc.fuD180 q : ℚ) / (D180.Occ.SCALE_160 : ℚ) : ℚ) : ℝ) := by
    push_cast; positivity
  rw [ENNReal.toReal_ofReal hnn] at h
  push_cast at h
  rw [hS] at h
  exact h

/-- The same bound in `ENNReal`, on `exactBgsCover` itself. -/
theorem exactBgsCover_le_clampedC160 (q : Nat) (h1 : 1 ≤ q) (h2 : q ≤ 100) :
    exactBgsCover q ≤ ENNReal.ofReal ((ConvOcc.clampedC160 ConvOcc.fuD180 q : ℝ) / ConvOcc.SCALE) := by
  rw [exactBgsCover_eq_ofReal]; exact ENNReal.ofReal_le_ofReal (exactBgsCover_D180_le q h1 h2)

/-! #### 7b. RT3-B with the actual coverage function -/

/-- EXT-2's `convolved_occupancy_D180` instantiated at `C = exactBgsCover_D180`: for any early-hit law family
    satisfying RT3-A's interface, `Σ_b Bin(2^40, 1/inst_cov)(b)·E_{π b}[exactBgsCover(b + K b)] ≤ 2^-112.2571`. -/
theorem convolved_exactBgsCover_D180 {Ξ : Type*} [Fintype Ξ] (π : ℕ → Ξ → ℝ) (K : ℕ → Ξ → ℕ) (Q : ℕ) (q : ℝ)
    (hK : ∀ b, AdaptiveEarlyHitBound (π b) (K b) Q q)
    (hQq : (Q : ℝ) * q ≤ 2 ^ 31 / (ConvOcc.instCovD180 : ℝ)) :
    ∑ b ∈ Finset.range (ConvOcc.LIFE + 1), ConvOcc.binomPmf (1 / (ConvOcc.instCovD180 : ℝ)) ConvOcc.LIFE b *
        ∑ ξ, π b ξ * exactBgsCover_D180 (b + K b ξ) ≤ (235578246655532 : ℝ) / (ConvOcc.SCALE : ℝ) :=
  ConvOcc.convolved_occupancy_D180 π K Q q hK hQq exactBgsCover_D180 exactBgsCover_D180_mono
    exactBgsCover_D180_nonneg exactBgsCover_D180_le_one exactBgsCover_D180_zero exactBgsCover_D180_le

/-- `rt3_end_to_end_D180` instantiated at `C = exactBgsCover_D180`. -/
theorem rt3_exactBgsCover_D180 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hG : Fintype.card G = 2 ^ 97) (d : G) (T : ℕ) {M : Type*} [Fintype M] [DecidableEq M] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (X : Fin ConvOcc.instCovD180) (t : ℕ → GTree M G (Ans ConvOcc.instCovD180)) {Q : ℕ}
    (hQ : Q ≤ 2 ^ 127) (hqb : ∀ b, qb (t b) ≤ Q) :
    ∑ b ∈ Finset.range (ConvOcc.LIFE + 1), ConvOcc.binomPmf (1 / (ConvOcc.instCovD180 : ℝ)) ConvOcc.LIFE b *
        ∑ ξ, P0 (νA p ConvOcc.instCovD180) ξ * exactBgsCover_D180 (b + earlyHitsL d T {X} (t b) ξ) ≤
      (235578246655532 : ℝ) / (ConvOcc.SCALE : ℝ) :=
  ConvOcc.rt3_end_to_end_D180 hG d T hp0 hp1 X t hQ hqb exactBgsCover_D180 exactBgsCover_D180_mono
    exactBgsCover_D180_nonneg exactBgsCover_D180_le_one exactBgsCover_D180_zero exactBgsCover_D180_le

/-! #### 7c. The `coverageDensity` prefactor and the 40-bit gate -/

/-- `coverageDensity`'s exact prefactor for the 2,883 B (`9L5`) digest:
    `HMSG_MULT · N'^8 · 2^51 · inst / 2^256` (`HMSG_MULT = T_GATE · Q5 · Q4 · N'`,
    `T_GATE = 15,460,000`, `inst = HT_INST = 112,206,020,608`). -/
def covFactor2899Q : ℚ := ((HMSG_MULT * D180.BGS_NK ^ 8 * 2 ^ 51 * HT_INST : ℕ) : ℚ) / 2 ^ 256

theorem covFactor2899_nonneg : 0 ≤ covFactor2899Q := by unfold covFactor2899Q; positivity

/-- Gate width, explicitly: the machine's 40-bit gate is `T_GATE / 2^40 = 15,460,000 / 2^40`. -/
theorem gate40_eq : (T_GATE : ℚ) / 2 ^ 40 = 15460000 / 2 ^ 40 := by unfold T_GATE; norm_num

theorem tGate_le_conv : T_GATE ≤ ConvOcc.TGATE_D180 := by decide

/-- Exact identity: `covFactor2899Q = T_GATE · g`, where `g = gNumD180 / gDenD180` is EXT-2's acceptance-room
    constant (`= (Q5·N'^5)·(Q4·N'^4)·inst / 2^205`). No rounding. -/
theorem covFactor2899_eq_g :
    covFactor2899Q = (T_GATE : ℚ) * ((ConvOcc.gNumD180 : ℚ) / ConvOcc.gDenD180) := by
  unfold covFactor2899Q HMSG_MULT T_GATE BGS_Q5 BGS_Q4 BGS_NP HT_INST D180.BGS_NK ConvOcc.gNumD180 ConvOcc.gDenD180
  norm_num

/-- `coverageDensity = covFactor2899 · Pr[covered | uniform digest]`. -/
theorem coverageDensity_eq_factor (history : List GoodDigest) :
    coverageDensity history = ratToENNReal covFactor2899Q * Pr[bgsDigestCovered history | sampleGoodDigest] := by
  rw [coverageDensity_eq_div_gate]
  congr 1
  unfold covFactor2899Q
  rw [show ((2 : ℚ) ^ 256) = ((2 ^ 256 : ℕ) : ℚ) by norm_num, ratToENNReal_div_nat _ _ (by positivity)]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- The exact r97 arithmetic: `covFactor2899 · 2^-112.2571 ≤ 1.25662702 · 2^-129`, through EXT-2's
    `cov_le_allow_D180` with `T_GATE ≤ TGATE_D180` and `covscale ≥ 1`. -/
theorem r97_factor_bound :
    (covFactor2899Q : ℝ) * ((235578246655532 : ℝ) / (ConvOcc.SCALE : ℝ)) ≤ (125662702 / 10 ^ 8 : ℝ) / 2 ^ 129 := by
  have hc := (ConvOcc.cov_le_allow_D180 _ le_rfl).1
  have hg : (0 : ℝ) ≤ (ConvOcc.gNumD180 : ℝ) / ConvOcc.gDenD180 := by positivity
  have hE : (0 : ℝ) ≤ (235578246655532 : ℝ) / (ConvOcc.SCALE : ℝ) := by positivity
  have hcs : (1 : ℝ) ≤ (ConvOcc.csNumD180 : ℝ) / ConvOcc.csDenD180 := by
    unfold ConvOcc.csNumD180 ConvOcc.csDenD180; norm_num
  have hT : (T_GATE : ℝ) ≤ (ConvOcc.TGATE_D180 : ℝ) := by unfold T_GATE ConvOcc.TGATE_D180; norm_num
  have hF : (covFactor2899Q : ℝ) = (T_GATE : ℝ) * ((ConvOcc.gNumD180 : ℝ) / ConvOcc.gDenD180) := by
    rw [covFactor2899_eq_g]; push_cast; rfl
  rw [hF]
  calc (T_GATE : ℝ) * ((ConvOcc.gNumD180 : ℝ) / ConvOcc.gDenD180) * ((235578246655532 : ℝ) / (ConvOcc.SCALE : ℝ))
      ≤ (ConvOcc.TGATE_D180 : ℝ) * ((ConvOcc.gNumD180 : ℝ) / ConvOcc.gDenD180) *
          ((235578246655532 : ℝ) / (ConvOcc.SCALE : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT hg) hE
    _ ≤ (ConvOcc.TGATE_D180 : ℝ) * ((ConvOcc.gNumD180 : ℝ) / ConvOcc.gDenD180) *
          ((235578246655532 : ℝ) / (ConvOcc.SCALE : ℝ)) * ((ConvOcc.csNumD180 : ℝ) / ConvOcc.csDenD180) :=
        le_mul_of_one_le_right (by positivity) hcs
    _ ≤ (125662702 / 10 ^ 8 : ℝ) / 2 ^ 129 := hc

/-- EXT-2's second clause: `1.25662702 ≤ allowance` (in units of `u = 2^-129`). -/
theorem r97_allow_D180 : (125662702 / 10 ^ 8 : ℝ) ≤ (ConvOcc.allowNumD180 : ℝ) / ConvOcc.allowDenD180 :=
  (ConvOcc.cov_le_allow_D180 _ le_rfl).2

/-! #### 7d. `E[coverageDensity]` for the convolved r97 load -/

/-- Generic step: a per-position bound on the expected coverage probability of a fresh body gives
    `E[coverageDensity] ≤ covFactor2899 · E`. -/
theorem expected_coverageDensity_of_pos_bound (tape : ProbComp (List GoodDigest)) (E : ℝ)
    (hpos : ∀ pos : Fin HT_INST, expectedValue tape (fun h =>
        Pr[fun tgt : BgsBody => bgsDigestCovered h (toGD pos tgt) | sampleBgsBody]) ≤ ENNReal.ofReal E) :
    expectedValue tape coverageDensity ≤ ENNReal.ofReal ((covFactor2899Q : ℝ) * E) := by
  have hrewrite :
      expectedValue tape (fun h => Pr[bgsDigestCovered h | sampleGoodDigest]) =
        expectedValue ($ᵗ Fin HT_INST : ProbComp (Fin HT_INST)) (fun pos =>
          expectedValue tape (fun h =>
            Pr[fun tgt : BgsBody => bgsDigestCovered h (toGD pos tgt) | sampleBgsBody])) := by
    simp_rw [probCover_eq_pos_avg]
    exact expectedValue_comm' _ _ _
  have havg : expectedValue tape (fun h => Pr[bgsDigestCovered h | sampleGoodDigest]) ≤ ENNReal.ofReal E := by
    rw [hrewrite]
    exact (expectedValue_mono _ hpos).trans (le_of_eq (expectedValue_const (by simp) _))
  rw [show coverageDensity = fun h => ratToENNReal covFactor2899Q * Pr[bgsDigestCovered h | sampleGoodDigest] from
      funext coverageDensity_eq_factor, expectedValue_const_mul]
  calc ratToENNReal covFactor2899Q * expectedValue tape (fun h => Pr[bgsDigestCovered h | sampleGoodDigest])
      ≤ ratToENNReal covFactor2899Q * ENNReal.ofReal E := mul_le_mul' le_rfl havg
    _ = ENNReal.ofReal ((covFactor2899Q : ℝ) * E) := by
        unfold ratToENNReal
        rw [ENNReal.ofReal_mul (by exact_mod_cast covFactor2899_nonneg)]

/-- **`expected_coverageDensity_r97_D180_le`.** Let `tape` be any law of the signer's digest history. Suppose that
    for every position `pos` the expected coverage probability of a fresh uniform body at `pos` is at most the
    convolved r97 load functional `Σ_b Bin(2^40, 1/inst_cov)(b) · Σ_ξ π pos b ξ · exactBgsCover_D180 (b + K pos b ξ)`
    (EXT-3's tape coupling; `cover_iid_at_pos` gives it when the at-`pos` digests are i.i.d. uniform given their
    count), with early-hit laws satisfying RT3-A's interface and `Q·q ≤ 2^31/inst_cov`. Then
    `E[coverageDensity] ≤ 125662702/10^8 / 2^129` (exact rationals), which is `≤ allow / 2^129` (`r97_allow_D180`). -/
theorem expected_coverageDensity_r97_D180_le (tape : ProbComp (List GoodDigest))
    {Ξ : Type*} [Fintype Ξ] (π : Fin HT_INST → ℕ → Ξ → ℝ) (K : Fin HT_INST → ℕ → Ξ → ℕ) (Q : ℕ) (q : ℝ)
    (hK : ∀ pos b, AdaptiveEarlyHitBound (π pos b) (K pos b) Q q)
    (hQq : (Q : ℝ) * q ≤ 2 ^ 31 / (ConvOcc.instCovD180 : ℝ))
    (hcouple : ∀ pos : Fin HT_INST, expectedValue tape (fun h =>
        Pr[fun tgt : BgsBody => bgsDigestCovered h (toGD pos tgt) | sampleBgsBody]) ≤
      ENNReal.ofReal (∑ b ∈ Finset.range (ConvOcc.LIFE + 1),
        ConvOcc.binomPmf (1 / (ConvOcc.instCovD180 : ℝ)) ConvOcc.LIFE b *
          ∑ ξ, π pos b ξ * exactBgsCover_D180 (b + K pos b ξ))) :
    expectedValue tape coverageDensity ≤ ENNReal.ofReal ((125662702 / 10 ^ 8 : ℝ) / 2 ^ 129) :=
  (expected_coverageDensity_of_pos_bound tape _ fun pos => (hcouple pos).trans
    (ENNReal.ofReal_le_ofReal (convolved_exactBgsCover_D180 (π pos) (K pos) Q q (hK pos) hQq))).trans
    (ENNReal.ofReal_le_ofReal r97_factor_bound)

/-- The same bound against `allow / 2^129 = 2^-128`. -/
theorem expected_coverageDensity_r97_D180_le_allow (tape : ProbComp (List GoodDigest))
    {Ξ : Type*} [Fintype Ξ] (π : Fin HT_INST → ℕ → Ξ → ℝ) (K : Fin HT_INST → ℕ → Ξ → ℕ) (Q : ℕ) (q : ℝ)
    (hK : ∀ pos b, AdaptiveEarlyHitBound (π pos b) (K pos b) Q q)
    (hQq : (Q : ℝ) * q ≤ 2 ^ 31 / (ConvOcc.instCovD180 : ℝ))
    (hcouple : ∀ pos : Fin HT_INST, expectedValue tape (fun h =>
        Pr[fun tgt : BgsBody => bgsDigestCovered h (toGD pos tgt) | sampleBgsBody]) ≤
      ENNReal.ofReal (∑ b ∈ Finset.range (ConvOcc.LIFE + 1),
        ConvOcc.binomPmf (1 / (ConvOcc.instCovD180 : ℝ)) ConvOcc.LIFE b *
          ∑ ξ, π pos b ξ * exactBgsCover_D180 (b + K pos b ξ))) :
    expectedValue tape coverageDensity ≤
      ENNReal.ofReal (((ConvOcc.allowNumD180 : ℝ) / ConvOcc.allowDenD180) / 2 ^ 129) :=
  (expected_coverageDensity_r97_D180_le tape π K Q q hK hQq hcouple).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right r97_allow_D180 (by positivity)))

/-- **RT3 end to end, with the scheme's coverage.** As `expected_coverageDensity_r97_D180_le`, with the early-hit
    law at position `pos` given by an adaptive game tree family `t pos` against a 97-bit counter-mode `R`
    (`|G| = 2^97`, `Q ≤ 2^127`, target instance `X pos`), via EXT-2's `rt3_end_to_end_D180`. -/
theorem expected_coverageDensity_r97_D180_rt3 (tape : ProbComp (List GoodDigest))
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hG : Fintype.card G = 2 ^ 97) (d : G) (T : ℕ) {M : Type*} [Fintype M] [DecidableEq M] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (X : Fin HT_INST → Fin ConvOcc.instCovD180)
    (t : Fin HT_INST → ℕ → GTree M G (Ans ConvOcc.instCovD180)) {Q : ℕ}
    (hQ : Q ≤ 2 ^ 127) (hqb : ∀ pos b, qb (t pos b) ≤ Q)
    (hcouple : ∀ pos : Fin HT_INST, expectedValue tape (fun h =>
        Pr[fun tgt : BgsBody => bgsDigestCovered h (toGD pos tgt) | sampleBgsBody]) ≤
      ENNReal.ofReal (∑ b ∈ Finset.range (ConvOcc.LIFE + 1),
        ConvOcc.binomPmf (1 / (ConvOcc.instCovD180 : ℝ)) ConvOcc.LIFE b *
          ∑ ξ, P0 (νA p ConvOcc.instCovD180) ξ * exactBgsCover_D180 (b + earlyHitsL d T {X pos} (t pos b) ξ))) :
    expectedValue tape coverageDensity ≤ ENNReal.ofReal ((125662702 / 10 ^ 8 : ℝ) / 2 ^ 129) :=
  (expected_coverageDensity_of_pos_bound tape _ fun pos => (hcouple pos).trans
    (ENNReal.ofReal_le_ofReal (rt3_exactBgsCover_D180 hG d T hp0 hp1 (X pos) (t pos) hQ (hqb pos)))).trans
    (ENNReal.ofReal_le_ofReal r97_factor_bound)

/-! #### 7e. Bonus: base load (`Bin(n, 1/inst)`, no early hits), 2,883 B (`9L5`) base-load clause -/

/-- Base-load first moment, gate-free: over `n ≤ 2^40` i.i.d. uniform digests,
    `E[Pr_gd[covered]] ≤ E_{Q ~ Bin(2^40, 1/inst)}[bgsCoverUb Q]`. -/
theorem expected_cover_le_average (n : Nat) (hn : n ≤ D180.Occ.LIFETIME) :
    expectedValue (sampleTape n) (fun history => Pr[bgsDigestCovered history | sampleGoodDigest]) ≤
      ratToENNReal (average (1 / (HT_INST : ℚ)) D180.Occ.LIFETIME bgsCoverUb) := by
  have hpq : ratToENNReal (1 - 1 / (HT_INST : ℚ)) + ratToENNReal (1 / (HT_INST : ℚ)) = 1 := by
    rw [← ratToENNReal_add one_sub_inv_htInst_nonneg inv_htInst_nonneg]
    norm_num [ratToENNReal]
  have hrewrite :
      expectedValue (sampleTape n) (fun history => Pr[bgsDigestCovered history | sampleGoodDigest]) =
      expectedValue ($ᵗ Fin HT_INST : ProbComp (Fin HT_INST)) (fun pos =>
        expectedValue (sampleTape n) (fun history =>
          Pr[fun tgt : BgsBody => bgsDigestCovered history (toGD pos tgt) | sampleBgsBody])) := by
    simp_rw [probCover_eq_pos_avg]
    exact expectedValue_comm' _ _ _
  rw [hrewrite]
  have hperPos : ∀ pos : Fin HT_INST,
      expectedValue (sampleTape n) (fun history =>
        Pr[fun tgt : BgsBody => bgsDigestCovered history (toGD pos tgt) | sampleBgsBody]) ≤
      ratToENNReal (average (1 / (HT_INST : ℚ)) D180.Occ.LIFETIME bgsCoverUb) := by
    intro pos
    have h0 := expected_tape_with_prefix pos n 0
    simp only [sampleBgsBodyList, expectedValue_pure, mkDigestsAt, List.map_nil, List.nil_append,
      Nat.zero_add] at h0
    rw [h0]
    calc ennAverage (ratToENNReal (1 / (HT_INST : ℚ))) (ratToENNReal (1 - 1 / (HT_INST : ℚ))) n exactBgsCover
        ≤ ennAverage (ratToENNReal (1 / (HT_INST : ℚ))) (ratToENNReal (1 - 1 / (HT_INST : ℚ))) D180.Occ.LIFETIME
            exactBgsCover :=
          ennAverage_mono_n hpq hn exactBgsCover_mono
      _ ≤ ennAverage (ratToENNReal (1 / (HT_INST : ℚ))) (ratToENNReal (1 - 1 / (HT_INST : ℚ))) D180.Occ.LIFETIME
            (fun r => ratToENNReal (bgsCoverUb r)) :=
          ennAverage_mono_fun _ _ D180.Occ.LIFETIME exactBgsCover_le_ub
      _ = ratToENNReal (average (1 / (HT_INST : ℚ)) D180.Occ.LIFETIME bgsCoverUb) :=
          ennAverage_eq_ratToENNReal (1 / (HT_INST : ℚ)) inv_htInst_nonneg inv_htInst_le_one
            D180.Occ.LIFETIME bgsCoverUb bgsCoverUb_nonneg
  exact (expectedValue_mono _ hperPos).trans (le_of_eq (expectedValue_const (by simp) _))

/-- With EXT-4's PR-robust evaluator (`inst ≥ inst_cov`): `E[Pr_gd[covered]] ≤ 227900240042730 / 2^160`. -/
theorem expected_cover_le_evalTot (n : Nat) (hn : n ≤ D180.Occ.LIFETIME) :
    expectedValue (sampleTape n) (fun history => Pr[bgsDigestCovered history | sampleGoodDigest]) ≤
      ratToENNReal ((227900240042730 : ℚ) / (D180.Occ.SCALE_160 : ℚ)) :=
  (expected_cover_le_average n hn).trans
    (ratToENNReal_mono (D180.Occ.average_bgsCoverUb_le_pr HT_INST (by decide)))

/-- EXT-4's `9L5-2883` prefactor `p_acc · covscale` (`T_GATE = 15,460,000`). -/
def pacc2904Q : ℚ :=
  ((D180.Occ.T_GATE * (D180.Occ.Q5 * D180.BGS_NK ^ 5) * (D180.Occ.Q4 * D180.BGS_NK ^ 4) * D180.Occ.INST_FULL : ℕ) : ℚ) /
    2 ^ 205 * (1073741824 / 1073741820)

/-- **Base-load `ProbComp` clause** (`9L5-2883`, gate-generic form): the expected coverage probability of the
    actual `ProbComp` model, times EXT-4's prefactor, is within EXT-4's allowance (`121567082 / (10^8 · 2^129)`). -/
theorem expected_cover_wideR_2904_le (n : Nat) (hn : n ≤ D180.Occ.LIFETIME) :
    ratToENNReal pacc2904Q *
        expectedValue (sampleTape n) (fun history => Pr[bgsDigestCovered history | sampleGoodDigest]) ≤
      ratToENNReal ((D180.Occ.ALLOW_NUM : ℚ) / D180.Occ.ALLOW_DEN) := by
  have hP : 0 ≤ pacc2904Q := by unfold pacc2904Q; positivity
  calc ratToENNReal pacc2904Q *
        expectedValue (sampleTape n) (fun history => Pr[bgsDigestCovered history | sampleGoodDigest])
      ≤ ratToENNReal pacc2904Q * ratToENNReal (average (1 / (HT_INST : ℚ)) D180.Occ.LIFETIME bgsCoverUb) :=
        mul_le_mul' le_rfl (expected_cover_le_average n hn)
    _ = ratToENNReal (pacc2904Q * average (1 / (HT_INST : ℚ)) D180.Occ.LIFETIME bgsCoverUb) :=
        (ratToENNReal_mul hP).symm
    _ ≤ ratToENNReal ((D180.Occ.ALLOW_NUM : ℚ) / D180.Occ.ALLOW_DEN) :=
        ratToENNReal_mono (D180.Occ.occ_rat_le_pr HT_INST (by decide))

/-- The digest prefactor is below EXT-4's PR-scaled prefactor (`covscale ≥ 1`). -/
theorem covFactor2899_le_pacc2904 : covFactor2899Q ≤ pacc2904Q := by
  unfold covFactor2899Q pacc2904Q HMSG_MULT T_GATE BGS_Q5 BGS_Q4 BGS_NP HT_INST D180.BGS_NK
    D180.Occ.T_GATE D180.Occ.Q5 D180.Occ.Q4 D180.Occ.INST_FULL
  norm_num

/-- **`expected_coverageDensity_wideR_D180_le` (bonus).** Under the base load only (`n ≤ 2^40` i.i.d. signed
    digests, no early hits), the 2,883 B digest's `E[coverageDensity]` is within EXT-4's base-load allowance. -/
theorem expected_coverageDensity_wideR_D180_le (n : Nat) (hn : n ≤ D180.Occ.LIFETIME) :
    expectedValue (sampleTape n) coverageDensity ≤ ratToENNReal ((D180.Occ.ALLOW_NUM : ℚ) / D180.Occ.ALLOW_DEN) := by
  rw [show coverageDensity = fun h => ratToENNReal covFactor2899Q * Pr[bgsDigestCovered h | sampleGoodDigest] from
      funext coverageDensity_eq_factor, expectedValue_const_mul]
  have hP : 0 ≤ pacc2904Q := le_trans covFactor2899_nonneg covFactor2899_le_pacc2904
  exact (mul_le_mul' (ratToENNReal_mono covFactor2899_le_pacc2904) le_rfl).trans (expected_cover_wideR_2904_le n hn)

end ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899

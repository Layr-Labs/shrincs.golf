import ShrincsGolfCandidate.Match.CodeWCovLoad
/-! # The digest game at the numbers of `NumSec.lean`, weighted middle code. Copy of `CovGame.lean` (`CodeWCovGame.lean`) -/
set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

namespace ShrincsGolfCandidate.KeyW.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open scoped BigOperators ENNReal

/-- Choices signed at position `p`. -/
def histAt (sd : List GoodDigest) (p : HTPos) : Set Choice := {c | ⟨p, c⟩ ∈ sd}
/-- The signed digests `sd` cover `g`, truly or directly. -/
def covL (sd : List GoodDigest) (g : GoodDigest) : Prop := covered g.pos.U (histAt sd g.pos) g.ch
def covDL (sd : List GoodDigest) (g : GoodDigest) : Prop := coveredD g.pos.U (histAt sd g.pos) g.ch
/-- At some position half a round-0 owner, or a whole one, is known without a signature of that owner. -/
def HalfBad (sd : List GoodDigest) : Prop := ∃ p : HTPos, someHalf p.U (histAt sd p)
def RootBad (sd : List GoodDigest) : Prop := ∃ p : HTPos, someRoot p.U (histAt sd p)

theorem histAt_mono {a b : List GoodDigest} (h : ∀ y ∈ a, y ∈ b) (p : HTPos) : histAt a p ⊆ histAt b p := fun _ hc => h _ hc
theorem covL_mono (a b : List GoodDigest) (g : GoodDigest) (h : ∀ y ∈ a, y ∈ b) (c : covL a g) : covL b g :=
  covered_mono (histAt_mono h _) c

/-- `P` is the digest game of a key with usable positions `S`. -/
structure IsKey (S : Finset HTPos) (P : Prm Salt GoodDigest) : Prop where
  line : ∀ r i, P.line r i = r + (i : Salt)
  r0 : ∀ r, Pr[= r | P.r0Dist] = ((2 : ℝ≥0∞) ^ 97)⁻¹
  acc : P.accProb = ((wgt S * Fintype.card Choice * HMSG_MULT : Nat) : ℝ≥0∞) / 2 ^ 256
  dist : 0 < wgt S → ∀ g : GoodDigest, Pr[= g | P.dist] =
    if g.pos ∈ S then (g.pos.slot : ℝ≥0∞) / ((wgt S * Fintype.card Choice : Nat) : ℝ≥0∞) else 0

/-- Signed digests, with the allowance for early ones. -/
noncomputable def tape (P : Prm Salt GoodDigest) : ProbComp (List GoodDigest) := sampleList P.dist (LIFETIME + EARLY_CAP)

/-- Charge per query outside the digest hash, value per query, second moment. -/
noncomputable def cE : ℝ≥0∞ := ofQ Sheet.c
/-- What the digest game needs at weight `M`: value `B` per query and second moment `m₂` of the coverage. -/
def WFacts (M : Nat) (B m₂ : ℝ≥0∞) : Prop :=
  ∀ (S : Finset HTPos) (P : Prm Salt GoodDigest), IsKey S P → M ≤ wgt S →
    MaxFormHyp P covL LIFETIME EARLY_CAP cE B ∧ Cov2Hyp P covL LIFETIME EARLY_CAP m₂

/-- **Firewall**: coverage that is not direct, down to the weight of the weak tier. -/
def FireFact : Prop := ∀ (S : Finset HTPos) (P : Prm Salt GoodDigest), IsKey S P → Sheet.Zw ≤ wgt S →
  ofQ Sheet.acc * expectedValue (tape P) (fun t => Pr[fun g => covL t g ∧ ¬ covDL t g | P.dist]) ≤ ofQ Sheet.fire

/-- Hypertree leaf of layer `l` on the path of `p`: layer, and address from that layer up. -/
def leafOf (l : Fin 4) (p : HTPos) : Fin 4 × Nat := (l, p.nat / 2 ^ htBitOffset l.val)

open Classical in
/-- Positions without a failed leaf. -/
noncomputable def alive (fails : Set (Fin 4 × Nat)) : Finset HTPos := Finset.univ.filter fun p => ∀ l, leafOf l p ∉ fails

/-- Failure probability of a leaf: no hit up to the counter cap, or 14 words with too many disclosed starts. -/
def pLeaf (l : Nat) : ℚ := 1 / 2 ^ Sheet.B l + (Sheet.q l / 10 ^ 7) ^ 14

/-- Leaves fail at most as often as independent leaves with probability `pLeaf`. -/
def FailLaw {Env : Type} (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat)) : Prop :=
  ∀ F : Finset (Fin 4 × Nat), Pr[fun e => ∀ x ∈ F, x ∈ fails e | σ] ≤ ∏ x ∈ F, ofQ (pLeaf x.1.val)

/-- Extra charge per query for half-known and known roots. -/
noncomputable def halfCost (P : Prm Salt GoodDigest) : ℝ≥0∞ := cE * (Pr[HalfBad | tape P] / 2 + Pr[RootBad | tape P])

end ShrincsGolfCandidate.KeyW.Security

namespace ShrincsGolfCandidate.KeyW.Cen

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.KeyW.Security
open scoped BigOperators ENNReal

abbrev chs (p : HTPos) (t : List GoodDigest) : List Choice := at1 GoodDigest.pos GoodDigest.ch p t

theorem histAt_eq (t : List GoodDigest) (p : HTPos) : histAt t p = lst (chs p t) := by
  ext c
  simp only [histAt, Set.mem_ofPred_eq, at1, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · intro h; exact ⟨_, h, rfl, rfl⟩
  · rintro ⟨⟨p', c'⟩, h, rfl, rfl⟩; exact h

/-- Probability of position `p`. -/
noncomputable def rr (S : Finset HTPos) (p : HTPos) : ℝ≥0∞ := if p ∈ S then ENNReal.ofReal ((p.slot : ℝ) / (wgt S : Nat)) else 0

def gdEquiv : GoodDigest ≃ HTPos × Choice := ⟨fun g => (g.pos, g.ch), fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩

theorem rr_sum {S : Finset HTPos} (h : 0 < wgt S) : ∑ p, rr S p = 1 := by
  have hW : (0 : ℝ) < (wgt S : Nat) := by exact_mod_cast h
  unfold rr
  rw [Finset.sum_ite_mem, Finset.univ_inter, ← ENNReal.ofReal_sum_of_nonneg fun p _ => by positivity, ← Finset.sum_div, ← Nat.cast_sum]
  change ENNReal.ofReal ((wgt S : ℝ) / (wgt S : ℝ)) = 1
  rw [div_self hW.ne', ENNReal.ofReal_one]

/-- **A key in the form of `CenThin`.** -/
theorem law {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : IsKey S P) (h : 0 < wgt S) :
    Law GoodDigest.pos GoodDigest.ch (rr S) P.dist (sampleList P.dist) where
  one := rr_sum h
  zero g := by simp only [sampleList, expectedValue_pure]
  succ n g := by simp only [sampleList, expectedValue_bind, expectedValue_pure]
  draw F := by
    rw [expectedValue_def, ← gdEquiv.symm.tsum_eq, tsum_fintype, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold mC
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hP.dist h]
    change (if p ∈ S then (p.slot : ℝ≥0∞) / ((wgt S * Fintype.card Choice : Nat) : ℝ≥0∞) else 0) * F p c = _
    unfold rr
    split_ifs
    · have hW : (0 : ℝ) < (wgt S : Nat) := by exact_mod_cast h
      rw [ENNReal.ofReal_div_of_pos hW, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
      ring
    · rw [zero_mul, zero_mul]

theorem sh_lt (p : HTPos) : p.sh < 3 := by unfold HTPos.sh shallow; split_ifs <;> omega
theorem own_sh (p : HTPos) : Sheet.own p.sh = p.U := by
  unfold HTPos.U HTPos.uLog
  have := sh_lt p
  generalize p.sh = k at *
  interval_cases k <;> rfl
theorem slot_sh (p : HTPos) : Sheet.slot p.sh = p.slot := by
  unfold HTPos.slot HTPos.sh shallow lw; split_ifs <;> rfl

/-- Number of positions of each class. -/
theorem card_class : ∀ k < 3, (Finset.univ.filter fun p : HTPos => p.sh = k).card = Sheet.npos k := by
  have h (k : Nat) : (Finset.univ.filter fun p : HTPos => p.sh = k).card = 512 * (d1 * (512 * (d3 * (if 0 = k then 1 else 0) + s3 * if 1 = k then 1 else 0)) +
      s1 * (512 * (d3 * (if 1 = k then 1 else 0) + s3 * if 2 = k then 1 else 0))) := by
    rw [Finset.card_filter, ← htPosEquiv.symm.sum_comp, Fintype.sum_prod_type]
    have e : ∀ a : Fin (htN 0), ∑ y : Fin (htN 1) × Fin (htN 2) × Fin (htN 3), (if (htPosEquiv.symm (a, y)).sh = k then 1 else 0) =
        d1 * (512 * (d3 * (if 0 = k then 1 else 0) + s3 * if 1 = k then 1 else 0)) + s1 * (512 * (d3 * (if 1 = k then 1 else 0) + s3 * if 2 = k then 1 else 0)) := fun a => by
      rw [Fintype.sum_prod_type]
      refine Eq.trans ?_ (sum_layer d1 s1 fun s => 512 * (d3 * (if s + 0 = k then 1 else 0) + s3 * if s + 1 = k then 1 else 0))
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Fintype.sum_prod_type]
      refine (Finset.sum_congr rfl fun c _ => sum_layer d3 s3 fun s => if (if d1 ≤ b.val then 1 else 0) + s = k then 1 else 0).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact congrArg (· * _) (show htN 2 = 512 from rfl)
    rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact congrArg (· * _) (show htN 0 = 512 from rfl)
  intro k hk
  rw [h]
  interval_cases k <;> decide

theorem rr_le {S : Finset HTPos} {y : Nat} (hy : y < 3) (h : Sheet.Y y ≤ wgt S) (p : HTPos) : rr S p ≤ ofQ (Sheet.slot p.sh / Sheet.Y y) := by
  unfold rr
  split_ifs
  · rw [slot_sh]; unfold ofQ
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast (Y_facts y hy).1) (by exact_mod_cast h)
  · exact zero_le

/-- **Sum over positions** against the shares `sh y k` of the sheet. -/
theorem sum_class {S : Finset HTPos} {y : Nat} (hy : y < 3) (h : Sheet.Y y ≤ wgt S) (G : Nat → ℝ≥0∞) :
    ∑ p, rr S p * G p.sh ≤ ∑ k ∈ Finset.range 3, ofQ (Sheet.sh y k) * G k := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range 3) (g := HTPos.sh) fun p _ => Finset.mem_range.mpr (sh_lt p)]
  refine Finset.sum_le_sum fun k hk => ?_
  have e : ∀ p ∈ Finset.univ.filter (fun p : HTPos => p.sh = k), rr S p * G p.sh ≤ ofQ (Sheet.slot k / Sheet.Y y) * G k := fun p hp => by
    have : p.sh = k := (Finset.mem_filter.mp hp).2
    rw [← this]; exact mul_le_mul' (rr_le hy h p) le_rfl
  refine (Finset.sum_le_card_nsmul _ _ _ e).trans (le_of_eq ?_)
  rw [card_class k (Finset.mem_range.mp hk), nsmul_eq_mul, ← mul_assoc, ← qnat, ← qmul (by positivity)]
  congr 2; unfold Sheet.sh; push_cast; ring

variable {S : Finset HTPos} {P : Prm Salt GoodDigest} {y : Nat}

theorem wgt_le (S : Finset HTPos) : wgt S ≤ Sheet.Z := by
  have h : ∑ p : HTPos, p.slot = Sheet.Z := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range 3) (g := HTPos.sh) fun p _ => Finset.mem_range.mpr (sh_lt p)]
    have e : ∀ k ∈ Finset.range 3, ∑ p ∈ Finset.univ.filter (fun p : HTPos => p.sh = k), p.slot = Sheet.npos k * Sheet.slot k := fun k hk => by
      rw [Finset.sum_congr rfl fun p hp => show p.slot = Sheet.slot k by rw [← slot_sh, (Finset.mem_filter.mp hp).2], Finset.sum_const,
        card_class k (Finset.mem_range.mp hk), smul_eq_mul]
    rw [Finset.sum_congr rfl e]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    exact Match2769.digest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [← h]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)

theorem rr_cases (S : Finset HTPos) (p : HTPos) : rr S p = ENNReal.ofReal ((Sheet.slot p.sh : ℝ) / (wgt S : Nat)) ∨ rr S p = 0 := by
  unfold rr; rw [slot_sh]; split_ifs; exacts [Or.inl rfl, Or.inr rfl]

/-- **Mean at one position**, from means `B` per load. -/
theorem ev_loads (hP : IsKey S P) (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) (p : HTPos) (h : List Choice → ℚ) (h0 : ∀ l, 0 ≤ h l) (hn : h [] = 0)
    {K : Nat} (hK : K ≤ 128) (hz : ∀ l, K < l.length → h l = 0) (B : Nat → ℚ)
    (hB : ∀ i < K, umean (Fin (i + 1) → Choice) (fun H => h (List.ofFn H)) ≤ B (i + 1)) :
    expectedValue (tape P) (fun t => ofQ (h (chs p t))) ≤ ofQ (∑ i ∈ Finset.range K, (wy y p.sh (i + 1) : ℚ) / 2 ^ 120 * B (i + 1)) := by
  have L := law hP ((Y_facts y hy).1.trans_le hS)
  have hb0 : ∀ i < K, 0 ≤ B (i + 1) := fun i hi => (umean_nonneg fun H => h0 _).trans (hB i hi)
  have hr := L.add_oth p
  refine (L.le_loads p Sheet.LD K (fun l => ofQ (h l)) (by rw [hn, qzero]) (fun l hl => by rw [hz l hl, qzero])
    (fun j => ofQ ((wy y p.sh j : ℚ) / 2 ^ 120)) fun i hi => ?_).trans ?_
  · refine (load_enn (sh_lt p) hy (by omega) hS (wgt_le S) (rr_cases S p) hr (Nat.succ_pos i)).trans (le_of_eq ?_)
    unfold ofQ; congr 1; push_cast; rfl
  · rw [qsum _ _ fun i hi => mul_nonneg (by positivity) (hb0 i (Finset.mem_range.mp hi))]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [mL_ofQ _ _ h0, ← qmul (by positivity)]
    exact qmono (mul_le_mul_of_nonneg_left (hB i (Finset.mem_range.mp hi)) (by positivity))

/-- Loads above 128. -/
theorem ev_last (hP : IsKey S P) (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) (p : HTPos) :
    expectedValue (tape P) (fun t => if 129 ≤ (chs p t).length then (1 : ℝ≥0∞) else 0) ≤ ofQ (Sheet.last y) := by
  have L := law hP ((Y_facts y hy).1.trans_le hS)
  refine (L.ge_load p Sheet.LD 129).trans ?_
  have hY : (0 : ℚ) < Sheet.Y y := by exact_mod_cast (Y_facts y hy).1
  have h36 : Sheet.slot p.sh ≤ 36 := (by decide : ∀ k < 3, Sheet.slot k ≤ 36) _ (sh_lt p)
  have hc : ((Sheet.LD.choose 129 : Nat) : ℚ) ≤ (Sheet.LD : ℚ) ^ 129 / (Nat.factorial 129 : Nat) := Nat.choose_le_pow_div 129 Sheet.LD
  have hr : rr S p ≤ ofQ (36 / Sheet.Y y) := (rr_le hy hS p).trans (qmono (div_le_div_of_nonneg_right (by exact_mod_cast h36) hY.le))
  have hp : ∀ (n : Nat) (a : ℚ), 0 ≤ a → ofQ (a ^ n) = ofQ a ^ n := fun n a ha => by
    unfold ofQ; rw [Rat.cast_pow, ENNReal.ofReal_pow (by exact_mod_cast ha)]
  calc _ ≤ ofQ ((Sheet.LD : ℚ) ^ 129 / (Nat.factorial 129 : Nat)) * ofQ (36 / Sheet.Y y) ^ 129 :=
        mul_le_mul' ((qnat _).symm.le.trans (qmono hc)) (pow_le_pow_left' hr _)
    _ = ofQ (Sheet.last y) := by
        rw [← hp _ _ (by positivity), ← qmul (by positivity)]
        unfold Sheet.last
        generalize Sheet.LD = n
        generalize Nat.factorial 129 = f
        generalize Sheet.Y y = Y
        generalize 129 = e
        congr 1
        rw [div_pow, div_mul_div_comm]; push_cast; rw [mul_pow]

theorem sh_nonneg (y k : Nat) : 0 ≤ Sheet.sh y k := by unfold Sheet.sh; positivity

/-- **First moment** over all positions. -/
theorem ev_all (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) (f : HTPos → List GoodDigest → ℝ≥0∞) (X : Nat → ℚ) (hX : ∀ k < 3, 0 ≤ X k)
    (h : ∀ p, expectedValue (tape P) (f p) ≤ ofQ (X p.sh)) :
    expectedValue (tape P) (fun t => ∑ p, rr S p * f p t) ≤ ofQ (Sheet.s3 fun k => Sheet.sh y k * X k) := by
  rw [ev_sum]; simp only [ev_mul]
  refine (Finset.sum_le_sum fun p _ => mul_le_mul' le_rfl (h p)).trans ((sum_class hy hS fun k => ofQ (X k)).trans (le_of_eq ?_))
  rw [← s3_eq, qsum _ _ fun k hk => mul_nonneg (sh_nonneg y k) (hX k (Finset.mem_range.mp hk))]
  exact Finset.sum_congr rfl fun k _ => (qmul (sh_nonneg y k) _).symm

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

/-- Coverage that is not direct. -/
noncomputable def nd (P : Prm Salt GoodDigest) (t : List GoodDigest) : ℝ≥0∞ := Pr[fun g => covL t g ∧ ¬ covDL t g | P.dist]

theorem cov_le (hP : IsKey S P) (h : 0 < wgt S) (t : List GoodDigest) :
    cov P covL t ≤ (∑ p, rr S p * ofQ (covDir p.U (lst (chs p t)))) + nd P t := by
  classical
  have e1 : expectedValue P.dist (fun g => ind (covDL t g)) = ∑ p, rr S p * ofQ (covDir p.U (lst (chs p t))) := by
    refine ((law hP h).draw fun p c => ind (coveredD p.U (histAt t p) c)).trans (Finset.sum_congr rfl fun p _ => ?_)
    congr 1
    rw [← histAt_eq]
    unfold covDir
    rw [← mC_ofQ _ fun c => by split_ifs <;> norm_num]
    congr 1; funext c; unfold ind
    by_cases hc : coveredD p.U (histAt t p) c
    · rw [if_pos hc, if_pos hc, qone]
    · rw [if_neg hc, if_neg hc, qzero]
  unfold cov nd
  rw [← e1, probEvent_eq_ev_ind, ← expectedValue_add]
  refine expectedValue_mono _ fun g => ?_
  unfold ind
  by_cases h1 : covL t g <;> by_cases h2 : covDL t g <;> simp [h1, h2]

theorem Ycov_le (hP : IsKey S P) (t : List GoodDigest) : Ycov P covL t ≤ ofQ Sheet.acc * cov P covL t := by
  have e : Ycov P covL t = P.accProb * cov P covL t := by
    unfold Ycov cov Prm.accProb
    rw [expectedValue_def, tsum_fintype, Fintype.sum_bool]
    simp
  rw [e]
  have h1 := acc_le (Fintype.card Choice) HMSG_MULT ((wgt_le S).trans Sheet.sheet_params.1.le)
  have h2 : Sheet.acc = ((Z_POS * Fintype.card Choice * HMSG_MULT : Nat) : ℚ) / 2 ^ 256 := by rw [card_choice]; exact Sheet.sheet_acc
  exact mul_le_mul' (hP.acc.le.trans (h1.trans (congrArg ofQ h2).symm.le)) le_rfl

end ShrincsGolfCandidate.KeyW.Cen

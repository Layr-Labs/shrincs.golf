import ShrincsGolfCandidate.Bgs4.Ext2899.Ext12.PairBridge2899
import ShrincsGolfCandidate.Ext2899.RhoB3.VarDecomp
import ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTailBridge2899

/-!
# EXT-12 · `MaxForm2899Closure`: concrete `MaxFormHyp`, `Cov2Hyp` and `O5` for `S = 2,899 B`

Targets are EXT-10's (`EarlyTailBridge2899.ideal_secure_maxform_r97_avg`, EXT-3's abstract per-point game):

* `R97.MaxFormHyp P covered (2^40) (2^31 + 2^20) cc B` : `E_{t ← sampleList P.dist (L+N)}[max cc (Ycov P covered t)] ≤ B`;
* `R97.Cov2Hyp P covered (2^40) (2^31 + 2^20) m₂`    : `E_{t ← sampleList P.dist (L+N)}[cov P covered t ^ 2] ≤ m₂`;
* O5 : `Q·B + e^-255 + θ(Qq + (Qq)²) + θ⁻¹ m₂ (+ ε) ≤ Q / 2^127` for every `Q ≥ 1` with `q ≤ 2^-96`, `Q q ≤ 2^31`.

**The digest model** (`UnifDigest dist m`): `dist = (toGD ∘ ι) <$> digestD posD sampleBgsBody`, `posD` uniform on a
finite position type `Pos` with `|Pos| ≥ m`, `ι : Pos ↪ Fin HT_INST`.  EXT-9's `sampleGoodDigest` is the case
`Pos = Fin HT_INST` (`unifDigest_sampleGoodDigest`); under path rejection `Pos` is the surviving set `S` of the key.
`covered = Occ2899.bgsDigestCovered` (EXT-9).  `cc = ofReal c2899`, `c2899 = (2^58+67)/(67·2^179)` (EXT-8),
`Pr[P.acc] ≤ aAcc = covFactor2899Q` (EXT-9's exact acceptance probability, `aAcc_eq`).

**Path rejection (correction 3).**  RHO-B3's `hN : 111669149280 ≤ |Pos|` is *not* a theorem for a fixed key: the
surviving count is random.  §6 proves `Pr_key[|S| < M_PR] ≤ 2^-160` (`M_PR = 110,000,000,000`) from the per-layer
leaf-failure tail `PRTailHyp` (union bound over `k`-sets of HT leaves, each failing with probability `≤ 2^-30`) and
the deterministic loss structure (`lost_le`), and `ideal_secure_2899_keyavg` averages the bound over keys, charging
the bad keys `2^-160` in total.  All max-form certificates are therefore taken at `m ≥ M_PR`.

Remaining hypotheses of the exported theorems, and owners:
* `hT : RhoB2.TKSound dig9 tkD180` — RHO-B1's certified tables (via RHO-B2's `TKSound_of_tables`).
* `PRTailHyp σ F` and `hdist` (the signer's digest law is uniform on the surviving positions × independent body,
  `S = survivors F`) — the scheme/O2 port (EXT-6 `signTryLoop`, EXT-4 `retry` law).
* `hacc`, `hoth`, `DetFMHyp` — EXT-10 / O2 (`hoth` with EXT-8's `c2899`, `DetFMHyp` from EXT-2).

No `sorry`, no `admit`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.Ext12

open OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.Ext2899.RhoB3
open ShrincsGolfCandidate.Ext2899.RhoB3.VarDecomp (sampleList digestD covDen pairCoverR)
open ShrincsGolfCandidate.Fable.T1.NegAssoc (avg)
open ShrincsGolfCandidate.Fable.T1.PairDP (tkD180 pairNum pairDen)
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ2899 (BgsBody sampleBgsBody)
open scoped ENNReal BigOperators

/-! ### 1. `ρ` certificates at the capped loads (`decide +kernel`, RHO-B3's `rho_of_cert` form) -/

/-- Capped load, `M_PR` instances: exact ratio `0.9861029`, certified `1288240/10^6`. -/
theorem rhoCert_cap_pr :
    (gridSumW (pmfCapUb320 110314000000) pnD180 tkD180 104 0 rhoGridB3 +
        tailUbN 110314000000 N_CAP 105 * pairDen tkD180 104) * 1000000 ≤
      1288240 * 110314000000 * 184530145793364 ^ 2 * pairDen tkD180 104 := by
  decide +kernel

/-- Load `2^40 + 2^32`, `M_PR`: exact ratio `1.0061770`, certified `974141/10^6`. -/
theorem rhoCert_e32_pr :
    (gridSumW (pmfConvUb320 110314000000 32) pnD180 tkD180 104 0 rhoGridB3 +
        tailUbN 110314000000 N_E32 105 * pairDen tkD180 104) * 1000000 ≤
      974141 * 110314000000 * 184530145793364 ^ 2 * pairDen tkD180 104 := by
  decide +kernel

/-- Capped load, `inst_cov`: exact ratio `0.8315258`, certified `1120477/10^6`. -/
theorem rhoCert_cap_cov :
    (gridSumW (pmfCapUb320 111669149280) pnD180 tkD180 104 0 rhoGridB3 +
        tailUbN 111669149280 N_CAP 105 * pairDen tkD180 104) * 1000000 ≤
      1120477 * 111669149280 * 184530145793364 ^ 2 * pairDen tkD180 104 := by
  decide +kernel

theorem rho_cap_pr (P : ℕ → ℝ) (hP0 : P 0 = 0) (hP1 : ∀ q, P q ≤ 1) (hPm : Monotone P)
    (hPub : ∀ q, 1 ≤ q → q ≤ 104 → P q ≤ (pairNum tkD180 q : ℝ) / pairDen tkD180 q)
    {m n : ℕ} (hm : M_PR ≤ m) (hn : n ≤ N_CAP) :
    (1 / (m : ℝ)) * avg (1 / (m : ℝ)) n P ≤ (1288240 / 1000000) * ((184530145793364 : ℝ) / 2 ^ 160) ^ 2 := by
  have h := rho_of_cert (wt := pmfCapUb320 110314000000) (inst0 := 110314000000) (n0 := N_CAP)
    (tw := tailUbN 110314000000 N_CAP 105) (rn := 1288240) (rd := 1000000) (mu := 184530145793364)
    (by norm_num) (by norm_num) (fun j => pmfCapUb320_le (by norm_num) j)
    (avg_tail_le_tailUbN (by norm_num) _ 105) rhoCert_cap_pr P hP0 hP1 hPm hPub hm hn
  simpa only [Nat.cast_ofNat] using h

theorem rho_e32_pr (P : ℕ → ℝ) (hP0 : P 0 = 0) (hP1 : ∀ q, P q ≤ 1) (hPm : Monotone P)
    (hPub : ∀ q, 1 ≤ q → q ≤ 104 → P q ≤ (pairNum tkD180 q : ℝ) / pairDen tkD180 q)
    {m n : ℕ} (hm : M_PR ≤ m) (hn : n ≤ N_E32) :
    (1 / (m : ℝ)) * avg (1 / (m : ℝ)) n P ≤ (974141 / 1000000) * ((184530145793364 : ℝ) / 2 ^ 160) ^ 2 := by
  have h := rho_of_cert (wt := pmfConvUb320 110314000000 32) (inst0 := 110314000000) (n0 := N_E32)
    (tw := tailUbN 110314000000 N_E32 105) (rn := 974141) (rd := 1000000) (mu := 184530145793364)
    (by norm_num) (by norm_num) (fun j => pmfE32Ub320_le (by norm_num) j)
    (avg_tail_le_tailUbN (by norm_num) _ 105) rhoCert_e32_pr P hP0 hP1 hPm hPub hm hn
  simpa only [Nat.cast_ofNat] using h

theorem rho_cap_cov (P : ℕ → ℝ) (hP0 : P 0 = 0) (hP1 : ∀ q, P q ≤ 1) (hPm : Monotone P)
    (hPub : ∀ q, 1 ≤ q → q ≤ 104 → P q ≤ (pairNum tkD180 q : ℝ) / pairDen tkD180 q)
    {m n : ℕ} (hm : INST_COV ≤ m) (hn : n ≤ N_CAP) :
    (1 / (m : ℝ)) * avg (1 / (m : ℝ)) n P ≤ (1120477 / 1000000) * ((184530145793364 : ℝ) / 2 ^ 160) ^ 2 := by
  have h := rho_of_cert (wt := pmfCapUb320 111669149280) (inst0 := 111669149280) (n0 := N_CAP)
    (tw := tailUbN 111669149280 N_CAP 105) (rn := 1120477) (rd := 1000000) (mu := 184530145793364)
    (by norm_num) (by norm_num) (fun j => pmfCapUb320_le (by norm_num) j)
    (avg_tail_le_tailUbN (by norm_num) _ 105) rhoCert_cap_cov P hP0 hP1 hPm hPub hm hn
  simpa only [Nat.cast_ofNat] using h

/-! ### 2. Variance, max form and second moment on the concrete digest model -/

section Model

variable {Pos : Type} [Fintype Pos] [DecidableEq Pos] (posD : ProbComp Pos)

/-- `Var(covDen) ≤ ρ μ̂²` at the capped load for `|Pos| ≥ M_PR` (RHO-B3 Bridge 3 + RHO-B2 Bridge 2 + the
`M_PR` certificate).  Remaining hypothesis: `hT` (RHO-B1's tables). -/
theorem var_cap_pr (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹) (hN : M_PR ≤ Fintype.card Pos)
    (hT : RhoB2.TKSound dig9 tkD180) {n : ℕ} (hn : n ≤ N_CAP) :
    (expectedValue (sampleList (digestD posD sampleBgsBody) n)
        (fun t => covDen posD sampleBgsBody cov9 t ^ 2)).toReal -
      (expectedValue (sampleList (digestD posD sampleBgsBody) n) (covDen posD sampleBgsBody cov9)).toReal ^ 2 ≤
      (1288240 / 1000000) * ((184530145793364 : ℝ) / 2 ^ 160) ^ 2 :=
  (VarDecomp.var_covDen_le posD sampleBgsBody cov9 hpos (le_trans (by unfold M_PR; norm_num) hN) cov9_mono n).trans
    (rho_cap_pr (pairCoverR sampleBgsBody cov9) (VarDecomp.pairCoverR_zero sampleBgsBody cov9_nil)
      (VarDecomp.pairCoverR_le_one sampleBgsBody) (VarDecomp.pairCoverR_mono sampleBgsBody cov9_mono)
      (hB2_of_TKSound hT) hN hn)

theorem var_e32_pr (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹) (hN : M_PR ≤ Fintype.card Pos)
    (hT : RhoB2.TKSound dig9 tkD180) {n : ℕ} (hn : n ≤ N_E32) :
    (expectedValue (sampleList (digestD posD sampleBgsBody) n)
        (fun t => covDen posD sampleBgsBody cov9 t ^ 2)).toReal -
      (expectedValue (sampleList (digestD posD sampleBgsBody) n) (covDen posD sampleBgsBody cov9)).toReal ^ 2 ≤
      (974141 / 1000000) * ((184530145793364 : ℝ) / 2 ^ 160) ^ 2 :=
  (VarDecomp.var_covDen_le posD sampleBgsBody cov9 hpos (le_trans (by unfold M_PR; norm_num) hN) cov9_mono n).trans
    (rho_e32_pr (pairCoverR sampleBgsBody cov9) (VarDecomp.pairCoverR_zero sampleBgsBody cov9_nil)
      (VarDecomp.pairCoverR_le_one sampleBgsBody) (VarDecomp.pairCoverR_mono sampleBgsBody cov9_mono)
      (hB2_of_TKSound hT) hN hn)

theorem var_cap_cov (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN : INST_COV ≤ Fintype.card Pos)
    (hT : RhoB2.TKSound dig9 tkD180) {n : ℕ} (hn : n ≤ N_CAP) :
    (expectedValue (sampleList (digestD posD sampleBgsBody) n)
        (fun t => covDen posD sampleBgsBody cov9 t ^ 2)).toReal -
      (expectedValue (sampleList (digestD posD sampleBgsBody) n) (covDen posD sampleBgsBody cov9)).toReal ^ 2 ≤
      (1120477 / 1000000) * ((184530145793364 : ℝ) / 2 ^ 160) ^ 2 :=
  (VarDecomp.var_covDen_le posD sampleBgsBody cov9 hpos (le_trans (by unfold INST_COV; norm_num) hN) cov9_mono
    n).trans
    (rho_cap_cov (pairCoverR sampleBgsBody cov9) (VarDecomp.pairCoverR_zero sampleBgsBody cov9_nil)
      (VarDecomp.pairCoverR_le_one sampleBgsBody) (VarDecomp.pairCoverR_mono sampleBgsBody cov9_mono)
      (hB2_of_TKSound hT) hN hn)

/-- **Max form on the model** (RHO-B3's `ev_max_le`, variance form): with `E[C] ≤ μC`, `Var(C) ≤ V` and
`a ≤ aA`, `E[max(c, a·C)] ≤ (c + aA·μC + √(aA²·V + (c − aA·μC)²)) / 2`. -/
theorem maxForm_model {n : ℕ} {μC V aA c : ℝ}
    (hmean : (expectedValue (sampleList (digestD posD sampleBgsBody) n) (covDen posD sampleBgsBody cov9)).toReal ≤ μC)
    (hvar : (expectedValue (sampleList (digestD posD sampleBgsBody) n)
        (fun t => covDen posD sampleBgsBody cov9 t ^ 2)).toReal -
      (expectedValue (sampleList (digestD posD sampleBgsBody) n) (covDen posD sampleBgsBody cov9)).toReal ^ 2 ≤ V)
    (hV : 0 < V) (haA0 : 0 < aA) (haA1 : aA ≤ 1) (hc : 0 ≤ c) (a : ℝ≥0∞) (ha : a ≤ ENNReal.ofReal aA) :
    (expectedValue (sampleList (digestD posD sampleBgsBody) n)
        (fun t => max (ENNReal.ofReal c) (a * covDen posD sampleBgsBody cov9 t))).toReal ≤
      (c + aA * μC + √(aA ^ 2 * V + (c - aA * μC) ^ 2)) / 2 := by
  set mx := sampleList (digestD posD sampleBgsBody) n
  have ha1 : a ≤ 1 := ha.trans (ENNReal.ofReal_le_one.mpr haA1)
  have hat : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ha1
  have har : a.toReal ≤ aA := ENNReal.toReal_le_of_le_ofReal haA0.le ha
  have har0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
  have hm0 : 0 ≤ (expectedValue mx (covDen posD sampleBgsBody cov9)).toReal := ENNReal.toReal_nonneg
  refine VarDecomp.ev_max_le mx (fun t => a * covDen posD sampleBgsBody cov9 t)
    (fun t => mul_le_one' ha1 (VarDecomp.covDen_le_one posD sampleBgsBody cov9 t)) hc (mul_pos (pow_pos haA0 2) hV) ?_ ?_
  · rw [VarDecomp.ev_const_mul, ENNReal.toReal_mul]
    exact mul_le_mul har hmean hm0 haA0.le
  · rw [VarDecomp.var_scale mx (covDen posD sampleBgsBody cov9) a hat]
    calc a.toReal ^ 2 * ((expectedValue mx (fun t => covDen posD sampleBgsBody cov9 t ^ 2)).toReal -
            (expectedValue mx (covDen posD sampleBgsBody cov9)).toReal ^ 2)
        ≤ a.toReal ^ 2 * V := mul_le_mul_of_nonneg_left hvar (sq_nonneg _)
      _ ≤ aA ^ 2 * V := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ har0 har 2) hV.le

/-- Second moment: `E[C²] = Var(C) + E[C]² ≤ V + μC²`. -/
theorem secondMoment_model {n : ℕ} {μC V : ℝ}
    (hmean : (expectedValue (sampleList (digestD posD sampleBgsBody) n) (covDen posD sampleBgsBody cov9)).toReal ≤ μC)
    (hvar : (expectedValue (sampleList (digestD posD sampleBgsBody) n)
        (fun t => covDen posD sampleBgsBody cov9 t ^ 2)).toReal -
      (expectedValue (sampleList (digestD posD sampleBgsBody) n) (covDen posD sampleBgsBody cov9)).toReal ^ 2 ≤ V) :
    (expectedValue (sampleList (digestD posD sampleBgsBody) n)
        (fun t => covDen posD sampleBgsBody cov9 t ^ 2)).toReal ≤ V + μC ^ 2 := by
  have hm0 : 0 ≤ (expectedValue (sampleList (digestD posD sampleBgsBody) n)
      (covDen posD sampleBgsBody cov9)).toReal := ENNReal.toReal_nonneg
  nlinarith [pow_le_pow_left₀ hm0 hmean 2]

end Model

/-! ### 3. EXT-3 / EXT-10 interface: `MaxFormHyp` and `Cov2Hyp` on `UnifDigest` -/

/-- The 2,899 B honest digest law: uniform position on `≥ m` positions (embedded in `Fin HT_INST`), independent
uniform BGS body, assembled by EXT-9's `toGD`. -/
def UnifDigest (dist : ProbComp GoodDigest) (m : ℕ) : Prop :=
  ∃ (Pos : Type) (_ : Fintype Pos) (_ : DecidableEq Pos) (posD : ProbComp Pos) (ι : Pos → Fin HT_INST),
    Function.Injective ι ∧ (∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹) ∧ m ≤ Fintype.card Pos ∧
      dist = (fun x : Pos × BgsBody => toGD (ι x.1) x.2) <$> digestD posD sampleBgsBody

theorem UnifDigest.mono {dist : ProbComp GoodDigest} {m m' : ℕ} (h : UnifDigest dist m) (hm : m' ≤ m) :
    UnifDigest dist m' := by
  obtain ⟨Pos, i1, i2, posD, ι, hι, hpos, hmP, hd⟩ := h
  exact ⟨Pos, i1, i2, posD, ι, hι, hpos, hm.trans hmP, hd⟩

/-- Non-vacuity: EXT-9's `sampleGoodDigest` (no path rejection) is the model with `Pos = Fin HT_INST`. -/
theorem unifDigest_sampleGoodDigest : UnifDigest sampleGoodDigest HT_INST := by
  refine ⟨Fin HT_INST, inferInstance, inferInstance, ($ᵗ Fin HT_INST : ProbComp (Fin HT_INST)), id,
    Function.injective_id, fun p => ?_, le_of_eq (Fintype.card_fin _).symm, ?_⟩
  · rw [probOutput_uniformSample]
  · unfold sampleGoodDigest digestD
    simp [map_bind]

section R97Iface

variable {G : Type}

/-- `Pr[P.acc = true]` in the form `Ycov` uses. -/
noncomputable def aOf {D : Type} (P : R97.Prm G D) : ℝ≥0∞ := expectedValue P.acc (fun b => if b then 1 else 0)

theorem Ycov_eq {D : Type} (P : R97.Prm G D) (covered : List D → D → Prop) (t : List D) :
    R97.Ycov P covered t = aOf P * R97.cov P covered t := by
  unfold R97.Ycov R97.cov aOf
  rw [← expectedValue_mul_const]
  refine congrArg (expectedValue P.acc) (funext fun b => ?_)
  cases b <;> simp

theorem R97ind_eq (p : Prop) : R97.ind p = VarDecomp.ind p := rfl

theorem r97_ev_eq {D : Type} (dist : ProbComp D) (n : ℕ) (g : List D → ℝ≥0∞) :
    expectedValue (R97.sampleList dist n) g = expectedValue (sampleList dist n) g :=
  VarDecomp.ev_tape_eq_of_rec dist (R97.sampleList dist) rfl (fun _ => rfl) n g

/-- **Transfer core**: any tape functional `F` of EXT-3's per-query coverage density on the `UnifDigest` model is the
same functional of RHO-B3's `covDen` with the concrete 2,899 B body law and `cov9`. -/
theorem transfer_core {Pos : Type} [Fintype Pos] [DecidableEq Pos] (posD : ProbComp Pos)
    (ι : Pos → Fin HT_INST) (hι : Function.Injective ι) (P : R97.Prm G GoodDigest)
    (hd : P.dist = (fun x : Pos × BgsBody => toGD (ι x.1) x.2) <$> digestD posD sampleBgsBody)
    (F : ℝ≥0∞ → ℝ≥0∞) (n : ℕ) :
    expectedValue (R97.sampleList P.dist n) (fun t => F (R97.cov P bgsDigestCovered t)) =
      expectedValue (sampleList (digestD posD sampleBgsBody) n) (fun t => F (covDen posD sampleBgsBody cov9 t)) := by
  rw [r97_ev_eq]
  unfold R97.cov
  simp only [R97ind_eq]
  rw [hd]
  exact VarDecomp.covered_transfer posD sampleBgsBody cov9 (fun x : Pos × BgsBody => toGD (ι x.1) x.2)
    bgsDigestCovered (bgsDigestCovered_loc ι hι) F n

variable [DecidableEq G]

/-- `MaxFormHyp` from first-moment and variance bounds on the model. -/
theorem maxFormHyp_core {Pos : Type} [Fintype Pos] [DecidableEq Pos] (posD : ProbComp Pos)
    (ι : Pos → Fin HT_INST) (hι : Function.Injective ι) (P : R97.Prm G GoodDigest)
    (hd : P.dist = (fun x : Pos × BgsBody => toGD (ι x.1) x.2) <$> digestD posD sampleBgsBody)
    {L N : ℕ} {μC V aA c : ℝ}
    (hmean : (expectedValue (sampleList (digestD posD sampleBgsBody) (L + N))
        (covDen posD sampleBgsBody cov9)).toReal ≤ μC)
    (hvar : (expectedValue (sampleList (digestD posD sampleBgsBody) (L + N))
        (fun t => covDen posD sampleBgsBody cov9 t ^ 2)).toReal -
      (expectedValue (sampleList (digestD posD sampleBgsBody) (L + N))
        (covDen posD sampleBgsBody cov9)).toReal ^ 2 ≤ V)
    (hμ0 : 0 ≤ μC) (hV : 0 < V) (haA0 : 0 < aA) (haA1 : aA ≤ 1) (hc : 0 ≤ c)
    (hacc : aOf P ≤ ENNReal.ofReal aA) :
    R97.MaxFormHyp P bgsDigestCovered L N (ENNReal.ofReal c)
      (ENNReal.ofReal ((c + aA * μC + √(aA ^ 2 * V + (c - aA * μC) ^ 2)) / 2)) := by
  unfold R97.MaxFormHyp
  simp only [Ycov_eq]
  rw [transfer_core posD ι hι P hd (fun x => max (ENNReal.ofReal c) (aOf P * x)) (L + N)]
  have ha1 : aOf P ≤ 1 := hacc.trans (ENNReal.ofReal_le_one.mpr haA1)
  have hne : expectedValue (sampleList (digestD posD sampleBgsBody) (L + N))
      (fun t => max (ENNReal.ofReal c) (aOf P * covDen posD sampleBgsBody cov9 t)) ≠ ⊤ :=
    expectedValue_ne_top_of_le _ (c := max (ENNReal.ofReal c) 1) (by simp)
      (fun t => max_le_max le_rfl (mul_le_one' ha1 (VarDecomp.covDen_le_one posD sampleBgsBody cov9 t)))
  rw [ENNReal.le_ofReal_iff_toReal_le hne
    (div_nonneg (add_nonneg (add_nonneg hc (mul_nonneg haA0.le hμ0)) (Real.sqrt_nonneg _)) (by norm_num))]
  exact maxForm_model posD hmean hvar hV haA0 haA1 hc (aOf P) hacc

/-- `Cov2Hyp` from first-moment and variance bounds on the model. -/
theorem cov2Hyp_core {Pos : Type} [Fintype Pos] [DecidableEq Pos] (posD : ProbComp Pos)
    (ι : Pos → Fin HT_INST) (hι : Function.Injective ι) (P : R97.Prm G GoodDigest)
    (hd : P.dist = (fun x : Pos × BgsBody => toGD (ι x.1) x.2) <$> digestD posD sampleBgsBody)
    {L N : ℕ} {μC V : ℝ}
    (hmean : (expectedValue (sampleList (digestD posD sampleBgsBody) (L + N))
        (covDen posD sampleBgsBody cov9)).toReal ≤ μC)
    (hvar : (expectedValue (sampleList (digestD posD sampleBgsBody) (L + N))
        (fun t => covDen posD sampleBgsBody cov9 t ^ 2)).toReal -
      (expectedValue (sampleList (digestD posD sampleBgsBody) (L + N))
        (covDen posD sampleBgsBody cov9)).toReal ^ 2 ≤ V)
    (hV : 0 ≤ V) :
    R97.Cov2Hyp P bgsDigestCovered L N (ENNReal.ofReal (V + μC ^ 2)) := by
  unfold R97.Cov2Hyp
  rw [transfer_core posD ι hι P hd (fun x => x ^ 2) (L + N)]
  have hne : expectedValue (sampleList (digestD posD sampleBgsBody) (L + N))
      (fun t => covDen posD sampleBgsBody cov9 t ^ 2) ≠ ⊤ :=
    expectedValue_ne_top_of_le _ ENNReal.one_ne_top
      (fun t => pow_le_one₀ (by simp) (VarDecomp.covDen_le_one posD sampleBgsBody cov9 t))
  rw [ENNReal.le_ofReal_iff_toReal_le hne (add_nonneg hV (sq_nonneg _))]
  exact secondMoment_model posD hmean hvar

end R97Iface

/-! ### 4. The concrete constants and the numeric max-form values -/

/-- Tier 1B per-tag constant `c = (2^57 + 33)/(33 · 2^179)` (`stepCost2899_biased`, radix-132 bias included). -/
noncomputable def c2899 : ℝ := (2 ^ 58 + 65) / (65 * 2 ^ 179)

/-- `Pr[decodeHMsgTarget accepts]`: `T_GATE · Q4² · 5352^8 · 2^51 · HT_INST / 2^256` (`T_GATE = 16,500,000`). -/
noncomputable def aAcc : ℝ :=
  964929425492638010605238127252217756779545208613735217899571200665845760 / 2 ^ 256

theorem aAcc_eq : aAcc = (covFactor2899Q : ℝ) := by
  unfold aAcc covFactor2899Q HMSG_MULT T_GATE BGS_Q4 D180.BGS_NK HT_INST
  push_cast
  norm_num

/-- Variance bound at `M_PR`, capped load (`1288240/10^6 · μ̂²`). -/
noncomputable def V_cap_pr : ℝ := (1288240 / 1000000) * ((184530145793364 : ℝ) / 2 ^ 160) ^ 2
noncomputable def mu_cap_pr : ℝ := (250937664612325 : ℝ) / 2 ^ 160
/-- The certified max-form value `B` (`0.99849709 · 2^-127`, `gtRouteB = 0`). -/
noncomputable def B_cap_pr : ℝ := 9428567721481976712396 / 2 ^ 200
/-- `m₂ = V + μ_cap²`. -/
noncomputable def M2_cap_pr : ℝ := V_cap_pr + mu_cap_pr ^ 2

noncomputable def V_e32_pr : ℝ := (974141 / 1000000) * ((184530145793364 : ℝ) / 2 ^ 160) ^ 2
noncomputable def mu_e32_pr : ℝ := (202521625693507 : ℝ) / 2 ^ 160
noncomputable def B_e32_pr : ℝ := 9391809257565182853391 / 2 ^ 200

noncomputable def V_cap_cov : ℝ := (1120477 / 1000000) * ((184530145793364 : ℝ) / 2 ^ 160) ^ 2
noncomputable def mu_cap_cov : ℝ := (227608188298172 : ℝ) / 2 ^ 160
noncomputable def B_cap_cov : ℝ := 9408775543774442768598 / 2 ^ 200
noncomputable def M2_cap_cov : ℝ := V_cap_cov + mu_cap_cov ^ 2

theorem formula_le {c aA μC V s B : ℝ} (hs0 : 0 ≤ s) (hX : aA ^ 2 * V + (c - aA * μC) ^ 2 ≤ s ^ 2)
    (hB : (c + aA * μC + s) / 2 ≤ B) : (c + aA * μC + √(aA ^ 2 * V + (c - aA * μC) ^ 2)) / 2 ≤ B := by
  have h := (Real.sqrt_le_sqrt hX).trans_eq (Real.sqrt_sq hs0)
  linarith

theorem B_cap_pr_ok : (c2899 + aAcc * mu_cap_pr + √(aAcc ^ 2 * V_cap_pr + (c2899 - aAcc * mu_cap_pr) ^ 2)) / 2 ≤
    B_cap_pr := by
  refine formula_le (s := 7258476477449203540431 / 2 ^ 200) (by positivity) ?_ ?_ <;>
    (norm_num [c2899, aAcc, mu_cap_pr, V_cap_pr, B_cap_pr])

theorem B_e32_pr_ok : (c2899 + aAcc * mu_e32_pr + √(aAcc ^ 2 * V_e32_pr + (c2899 - aAcc * mu_e32_pr) ^ 2)) / 2 ≤
    B_e32_pr := by
  refine formula_le (s := 7628574059169705639232 / 2 ^ 200) (by positivity) ?_ ?_ <;>
    (norm_num [c2899, aAcc, mu_e32_pr, V_e32_pr, B_e32_pr])

theorem B_cap_cov_ok :
    (c2899 + aAcc * mu_cap_cov + √(aAcc ^ 2 * V_cap_cov + (c2899 - aAcc * mu_cap_cov) ^ 2)) / 2 ≤ B_cap_cov := by
  refine formula_le (s := 7432649678917506555729 / 2 ^ 200) (by positivity) ?_ ?_ <;>
    (norm_num [c2899, aAcc, mu_cap_cov, V_cap_cov, B_cap_cov])

theorem aAcc_pos : 0 < aAcc := by unfold aAcc; norm_num
theorem aAcc_le_one : aAcc ≤ 1 := by unfold aAcc; norm_num
theorem c2899_nonneg : 0 ≤ c2899 := by unfold c2899; norm_num

/-! ### 5. The concrete `MaxFormHyp` / `Cov2Hyp` for `2,899 B` (EXT-10's form) -/

section Concrete

variable {G : Type} [DecidableEq G]

/-- **`MaxFormHyp` for `2,899 B`** at EXT-10's capped load `L = 2^40`, `N = 2^31 + 2^20`, `cc = c2899`,
`B = B_cap_pr` (`0.97622826 · 2^-127`), on every digest law that is uniform on `≥ M_PR` positions × body. -/
theorem maxFormHyp_2899 (P : R97.Prm G GoodDigest) (hU : UnifDigest P.dist M_PR)
    (hacc : aOf P ≤ ENNReal.ofReal aAcc) (hT : RhoB2.TKSound dig9 tkD180) :
    R97.MaxFormHyp P bgsDigestCovered (2 ^ 40) (2 ^ 35 + 2 ^ 22) (ENNReal.ofReal c2899)
      (ENNReal.ofReal B_cap_pr) := by
  obtain ⟨Pos, i1, i2, posD, ι, hι, hpos, hm, hd⟩ := hU
  have hn : 2 ^ 40 + (2 ^ 35 + 2 ^ 22) ≤ N_CAP := by unfold N_CAP; norm_num
  have h := maxFormHyp_core posD ι hι P hd (L := 2 ^ 40) (N := 2 ^ 35 + 2 ^ 22)
    (firstMoment_cap_pr posD hpos hm hn) (var_cap_pr posD hpos hm hT hn) (by positivity)
    (by positivity) aAcc_pos aAcc_le_one c2899_nonneg hacc
  unfold R97.MaxFormHyp at h ⊢
  exact le_trans h (ENNReal.ofReal_le_ofReal B_cap_pr_ok)

/-- **`Cov2Hyp` for `2,899 B`**: `m₂ = M2_cap_pr = V_cap_pr + μ_cap²`. -/
theorem cov2Hyp_2899 (P : R97.Prm G GoodDigest) (hU : UnifDigest P.dist M_PR)
    (hT : RhoB2.TKSound dig9 tkD180) :
    R97.Cov2Hyp P bgsDigestCovered (2 ^ 40) (2 ^ 35 + 2 ^ 22) (ENNReal.ofReal M2_cap_pr) := by
  obtain ⟨Pos, i1, i2, posD, ι, hι, hpos, hm, hd⟩ := hU
  have hn : 2 ^ 40 + (2 ^ 35 + 2 ^ 22) ≤ N_CAP := by unfold N_CAP; norm_num
  exact cov2Hyp_core posD ι hι P hd (firstMoment_cap_pr posD hpos hm hn) (var_cap_pr posD hpos hm hT hn)
    (by norm_num [V_cap_pr])

/-- Robustness variant (`N = 2^32`, RHO-B3's `e32`): `B = B_e32_pr` (`0.97676845 · 2^-127`). -/
theorem maxFormHyp_2899_e32 (P : R97.Prm G GoodDigest) (hU : UnifDigest P.dist M_PR)
    (hacc : aOf P ≤ ENNReal.ofReal aAcc) (hT : RhoB2.TKSound dig9 tkD180) :
    R97.MaxFormHyp P bgsDigestCovered (2 ^ 40) (2 ^ 32) (ENNReal.ofReal c2899) (ENNReal.ofReal B_e32_pr) := by
  obtain ⟨Pos, i1, i2, posD, ι, hι, hpos, hm, hd⟩ := hU
  have hn : 2 ^ 40 + 2 ^ 32 ≤ N_E32 := le_of_eq rfl
  have h := maxFormHyp_core posD ι hι P hd (L := 2 ^ 40) (N := 2 ^ 32)
    (firstMoment_e32_pr posD hpos hm hn) (var_e32_pr posD hpos hm hT hn) (by positivity)
    (by positivity) aAcc_pos aAcc_le_one c2899_nonneg hacc
  unfold R97.MaxFormHyp at h ⊢
  exact le_trans h (ENNReal.ofReal_le_ofReal B_e32_pr_ok)

/-- No-rejection variant (EXT-9's `sampleGoodDigest`, or any model with `≥ inst_cov` positions):
`B = B_cap_cov` (`0.97229263 · 2^-127`). -/
theorem maxFormHyp_2899_cov (P : R97.Prm G GoodDigest) (hU : UnifDigest P.dist INST_COV)
    (hacc : aOf P ≤ ENNReal.ofReal aAcc) (hT : RhoB2.TKSound dig9 tkD180) :
    R97.MaxFormHyp P bgsDigestCovered (2 ^ 40) (2 ^ 35 + 2 ^ 22) (ENNReal.ofReal c2899)
      (ENNReal.ofReal B_cap_cov) := by
  obtain ⟨Pos, i1, i2, posD, ι, hι, hpos, hm, hd⟩ := hU
  have hn : 2 ^ 40 + (2 ^ 35 + 2 ^ 22) ≤ N_CAP := by unfold N_CAP; norm_num
  have h := maxFormHyp_core posD ι hι P hd (L := 2 ^ 40) (N := 2 ^ 35 + 2 ^ 22)
    (firstMoment_cap_cov posD hpos hm hn) (var_cap_cov posD hpos hm hT hn) (by positivity)
    (by positivity) aAcc_pos aAcc_le_one c2899_nonneg hacc
  unfold R97.MaxFormHyp at h ⊢
  exact le_trans h (ENNReal.ofReal_le_ofReal B_cap_cov_ok)

theorem cov2Hyp_2899_cov (P : R97.Prm G GoodDigest) (hU : UnifDigest P.dist INST_COV)
    (hT : RhoB2.TKSound dig9 tkD180) :
    R97.Cov2Hyp P bgsDigestCovered (2 ^ 40) (2 ^ 35 + 2 ^ 22) (ENNReal.ofReal M2_cap_cov) := by
  obtain ⟨Pos, i1, i2, posD, ι, hι, hpos, hm, hd⟩ := hU
  have hn : 2 ^ 40 + (2 ^ 35 + 2 ^ 22) ≤ N_CAP := by unfold N_CAP; norm_num
  exact cov2Hyp_core posD ι hι P hd (firstMoment_cap_cov posD hpos hm hn) (var_cap_cov posD hpos hm hT hn)
    (by norm_num [V_cap_cov])

end Concrete

/-! ### 6. O5: the numeric closure -/

/-- AM-GM weight `θ = 2^-80` (any fixed `θ` is allowed by EXT-10's theorem). -/
noncomputable def θ2899 : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ 83)⁻¹

theorem θ2899_ne_zero : θ2899 ≠ 0 := ENNReal.inv_ne_zero.mpr (by simp)
theorem θ2899_ne_top : θ2899 ≠ ⊤ := ENNReal.inv_ne_top.mpr (by simp)

theorem ennreal_inv_two_pow (k : ℕ) : ((2 : ℝ≥0∞) ^ k)⁻¹ = ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹) := by
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

theorem ennreal_two_pow (k : ℕ) : ((2 : ℝ≥0∞) ^ k) = ENNReal.ofReal ((2 : ℝ) ^ k) := by
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

/-- **O5, generic per-query form.**  If `B + 2^-367 + 2^-80·2^-96·(1 + 2^31) + 2^80·m₂ + e ≤ 2^-127` then, for every
`Q ≥ 1`, `q ≤ 2^-96`, `Q q ≤ 2^31` and `ε ≤ e`:
`Q·B + e^-255 + θ(Qq + (Qq)²) + θ⁻¹ m₂ + ε ≤ Q / 2^127` with `θ = 2^-80`. -/
theorem O5_of_perQuery (Q : ℕ) (hQ : 1 ≤ Q) {q ε : ℝ≥0∞} (hq0 : q ≤ ((2 : ℝ≥0∞) ^ 92)⁻¹)
    (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ 35) {B M2 e : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M2) (he : 0 ≤ e)
    (hε : ε ≤ ENNReal.ofReal e)
    (hsum : B + ((2 : ℝ) ^ 367)⁻¹ + ((2 : ℝ) ^ 83)⁻¹ * ((2 : ℝ) ^ 92)⁻¹ * (1 + 2 ^ 35) + 2 ^ 83 * M2 + e ≤
      ((2 : ℝ) ^ 127)⁻¹) :
    (Q : ℝ≥0∞) * ENNReal.ofReal B + ENNReal.ofReal (Real.exp (-255)) +
        (θ2899 * ((Q : ℝ≥0∞) * q + ((Q : ℝ≥0∞) * q) ^ 2) + θ2899⁻¹ * ENNReal.ofReal M2) + ε ≤
      (Q : ℝ≥0∞) / 2 ^ 127 := by
  set x : ℝ≥0∞ := (Q : ℝ≥0∞) with hx
  have hx1 : 1 ≤ x := by rw [hx]; exact_mod_cast hQ
  have hle1 : ∀ a : ℝ≥0∞, a ≤ x * a := fun a => by
    calc a = 1 * a := (one_mul a).symm
      _ ≤ x * a := mul_le_mul' hx1 le_rfl
  set q0 : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ 92)⁻¹ with hq0def
  have hτ : ENNReal.ofReal (Real.exp (-255)) ≤ x * ((2 : ℝ≥0∞) ^ 367)⁻¹ :=
    EarlyTail.ofReal_exp_neg255_le.trans (hle1 _)
  have hxq : x * q ≤ x * q0 := mul_le_mul' le_rfl hq0
  have hsq : (x * q) ^ 2 ≤ 2 ^ 35 * (x * q0) := by
    rw [sq]; exact mul_le_mul' hQq hxq
  have hθ : θ2899 * (x * q + (x * q) ^ 2) ≤ x * (θ2899 * q0 * (1 + 2 ^ 35)) := by
    calc θ2899 * (x * q + (x * q) ^ 2) ≤ θ2899 * (x * q0 + 2 ^ 35 * (x * q0)) :=
          mul_le_mul' le_rfl (add_le_add hxq hsq)
      _ = x * (θ2899 * q0 * (1 + 2 ^ 35)) := by ring
  have hm : θ2899⁻¹ * ENNReal.ofReal M2 ≤ x * (θ2899⁻¹ * ENNReal.ofReal M2) := hle1 _
  have hεx : ε ≤ x * ENNReal.ofReal e := hε.trans (hle1 _)
  have hS : ENNReal.ofReal B + ((2 : ℝ≥0∞) ^ 367)⁻¹ + θ2899 * q0 * (1 + 2 ^ 35) +
      θ2899⁻¹ * ENNReal.ofReal M2 + ENNReal.ofReal e ≤ ((2 : ℝ≥0∞) ^ 127)⁻¹ := by
    have e1 : θ2899⁻¹ = ENNReal.ofReal ((2 : ℝ) ^ 83) := by unfold θ2899; rw [inv_inv, ennreal_two_pow]
    have e2 : (1 + 2 ^ 35 : ℝ≥0∞) = ENNReal.ofReal (1 + 2 ^ 35) := by
      rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one, ennreal_two_pow]
    rw [e1, e2, hq0def, θ2899, ennreal_inv_two_pow 367, ennreal_inv_two_pow 83, ennreal_inv_two_pow 92,
      ennreal_inv_two_pow 127,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add hB (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) he]
    exact ENNReal.ofReal_le_ofReal hsum
  calc x * ENNReal.ofReal B + ENNReal.ofReal (Real.exp (-255)) +
        (θ2899 * (x * q + (x * q) ^ 2) + θ2899⁻¹ * ENNReal.ofReal M2) + ε
      ≤ x * ENNReal.ofReal B + x * ((2 : ℝ≥0∞) ^ 367)⁻¹ +
        (x * (θ2899 * q0 * (1 + 2 ^ 35)) + x * (θ2899⁻¹ * ENNReal.ofReal M2)) + x * ENNReal.ofReal e := by
        exact add_le_add (add_le_add (add_le_add le_rfl hτ) (add_le_add hθ hm)) hεx
    _ = x * (ENNReal.ofReal B + ((2 : ℝ≥0∞) ^ 367)⁻¹ + θ2899 * q0 * (1 + 2 ^ 35) +
          θ2899⁻¹ * ENNReal.ofReal M2 + ENNReal.ofReal e) := by ring
    _ ≤ x * ((2 : ℝ≥0∞) ^ 127)⁻¹ := mul_le_mul' le_rfl hS
    _ = x / 2 ^ 127 := (div_eq_mul_inv _ _).symm

theorem inv_two_pow_367_le : ((2 : ℝ) ^ 367)⁻¹ ≤ ((2 : ℝ) ^ 200)⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- Path-rejection error budget `ε_PR = 2^-160` (§7). -/
noncomputable def epsPR : ℝ := ((2 : ℝ) ^ 149)⁻¹

/-- **O5 for Wave 9B Tier 1B (`gtRouteB = 0`)**: `ε ≤ 2·epsPR + 2^-145` (`0.998597 · 2^-127 ≤ 2^-127`). -/
theorem O5_2899_cap (Q : ℕ) (hQ : 1 ≤ Q) {q ε : ℝ≥0∞} (hq0 : q ≤ ((2 : ℝ≥0∞) ^ 92)⁻¹)
    (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ 35) (hε : ε ≤ ENNReal.ofReal (2 * epsPR + (1 / 2 : ℝ) ^ 145)) :
    (Q : ℝ≥0∞) * ENNReal.ofReal B_cap_pr + ENNReal.ofReal (Real.exp (-255)) +
        (θ2899 * ((Q : ℝ≥0∞) * q + ((Q : ℝ≥0∞) * q) ^ 2) + θ2899⁻¹ * ENNReal.ofReal M2_cap_pr) + ε ≤
      (Q : ℝ≥0∞) / 2 ^ 127 :=
  O5_of_perQuery Q hQ hq0 hQq (by unfold B_cap_pr; positivity) (by unfold M2_cap_pr V_cap_pr mu_cap_pr; positivity)
    (by unfold epsPR; positivity) hε
    (le_trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl inv_two_pow_367_le) le_rfl) le_rfl) le_rfl)
      (by unfold B_cap_pr M2_cap_pr V_cap_pr mu_cap_pr epsPR; norm_num))

/-- **O5 for `2,899 B`** (main case: `B_cap_pr`, `m₂ = M2_cap_pr`, path-rejection error `ε ≤ 2^-160`). -/
theorem O5_2899 (Q : ℕ) (hQ : 1 ≤ Q) {q ε : ℝ≥0∞} (hq0 : q ≤ ((2 : ℝ≥0∞) ^ 92)⁻¹)
    (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ 35) (hε : ε ≤ ENNReal.ofReal epsPR) :
    (Q : ℝ≥0∞) * ENNReal.ofReal B_cap_pr + ENNReal.ofReal (Real.exp (-255)) +
        (θ2899 * ((Q : ℝ≥0∞) * q + ((Q : ℝ≥0∞) * q) ^ 2) + θ2899⁻¹ * ENNReal.ofReal M2_cap_pr) + ε ≤
      (Q : ℝ≥0∞) / 2 ^ 127 :=
  O5_2899_cap Q hQ hq0 hQq (hε.trans (ENNReal.ofReal_le_ofReal (by unfold epsPR; norm_num)))

/-- O5 for the no-rejection model (`B_cap_cov`, `ε = 0`): per-query `0.97230233 · 2^-127`. -/
theorem O5_2899_cov (Q : ℕ) (hQ : 1 ≤ Q) {q : ℝ≥0∞} (hq0 : q ≤ ((2 : ℝ≥0∞) ^ 92)⁻¹)
    (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ 35) :
    (Q : ℝ≥0∞) * ENNReal.ofReal B_cap_cov + ENNReal.ofReal (Real.exp (-255)) +
        (θ2899 * ((Q : ℝ≥0∞) * q + ((Q : ℝ≥0∞) * q) ^ 2) + θ2899⁻¹ * ENNReal.ofReal M2_cap_cov) + 0 ≤
      (Q : ℝ≥0∞) / 2 ^ 127 :=
  O5_of_perQuery Q hQ hq0 hQq (e := 0) (by unfold B_cap_cov; positivity)
    (by unfold M2_cap_cov V_cap_cov mu_cap_cov; positivity) le_rfl (by simp)
    (le_trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl inv_two_pow_367_le) le_rfl) le_rfl) le_rfl)
      (by unfold B_cap_cov M2_cap_cov V_cap_cov mu_cap_cov; norm_num))

/-! ### 7. Path rejection: the surviving count, its tail, and the key average (correction 3) -/

/-- Positions under one HT leaf of layer `l` (`512^l`, top layer `512² · 1024`). -/
def prW : Fin 4 → ℕ
  | 0 => 1
  | 1 => 512
  | 2 => 262144
  | 3 => 268435456

/-- Number of HT leaves of layer `l` (`HT_INST / prW l`). -/
def prLeaves : Fin 4 → ℕ
  | 0 => 112206020608
  | 1 => 219152384
  | 2 => 428032
  | 3 => 418

/-- Per-layer failure thresholds used for the tail: fewer than `prT l` failed leaves at every layer forces
`|survivors| ≥ M_PR` (`Σ prW l · (prT l - 1) = 1,621,610,983 ≤ HT_INST − M_PR = 1,669,149,696`). -/
def prT : Fin 4 → ℕ
  | 0 => 4654054
  | 1 => 2378
  | 2 => 25
  | 3 => 8

theorem prLeaves_mul (l : Fin 4) : prLeaves l * prW l = HT_INST := by
  fin_cases l <;> rfl

theorem prW_pos (l : Fin 4) : 0 < prW l := by fin_cases l <;> decide

/-- Surviving positions: every HT leaf on the path (`p / prW l` at layer `l`) passes its counter search. -/
def survivors (F : Fin 4 → ℕ → Bool) : Finset (Fin HT_INST) :=
  Finset.univ.filter fun p => ∀ l : Fin 4, F l (p.val / prW l) = false

/-- Failed leaves of layer `l`. -/
def failCount (F : Fin 4 → ℕ → Bool) (l : Fin 4) : ℕ :=
  ((Finset.range (prLeaves l)).filter fun x => F l x = true).card

theorem card_fail_layer (F : Fin 4 → ℕ → Bool) (l : Fin 4) :
    (Finset.univ.filter fun p : Fin HT_INST => F l (p.val / prW l) = true).card ≤ prW l * failCount F l := by
  have hw := prW_pos l
  have hLW := prLeaves_mul l
  set A := Finset.univ.filter fun p : Fin HT_INST => F l (p.val / prW l) = true with hA
  have h1 : A.card ≤ prW l * (A.image fun p : Fin HT_INST => p.val / prW l).card := by
    refine Finset.card_le_mul_card_image A (prW l) fun b _ => ?_
    have hmaps : ∀ p ∈ A.filter (fun x : Fin HT_INST => x.val / prW l = b),
        (fun x : Fin HT_INST => x.val % prW l) p ∈ Finset.range (prW l) := fun p _ =>
      Finset.mem_range.mpr (Nat.mod_lt _ hw)
    have hinj : Set.InjOn (fun x : Fin HT_INST => x.val % prW l)
        (A.filter (fun x : Fin HT_INST => x.val / prW l = b) : Set (Fin HT_INST)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy
      apply Fin.ext
      rw [← Nat.div_add_mod x.val (prW l), ← Nat.div_add_mod y.val (prW l), hx.2, hy.2]
      simp only at hxy
      rw [hxy]
    have := Finset.card_le_card_of_injOn (fun x : Fin HT_INST => x.val % prW l) (by
      intro p hp; exact hmaps p hp) hinj
    simpa using this
  have h2 : (A.image fun p : Fin HT_INST => p.val / prW l) ⊆
      (Finset.range (prLeaves l)).filter fun x => F l x = true := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hp⟩
    rw [Nat.div_lt_iff_lt_mul hw, hLW]
    exact p.isLt
  exact h1.trans (Nat.mul_le_mul_left _ (Finset.card_le_card h2))

/-- **Deterministic loss structure**: `HT_INST ≤ |survivors| + Σ_l prW l · #failed leaves of layer l`. -/
theorem lost_le (F : Fin 4 → ℕ → Bool) :
    HT_INST ≤ (survivors F).card + ∑ l : Fin 4, prW l * failCount F l := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin HT_INST)))
    (fun p : Fin HT_INST => ∀ l : Fin 4, F l (p.val / prW l) = false)
  rw [Finset.card_univ, Fintype.card_fin] at hsplit
  have hsub : (Finset.univ.filter fun p : Fin HT_INST => ¬ ∀ l : Fin 4, F l (p.val / prW l) = false) ⊆
      Finset.univ.biUnion fun l : Fin 4 =>
        Finset.univ.filter fun p : Fin HT_INST => F l (p.val / prW l) = true := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, Bool.not_eq_false] at hp
    obtain ⟨l, hl⟩ := hp
    exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, by simp [hl]⟩
  have h2 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h3 : ∑ l : Fin 4, (Finset.univ.filter fun p : Fin HT_INST => F l (p.val / prW l) = true).card ≤
      ∑ l : Fin 4, prW l * failCount F l := Finset.sum_le_sum fun l _ => card_fail_layer F l
  unfold survivors
  omega

/-- **The path-rejection law (named hypothesis, scheme side).**  For every layer `l` and every `k`, the number of
failed HT leaves of layer `l` is `≥ k` with probability at most `C(prLeaves l, k) · (2^-30)^k`.  This is the union
bound over `k`-sets of leaves when each leaf's counter search fails with probability `≤ 2^-30` independently of the
other leaves (distinct `H_wots` inputs); `prTail_of_binom` shows it for a binomial count. -/
def PRTailHyp {Ω : Type} (σ : ProbComp Ω) (F : Ω → Fin 4 → ℕ → Bool) : Prop :=
  ∀ (l : Fin 4) (k : ℕ), Pr[fun ω => k ≤ failCount (F ω) l | σ] ≤
    ENNReal.ofReal (((prLeaves l).choose k : ℝ) * (((2 : ℝ) ^ htPrBits l.val)⁻¹) ^ k)

/-- Non-vacuity: a `Bin(n, p)` count with `p ≤ 2^-b` satisfies the tail. -/
theorem prTail_of_binom {b : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ ((2 : ℝ) ^ b)⁻¹) (n k : ℕ) :
    avg p n (fun j => if k ≤ j then (1 : ℝ) else 0) ≤ (n.choose k : ℝ) * (((2 : ℝ) ^ b)⁻¹) ^ k := by
  have hp1 : p ≤ 1 := hp.trans (by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num)
    exact inv_le_one_of_one_le₀ h1)
  have h := avg_tail_le_choose hp0 hp1 n k
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0 hp k) (by positivity))

private theorem pow_le_three_pow_mul_factorial : ∀ k : ℕ, (k : ℝ) ^ k ≤ (3 : ℝ) ^ k * (k.factorial : ℝ)
  | 0 => by simp
  | k + 1 => by
    have ih := pow_le_three_pow_mul_factorial k
    have hstep : ((k + 1 : ℕ) : ℝ) ^ (k + 1) ≤ (3 : ℝ) * ((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k := by
      cases k with
      | zero => norm_num
      | succ m =>
        have hm : (0 : ℝ) < (m + 1 : ℕ) := by positivity
        have h1 : ((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 + 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp
        have hexp : (1 + 1 / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) ≤ Real.exp 1 := by
          calc (1 + 1 / ((m + 1 : ℕ) : ℝ)) ^ (m + 1)
              ≤ (Real.exp (1 / ((m + 1 : ℕ) : ℝ))) ^ (m + 1) :=
                pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / ((m + 1 : ℕ) : ℝ))]) _
            _ = Real.exp (((m + 1 : ℕ) : ℝ) * (1 / ((m + 1 : ℕ) : ℝ))) := by rw [← Real.exp_nat_mul]
            _ = Real.exp 1 := by congr 1; field_simp
        have he3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
        have hrat : (((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) ≤ 3 := by
          rw [h1]; exact hexp.trans he3
        rw [div_pow, div_le_iff₀ (pow_pos hm _)] at hrat
        rw [pow_succ']
        have := mul_le_mul_of_nonneg_left hrat (show (0 : ℝ) ≤ ((m + 1 + 1 : ℕ) : ℝ) by positivity)
        linarith
    calc ((k + 1 : ℕ) : ℝ) ^ (k + 1)
        ≤ 3 * ((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k := hstep
      _ ≤ 3 * ((k + 1 : ℕ) : ℝ) * ((3 : ℝ) ^ k * (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (3 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']; ring

theorem tail_stirling {n k b E : ℕ} (hk : E ≤ k) (hk0 : 0 < k) (h : 3 * n * 2 ≤ k * 2 ^ b) :
    (n.choose k : ℝ) * (((2 : ℝ) ^ b)⁻¹) ^ k ≤ ((2 : ℝ) ^ E)⁻¹ := by
  have hc : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k n
  have hst := pow_le_three_pow_mul_factorial k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hkr : (k : ℝ) ^ k / k.factorial ≤ (3 : ℝ) ^ k := (div_le_iff₀ hf).mpr hst
  have h1 : (n.choose k : ℝ) ≤ (3 * (n : ℝ) / (k : ℝ)) ^ k := by
    rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hkpos k)]
    calc (n.choose k : ℝ) * (k : ℝ) ^ k
        ≤ ((n : ℝ) ^ k / k.factorial) * (k : ℝ) ^ k := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (n : ℝ) ^ k * ((k : ℝ) ^ k / k.factorial) := by ring
      _ ≤ (n : ℝ) ^ k * (3 : ℝ) ^ k := mul_le_mul_of_nonneg_left hkr (by positivity)
      _ = (3 : ℝ) ^ k * (n : ℝ) ^ k := mul_comm _ _
  have hratio : 3 * (n : ℝ) / (k : ℝ) * ((2 : ℝ) ^ b)⁻¹ ≤ (2 : ℝ)⁻¹ := by
    have hR : (3 * n * 2 : ℝ) ≤ (k * 2 ^ b : ℝ) := by exact_mod_cast h
    have h2b : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    rw [← div_eq_mul_inv, div_div, div_le_iff₀ (mul_pos hkpos h2b)]
    linarith
  calc (n.choose k : ℝ) * (((2 : ℝ) ^ b)⁻¹) ^ k
      ≤ (3 * (n : ℝ) / (k : ℝ)) ^ k * (((2 : ℝ) ^ b)⁻¹) ^ k := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (3 * (n : ℝ) / (k : ℝ) * ((2 : ℝ) ^ b)⁻¹) ^ k := (mul_pow _ _ _).symm
    _ ≤ ((2 : ℝ)⁻¹) ^ k := pow_le_pow_left₀ (by positivity) hratio k
    _ = ((2 : ℝ) ^ k)⁻¹ := by rw [inv_pow]
    _ ≤ ((2 : ℝ) ^ E)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hk)

theorem tail_num {n k b E : ℕ} (h : n ^ k * 2 ^ E ≤ k.factorial * 2 ^ (b * k)) :
    (n.choose k : ℝ) * (((2 : ℝ) ^ b)⁻¹) ^ k ≤ ((2 : ℝ) ^ E)⁻¹ := by
  have hc : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k n
  have hh : ((n ^ k * 2 ^ E : ℕ) : ℝ) ≤ ((k.factorial * 2 ^ (b * k) : ℕ) : ℝ) := by exact_mod_cast h
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hD : (0 : ℝ) < ((k.factorial * 2 ^ (b * k) : ℕ) : ℝ) := by positivity
  calc (n.choose k : ℝ) * (((2 : ℝ) ^ b)⁻¹) ^ k ≤ (n : ℝ) ^ k / k.factorial * (((2 : ℝ) ^ b)⁻¹) ^ k :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ((n ^ k * 2 ^ E : ℕ) : ℝ) / ((k.factorial * 2 ^ (b * k) : ℕ) : ℝ) * ((2 : ℝ) ^ E)⁻¹ := by
        push_cast
        rw [pow_mul]
        field_simp
        rw [one_div, inv_pow, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    _ ≤ 1 * ((2 : ℝ) ^ E)⁻¹ := mul_le_mul_of_nonneg_right ((div_le_one hD).mpr hh) (by positivity)
    _ = ((2 : ℝ) ^ E)⁻¹ := one_mul _

theorem tailNat2 : 428032 ^ 25 * 2 ^ 160 ≤ Nat.factorial 25 * 2 ^ (22 * 25) := by decide +kernel
theorem tailNat3 : 418 ^ 8 * 2 ^ 169 ≤ Nat.factorial 8 * 2 ^ (28 * 8) := by decide +kernel

theorem probEvent_le_sum4 {Ω : Type} (σ : ProbComp Ω) (E : Ω → Prop) (A : Fin 4 → Ω → Prop)
    (h : ∀ ω, E ω → ∃ l, A l ω) : Pr[E | σ] ≤ ∑ l : Fin 4, Pr[A l | σ] := by
  rw [probEvent_eq_ev_ind]
  simp only [probEvent_eq_ev_ind]
  rw [← expectedValue_finsetSum]
  refine expectedValue_mono σ fun ω => ?_
  by_cases hE : E ω
  · obtain ⟨l, hl⟩ := h ω hE
    have h1 : VarDecomp.ind (A l ω) = 1 := by unfold VarDecomp.ind; rw [if_pos hl]
    calc VarDecomp.ind (E ω) ≤ 1 := VarDecomp.ind_le_one _
      _ = VarDecomp.ind (A l ω) := h1.symm
      _ ≤ ∑ l' : Fin 4, VarDecomp.ind (A l' ω) :=
        Finset.single_le_sum (f := fun l' => VarDecomp.ind (A l' ω)) (fun _ _ => by simp) (Finset.mem_univ l)
  · rw [VarDecomp.ind_false hE]; simp

private theorem choose_mul_pow_le {n k : ℕ} (hk : k ≤ n) (t : ℝ) (ht : 0 < t) :
    (n.choose k : ℝ) * t ^ k ≤ (1 + t) ^ n := by
  rw [add_comm, add_pow]
  have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have hle := Finset.single_le_sum (f := fun j => t ^ j * 1 ^ (n - j) * (n.choose j : ℝ))
    (fun j _ => by positivity) hmem
  simpa [mul_comm, mul_left_comm, mul_assoc] using hle

private theorem one_add_le_exp_cubic {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 + t ≤ Real.exp (t - t ^ 2 / 2 + t ^ 3) := by
  set u : ℝ := t - t ^ 2 / 2 + t ^ 3 with hu
  have hu0 : 0 ≤ u := by rw [hu]; nlinarith [sq_nonneg t]
  have hexp := Real.sum_le_exp_of_nonneg hu0 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
    Nat.cast_one, Nat.cast_ofNat, div_one, zero_add] at hexp
  have hpoly : 1 + t ≤ 1 + u + u ^ 2 / 2 := by
    rw [hu]
    have hdiff : (1 + (t - t ^ 2 / 2 + t ^ 3) + (t - t ^ 2 / 2 + t ^ 3) ^ 2 / 2) - (1 + t) =
        t ^ 3 * ((1 - t ^ 2) / 2 + 9 * t / 8 + t ^ 3 / 2) := by ring
    have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith
    have h2 : 0 ≤ t ^ 3 * ((1 - t ^ 2) / 2 + 9 * t / 8 + t ^ 3 / 2) := by positivity
    linarith
  linarith

private theorem exp_neg_mul_log_two (E : ℕ) :
    Real.exp (-(E : ℝ) * Real.log 2) = ((2 : ℝ) ^ E)⁻¹ := by
  rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-- Binomial-theorem Chernoff tail bound (cubic log bound), used for layer 0 (`E = 150`). -/
theorem tail_binom_cubic {n k b E : ℕ} (hk0 : 0 < k) (hkn : k ≤ n)
    (harith : (n : ℝ) * ((k : ℝ) / n - ((k : ℝ) / n) ^ 2 / 2 + ((k : ℝ) / n) ^ 3) +
        (k : ℝ) * (2.7182818286 * ((n : ℝ) / ((k : ℝ) * 2 ^ b)) - 2) ≤ -(E : ℝ) * 0.6931471808) :
    (n.choose k : ℝ) * (((2 : ℝ) ^ b)⁻¹) ^ k ≤ ((2 : ℝ) ^ E)⁻¹ := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk0
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hk0 hkn)
  set t : ℝ := (k : ℝ) / n with htdef
  set x : ℝ := (n : ℝ) / ((k : ℝ) * 2 ^ b) with hxdef
  have ht0 : 0 < t := div_pos hkpos hnpos
  have ht1 : t ≤ 1 := (div_le_one hnpos).mpr (by exact_mod_cast hkn)
  have hx0 : 0 < x := by positivity
  have htx : t * x = ((2 : ℝ) ^ b)⁻¹ := by
    rw [htdef, hxdef]; field_simp
  have h1 : (n.choose k : ℝ) * (((2 : ℝ) ^ b)⁻¹) ^ k ≤ (1 + t) ^ n * x ^ k := by
    rw [← htx, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (choose_mul_pow_le hkn t ht0) (by positivity)
  have h2 : (1 + t) ^ n ≤ Real.exp ((n : ℝ) * (t - t ^ 2 / 2 + t ^ 3)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (one_add_le_exp_cubic ht0.le ht1) n
  have hlogx : Real.log x ≤ 2.7182818286 * x - 2 := by
    have he1 : Real.exp 1 * x > 0 := by positivity
    have hlog1 : Real.log (Real.exp 1 * x) = 1 + Real.log x := by
      rw [Real.log_mul (Real.exp_pos 1).ne' hx0.ne', Real.log_exp]
    have hsub := Real.log_le_sub_one_of_pos he1
    have heub := Real.exp_one_lt_d9
    nlinarith
  have h3 : x ^ k ≤ Real.exp ((k : ℝ) * (2.7182818286 * x - 2)) := by
    calc x ^ k = (Real.exp (Real.log x)) ^ k := by rw [Real.exp_log hx0]
      _ = Real.exp ((k : ℝ) * Real.log x) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp ((k : ℝ) * (2.7182818286 * x - 2)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlogx hkpos.le)
  have hln2 : -(E : ℝ) * 0.6931471808 ≤ -(E : ℝ) * Real.log 2 := by
    have h := Real.log_two_lt_d9
    nlinarith [show (0 : ℝ) ≤ (E : ℝ) by positivity]
  calc (n.choose k : ℝ) * (((2 : ℝ) ^ b)⁻¹) ^ k
      ≤ (1 + t) ^ n * x ^ k := h1
    _ ≤ Real.exp ((n : ℝ) * (t - t ^ 2 / 2 + t ^ 3)) * Real.exp ((k : ℝ) * (2.7182818286 * x - 2)) :=
        mul_le_mul h2 h3 (by positivity) (Real.exp_pos _).le
    _ = Real.exp ((n : ℝ) * (t - t ^ 2 / 2 + t ^ 3) + (k : ℝ) * (2.7182818286 * x - 2)) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(E : ℝ) * Real.log 2) := Real.exp_le_exp.mpr (harith.trans hln2)
    _ = ((2 : ℝ) ^ E)⁻¹ := exp_neg_mul_log_two E

/-- Binomial-theorem Chernoff tail bound (rate `r`), used for layer 1 (`E = 155`). -/
theorem tail_binom_rate {n k b E : ℕ} {r : ℝ} (hk0 : 0 < k) (hkn : k ≤ n) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hrate : 2.7182818286 * ((n : ℝ) / ((k : ℝ) * 2 ^ b)) * (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 * 5 / 96) ≤ 1)
    (hexp : (E : ℝ) * 0.6931471808 ≤ (k : ℝ) * r) :
    (n.choose k : ℝ) * (((2 : ℝ) ^ b)⁻¹) ^ k ≤ ((2 : ℝ) ^ E)⁻¹ := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk0
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hk0 hkn)
  set t : ℝ := (k : ℝ) / n with htdef
  set x : ℝ := (n : ℝ) / ((k : ℝ) * 2 ^ b) with hxdef
  have ht0 : 0 < t := div_pos hkpos hnpos
  have hx0 : 0 < x := by positivity
  have htx : t * x = ((2 : ℝ) ^ b)⁻¹ := by
    rw [htdef, hxdef]; field_simp
  have h1 : (n.choose k : ℝ) * (((2 : ℝ) ^ b)⁻¹) ^ k ≤ (1 + t) ^ n * x ^ k := by
    rw [← htx, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (choose_mul_pow_le hkn t ht0) (by positivity)
  have h2 : (1 + t) ^ n ≤ (Real.exp 1) ^ k := by
    calc (1 + t) ^ n ≤ (Real.exp t) ^ n := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp t]) n
      _ = Real.exp ((n : ℝ) * t) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp ((k : ℝ) * 1) := by congr 1; rw [htdef]; field_simp
      _ = (Real.exp 1) ^ k := Real.exp_nat_mul 1 k
  have hexpr : Real.exp r ≤ 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 * 5 / 96 := by
    have habs : |r| ≤ 1 := by rwa [abs_of_nonneg hr0]
    have hb := (abs_sub_le_iff.mp (Real.exp_bound habs (n := 4) (by norm_num))).1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_of_nonneg hr0] at hb
    norm_num at hb
    linarith
  have hex_le : Real.exp 1 * x ≤ Real.exp (-r) := by
    rw [Real.exp_neg, le_inv_comm₀ (by positivity) (Real.exp_pos r)]
    have heub := Real.exp_one_lt_d9
    have hm1 : Real.exp 1 * x ≤ 2.7182818286 * x := mul_le_mul_of_nonneg_right heub.le hx0.le
    have hm2 : Real.exp 1 * x * Real.exp r ≤
        2.7182818286 * x * (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 * 5 / 96) :=
      mul_le_mul hm1 hexpr (Real.exp_pos r).le (by positivity)
    have hmul : Real.exp 1 * x * Real.exp r ≤ 1 := hm2.trans hrate
    rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
    linarith
  have hln2 : -(k : ℝ) * r ≤ -(E : ℝ) * Real.log 2 := by
    have h := Real.log_two_lt_d9
    nlinarith [show (0 : ℝ) ≤ (E : ℝ) by positivity]
  calc (n.choose k : ℝ) * (((2 : ℝ) ^ b)⁻¹) ^ k
      ≤ (1 + t) ^ n * x ^ k := h1
    _ ≤ (Real.exp 1) ^ k * x ^ k := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (Real.exp 1 * x) ^ k := (mul_pow _ _ _).symm
    _ ≤ (Real.exp (-r)) ^ k := pow_le_pow_left₀ (by positivity) hex_le k
    _ = Real.exp (-(k : ℝ) * r) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-(E : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hln2
    _ = ((2 : ℝ) ^ E)⁻¹ := exp_neg_mul_log_two E

/-- **Surviving-count tail**: `Pr_key[|survivors| < M_PR] ≤ 2^-149`. -/
theorem pr_tail {Ω : Type} (σ : ProbComp Ω) (F : Ω → Fin 4 → ℕ → Bool) (h : PRTailHyp σ F) :
    Pr[fun ω => (survivors (F ω)).card < M_PR | σ] ≤ ENNReal.ofReal epsPR := by
  have hcov : ∀ ω, (survivors (F ω)).card < M_PR → ∃ l, prT l ≤ failCount (F ω) l := by
    intro ω hc
    by_contra hno
    push_neg at hno
    have hl := lost_le (F ω)
    have h0 := hno 0
    have h1 := hno 1
    have h2 := hno 2
    have h3 := hno 3
    simp only [Fin.sum_univ_four, prW, prT] at hl h0 h1 h2 h3
    have hH : HT_INST = 112206020608 := rfl
    have hM : M_PR = 110314000000 := rfl
    omega
  refine (probEvent_le_sum4 σ _ (fun l ω => prT l ≤ failCount (F ω) l) hcov).trans ?_
  refine (Finset.sum_le_sum fun l _ => h l (prT l)).trans ?_
  simp only [Fin.sum_univ_four, prT, prLeaves, htPrBits]
  have t0 : ((112206020608 : ℕ).choose 4654054 : ℝ) * (((2 : ℝ) ^ 16)⁻¹) ^ 4654054 ≤ ((2 : ℝ) ^ 150)⁻¹ :=
    tail_binom_cubic (by norm_num) (by norm_num) (by norm_num)
  have t1 : ((219152384 : ℕ).choose 2378 : ℝ) * (((2 : ℝ) ^ 18)⁻¹) ^ 2378 ≤ ((2 : ℝ) ^ 155)⁻¹ :=
    tail_binom_rate (r := (453 : ℝ) / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have t2 := tail_num tailNat2
  have t3 := tail_num tailNat3
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsum : ((2 : ℝ) ^ 150)⁻¹ + ((2 : ℝ) ^ 155)⁻¹ + ((2 : ℝ) ^ 160)⁻¹ + ((2 : ℝ) ^ 169)⁻¹ ≤ epsPR := by
    unfold epsPR; norm_num
  exact le_trans (add_le_add (add_le_add (add_le_add t0 t1) t2) t3) hsum

/-- **Key averaging**: if the per-key failure probability is `≤ β` on good keys, `≤ 1` always, and bad keys have
probability `≤ ε`, the key-averaged failure probability is `≤ β + ε`. -/
theorem keyAvg_le {Ω : Type} (σ : ProbComp Ω) (f : Ω → ℝ≥0∞) (good : Ω → Prop) {β ε : ℝ≥0∞}
    (hf1 : ∀ ω, f ω ≤ 1) (hgood : ∀ ω, good ω → f ω ≤ β) (hbad : Pr[fun ω => ¬ good ω | σ] ≤ ε) :
    expectedValue σ f ≤ β + ε := by
  have hpt : ∀ ω, f ω ≤ β + VarDecomp.ind (¬ good ω) := by
    intro ω
    by_cases hg : good ω
    · exact (hgood ω hg).trans le_self_add
    · unfold VarDecomp.ind
      rw [if_pos hg]
      exact (hf1 ω).trans le_add_self
  calc expectedValue σ f ≤ expectedValue σ (fun ω => β + VarDecomp.ind (¬ good ω)) := expectedValue_mono σ hpt
    _ = β + Pr[fun ω => ¬ good ω | σ] := by
        rw [expectedValue_add, expectedValue_const (VarDecomp.probFailure_probComp σ), probEvent_eq_ev_ind]
    _ ≤ β + ε := add_le_add le_rfl hbad

/-! ### 8. The `2,899 B` detached-game bound (EXT-10's theorem with every EXT-12 hypothesis discharged) -/

section Final

variable {G Msg : Type} [DecidableEq G] [DecidableEq Msg]

theorem bgsDigestCovered_mono' : ∀ (l1 l2 : List GoodDigest) (g : GoodDigest),
    (∀ y ∈ l1, y ∈ l2) → bgsDigestCovered l1 g → bgsDigestCovered l2 g :=
  fun _ _ _ hsub hc => bgsDigestCovered_mono hsub hc

theorem q_ne_top {q : ℝ≥0∞} (hq0 : q ≤ ((2 : ℝ≥0∞) ^ 92)⁻¹) : q ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.inv_ne_top.mpr (by simp)) hq0

/-- **Fixed key, `2,899 B`**: for a digest law uniform on `≥ M_PR` positions × body,
`Pr[detBad | detGame P adv Q 2^40] ≤ Q / 2^127`.  Remaining hypotheses: `hacc`, `hoth`, `hFM` (EXT-10 / O2),
`hT` (RHO-B1 tables). -/
theorem ideal_secure_2899_fixedKey (P : R97.Prm G GoodDigest) (adv : R97.Adv G Msg GoodDigest) (Q : ℕ)
    (hQ : 1 ≤ Q) {q : ℝ≥0∞} (hq0 : q ≤ ((2 : ℝ≥0∞) ^ 92)⁻¹) (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ 35)
    (hU : UnifDigest P.dist M_PR) (hacc : aOf P ≤ ENNReal.ofReal aAcc)
    (hoth : expectedValue P.oth (fun b => R97.ind (b = true)) ≤ ENNReal.ofReal c2899)
    (hFM : R97.DetFMHyp P adv Q (2 ^ 40) q) (hT : RhoB2.TKSound dig9 tkD180) :
    Pr[R97.detBad bgsDigestCovered | R97.detGame P adv Q (2 ^ 40)] ≤ (Q : ℝ≥0∞) / 2 ^ 127 := by
  have h := R97.ideal_secure_maxform_r97_avg P bgsDigestCovered bgsDigestCovered_mono' adv Q (2 ^ 40) hoth
    (maxFormHyp_2899 P hU hacc hT) hFM (q_ne_top hq0) hQq (cov2Hyp_2899 P hU hT) θ2899 θ2899_ne_zero θ2899_ne_top
  refine h.trans ?_
  have h5 := O5_2899 Q hQ hq0 hQq (ε := 0) (by simp)
  rwa [add_zero] at h5

/-- **Key-averaged `2,899 B` bound (correction 3 closed modulo `PRTailHyp`)**: the key/oracle `ω ← σ` determines
the failed HT leaves `F ω` and hence the surviving set `survivors (F ω)`; the signer's digest law is uniform on it
(`hdist`).  Then `E_ω[Pr[detBad | detGame (P ω) (adv ω) Q 2^40]] ≤ Q / 2^127`. -/
theorem ideal_secure_2899_keyavg {Ω : Type} (σ : ProbComp Ω) (F : Ω → Fin 4 → ℕ → Bool) (hPR : PRTailHyp σ F)
    (P : Ω → R97.Prm G GoodDigest) (adv : Ω → R97.Adv G Msg GoodDigest) (Q : ℕ) (hQ : 1 ≤ Q) {q : ℝ≥0∞}
    (hq0 : q ≤ ((2 : ℝ≥0∞) ^ 92)⁻¹) (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ 35)
    (hdist : ∀ ω, UnifDigest (P ω).dist (survivors (F ω)).card)
    (hacc : ∀ ω, aOf (P ω) ≤ ENNReal.ofReal aAcc)
    (hoth : ∀ ω, expectedValue (P ω).oth (fun b => R97.ind (b = true)) ≤ ENNReal.ofReal c2899)
    (hFM : ∀ ω, R97.DetFMHyp (P ω) (adv ω) Q (2 ^ 40) q) (hT : RhoB2.TKSound dig9 tkD180) :
    expectedValue σ (fun ω => Pr[R97.detBad bgsDigestCovered | R97.detGame (P ω) (adv ω) Q (2 ^ 40)]) ≤
      (Q : ℝ≥0∞) / 2 ^ 127 := by
  set β : ℝ≥0∞ := (Q : ℝ≥0∞) * ENNReal.ofReal B_cap_pr + ENNReal.ofReal (Real.exp (-255)) +
    (θ2899 * ((Q : ℝ≥0∞) * q + ((Q : ℝ≥0∞) * q) ^ 2) + θ2899⁻¹ * ENNReal.ofReal M2_cap_pr) with hβ
  have hgood : ∀ ω, M_PR ≤ (survivors (F ω)).card →
      Pr[R97.detBad bgsDigestCovered | R97.detGame (P ω) (adv ω) Q (2 ^ 40)] ≤ β := by
    intro ω hω
    have hU := (hdist ω).mono hω
    exact R97.ideal_secure_maxform_r97_avg (P ω) bgsDigestCovered bgsDigestCovered_mono' (adv ω) Q (2 ^ 40)
      (hoth ω) (maxFormHyp_2899 (P ω) hU (hacc ω) hT) (hFM ω) (q_ne_top hq0) hQq (cov2Hyp_2899 (P ω) hU hT)
      θ2899 θ2899_ne_zero θ2899_ne_top
  have hbad : Pr[fun ω => ¬ M_PR ≤ (survivors (F ω)).card | σ] ≤ ENNReal.ofReal epsPR := by
    simp only [not_le]
    exact pr_tail σ F hPR
  refine (keyAvg_le σ _ (fun ω => M_PR ≤ (survivors (F ω)).card) (fun _ => probEvent_le_one) hgood hbad).trans ?_
  exact O5_2899 Q hQ hq0 hQq le_rfl

end Final


/-! ### Unconditional `hB2` wrappers (for RHO-B1 `hB2_2899` via `keptEquiv9`) -/
section HB2

abbrev HB2Hyp : Prop :=
  ∀ q, 1 ≤ q → q ≤ 104 →
    pairCoverR sampleBgsBody cov9 q ≤ (pairNum tkD180 q : ℝ) / pairDen tkD180 q

theorem var_cap_pr_hB2 {Pos : Type} [Fintype Pos] [DecidableEq Pos] (posD : ProbComp Pos)
    (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹) (hN : M_PR ≤ Fintype.card Pos)
    (hB2 : HB2Hyp) {n : ℕ} (hn : n ≤ N_CAP) :
    (expectedValue (sampleList (digestD posD sampleBgsBody) n)
        (fun t => covDen posD sampleBgsBody cov9 t ^ 2)).toReal -
      (expectedValue (sampleList (digestD posD sampleBgsBody) n) (covDen posD sampleBgsBody cov9)).toReal ^ 2 ≤
      V_cap_pr :=
  (VarDecomp.var_covDen_le posD sampleBgsBody cov9 hpos (le_trans (by unfold M_PR; norm_num) hN) cov9_mono n).trans
    (rho_cap_pr (pairCoverR sampleBgsBody cov9) (VarDecomp.pairCoverR_zero sampleBgsBody cov9_nil)
      (VarDecomp.pairCoverR_le_one sampleBgsBody) (VarDecomp.pairCoverR_mono sampleBgsBody cov9_mono)
      hB2 hN hn)

theorem maxFormHyp_2899_hB2 {G : Type} [DecidableEq G] (P : R97.Prm G GoodDigest)
    (hU : UnifDigest P.dist M_PR) (hacc : aOf P ≤ ENNReal.ofReal aAcc) (hB2 : HB2Hyp) :
    R97.MaxFormHyp P bgsDigestCovered (2 ^ 40) (2 ^ 35 + 2 ^ 22) (ENNReal.ofReal c2899)
      (ENNReal.ofReal B_cap_pr) := by
  obtain ⟨Pos, i1, i2, posD, ι, hι, hpos, hm, hd⟩ := hU
  have hn : 2 ^ 40 + (2 ^ 35 + 2 ^ 22) ≤ N_CAP := by unfold N_CAP; norm_num
  have h := maxFormHyp_core posD ι hι P hd (L := 2 ^ 40) (N := 2 ^ 35 + 2 ^ 22)
    (firstMoment_cap_pr posD hpos hm hn) (var_cap_pr_hB2 posD hpos hm hB2 hn) (by norm_num)
    (by norm_num [V_cap_pr]) aAcc_pos aAcc_le_one c2899_nonneg hacc
  unfold R97.MaxFormHyp at h ⊢
  exact le_trans h (ENNReal.ofReal_le_ofReal B_cap_pr_ok)

theorem cov2Hyp_2899_hB2 {G : Type} [DecidableEq G] (P : R97.Prm G GoodDigest)
    (hU : UnifDigest P.dist M_PR) (hB2 : HB2Hyp) :
    R97.Cov2Hyp P bgsDigestCovered (2 ^ 40) (2 ^ 35 + 2 ^ 22) (ENNReal.ofReal M2_cap_pr) := by
  obtain ⟨Pos, i1, i2, posD, ι, hι, hpos, hm, hd⟩ := hU
  have hn : 2 ^ 40 + (2 ^ 35 + 2 ^ 22) ≤ N_CAP := by unfold N_CAP; norm_num
  exact cov2Hyp_core posD ι hι P hd (firstMoment_cap_pr posD hpos hm hn) (var_cap_pr_hB2 posD hpos hm hB2 hn)
    (by norm_num [V_cap_pr])

end HB2

end ShrincsGolfCandidate.Bgs4.Ext2899.Ext12

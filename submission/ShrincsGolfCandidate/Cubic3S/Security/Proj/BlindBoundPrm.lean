import ShrincsGolfCandidate.Cubic3S.Security.Proj.EarlyTailBridge
import ShrincsGolfCandidate.Lib.MaxFormProbComp
import ShrincsGolfCandidate.Cubic3S.Security.SiteMass
import ShrincsGolfCandidate.Cubic3S.Security.CoverGT

/-!
# EXT-15A · The concrete `S = 2,899 B` instance of EXT-10's `R97.Prm` (`BlindBoundPrm2899.lean`)

EXT-10's abstract `H_msg` game (`R97.Prm G D`, `R97.run`, `R97.detGame`) is instantiated here with the
2,899 B objects. Every field is concrete:

| field | value | bridge to the scheme |
|---|---|---|
| `G` | `G97 = ZMod 2^97` | `rEquiv : G97 ≃ RVal` (`RVal = BitVec 97`), `toR_lineG`: `line` is `rAt` |
| `line r i` | `r + i` | `toR (lineG r i) = rAt (toR r) i`; also `r + i • 1` (EXT-2's `off 1` form) |
| `T` | `M_FTS = 2^27` | the trial cap of `signTryLoop` |
| `r0Dist` | `$ᵗ G97` (uniform) | `r0_scheme_law`: equals `ofR ∘ rOfAns` of a uniform 256-bit `PRF_msg` answer |
| `acc` | `(decodeHMsg a).isSome`, `a ← $ᵗ BitVec 256` | `Pr[acc] = |HMsgOut| · HMSG_MULT / 2^256` |
| `dist` | `$ᵗ HMsgOut` (uniform) | `hmsg_decode_law`: `acc` then `dist` **is** `decodeHMsg` of a uniform answer |
| `oth` | `othCoin`, `Pr[true] = c_2899` exactly | `perTag_le_oth`: every non-`H_msg` tag row `+ 2⁻¹⁸²` is `≤ E[oth]` |
| `covered` | `cov2899 = Circuit.bgsDigestCovered` (EXT-8) | `cov2899_mono`; `cov2899_samePos` |

and `Ycov P2899 covered C` is exactly the coverage density `Pr[decodeHMsg a = some gd ∧ covered C gd]` of a
uniform 256-bit answer (EXT-9's `coverageDensity` shape, `Ycov_P2899`), while `cov P2899 covered t` is
`Pr[covered t | uniform HMsgOut]` (EXT-9's `Pr[bgsDigestCovered | sampleHMsgOut]`, `cov_P2899`).

The per-other-query charge is EXT-8's `c_2899 = (2^58 + 67)/(67·2^179) = 2/M_c + 2⁻¹⁷⁹` (`c2899`), and
`stepCostCubic3S_biased` is re-exported as `perTag_le_c2899` / `perTag_le_oth` for all nine `Kernel.Tag`
rows (`allTags`). `c2899_le` shows `c_2899 ≤ 2⁻¹²⁷`, so the per-query budget fits.

Nothing here assumes anything about EXT-13/14/15B.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Proj.BB

open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolf ShrincsGolfCandidate.Cubic3S ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Lib.Kernel (fr fr_le_fr fr_ne_top Tag tagCost allTags mem_allTags)
open ShrincsGolfCandidate.Cubic3S.Security.SiteMass (cNum cDen widthsCubic3S stepCostCubic3S_biased card_decodeHMsg_preimage)
open ShrincsGolfCandidate.Cubic3S.Security.HitMult4
open ShrincsGolfCandidate.Lib.BudgetsInfra (card_bitVec_any)
open ShrincsGolfCandidate.Lib.R97
  (Prm Adv ind ind_of ind_of_not Ycov cov MaxFormHyp DetFMHyp Cov2Hyp detBad detGame
   probEvent_eq_ev_ind probEvent_bind_eq_ev' ev_congr_S ev_const)
open scoped ENNReal

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

/-! ### 1. The randomizer group `G97 = ZMod 2^97` and the scheme's `RVal = BitVec 97` -/

/-- The 97-bit randomizer group of the R97 model. -/
abbrev G97 : Type := ZMod (2 ^ 97)

instance neZero_two_pow_97 : NeZero (2 ^ 97 : ℕ) := ⟨by norm_num⟩

/-- `G97 → RVal`. -/
def toR (z : G97) : RVal := BitVec.ofNat 97 z.val

/-- `RVal → G97`. -/
def ofR (r : RVal) : G97 := (r.toNat : G97)

theorem toR_toNat (z : G97) : (toR z).toNat = z.val := by
  unfold toR
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (ZMod.val_lt z)

theorem ofR_val (r : RVal) : (ofR r).val = r.toNat := by
  unfold ofR
  rw [ZMod.val_natCast]
  exact Nat.mod_eq_of_lt r.isLt

theorem toR_ofR (r : RVal) : toR (ofR r) = r :=
  BitVec.eq_of_toNat_eq (by rw [toR_toNat, ofR_val])

theorem ofR_toR (z : G97) : ofR (toR z) = z :=
  ZMod.val_injective _ (by rw [ofR_val, toR_toNat])

/-- The randomizer bijection used by the projection (`BlindBound2899Core.toR97Adv`). -/
def rEquiv : G97 ≃ RVal := ⟨toR, ofR, ofR_toR, toR_ofR⟩

/-- The honest search line `R₀ + i` on `G97`. -/
def lineG (r : G97) (i : ℕ) : G97 := r + (i : G97)

/-- **Line bridge.** `line` is the scheme's `rAt` through `toR`. -/
theorem toR_lineG (r : G97) (i : ℕ) : toR (lineG r i) = rAt (toR r) i := by
  apply BitVec.eq_of_toNat_eq
  rw [toR_toNat, lineG, ZMod.val_add, ZMod.val_natCast, rAt, BitVec.toNat_add, toR_toNat,
    BitVec.toNat_ofNat]

theorem ofR_rAt (r : RVal) (i : ℕ) : ofR (rAt r i) = lineG (ofR r) i := by
  rw [← toR_ofR r, ← toR_lineG, ofR_toR, toR_ofR]

/-- EXT-2's `off d` form of the line with `d = 1`. -/
theorem lineG_eq_add_nsmul (r : G97) (i : ℕ) : lineG r i = r + i • (1 : G97) := by
  simp [lineG, nsmul_eq_mul]

/-- Uniform `R₀`. -/
noncomputable def r0Dist : ProbComp G97 := $ᵗ G97

theorem probOutput_r0Dist (z : G97) : Pr[= z | r0Dist] = ((2 ^ 97 : ℕ) : ℝ≥0∞)⁻¹ := by
  unfold r0Dist
  rw [probOutput_uniformSample, ZMod.card]

theorem probFailure_r0Dist : Pr[⊥ | r0Dist] = 0 := probFailure_uniformSample _

theorem card_G97 : Fintype.card G97 = 2 ^ 97 := ZMod.card _

/-- Counting: `#{n < 2^256 | n % 2^97 = c} = 2^159` for `c < 2^97`. -/
theorem card_low97 (c : ℕ) (hc : c < 2 ^ 97) :
    ((Finset.range (2 ^ 256)).filter (fun n => n % 2 ^ 97 = c ∧ True)).card = 2 ^ 159 := by
  rw [show (2 : ℕ) ^ 256 = 2 ^ 97 * 2 ^ 159 by norm_num,
    card_range_mul_filter (2 ^ 97) (fun x => x = c) (fun _ => True),
    card_true, Finset.filter_eq', if_pos (Finset.mem_range.mpr hc),
    Finset.card_singleton, one_mul]

/-- **`R₀` bridge.** `ofR ∘ rOfAns` of a uniform 256-bit `PRF_msg` answer is uniform on `G97`. -/
theorem probOutput_r0_scheme (z : G97) :
    Pr[= z | (fun a : BitVec 256 => ofR (rOfAns a)) <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      ((2 ^ 97 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [probOutput_map]
  have hpred : (fun a : BitVec 256 => ofR (rOfAns a) = z) =
      (fun a : BitVec 256 => a.toNat % 2 ^ 97 = z.val ∧ True) := by
    funext a
    apply propext
    have hr : (rOfAns a).toNat = a.toNat % 2 ^ 97 := by
      unfold rOfAns
      rw [toNat_extract, pow_zero, Nat.div_one]
    constructor
    · intro h
      refine ⟨?_, trivial⟩
      rw [← hr, ← ofR_val, h]
    · rintro ⟨h, -⟩
      apply ZMod.val_injective
      rw [ofR_val, hr, h]
  rw [hpred, probEvent_uniform_toNat 256 (fun n => n % 2 ^ 97 = z.val ∧ True),
    card_low97 z.val (ZMod.val_lt z)]
  unfold fr
  rw [show ((2 ^ 256 : ℕ) : ℝ≥0∞) = ((2 ^ 97 : ℕ) : ℝ≥0∞) * ((2 ^ 159 : ℕ) : ℝ≥0∞) by push_cast; ring]
  rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp)), mul_assoc,
    ENNReal.inv_mul_cancel (by positivity) (by simp), mul_one]

/-- The law form of the `R₀` bridge. -/
theorem r0_scheme_law :
    𝒮[(fun a : BitVec 256 => ofR (rOfAns a)) <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = 𝒮[r0Dist] :=
  evalSPMF_ext fun z => by rw [probOutput_r0_scheme, probOutput_r0Dist]

/-! ### 2. The `H_msg` answer law: `acc` then `dist` is `decodeHMsg` of a uniform answer -/

/-- Acceptance bit of a uniform 256-bit `H_msg` answer. -/
noncomputable def accHMsg : ProbComp Bool :=
  (fun a : BitVec 256 => (decodeHMsg a).isSome) <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))

instance nonempty_hmsgOut : Nonempty HMsgOut :=
  ⟨⟨⟨0, by decide⟩, 0, fun _ => ⟨0, by decide⟩, ⟨0, by decide⟩⟩⟩

noncomputable instance sampleable_goodDigest : SampleableType HMsgOut :=
  SampleableType.ofFintype HMsgOut

/-- Uniform accepted digest (same point masses as EXT-9's `Occ2899.sampleHMsgOut`). -/
noncomputable def distGD : ProbComp HMsgOut := $ᵗ HMsgOut

/-- `|HMsgOut|` as a natural number. -/
def cardGD : ℕ := HT_INST * 2 ^ PATH_BITS * N_MID ^ R_MID * N_TERM

/-- Constant `H_msg` fiber cardinality `T_GATE * Q2_HMSG * Q3_HMSG`. -/
def HMSG_MULT : ℕ := T_GATE * Q2_HMSG * Q3_HMSG

theorem card_GD : Fintype.card HMsgOut = cardGD := by
  rw [Fintype.card_congr hmsgOutEquiv]
  simp only [cardGD, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_bitVec]
  ring

theorem cardGD_pos : 0 < cardGD := by
  unfold cardGD HT_INST PATH_BITS N_MID R_MID N_TERM; norm_num

theorem card_decodeHMsg_fiber (gd : HMsgOut) :
    (Finset.univ.filter (fun a : BitVec 256 => decodeHMsg a = some gd)).card = HMSG_MULT := by
  rw [← Fintype.card_subtype]
  exact card_decodeHMsg_preimage gd

theorem card_decodeHMsg_some_eq_mult :
    (Finset.univ.filter (fun a : BitVec 256 => (decodeHMsg a).isSome = true)).card = cardGD * HMSG_MULT := by
  have h1 : (Finset.univ.filter (fun a : BitVec 256 => (decodeHMsg a).isSome = true)).card =
      Fintype.card {a : BitVec 256 // (decodeHMsg a).isSome} := by
    rw [Fintype.card_subtype]
  rw [h1, card_decodeHMsg_some]
  unfold cardGD HMSG_MULT; ring

theorem probOutput_distGD (gd : HMsgOut) : Pr[= gd | distGD] = (cardGD : ℝ≥0∞)⁻¹ := by
  unfold distGD
  rw [probOutput_uniformSample, card_GD]

theorem probFailure_distGD : Pr[⊥ | distGD] = 0 := probFailure_uniformSample _

/-- A uniform answer decodes to `o` with probability `#{a | decodeHMsg a = o} / 2^256`. -/
theorem probOutput_decode (o : Option HMsgOut) :
    Pr[= o | decodeHMsg <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      ((Finset.univ.filter (fun a : BitVec 256 => decodeHMsg a = o)).card : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) := by
  rw [probOutput_map, probEvent_uniformSample, card_bitVec_any]

theorem probOutput_accHMsg_true :
    Pr[= true | accHMsg] = ((cardGD * HMSG_MULT : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) := by
  unfold accHMsg
  rw [probOutput_map]
  have hpred : (fun a : BitVec 256 => (decodeHMsg a).isSome = true) =
      (fun a : BitVec 256 => (decodeHMsg a).isSome = true) := rfl
  rw [probEvent_uniformSample, card_bitVec_any, card_decodeHMsg_some_eq_mult]

theorem probOutput_accHMsg_false :
    Pr[= false | accHMsg] = Pr[= none | decodeHMsg <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  unfold accHMsg
  rw [probOutput_map, probOutput_map]
  congr 1
  funext a
  cases decodeHMsg a <;> simp

/-- The decoded content of one fresh `H_msg` answer in a `Prm`: rejected, or accepted with a `dist` digest. -/
noncomputable def hmsgAns {G D : Type} (P : Prm G D) : ProbComp (Option D) :=
  P.acc >>= fun b => if b then some <$> P.dist else pure none

theorem probOutput_hmsgAns_none {G D : Type} (P : Prm G D) :
    Pr[= none | hmsgAns P] = Pr[= false | P.acc] := by
  unfold hmsgAns
  rw [probOutput_bind_eq_tsum, tsum_fintype]
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, ↓reduceIte, Bool.false_eq_true]
  rw [probOutput_map]
  simp

theorem probOutput_hmsgAns_some {G D : Type} (P : Prm G D) (g : D) :
    Pr[= some g | hmsgAns P] = Pr[= true | P.acc] * Pr[= g | P.dist] := by
  classical
  unfold hmsgAns
  rw [probOutput_bind_eq_tsum, tsum_fintype]
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, ↓reduceIte, Bool.false_eq_true]
  rw [probOutput_map_injective P.dist (Option.some_injective D) g, probOutput_pure,
    if_neg (Option.some_ne_none g), mul_zero, add_zero]

theorem ennreal_cancel (a M d : ℝ≥0∞) (ha0 : a ≠ 0) (hat : a ≠ ⊤) : a * M / d * a⁻¹ = M / d := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm a M, mul_assoc, mul_assoc, mul_comm d⁻¹ a⁻¹, ← mul_assoc a,
    ENNReal.mul_inv_cancel ha0 hat, one_mul]

/-! ### 3. The concrete parameters -/

instance neZero_cDen : NeZero cDen := ⟨by unfold cDen; positivity⟩

/-- EXT-8's per-query cap `c_2899 = (2^58 + 67)/(67·2^179) = 2/M_c + 2⁻¹⁷⁹`. -/
noncomputable def c2899 : ℝ≥0∞ := fr cNum cDen

/-- The `other`-query coin: `true` with probability exactly `c_2899`. -/
noncomputable def othCoin : ProbComp Bool :=
  (fun x : Fin cDen => decide (x.val < cNum)) <$> ($ᵗ Fin cDen)

/-- **The `S = 2,899 B` parameters of EXT-10's `R97` model.** -/
noncomputable def P2899 : Prm G97 HMsgOut where
  line := lineG
  T := M_FTS
  r0Dist := r0Dist
  acc := accHMsg
  dist := distGD
  oth := othCoin

/-- The same parameters with another acceptance law and digest law (path-rejection-aware variants). -/
noncomputable def prm2899 (acc : ProbComp Bool) (dist : ProbComp HMsgOut) : Prm G97 HMsgOut :=
  { P2899 with acc := acc, dist := dist }

theorem prm2899_self : prm2899 accHMsg distGD = P2899 := rfl

theorem P2899_line (r : G97) (i : ℕ) : P2899.line r i = r + (i : G97) := rfl
theorem P2899_T : P2899.T = M_FTS := rfl
theorem P2899_r0Dist : P2899.r0Dist = $ᵗ G97 := rfl

/-- **`H_msg` law.** In `P2899`, an acceptance bit followed by a uniform digest is exactly the decoded
    content of a uniform 256-bit `H_msg` answer. -/
theorem hmsg_decode_law :
    𝒮[decodeHMsg <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = 𝒮[hmsgAns P2899] := by
  apply evalSPMF_ext
  intro o
  cases o with
  | none =>
    rw [probOutput_hmsgAns_none]
    exact probOutput_accHMsg_false.symm
  | some gd =>
    rw [probOutput_hmsgAns_some, probOutput_decode, card_decodeHMsg_fiber]
    change _ = Pr[= true | accHMsg] * Pr[= gd | distGD]
    rw [probOutput_accHMsg_true, probOutput_distGD, Nat.cast_mul]
    exact (ennreal_cancel _ _ _ (by exact_mod_cast cardGD_pos.ne') (ENNReal.natCast_ne_top _)).symm

theorem probOutput_P2899_acc : Pr[= true | P2899.acc] = ((cardGD * HMSG_MULT : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) :=
  probOutput_accHMsg_true

/-! ### 4. `Ycov` and `cov` of the concrete instance -/

theorem ev_bool {f : Bool → ℝ≥0∞} (mx : ProbComp Bool) :
    expectedValue mx f = Pr[= false | mx] * f false + Pr[= true | mx] * f true := by
  rw [expectedValue_def, tsum_fintype]
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton]
  ring

/-- `Ycov = Pr[acc] · cov` for every `Prm`. -/
theorem Ycov_eq_mul_cov {G D : Type} (P : Prm G D) (covered : List D → D → Prop) (C : List D) :
    Ycov P covered C = Pr[= true | P.acc] * cov P covered C := by
  unfold Ycov cov
  rw [ev_bool]
  simp

/-- `cov` of `P2899`: the probability that a uniform `HMsgOut` is covered. -/
theorem cov_P2899 (covered : List HMsgOut → HMsgOut → Prop) (t : List HMsgOut) :
    cov P2899 covered t = Pr[covered t | ($ᵗ HMsgOut : ProbComp HMsgOut)] := by
  unfold cov
  rw [probEvent_eq_ev_ind]
  rfl

/-- **Coverage-density identification.** `Ycov` of `P2899` is the probability that a uniform 256-bit
    `H_msg` answer decodes to a covered digest (EXT-9's `coverageDensity`, with `covered` free). -/
theorem Ycov_P2899 (covered : List HMsgOut → HMsgOut → Prop) (C : List HMsgOut) :
    Ycov P2899 covered C =
      Pr[(fun a : BitVec 256 => match decodeHMsg a with | none => False | some gd => covered C gd) |
        ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  classical
  let q : Option HMsgOut → Prop := fun o => match o with | none => False | some gd => covered C gd
  have h1 : Pr[(fun a : BitVec 256 => match decodeHMsg a with | none => False | some gd => covered C gd) |
        ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      Pr[q | decodeHMsg <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
    rw [probEvent_map]; rfl
  rw [h1, probEvent_eq_ev_ind, ev_congr_S hmsg_decode_law, ← probEvent_eq_ev_ind]
  unfold hmsgAns Ycov
  rw [probEvent_bind_eq_ev']
  congr 1
  funext b
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [probEvent_pure]
    simp [q]
  | true =>
    simp only [↓reduceIte]
    rw [probEvent_map, probEvent_eq_ev_ind]
    rfl

/-! ### 5. The other-query coin and the per-tag rows -/

theorem cNum_le_cDen : cNum ≤ cDen := by unfold cNum cDen; norm_num

theorem probOutput_othCoin : Pr[= true | othCoin] = c2899 := by
  unfold othCoin c2899 fr
  rw [probOutput_map]
  have hpred : (fun x : Fin cDen => decide (x.val < cNum) = true) = (fun x : Fin cDen => x.val < cNum) := by
    funext x; simp
  rw [hpred, probEvent_uniformSample, Fin.card_filter_val_lt, Fintype.card_fin, min_eq_right cNum_le_cDen]

/-- The mean of the `other` coin is exactly `c_2899`. -/
theorem ev_othCoin : expectedValue othCoin (fun b => ind (b = true)) = c2899 := by
  rw [← probEvent_eq_ev_ind, probEvent_eq_eq_probOutput, probOutput_othCoin]

/-- EXT-10's `hoth` for `P2899`. -/
theorem hoth2899 : expectedValue P2899.oth (fun b => ind (b = true)) ≤ c2899 :=
  le_of_eq ev_othCoin

/-- **Per-tag rows** (EXT-8's `stepCostCubic3S_biased`): every non-`H_msg` tag costs at most `c_2899`
    including the `2⁻¹⁸²` FRAC bias slack. -/
theorem perTag_le_c2899 (t : Tag) : tagCost widthsCubic3S t + fr 1 (2 ^ 182) ≤ c2899 :=
  stepCostCubic3S_biased t

/-- The same rows against the R97 `other`-step charge of `P2899`. -/
theorem perTag_le_oth (t : Tag) :
    tagCost widthsCubic3S t + fr 1 (2 ^ 182) ≤ expectedValue P2899.oth (fun b => ind (b = true)) := by
  change _ ≤ expectedValue othCoin _
  rw [ev_othCoin]; exact perTag_le_c2899 t

/-- All nine rows (`chainFrac, chainSeed, chainStep2, bgsLeaf, merkle, bgsTree, topRoot, hWots, prf`). -/
theorem allTags_le_c2899 : ∀ t ∈ allTags, tagCost widthsCubic3S t + fr 1 (2 ^ 182) ≤ c2899 :=
  fun t _ => perTag_le_c2899 t

theorem allTags_complete (t : Tag) : t ∈ allTags := mem_allTags t

theorem c2899_ne_top : c2899 ≠ ⊤ := fr_ne_top _ (NeZero.ne cDen)

theorem c2899_ne_zero : c2899 ≠ 0 := by
  unfold c2899 fr
  exact ENNReal.div_ne_zero.mpr ⟨by unfold cNum; simp, ENNReal.natCast_ne_top _⟩

/-- `c_2899 ≤ 2⁻¹²⁷`: the per-query cap fits the per-query target. -/
theorem c2899_le : c2899 ≤ ((2 : ℝ≥0∞) ^ 127)⁻¹ := by
  have h : fr cNum cDen ≤ fr 1 (2 ^ 127) :=
    fr_le_fr (NeZero.ne cDen) (by positivity) (by unfold cNum cDen; norm_num)
  refine h.trans (le_of_eq ?_)
  unfold fr
  rw [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, one_div]

/-! ### 6. The coverage predicate -/

/-- True `3S-L3-W512` covering relation (`CoverGT.ftsDigestCoveredGT`). -/
def cov2899 : List HMsgOut → HMsgOut → Prop := CoverGT.ftsDigestCoveredGT

/-- Monotonicity of `cov2899`. -/
theorem cov2899_mono :
    ∀ (l1 l2 : List HMsgOut) (g : HMsgOut), (∀ y ∈ l1, y ∈ l2) → cov2899 l1 g → cov2899 l2 g :=
  fun _ _ _ hsub hc => CoverGT.ftsDigestCoveredGT_mono hsub hc

/-- A covered digest shares its position with some covering digest. -/
theorem cov2899_samePos {l : List HMsgOut} {gd : HMsgOut} (h : cov2899 l gd) :
    ∃ sd ∈ l, sd.pos = gd.pos := by
  obtain ⟨⟨⟨sd, hsd, hpos, -⟩, -⟩, -⟩ := h
  exact ⟨sd, hsd, hpos⟩

/-! ### 7. Loads and the early-hit rate -/

/-- Honest base load `L = LIFETIME = 2^40` (the signing budget of `R97.run`). -/
abbrev L2899 : ℕ := LIFETIME

theorem L2899_eq : L2899 = 2 ^ 40 := rfl

/-- EXT-10's early cap `N = 2^31 + 2^20`. -/
abbrev N2899 : ℕ := 2 ^ 31 + 2 ^ 20

/-- EXT-2's early-hit rate `q = (2 − p)/|G|` for `P2899` (`p = Pr[acc]`, `|G| = 2^97`). -/
noncomputable def q2899 : ℝ≥0∞ := (2 - Pr[= true | P2899.acc]) / 2 ^ 97

theorem two_div_pow97 : (2 : ℝ≥0∞) / 2 ^ 97 = ((2 : ℝ≥0∞) ^ 96)⁻¹ := by
  rw [show (2 : ℝ≥0∞) ^ 97 = 2 * 2 ^ 96 by ring, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

theorem q2899_le : q2899 ≤ ((2 : ℝ≥0∞) ^ 96)⁻¹ := by
  unfold q2899
  rw [← two_div_pow97]
  exact ENNReal.div_le_div_right tsub_le_self _

/-- `Q · q ≤ 2^31` for `Q ≤ 2^127` and `q ≤ 2⁻⁹⁶` (EXT-10's `hQq`). -/
theorem Qq_le {Q : ℕ} {q : ℝ≥0∞} (hQ : Q ≤ 2 ^ 127) (hq : q ≤ ((2 : ℝ≥0∞) ^ 96)⁻¹) :
    (Q : ℝ≥0∞) * q ≤ 2 ^ 31 := by
  have hQ' : (Q : ℝ≥0∞) ≤ 2 ^ 127 := by exact_mod_cast hQ
  calc (Q : ℝ≥0∞) * q ≤ 2 ^ 127 * ((2 : ℝ≥0∞) ^ 96)⁻¹ := mul_le_mul' hQ' hq
    _ = 2 ^ 31 := by
      rw [show (2 : ℝ≥0∞) ^ 127 = 2 ^ 31 * 2 ^ 96 by ring, mul_assoc,
        ENNReal.mul_inv_cancel (by positivity) (by simp), mul_one]

/-- EXT-14's `hr0` shape: `R₀` is uniform with point mass `(2^97)⁻¹`. -/
theorem P2899_r0 (r : G97) : Pr[= r | P2899.r0Dist] = ((2 : ℝ≥0∞) ^ 97)⁻¹ := by
  change Pr[= r | r0Dist] = _
  rw [probOutput_r0Dist, Nat.cast_pow, Nat.cast_ofNat]

/-- EXT-14's `hline` shape. -/
theorem P2899_hline (r : G97) (i : ℕ) : P2899.line r i = r + (i : ZMod (2 ^ 97)) := rfl

/-- Any EXT-2 rate `(2 − p)/2^97` is at most `2⁻⁹⁶` (the `hq` of the final theorems). -/
theorem rate_le (p : ℝ≥0∞) : (2 - p) / 2 ^ 97 ≤ ((2 : ℝ≥0∞) ^ 96)⁻¹ := by
  rw [← two_div_pow97]
  exact ENNReal.div_le_div_right tsub_le_self _

theorem q_ne_top_of_le {q : ℝ≥0∞} (hq : q ≤ ((2 : ℝ≥0∞) ^ 96)⁻¹) : q ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.inv_ne_top.mpr (by positivity)) hq

/-! ### 8. EXT-10's event-level theorem, instantiated (plug-in check) -/

/-- **EXT-10's `ideal_secure_maxform_r97_avg_target` at `P2899`.** For one R97 adversary, with
    `hoth` discharged by `hoth2899` and `hQq` by `Qq_le`. -/
theorem detBad_2899_le (adv : Adv G97 Message HMsgOut) (Q : ℕ) (hQ : Q ≤ 2 ^ 127)
    {B q m₂ : ℝ≥0∞}
    (hMF : MaxFormHyp P2899 cov2899 L2899 (2 ^ 31 + 2 ^ 20) c2899 B)
    (hFM : DetFMHyp P2899 adv Q L2899 q) (hq : q ≤ ((2 : ℝ≥0∞) ^ 96)⁻¹)
    (hC2 : Cov2Hyp P2899 cov2899 L2899 (2 ^ 31 + 2 ^ 20) m₂)
    (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤)
    (harith : (Q : ℝ≥0∞) * B + ENNReal.ofReal (Real.exp (-255)) +
        (θ * ((Q : ℝ≥0∞) * q + ((Q : ℝ≥0∞) * q) ^ 2) + θ⁻¹ * m₂) ≤ (Q : ℝ≥0∞) / 2 ^ 127) :
    Pr[detBad cov2899 | detGame P2899 adv Q L2899] ≤ (Q : ℝ≥0∞) / 2 ^ 127 :=
  ShrincsGolfCandidate.Lib.R97.ideal_secure_maxform_r97_avg_target P2899 cov2899 cov2899_mono adv Q L2899 127 hoth2899 hMF hFM
    (q_ne_top_of_le hq) (Qq_le hQ hq) hC2 θ hθ0 hθt harith

end ShrincsGolfCandidate.Cubic3S.Security.Proj.BB

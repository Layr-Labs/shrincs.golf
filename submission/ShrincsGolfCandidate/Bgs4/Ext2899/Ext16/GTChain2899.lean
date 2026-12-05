import ShrincsGolfCandidate.Bgs4.Ext2899.Ext16.GTCert1_2899
import ShrincsGolfCandidate.Bgs4.Ext2899.Ext16.GTCert2_2899
import ShrincsGolfCandidate.Bgs4.Ext2899.Ext16.GTCert3_2899
import ShrincsGolfCandidate.Bgs4.Ext2899.Ext16.GTCert4_2899

/-!
# EXT-16 · `GTChain2899`: the guard-top excess through EXT-4's clamped `m_cut = 10` DP (backward over layers 6 → 0)

EXT-9's chain `exactLayerCover` peels BGS layers `0, 1, …, 7`; the active set of layer `s + 1` is the set of priors
sharing the target's layer-`s` leaf.  The guard-top route of EXT-13 lives on the **last** layer `7` only.  Here:

* `layP k A tgt pri` : the local predicate of the layer with `k` layers after it: `gtOnly` for the bottom layer
  (`k = 0`), EXT-9's base predicate otherwise; `excRec q r A` is EXT-9's recursion with `layP`.
* `X7_le` (terminal layer): `E[1(gtOnly A)] ≤ hX(|A|) / 2^160` for `1 ≤ |A| ≤ 10`, from `GTLocal2899.gtOnly_total_le`
  and the `24` chunk certificates (`GTCert*_2899`); `≤ 1` for `|A| ≥ 11` (EXT-4's `m_cut = 10` clamp).
* `excRec_le_vecX` : the clamped DP bound, `vecX q 0 = v0X` (the terminal vector) and `vecX q (s + 1) =` EXT-4's
  `clampedStepWin mkWfTable (win11Iter q).2 (vecX q s)` — EXT-4's tables, untouched.  The induction step is EXT-9's
  `exactLayerCover_le_clampedVec` step verbatim (it uses only EXT-4's certified `ieLocalSum_div_le_fUb160`).
* `exactExcess_le` : `exactExcess q ≤ XCv q / 2^160`, `XCv q = expShifted (binomRowUb8 q) (vecX q 7) 0`.

No `sorry`, no `admit`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.Ext16

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ2899
open ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899
open scoped BigOperators ENNReal

set_option maxHeartbeats 800000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] bgsUnrank

/-! ### 1. The ten excess numerators -/

/-- `Num(1), …, Num(10)` (sum of the `24` chunk certificates). -/
def numLit : List Int := [200, 1997357545, 1957223986662321, 1159951415557357505557, 565208445489048662139931857, 249285104610089324577126708968725, 103571984759692787605347205314778057281, 41355673758214695269198875450761844376808277, 16052204709211042810890010562663753397010722224817, 6100226347867317065673840437393419816504412337557609365]

theorem numGT_val (n : Nat) (h1 : 1 ≤ n) (h10 : n ≤ 10) : numGT n = numLit.getD (n - 1) 0 := by
  rw [numGT_eq_numKm, numKm_chunks]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [← numVec_getD _ h1 h10]
  rw [numVec_chunk0, numVec_chunk1, numVec_chunk2, numVec_chunk3, numVec_chunk4, numVec_chunk5, numVec_chunk6, numVec_chunk7, numVec_chunk8, numVec_chunk9, numVec_chunk10, numVec_chunk11, numVec_chunk12, numVec_chunk13, numVec_chunk14, numVec_chunk15, numVec_chunk16, numVec_chunk17, numVec_chunk18, numVec_chunk19, numVec_chunk20, numVec_chunk21, numVec_chunk22, numVec_chunk23]
  interval_cases n <;> decide

/-! ### 2. The terminal (bottom-layer) excess bound -/

/-- The terminal vector: `v0X.get n = ⌈2^160 · 64 n Num(n) / (64·5352)^(n+1)⌉` for `n = 1..10`, `1` for `n ≥ 11`. -/
def v0X : Vec12 :=
  ⟨0, 159447281231604170276039016966345943500746, 9297728366664374356382872736013233409571146, 39898516632228765336295674666958699050570692, 92044676790034656347580164977065806817696786, 163674662721202708203548962618763999473945439, 252903190679461683396126699018241952437033421, 357891174583503095705479077344343515866996538, 476803746443503682049746230557723670476518283, 607848979283598252856911218349433992935953724, 749321793225436553857740713891048710529782191, SCALE_160⟩

theorem hX_cert (n : Nat) (h1 : 1 ≤ n) (h10 : n ≤ 10) :
    64 * (n : Int) * numLit.getD (n - 1) 0 * (SCALE_160 : Int) ≤ (v0X.get n : Int) * (LRN : Int) ^ (n + 1) := by
  interval_cases n <;> decide

theorem ev_indicator_count {q : Nat} (R : LeafRank → (Fin q → LeafRank) → Prop) [∀ t p, Decidable (R t p)] :
    expectedValue sampleLeafRank (fun tgt => expectedValue (sampleVec sampleLeafRank q) (fun pri =>
      if R tgt pri then (1 : ℝ≥0∞) else 0)) =
      ((∑ tgt : LeafRank, (Finset.univ.filter fun pri : Fin q → LeafRank => R tgt pri).card : Nat) : ℝ≥0∞) /
        (LRN : ℝ≥0∞) ^ (q + 1) := by
  simp only [expectedValue_def, tsum_fintype, probOutput_sampleLeafRank, probOutput_sampleVec,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hL : ((64 : ℝ≥0∞) * (D180.BGS_NK : ℝ≥0∞)) = (LRN : ℝ≥0∞) := by unfold LRN; push_cast; rfl
  rw [hL]
  have hin : ∀ tgt : LeafRank, (∑ pri : Fin q → LeafRank, ((LRN : ℝ≥0∞)⁻¹) ^ q * (if R tgt pri then 1 else 0)) =
      ((LRN : ℝ≥0∞)⁻¹) ^ q * ((Finset.univ.filter fun pri : Fin q → LeafRank => R tgt pri).card : ℝ≥0∞) := by
    intro tgt; rw [← Finset.mul_sum, Finset.sum_boole]
  simp_rw [hin]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc, ← pow_succ', Nat.cast_sum, div_eq_mul_inv,
    ENNReal.inv_pow, mul_comm]

/-- **Terminal excess bound**, `1 ≤ |A| ≤ 10`. -/
theorem X7_le (q : Nat) (A : Finset (Fin q)) (h1 : 1 ≤ A.card) (h10 : A.card ≤ 10) :
    expectedValue sampleLeafRank (fun tgt => expectedValue (sampleVec sampleLeafRank q) (fun pri =>
      if gtOnly A tgt pri then (1 : ℝ≥0∞) else 0)) ≤
      ratToENNReal ((v0X.get A.card : ℚ) / (SCALE_160 : ℚ)) := by
  rw [ev_indicator_count]
  have hq : A.card ≤ q := by simpa using Finset.card_le_univ A
  have htot := gtOnly_total_le A
  rw [numGT_val A.card h1 h10] at htot
  have hc := hX_cert A.card h1 h10
  generalize hcnt : (∑ tgt : LeafRank, (Finset.univ.filter fun pri : Fin q → LeafRank => gtOnly A tgt pri).card) =
    cnt
  rw [← Nat.cast_sum, hcnt] at htot
  generalize hn : A.card = n at htot hc hq h1 h10 ⊢
  have hkey : (cnt : Int) * (SCALE_160 : Int) ≤ (v0X.get n : Int) * (LRN : Int) ^ (q + 1) := by
    have hpow : (LRN : Int) ^ (q + 1) = (LRN : Int) ^ (n + 1) * (LRN : Int) ^ (q - n) := by
      rw [← pow_add, show n + 1 + (q - n) = q + 1 by omega]
    have hL0 : (0 : Int) ≤ (LRN : Int) ^ (q - n) := pow_nonneg (Int.natCast_nonneg _) _
    have hS0 : (0 : Int) ≤ (SCALE_160 : Int) := Int.natCast_nonneg _
    calc (cnt : Int) * (SCALE_160 : Int) ≤ 64 * (n : Int) * numLit.getD (n - 1) 0 * (LRN : Int) ^ (q - n) *
          (SCALE_160 : Int) := mul_le_mul_of_nonneg_right htot hS0
      _ = (64 * (n : Int) * numLit.getD (n - 1) 0 * (SCALE_160 : Int)) * (LRN : Int) ^ (q - n) := by ring
      _ ≤ ((v0X.get n : Int) * (LRN : Int) ^ (n + 1)) * (LRN : Int) ^ (q - n) := mul_le_mul_of_nonneg_right hc hL0
      _ = (v0X.get n : Int) * (LRN : Int) ^ (q + 1) := by rw [hpow]; ring
  have hkeyN : cnt * SCALE_160 ≤ v0X.get n * LRN ^ (q + 1) := by exact_mod_cast hkey
  have hLpos : 0 < LRN ^ (q + 1) := pow_pos (by decide) _
  have hSpos : (0 : ℚ) < (SCALE_160 : ℚ) := by unfold SCALE_160 BgsLocal.SCALE_160; positivity
  rw [ENNReal.div_eq_inv_mul, ratToENNReal]
  have hlhs : ((LRN : ℝ≥0∞) ^ (q + 1))⁻¹ * (cnt : ℝ≥0∞) = ENNReal.ofReal ((cnt : ℝ) / ((LRN : ℝ) ^ (q + 1))) := by
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hLpos), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]
  rw [hlhs]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  rw [div_le_div_iff₀ (by exact_mod_cast hLpos) (by exact_mod_cast hSpos)]
  exact_mod_cast hkeyN

/-! ### 3. The layer-indexed chain -/

/-- Local predicate of the layer with `k` layers after it (`k = 0`: the bottom layer, guard-top excess). -/
def layP {q : Nat} (k : Nat) (A : Finset (Fin q)) (tgt : LeafRank) (pri : Fin q → LeafRank) : Prop :=
  if k = 0 then gtOnly A tgt pri else baseCov A tgt pri

instance {q : Nat} (k : Nat) (A : Finset (Fin q)) (tgt : LeafRank) (pri : Fin q → LeafRank) :
    Decidable (layP k A tgt pri) := by unfold layP; split <;> infer_instance

/-- EXT-9's `exactLayerCover` with the layer-indexed predicate `layP`. -/
noncomputable def excRec (q : Nat) : Nat → Finset (Fin q) → ENNReal
  | 0, _ => 1
  | r + 1, A =>
      expectedValue sampleLeafRank (fun tgt =>
        expectedValue (sampleVec sampleLeafRank q) (fun priors =>
          if layP r A tgt priors then excRec q r (Finset.univ.filter fun a => (priors a).1 = tgt.1) else 0))

theorem excRec_one (q : Nat) (A : Finset (Fin q)) :
    excRec q 1 A = expectedValue sampleLeafRank (fun tgt => expectedValue (sampleVec sampleLeafRank q) (fun pri =>
      if gtOnly A tgt pri then (1 : ℝ≥0∞) else 0)) := by
  rw [excRec]
  apply expectedValue_congr_fun; intro tgt
  apply expectedValue_congr_fun; intro pri
  by_cases h : gtOnly A tgt pri
  · rw [if_pos (show layP 0 A tgt pri by unfold layP; rw [if_pos rfl]; exact h), if_pos h, excRec]
  · rw [if_neg (show ¬ layP 0 A tgt pri by unfold layP; rw [if_pos rfl]; exact h), if_neg h]

theorem excRec_succ_succ (q r : Nat) (A : Finset (Fin q)) :
    excRec q (r + 2) A =
      expectedValue sampleLeafRank (fun tgt =>
        expectedValue (sampleVec sampleLeafRank q) (fun priors =>
          if ∀ i : Fin 7, ∃ a ∈ A,
              BgsLocal.priorCoversReq (tgt.1, bgsUnrank (kr9 tgt.2)) ((priors a).1, bgsUnrank (kr9 (priors a).2)) i
          then excRec q (r + 1) (Finset.univ.filter fun a => (priors a).1 = tgt.1)
          else 0)) := by
  rw [excRec]
  apply expectedValue_congr_fun; intro tgt
  apply expectedValue_congr_fun; intro priors
  have hl : layP (r + 1) A tgt priors ↔ ∀ i : Fin 7, ∃ a ∈ A,
      BgsLocal.priorCoversReq (tgt.1, bgsUnrank (kr9 tgt.2)) ((priors a).1, bgsUnrank (kr9 (priors a).2)) i := by
    unfold layP; rw [if_neg (Nat.succ_ne_zero r)]; rfl
  by_cases h : layP (r + 1) A tgt priors
  · rw [if_pos h, if_pos (hl.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hl.mpr h'))]

/-! ### 2b. EXT-4 `OccCore_D180` private helpers, re-proved verbatim -/

private theorem binomPmf_1_64_eq (d k : Nat) (hk : k ≤ d) :
    binomPmf (1 / 64) d k = ((Nat.choose d k * 63 ^ (d - k) : Nat) : ℚ) / ((64 ^ d : Nat) : ℚ) := by
  unfold binomPmf
  have h1 : (1 - (1 / 64 : ℚ)) = (63 : ℚ) / 64 := by norm_num
  rw [h1, one_div, inv_pow, div_pow]
  have hpow : (64 : ℚ) ^ k * (64 : ℚ) ^ (d - k) = (64 : ℚ) ^ d := by
    rw [← pow_add, show k + (d - k) = d by omega]
  push_cast
  field_simp
  rw [mul_assoc, hpow]

private theorem binomPmf_1_8_eq (d k : Nat) (hk : k ≤ d) :
    binomPmf (1 / 8) d k = ((Nat.choose d k * 7 ^ (d - k) : Nat) : ℚ) / ((8 ^ d : Nat) : ℚ) := by
  unfold binomPmf
  have h1 : (1 - (1 / 8 : ℚ)) = (7 : ℚ) / 8 := by norm_num
  rw [h1, one_div, inv_pow, div_pow]
  have hpow : (8 : ℚ) ^ k * (8 : ℚ) ^ (d - k) = (8 : ℚ) ^ d := by
    rw [← pow_add, show k + (d - k) = d by omega]
  push_cast
  field_simp
  rw [mul_assoc, hpow]

private theorem win11Iter_spec : ∀ q : Nat,
    (win11Iter q).1 = binomRawIter q ∧
    ∀ j ≤ 10, (win11Iter q).2.get j = binomRowUb (q - j) := by
  intro q
  induction q with
  | zero =>
    refine ⟨rfl, fun j hj => ?_⟩
    interval_cases j <;> rfl
  | succ q ih =>
    rcases ih with ⟨hraw, hget⟩
    refine ⟨by simp [win11Iter, binomRawIter, hraw], fun j hj => ?_⟩
    interval_cases j
    · simp [win11Iter, win11Shift, Win11.get, binomRowUb, binomRawIter, hraw]
    · simp only [win11Iter, win11Shift, Win11.get]
      exact hget 0 (by decide)
    · simp only [win11Iter, win11Shift, Win11.get]
      exact hget 1 (by decide)
    · simp only [win11Iter, win11Shift, Win11.get]
      exact hget 2 (by decide)
    · simp only [win11Iter, win11Shift, Win11.get]
      exact hget 3 (by decide)
    · simp only [win11Iter, win11Shift, Win11.get]
      exact hget 4 (by decide)
    · simp only [win11Iter, win11Shift, Win11.get]
      exact hget 5 (by decide)
    · simp only [win11Iter, win11Shift, Win11.get]
      exact hget 6 (by decide)
    · simp only [win11Iter, win11Shift, Win11.get]
      exact hget 7 (by decide)
    · simp only [win11Iter, win11Shift, Win11.get]
      exact hget 8 (by decide)
    · simp only [win11Iter, win11Shift, Win11.get]
      exact hget 9 (by decide)

private theorem vec12_get_0 (u : Vec12) : u.get 0 = u.v0 := rfl

private theorem vec12_get_1 (u : Vec12) : u.get 1 = u.v1 := rfl

private theorem vec12_get_2 (u : Vec12) : u.get 2 = u.v2 := rfl

private theorem vec12_get_3 (u : Vec12) : u.get 3 = u.v3 := rfl

private theorem vec12_get_4 (u : Vec12) : u.get 4 = u.v4 := rfl

private theorem vec12_get_5 (u : Vec12) : u.get 5 = u.v5 := rfl

private theorem vec12_get_6 (u : Vec12) : u.get 6 = u.v6 := rfl

private theorem vec12_get_7 (u : Vec12) : u.get 7 = u.v7 := rfl

private theorem vec12_get_8 (u : Vec12) : u.get 8 = u.v8 := rfl

private theorem vec12_get_9 (u : Vec12) : u.get 9 = u.v9 := rfl

private theorem vec12_get_10 (u : Vec12) : u.get 10 = u.v10 := rfl

private theorem vec12_get_11 (u : Vec12) : u.get 11 = u.v11 := rfl

private theorem clampedStepWin_v0 (wf : WfTable) (w : Win11) (vec : Vec12) :
    (clampedStepWin wf w vec).v0 = 0 := rfl

private theorem clampedStepWin_v1 (wf : WfTable) (w : Win11) (vec : Vec12) :
    (clampedStepWin wf w vec).v1 =
      divCeil (wf.w11 * expShifted w.r1 vec 1) SCALE_160 := rfl

private theorem clampedStepWin_v2 (wf : WfTable) (w : Win11) (vec : Vec12) :
    (clampedStepWin wf w vec).v2 =
      divCeil (wf.w21 * expShifted w.r2 vec 1 + wf.w22 * expShifted w.r2 vec 2) SCALE_160 := rfl

private theorem clampedStepWin_v3 (wf : WfTable) (w : Win11) (vec : Vec12) :
    (clampedStepWin wf w vec).v3 =
      divCeil (wf.w31 * expShifted w.r3 vec 1 + wf.w32 * expShifted w.r3 vec 2 + wf.w33 * expShifted w.r3 vec 3) SCALE_160 := rfl

private theorem clampedStepWin_v4 (wf : WfTable) (w : Win11) (vec : Vec12) :
    (clampedStepWin wf w vec).v4 =
      divCeil (wf.w41 * expShifted w.r4 vec 1 + wf.w42 * expShifted w.r4 vec 2 + wf.w43 * expShifted w.r4 vec 3 + wf.w44 * expShifted w.r4 vec 4) SCALE_160 := rfl

private theorem clampedStepWin_v5 (wf : WfTable) (w : Win11) (vec : Vec12) :
    (clampedStepWin wf w vec).v5 =
      divCeil (wf.w51 * expShifted w.r5 vec 1 + wf.w52 * expShifted w.r5 vec 2 + wf.w53 * expShifted w.r5 vec 3 + wf.w54 * expShifted w.r5 vec 4 + wf.w55 * expShifted w.r5 vec 5) SCALE_160 := rfl

private theorem clampedStepWin_v6 (wf : WfTable) (w : Win11) (vec : Vec12) :
    (clampedStepWin wf w vec).v6 =
      divCeil (wf.w61 * expShifted w.r6 vec 1 + wf.w62 * expShifted w.r6 vec 2 + wf.w63 * expShifted w.r6 vec 3 + wf.w64 * expShifted w.r6 vec 4 + wf.w65 * expShifted w.r6 vec 5 + wf.w66 * expShifted w.r6 vec 6) SCALE_160 := rfl

private theorem clampedStepWin_v7 (wf : WfTable) (w : Win11) (vec : Vec12) :
    (clampedStepWin wf w vec).v7 =
      divCeil (wf.w71 * expShifted w.r7 vec 1 + wf.w72 * expShifted w.r7 vec 2 + wf.w73 * expShifted w.r7 vec 3 + wf.w74 * expShifted w.r7 vec 4 + wf.w75 * expShifted w.r7 vec 5 + wf.w76 * expShifted w.r7 vec 6 + wf.w77 * expShifted w.r7 vec 7) SCALE_160 := rfl

private theorem clampedStepWin_v8 (wf : WfTable) (w : Win11) (vec : Vec12) :
    (clampedStepWin wf w vec).v8 =
      divCeil (wf.w81 * expShifted w.r8 vec 1 + wf.w82 * expShifted w.r8 vec 2 + wf.w83 * expShifted w.r8 vec 3 + wf.w84 * expShifted w.r8 vec 4 + wf.w85 * expShifted w.r8 vec 5 + wf.w86 * expShifted w.r8 vec 6 + wf.w87 * expShifted w.r8 vec 7 + wf.w88 * expShifted w.r8 vec 8) SCALE_160 := rfl

private theorem clampedStepWin_v9 (wf : WfTable) (w : Win11) (vec : Vec12) :
    (clampedStepWin wf w vec).v9 =
      divCeil (wf.w91 * expShifted w.r9 vec 1 + wf.w92 * expShifted w.r9 vec 2 + wf.w93 * expShifted w.r9 vec 3 + wf.w94 * expShifted w.r9 vec 4 + wf.w95 * expShifted w.r9 vec 5 + wf.w96 * expShifted w.r9 vec 6 + wf.w97 * expShifted w.r9 vec 7 + wf.w98 * expShifted w.r9 vec 8 + wf.w99 * expShifted w.r9 vec 9) SCALE_160 := rfl

private theorem clampedStepWin_v10 (wf : WfTable) (w : Win11) (vec : Vec12) :
    (clampedStepWin wf w vec).v10 =
      divCeil (wf.w101 * expShifted w.r10 vec 1 + wf.w102 * expShifted w.r10 vec 2 + wf.w103 * expShifted w.r10 vec 3 + wf.w104 * expShifted w.r10 vec 4 + wf.w105 * expShifted w.r10 vec 5 + wf.w106 * expShifted w.r10 vec 6 + wf.w107 * expShifted w.r10 vec 7 + wf.w108 * expShifted w.r10 vec 8 + wf.w109 * expShifted w.r10 vec 9 + wf.w1010 * expShifted w.r10 vec 10) SCALE_160 := rfl

private theorem clampedStepWin_v11 (wf : WfTable) (w : Win11) (vec : Vec12) :
    (clampedStepWin wf w vec).v11 = expShifted w.r0 vec 0 := rfl

private theorem clampedStep_get_eq (q j : Nat) (hj1 : 1 ≤ j) (hj6 : j ≤ 10) (vec : Vec12) :
    (clampedStepWin mkWfTable (win11Iter q).2 vec).get j =
      divCeil (∑ v ∈ Finset.range j, wfEntry j (v + 1) * expShifted (binomRowUb (q - j)) vec (v + 1))
        SCALE_160 := by
  have hw := (win11Iter_spec q).2
  rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [vec12_get_1, clampedStepWin_v1,
        show mkWfTable.w11 = wfEntry 1 1 from rfl,
        show (win11Iter q).2.r1 = binomRowUb (q - 1) from hw 1 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  · rw [vec12_get_2, clampedStepWin_v2,
        show mkWfTable.w21 = wfEntry 2 1 from rfl, show mkWfTable.w22 = wfEntry 2 2 from rfl,
        show (win11Iter q).2.r2 = binomRowUb (q - 2) from hw 2 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  · rw [vec12_get_3, clampedStepWin_v3,
        show mkWfTable.w31 = wfEntry 3 1 from rfl, show mkWfTable.w32 = wfEntry 3 2 from rfl, show mkWfTable.w33 = wfEntry 3 3 from rfl,
        show (win11Iter q).2.r3 = binomRowUb (q - 3) from hw 3 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  · rw [vec12_get_4, clampedStepWin_v4,
        show mkWfTable.w41 = wfEntry 4 1 from rfl, show mkWfTable.w42 = wfEntry 4 2 from rfl, show mkWfTable.w43 = wfEntry 4 3 from rfl, show mkWfTable.w44 = wfEntry 4 4 from rfl,
        show (win11Iter q).2.r4 = binomRowUb (q - 4) from hw 4 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  · rw [vec12_get_5, clampedStepWin_v5,
        show mkWfTable.w51 = wfEntry 5 1 from rfl, show mkWfTable.w52 = wfEntry 5 2 from rfl, show mkWfTable.w53 = wfEntry 5 3 from rfl, show mkWfTable.w54 = wfEntry 5 4 from rfl, show mkWfTable.w55 = wfEntry 5 5 from rfl,
        show (win11Iter q).2.r5 = binomRowUb (q - 5) from hw 5 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  · rw [vec12_get_6, clampedStepWin_v6,
        show mkWfTable.w61 = wfEntry 6 1 from rfl, show mkWfTable.w62 = wfEntry 6 2 from rfl, show mkWfTable.w63 = wfEntry 6 3 from rfl, show mkWfTable.w64 = wfEntry 6 4 from rfl, show mkWfTable.w65 = wfEntry 6 5 from rfl, show mkWfTable.w66 = wfEntry 6 6 from rfl,
        show (win11Iter q).2.r6 = binomRowUb (q - 6) from hw 6 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  · rw [vec12_get_7, clampedStepWin_v7,
        show mkWfTable.w71 = wfEntry 7 1 from rfl, show mkWfTable.w72 = wfEntry 7 2 from rfl, show mkWfTable.w73 = wfEntry 7 3 from rfl, show mkWfTable.w74 = wfEntry 7 4 from rfl, show mkWfTable.w75 = wfEntry 7 5 from rfl, show mkWfTable.w76 = wfEntry 7 6 from rfl, show mkWfTable.w77 = wfEntry 7 7 from rfl,
        show (win11Iter q).2.r7 = binomRowUb (q - 7) from hw 7 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  · rw [vec12_get_8, clampedStepWin_v8,
        show mkWfTable.w81 = wfEntry 8 1 from rfl, show mkWfTable.w82 = wfEntry 8 2 from rfl, show mkWfTable.w83 = wfEntry 8 3 from rfl, show mkWfTable.w84 = wfEntry 8 4 from rfl, show mkWfTable.w85 = wfEntry 8 5 from rfl, show mkWfTable.w86 = wfEntry 8 6 from rfl, show mkWfTable.w87 = wfEntry 8 7 from rfl, show mkWfTable.w88 = wfEntry 8 8 from rfl,
        show (win11Iter q).2.r8 = binomRowUb (q - 8) from hw 8 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  · rw [vec12_get_9, clampedStepWin_v9,
        show mkWfTable.w91 = wfEntry 9 1 from rfl, show mkWfTable.w92 = wfEntry 9 2 from rfl, show mkWfTable.w93 = wfEntry 9 3 from rfl, show mkWfTable.w94 = wfEntry 9 4 from rfl, show mkWfTable.w95 = wfEntry 9 5 from rfl, show mkWfTable.w96 = wfEntry 9 6 from rfl, show mkWfTable.w97 = wfEntry 9 7 from rfl, show mkWfTable.w98 = wfEntry 9 8 from rfl, show mkWfTable.w99 = wfEntry 9 9 from rfl,
        show (win11Iter q).2.r9 = binomRowUb (q - 9) from hw 9 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  · rw [vec12_get_10, clampedStepWin_v10,
        show mkWfTable.w101 = wfEntry 10 1 from rfl, show mkWfTable.w102 = wfEntry 10 2 from rfl, show mkWfTable.w103 = wfEntry 10 3 from rfl, show mkWfTable.w104 = wfEntry 10 4 from rfl, show mkWfTable.w105 = wfEntry 10 5 from rfl, show mkWfTable.w106 = wfEntry 10 6 from rfl, show mkWfTable.w107 = wfEntry 10 7 from rfl, show mkWfTable.w108 = wfEntry 10 8 from rfl, show mkWfTable.w109 = wfEntry 10 9 from rfl, show mkWfTable.w1010 = wfEntry 10 10 from rfl,
        show (win11Iter q).2.r10 = binomRowUb (q - 10) from hw 10 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]

/-! ### 4. The clamped DP with the guard-top terminal vector (EXT-4's step, EXT-9's induction step) -/

/-- `vecX q 0 = v0X`; every further layer is EXT-4's `clampedStepWin` (tables `mkWfTable`, window `win11Iter q`). -/
def vecX (q : Nat) : Nat → Vec12
  | 0 => v0X
  | s + 1 => clampedStepWin mkWfTable (win11Iter q).2 (vecX q s)

theorem excRec_le_vecX (q : Nat) :
    ∀ (r : Nat) (A : Finset (Fin q)),
      (if A.card = 0 then (0 : ENNReal) else excRec q (r + 1) A) ≤
        ratToENNReal (((vecX q r).get (min A.card 11) : ℚ) / (SCALE_160 : ℚ)) := by
  intro r
  induction r with
  | zero =>
    intro A
    by_cases h0 : A.card = 0
    · simp only [h0, ↓reduceIte]; exact zero_le
    rw [if_neg h0, excRec_one, show vecX q 0 = v0X from rfl]
    by_cases h10 : A.card ≤ 10
    · rw [show min A.card 11 = A.card by omega]
      exact X7_le q A (by omega) h10
    · have h11 : v0X.get (min A.card 11) = SCALE_160 := by
        rw [show min A.card 11 = 11 by omega]; rfl
      rw [h11, div_self (by unfold SCALE_160 BgsLocal.SCALE_160; positivity), ratToENNReal, Rat.cast_one,
        ENNReal.ofReal_one]
      calc expectedValue sampleLeafRank (fun tgt => expectedValue (sampleVec sampleLeafRank q) (fun pri =>
            if gtOnly A tgt pri then (1 : ℝ≥0∞) else 0))
          ≤ expectedValue sampleLeafRank (fun _ => expectedValue (sampleVec sampleLeafRank q) (fun _ =>
            (1 : ℝ≥0∞))) := by
            apply expectedValue_mono; intro _; apply expectedValue_mono; intro _; split_ifs <;> simp
        _ = 1 := by simp [expectedValue_const]
  | succ r ih =>
    intro A
    by_cases hA0 : A.card = 0
    · simp only [hA0, ↓reduceIte]; exact zero_le
    rw [if_neg hA0]
    rw [excRec_succ_succ]
    -- Step 1: apply IH inside the `if` (whenever local coverage holds, `i = 6` forces `A'.Nonempty`!)
    have hstep1 :
        expectedValue sampleLeafRank (fun tgt =>
          expectedValue (sampleVec sampleLeafRank q) (fun priors =>
            if ∀ i : Fin 7, ∃ a ∈ A,
                BgsLocal.priorCoversReq (tgt.1, bgsUnrank (kr9 tgt.2)) ((priors a).1, bgsUnrank (kr9 (priors a).2)) i
            then excRec q (r + 1) (Finset.univ.filter fun a => (priors a).1 = tgt.1)
            else 0)) ≤
        expectedValue sampleLeafRank (fun tgt =>
          expectedValue (sampleVec sampleLeafRank q) (fun priors =>
            if ∀ i : Fin 7, ∃ a ∈ A,
                BgsLocal.priorCoversReq (tgt.1, bgsUnrank (kr9 tgt.2)) ((priors a).1, bgsUnrank (kr9 (priors a).2)) i
            then ratToENNReal (((vecX q r).get
              (min (Finset.univ.filter fun a => (priors a).1 = tgt.1).card 11) : ℚ) / (SCALE_160 : ℚ))
            else 0)) := by
      apply expectedValue_mono; intro tgt
      apply expectedValue_mono; intro priors
      split_ifs with hcov
      · rcases hcov ⟨6, by decide⟩ with ⟨a, _, hc6⟩
        unfold BgsLocal.priorCoversReq at hc6
        simp only [lt_self_iff_false, ↓reduceDIte] at hc6
        have haMem : a ∈ Finset.univ.filter (fun a => (priors a).1 = tgt.1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc6.1⟩
        have hne : (Finset.univ.filter fun a => (priors a).1 = tgt.1).card ≠ 0 :=
          Finset.card_ne_zero.mpr ⟨a, haMem⟩
        simpa [hne] using ih (Finset.univ.filter fun a => (priors a).1 = tgt.1)
      · exact le_rfl
    refine hstep1.trans ?_
    -- Step 2: convert the finite uniform `expectedValue` into an exact `ℚ` average!
    let j := A.card
    have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hA0
    have hjq : j ≤ q := by simpa [j, Fintype.card_fin] using Finset.card_le_univ A
    let vec := vecX q r
    let vecQ : Nat → ℚ := fun k => (vec.get (min k 11) : ℚ) / (SCALE_160 : ℚ)
    have hvecQ_nn : ∀ k, 0 ≤ vecQ k := fun k => by unfold vecQ SCALE_160 BgsLocal.SCALE_160; positivity
    -- Expand `expectedValue` as exact `ratToENNReal` of the `ℚ` average over `(tgt, priors)`
    let lhsQ : ℚ :=
      (((64 : ℚ) ^ (q + 1) * (D180.BGS_NK : ℚ) ^ (q + 1))⁻¹) *
        ∑ tgt : LeafRank, ∑ priors : Fin q → LeafRank,
          if ∀ i : Fin 7, ∃ a ∈ A,
              BgsLocal.priorCoversReq (tgt.1, bgsUnrank (kr9 tgt.2)) ((priors a).1, bgsUnrank (kr9 (priors a).2)) i
          then vecQ (Finset.univ.filter fun a => (priors a).1 = tgt.1).card
          else 0
    have hlhsEq :
        expectedValue sampleLeafRank (fun tgt =>
          expectedValue (sampleVec sampleLeafRank q) (fun priors =>
            if ∀ i : Fin 7, ∃ a ∈ A,
                BgsLocal.priorCoversReq (tgt.1, bgsUnrank (kr9 tgt.2)) ((priors a).1, bgsUnrank (kr9 (priors a).2)) i
            then ratToENNReal (vecQ (Finset.univ.filter fun a => (priors a).1 = tgt.1).card)
            else 0)) =
        ratToENNReal lhsQ := by
      simp only [expectedValue_def, tsum_fintype, probOutput_sampleLeafRank, probOutput_sampleVec,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simp_rw [← Finset.mul_sum]
      rw [← mul_assoc]
      rw [show ((((64 : ENNReal) * (D180.BGS_NK : ENNReal))⁻¹) * (((64 : ENNReal) * (D180.BGS_NK : ENNReal))⁻¹) ^ q) =
          ratToENNReal (((64 : ℚ) ^ (q + 1) * (D180.BGS_NK : ℚ) ^ (q + 1))⁻¹) from by
        rw [← ENNReal.inv_pow, ← ENNReal.mul_inv (Or.inl (by unfold D180.BGS_NK; positivity)) (Or.inl (by finiteness)),
            ← pow_succ', mul_pow]
        rw [show (((64 : ℚ) ^ (q + 1) * (D180.BGS_NK : ℚ) ^ (q + 1))⁻¹) =
            ((1 : Nat) : ℚ) / (((64 ^ (q + 1) * D180.BGS_NK ^ (q + 1) : Nat) : ℚ)) by push_cast; ring,
            ratToENNReal_div_nat _ _ (by unfold D180.BGS_NK; positivity)]
        simp only [Nat.cast_one, one_div, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]]
      dsimp only [lhsQ]
      rw [ratToENNReal_mul (inv_nonneg.mpr (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (Nat.cast_nonneg _) _)))]
      refine congrArg (HMul.hMul _) ?_
      rw [ratToENNReal_sum _ _ (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hvecQ_nn _; exact le_rfl])]
      apply Finset.sum_congr rfl; intro tgt _
      rw [ratToENNReal_sum _ _ (fun _ _ => by split_ifs <;> [exact hvecQ_nn _; exact le_rfl])]
      apply Finset.sum_congr rfl; intro priors _
      split_ifs <;> simp only [ratToENNReal, Rat.cast_zero, ENNReal.ofReal_zero]
    rw [hlhsEq]
    apply ratToENNReal_mono
    -- Step 3: Prove `lhsQ ≤ ((vecX q (r + 1)).get (min j 11) : ℚ) / SCALE_160` in pure `ℚ`!
    -- Factor `(tgt, priors)` into `tgtLeaf : Fin 64`, `leavesA : A → Fin 64`, `leavesC : Aᶜ → Fin 64`,
    -- `tgtRk : Fin D180.BGS_NK`, `ranksA : A → Fin D180.BGS_NK`, `ranksC : Aᶜ → Fin D180.BGS_NK`!
    let eSplit : Fin q ≃ {a // a ∈ A} ⊕ {a // a ∉ A} := {
      toFun := fun a => if h : a ∈ A then Sum.inl ⟨a, h⟩ else Sum.inr ⟨a, h⟩
      invFun := fun s => match s with | Sum.inl a => a.1 | Sum.inr a => a.1
      left_inv := fun a => by dsimp only; split_ifs <;> rfl
      right_inv := fun s => by cases s with | inl a => simp [a.2] | inr a => simp [a.2]
    }
    let eAll : (Fin q → LeafRank) ≃
        (({a // a ∈ A} → Fin 64) × ({a // a ∉ A} → Fin 64)) ×
        (({a // a ∈ A} → Fin D180.BGS_NK) × ({a // a ∉ A} → Fin D180.BGS_NK)) :=
      (Equiv.arrowProdEquivProdArrow (Fin q) (fun _ => Fin 64) (fun _ => Fin D180.BGS_NK)).trans
        (Equiv.prodCongr
          ((Equiv.arrowCongr eSplit (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _))
          ((Equiv.arrowCongr eSplit (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)))
    have hcardC : Fintype.card {a : Fin q // a ∉ A} = q - j := by
      have : Fintype.card {a : Fin q // a ∉ A} = (Finset.univ \ A).card := by
        rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun a => by simp)
      rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hcardA : Fintype.card {a : Fin q // a ∈ A} = j := Fintype.card_coe A
    -- Evaluate for each fixed `tgtLeaf : Fin 64`, then average over `tgtLeaf` (all 64 terms bounded by same RHS!)
    have hlhsAvg : lhsQ = ((64 : ℚ))⁻¹ * ∑ tgtLeaf : Fin 64,
        ((64 : ℚ) ^ j)⁻¹ * ∑ lA : {a // a ∈ A} → Fin 64,
          (let V := Finset.univ.filter fun a : {a // a ∈ A} => lA a = tgtLeaf
           (((D180.BGS_NK : ℚ) ^ (j + 1))⁻¹ *
             ∑ tgtRk : Fin D180.BGS_NK, ∑ rA : {a // a ∈ A} → Fin D180.BGS_NK,
               if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                   BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (kr9 tgtRk)) (lA a, bgsUnrank (kr9 (rA a))) i
               then (1 : ℚ) else 0) *
           (((64 : ℚ) ^ (q - j))⁻¹ *
             ∑ lC : {a // a ∉ A} → Fin 64,
               vecQ (V.card + (Finset.univ.filter fun a : {a // a ∉ A} => lC a = tgtLeaf).card))) := by
      unfold lhsQ
      rw [Fintype.sum_prod_type]
      have hperLeaf : ∀ tgtLeaf : Fin 64,
          (∑ tgtRk : Fin D180.BGS_NK, ∑ priors : Fin q → LeafRank,
            if ∀ i : Fin 7, ∃ a ∈ A,
                BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (kr9 tgtRk)) ((priors a).1, bgsUnrank (kr9 (priors a).2)) i
            then vecQ (Finset.univ.filter fun a => (priors a).1 = tgtLeaf).card
            else 0) =
          (D180.BGS_NK : ℚ) ^ (q - j) *
            ∑ lA : {a // a ∈ A} → Fin 64,
              ((∑ tgtRk : Fin D180.BGS_NK, ∑ rA : {a // a ∈ A} → Fin D180.BGS_NK,
                  if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                      BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (kr9 tgtRk)) (lA a, bgsUnrank (kr9 (rA a))) i
                  then (1 : ℚ) else 0) *
                (∑ lC : {a // a ∉ A} → Fin 64,
                  vecQ ((Finset.univ.filter fun a : {a // a ∈ A} => lA a = tgtLeaf).card +
                        (Finset.univ.filter fun a : {a // a ∉ A} => lC a = tgtLeaf).card))) := by
        intro tgtLeaf
        have hrew : ∀ tgtRk : Fin D180.BGS_NK,
            (∑ priors : Fin q → LeafRank,
              if ∀ i : Fin 7, ∃ a ∈ A,
                  BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (kr9 tgtRk)) ((priors a).1, bgsUnrank (kr9 (priors a).2)) i
              then vecQ (Finset.univ.filter fun a => (priors a).1 = tgtLeaf).card
              else 0) =
            ∑ lA : {a // a ∈ A} → Fin 64,
            ∑ lC : {a // a ∉ A} → Fin 64,
            ∑ rA : {a // a ∈ A} → Fin D180.BGS_NK,
            ∑ _rC : {a // a ∉ A} → Fin D180.BGS_NK,
              if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                  BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (kr9 tgtRk)) (lA a, bgsUnrank (kr9 (rA a))) i
              then vecQ ((Finset.univ.filter fun a : {a // a ∈ A} => lA a = tgtLeaf).card +
                         (Finset.univ.filter fun a : {a // a ∉ A} => lC a = tgtLeaf).card)
              else 0 := by
          intro tgtRk
          rw [← Fintype.sum_equiv eAll.symm _ _ (fun _ => rfl)]
          simp only [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro lA _
          -- swap inner `∑ lC` and `∑ rA`? No, product order is `((lA, lC), (rA, rC))` so already `lA, lC, rA, rC`!
          apply Finset.sum_congr rfl; intro lC _
          apply Finset.sum_congr rfl; intro rA _
          apply Finset.sum_congr rfl; intro rC _
          have hcondIff :
              (∀ i : Fin 7, ∃ a ∈ A,
                  BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (kr9 tgtRk))
                    ((eAll.symm ((lA, lC), (rA, rC)) a).1, bgsUnrank (kr9 (eAll.symm ((lA, lC), (rA, rC)) a).2)) i) ↔
              (∀ i : Fin 7, ∃ a : {a // a ∈ A},
                  BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (kr9 tgtRk)) (lA a, bgsUnrank (kr9 (rA a))) i) := by
            apply forall_congr'; intro i
            constructor
            · rintro ⟨a, ha, hc⟩
              exact ⟨⟨a, ha⟩, by simpa [eAll, eSplit, ha] using hc⟩
            · rintro ⟨a, hc⟩
              exact ⟨a.1, a.2, by simpa [eAll, eSplit, a.2] using hc⟩
          have hcardEq :
              (Finset.univ.filter fun a : Fin q => (eAll.symm ((lA, lC), (rA, rC)) a).1 = tgtLeaf).card =
              (Finset.univ.filter fun a : {a // a ∈ A} => lA a = tgtLeaf).card +
              (Finset.univ.filter fun a : {a // a ∉ A} => lC a = tgtLeaf).card := by
            rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_sum]
            apply Fintype.card_congr
            exact {
              toFun := fun x =>
                if h : x.1 ∈ A then Sum.inl ⟨⟨x.1, h⟩, by simpa [eAll, eSplit, h] using x.2⟩
                else Sum.inr ⟨⟨x.1, h⟩, by simpa [eAll, eSplit, h] using x.2⟩
              invFun := fun s =>
                match s with
                | Sum.inl y => ⟨y.1.1, by simpa [eAll, eSplit, y.1.2] using y.2⟩
                | Sum.inr y => ⟨y.1.1, by simpa [eAll, eSplit, y.1.2] using y.2⟩
              left_inv := fun x => by dsimp only; split_ifs <;> rfl
              right_inv := fun s => by cases s with | inl y => simp [y.1.2] | inr y => simp [y.1.2]
            }
          simp only [hcondIff, hcardEq]
        simp_rw [hrew]
        -- Pull `∑ _rC` out as `D180.BGS_NK ^ (q - j)`
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcardC, nsmul_eq_mul,
          Nat.cast_pow]
        simp_rw [← Finset.mul_sum]
        refine congrArg (HMul.hMul _) ?_
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro lA _
        rw [Finset.sum_comm]
        -- Swap `∑ lC` and `∑ tgtRk`, factor `vecQ`
        have hfac : ∀ (tgtRk : Fin D180.BGS_NK) (lC : {a // a ∉ A} → Fin 64) (rA : {a // a ∈ A} → Fin D180.BGS_NK),
            (if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (kr9 tgtRk)) (lA a, bgsUnrank (kr9 (rA a))) i
             then vecQ ((Finset.univ.filter fun a : {a // a ∈ A} => lA a = tgtLeaf).card +
                        (Finset.univ.filter fun a : {a // a ∉ A} => lC a = tgtLeaf).card)
             else 0) =
            (if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (kr9 tgtRk)) (lA a, bgsUnrank (kr9 (rA a))) i
             then (1 : ℚ) else 0) *
            vecQ ((Finset.univ.filter fun a : {a // a ∈ A} => lA a = tgtLeaf).card +
                  (Finset.univ.filter fun a : {a // a ∉ A} => lC a = tgtLeaf).card) := by
          intro _ _ _; split_ifs <;> simp
        simp_rw [hfac, ← Finset.sum_mul, ← Finset.mul_sum]
      simp_rw [hperLeaf, ← Finset.mul_sum]
      -- Simplify the scalar factors: `(64^(q+1) * N^(q+1))⁻¹ * N^(q-j) = 64⁻¹ * 64^(-j) * N^(-(j+1)) * 64^(-(q-j))`
      have hpow64 : (64 : ℚ) ^ (q + 1) = 64 * (64 : ℚ) ^ j * (64 : ℚ) ^ (q - j) := by
        rw [← pow_succ', ← pow_add, show j + 1 + (q - j) = q + 1 by omega]
      have hpowN : (D180.BGS_NK : ℚ) ^ (q + 1) = (D180.BGS_NK : ℚ) ^ (j + 1) * (D180.BGS_NK : ℚ) ^ (q - j) := by
        rw [← pow_add, show j + 1 + (q - j) = q + 1 by omega]
      have hNne : (D180.BGS_NK : ℚ) ^ (q - j) ≠ 0 := by unfold D180.BGS_NK; positivity
      have hN0 : (D180.BGS_NK : ℚ) ≠ 0 := by unfold D180.BGS_NK; norm_num
      rw [hpow64, hpowN]
      have hgen : ∀ (Sf Tf : Fin 64 → ({a // a ∈ A} → Fin 64) → ℚ),
          ((64 : ℚ) * 64 ^ j * 64 ^ (q - j) * ((D180.BGS_NK : ℚ) ^ (j + 1) * (D180.BGS_NK : ℚ) ^ (q - j)))⁻¹ *
            ((D180.BGS_NK : ℚ) ^ (q - j) * ∑ i, ∑ lA, Sf i lA * Tf i lA) =
          (64 : ℚ)⁻¹ * (((64 : ℚ) ^ j)⁻¹ * ∑ i, ∑ lA,
            ((D180.BGS_NK : ℚ) ^ (j + 1))⁻¹ * Sf i lA * (((64 : ℚ) ^ (q - j))⁻¹ * Tf i lA)) := by
        intro Sf Tf
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        field_simp
      exact hgen _ _
    rw [hlhsAvg]
    -- Bound each `tgtLeaf : Fin 64` term uniformly by `((vecX q (r + 1)).get (min j 11) : ℚ) / SCALE_160`!
    have hperTarget : ∀ tgtLeaf : Fin 64,
        ((64 : ℚ) ^ j)⁻¹ * ∑ lA : {a // a ∈ A} → Fin 64,
          (((D180.BGS_NK : ℚ) ^ (j + 1))⁻¹ *
            ∑ tgtRk : Fin D180.BGS_NK, ∑ rA : {a // a ∈ A} → Fin D180.BGS_NK,
              if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                  BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (kr9 tgtRk)) (lA a, bgsUnrank (kr9 (rA a))) i
              then (1 : ℚ) else 0) *
          (((64 : ℚ) ^ (q - j))⁻¹ *
            ∑ lC : {a // a ∉ A} → Fin 64,
              vecQ ((Finset.univ.filter fun a : {a // a ∈ A} => lA a = tgtLeaf).card +
                    (Finset.univ.filter fun a : {a // a ∉ A} => lC a = tgtLeaf).card)) ≤
        (((vecX q (r + 1)).get (min j 11) : ℚ) / (SCALE_160 : ℚ)) := by
      intro tgtLeaf
      -- Evaluate the `lC` factor as `average (1 / 64) (q - j) (fun e => vecQ (v + e))`
      have hlC_eq : ∀ v : Nat,
          ((64 : ℚ) ^ (q - j))⁻¹ *
            (∑ lC : {a // a ∉ A} → Fin 64,
              vecQ (v + (Finset.univ.filter fun a : {a // a ∉ A} => lC a = tgtLeaf).card)) =
          average (1 / 64) (q - j) (fun e => vecQ (v + e)) := by
        intro v
        have h := sum_leaves_card_eq_average (ι := {a // a ∉ A}) tgtLeaf (fun e => vecQ (v + e))
        rwa [hcardC] at h
      simp_rw [hlC_eq]
      -- Group `lA` by `V = {a : {a // a ∈ A} | lA a = tgtLeaf}` via fiberwise sum over `Finset {a // a ∈ A}`
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun lA : {a // a ∈ A} → Fin 64 => Finset.univ.filter fun a => lA a = tgtLeaf)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      -- Also group `V` by `v = V.card ∈ 0..j`
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun V : Finset {a // a ∈ A} => V.card)
        (t := Finset.range (j + 1))
        (fun V _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa [hcardA] using Finset.card_le_univ V)))]
      -- Case split: `j ≤ 6` vs `7 ≤ j`!
      by_cases hj6 : j ≤ 10
      · -- Case `1 ≤ j ≤ 6`: use `localCover_sum_eq_ieLocalSum` and `BgsLocal.ieLocalSum_div_le_fUb160`!
        have hminJ : min j 11 = j := by omega
        rw [hminJ, vecX, clampedStep_get_eq q j hj1 hj6 vec]
        -- Drop `v = 0` (local prob = 0 because `i = 6` requires `lA a = tgtLeaf`!)
        rw [Finset.sum_range_succ']
        have hv0 : (∑ V ∈ Finset.univ.filter (fun V : Finset {a // a ∈ A} => V.card = 0),
            ∑ lA ∈ Finset.univ.filter (fun lA : {a // a ∈ A} → Fin 64 =>
                Finset.univ.filter (fun a => lA a = tgtLeaf) = V),
              (((D180.BGS_NK : ℚ) ^ (j + 1))⁻¹ *
                ∑ tgtRk : Fin D180.BGS_NK, ∑ rA : {a // a ∈ A} → Fin D180.BGS_NK,
                  if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                      BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (kr9 tgtRk)) (lA a, bgsUnrank (kr9 (rA a))) i
                  then (1 : ℚ) else 0) *
              average (1 / 64) (q - j) (fun e => vecQ ((Finset.univ.filter fun a => lA a = tgtLeaf).card + e))) = 0 := by
          apply Finset.sum_eq_zero; intro V hV
          have hV0 : V = ∅ := Finset.card_eq_zero.mp (Finset.mem_filter.mp hV).2
          apply Finset.sum_eq_zero; intro lA hlA
          have hlV : (Finset.univ.filter fun a => lA a = tgtLeaf) = ∅ := (Finset.mem_filter.mp hlA).2.trans hV0
          have hsum0 : (∑ tgtRk : Fin D180.BGS_NK, ∑ rA : {a // a ∈ A} → Fin D180.BGS_NK,
              if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                  BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (kr9 tgtRk)) (lA a, bgsUnrank (kr9 (rA a))) i
              then (1 : ℚ) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro tgtRk _; apply Finset.sum_eq_zero; intro rA _
            apply if_neg; intro hcov
            rcases hcov ⟨6, by decide⟩ with ⟨a, hc6⟩
            unfold BgsLocal.priorCoversReq at hc6
            simp only [lt_self_iff_false, ↓reduceDIte] at hc6
            have : a ∈ (∅ : Finset {a // a ∈ A}) := hlV ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc6.1⟩
            exact Finset.notMem_empty a this
          rw [hsum0, mul_zero, zero_mul]
        rw [hv0, add_zero, Finset.mul_sum]
        have hS : (0 : ℚ) < (SCALE_160 : ℚ) := by unfold SCALE_160 BgsLocal.SCALE_160; positivity
        have hstepV : ∀ v ∈ Finset.range j,
            ((64 : ℚ) ^ j)⁻¹ *
              (∑ V ∈ Finset.univ.filter (fun V : Finset {a // a ∈ A} => V.card = v + 1),
                ∑ lA ∈ Finset.univ.filter (fun lA : {a // a ∈ A} → Fin 64 =>
                    Finset.univ.filter (fun a => lA a = tgtLeaf) = V),
                  (((D180.BGS_NK : ℚ) ^ (j + 1))⁻¹ *
                    ∑ tgtRk : Fin D180.BGS_NK, ∑ rA : {a // a ∈ A} → Fin D180.BGS_NK,
                      if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                          BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (kr9 tgtRk)) (lA a, bgsUnrank (kr9 (rA a))) i
                      then (1 : ℚ) else 0) *
                  average (1 / 64) (q - j) (fun e => vecQ ((Finset.univ.filter fun a => lA a = tgtLeaf).card + e))) ≤
            ((wfEntry j (v + 1) : ℚ) / (SCALE_160 : ℚ)) *
              ((expShifted (binomRowUb (q - j)) vec (v + 1) : ℚ) / (SCALE_160 : ℚ)) := by
          intro v hv
          have hvj : v + 1 ≤ j := Finset.mem_range.mp hv
          have havgUb : average (1 / 64) (q - j) (fun e => vecQ ((v + 1) + e)) ≤
              (expShifted (binomRowUb (q - j)) vec (v + 1) : ℚ) / (SCALE_160 : ℚ) :=
            average_clamped_le (q - j) (v + 1) (by omega) vec (fun e => vecQ ((v + 1) + e)) (fun _ _ => le_rfl)
          have havgNn : 0 ≤ average (1 / 64) (q - j) (fun e => vecQ ((v + 1) + e)) :=
            average_nonneg (by norm_num) (by norm_num) _ (fun e => hvecQ_nn _)
          -- For each fixed `V` of size `v + 1`, the inner sum over `lA` with hit set `V` equals `localCover`!
          have hperV : ∀ V ∈ Finset.univ.filter (fun V : Finset {a // a ∈ A} => V.card = v + 1),
              (∑ lA ∈ Finset.univ.filter (fun lA : {a // a ∈ A} → Fin 64 =>
                  Finset.univ.filter (fun a => lA a = tgtLeaf) = V),
                (((D180.BGS_NK : ℚ) ^ (j + 1))⁻¹ *
                  ∑ tgtRk : Fin D180.BGS_NK, ∑ rA : {a // a ∈ A} → Fin D180.BGS_NK,
                    if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                        BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (kr9 tgtRk)) (lA a, bgsUnrank (kr9 (rA a))) i
                    then (1 : ℚ) else 0) *
                average (1 / 64) (q - j) (fun e => vecQ ((Finset.univ.filter fun a => lA a = tgtLeaf).card + e))) ≤
              (63 : ℚ) ^ (j - (v + 1)) * ((BgsLocal.fUb160 j (v + 1) : ℚ) / (SCALE_160 : ℚ)) *
                average (1 / 64) (q - j) (fun e => vecQ ((v + 1) + e)) := by
            intro V hV
            have hVcard : V.card = v + 1 := (Finset.mem_filter.mp hV).2
            have hpull :
                (∑ lA ∈ Finset.univ.filter (fun lA : {a // a ∈ A} → Fin 64 =>
                    Finset.univ.filter (fun a => lA a = tgtLeaf) = V),
                  (((D180.BGS_NK : ℚ) ^ (j + 1))⁻¹ *
                    ∑ tgtRk : Fin D180.BGS_NK, ∑ rA : {a // a ∈ A} → Fin D180.BGS_NK,
                      if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                          BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (kr9 tgtRk)) (lA a, bgsUnrank (kr9 (rA a))) i
                      then (1 : ℚ) else 0) *
                  average (1 / 64) (q - j) (fun e => vecQ ((Finset.univ.filter fun a => lA a = tgtLeaf).card + e))) =
                (((D180.BGS_NK : ℚ) ^ (j + 1))⁻¹ *
                  ∑ lA ∈ Finset.univ.filter (fun lA : {a // a ∈ A} → Fin 64 =>
                      Finset.univ.filter (fun a => lA a = tgtLeaf) = V),
                    ∑ tgtRk : Fin D180.BGS_NK, ∑ rA : {a // a ∈ A} → Fin D180.BGS_NK,
                      if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                          BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (kr9 tgtRk)) (lA a, bgsUnrank (kr9 (rA a))) i
                      then (1 : ℚ) else 0) *
                average (1 / 64) (q - j) (fun e => vecQ ((v + 1) + e)) := by
              rw [Finset.mul_sum, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro lA hlA
              rw [(Finset.mem_filter.mp hlA).2, hVcard]
            rw [hpull]
            apply mul_le_mul_of_nonneg_right _ havgNn
            -- Biject `{lA | hitSet lA = V}` with `({a // a ∈ A \ V'} → otherLeaves tgtLeaf)` where `V' = V.map val`
            let V' : Finset (Fin q) := V.image Subtype.val
            have hV'A : V' ⊆ A := by
              intro x hx; rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩; exact a.2
            have hV'card : V'.card = v + 1 := by
              rw [Finset.card_image_of_injective _ Subtype.val_injective, hVcard]
            let eLA : {lA : {a // a ∈ A} → Fin 64 // Finset.univ.filter (fun a => lA a = tgtLeaf) = V} ≃
                ({a // a ∈ A \ V'} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgtLeaf}) := {
              toFun := fun lA a => ⟨lA.1 ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩,
                Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_sdiff.mp a.2).2 (Finset.mem_image.mpr
                  ⟨⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩, by rw [← lA.2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩, rfl⟩),
                  Finset.mem_univ _⟩⟩
              invFun := fun off => ⟨fun a =>
                if h : a ∈ V then tgtLeaf
                else (off ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, fun hm => by
                  rcases Finset.mem_image.mp hm with ⟨b, hb, hba⟩
                  exact h (Subtype.ext hba ▸ hb)⟩⟩).1, by
                ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                by_cases ha : a ∈ V
                · simp [ha]
                · simp only [ha, ↓reduceDIte]
                  exact ⟨fun heq => absurd heq (Finset.mem_erase.mp (off _).2).1, False.elim⟩⟩
              left_inv := fun lA => by
                apply Subtype.ext; funext a; dsimp only
                by_cases ha : a ∈ V
                · simp only [ha, ↓reduceDIte]; rw [← lA.2] at ha; exact (Finset.mem_filter.mp ha).2.symm
                · simp [ha]
              right_inv := fun off => by
                funext a; apply Subtype.ext; dsimp only
                have hn : (⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩ : {x // x ∈ A}) ∉ V := fun hm =>
                  (Finset.mem_sdiff.mp a.2).2 (Finset.mem_image.mpr ⟨_, hm, rfl⟩)
                simp [hn]
            }
            have hsV : ∀ off (a : {a // a ∈ A}), a ∈ V → (eLA.symm off).1 a = tgtLeaf := by
              intro off a ha
              show (if h : a ∈ V then tgtLeaf else _) = tgtLeaf
              rw [dif_pos ha]
            have hsO : ∀ off (a : {a // a ∈ A}) (hm : a.1 ∈ A \ V'), a ∉ V →
                (eLA.symm off).1 a = (off ⟨a.1, hm⟩).1 := by
              intro off a hm ha
              show (if h : a ∈ V then tgtLeaf else _) = _
              rw [dif_neg ha]
            by_cases hv3 : v + 1 ≤ 3
            · -- Exact IE via `localCover_sum_eq_ieLocalSum` + `BgsLocal.ieLocalSum_div_le_fUb160`!
              have hie := localCover_sum_eq_ieLocalSum tgtLeaf A V' hV'A
              have hsumEq :
                  (∑ lA ∈ Finset.univ.filter (fun lA : {a // a ∈ A} → Fin 64 =>
                      Finset.univ.filter (fun a => lA a = tgtLeaf) = V),
                    ∑ tgtRk : Fin D180.BGS_NK, ∑ rA : {a // a ∈ A} → Fin D180.BGS_NK,
                      if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                          BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (kr9 tgtRk)) (lA a, bgsUnrank (kr9 (rA a))) i
                      then (1 : ℚ) else 0) =
                  (BgsLocal.ieLocalSum j (v + 1) : ℚ) := by
                have hQ : (BgsLocal.ieLocalSum j (v + 1) : ℚ) =
                    ((∑ tgtRk : Fin D180.BGS_NK,
                      ∑ rA : {a // a ∈ A} → Fin D180.BGS_NK,
                      ∑ off : {a // a ∈ A \ V'} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgtLeaf},
                        if ∀ i : Fin 7,
                          (∃ a : {a // a ∈ V'}, BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (kr9 tgtRk))
                              (tgtLeaf, bgsUnrank (kr9 (rA ⟨a.1, hV'A a.2⟩))) i) ∨
                          (∃ a : {a // a ∈ A \ V'}, BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (kr9 tgtRk))
                              ((off a).1, bgsUnrank (kr9 (rA ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩))) i)
                        then (1 : Nat) else 0 : Nat) : ℚ) := by
                  rw [show j = A.card from rfl, ← hV'card, ← hie]; exact Int.cast_natCast _
                rw [hQ]
                push_cast
                rw [← Finset.sum_attach (Finset.univ.filter fun lA : {a // a ∈ A} → Fin 64 =>
                      Finset.univ.filter (fun a => lA a = tgtLeaf) = V)]
                have hsubSum : (∑ lA ∈ (Finset.univ.filter fun lA : {a // a ∈ A} → Fin 64 =>
                      Finset.univ.filter (fun a => lA a = tgtLeaf) = V).attach,
                    ∑ tgtRk : Fin D180.BGS_NK, ∑ rA : {a // a ∈ A} → Fin D180.BGS_NK,
                      if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                          BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (kr9 tgtRk)) (lA.1 a, bgsUnrank (kr9 (rA a))) i
                      then (1 : ℚ) else 0) =
                    ∑ lA : {lA : {a // a ∈ A} → Fin 64 // Finset.univ.filter (fun a => lA a = tgtLeaf) = V},
                      ∑ tgtRk : Fin D180.BGS_NK, ∑ rA : {a // a ∈ A} → Fin D180.BGS_NK,
                        if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                            BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (kr9 tgtRk)) (lA.1 a, bgsUnrank (kr9 (rA a))) i
                        then (1 : ℚ) else 0 := by
                  refine Finset.sum_bij (fun x _ => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩)
                    (fun _ _ => Finset.mem_univ _)
                    (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
                    (fun y _ => ⟨⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩, Finset.mem_attach _ _, rfl⟩)
                    (fun _ _ => rfl)
                rw [hsubSum, ← Fintype.sum_equiv eLA.symm _ _ (fun _ => rfl)]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro tgtRk _
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro rA _
                apply Finset.sum_congr rfl; intro off _
                have hiff :
                    (∀ i : Fin 7, ∃ a : {a // a ∈ A},
                        BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (kr9 tgtRk)) ((eLA.symm off).1 a, bgsUnrank (kr9 (rA a))) i) ↔
                    (∀ i : Fin 7,
                      (∃ a : {a // a ∈ V'}, BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (kr9 tgtRk))
                          (tgtLeaf, bgsUnrank (kr9 (rA ⟨a.1, hV'A a.2⟩))) i) ∨
                      (∃ a : {a // a ∈ A \ V'}, BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (kr9 tgtRk))
                          ((off a).1, bgsUnrank (kr9 (rA ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩))) i)) := by
                  apply forall_congr'; intro i
                  constructor
                  · rintro ⟨a, hc⟩
                    by_cases ha : a ∈ V
                    · left
                      refine ⟨⟨a.1, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩, ?_⟩
                      rw [hsV off a ha] at hc; exact hc
                    · right
                      have haS : a.1 ∈ A \ V' := Finset.mem_sdiff.mpr ⟨a.2, fun hm => by
                        rcases Finset.mem_image.mp hm with ⟨b, hb, hba⟩
                        exact ha (Subtype.ext hba ▸ hb)⟩
                      refine ⟨⟨a.1, haS⟩, ?_⟩
                      rw [hsO off a haS ha] at hc; exact hc
                  · rintro (⟨a, hc⟩ | ⟨a, hc⟩)
                    · rcases Finset.mem_image.mp a.2 with ⟨b, hbV, hba⟩
                      refine ⟨b, ?_⟩
                      have hbe : b = ⟨a.1, hV'A a.2⟩ := Subtype.ext hba
                      rw [hsV off b hbV, hbe]; exact hc
                    · have hn : (⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩ : {x // x ∈ A}) ∉ V := fun hm =>
                        (Finset.mem_sdiff.mp a.2).2 (Finset.mem_image.mpr ⟨_, hm, rfl⟩)
                      refine ⟨⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩, ?_⟩
                      rw [hsO off _ a.2 hn]; exact hc
                split_ifs with hc1 hc2 hc2
                · rfl
                · exact absurd (hiff.mp hc1) hc2
                · exact absurd (hiff.mpr hc2) hc1
                · rfl
              rw [hsumEq]
              have hdiv := BgsLocal.ieLocalSum_div_le_fUb160 j (v + 1) hj1 hj6 (by omega) hv3 hvj
              have hpos : (0 : ℚ) < (D180.BGS_NK : ℚ) ^ (j + 1) * (63 : ℚ) ^ (j - (v + 1)) := by
                unfold D180.BGS_NK; positivity
              have hS_eq : (BgsLocal.SCALE_160 : ℚ) = (SCALE_160 : ℚ) := rfl
              rw [hS_eq] at hdiv
              rw [div_le_iff₀ hpos] at hdiv
              have hNpos : (0 : ℚ) < (D180.BGS_NK : ℚ) ^ (j + 1) := by unfold D180.BGS_NK; positivity
              rw [inv_mul_eq_div, div_le_iff₀ hNpos]
              linarith
            · -- `v + 1 > 3`: `fUb160 j (v + 1) = SCALE_160`, so RHS is `63^(j - (v + 1))` — trivial indicator `≤ 1`!
              have hf1 : BgsLocal.fUb160 j (v + 1) = SCALE_160 := by
                have : v + 1 = 4 ∨ v + 1 = 5 ∨ v + 1 = 6 ∨ v + 1 = 7 ∨ v + 1 = 8 ∨ v + 1 = 9 ∨ v + 1 = 10 := by omega
                rcases this with h | h | h | h | h | h | h <;> rw [h] <;> interval_cases j <;> rfl
              rw [hf1, div_self (ne_of_gt hS), mul_one]
              have hind : ∀ lA : {a // a ∈ A} → Fin 64,
                  (∑ tgtRk : Fin D180.BGS_NK, ∑ rA : {a // a ∈ A} → Fin D180.BGS_NK,
                    if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                        BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (kr9 tgtRk)) (lA a, bgsUnrank (kr9 (rA a))) i
                    then (1 : ℚ) else 0) ≤ (D180.BGS_NK : ℚ) ^ (j + 1) := by
                intro lA
                calc (∑ tgtRk : Fin D180.BGS_NK, ∑ rA : {a // a ∈ A} → Fin D180.BGS_NK,
                        if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                            BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (kr9 tgtRk)) (lA a, bgsUnrank (kr9 (rA a))) i
                        then (1 : ℚ) else 0)
                    ≤ ∑ _tgtRk : Fin D180.BGS_NK, ∑ _rA : {a // a ∈ A} → Fin D180.BGS_NK, (1 : ℚ) :=
                      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
                  _ = (D180.BGS_NK : ℚ) ^ (j + 1) := by
                      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcardA,
                        nsmul_eq_mul, mul_one, Nat.cast_pow]; ring
              calc ((D180.BGS_NK : ℚ) ^ (j + 1))⁻¹ *
                    (∑ lA ∈ Finset.univ.filter (fun lA : {a // a ∈ A} → Fin 64 =>
                        Finset.univ.filter (fun a => lA a = tgtLeaf) = V),
                      ∑ tgtRk : Fin D180.BGS_NK, ∑ rA : {a // a ∈ A} → Fin D180.BGS_NK,
                        if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                            BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (kr9 tgtRk)) (lA a, bgsUnrank (kr9 (rA a))) i
                        then (1 : ℚ) else 0)
                  ≤ ((D180.BGS_NK : ℚ) ^ (j + 1))⁻¹ *
                    ∑ _lA ∈ Finset.univ.filter (fun lA : {a // a ∈ A} → Fin 64 =>
                        Finset.univ.filter (fun a => lA a = tgtLeaf) = V), (D180.BGS_NK : ℚ) ^ (j + 1) :=
                    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun lA _ => hind lA) (by unfold D180.BGS_NK; positivity)
                _ = ((Finset.univ.filter (fun lA : {a // a ∈ A} → Fin 64 =>
                        Finset.univ.filter (fun a => lA a = tgtLeaf) = V)).card : ℚ) := by
                    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm (((D180.BGS_NK : ℚ) ^ (j + 1))⁻¹),
                        mul_assoc, inv_mul_cancel₀ (by unfold D180.BGS_NK; positivity), mul_one]
                _ = (63 : ℚ) ^ (j - (v + 1)) := by
                    have hc : (Finset.univ.filter (fun lA : {a // a ∈ A} → Fin 64 =>
                        Finset.univ.filter (fun a => lA a = tgtLeaf) = V)).card = 63 ^ (j - (v + 1)) := by
                      rw [← Fintype.card_subtype, Fintype.card_congr eLA, Fintype.card_fun,
                          Fintype.card_coe, Fintype.card_coe, BgsLocal.card_otherLeaves,
                          Finset.card_sdiff_of_subset hV'A, hV'card]
                    exact_mod_cast hc
          have hsumV := Finset.sum_le_sum hperV
          rw [Finset.sum_const, nsmul_eq_mul] at hsumV
          have hpowCard : (Finset.univ.filter (fun V : Finset {a // a ∈ A} => V.card = v + 1)).card =
              Nat.choose j (v + 1) := by
            rw [show (Finset.univ.filter fun V : Finset {a // a ∈ A} => V.card = v + 1) =
                Finset.powersetCard (v + 1) (Finset.univ : Finset {a // a ∈ A}) from by
              ext V; simp [Finset.mem_powersetCard]]
            rw [Finset.card_powersetCard, Finset.card_univ, hcardA]
          rw [hpowCard] at hsumV
          have h1 := mul_le_mul_of_nonneg_left hsumV (by positivity : (0 : ℚ) ≤ ((64 : ℚ) ^ j)⁻¹)
          refine h1.trans ?_
          have hbinom : ((64 : ℚ) ^ j)⁻¹ *
              ((Nat.choose j (v + 1) : ℚ) * ((63 : ℚ) ^ (j - (v + 1)) *
                ((BgsLocal.fUb160 j (v + 1) : ℚ) / (SCALE_160 : ℚ)) *
                average (1 / 64) (q - j) (fun e => vecQ ((v + 1) + e)))) =
              (binomPmf (1 / 64) j (v + 1) * ((BgsLocal.fUb160 j (v + 1) : ℚ) / (SCALE_160 : ℚ))) *
                average (1 / 64) (q - j) (fun e => vecQ ((v + 1) + e)) := by
            rw [binomPmf_1_64_eq j (v + 1) hvj]; push_cast; ring
          rw [hbinom]
          exact mul_le_mul (wfEntry_ge j (v + 1) (by omega)) havgUb havgNn
            (by unfold SCALE_160 BgsLocal.SCALE_160; positivity)
        refine (Finset.sum_le_sum hstepV).trans ?_
        have hcomb :
            (∑ v ∈ Finset.range j,
              ((wfEntry j (v + 1) : ℚ) / (SCALE_160 : ℚ)) *
                ((expShifted (binomRowUb (q - j)) vec (v + 1) : ℚ) / (SCALE_160 : ℚ))) =
            (((∑ v ∈ Finset.range j, wfEntry j (v + 1) * expShifted (binomRowUb (q - j)) vec (v + 1) : Nat) : ℚ) /
              (SCALE_160 : ℚ)) / (SCALE_160 : ℚ) := by
          rw [Nat.cast_sum, Finset.sum_div, Finset.sum_div]
          apply Finset.sum_congr rfl; intro v _; rw [Nat.cast_mul]; ring
        rw [hcomb]
        exact div_le_div_of_nonneg_right (divCeil_scale_spec _) (le_of_lt hS)
      · -- Case `7 ≤ j ≤ q`: bound local probability by `1` and use `average_add_n` + `average_clamped_le q 0`!
        have hmin7 : min j 11 = 11 := by omega
        rw [hmin7]
        have hr0 : (vecX q (r + 1)).get 11 = expShifted (binomRowUb q) vec 0 := by
          rw [vecX, vec12_get_11, clampedStepWin_v11,
              show (win11Iter q).2.r0 = binomRowUb q from (win11Iter_spec q).2 0 (by decide)]
        rw [hr0]
        -- Undo the fiberwise grouping on `lA` and bound the inner indicator probability by `1`
        have hundo :
            ((64 : ℚ) ^ j)⁻¹ *
              (∑ v ∈ Finset.range (j + 1),
                ∑ V ∈ Finset.univ.filter (fun V : Finset {a // a ∈ A} => V.card = v),
                  ∑ lA ∈ Finset.univ.filter (fun lA : {a // a ∈ A} → Fin 64 =>
                      Finset.univ.filter (fun a => lA a = tgtLeaf) = V),
                    (((D180.BGS_NK : ℚ) ^ (j + 1))⁻¹ *
                      ∑ tgtRk : Fin D180.BGS_NK, ∑ rA : {a // a ∈ A} → Fin D180.BGS_NK,
                        if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                            BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (kr9 tgtRk)) (lA a, bgsUnrank (kr9 (rA a))) i
                        then (1 : ℚ) else 0) *
                    average (1 / 64) (q - j) (fun e => vecQ ((Finset.univ.filter fun a => lA a = tgtLeaf).card + e))) =
            ((64 : ℚ) ^ j)⁻¹ *
              ∑ lA : {a // a ∈ A} → Fin 64,
                (((D180.BGS_NK : ℚ) ^ (j + 1))⁻¹ *
                  ∑ tgtRk : Fin D180.BGS_NK, ∑ rA : {a // a ∈ A} → Fin D180.BGS_NK,
                    if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                        BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (kr9 tgtRk)) (lA a, bgsUnrank (kr9 (rA a))) i
                    then (1 : ℚ) else 0) *
                average (1 / 64) (q - j) (fun e => vecQ ((Finset.univ.filter fun a => lA a = tgtLeaf).card + e)) := by
          congr 1
          rw [Finset.sum_fiberwise_of_maps_to
            (g := fun V : Finset {a // a ∈ A} => V.card)
            (t := Finset.range (j + 1))
            (fun V _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa [hcardA] using Finset.card_le_univ V)))]
          exact Finset.sum_fiberwise_of_maps_to
            (g := fun lA : {a // a ∈ A} → Fin 64 => Finset.univ.filter fun a => lA a = tgtLeaf)
            (t := Finset.univ) (fun _ _ => Finset.mem_univ _) _
        rw [hundo]
        have hle1 : ∀ lA : {a // a ∈ A} → Fin 64,
            (((D180.BGS_NK : ℚ) ^ (j + 1))⁻¹ *
              ∑ tgtRk : Fin D180.BGS_NK, ∑ rA : {a // a ∈ A} → Fin D180.BGS_NK,
                if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                    BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (kr9 tgtRk)) (lA a, bgsUnrank (kr9 (rA a))) i
                then (1 : ℚ) else 0) ≤ 1 := by
          intro lA
          have hNpos : (0 : ℚ) < (D180.BGS_NK : ℚ) ^ (j + 1) := by unfold D180.BGS_NK; positivity
          rw [inv_mul_eq_div, div_le_one hNpos]
          calc (∑ tgtRk : Fin D180.BGS_NK, ∑ rA : {a // a ∈ A} → Fin D180.BGS_NK,
                  if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                      BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (kr9 tgtRk)) (lA a, bgsUnrank (kr9 (rA a))) i
                  then (1 : ℚ) else 0)
              ≤ ∑ _tgtRk : Fin D180.BGS_NK, ∑ _rA : {a // a ∈ A} → Fin D180.BGS_NK, (1 : ℚ) :=
                Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
            _ = (D180.BGS_NK : ℚ) ^ (j + 1) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcardA,
                        nsmul_eq_mul, mul_one, Nat.cast_pow]; ring
        have hstep7 :
            ((64 : ℚ) ^ j)⁻¹ *
              (∑ lA : {a // a ∈ A} → Fin 64,
                (((D180.BGS_NK : ℚ) ^ (j + 1))⁻¹ *
                  ∑ tgtRk : Fin D180.BGS_NK, ∑ rA : {a // a ∈ A} → Fin D180.BGS_NK,
                    if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                        BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (kr9 tgtRk)) (lA a, bgsUnrank (kr9 (rA a))) i
                    then (1 : ℚ) else 0) *
                average (1 / 64) (q - j) (fun e => vecQ ((Finset.univ.filter fun a => lA a = tgtLeaf).card + e))) ≤
            ((64 : ℚ) ^ j)⁻¹ *
              ∑ lA : {a // a ∈ A} → Fin 64,
                average (1 / 64) (q - j) (fun e => vecQ ((Finset.univ.filter fun a => lA a = tgtLeaf).card + e)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum; intro lA _
          simpa using mul_le_mul_of_nonneg_right (hle1 lA)
            (average_nonneg (by norm_num) (by norm_num) _ (fun e => hvecQ_nn _))
        refine hstep7.trans ?_
        have hlA_avg := sum_leaves_card_eq_average (ι := {a // a ∈ A}) tgtLeaf
          (fun v => average (1 / 64) (q - j) (fun e => vecQ (v + e)))
        rw [hcardA] at hlA_avg
        rw [hlA_avg, average_add_n, show j + (q - j) = q by omega]
        exact average_clamped_le q 0 (by decide) vec vecQ (fun k _ => by simp [vecQ])
    have hsumT := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hperTarget t)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsumT
    calc ((64 : ℚ))⁻¹ * _ ≤ ((64 : ℚ))⁻¹ * ((64 : ℚ) * (((vecX q (r + 1)).get (min j 11) : ℚ) / (SCALE_160 : ℚ))) :=
          mul_le_mul_of_nonneg_left hsumT (by norm_num)
      _ = ((vecX q (r + 1)).get (min j 11) : ℚ) / (SCALE_160 : ℚ) := by ring

end ShrincsGolfCandidate.Bgs4.Ext2899.Ext16

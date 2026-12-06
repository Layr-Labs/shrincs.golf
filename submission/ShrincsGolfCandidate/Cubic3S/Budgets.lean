import ShrincsGolfCandidate.Cubic3S.HonestCorrect
import ShrincsGolfCandidate.Lib.BudgetsInfra

/-!
# FROZEN `Cubic3S` (`C2+`, `S = 2,851 B`) Budgets & Completeness

Proves all three budget/completeness obligations of `ShrincsGolf.Certificate` cleanly for any
`sub : Submission` with `sub.sizes = cubicSizes` satisfying `OutputRefines` and `CompRefines`
against `Cubic3S.Scheme.idealProgram` (zero imports from `Machine/*`):

1. **`submission_verificationCompressionLimit`**: `5024 * compBlocks(verify) ≤ 4121 * 2851`
   (`VERIFY_MAX_BLOCKS = 2,332 ≤ 2,338`).
2. **`submission_compressionBudgets`**:
   - `.keygen`: deterministic `395,135 ≤ 395,263 = BUDGET_KEYGEN`.
   - `.sign`: lazy-oracle exponential moment `V zSign (signIdeal (sk, msg)) ∅ ≤ 2^16` using a
     **single constant potential `U_SIGN = 62,000`**! Because all-layer `BAD_LIST` (`L0..L3`)
     records `(fl, pos >> htBitOffset fl)` on every layer failure and `htBitOffset` is strictly
     increasing (`0 < 9 < 19 < 28`), every non-skipped trial sees 100% fresh `wireHWots` queries
     at all 4 layers — eliminating the danger-attempt case and potential table completely!
3. **`submission_completeness`**: simultaneous completeness `≥ 1 - 2^-128` over all `2^256` messages
   (every key `sk`), via 3-table eager split `(Dlo, Dm, Dw)`:
   - Concentration bad event `ConcBad` (`≥ nL l / 16` bad prefixes on some layer `l`): `≤ 4 · 2^-570`.
   - Per-message `M_FTS = 2^26` exhaustion outside `ConcBad`: `≤ 2^-1000`.
   - Per-message `REJ_CAP = 11` cap exhaustion outside `ConcBad` (`12` pairwise-distinct bad blocks):
     `≤ (16/3)^12 · 2^(-35 · 12) ≤ 2^-391`.
   - Union bound over `2^256` messages: `4 · 2^-570 + 2^256 · (2^-1000 + 2^-391) ≤ 2^-128`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Budgets

set_option maxRecDepth 65536
set_option linter.constructorNameAsVariable false

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Lib.FiniteTable (Programs hQuery)
open ShrincsGolfCandidate.Lib.BudgetsInfra
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Wire
open ShrincsGolfCandidate.Cubic3S.Scheme
open scoped BigOperators ENNReal

set_option maxHeartbeats 1200000

/-! ### 1. Exact Pass Counts, `failMass`, and Per-Layer `≤ 2^-35` Rejection Tail -/

/-- Exact count of 256-bit `H_msg` answers accepted by `decodeHMsg`. -/
def HMSG_PASS : Nat :=
  HT_INST * 2 ^ PATH_BITS * N_MID ^ R_MID * N_TERM * T_GATE * Q2_HMSG * Q3_HMSG

/-- Exact count of 256-bit `H_wots` answers accepted by `decodeHWots l`. -/
def WOTS_PASS (l : Nat) : Nat := N_HTX l * htFiber l

theorem hmsg_pass_lt : HMSG_PASS < 2 ^ 256 := by decide

theorem wots_pass_lt {l : Nat} (hl : l < D_LAYERS) : WOTS_PASS l < 2 ^ 256 := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

/-- Real failure probability `1 - WOTS_PASS l / 2^256`. -/
noncomputable def fmR (l : Nat) : ℝ := ((2 ^ 256 - WOTS_PASS l : Nat) : ℝ) / (2 ^ 256 : ℝ)

theorem fmR_nonneg (l : Nat) : 0 ≤ fmR l := by unfold fmR; positivity

theorem failMass_decodeHWots_eq {l : Nat} (hl : l < D_LAYERS) :
    failMass (decodeHWots l) = ENNReal.ofReal (fmR l) := by
  rw [failMass_eq_card_subtype]
  have hsum := card_decode_none_add_some (decodeHWots l)
  rw [card_decodeHWots_some l hl] at hsum
  have hcard : Fintype.card {u : BitVec 256 // decodeHWots l u = none} = 2 ^ 256 - WOTS_PASS l := by
    unfold WOTS_PASS; omega
  rw [hcard, fmR, ENNReal.ofReal_div_of_pos (by positivity)]
  simp [ENNReal.ofReal_natCast]

theorem failMass_decodeHMsg_eq :
    failMass decodeHMsg = ENNReal.ofReal (((2 ^ 256 - HMSG_PASS : Nat) : ℝ) / (2 ^ 256 : ℝ)) := by
  rw [failMass_eq_card_subtype]
  have hsum := card_decode_none_add_some decodeHMsg
  rw [card_decodeHMsg_some] at hsum
  have hcard : Fintype.card {u : BitVec 256 // decodeHMsg u = none} = 2 ^ 256 - HMSG_PASS := by
    unfold HMSG_PASS; omega
  rw [hcard, ENNReal.ofReal_div_of_pos (by positivity)]
  simp [ENNReal.ofReal_natCast]

/-- Elementary exponential bound: `(1 - p)^M ≤ exp(-p M) ≤ (1/2)^k` whenever `k * ln 2 ≤ p * M`. -/
theorem pow_one_sub_le_half_pow {p : ℝ} {M k : Nat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hpm : (k : ℝ) * 693147181 / 1000000000 ≤ p * M) :
    (1 - p) ^ M ≤ ((1 : ℝ) / 2) ^ k := by
  have h1 : 1 - p ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p); linarith
  have h2 : (1 - p) ^ M ≤ Real.exp (-(p * M)) := by
    calc (1 - p) ^ M ≤ (Real.exp (-p)) ^ M := pow_le_pow_left₀ (by linarith) h1 M
      _ = Real.exp (M * (-p)) := (Real.exp_nat_mul (-p) M).symm
      _ = Real.exp (-(p * M)) := by ring_nf
  have hlog : Real.log 2 < 693147181 / 1000000000 := by
    have := Real.log_two_lt_d9; linarith
  have h3 : (k : ℝ) * Real.log 2 ≤ p * M := by
    calc (k : ℝ) * Real.log 2 ≤ (k : ℝ) * (693147181 / 1000000000) :=
          mul_le_mul_of_nonneg_left hlog.le (Nat.cast_nonneg k)
      _ = (k : ℝ) * 693147181 / 1000000000 := by ring
      _ ≤ p * M := hpm
  calc (1 - p) ^ M ≤ Real.exp (-(p * M)) := h2
    _ ≤ Real.exp (-((k : ℝ) * Real.log 2)) := Real.exp_le_exp.mpr (by linarith)
    _ = ((1 : ℝ) / 2) ^ k := by
        rw [show -((k : ℝ) * Real.log 2) = (k : ℝ) * Real.log (1 / 2) by
          rw [one_div, Real.log_inv]; ring]
        rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]

/-- Every HT layer's `htMaxCtr l` search fails with probability `≤ 2^-35` (`p · M > 24.953 > 35 ln 2`). -/
theorem ht_range_failR {l : Nat} (hl : l < D_LAYERS) : fmR l ^ htMaxCtr l ≤ ((1 : ℝ) / 2) ^ 35 := by
  have hlt := wots_pass_lt hl
  have hfm : fmR l = 1 - (WOTS_PASS l : ℝ) / (2 ^ 256 : ℝ) := by
    unfold fmR
    have hcast : ((2 ^ 256 - WOTS_PASS l : Nat) : ℝ) = (2 ^ 256 : ℝ) - (WOTS_PASS l : ℝ) := by
      rw [Nat.cast_sub hlt.le]; norm_num
    rw [hcast, sub_div, div_self (by positivity)]
  rw [hfm]
  apply pow_one_sub_le_half_pow (by positivity)
  · rw [div_le_one (by positivity)]; exact_mod_cast hlt.le
  · have hnat : 35 * 693147181 * 2 ^ 256 ≤ 1000000000 * WOTS_PASS l * htMaxCtr l := by
      have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    have hr : ((35 * 693147181 * 2 ^ 256 : Nat) : ℝ) ≤ ((1000000000 * WOTS_PASS l * htMaxCtr l : Nat) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hr
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by positivity)]
    norm_num at hr ⊢; linarith

theorem ht_range_fail {l : Nat} (hl : l < D_LAYERS) :
    failMass (decodeHWots l) ^ htMaxCtr l ≤ ENNReal.ofReal (((1 : ℝ) / 2) ^ 35) := by
  rw [failMass_decodeHWots_eq hl, ← ENNReal.ofReal_pow (fmR_nonneg l)]
  exact ENNReal.ofReal_le_ofReal (ht_range_failR hl)

/-! ### 2. Sign MGF Bound (`V_signIdeal_le`) via Single Constant Potential `U_SIGN = 62,000` -/

theorem zSign_eq_ofReal : zSign = ENNReal.ofReal ((2 : ℝ) ^ ((16 : ℝ) / BUDGET_SIGN)) := by
  unfold zSign COMPRESSION_TAIL_PARAMETER
  rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  simp

noncomputable def zrR : ℝ := 80000237 / 80000000

theorem zSign_le_zr : zSign ≤ ENNReal.ofReal zrR := by
  refine zSign_le_ub.trans (le_of_eq ?_)
  unfold zrR; rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

theorem zSign_pow_le (n ip fa : Nat) (s : ℝ) (hs : 0 ≤ s)
    (hexp : 16 * n * 256 ≤ (256 * ip + fa) * BUDGET_SIGN) (hroot : (2 : ℝ) ^ fa ≤ s ^ 256) :
    zSign ^ n ≤ ENNReal.ofReal (s * 2 ^ ip) := by
  have h1 : zSign ^ n = ENNReal.ofReal ((2 : ℝ) ^ ((16 : ℝ) / BUDGET_SIGN * n)) := by
    rw [zSign_eq_ofReal, ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [h1]
  apply ENNReal.ofReal_le_ofReal
  have hfrac : (2 : ℝ) ^ ((fa : ℝ) / 256) ≤ s := by
    have hx : 0 ≤ (2 : ℝ) ^ ((fa : ℝ) / 256) := by positivity
    rw [← pow_le_pow_iff_left₀ hx hs (by norm_num : (256 : ℕ) ≠ 0),
      ← Real.rpow_natCast ((2 : ℝ) ^ ((fa : ℝ) / 256)) 256, ← Real.rpow_mul (by norm_num),
      show (fa : ℝ) / 256 * ((256 : ℕ) : ℝ) = (fa : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact hroot
  calc (2 : ℝ) ^ ((16 : ℝ) / BUDGET_SIGN * n) ≤ (2 : ℝ) ^ ((ip : ℝ) + (fa : ℝ) / 256) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hc : ((16 * n * 256 : ℕ) : ℝ) ≤ (((256 * ip + fa) * BUDGET_SIGN : ℕ) : ℝ) := by exact_mod_cast hexp
        unfold BUDGET_SIGN at hc ⊢; push_cast at hc ⊢
        rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]; linarith
    _ = (2 : ℝ) ^ ip * (2 : ℝ) ^ ((fa : ℝ) / 256) := by rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ ip * s := mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = s * 2 ^ ip := mul_comm _ _

noncomputable def zFr : ℝ := (1372714166 : ℝ) / 1000000000 * 2 ^ 3

noncomputable def zTr : Nat → ℝ
  | 0 => (1369002423 : ℝ) / 1000000000 * 2 ^ 2
  | 1 => (1078760798 : ℝ) / 1000000000 * 2 ^ 4
  | 2 => (1794709076 : ℝ) / 1000000000 * 2 ^ 2
  | _ => (1610490332 : ℝ) / 1000000000 * 2 ^ 1

noncomputable def zRr : Nat → ℝ
  | 0 => (1920399214 : ℝ) / 1000000000 * 2 ^ 4
  | 1 => (1166880037 : ℝ) / 1000000000 * 2 ^ 6
  | 2 => (1041450125 : ℝ) / 1000000000 * 2 ^ 6
  | _ => (1061377228 : ℝ) / 1000000000 * 2 ^ 6

theorem zF_le : zSign ^ FTS_SIGN_BLOCKS ≤ ENNReal.ofReal zFr :=
  zSign_pow_le FTS_SIGN_BLOCKS 3 117 _ (by norm_num)
    (by unfold FTS_SIGN_BLOCKS BUDGET_SIGN; norm_num) (by norm_num)

theorem zT_le {l : Nat} (hl : l < D_LAYERS) : zSign ^ htLayerSignBlocks l ≤ ENNReal.ofReal (zTr l) := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases this with rfl | rfl | rfl | rfl
  · exact zSign_pow_le _ 2 116 _ (by norm_num) (by unfold htLayerSignBlocks BUDGET_SIGN; norm_num) (by norm_num)
  · exact zSign_pow_le _ 4 28  _ (by norm_num) (by unfold htLayerSignBlocks BUDGET_SIGN; norm_num) (by norm_num)
  · exact zSign_pow_le _ 2 216 _ (by norm_num) (by unfold htLayerSignBlocks BUDGET_SIGN; norm_num) (by norm_num)
  · exact zSign_pow_le _ 1 176 _ (by norm_num) (by unfold htLayerSignBlocks BUDGET_SIGN; norm_num) (by norm_num)

theorem zR_le {l : Nat} (hl : l < D_LAYERS) : zSign ^ htMaxCtr l ≤ ENNReal.ofReal (zRr l) := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases this with rfl | rfl | rfl | rfl
  · exact zSign_pow_le _ 4 241 _ (by norm_num) (by unfold htMaxCtr htRadix BUDGET_SIGN; norm_num) (by norm_num)
  · exact zSign_pow_le _ 6 57  _ (by norm_num) (by unfold htMaxCtr htRadix BUDGET_SIGN; norm_num) (by norm_num)
  · exact zSign_pow_le _ 6 15  _ (by norm_num) (by unfold htMaxCtr htRadix BUDGET_SIGN; norm_num) (by norm_num)
  · exact zSign_pow_le _ 6 22  _ (by norm_num) (by unfold htMaxCtr htRadix BUDGET_SIGN; norm_num) (by norm_num)

/-- Rational upper bound on the geometric search factor `p · z / (1 - (1 - p) · z)` for layer `l`. -/
noncomputable def sfR (l : Nat) : ℝ :=
  let p := (WOTS_PASS l : ℝ) / (2 ^ 256 : ℝ)
  (p * zrR) / (1 - (1 - p) * zrR)

/-- Rational upper bound on the failure tail `(1 - p)^M · z^M ≤ zRr l / 2^35`. -/
noncomputable def flR (l : Nat) : ℝ := zRr l / 2 ^ 35

theorem sfR_den_pos {l : Nat} (hl : l < D_LAYERS) :
    0 < 1 - (1 - (WOTS_PASS l : ℝ) / (2 ^ 256 : ℝ)) * zrR := by
  have hnat : (2 ^ 256 - WOTS_PASS l) * 80000237 < 2 ^ 256 * 80000000 := by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hlt := wots_pass_lt hl
  have hr : (((2 ^ 256 - WOTS_PASS l) * 80000237 : Nat) : ℝ) < ((2 ^ 256 * 80000000 : Nat) : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_mul, Nat.cast_sub hlt.le] at hr
  push_cast at hr
  unfold zrR; rw [sub_pos, one_sub_div (by positivity), ← mul_div_mul_comm, div_lt_one (by positivity)]
  norm_num at hr ⊢; linarith

theorem sfR_nonneg {l : Nat} (hl : l < D_LAYERS) : 0 ≤ sfR l := by
  unfold sfR; exact div_nonneg (by unfold zrR; positivity) (sfR_den_pos hl).le

theorem flR_nonneg (l : Nat) : 0 ≤ flR l := by
  rcases l with _ | _ | _ | n <;> (simp only [flR, zRr]; norm_num)

/-- Two-way exponential moment split for a fresh 1-block `searchLoop` followed by a continuation. -/
theorem V_searchLoop_split {β α : Type} (inputs : Nat → Query) (decode : BitVec 256 → Option β)
    (bound : Nat) (hblk : ∀ s < bound, (inputs s).blocks = 1)
    (hinj : ∀ s s', s < bound → s' < bound → inputs s = inputs s' → s = s')
    (f : Option (Nat × β) → OracleComp HashSpec α)
    (B_fail B_succ sf_ub : ENNReal)
    (hstep : zSign * ((1 - failMass decode) + failMass decode * sf_ub) ≤ sf_ub) :
    ∀ fuel ctr0, ctr0 + fuel ≤ bound →
      ∀ (c : RCache),
        (∀ s, ctr0 ≤ s → s < bound → c (inputs s) = none) →
        (∀ c', (∀ q, c' q ≠ none → c q ≠ none ∨ ∃ s, ctr0 ≤ s ∧ s < ctr0 + fuel ∧ q = inputs s) →
          V zSign (f none) c' ≤ B_fail) →
        (∀ ctr v c', ctr0 ≤ ctr → ctr < ctr0 + fuel → (∃ u, decode u = some v) →
          (∀ q, c' q ≠ none → c q ≠ none ∨ ∃ s, ctr0 ≤ s ∧ s ≤ ctr ∧ q = inputs s) →
          V zSign (f (some (ctr, v))) c' ≤ B_succ) →
        V zSign (searchLoop inputs decode fuel ctr0 >>= f) c ≤
          (zSign * failMass decode) ^ fuel * B_fail + sf_ub * B_succ := by
  intro fuel
  induction fuel with
  | zero =>
    intro ctr0 _ c _ hf _
    simp only [searchLoop, pure_bind, pow_zero, one_mul]
    exact (hf c fun q hq => Or.inl hq).trans le_self_add
  | succ fuel ih =>
    intro ctr0 hbound c hfresh hf hs
    unfold searchLoop
    rw [bind_assoc, V_query, hblk ctr0 (by omega), pow_one,
        expectedValue_ro_fresh _ _ (hfresh ctr0 le_rfl (by omega))]
    dsimp only
    have hpt : ∀ u : BitVec 256,
        V zSign ((match decode u with
          | some v => pure (some (ctr0, v))
          | none => searchLoop inputs decode fuel (ctr0 + 1)) >>= f) (c.cacheQuery (inputs ctr0) u) ≤
        if decode u = none then (zSign * failMass decode) ^ fuel * B_fail + sf_ub * B_succ
        else B_succ := by
      intro u
      cases hu : decode u with
      | some v =>
        simp only [pure_bind, show ¬ (some v = none) by simp, ↓reduceIte]
        refine hs ctr0 v _ le_rfl (by omega) ⟨u, hu⟩ fun q hq => ?_
        by_cases hqe : q = inputs ctr0
        · exact Or.inr ⟨ctr0, le_rfl, le_rfl, hqe⟩
        · left; rwa [QueryCache.cacheQuery_of_ne _ _ hqe] at hq
      | none =>
        simp only [↓reduceIte]
        apply ih (ctr0 + 1) (by omega) (c.cacheQuery (inputs ctr0) u)
        · intro s hs1 hs2
          rw [QueryCache.cacheQuery_of_ne]
          · exact hfresh s (by omega) hs2
          · intro heq; have := hinj s ctr0 hs2 (by omega) heq; omega
        · intro c' hc'
          refine hf c' fun q hq => ?_
          rcases hc' q hq with h1 | ⟨s, hs1, hs2, rfl⟩
          · by_cases hqe : q = inputs ctr0
            · exact Or.inr ⟨ctr0, le_rfl, by omega, hqe⟩
            · left; rwa [QueryCache.cacheQuery_of_ne _ _ hqe] at h1
          · exact Or.inr ⟨s, by omega, by omega, rfl⟩
        · intro ctr v c' h1 h2 hex hc'
          refine hs ctr v c' (by omega) (by omega) hex fun q hq => ?_
          rcases hc' q hq with h3 | ⟨s, hs1, hs2, rfl⟩
          · by_cases hqe : q = inputs ctr0
            · exact Or.inr ⟨ctr0, le_rfl, by omega, hqe⟩
            · left; rwa [QueryCache.cacheQuery_of_ne _ _ hqe] at h3
          · exact Or.inr ⟨s, by omega, by omega, rfl⟩
    have hev := ev_ite_le (fun u => decode u = none)
      ((zSign * failMass decode) ^ fuel * B_fail + sf_ub * B_succ) B_succ _ hpt
    rw [probEvent_not_uniform, ← failMass_eq_probEvent] at hev
    calc _
        ≤ zSign * (failMass decode * ((zSign * failMass decode) ^ fuel * B_fail + sf_ub * B_succ) +
            (1 - failMass decode) * B_succ) := mul_le_mul' le_rfl hev
      _ = (zSign * failMass decode) ^ (fuel + 1) * B_fail +
            (zSign * ((1 - failMass decode) + failMass decode * sf_ub)) * B_succ := by
          rw [pow_succ']; ring
      _ ≤ (zSign * failMass decode) ^ (fuel + 1) * B_fail + sf_ub * B_succ :=
          add_le_add le_rfl (mul_le_mul' hstep le_rfl)

/-- `sfR l` satisfies the fixed-point search-loop inequality for layer `l`. -/
theorem sfR_step {l : Nat} (hl : l < D_LAYERS) :
    zSign * ((1 - failMass (decodeHWots l)) + failMass (decodeHWots l) * ENNReal.ofReal (sfR l)) ≤
      ENNReal.ofReal (sfR l) := by
  have hlt := wots_pass_lt hl
  have hden := sfR_den_pos hl
  have hp_def : (WOTS_PASS l : ℝ) / (2 ^ 256 : ℝ) = 1 - fmR l := by
    unfold fmR
    have hcast : ((2 ^ 256 - WOTS_PASS l : Nat) : ℝ) = (2 ^ 256 : ℝ) - (WOTS_PASS l : ℝ) := by
      rw [Nat.cast_sub hlt.le]; norm_num
    rw [hcast, sub_div, div_self (by positivity)]; ring
  have hfm_le1 : fmR l ≤ 1 := by
    unfold fmR; rw [div_le_one (by positivity)]; exact_mod_cast Nat.sub_le (2 ^ 256) (WOTS_PASS l)
  have h1sub : 1 - failMass (decodeHWots l) = ENNReal.ofReal (1 - fmR l) := by
    rw [failMass_decodeHWots_eq hl, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (fmR_nonneg l)]
  rw [h1sub, failMass_decodeHWots_eq hl]
  calc zSign * (ENNReal.ofReal (1 - fmR l) + ENNReal.ofReal (fmR l) * ENNReal.ofReal (sfR l))
      ≤ ENNReal.ofReal zrR * (ENNReal.ofReal (1 - fmR l) + ENNReal.ofReal (fmR l) * ENNReal.ofReal (sfR l)) :=
        mul_le_mul' zSign_le_zr le_rfl
    _ = ENNReal.ofReal (zrR * ((1 - fmR l) + fmR l * sfR l)) := by
        rw [← ENNReal.ofReal_mul (fmR_nonneg l), ← ENNReal.ofReal_add (by linarith) (mul_nonneg (fmR_nonneg l) (sfR_nonneg hl)),
            ← ENNReal.ofReal_mul (by unfold zrR; positivity)]
    _ ≤ ENNReal.ofReal (sfR l) := by
        apply ENNReal.ofReal_le_ofReal
        unfold sfR; dsimp only; rw [hp_def, show 1 - (1 - fmR l) = fmR l by ring]
        have hden' : 0 < 1 - fmR l * zrR := by rw [hp_def] at hden; linarith
        have h1 : zrR * ((1 - fmR l) + fmR l * ((1 - fmR l) * zrR / (1 - fmR l * zrR))) * (1 - fmR l * zrR) =
            (1 - fmR l) * zrR := by
          rw [mul_assoc, add_mul, mul_assoc, div_mul_cancel₀ _ (ne_of_gt hden')]; ring
        exact ((eq_div_iff (ne_of_gt hden')).mpr h1).le

/-- Combined layer-`l` fresh attempt constants `A_UB` and `B_UB`, and constant potential `U_SIGN = 62,000`. -/
noncomputable def A_UB : ℝ :=
  zFr * sfR 0 * zTr 0 * sfR 1 * zTr 1 * sfR 2 * zTr 2 * sfR 3 * zTr 3

noncomputable def B_UB : ℝ :=
  zFr * (flR 0 + sfR 0 * zTr 0 * flR 1 + sfR 0 * zTr 0 * sfR 1 * zTr 1 * flR 2 +
         sfR 0 * zTr 0 * sfR 1 * zTr 1 * sfR 2 * zTr 2 * flR 3)

noncomputable def U_SIGN : ℝ := 62000

theorem a_ub_nonneg : 0 ≤ A_UB := by
  unfold A_UB zFr
  have := sfR_nonneg (l := 0) (by decide); have := sfR_nonneg (l := 1) (by decide)
  have := sfR_nonneg (l := 2) (by decide); have := sfR_nonneg (l := 3) (by decide)
  have : 0 ≤ zTr 0 := by norm_num [zTr]
  have : 0 ≤ zTr 1 := by norm_num [zTr]
  have : 0 ≤ zTr 2 := by norm_num [zTr]
  have : 0 ≤ zTr 3 := by norm_num [zTr]
  positivity

theorem b_ub_nonneg : 0 ≤ B_UB := by
  unfold B_UB zFr
  have := sfR_nonneg (l := 0) (by decide); have := sfR_nonneg (l := 1) (by decide)
  have := sfR_nonneg (l := 2) (by decide)
  have : 0 ≤ zTr 0 := by norm_num [zTr]
  have : 0 ≤ zTr 1 := by norm_num [zTr]
  have : 0 ≤ zTr 2 := by norm_num [zTr]
  have := flR_nonneg 0; have := flR_nonneg 1; have := flR_nonneg 2; have := flR_nonneg 3
  positivity

private theorem pass_counts_eval :
    WOTS_PASS 0 = 2499084914405613958006192548661956693388791270250469218271017713969927984 ∧
    WOTS_PASS 1 = 1984191084851490669300573142693006113267844743149413425606848519206356480 ∧
    WOTS_PASS 2 = 2037919953452966060331531897919992373974744050989048640432501988303924960 ∧
    WOTS_PASS 3 = 2029630039288104129469417182863345055647028722524619761549193729720280000 ∧
    HMSG_PASS = 1766846748842975629726544779814447750997283760982982656000000000000000000 := by
  decide

/-- Core numeric check: `A_UB + B_UB * U_SIGN ≤ U_SIGN` AND one `H_msg` step contracts `U_SIGN`
    even at maximum skip fraction `11 / 480`, AND `zrR * U_SIGN ≤ 2^16`! -/
theorem sign_pot_num_checks :
    A_UB + B_UB * U_SIGN ≤ U_SIGN ∧
    zrR * ((1 - ((HMSG_PASS : ℝ) / 2 ^ 256) * (1 - 11 / 480)) * U_SIGN +
           ((HMSG_PASS : ℝ) / 2 ^ 256) * (1 - 11 / 480) * (A_UB + B_UB * U_SIGN)) ≤ U_SIGN ∧
    zrR * U_SIGN ≤ (2 : ℝ) ^ COMPRESSION_TAIL_PARAMETER := by
  unfold A_UB B_UB U_SIGN sfR flR zFr zTr zRr zrR COMPRESSION_TAIL_PARAMETER
  rw [pass_counts_eval.1, pass_counts_eval.2.1, pass_counts_eval.2.2.1,
      pass_counts_eval.2.2.2.1, pass_counts_eval.2.2.2.2]
  norm_num

/-- Airtight cache freshness invariant for `signTryLoopMemo`:
    1. Every remaining `wireHMsg (rAt r0 j) msg` (`i ≤ j < M_FTS`) is uncached.
    2. Every `wireHWots l tree leaf ctr _ _` (`tree < 2^64, leaf < 2^htHeight l, ctr < 2^24`)
       NOT dominated by any recorded `(fl, badIdx) ∈ bl` with `l ≤ fl` is uncached! -/
def MemoCacheInv (bl : BadList) (i : Nat) (r0 : RVal) (msg : Message) (c : RCache) : Prop :=
  (∀ j, i ≤ j → j < M_FTS → c (wireHMsg (rAt r0 j) msg) = none) ∧
  (∀ l tree leaf ctr cl cr, l < D_LAYERS → tree < 2 ^ 64 → leaf < 2 ^ htHeight l → ctr < 2 ^ 24 →
    (∀ p ∈ bl, l ≤ p.1 → (tree * 2 ^ htHeight l + leaf) / 2 ^ (htBitOffset p.1 - htBitOffset l) ≠ p.2) →
    c (wireHWots l tree leaf ctr cl cr) = none)

private theorem onlyQueries_ne_tag_1_10_ftsSignM (skSeed : BitVec 128) (gd : HMsgOut) :
    OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS) (ftsSignM skSeed gd) := by
  have hguard : ∀ pos s j who idx itl st steps nd,
      OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS)
        (ftsGuardChainM pos s j who idx itl st steps nd) := by
    intro pos s j who idx itl st steps
    induction steps generalizing st with
    | zero => intro _; trivial
    | succ steps ih =>
      intro nd; unfold ftsGuardChainM
      exact onlyQueries_bind ((onlyQueries_hQuery _ _).mpr ⟨by simp [TAG_FTS_GUARD, TAG_H_MSG], by simp [TAG_FTS_GUARD, TAG_H_WOTS]⟩)
        (fun _ => ih _ _)
  have hsave : ∀ pos s j who idx cap itl sd nd,
      OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS)
        (ftsGuardWithSave pos s j who idx cap itl sd nd) := by
    intro pos s j who idx cap itl sd nd; cases sd <;> simp only [ftsGuardWithSave]
    · exact onlyQueries_bind (hguard ..) (fun _ => trivial)
    · exact onlyQueries_bind (hguard ..) (fun _ => onlyQueries_bind (hguard ..) (fun _ => trivial))
  have hmerge : ∀ pos s j who pidx cap r0 ss lt rt,
      OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS)
        (ftsMergePairM pos s j who pidx cap r0 ss lt rt) := by
    intro pos s j who pidx cap r0 ss lt rt; unfold ftsMergePairM
    exact onlyQueries_bind (hsave ..) fun _ => onlyQueries_bind (hsave ..) fun _ =>
      onlyQueries_bind ((onlyQueries_hQuery _ _).mpr ⟨by simp [TAG_FTS_NODE, TAG_H_MSG], by simp [TAG_FTS_NODE, TAG_H_WOTS]⟩)
        fun _ => trivial
  have htermO : ∀ pos who tl cw,
      OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS) (ftsTermOwnerM skSeed pos who tl cw) := by
    intro pos who tl cw; unfold ftsTermOwnerM
    have hprf : ∀ p, OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS) (hQuery (wireFtsPrf pos who p skSeed)) :=
      fun _ => (onlyQueries_hQuery _ _).mpr ⟨by simp [TAG_FTS_PRF, TAG_H_MSG], by simp [TAG_FTS_PRF, TAG_H_WOTS]⟩
    have hlf : ∀ lf g, OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS) (hQuery (wireFtsLeaf pos who lf g)) :=
      fun _ _ => (onlyQueries_hQuery _ _).mpr ⟨by simp [TAG_FTS_LEAF, TAG_H_MSG], by simp [TAG_FTS_LEAF, TAG_H_WOTS]⟩
    exact onlyQueries_bind (hprf 0) fun _ => onlyQueries_bind (hsave ..) fun _ =>
      onlyQueries_bind (hlf 0 _) fun _ => onlyQueries_bind (hsave ..) fun _ =>
      onlyQueries_bind (hlf 1 _) fun _ => onlyQueries_bind (hprf 1) fun _ =>
      onlyQueries_bind (hsave ..) fun _ => onlyQueries_bind (hlf 2 _) fun _ =>
      onlyQueries_bind (hsave ..) fun _ => onlyQueries_bind (hlf 3 _) fun _ =>
      onlyQueries_bind (hmerge ..) fun _ => onlyQueries_bind (hmerge ..) fun _ =>
      onlyQueries_bind (hmerge ..) fun ⟨_, _⟩ => by dsimp only; split <;> trivial
  have htermR : ∀ pos w15 x15 cw rem acc sv,
      OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS)
        (ftsTermRowGo skSeed pos w15 x15 cw rem acc sv) := by
    intro pos w15 x15 cw rem; induction rem with
    | zero => intro _ _; trivial
    | succ rem ih => intro _ _; unfold ftsTermRowGo; exact onlyQueries_bind (htermO ..) fun _ => ih _ _
  have hmidO : ∀ pos s who src tl cw,
      OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS) (ftsMidOwnerM pos s who src tl cw) := by
    intro pos s who src tl cw; unfold ftsMidOwnerM
    exact onlyQueries_bind (hmerge ..) fun _ => onlyQueries_bind (hmerge ..) fun _ =>
      onlyQueries_bind (hmerge ..) fun _ => onlyQueries_bind (hmerge ..) fun _ =>
      onlyQueries_bind (hmerge ..) fun _ => onlyQueries_bind (hmerge ..) fun _ =>
      onlyQueries_bind (hmerge ..) fun ⟨_, _⟩ => by dsimp only; split <;> trivial
  have hmidR : ∀ pos s wS whoT leafT src cw rem acc sv,
      OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS)
        (ftsMidRowGo pos s wS whoT leafT src cw rem acc sv) := by
    intro pos s wS whoT leafT src cw rem; induction rem with
    | zero => intro _ _; trivial
    | succ rem ih => intro _ _; unfold ftsMidRowGo; exact onlyQueries_bind (hmidO ..) fun _ => ih _ _
  have hmidG : ∀ rem src sv,
      OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS) (ftsMidRowsGo gd rem src sv) := by
    intro rem; induction rem with
    | zero => intro _ _; trivial
    | succ rem ih => intro _ _; unfold ftsMidRowsGo; exact onlyQueries_bind (hmidR ..) fun _ => ih _ _
  have hup : ∀ pos u0 lvl,
      OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS) (ftsUpperSignM pos u0 lvl) := by
    intro pos u0 lvl; unfold ftsUpperSignM
    have hnd : ∀ k b l r, OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS)
        (hQuery (wireFtsNode pos S_UPPER k 0 b l r)) :=
      fun _ _ _ _ => (onlyQueries_hQuery _ _).mpr ⟨by simp [TAG_FTS_NODE, TAG_H_MSG], by simp [TAG_FTS_NODE, TAG_H_WOTS]⟩
    exact onlyQueries_bind (hnd ..) fun _ => onlyQueries_bind (hnd ..) fun _ =>
      onlyQueries_bind (hnd ..) fun _ => onlyQueries_bind (hnd ..) fun _ =>
      onlyQueries_bind (hnd ..) fun _ => onlyQueries_bind (hnd ..) fun _ => trivial
  unfold ftsSignM
  exact onlyQueries_bind (htermR ..) fun _ => onlyQueries_bind (hmidG ..) fun _ =>
    onlyQueries_bind (hup ..) fun _ => trivial

private theorem onlyQueries_ne_tag_1_10_htLayerSignM (skSeed : BitVec 128) (l tree leaf : Nat)
    (d : WotsDigits l) :
    OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS)
      (htLayerSignM skSeed l tree leaf d) := by
  have hch : ∀ lf ci st steps nd,
      OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS)
        (wotsChainM l tree lf ci st steps nd) := by
    intro lf ci st steps; induction steps generalizing st with
    | zero => intro _; trivial
    | succ steps ih =>
      intro nd; unfold wotsChainM
      exact onlyQueries_bind ((onlyQueries_hQuery _ _).mpr ⟨by simp [TAG_WOTS_CH, TAG_H_MSG], by simp [TAG_WOTS_CH, TAG_H_WOTS]⟩)
        fun _ => ih _ _
  have hgo : ∀ lf td skp rem ci ca ep sv,
      OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS)
        (wotsLeafChainsGo skSeed l tree lf td skp rem ci ca ep sv) := by
    intro lf td skp rem; induction rem with
    | zero => intro _ _ _ _; trivial
    | succ rem ih =>
      intro ci ca ep sv; unfold wotsLeafChainsGo
      have hbody : ∀ sd cached',
          OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS)
            (match td with
             | some d' =>
               let b := htBase l ci
               let v := if h : ci < htL l then (d' ⟨ci, h⟩).val else 0
               let pre := b - 1 - v
               do
                 let mid ← wotsChainM l tree lf ci 0 pre sd
                 if skp then wotsLeafChainsGo skSeed l tree lf td skp rem (ci + 1) cached' ep (mid :: sv)
                 else do
                   let top ← wotsChainM l tree lf ci pre v mid
                   wotsLeafChainsGo skSeed l tree lf td skp rem (ci + 1) cached' (top :: ep) (mid :: sv)
             | none => do
               let top ← wotsChainM l tree lf ci 0 (htBase l ci - 1) sd
               wotsLeafChainsGo skSeed l tree lf td skp rem (ci + 1) cached' (top :: ep) sv) := by
        intro sd cached'
        cases td with
        | none => exact onlyQueries_bind (hch ..) fun _ => ih _ _ _ _
        | some d' =>
          refine onlyQueries_bind (hch ..) fun _ => ?_
          by_cases hskp : skp = true
          · rw [if_pos hskp]; exact ih _ _ _ _
          · rw [if_neg hskp]; exact onlyQueries_bind (hch ..) fun _ => ih _ _ _ _
      dsimp only
      by_cases hmod : ci % 2 = 0
      · simp only [hmod, ↓reduceIte]
        exact onlyQueries_bind ((onlyQueries_hQuery _ _).mpr ⟨by simp [TAG_WOTS_PRF, TAG_H_MSG], by simp [TAG_WOTS_PRF, TAG_H_WOTS]⟩)
          fun ans => by simp only [pure_bind]; exact hbody _ _
      · simp only [hmod, ↓reduceIte, pure_bind]; exact hbody _ _
  have hleaf : ∀ lf td skp,
      OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS)
        (htBuildLeafM skSeed l tree lf td skp) := by
    intro lf td skp; unfold htBuildLeafM
    refine onlyQueries_bind (hgo ..) fun _ => ?_
    split_ifs
    · trivial
    · exact onlyQueries_bind ((onlyQueries_hQuery _ _).mpr ⟨by simp [TAG_WOTS_PK, TAG_H_MSG], by simp [TAG_WOTS_PK, TAG_H_WOTS]⟩)
        fun _ => trivial
  have hpad : ∀ lf, OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS) (padLeafM skSeed lf) := by
    intro lf; unfold padLeafM
    exact onlyQueries_bind ((onlyQueries_hQuery _ _).mpr ⟨by simp [TAG_WOTS_PRF, TAG_H_MSG], by simp [TAG_WOTS_PRF, TAG_H_WOTS]⟩)
      fun _ => onlyQueries_bind ((onlyQueries_hQuery _ _).mpr ⟨by simp [TAG_WOTS_PK, TAG_H_MSG], by simp [TAG_WOTS_PK, TAG_H_WOTS]⟩)
        fun _ => trivial
  have hsub : ∀ tl td k b,
      OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS)
        (htSubtreeM skSeed l tree tl td k b) := by
    intro tl td k; induction k with
    | zero =>
      intro b; unfold htSubtreeM; split_ifs
      · exact onlyQueries_bind (hpad b) fun _ => trivial
      · exact onlyQueries_bind (hleaf b _ false) fun _ => trivial
    | succ k ih =>
      intro b; unfold htSubtreeM
      refine onlyQueries_bind (ih _) fun _ => onlyQueries_bind (ih _) fun _ =>
        onlyQueries_bind ((onlyQueries_hQuery _ _).mpr ⟨by simp [TAG_HT_NODE, TAG_H_MSG], by simp [TAG_HT_NODE, TAG_H_WOTS]⟩)
          fun _ => ?_
      cases tl with
      | none => trivial
      | some _ => dsimp only; split_ifs <;> trivial
  have hskip : ∀ k b,
      OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS)
        (htTreeSkipM skSeed l tree leaf d k b) := by
    intro k; induction k with
    | zero => intro b; unfold htTreeSkipM; exact onlyQueries_bind (hleaf b (some d) true) fun _ => trivial
    | succ k ih =>
      intro b; unfold htTreeSkipM; split_ifs
      · exact onlyQueries_bind (ih _) fun _ => onlyQueries_bind (hsub ..) fun _ => trivial
      · exact onlyQueries_bind (hsub ..) fun _ => onlyQueries_bind (ih _) fun _ => trivial
  unfold htLayerSignM
  split_ifs
  · unfold htTreeTopM
    refine onlyQueries_bind (hsub ..) fun _ => onlyQueries_bind (hsub ..) fun _ => ?_
    split_ifs <;> trivial
  · exact onlyQueries_bind (hskip ..) fun _ => trivial

/-- Helper: `V` across a bounded-block `OnlyQueries P` prefix `oa` followed by `f`. -/
private theorem V_bind_onlyQueries {α β : Type} (P : Query → Prop) (oa : OracleComp HashSpec α)
    (f : α → OracleComp HashSpec β) (B : Nat) (M : ENNReal) (c : RCache)
    (hP : OnlyQueries P oa) (hB : ∀ h, compBlocks h oa ≤ B)
    (hf : ∀ a c', (∀ q, c' q ≠ none → c q ≠ none ∨ P q) → V zSign (f a) c' ≤ M) :
    V zSign (oa >>= f) c ≤ zSign ^ B * M := by
  refine (V_bind_le zSign oa f c M fun ⟨a, c'⟩ hmem => ?_).trans
    (mul_le_mul' (V_of_compBlocks_le zSign one_le_zSign oa B hB c) le_rfl)
  apply hf a c'
  intro q hq
  by_contra hnot
  push_neg at hnot
  exact hq (roRun_preserves_fresh hP hnot.2 c hnot.1 (a, c') hmem)

/-- Count of positions `pos < HT_INST` skipped by a `BadList` of length `≤ 11`:
    at most `bl.length * (HT_INST / 480) ≤ 11 * 2 ^ 28`. -/
private theorem card_badSkip_le (bl : BadList) (hblL : ∀ p ∈ bl, p.1 < D_LAYERS) :
    ((Finset.range HT_INST).filter fun pos => badSkip bl pos = true).card ≤ bl.length * 2 ^ 28 := by
  induction bl with
  | nil => simp [badSkip]
  | cons p ps ih =>
    have hpL : p.1 < D_LAYERS := hblL p (List.mem_cons_self ..)
    have hpsL : ∀ q ∈ ps, q.1 < D_LAYERS := fun q hq => hblL q (List.mem_cons_of_mem _ hq)
    have hsub : ((Finset.range HT_INST).filter fun pos => badSkip (p :: ps) pos = true) ⊆
        ((Finset.range HT_INST).filter fun pos => pos / 2 ^ htBitOffset p.1 = p.2) ∪
        ((Finset.range HT_INST).filter fun pos => badSkip ps pos = true) := by
      intro pos hpos
      rw [Finset.mem_filter] at hpos
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      simp only [badSkip, List.any_cons, Bool.or_eq_true, beq_iff_eq] at hpos
      rcases hpos.2 with h1 | h2
      · exact Or.inl ⟨hpos.1, h1⟩
      · exact Or.inr ⟨hpos.1, h2⟩
    have h1 : ((Finset.range HT_INST).filter fun pos => pos / 2 ^ htBitOffset p.1 = p.2).card ≤ 2 ^ 28 := by
      have hle : ((Finset.range HT_INST).filter fun pos => pos / 2 ^ htBitOffset p.1 = p.2).card ≤ 2 ^ htBitOffset p.1 := by
        have hsub2 : ((Finset.range HT_INST).filter fun pos => pos / 2 ^ htBitOffset p.1 = p.2) ⊆
            (Finset.range (2 ^ htBitOffset p.1)).image (fun r => p.2 * 2 ^ htBitOffset p.1 + r) := by
          intro pos hpos; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hpos ⊢
          refine ⟨pos % 2 ^ htBitOffset p.1, Nat.mod_lt _ (by positivity), ?_⟩
          rw [← hpos.2, Nat.mul_comm, Nat.div_add_mod]
        exact (Finset.card_le_card hsub2).trans (Finset.card_image_le.trans (by simp))
      have hoff : htBitOffset p.1 ≤ 28 := by
        have : p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2 ∨ p.1 = 3 := by unfold D_LAYERS at hpL; omega
        rcases this with h | h | h | h <;> simp [h, htBitOffset]
      exact hle.trans (Nat.pow_le_pow_right (by decide) hoff)
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ 2 ^ 28 + ps.length * 2 ^ 28 := Nat.add_le_add h1 (ih hpsL)
      _ = (p :: ps).length * 2 ^ 28 := by simp [Nat.succ_mul]; omega

/-- Core single-constant-potential bound on `signTryLoopMemo`:
    for every `fuel`, `i + fuel ≤ M_FTS`, `bl` with `bl.length ≤ rejCnt`, `rejCnt ≤ REJ_CAP`, and
    fresh cache `c`, `V zSign (signTryLoopMemo skSeed r0 msg fuel i bl rejCnt) c ≤ ENNReal.ofReal U_SIGN`! -/
private theorem card_hmsg_filter (P : HMsgOut → Prop) [DecidablePred P] :
    Fintype.card {u : BitVec 256 // ∃ gd, decodeHMsg u = some gd ∧ P gd} =
      Fintype.card {gd : HMsgOut // P gd} * (T_GATE * Q2_HMSG * Q3_HMSG) := by
  let e : {u : BitVec 256 // ∃ gd, decodeHMsg u = some gd ∧ P gd} ≃
      {gd : HMsgOut // P gd} × HMsgFiber :=
    { toFun := fun ⟨u, hu⟩ =>
        have hs : (decodeHMsg u).isSome = true := by rcases hu with ⟨gd, h1, _⟩; simp [h1]
        let p := hmsgAcceptEquiv ⟨u, hs⟩
        have hgd : decodeHMsg u = some p.1 := hmsgAcceptEquiv_fst ⟨u, hs⟩
        (⟨p.1, by rcases hu with ⟨gd, h1, h2⟩; rw [hgd, Option.some.injEq] at h1; subst h1; exact h2⟩, p.2)
      invFun := fun ⟨⟨gd, hgd⟩, f⟩ =>
        let a := hmsgAcceptEquiv.symm (gd, f)
        ⟨a.1, ⟨gd, by have h1 := hmsgAcceptEquiv_fst a; rwa [Equiv.apply_symm_apply] at h1, hgd⟩⟩
      left_inv := fun ⟨u, hu⟩ => by
        apply Subtype.ext
        dsimp only
        have hs : (decodeHMsg u).isSome = true := by rcases hu with ⟨gd, h1, _⟩; simp [h1]
        have hl := congrArg Subtype.val (hmsgAcceptEquiv.symm_apply_apply ⟨u, hs⟩)
        simpa using hl
      right_inv := fun ⟨⟨gd, hgd⟩, f⟩ => by
        dsimp only
        have hs : (decodeHMsg (hmsgAcceptEquiv.symm (gd, f)).1).isSome = true := (hmsgAcceptEquiv.symm (gd, f)).2
        have hsub : (⟨(hmsgAcceptEquiv.symm (gd, f)).1, hs⟩ : {u : BitVec 256 // (decodeHMsg u).isSome = true}) =
            hmsgAcceptEquiv.symm (gd, f) := Subtype.ext rfl
        have hr : hmsgAcceptEquiv ⟨(hmsgAcceptEquiv.symm (gd, f)).1, hs⟩ = (gd, f) := by
          rw [hsub]; exact hmsgAcceptEquiv.apply_symm_apply (gd, f)
        rw [Prod.mk.injEq]
        exact ⟨Subtype.ext (congrArg Prod.fst hr), congrArg Prod.snd hr⟩ }
  rw [Fintype.card_congr e, Fintype.card_prod]
  simp only [HMsgFiber, Fintype.card_prod, Fintype.card_fin]
  ring

private theorem card_hmsgOut_pos (Q : Fin HT_INST → Prop) [DecidablePred Q] :
    Fintype.card {gd : HMsgOut // Q gd.pos} =
      Fintype.card {pos : Fin HT_INST // Q pos} * (2 ^ PATH_BITS * N_MID ^ R_MID * N_TERM) := by
  let e : {gd : HMsgOut // Q gd.pos} ≃
      {pos : Fin HT_INST // Q pos} × BitVec PATH_BITS × (Fin R_MID → Fin N_MID) × Fin N_TERM :=
    { toFun := fun ⟨gd, hq⟩ => (⟨gd.pos, hq⟩, gd.path53, gd.midRanks, gd.termRank)
      invFun := fun ⟨⟨pos, hq⟩, path53, midRanks, termRank⟩ => ⟨⟨pos, path53, midRanks, termRank⟩, hq⟩
      left_inv := fun ⟨⟨_, _, _, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _, _, _⟩ => rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_prod, Fintype.card_bitVec, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  ring

private theorem card_hmsg_pos (Q : Fin HT_INST → Prop) [DecidablePred Q] :
    Fintype.card {u : BitVec 256 // ∃ gd, decodeHMsg u = some gd ∧ Q gd.pos} =
      Fintype.card {pos : Fin HT_INST // Q pos} *
        (2 ^ PATH_BITS * N_MID ^ R_MID * N_TERM * T_GATE * Q2_HMSG * Q3_HMSG) := by
  rw [card_hmsg_filter (fun gd => Q gd.pos), card_hmsgOut_pos]
  ring

theorem V_signTryLoopMemo_le (skSeed : BitVec 128) (r0 : RVal) (msg : Message) :
    ∀ fuel i bl rejCnt c,
      i + fuel ≤ M_FTS →
      bl.length ≤ rejCnt →
      rejCnt ≤ REJ_CAP →
      (∀ p ∈ bl, p.1 < D_LAYERS) →
      MemoCacheInv bl i r0 msg c →
      V zSign (signTryLoopMemo skSeed r0 msg fuel i bl rejCnt) c ≤ ENNReal.ofReal U_SIGN := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ _
    simp only [signTryLoopMemo, V_pure]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by unfold U_SIGN; norm_num)
  | succ fuel ih =>
    intro i bl rejCnt c hbound hblLen hrej hblL hinv
    have hci_after_hmsg : ∀ u : BitVec 256,
        MemoCacheInv bl (i + 1) r0 msg (c.cacheQuery (wireHMsg (rAt r0 i) msg) u) := by
      intro u; refine ⟨fun j hj1 hj2 => ?_, fun l tr lf ctr cl cr hl htr hlf hctr hok => ?_⟩
      · rw [QueryCache.cacheQuery_of_ne]
        · exact hinv.1 j (by omega) hj2
        · intro heq
          have hreq := (wireHMsg_inj heq).1
          have hi_lt : i < 2 ^ 97 := lt_of_lt_of_le (by omega : i < M_FTS) (by unfold M_FTS FTS_CTR_BITS; norm_num)
          have hj_lt : j < 2 ^ 97 := lt_of_lt_of_le hj2 (by unfold M_FTS FTS_CTR_BITS; norm_num)
          have := rAt_inj_of_lt hj_lt hi_lt hreq
          omega
      · rw [QueryCache.cacheQuery_of_ne]
        · exact hinv.2 l tr lf ctr cl cr hl htr hlf hctr hok
        · intro heq; have ht := congrArg queryTag heq; simp [TAG_H_WOTS, TAG_H_MSG] at ht
    -- Non-skipped accepted `gd` bound: `ftsSignM` + 4 layers of `V_searchLoop_split`!
    have hattempt : ∀ (gd : HMsgOut) (c0 : RCache),
        badSkip bl gd.pos.val = false →
        MemoCacheInv bl (i + 1) r0 msg c0 →
        V zSign (do
          let (children, ftsS1, ftsCh, ftsAuth) ← ftsSignM skSeed gd
          let htRes ← signHtLoopE skSeed D_LAYERS gd.pos.val children [] [] [] []
          match htRes with
          | Sum.inl fl =>
              let bl' := bl ++ [(fl, gd.pos.val / 2 ^ htBitOffset fl)]
              if rejCnt + 1 > REJ_CAP then pure none
              else signTryLoopMemo skSeed r0 msg fuel (i + 1) bl' (rejCnt + 1)
          | Sum.inr res => pure (some (rAt r0 i, ftsS1, ftsCh, ftsAuth, res))) c0 ≤
        ENNReal.ofReal (A_UB + B_UB * U_SIGN) := by
      intro gd c0 hnsk hinv0
      have hpos_lt : gd.pos.val < HT_INST := gd.pos.isLt
      have htr_pos : ∀ l, gd.pos.val / 2 ^ htBitOffset l / 2 ^ htHeight l < 2 ^ 64 := fun l =>
        lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt (Nat.div_le_self _ _)
          (lt_trans hpos_lt (by unfold HT_INST; decide)))
      have hlf_pos : ∀ l < D_LAYERS, gd.pos.val / 2 ^ htBitOffset l % 2 ^ htHeight l < 2 ^ 12 := fun l hl => by
        have h1 : gd.pos.val / 2 ^ htBitOffset l % 2 ^ htHeight l < 2 ^ htHeight l := Nat.mod_lt _ (by positivity)
        have h2 : htHeight l ≤ 10 := by
          have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
          rcases this with rfl | rfl | rfl | rfl <;> decide
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
      have hctr_lt24 : ∀ l < D_LAYERS, htMaxCtr l < 2 ^ 24 := fun l hl => by
        have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
        rcases this with rfl | rfl | rfl | rfl <;> decide
      -- Define cache-history predicate `Hist k c1`: every newly cached query in `c1` outside `c0`
      -- is either tag ∉ {1, 10} or a `wireHWots` query at `gd.pos` for some layer `l' < k`!
      let Hist (k : Nat) (c1 : RCache) : Prop :=
        ∀ q, c1 q ≠ none → c0 q ≠ none ∨
          (queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS) ∨
          ∃ l' ctr' cl' cr', l' < k ∧ ctr' < htMaxCtr l' ∧
            q = wireHWots l' (gd.pos.val / 2 ^ htBitOffset l' / 2 ^ htHeight l')
                  (gd.pos.val / 2 ^ htBitOffset l' % 2 ^ htHeight l') ctr' cl' cr'
      -- Under `Hist l c1`, every `wireHWots l` query at `gd.pos` is FRESH!
      have hfresh_l : ∀ l (hl : l < D_LAYERS) c1, Hist l c1 →
          ∀ ctr < htMaxCtr l, ∀ cl cr,
            c1 (wireHWots l (gd.pos.val / 2 ^ htBitOffset l / 2 ^ htHeight l)
              (gd.pos.val / 2 ^ htBitOffset l % 2 ^ htHeight l) ctr cl cr) = none := by
        intro l hl c1 hH ctr hctr cl cr
        by_contra hne
        rcases hH _ hne with h0 | htag | ⟨l', ctr', cl', cr', hl'l, hctr', hq⟩
        · apply h0
          apply hinv0.2 l _ _ ctr cl cr hl (htr_pos l) (Nat.mod_lt _ (by positivity)) (lt_trans hctr (hctr_lt24 l hl))
          intro p hp hlp
          rw [Nat.div_add_mod']
          have hsub_off : htBitOffset l + (htBitOffset p.1 - htBitOffset l) = htBitOffset p.1 := by
            have hpL := hblL p hp
            have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
            have : p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2 ∨ p.1 = 3 := by unfold D_LAYERS at hpL; omega
            rcases ‹l = _ ∨ _› with rfl | rfl | rfl | rfl <;>
              rcases ‹p.1 = _ ∨ _› with h' | h' | h' | h' <;> simp_all [htBitOffset] <;> omega
          rw [Nat.div_div_eq_div_mul, ← pow_add, hsub_off]
          intro heq
          have hbad : badSkip bl gd.pos.val = true := by
            unfold badSkip; rw [List.any_eq_true]; exact ⟨p, hp, beq_iff_eq.mpr heq⟩
          rw [hbad] at hnsk; cases hnsk
        · exact htag.2 (by simp)
        · have hl'4 : l' < D_LAYERS := by omega
          have hinj := wireHWots_inj (by unfold D_LAYERS at hl; omega) (by unfold D_LAYERS at hl'4; omega)
            (htr_pos l) (htr_pos l') (hlf_pos l hl) (hlf_pos l' hl'4)
            (lt_trans hctr (hctr_lt24 l hl)) (lt_trans hctr' (hctr_lt24 l' hl'4)) hq
          omega
      -- Under `Hist (fl + 1) c1`, failing at layer `fl` gives `V ≤ ofReal U_SIGN`!
      have hfail_l : ∀ fl (hfl : fl < D_LAYERS) c1, Hist (fl + 1) c1 →
          V zSign (if rejCnt + 1 > REJ_CAP then pure none
            else signTryLoopMemo skSeed r0 msg fuel (i + 1)
              (bl ++ [(fl, gd.pos.val / 2 ^ htBitOffset fl)]) (rejCnt + 1)) c1 ≤ ENNReal.ofReal U_SIGN := by
        intro fl hfl c1 hH
        by_cases hcap : rejCnt + 1 > REJ_CAP
        · simp only [hcap, ↓reduceIte, V_pure]
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by unfold U_SIGN; norm_num)
        · rw [if_neg hcap]
          apply ih (i + 1) _ (rejCnt + 1) c1 (by omega) (by simp; omega) (by omega)
          · intro p hp; simp only [List.mem_append, List.mem_singleton] at hp
            rcases hp with hp | rfl; exact hblL p hp; exact hfl
          · refine ⟨fun j hj1 hj2 => ?_, fun l tr lf ctr cl cr hl htr hlf hctr hok => ?_⟩
            · by_contra hne
              rcases hH _ hne with h0 | htag | ⟨_, _, _, _, _, _, hq⟩
              · exact h0 (hinv0.1 j hj1 hj2)
              · exact htag.1 (by simp)
              · have ht := congrArg queryTag hq; simp [TAG_H_MSG, TAG_H_WOTS] at ht
            · by_contra hne
              rcases hH _ hne with h0 | htag | ⟨l', ctr', cl', cr', hl'fl, hctr', hq⟩
              · exact h0 (hinv0.2 l tr lf ctr cl cr hl htr hlf hctr (fun p hp hlp => hok p (List.mem_append_left _ hp) hlp))
              · exact htag.2 (by simp)
              · have hl'4 : l' < D_LAYERS := by omega
                have hlf12 : lf < 2 ^ 12 := by
                  have h2 : htHeight l ≤ 10 := by
                    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
                    rcases this with rfl | rfl | rfl | rfl <;> decide
                  exact lt_of_lt_of_le hlf (Nat.pow_le_pow_right (by decide) (by omega))
                have hinj := wireHWots_inj (by unfold D_LAYERS at hl; omega) (by unfold D_LAYERS at hl'4; omega)
                  htr (htr_pos l') hlf12 (hlf_pos l' hl'4) hctr (lt_trans hctr' (hctr_lt24 l' hl'4)) hq
                obtain ⟨rfl, htrEq, hlfEq, _, _, _⟩ := hinj
                have hnew := hok (fl, gd.pos.val / 2 ^ htBitOffset fl) (by simp) (by omega)
                rw [htrEq, hlfEq, Nat.div_add_mod'] at hnew
                have hsub_off : htBitOffset l + (htBitOffset fl - htBitOffset l) = htBitOffset fl := by
                  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
                  have : fl = 0 ∨ fl = 1 ∨ fl = 2 ∨ fl = 3 := by unfold D_LAYERS at hfl; omega
                  rcases ‹l = _ ∨ _› with rfl | rfl | rfl | rfl <;>
                    rcases ‹fl = _ ∨ _› with rfl | rfl | rfl | rfl <;> simp_all [htBitOffset] <;> omega
                rw [Nat.div_div_eq_div_mul, ← pow_add, hsub_off] at hnew
                exact hnew rfl
      -- Generic layer-`l` step: `V_searchLoop_split` + `V_bind_onlyQueries` for `htLayerSignM`!
      have hlayer : ∀ (l : Nat) (hl : l < D_LAYERS) (cur : Node × Node)
          (s1s oths auths : List Node) (ctrs : List Nat) (ftsS1 : Node) (ftsCh ftsAuth : List Node)
          (M_next : ℝ) (hM : 0 ≤ M_next) (c1 : RCache),
          Hist l c1 →
          (∀ (next : Node × Node) (s1s' oths' auths' : List Node) (ctrs' : List Nat) (c2 : RCache),
            Hist (l + 1) c2 →
            V zSign (do
              let htRes ← signHtLoopE skSeed (D_LAYERS - (l + 1)) (gd.pos.val / 2 ^ htBitOffset (l + 1)) next s1s' oths' auths' ctrs'
              match htRes with
              | Sum.inl fl =>
                  let bl' := bl ++ [(fl, gd.pos.val / 2 ^ htBitOffset fl)]
                  if rejCnt + 1 > REJ_CAP then pure none
                  else signTryLoopMemo skSeed r0 msg fuel (i + 1) bl' (rejCnt + 1)
              | Sum.inr res => pure (some (rAt r0 i, ftsS1, ftsCh, ftsAuth, res))) c2 ≤ ENNReal.ofReal M_next) →
          V zSign (do
            let htRes ← signHtLoopE skSeed (D_LAYERS - l) (gd.pos.val / 2 ^ htBitOffset l) cur s1s oths auths ctrs
            match htRes with
            | Sum.inl fl =>
                let bl' := bl ++ [(fl, gd.pos.val / 2 ^ htBitOffset fl)]
                if rejCnt + 1 > REJ_CAP then pure none
                else signTryLoopMemo skSeed r0 msg fuel (i + 1) bl' (rejCnt + 1)
            | Sum.inr res => pure (some (rAt r0 i, ftsS1, ftsCh, ftsAuth, res))) c1 ≤
          ENNReal.ofReal (flR l * U_SIGN + sfR l * zTr l * M_next) := by
        intro l hl cur s1s oths auths ctrs ftsS1 ftsCh ftsAuth M_next hM c1 hH1 hnext
        have hrem_eq : D_LAYERS - l = (D_LAYERS - (l + 1)) + 1 := by unfold D_LAYERS at hl ⊢; omega
        have hl_eq : D_LAYERS - ((D_LAYERS - (l + 1)) + 1) = l := by unfold D_LAYERS at hl ⊢; omega
        have hdiv_next : gd.pos.val / 2 ^ htBitOffset l / 2 ^ htHeight l = gd.pos.val / 2 ^ htBitOffset (l + 1) := by
          rw [Nat.div_div_eq_div_mul, ← pow_add]
          have hsum : htBitOffset l + htHeight l = htBitOffset (l + 1) := by
            have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
            rcases this with rfl | rfl | rfl | rfl <;> decide
          rw [hsum]
        rw [hrem_eq]; unfold signHtLoopE
        simp only [hl_eq, bind_assoc]
        have hl_eq2 : D_LAYERS - (D_LAYERS - (l + 1) + 1) = l := by unfold D_LAYERS at hl ⊢; omega
        generalize hll_gen : D_LAYERS - (D_LAYERS - (l + 1) + 1) = l_tmp
        have hl_tmp : l = l_tmp := hl_eq2.symm.trans hll_gen
        rcases hl_tmp with rfl
        have hinj : ∀ s s', s < htMaxCtr l → s' < htMaxCtr l →
            wireHWots l (gd.pos.val / 2 ^ htBitOffset l / 2 ^ htHeight l)
              (gd.pos.val / 2 ^ htBitOffset l % 2 ^ htHeight l) s cur.1 cur.2 =
            wireHWots l (gd.pos.val / 2 ^ htBitOffset l / 2 ^ htHeight l)
              (gd.pos.val / 2 ^ htBitOffset l % 2 ^ htHeight l) s' cur.1 cur.2 → s = s' := by
          intro s s' hs hs' heq
          exact (wireHWots_inj (by unfold D_LAYERS at hl; omega) (by unfold D_LAYERS at hl; omega)
            (htr_pos l) (htr_pos l) (hlf_pos l hl) (hlf_pos l hl)
            (lt_trans hs (hctr_lt24 l hl)) (lt_trans hs' (hctr_lt24 l hl)) heq).2.2.2.1
        have hsplit := V_searchLoop_split
          (fun c => wireHWots l (gd.pos.val / 2 ^ htBitOffset l / 2 ^ htHeight l)
            (gd.pos.val / 2 ^ htBitOffset l % 2 ^ htHeight l) c cur.1 cur.2)
          (decodeHWots l) (htMaxCtr l) (fun _ _ => wireHWots_blocks ..) hinj
          (fun found => match found with
            | none =>
                let bl' := bl ++ [(l, gd.pos.val / 2 ^ htBitOffset l)]
                if rejCnt + 1 > REJ_CAP then pure none
                else signTryLoopMemo skSeed r0 msg fuel (i + 1) bl' (rejCnt + 1)
            | some (ctrL, d) => do
                let (next, authL, chainsL) ← htLayerSignM skSeed l
                  (gd.pos.val / 2 ^ htBitOffset l / 2 ^ htHeight l)
                  (gd.pos.val / 2 ^ htBitOffset l % 2 ^ htHeight l) d
                let i1 := Scheme.wotsStep1Idx l d
                let htRes ← signHtLoopE skSeed (D_LAYERS - (l + 1)) (gd.pos.val / 2 ^ htBitOffset (l + 1)) next
                  (s1s ++ [chainsL.getD i1 0]) (oths ++ removeAt i1 chainsL) (auths ++ authL) (ctrL :: ctrs)
                match htRes with
                | Sum.inl fl =>
                    let bl' := bl ++ [(fl, gd.pos.val / 2 ^ htBitOffset fl)]
                    if rejCnt + 1 > REJ_CAP then pure none
                    else signTryLoopMemo skSeed r0 msg fuel (i + 1) bl' (rejCnt + 1)
                | Sum.inr res => pure (some (rAt r0 i, ftsS1, ftsCh, ftsAuth, res)))
          (ENNReal.ofReal U_SIGN) (ENNReal.ofReal (zTr l * M_next)) (ENNReal.ofReal (sfR l))
          (sfR_step hl) (htMaxCtr l) 0 (by omega) c1
          (fun s _ hsb => hfresh_l l hl c1 hH1 s hsb cur.1 cur.2)
          (fun c' hc' => hfail_l l hl c' fun q hq => by
            rcases hc' q hq with h1 | ⟨s, _, hs, rfl⟩
            · rcases hH1 q h1 with h0 | htag | ⟨l', ctr', cl', cr', hl'l, hctr', hq'⟩
              · exact Or.inl h0
              · exact Or.inr (Or.inl htag)
              · exact Or.inr (Or.inr ⟨l', ctr', cl', cr', by omega, hctr', hq'⟩)
            · exact Or.inr (Or.inr ⟨l, s, cur.1, cur.2, by omega, by omega, rfl⟩))
          (fun ctr d c' _ hctr ⟨u, hu⟩ hc' => by
            have hd : ValidWots l d := by
              unfold decodeHWots at hu; dsimp only at hu
              split_ifs at hu with _ hv <;> cases hu; exact hv
            have hH2 : Hist (l + 1) c' := fun q hq => by
              rcases hc' q hq with h1 | ⟨s, _, hs, rfl⟩
              · rcases hH1 q h1 with h0 | htag | ⟨l', ctr', cl', cr', hl'l, hctr', hq'⟩
                · exact Or.inl h0
                · exact Or.inr (Or.inl htag)
                · exact Or.inr (Or.inr ⟨l', ctr', cl', cr', by omega, hctr', hq'⟩)
              · exact Or.inr (Or.inr ⟨l, s, cur.1, cur.2, by omega, by omega, rfl⟩)
            have htree3 : l = 3 → gd.pos.val / 2 ^ htBitOffset l / 2 ^ htHeight l = 0 := by
              rintro rfl; change gd.pos.val / 2 ^ 28 / 2 ^ 9 = 0; unfold HT_INST at hpos_lt; omega
            have hleaf3 : l = 3 → gd.pos.val / 2 ^ htBitOffset l % 2 ^ htHeight l < htN 3 := by
              rintro rfl; change gd.pos.val / 2 ^ 28 % 2 ^ 9 < 480; unfold HT_INST at hpos_lt; omega
            refine (V_bind_onlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS)
              (htLayerSignM skSeed l (gd.pos.val / 2 ^ htBitOffset l / 2 ^ htHeight l)
                (gd.pos.val / 2 ^ htBitOffset l % 2 ^ htHeight l) d)
              _ (htLayerSignBlocks l) (ENNReal.ofReal M_next) c'
              (onlyQueries_ne_tag_1_10_htLayerSignM skSeed l _ _ d)
              (fun h => (compBlocks_htLayerSignM h skSeed l _ _ hl hleaf3 htree3 d hd).le)
              (fun res c2 hc2 => hnext res.1 _ _ _ _ c2 fun q hq => by
                rcases hc2 q hq with h1 | htag
                · exact hH2 q h1
                · exact Or.inr (Or.inl htag))).trans ?_
            rw [ENNReal.ofReal_mul (by rcases l with _ | _ | _ | n <;> (simp only [zTr]; norm_num))]
            exact mul_le_mul' (zT_le hl) le_rfl)
        refine (le_of_eq (congrArg (fun p => V zSign p c1) ?_)).trans (hsplit.trans ?_)
        · congr 1; funext found; cases found <;> simp only [pure_bind, bind_assoc, hdiv_next]
        have hfl_pow : (zSign * failMass (decodeHWots l)) ^ htMaxCtr l ≤ ENNReal.ofReal (flR l) := by
          rw [mul_pow]
          calc zSign ^ htMaxCtr l * failMass (decodeHWots l) ^ htMaxCtr l
              ≤ ENNReal.ofReal (zRr l) * ENNReal.ofReal (((1 : ℝ) / 2) ^ 35) :=
                mul_le_mul' (zR_le hl) (ht_range_fail hl)
            _ = ENNReal.ofReal (flR l) := by
                rw [← ENNReal.ofReal_mul (by rcases l with _ | _ | _ | n <;> (simp only [zRr]; norm_num))]
                congr 1; unfold flR; ring
        have hsf_mul : ENNReal.ofReal (sfR l) * ENNReal.ofReal (zTr l * M_next) =
            ENNReal.ofReal (sfR l * zTr l * M_next) := by
          rw [← ENNReal.ofReal_mul (sfR_nonneg hl)]; ring_nf
        have hfl_mul : ENNReal.ofReal (flR l) * ENNReal.ofReal U_SIGN =
            ENNReal.ofReal (flR l * U_SIGN) := by
          rw [← ENNReal.ofReal_mul (flR_nonneg l)]
        calc (zSign * failMass (decodeHWots l)) ^ htMaxCtr l * ENNReal.ofReal U_SIGN +
              ENNReal.ofReal (sfR l) * ENNReal.ofReal (zTr l * M_next)
            ≤ ENNReal.ofReal (flR l) * ENNReal.ofReal U_SIGN + ENNReal.ofReal (sfR l * zTr l * M_next) := by
              rw [hsf_mul]; exact add_le_add (mul_le_mul' hfl_pow le_rfl) le_rfl
          _ = ENNReal.ofReal (flR l * U_SIGN + sfR l * zTr l * M_next) := by
              rw [hfl_mul, ← ENNReal.ofReal_add (mul_nonneg (flR_nonneg l) (by unfold U_SIGN; norm_num))
                (mul_nonneg (mul_nonneg (sfR_nonneg hl) (by rcases l with _ | _ | _ | n <;> (simp only [zTr]; norm_num))) hM)]
      -- Chain `ftsSignM` + layers `0, 1, 2, 3`!
      set M3 : ℝ := flR 3 * U_SIGN + sfR 3 * zTr 3 * 1
      set M2 : ℝ := flR 2 * U_SIGN + sfR 2 * zTr 2 * M3
      set M1 : ℝ := flR 1 * U_SIGN + sfR 1 * zTr 1 * M2
      set M0 : ℝ := flR 0 * U_SIGN + sfR 0 * zTr 0 * M1
      have hM3 : 0 ≤ M3 := add_nonneg (mul_nonneg (flR_nonneg 3) (by unfold U_SIGN; norm_num))
        (mul_nonneg (mul_nonneg (sfR_nonneg (by decide)) (by norm_num [zTr])) zero_le_one)
      have hM2 : 0 ≤ M2 := add_nonneg (mul_nonneg (flR_nonneg 2) (by unfold U_SIGN; norm_num))
        (mul_nonneg (mul_nonneg (sfR_nonneg (by decide)) (by norm_num [zTr])) hM3)
      have hM1 : 0 ≤ M1 := add_nonneg (mul_nonneg (flR_nonneg 1) (by unfold U_SIGN; norm_num))
        (mul_nonneg (mul_nonneg (sfR_nonneg (by decide)) (by norm_num [zTr])) hM2)
      have hM0 : 0 ≤ M0 := add_nonneg (mul_nonneg (flR_nonneg 0) (by unfold U_SIGN; norm_num))
        (mul_nonneg (mul_nonneg (sfR_nonneg (by decide)) (by norm_num [zTr])) hM1)
      have hfts_bind : V zSign (do
          let (children, ftsS1, ftsCh, ftsAuth) ← ftsSignM skSeed gd
          let htRes ← signHtLoopE skSeed D_LAYERS gd.pos.val children [] [] [] []
          match htRes with
          | Sum.inl fl =>
              let bl' := bl ++ [(fl, gd.pos.val / 2 ^ htBitOffset fl)]
              if rejCnt + 1 > REJ_CAP then pure none
              else signTryLoopMemo skSeed r0 msg fuel (i + 1) bl' (rejCnt + 1)
          | Sum.inr res => pure (some (rAt r0 i, ftsS1, ftsCh, ftsAuth, res))) c0 ≤
          zSign ^ FTS_SIGN_BLOCKS * ENNReal.ofReal M0 :=
        V_bind_onlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS)
          (ftsSignM skSeed gd) _ FTS_SIGN_BLOCKS (ENNReal.ofReal M0) c0
          (onlyQueries_ne_tag_1_10_ftsSignM skSeed gd)
          (fun h => (compBlocks_ftsSignM h skSeed gd).le)
          (fun ftsOut c1 hc1 => by
            rcases ftsOut with ⟨children, ftsS1, ftsCh, ftsAuth⟩
            have hH0 : Hist 0 c1 := fun q hq => by rcases hc1 q hq with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
            have hstart := hlayer 0 (by decide) children [] [] [] [] ftsS1 ftsCh ftsAuth M1 hM1 c1 hH0
              fun n1 s1 o1 a1 ct1 c2 hH1 =>
                hlayer 1 (by decide) n1 s1 o1 a1 ct1 ftsS1 ftsCh ftsAuth M2 hM2 c2 hH1
                  fun n2 s2 o2 a2 ct2 c3 hH2 =>
                    hlayer 2 (by decide) n2 s2 o2 a2 ct2 ftsS1 ftsCh ftsAuth M3 hM3 c3 hH2
                      fun n3 s3 o3 a3 ct3 c4 hH3 =>
                        hlayer 3 (by decide) n3 s3 o3 a3 ct3 ftsS1 ftsCh ftsAuth 1 zero_le_one c4 hH3
                          fun _ _ _ _ _ _ _ => by simp [D_LAYERS, signHtLoopE, V_pure]
            simpa only [htBitOffset, pow_zero, Nat.div_one, Nat.sub_zero] using hstart)
      refine hfts_bind.trans ?_
      calc zSign ^ FTS_SIGN_BLOCKS * ENNReal.ofReal M0
          ≤ ENNReal.ofReal zFr * ENNReal.ofReal M0 := mul_le_mul' zF_le le_rfl
        _ = ENNReal.ofReal (zFr * M0) := (ENNReal.ofReal_mul (by unfold zFr; norm_num)).symm
        _ = ENNReal.ofReal (A_UB + B_UB * U_SIGN) := by congr 1; dsimp only [M0, M1, M2, M3]; unfold A_UB B_UB; ring
    -- Step 2: peel off `wireHMsg (rAt r0 i) msg`!
    unfold signTryLoopMemo
    rw [V_query, wireHMsg_blocks, pow_one, expectedValue_ro_fresh _ _ (hinv.1 i le_rfl (by omega))]
    let GoodNS : BitVec 256 → Prop := fun u =>
      match decodeHMsg u with
      | some gd => badSkip bl gd.pos.val = false
      | none => False
    haveI : DecidablePred GoodNS := fun u => by
      dsimp only [GoodNS]; cases decodeHMsg u <;> infer_instance
    have hpt : ∀ u : BitVec 256,
        V zSign (match decodeHMsg u with
          | none => signTryLoopMemo skSeed r0 msg fuel (i + 1) bl rejCnt
          | some gd =>
              if badSkip bl gd.pos.val then
                signTryLoopMemo skSeed r0 msg fuel (i + 1) bl rejCnt
              else do
                let (children, ftsS1, ftsCh, ftsAuth) ← ftsSignM skSeed gd
                let htRes ← signHtLoopE skSeed D_LAYERS gd.pos.val children [] [] [] []
                match htRes with
                | Sum.inl fl =>
                    let bl' := bl ++ [(fl, gd.pos.val / 2 ^ htBitOffset fl)]
                    if rejCnt + 1 > REJ_CAP then pure none
                    else signTryLoopMemo skSeed r0 msg fuel (i + 1) bl' (rejCnt + 1)
                | Sum.inr res => pure (some (rAt r0 i, ftsS1, ftsCh, ftsAuth, res)))
          (c.cacheQuery (wireHMsg (rAt r0 i) msg) u) ≤
        if GoodNS u then ENNReal.ofReal (A_UB + B_UB * U_SIGN) else ENNReal.ofReal U_SIGN := by
      intro u
      cases hu : decodeHMsg u with
      | none =>
        have hng : ¬ GoodNS u := by simp [GoodNS, hu]
        rw [if_neg hng]
        exact ih (i + 1) bl rejCnt _ (by omega) hblLen hrej hblL (hci_after_hmsg u)
      | some gd =>
        dsimp only
        by_cases hsk : badSkip bl gd.pos.val = true
        · have hng : ¬ GoodNS u := by simp [GoodNS, hu, hsk]
          rw [if_pos hsk, if_neg hng]
          exact ih (i + 1) bl rejCnt _ (by omega) hblLen hrej hblL (hci_after_hmsg u)
        · have hnsk : badSkip bl gd.pos.val = false := Bool.eq_false_iff.mpr hsk
          have hg : GoodNS u := by simp [GoodNS, hu, hnsk]
          rw [if_neg hsk, if_pos hg]
          exact hattempt gd _ hnsk (hci_after_hmsg u)
    have hev := ev_ite_le GoodNS (ENNReal.ofReal (A_UB + B_UB * U_SIGN)) (ENNReal.ofReal U_SIGN) _ hpt
    rw [probEvent_not_uniform] at hev
    -- Lower bound `Pr[GoodNS] ≥ (HMSG_PASS / 2^256) * (1 - 11 / 480)`!
    have hpr_lb : ENNReal.ofReal (((HMSG_PASS : ℝ) / 2 ^ 256) * (1 - 11 / 480)) ≤
        Pr[GoodNS | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
      rw [probEvent_uniformSample, card_bitVec_any, Nat.cast_pow, Nat.cast_ofNat]
      -- Count `{u // GoodNS u}` via `card_hmsg_pos`!
      have hcard_good : Fintype.card {u : BitVec 256 // GoodNS u} =
          Fintype.card {pos : Fin HT_INST // badSkip bl pos.val = false} *
            (2 ^ PATH_BITS * N_MID ^ R_MID * N_TERM * T_GATE * Q2_HMSG * Q3_HMSG) := by
        have heq : Fintype.card {u : BitVec 256 // GoodNS u} =
            Fintype.card {u : BitVec 256 // ∃ gd, decodeHMsg u = some gd ∧ badSkip bl gd.pos.val = false} :=
          Fintype.card_congr (Equiv.subtypeEquivRight fun u => by
            dsimp only [GoodNS]
            cases hd : decodeHMsg u with
            | none => simp
            | some gd => simp)
        rw [heq]
        exact card_hmsg_pos (fun pos => badSkip bl pos.val = false)
      have hpos_ge : 469 * 2 ^ 28 ≤ Fintype.card {pos : Fin HT_INST // badSkip bl pos.val = false} := by
        have hsum : Fintype.card {pos : Fin HT_INST // badSkip bl pos.val = false} +
            Fintype.card {pos : Fin HT_INST // badSkip bl pos.val = true} = HT_INST := by
          have := Fintype.card_subtype_compl (fun pos : Fin HT_INST => badSkip bl pos.val = false)
          rw [Fintype.card_fin] at this
          have hbe : Fintype.card {pos : Fin HT_INST // ¬ badSkip bl pos.val = false} =
              Fintype.card {pos : Fin HT_INST // badSkip bl pos.val = true} :=
            Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
          have hle : Fintype.card {pos : Fin HT_INST // badSkip bl pos.val = false} ≤ HT_INST := by
            simpa [Fintype.card_fin] using Fintype.card_subtype_le (fun pos : Fin HT_INST => badSkip bl pos.val = false)
          omega
        have hbad_eq : Fintype.card {pos : Fin HT_INST // badSkip bl pos.val = true} =
            ((Finset.range HT_INST).filter fun pos => badSkip bl pos = true).card := by
          rw [Fintype.card_subtype]
          refine Finset.card_bij (fun a _ => a.val) (fun a ha => ?_) (fun _ _ _ _ h => Fin.ext h) (fun b hb => ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at ha ⊢
            exact ⟨a.isLt, ha⟩
          · simp only [Finset.mem_filter, Finset.mem_range] at hb
            exact ⟨⟨b, hb.1⟩, by simp [hb.2], rfl⟩
        have hbad_le := card_badSkip_le bl hblL
        have hbl11 : bl.length ≤ 11 := by unfold REJ_CAP at hrej; omega
        have hht : HT_INST = 480 * 2 ^ 28 := by decide
        omega
      have hnat_lb : 469 * 2 ^ 28 * (2 ^ PATH_BITS * N_MID ^ R_MID * N_TERM * T_GATE * Q2_HMSG * Q3_HMSG) ≤
          Fintype.card {u : BitVec 256 // GoodNS u} := by
        rw [hcard_good]; exact Nat.mul_le_mul_right _ hpos_ge
      have hreal_eq : ((HMSG_PASS : ℝ) / 2 ^ 256) * (1 - 11 / 480) =
          ((469 * 2 ^ 28 * (2 ^ PATH_BITS * N_MID ^ R_MID * N_TERM * T_GATE * Q2_HMSG * Q3_HMSG) : Nat) : ℝ) / (2 ^ 256 : ℝ) := by
        unfold HMSG_PASS
        rw [show HT_INST = 480 * 2 ^ 28 by decide]
        push_cast; ring
      rw [hreal_eq, ENNReal.ofReal_div_of_pos (by positivity)]
      simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      have hfin_eq : (Finset.univ.filter fun u : BitVec 256 => GoodNS u).card =
          Fintype.card {u : BitVec 256 // GoodNS u} := (Fintype.card_subtype GoodNS).symm
      rw [hfin_eq]
      exact ENNReal.div_le_div_right (by exact_mod_cast hnat_lb) _
    -- Combine `hev` + monotonicity in `Pr[GoodNS]` + `sign_pot_num_checks`!
    set pR : ℝ := ((HMSG_PASS : ℝ) / 2 ^ 256) * (1 - 11 / 480)
    have hpR_nn : 0 ≤ pR := by dsimp only [pR]; positivity
    have hpR_le1 : pR ≤ 1 := by
      dsimp only [pR]
      have h1 : (HMSG_PASS : ℝ) / 2 ^ 256 ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hmsg_pass_lt.le
      nlinarith
    have hA_le_U : A_UB + B_UB * U_SIGN ≤ U_SIGN := sign_pot_num_checks.1
    have hA_nn : 0 ≤ A_UB + B_UB * U_SIGN := add_nonneg a_ub_nonneg (mul_nonneg b_ub_nonneg (by unfold U_SIGN; norm_num))
    have hP_le1 : Pr[GoodNS | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤ 1 := probEvent_le_one
    set P := Pr[GoodNS | ($ᵗ BitVec 256 : ProbComp (BitVec 256))]
    have hlin : P * ENNReal.ofReal (A_UB + B_UB * U_SIGN) + (1 - P) * ENNReal.ofReal U_SIGN ≤
        ENNReal.ofReal (pR * (A_UB + B_UB * U_SIGN) + (1 - pR) * U_SIGN) := by
      have hP_real : P = ENNReal.ofReal P.toReal := (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hP_le1)).symm
      have hp_le_P : pR ≤ P.toReal := by
        have := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top hP_le1) hpr_lb
        rwa [ENNReal.toReal_ofReal hpR_nn] at this
      have hP_to1 : P.toReal ≤ 1 := by
        have := ENNReal.toReal_mono ENNReal.one_ne_top hP_le1; simpa using this
      rw [hP_real, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by linarith),
          ← ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg hA_nn) (mul_nonneg (by linarith) (by unfold U_SIGN; norm_num))]
      apply ENNReal.ofReal_le_ofReal
      nlinarith
    calc zSign * expectedValue ($ᵗ BitVec 256) _
        ≤ zSign * (P * ENNReal.ofReal (A_UB + B_UB * U_SIGN) + (1 - P) * ENNReal.ofReal U_SIGN) :=
          mul_le_mul' le_rfl hev
      _ ≤ ENNReal.ofReal zrR * ENNReal.ofReal (pR * (A_UB + B_UB * U_SIGN) + (1 - pR) * U_SIGN) :=
          mul_le_mul' zSign_le_zr hlin
      _ = ENNReal.ofReal (zrR * ((1 - pR) * U_SIGN + pR * (A_UB + B_UB * U_SIGN))) := by
          rw [← ENNReal.ofReal_mul (by unfold zrR; positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal U_SIGN := ENNReal.ofReal_le_ofReal sign_pot_num_checks.2.1

/-- **Main Ideal Sign MGF Theorem (`V_signIdeal_le`)**:
    For every `sk` and `msg`, `V zSign (signIdeal (sk, msg)) ∅ ≤ 2 ^ 16`! -/
theorem V_signIdeal_le (sk : SecretKey) (msg : Message) :
    V zSign (signIdeal (sk, msg)) ∅ ≤ (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER := by
  unfold signIdeal
  rw [V_query, wirePrfMsg_blocks, pow_one, expectedValue_ro_fresh _ _ rfl]
  have hpt : ∀ u : BitVec 256,
      V zSign (do
        let found ← signTryLoopMemo (skSeedOf sk) (rOfAns u) msg M_FTS 0 [] 0
        pure (found.map packSignRes))
        ((∅ : RCache).cacheQuery (wirePrfMsg (skPrfOf sk) msg) u) ≤ ENNReal.ofReal U_SIGN := by
    intro u
    have hmap : (do
        let found ← signTryLoopMemo (skSeedOf sk) (rOfAns u) msg M_FTS 0 [] 0
        pure (found.map packSignRes)) =
        (Option.map packSignRes) <$> signTryLoopMemo (skSeedOf sk) (rOfAns u) msg M_FTS 0 [] 0 := by
      rw [map_eq_bind_pure_comp]; rfl
    rw [hmap, V_map]
    apply V_signTryLoopMemo_le (skSeedOf sk) (rOfAns u) msg M_FTS 0 [] 0 _ (by omega) le_rfl (by decide) (by simp)
    refine ⟨fun j _ _ => ?_, fun l tr lf ctr cl cr _ _ _ _ _ => ?_⟩
    · rw [QueryCache.cacheQuery_of_ne]
      · rfl
      · intro heq; have ht := congrArg queryTag heq; simp [TAG_H_MSG, TAG_PRF_MSG] at ht
    · rw [QueryCache.cacheQuery_of_ne]
      · rfl
      · intro heq; have ht := congrArg queryTag heq; simp [TAG_H_WOTS, TAG_PRF_MSG] at ht
  calc zSign * expectedValue ($ᵗ BitVec 256) _
      ≤ ENNReal.ofReal zrR * ENNReal.ofReal U_SIGN :=
        mul_le_mul' zSign_le_zr (expectedValue_le_of_le _ hpt)
    _ = ENNReal.ofReal (zrR * U_SIGN) := (ENNReal.ofReal_mul (by unfold zrR; positivity)).symm
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ COMPRESSION_TAIL_PARAMETER) :=
        ENNReal.ofReal_le_ofReal sign_pot_num_checks.2.2
    _ = (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER := by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

/-! ### 3. Submission-Parametric Refinement Contracts & Compression Budgets -/

/-- Output refinement contract between a concrete `Submission` and `Cubic3S.Scheme.idealProgram`. -/
def OutputRefines (sub : Submission) (hs : sub.sizes = cubicSizes) : Prop :=
  ∀ (h : Hash) (p : Program) (inp : Input sub.sizes p),
    (evalWithAnswerFn h (sub.run p inp)).output =
      Option.map (cast (congrArg (fun s => Output s p) hs.symm))
        (evalWithAnswerFn h (idealProgram p (cast (congrArg (fun s => Input s p) hs) inp)))

/-- Compression-block refinement contract between a concrete `Submission` and `idealProgram`. -/
def CompRefines (sub : Submission) (hs : sub.sizes = cubicSizes) : Prop :=
  ∀ (h : Hash) (p : Program) (inp : Input sub.sizes p),
    (evalWithAnswerFn h (sub.run p inp)).compressions =
      compBlocks h (idealProgram p (cast (congrArg (fun s => Input s p) hs) inp))

private theorem outputRefines_rfl {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines ⟨cubicSizes, layout, image⟩ rfl)
    (h : Hash) (p : Program) (inp : Input cubicSizes p) :
    (evalWithAnswerFn h (Submission.run ⟨cubicSizes, layout, image⟩ p inp)).output =
      evalWithAnswerFn h (idealProgram p inp) :=
  (href h p inp).trans (by
    change Option.map id (evalWithAnswerFn h (idealProgram p inp)) = _
    exact congrFun Option.map_id _)

private theorem moment_of_bound (lambda budget count : Nat) (hpos : 0 < budget) (hle : count ≤ budget) :
    (2 : ENNReal) ^ ((lambda : ℝ) * count / budget) ≤ (2 : ENNReal) ^ lambda := by
  rw [← ENNReal.rpow_natCast]
  apply ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
  apply (div_le_iff₀ (by exact_mod_cast hpos : (0 : ℝ) < budget)).mpr
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (Nat.cast_nonneg lambda)

/-- **Verification Compression Limit (`submission_verificationCompressionLimit`)**:
    `5024 * compBlocks(verify) ≤ 4121 * 2851` (`2,332 ≤ 2,338`). -/
theorem submission_verificationCompressionLimit (sub : Submission) (hs : sub.sizes = cubicSizes)
    (hcomp : CompRefines sub hs) : sub.VerificationCompressionLimit := by
  cases sub; dsimp only at hs; subst hs
  intro h input
  rw [hcomp h .verify input]
  have hle : compBlocks h (verifyIdeal input) ≤ VERIFY_MAX_BLOCKS :=
    compBlocks_verifyIdeal_le h input
  exact le_trans (Nat.mul_le_mul_left VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR hle) verify_blocks_le

private theorem evalWithAnswerFn_honest_keygen_comp (sub : Submission) (hs : sub.sizes = cubicSizes)
    (hcomp : CompRefines sub hs) (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (sub.honest sk msg)).compressions .keygen = KEYGEN_BLOCKS := by
  rcases sub with ⟨sizes, layout, image⟩; dsimp only at hs; subst hs
  let sub0 : Submission := ⟨cubicSizes, layout, image⟩
  have hk : (evalWithAnswerFn h (sub0.run .keygen sk)).compressions = KEYGEN_BLOCKS := by
    rw [hcomp h .keygen sk]; exact compBlocks_keygenIdeal h sk
  change (evalWithAnswerFn h (sub0.honest sk msg)).compressions .keygen = KEYGEN_BLOCKS
  unfold Submission.honest
  rw [evalWithAnswerFn_bind]
  generalize hkg : evalWithAnswerFn h (sub0.run .keygen sk) = kgRes
  rw [hkg] at hk
  cases kgRes.output with
  | none => simp [hk]
  | some pk =>
    dsimp only; rw [evalWithAnswerFn_bind]
    cases (evalWithAnswerFn h (sub0.run .sign (sk, msg))).output with
    | none => simp [hk]
    | some sig => dsimp only; rw [evalWithAnswerFn_bind]; simp [hk]

private theorem evalWithAnswerFn_honest_sign_comp (sub : Submission) (hs : sub.sizes = cubicSizes)
    (href : OutputRefines sub hs) (hcomp : CompRefines sub hs) (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (sub.honest sk msg)).compressions .sign = compBlocks h (signIdeal (sk, msg)) := by
  rcases sub with ⟨sizes, layout, image⟩; dsimp only at hs; subst hs
  have hkg_some : (evalWithAnswerFn h (Submission.run ⟨cubicSizes, layout, image⟩ .keygen sk)).output.isSome = true := by
    rw [outputRefines_rfl href h .keygen sk]
    change (evalWithAnswerFn h (keygenIdeal sk)).isSome = true
    unfold keygenIdeal
    rw [evalWithAnswerFn_bind]
    generalize evalWithAnswerFn h (htSubtreeM (skSeedOf sk) 3 0 none none (htHeight 3) 0) = t
    rcases t with ⟨_, rawRoot, _, _⟩
    rw [evalWithAnswerFn_pure]
    rfl
  have hsg_c : (evalWithAnswerFn h (Submission.run ⟨cubicSizes, layout, image⟩ .sign (sk, msg))).compressions =
      compBlocks h (signIdeal (sk, msg)) :=
    hcomp h .sign (sk, msg)
  unfold Submission.honest
  rw [evalWithAnswerFn_bind]
  generalize hkg : evalWithAnswerFn h (Submission.run ⟨cubicSizes, layout, image⟩ .keygen sk) = kgRes
  rw [hkg] at hkg_some
  cases hko : kgRes.output with
  | none => simp [hko] at hkg_some
  | some pk =>
    dsimp only; rw [evalWithAnswerFn_bind]
    generalize hsg : evalWithAnswerFn h (Submission.run ⟨cubicSizes, layout, image⟩ .sign (sk, msg)) = sgRes
    rw [hsg] at hsg_c
    cases sgRes.output with
    | none => simp [hsg_c]
    | some sig => dsimp only; rw [evalWithAnswerFn_bind]; simp [hsg_c]

private theorem withRandomOracle_map' {α β : Type} (f : α → β) (oa : OracleComp HashSpec α) :
    withRandomOracle (f <$> oa) = f <$> withRandomOracle oa := by
  unfold withRandomOracle
  simp only [map_eq_bind_pure_comp, simulateQ_bind, simulateQ_pure, StateT.run'_eq, StateT.run_bind,
    StateT.run_pure, Functor.map_map, bind_assoc, pure_bind, Function.comp_def]

/-- **Compression Budgets (`submission_compressionBudgets`)**:
    `.keygen` deterministic `395,135 ≤ 395,263`, `.sign` lazy-oracle MGF `≤ 2^16`! -/
theorem submission_compressionBudgets (sub : Submission) (hs : sub.sizes = cubicSizes)
    (href : OutputRefines sub hs) (hcomp : CompRefines sub hs) : sub.CompressionBudgets := by
  intro sk program budget hbudget
  rw [ev_bind]
  apply expectedValue_le_of_le
  intro msg
  cases program with
  | verify => simp [Program.budget] at hbudget
  | keygen =>
    simp only [Program.budget, Option.some.injEq] at hbudget
    subst hbudget
    apply expectedValue_le_of_support
    intro result hr
    rw [withRandomOracle, StateT.run'_eq, support_map] at hr
    obtain ⟨⟨value, cache⟩, hc, heq⟩ := hr
    dsimp only at heq; subst heq
    obtain ⟨h, _, hh⟩ :=
      (exists_agreesWithFn_evalWithAnswerFn_eq_iff_mem_support (sub.honest sk msg) ∅ value).mpr ⟨cache, hc⟩
    rw [← hh, evalWithAnswerFn_honest_keygen_comp sub hs hcomp h sk msg]
    exact moment_of_bound COMPRESSION_TAIL_PARAMETER BUDGET_KEYGEN KEYGEN_BLOCKS
      (by unfold BUDGET_KEYGEN; norm_num) keygen_blocks_le
  | sign =>
    simp only [Program.budget, Option.some.injEq] at hbudget
    subst hbudget
    have hpowEq : ∀ n : Nat,
        (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) * (n : ℝ) / BUDGET_SIGN) = zSign ^ n := fun n => by
      unfold zSign
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, div_mul_eq_mul_div]
    simp_rw [hpowEq]
    rw [show expectedValue (withRandomOracle (sub.honest sk msg)) (fun r => zSign ^ r.compressions .sign) =
        expectedValue (withRandomOracle ((fun r => r.compressions .sign) <$> sub.honest sk msg)) (fun n => zSign ^ n) by
      rw [withRandomOracle_map', ev_map]]
    rw [expectedValue_withRandomOracle_congr
      ((fun r => r.compressions .sign) <$> sub.honest sk msg)
      (Prod.snd <$> countBlocks (signIdeal (sk, msg)))
      (fun h => by
        rw [evalWithAnswerFn_map, evalWithAnswerFn_map, evalWithAnswerFn_countBlocks]
        exact evalWithAnswerFn_honest_sign_comp sub hs href hcomp h sk msg)]
    have hmap2 : expectedValue (withRandomOracle (Prod.snd <$> countBlocks (signIdeal (sk, msg))))
          (fun n => zSign ^ n) = V zSign (signIdeal (sk, msg)) ∅ := by
      rw [withRandomOracle_map', ev_map, withRandomOracle, StateT.run'_eq, ev_map]; rfl
    rw [hmap2]
    exact V_signIdeal_le sk msg

/-! ### 4. Simultaneous Completeness (`submission_completeness`, `≤ 2^-128` over all `2^256` messages) -/

/-- Number of layer-`l` prefixes (`nL 0 = HT_INST`, `nL 1 = 251658240`, `nL 2 = 245760`, `nL 3 = 480`). -/
def nL (l : Nat) : Nat := HT_INST / 2 ^ htBitOffset l

theorem nL_mul {l : Nat} (hl : l < D_LAYERS) : nL l * 2 ^ htBitOffset l = HT_INST := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

theorem nL_dvd16 {l : Nat} (hl : l < D_LAYERS) : 16 * (nL l / 16) = nL l ∧ 30 ≤ nL l / 16 := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

/-- Layer concentration tail: `C(nL l, nL l / 16) · failMass^(range · nL l / 16) ≤ 2^-570`. -/
theorem conc_tail {l : Nat} (hl : l < D_LAYERS) :
    ((nL l).choose (nL l / 16) : ENNReal) * failMass (decodeHWots l) ^ ((nL l / 16) * htMaxCtr l) ≤
      ENNReal.ofReal (((1 : ℝ) / 2) ^ 570) := by
  obtain ⟨h16, h30⟩ := nL_dvd16 hl
  set k := nL l / 16
  rw [failMass_decodeHWots_eq hl, mul_comm k, pow_mul, ← ENNReal.ofReal_pow (fmR_nonneg l),
      ← ENNReal.ofReal_pow (pow_nonneg (fmR_nonneg l) _), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hch : ((nL l).choose k : ℝ) ≤ (2 : ℝ) ^ (16 * k) := by
    rw [h16]; exact_mod_cast Nat.choose_le_two_pow (nL l) k
  calc ((nL l).choose k : ℝ) * (fmR l ^ htMaxCtr l) ^ k
      ≤ (2 : ℝ) ^ (16 * k) * (((1 : ℝ) / 2) ^ 35) ^ k :=
        mul_le_mul hch (pow_le_pow_left₀ (pow_nonneg (fmR_nonneg l) _) (ht_range_failR hl) k)
          (pow_nonneg (pow_nonneg (fmR_nonneg l) _) _) (by positivity)
    _ = ((1 : ℝ) / 2) ^ (19 * k) := by
        rw [← pow_mul, one_div, inv_pow, ← one_div, inv_pow]
        have : (2 : ℝ) ^ (16 * k) * ((2 : ℝ) ^ (35 * k))⁻¹ = ((2 : ℝ) ^ (19 * k))⁻¹ := by
          have h35 : 35 * k = 16 * k + 19 * k := by omega
          rw [h35, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
        simpa [one_div, inv_pow] using this
    _ ≤ ((1 : ℝ) / 2) ^ 570 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

/-- Per-message `M_FTS = 2^26` exhaustion tail outside `ConcBad`:
    `(1 - (3/4) · p_acc)^(2^26) ≤ 2^-386`, so `2^256 · tail ≤ 2^-130`. -/
theorem msg_tail_real :
    (1 - (3 * (HMSG_PASS : ℝ)) / (4 * (2 ^ 256 : ℝ))) ^ M_FTS ≤ ((1 : ℝ) / 2) ^ 386 := by
  apply pow_one_sub_le_half_pow (by positivity)
  · rw [div_le_one (by positivity)]
    have := hmsg_pass_lt
    have : (HMSG_PASS : ℝ) ≤ (2 ^ 256 : ℝ) := by exact_mod_cast this.le
    linarith
  · have hnat : 386 * 693147181 * 4 * 2 ^ 256 ≤ 1000000000 * 3 * HMSG_PASS * M_FTS := by decide
    have hr : ((386 * 693147181 * 4 * 2 ^ 256 : Nat) : ℝ) ≤ ((1000000000 * 3 * HMSG_PASS * M_FTS : Nat) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hr
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by positivity)]
    norm_num at hr ⊢; linarith

/-- Numeric cap-exhaustion tail: `2^256 · ((16/3) · 2^-35)^12 ≤ 2^-130`. -/
theorem cap_tail_real :
    ((2 : ℝ) ^ 256) * (((16 : ℝ) / 3) * ((1 : ℝ) / 2) ^ 35) ^ (REJ_CAP + 1) ≤ ((1 : ℝ) / 2) ^ 130 := by
  unfold REJ_CAP; norm_num

/-- `EB G As us`: before the first `G`-answer of `us`, the answers hit `A₁, A₂, …` in order. -/
def EBaux {U : Type} (G : U → Prop) (A : U → Prop) (K : List U → Prop) : List U → Prop
  | [] => False
  | u :: us => (A u ∧ K us) ∨ (¬ G u ∧ EBaux G A K us)

def EB {U : Type} (G : U → Prop) : List (U → Prop) → List U → Prop
  | [], _ => True
  | A :: As, us => EBaux G A (EB G As) us

private theorem card_head_split {α : Type} [Fintype α] [DecidableEq α] (q : α) (qs : List α) (hq : q ∉ qs)
    (P : BitVec 256 → Prop) [DecidablePred P] (Q : List (BitVec 256) → Prop) [DecidablePred Q] :
    (Fintype.card {g : α → BitVec 256 // P (g q) ∧ Q (qs.map g)} : ENNReal) * 2 ^ 256 =
      (Fintype.card {u : BitVec 256 // P u} : ENNReal) * Fintype.card {g : α → BitVec 256 // Q (qs.map g)} := by
  classical
  have hmap : ∀ (g : α → BitVec 256) (u : BitVec 256), qs.map (Function.update g q u) = qs.map g := by
    intro g u; apply List.map_congr_left; intro a ha
    exact Function.update_of_ne (by rintro rfl; exact hq ha) _ _
  have e : ∀ P' : BitVec 256 → Prop, {g : α → BitVec 256 // P' (g q) ∧ Q (qs.map g)} ≃
      {u : BitVec 256 // P' u} × {g : α → BitVec 256 // g q = 0 ∧ Q (qs.map g)} := fun P' => {
    toFun := fun g => (⟨g.1 q, g.2.1⟩, ⟨Function.update g.1 q 0, Function.update_self q 0 g.1,
      by rw [hmap]; exact g.2.2⟩)
    invFun := fun p => ⟨Function.update p.2.1 q p.1.1, by rw [Function.update_self]; exact p.1.2,
      by rw [hmap]; exact p.2.2.2⟩
    left_inv := fun g => by apply Subtype.ext; simp only [Function.update_idem, Function.update_eq_self]
    right_inv := fun ⟨⟨u, _⟩, ⟨g, hg0, _⟩⟩ => by
      refine Prod.ext (Subtype.ext (Function.update_self q u g)) (Subtype.ext ?_)
      show Function.update (Function.update g q u) q 0 = g
      rw [Function.update_idem]; funext a
      by_cases ha : a = q
      · subst ha; rw [Function.update_self, hg0]
      · rw [Function.update_of_ne ha] }
  have h1 := Fintype.card_congr (e P)
  have h2 : Fintype.card {g : α → BitVec 256 // Q (qs.map g)} =
      Fintype.card {u : BitVec 256 // True} * Fintype.card {g : α → BitVec 256 // g q = 0 ∧ Q (qs.map g)} := by
    rw [← Fintype.card_prod, ← Fintype.card_congr (e (fun _ => True))]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => by simp))
  have h3 : Fintype.card {u : BitVec 256 // True} = 2 ^ 256 := by
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial)), card_bitVec_any]
  rw [h1, Fintype.card_prod, h2, h3]; push_cast; ring

private theorem eb_alg (cA cG cnG P T : ENNReal) (hcG0 : cG ≠ 0) (hcGt : cG ≠ ⊤) :
    cA * (P * T) + cnG * (cA / cG * P * T) = cA / cG * P * T * (cG + cnG) := by
  have hx : cA / cG * cG = cA := ENNReal.div_mul_cancel hcG0 hcGt
  generalize cA / cG = x at hx ⊢; subst hx; ring

open Classical in
theorem card_EB_le {α : Type} [Fintype α] [DecidableEq α] (G : BitVec 256 → Prop)
    (hG : Fintype.card {u : BitVec 256 // G u} ≠ 0) :
    ∀ (qs : List α), qs.Nodup → ∀ (As : List (BitVec 256 → Prop)), (∀ A ∈ As, ∀ u, A u → ¬ G u) →
      (Fintype.card {g : α → BitVec 256 // EB G As (qs.map g)} : ENNReal) ≤
        (As.map (fun A => (Fintype.card {u : BitVec 256 // A u} : ENNReal) /
          (Fintype.card {u : BitVec 256 // G u} : ENNReal))).prod * (Fintype.card (α → BitVec 256) : ENNReal) := by
  intro qs
  induction qs with
  | nil =>
    intro _ As _
    cases As with
    | nil => simp only [List.map_nil, List.prod_nil, one_mul]; exact_mod_cast Fintype.card_subtype_le _
    | cons A As =>
      have h0 : Fintype.card {g : α → BitVec 256 // EB G (A :: As) (List.map g [])} = 0 :=
        Fintype.card_eq_zero_iff.mpr ⟨fun g => g.2⟩
      rw [h0, Nat.cast_zero]; exact bot_le
  | cons q qs ih =>
    intro hnd As hAs
    have hq : q ∉ qs := (List.nodup_cons.mp hnd).1
    have hnd' : qs.Nodup := (List.nodup_cons.mp hnd).2
    cases As with
    | nil => simp only [List.map_nil, List.prod_nil, one_mul]; exact_mod_cast Fintype.card_subtype_le _
    | cons A As =>
      have hsub : (Fintype.card {g : α → BitVec 256 // EB G (A :: As) ((q :: qs).map g)} : ENNReal) ≤
          (Fintype.card {g : α → BitVec 256 // A (g q) ∧ EB G As (qs.map g)} : ENNReal) +
          (Fintype.card {g : α → BitVec 256 // ¬ G (g q) ∧ EB G (A :: As) (qs.map g)} : ENNReal) := by
        have hle : Fintype.card {g : α → BitVec 256 // EB G (A :: As) ((q :: qs).map g)} ≤
            Fintype.card {g : α → BitVec 256 // A (g q) ∧ EB G As (qs.map g)} +
            Fintype.card {g : α → BitVec 256 // ¬ G (g q) ∧ EB G (A :: As) (qs.map g)} := by
          rw [Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype]
          refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
          intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hg ⊢
          exact hg
        exact_mod_cast hle
      have hsumG : (Fintype.card {u : BitVec 256 // G u} : ENNReal) +
          (Fintype.card {u : BitVec 256 // ¬ G u} : ENNReal) = 2 ^ 256 := by
        have := Fintype.card_subtype_compl G
        rw [card_bitVec_any] at this
        have hle : Fintype.card {u : BitVec 256 // G u} ≤ 2 ^ 256 := by
          rw [← card_bitVec_any]; exact Fintype.card_subtype_le _
        have h1 : Fintype.card {u : BitVec 256 // G u} + Fintype.card {u : BitVec 256 // ¬ G u} = 2 ^ 256 := by omega
        exact_mod_cast h1
      have h256_ne0 : ((2 : ENNReal) ^ 256) ≠ 0 := ENNReal.pow_ne_zero (by norm_num) _
      have h256_net : ((2 : ENNReal) ^ 256) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
      have hmul : (Fintype.card {g : α → BitVec 256 // EB G (A :: As) ((q :: qs).map g)} : ENNReal) * 2 ^ 256 ≤
          ((A :: As).map (fun B => (Fintype.card {u : BitVec 256 // B u} : ENNReal) /
            (Fintype.card {u : BitVec 256 // G u} : ENNReal))).prod *
            (Fintype.card (α → BitVec 256) : ENNReal) * 2 ^ 256 := by
        calc _ ≤ ((Fintype.card {g : α → BitVec 256 // A (g q) ∧ EB G As (qs.map g)} : ENNReal) +
                  (Fintype.card {g : α → BitVec 256 // ¬ G (g q) ∧ EB G (A :: As) (qs.map g)} : ENNReal)) * 2 ^ 256 :=
                mul_le_mul' hsub le_rfl
          _ = (Fintype.card {u : BitVec 256 // A u} : ENNReal) *
                (Fintype.card {g : α → BitVec 256 // EB G As (qs.map g)} : ENNReal) +
              (Fintype.card {u : BitVec 256 // ¬ G u} : ENNReal) *
                (Fintype.card {g : α → BitVec 256 // EB G (A :: As) (qs.map g)} : ENNReal) := by
                rw [add_mul, card_head_split q qs hq A (EB G As), card_head_split q qs hq (fun u => ¬ G u) (EB G (A :: As))]
          _ ≤ (Fintype.card {u : BitVec 256 // A u} : ENNReal) *
                ((As.map (fun B => (Fintype.card {u : BitVec 256 // B u} : ENNReal) /
                  (Fintype.card {u : BitVec 256 // G u} : ENNReal))).prod * (Fintype.card (α → BitVec 256) : ENNReal)) +
              (Fintype.card {u : BitVec 256 // ¬ G u} : ENNReal) *
                (((A :: As).map (fun B => (Fintype.card {u : BitVec 256 // B u} : ENNReal) /
                  (Fintype.card {u : BitVec 256 // G u} : ENNReal))).prod * (Fintype.card (α → BitVec 256) : ENNReal)) :=
                add_le_add
                  (mul_le_mul' le_rfl (ih hnd' As (fun B hB => hAs B (List.mem_cons_of_mem _ hB))))
                  (mul_le_mul' le_rfl (ih hnd' (A :: As) hAs))
          _ = _ := by
                simp only [List.map_cons, List.prod_cons]
                have h1 := eb_alg
                  (Fintype.card {u : BitVec 256 // A u} : ENNReal)
                  (Fintype.card {u : BitVec 256 // G u} : ENNReal)
                  (Fintype.card {u : BitVec 256 // ¬ G u} : ENNReal)
                  (As.map (fun B => (Fintype.card {u : BitVec 256 // B u} : ENNReal) /
                    (Fintype.card {u : BitVec 256 // G u} : ENNReal))).prod
                  (Fintype.card (α → BitVec 256) : ENNReal)
                  (Nat.cast_ne_zero.mpr hG) (ENNReal.natCast_ne_top _)
                rw [hsumG] at h1
                simp only [mul_assoc] at h1 ⊢
                exact h1
      have hinv := mul_le_mul' hmul (le_refl ((2 : ENNReal) ^ 256)⁻¹)
      rwa [mul_assoc, ENNReal.mul_inv_cancel h256_ne0 h256_net, mul_one,
           mul_assoc, ENNReal.mul_inv_cancel h256_ne0 h256_net, mul_one] at hinv

/-- Helper: if `signTryLoopMemo` fails (`= none`) on `fuel` trials starting from `(i, bl, rejCnt)`,
    then either NO trial hits a non-failing position (`∀ j < fuel, ¬ GoodPos`), OR `signTryLoopMemo`
    encounters `REJ_CAP + 1 - rejCnt` distinct failing blocks NOT in `bl` before any good position! -/
private theorem signTryLoopMemo_none_cases (h : Hash) (skSeed : BitVec 128) (r0 : RVal) (msg : Message) :
    ∀ fuel i bl rejCnt,
      BadSound h skSeed bl →
      rejCnt ≤ REJ_CAP →
      evalWithAnswerFn h (signTryLoopMemo skSeed r0 msg fuel i bl rejCnt) = none →
      let qs := (List.range fuel).map fun t => wireHMsg (rAt r0 (i + t)) msg
      let GoodU : BitVec 256 → Prop := fun u =>
        ∃ gd, decodeHMsg u = some gd ∧ ∀ l < D_LAYERS, ¬ layerFails h skSeed l gd.pos.val
      (∀ u ∈ qs.map h, ¬ GoodU u) ∨
      ∃ β : List (Nat × Nat), β.length = REJ_CAP + 1 - rejCnt ∧ β.Nodup ∧
        (∀ b ∈ β, b.1 < D_LAYERS ∧ b.2 < nL b.1 ∧
          (∀ pos, pos / 2 ^ htBitOffset b.1 = b.2 → layerFails h skSeed b.1 pos) ∧ b ∉ bl) ∧
        EB GoodU (β.map fun b u => ∃ gd, decodeHMsg u = some gd ∧ gd.pos.val / 2 ^ htBitOffset b.1 = b.2) (qs.map h) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _; left; simp
  | succ fuel ih =>
    intro i bl rejCnt hbs hrej hnone
    have hqs : ((List.range (fuel + 1)).map fun t => wireHMsg (rAt r0 (i + t)) msg) =
        wireHMsg (rAt r0 i) msg :: ((List.range fuel).map fun t => wireHMsg (rAt r0 (i + 1 + t)) msg) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg₂ List.cons (by rw [Nat.add_zero]) ?_
      apply List.map_congr_left; intro t _; dsimp only [Function.comp_def]
      rw [show i + (t + 1) = i + 1 + t by omega]
    unfold signTryLoopMemo at hnone
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hnone
    cases hdec : decodeHMsg (h (wireHMsg (rAt r0 i) msg)) with
    | none =>
      rw [hdec] at hnone
      have hng : ¬ ∃ gd, decodeHMsg (h (wireHMsg (rAt r0 i) msg)) = some gd ∧ ∀ l < D_LAYERS, ¬ layerFails h skSeed l gd.pos.val := by
        rintro ⟨gd, h1, _⟩; rw [hdec] at h1; cases h1
      rcases ih (i + 1) bl rejCnt hbs hrej hnone with hno | ⟨β, hlen, hnd, hmem, heb⟩
      · left; rw [hqs, List.map_cons]; intro u hu; simp only [List.mem_cons] at hu
        rcases hu with rfl | hu; exact hng; exact hno u hu
      · right; refine ⟨β, hlen, hnd, hmem, ?_⟩
        rw [hqs, List.map_cons]
        cases β with
        | nil => simp at hlen; omega
        | cons b bs => exact Or.inr ⟨hng, heb⟩
    | some gd =>
      rw [hdec] at hnone; dsimp only at hnone
      have hfts := evalWithAnswerFn_ftsSignM_canon h skSeed gd
      have hcan := signHtLoopE_canon h skSeed gd.pos.val D_LAYERS [] [] [] [] le_rfl
      simp only [Nat.sub_self, htBitOffset, pow_zero, Nat.div_one, canonLayerInput, ↓reduceIte] at hcan
      rw [← hfts] at hcan
      by_cases hskip : badSkip bl gd.pos.val = true
      · rw [if_pos hskip] at hnone
        simp only [badSkip, List.any_eq_true, beq_iff_eq] at hskip
        rcases hskip with ⟨p, hp, hpeq⟩
        obtain ⟨hpl, hpf⟩ := hbs p hp
        have hng : ¬ ∃ gd', decodeHMsg (h (wireHMsg (rAt r0 i) msg)) = some gd' ∧ ∀ l < D_LAYERS, ¬ layerFails h skSeed l gd'.pos.val := by
          rintro ⟨gd', h1, hall⟩; rw [hdec, Option.some.injEq] at h1; subst h1
          exact hall p.1 hpl (hpf gd.pos.val hpeq)
        rcases ih (i + 1) bl rejCnt hbs hrej hnone with hno | ⟨β, hlen, hnd, hmem, heb⟩
        · left; rw [hqs, List.map_cons]; intro u hu; simp only [List.mem_cons] at hu
          rcases hu with rfl | hu; exact hng; exact hno u hu
        · right; refine ⟨β, hlen, hnd, hmem, ?_⟩
          rw [hqs, List.map_cons]
          cases β with
          | nil => simp at hlen; omega
          | cons b bs => exact Or.inr ⟨hng, heb⟩
      · rw [if_neg hskip] at hnone
        simp only [evalWithAnswerFn_bind] at hnone
        cases hht : evalWithAnswerFn h (signHtLoopE skSeed D_LAYERS gd.pos.val
            (evalWithAnswerFn h (ftsSignM skSeed gd)).1 [] [] [] []) with
        | inr res => rw [hht] at hnone; simp at hnone
        | inl fl =>
          rw [hht] at hnone hcan; dsimp only at hnone
          obtain ⟨_, hfl, hfail⟩ := hcan
          set b0 : Nat × Nat := (fl, gd.pos.val / 2 ^ htBitOffset fl)
          have hb0_lt : b0.2 < nL fl := by
            have := nL_mul hfl
            exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, this]; exact gd.pos.isLt)
          have hb0_not_in : b0 ∉ bl := by
            intro hin
            have : badSkip bl gd.pos.val = true := by
              unfold badSkip; rw [List.any_eq_true]; exact ⟨b0, hin, by simp [b0]⟩
            exact hskip this
          have hb0_fail : ∀ pos, pos / 2 ^ htBitOffset fl = b0.2 → layerFails h skSeed fl pos :=
            fun pos heq => (layerFails_congr h skSeed fl pos gd.pos.val heq).mpr hfail
          have hb0_hit : ∃ gd', decodeHMsg (h (wireHMsg (rAt r0 i) msg)) = some gd' ∧
              gd'.pos.val / 2 ^ htBitOffset b0.1 = b0.2 := ⟨gd, hdec, rfl⟩
          have hng : ¬ ∃ gd', decodeHMsg (h (wireHMsg (rAt r0 i) msg)) = some gd' ∧ ∀ l < D_LAYERS, ¬ layerFails h skSeed l gd'.pos.val := by
            rintro ⟨gd', h1, hall⟩; rw [hdec, Option.some.injEq] at h1; subst h1
            exact hall fl hfl hfail
          by_cases hcap : rejCnt + 1 > REJ_CAP
          · right
            refine ⟨[b0], by simp; omega, by simp, ?_, ?_⟩
            · intro b hb; simp only [List.mem_singleton] at hb; subst hb
              exact ⟨hfl, hb0_lt, hb0_fail, hb0_not_in⟩
            · rw [hqs, List.map_cons]; exact Or.inl ⟨hb0_hit, trivial⟩
          · rw [if_neg hcap] at hnone
            rcases ih (i + 1) (bl ++ [b0]) (rejCnt + 1) (badSound_append hbs hfl hfail) (by omega) hnone with
              hno | ⟨β, hlen, hnd, hmem, heb⟩
            · left; rw [hqs, List.map_cons]; intro u hu; simp only [List.mem_cons] at hu
              rcases hu with rfl | hu; exact hng; exact hno u hu
            · right
              have hb0_notin_β : b0 ∉ β := fun hmem0 => (hmem b0 hmem0).2.2.2 (by simp)
              refine ⟨b0 :: β, by simp [hlen]; omega, List.nodup_cons.mpr ⟨hb0_notin_β, hnd⟩, ?_, ?_⟩
              · intro b hb; simp only [List.mem_cons] at hb
                rcases hb with rfl | hb
                · exact ⟨hfl, hb0_lt, hb0_fail, hb0_not_in⟩
                · obtain ⟨h1, h2, h3, h4⟩ := hmem b hb
                  exact ⟨h1, h2, h3, fun hin => h4 (List.mem_append_left _ hin)⟩
              · rw [hqs, List.map_cons]; exact Or.inl ⟨hb0_hit, heb⟩

/-- `layerFails` depends ONLY on `wireHWots` answers and lower-tag (`∉ {1, 10}`) answers, never `TAG_H_MSG`! -/
private theorem canonLayerInput_congr_hash {h1 h2 : Hash} (skSeed : BitVec 128) (l pos : Nat)
    (heq : ∀ q, queryTag q ≠ TAG_H_MSG → queryTag q ≠ TAG_H_WOTS → h1 q = h2 q) :
    canonLayerInput h1 skSeed l pos = canonLayerInput h2 skSeed l pos := by
  have hfts_eq : ∀ q, queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS → h1 q = h2 q :=
    fun q hq => heq q hq.1 hq.2
  have hsub_oq : ∀ l' tr k b,
      OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS)
        (htSubtreeM skSeed l' tr none none k b) := by
    intro l' tr k
    -- Reuse the same tag proof as `onlyQueries_ne_tag_1_10_htLayerSignM`!
    have hch : ∀ lf ci st steps nd,
        OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS)
          (wotsChainM l' tr lf ci st steps nd) := by
      intro lf ci st steps; induction steps generalizing st with
      | zero => intro _; trivial
      | succ steps ih =>
        intro nd; unfold wotsChainM
        exact onlyQueries_bind ((onlyQueries_hQuery _ _).mpr ⟨by simp [TAG_WOTS_CH, TAG_H_MSG], by simp [TAG_WOTS_CH, TAG_H_WOTS]⟩)
          fun _ => ih _ _
    have hgo : ∀ lf rem ci ca ep sv,
        OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS)
          (wotsLeafChainsGo skSeed l' tr lf none false rem ci ca ep sv) := by
      intro lf rem; induction rem with
      | zero => intro _ _ _ _; trivial
      | succ rem ih =>
        intro ci ca ep sv; unfold wotsLeafChainsGo
        dsimp only
        split_ifs
        · exact onlyQueries_bind ((onlyQueries_hQuery _ _).mpr ⟨by simp [TAG_WOTS_PRF, TAG_H_MSG], by simp [TAG_WOTS_PRF, TAG_H_WOTS]⟩)
            fun _ => by simp only [pure_bind]; exact onlyQueries_bind (hch ..) fun _ => ih _ _ _ _
        · simp only [pure_bind]; exact onlyQueries_bind (hch ..) fun _ => ih _ _ _ _
    have hleaf : ∀ lf, OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS)
        (htBuildLeafM skSeed l' tr lf none false) := by
      intro lf; unfold htBuildLeafM
      exact onlyQueries_bind (hgo ..) fun _ =>
        onlyQueries_bind ((onlyQueries_hQuery _ _).mpr ⟨by simp [TAG_WOTS_PK, TAG_H_MSG], by simp [TAG_WOTS_PK, TAG_H_WOTS]⟩)
          fun _ => trivial
    have hpad : ∀ lf, OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS) (padLeafM skSeed lf) := by
      intro lf; unfold padLeafM
      exact onlyQueries_bind ((onlyQueries_hQuery _ _).mpr ⟨by simp [TAG_WOTS_PRF, TAG_H_MSG], by simp [TAG_WOTS_PRF, TAG_H_WOTS]⟩)
        fun _ => onlyQueries_bind ((onlyQueries_hQuery _ _).mpr ⟨by simp [TAG_WOTS_PK, TAG_H_MSG], by simp [TAG_WOTS_PK, TAG_H_WOTS]⟩)
          fun _ => trivial
    induction k with
    | zero =>
      intro b; unfold htSubtreeM; split_ifs
      · exact onlyQueries_bind (hpad b) fun _ => trivial
      · exact onlyQueries_bind (hleaf b) fun _ => trivial
    | succ k ih =>
      intro b; unfold htSubtreeM
      exact onlyQueries_bind (ih _) fun _ => onlyQueries_bind (ih _) fun _ =>
        onlyQueries_bind ((onlyQueries_hQuery _ _).mpr ⟨by simp [TAG_HT_NODE, TAG_H_MSG], by simp [TAG_HT_NODE, TAG_H_WOTS]⟩)
          fun _ => trivial
  unfold canonLayerInput
  by_cases hl : l = 0
  · subst hl; simp only [↓reduceIte]
    -- Use `ftsSignM` on a dummy `gd` with `gd.pos = pos`? Actually `pos` might be arbitrary Nat, so
    -- prove `canonFtsChildren h1 = canonFtsChildren h2` directly from `onlyQueries_ne_tag_1_10` on its 3 helpers!
    have hguard : ∀ s j who idx itl st steps nd,
        OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS)
          (ftsGuardChainM pos s j who idx itl st steps nd) := by
      intro s j who idx itl st steps; induction steps generalizing st with
      | zero => intro _; trivial
      | succ steps ih =>
        intro nd; unfold ftsGuardChainM
        exact onlyQueries_bind ((onlyQueries_hQuery _ _).mpr ⟨by simp [TAG_FTS_GUARD, TAG_H_MSG], by simp [TAG_FTS_GUARD, TAG_H_WOTS]⟩)
          fun _ => ih _ _
    have hsave : ∀ s j who idx cap itl sd nd,
        OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS)
          (ftsGuardWithSave pos s j who idx cap itl sd nd) := by
      intro s j who idx cap itl sd nd; cases sd <;> simp only [ftsGuardWithSave]
      · exact onlyQueries_bind (hguard ..) fun _ => trivial
      · exact onlyQueries_bind (hguard ..) fun _ => onlyQueries_bind (hguard ..) fun _ => trivial
    have hmerge : ∀ s j who pidx cap r0 ss lt rt,
        OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS)
          (ftsMergePairM pos s j who pidx cap r0 ss lt rt) := by
      intro s j who pidx cap r0 ss lt rt; unfold ftsMergePairM
      exact onlyQueries_bind (hsave ..) fun _ => onlyQueries_bind (hsave ..) fun _ =>
        onlyQueries_bind ((onlyQueries_hQuery _ _).mpr ⟨by simp [TAG_FTS_NODE, TAG_H_MSG], by simp [TAG_FTS_NODE, TAG_H_WOTS]⟩)
          fun _ => trivial
    have htermO : ∀ who tl cw, OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS)
        (ftsTermOwnerM skSeed pos who tl cw) := by
      intro who tl cw; unfold ftsTermOwnerM
      have hprf : ∀ p, OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS) (hQuery (wireFtsPrf pos who p skSeed)) :=
        fun _ => (onlyQueries_hQuery _ _).mpr ⟨by simp [TAG_FTS_PRF, TAG_H_MSG], by simp [TAG_FTS_PRF, TAG_H_WOTS]⟩
      have hlf : ∀ lf g, OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS) (hQuery (wireFtsLeaf pos who lf g)) :=
        fun _ _ => (onlyQueries_hQuery _ _).mpr ⟨by simp [TAG_FTS_LEAF, TAG_H_MSG], by simp [TAG_FTS_LEAF, TAG_H_WOTS]⟩
      refine onlyQueries_bind (hprf 0) fun _ => onlyQueries_bind (hsave ..) fun _ =>
        onlyQueries_bind (hlf 0 _) fun _ => onlyQueries_bind (hsave ..) fun _ =>
        onlyQueries_bind (hlf 1 _) fun _ => onlyQueries_bind (hprf 1) fun _ =>
        onlyQueries_bind (hsave ..) fun _ => onlyQueries_bind (hlf 2 _) fun _ =>
        onlyQueries_bind (hsave ..) fun _ => onlyQueries_bind (hlf 3 _) fun _ =>
        onlyQueries_bind (hmerge ..) fun _ => onlyQueries_bind (hmerge ..) fun _ =>
        onlyQueries_bind (hmerge ..) fun ⟨_, _⟩ => by dsimp only; split <;> trivial
    have htermR : ∀ cw rem acc sv, OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS)
        (ftsTermRowGo skSeed pos W_FULL 0 cw rem acc sv) := by
      intro cw rem; induction rem with | zero => intro _ _; trivial | succ rem ih =>
        intro _ _; unfold ftsTermRowGo; exact onlyQueries_bind (htermO ..) fun _ => ih _ _
    have hmidO : ∀ s who src tl cw, OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS)
        (ftsMidOwnerM pos s who src tl cw) := by
      intro s who src tl cw; unfold ftsMidOwnerM
      refine onlyQueries_bind (hmerge ..) fun _ => onlyQueries_bind (hmerge ..) fun _ =>
        onlyQueries_bind (hmerge ..) fun _ => onlyQueries_bind (hmerge ..) fun _ =>
        onlyQueries_bind (hmerge ..) fun _ => onlyQueries_bind (hmerge ..) fun _ =>
        onlyQueries_bind (hmerge ..) fun ⟨_, _⟩ => by dsimp only; split <;> trivial
    have hmidR : ∀ s src cw rem acc sv, OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS)
        (ftsMidRowGo pos s (ftsRowWidth s) W_FULL 0 src cw rem acc sv) := by
      intro s src cw rem; induction rem with | zero => intro _ _; trivial | succ rem ih =>
        intro _ _; unfold ftsMidRowGo; exact onlyQueries_bind (hmidO ..) fun _ => ih _ _
    have hup : ∀ lvl, OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS) (ftsUpperSignM pos 0 lvl) := by
      intro lvl; unfold ftsUpperSignM
      have hnd : ∀ k b l r, OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS)
          (hQuery (wireFtsNode pos S_UPPER k 0 b l r)) :=
        fun _ _ _ _ => (onlyQueries_hQuery _ _).mpr ⟨by simp [TAG_FTS_NODE, TAG_H_MSG], by simp [TAG_FTS_NODE, TAG_H_WOTS]⟩
      exact onlyQueries_bind (hnd ..) fun _ => onlyQueries_bind (hnd ..) fun _ =>
        onlyQueries_bind (hnd ..) fun _ => onlyQueries_bind (hnd ..) fun _ =>
        onlyQueries_bind (hnd ..) fun _ => onlyQueries_bind (hnd ..) fun _ => trivial
    have hrt : evalWithAnswerFn h1 (ftsTermRowM skSeed pos W_FULL 0 (decodeTermCw ⟨0, by decide⟩)) =
        evalWithAnswerFn h2 (ftsTermRowM skSeed pos W_FULL 0 (decodeTermCw ⟨0, by decide⟩)) :=
      evalWithAnswerFn_congr_of_onlyQueries (htermR ..) hfts_eq
    have hgo_eq : ∀ rem src,
        canonFtsChildren.goMid h1 pos (decodeMidCw ⟨0, by decide⟩) rem src =
        canonFtsChildren.goMid h2 pos (decodeMidCw ⟨0, by decide⟩) rem src := by
      intro rem; induction rem with
      | zero => intro _; rfl
      | succ rem ih =>
        intro src; unfold canonFtsChildren.goMid ftsMidRowM; dsimp only
        rw [evalWithAnswerFn_congr_of_onlyQueries (hmidR ..) hfts_eq]
        exact ih _
    unfold canonFtsChildren; dsimp only
    rw [hrt, hgo_eq]
    exact congrArg Prod.fst (evalWithAnswerFn_congr_of_onlyQueries (hup _) hfts_eq)
  · simp only [hl, ↓reduceIte, canonHtChildren]
    rw [evalWithAnswerFn_congr_of_onlyQueries (hsub_oq ..) hfts_eq,
        evalWithAnswerFn_congr_of_onlyQueries (hsub_oq ..) hfts_eq]

private theorem eval_searchLoop_eq_none_iff {β : Type} (h : Hash) (inputs : Nat → Query)
    (decode : BitVec 256 → Option β) :
    ∀ fuel start,
      evalWithAnswerFn h (searchLoop inputs decode fuel start) = none ↔
        ∀ k < fuel, decode (h (inputs (start + k))) = none := by
  intro fuel
  induction fuel with
  | zero => intro _; simp [searchLoop]
  | succ fuel ih =>
    intro start
    unfold searchLoop
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    cases hd : decode (h (inputs start)) with
    | some v =>
      simp only [evalWithAnswerFn_pure, reduceCtorEq, false_iff, not_forall]
      exact ⟨0, by omega, by simp [hd]⟩
    | none =>
      rw [ih (start + 1)]
      constructor
      · intro hall k hk
        cases k with
        | zero => simpa using hd
        | succ k' =>
          rw [show start + (k' + 1) = start + 1 + k' by omega]
          exact hall k' (by omega)
      · intro hall k hk
        rw [show start + 1 + k = start + (k + 1) by omega]
        exact hall (k + 1) (by omega)

private def blockPats (Blocks : Finset (Nat × Nat)) : Nat → Finset (List (Nat × Nat))
  | 0 => {[]}
  | n + 1 => Blocks.biUnion fun b =>
      ((blockPats Blocks n).filter fun β => b ∉ β).map ⟨List.cons b, List.cons_injective⟩

private theorem honest_succeeds_of_signIdeal (sub : Submission) (hs : sub.sizes = cubicSizes)
    (href : OutputRefines sub hs) (h : Hash) (sk : SecretKey) (msg : Message) (sig : Bytes S_BYTES)
    (hsg : evalWithAnswerFn h (signIdeal (sk, msg)) = some sig) :
    (evalWithAnswerFn h (sub.honest sk msg)).success = true := by
  rcases sub with ⟨sizes, layout, image⟩; dsimp only at hs; subst hs
  have hkg : evalWithAnswerFn h (keygenIdeal sk) =
      some (pkRootOf (evalWithAnswerFn h (htSubtreeM (skSeedOf sk) 3 0 none none (htHeight 3) 0)).2.1) := by
    unfold keygenIdeal; rw [evalWithAnswerFn_bind]
    generalize evalWithAnswerFn h (htSubtreeM (skSeedOf sk) 3 0 none none (htHeight 3) 0) = t
    rcases t with ⟨_, rawRoot, _, _⟩
    rw [evalWithAnswerFn_pure]
  generalize pkRootOf (evalWithAnswerFn h (htSubtreeM (skSeedOf sk) 3 0 none none (htHeight 3) 0)).2.1 = pk at hkg
  have hver := honest_correct h sk msg pk sig hkg hsg
  have hkg_sub : (evalWithAnswerFn h (Submission.run ⟨cubicSizes, layout, image⟩ .keygen sk)).output = some pk :=
    (outputRefines_rfl href h .keygen sk).trans hkg
  have hsg_sub : (evalWithAnswerFn h (Submission.run ⟨cubicSizes, layout, image⟩ .sign (sk, msg))).output = some sig :=
    (outputRefines_rfl href h .sign (sk, msg)).trans hsg
  have hver_sub : (evalWithAnswerFn h (Submission.run ⟨cubicSizes, layout, image⟩ .verify (msg, pk, sig))).output = some () :=
    (outputRefines_rfl href h .verify (msg, pk, sig)).trans hver
  unfold Submission.honest
  rw [evalWithAnswerFn_bind, hkg_sub]; dsimp only
  rw [evalWithAnswerFn_bind, hsg_sub]; dsimp only
  rw [evalWithAnswerFn_bind, hver_sub]; rfl

private noncomputable def allHMsgSet : Finset Query :=
  (Set.toFinite (Set.range fun p : RVal × Message => wireHMsg p.1 p.2)).toFinset

private noncomputable def allHWotsSet : Finset Query :=
  (Set.toFinite (Set.range fun t : Fin D_LAYERS × Fin HT_INST × Fin (2 ^ 24) × Node × Node =>
    wireHWots t.1.val (t.2.1.val / 2 ^ htHeight t.1.val) (t.2.1.val % 2 ^ htHeight t.1.val)
      t.2.2.1.val t.2.2.2.1 t.2.2.2.2)).toFinset

private theorem mem_allHMsgSet (r : RVal) (msg : Message) : wireHMsg r msg ∈ allHMsgSet := by
  unfold allHMsgSet
  rw [Set.Finite.mem_toFinset]
  exact ⟨(r, msg), rfl⟩

private theorem nL_le_HT_INST (l : Nat) : nL l ≤ HT_INST := Nat.div_le_self _ _

private theorem htHeight_le_10 {l : Nat} (hl : l < D_LAYERS) : htHeight l ≤ 10 := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

private theorem htMaxCtr_lt_24 {l : Nat} (hl : l < D_LAYERS) : htMaxCtr l < 2 ^ 24 := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

private theorem mem_allHWotsSet {l x c : Nat} (hl : l < D_LAYERS) (hx : x < nL l)
    (hc : c < htMaxCtr l) (lt rt : Node) :
    wireHWots l (x / 2 ^ htHeight l) (x % 2 ^ htHeight l) c lt rt ∈ allHWotsSet := by
  unfold allHWotsSet
  rw [Set.Finite.mem_toFinset]
  have hx' : x < HT_INST := lt_of_lt_of_le hx (nL_le_HT_INST l)
  have hc' : c < 2 ^ 24 := lt_trans hc (htMaxCtr_lt_24 hl)
  exact ⟨(⟨l, hl⟩, ⟨x, hx'⟩, ⟨c, hc'⟩, lt, rt), rfl⟩

attribute [irreducible] allHMsgSet allHWotsSet

private theorem nL_div16_mul_le {l : Nat} (hl : l < D_LAYERS) :
    (nL l / 16) * 2 ^ htBitOffset l ≤ HT_INST / 16 := by
  have hmul := nL_mul hl
  have h1 : (nL l / 16) * 16 ≤ nL l := Nat.div_mul_le_self _ _
  have h2 : (nL l / 16) * 2 ^ htBitOffset l * 16 ≤ HT_INST := by
    calc (nL l / 16) * 2 ^ htBitOffset l * 16 = (nL l / 16) * 16 * 2 ^ htBitOffset l := by ring
      _ ≤ nL l * 2 ^ htBitOffset l := Nat.mul_le_mul_right _ h1
      _ = HT_INST := hmul
  exact (Nat.le_div_iff_mul_le (by norm_num)).mpr h2

private theorem card_fun_bv256_ne0 (α : Type) [Fintype α] [DecidableEq α] :
    (Fintype.card (α → BitVec 256) : ENNReal) ≠ 0 := by
  rw [Fintype.card_fun, card_bitVec_any]; positivity

private def compDlo (Dc : Finset Query) : Finset Query :=
  Dc.filter fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS

private def compDm (Dc : Finset Query) : Finset Query :=
  Dc.filter fun q => queryTag q = TAG_H_MSG

private def compDw (Dc : Finset Query) : Finset Query :=
  Dc.filter fun q => queryTag q = TAG_H_WOTS

private def compDhi (Dc : Finset Query) : Finset Query :=
  compDm Dc ∪ compDw Dc

private theorem compDisj_lo_m (Dc : Finset Query) : Disjoint (compDlo Dc) (compDm Dc) :=
  Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.1 h2

private theorem compDisj_lo_w (Dc : Finset Query) : Disjoint (compDlo Dc) (compDw Dc) :=
  Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.2 h2

private theorem compDisj_m_w (Dc : Finset Query) : Disjoint (compDm Dc) (compDw Dc) :=
  Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; simp [TAG_H_MSG, TAG_H_WOTS] at h2

private theorem compDisj_lo_hi (Dc : Finset Query) : Disjoint (compDlo Dc) (compDhi Dc) :=
  Finset.disjoint_union_right.mpr ⟨compDisj_lo_m Dc, compDisj_lo_w Dc⟩

private theorem compUnion (Dc : Finset Query) : compDlo Dc ∪ compDhi Dc = Dc := by
  ext q; simp only [Finset.mem_union, compDlo, compDhi, compDm, compDw, Finset.mem_filter]; tauto

private def compSplitD (Dc : Finset Query) :
    (Dc → BitVec 256) ≃ (compDlo Dc → BitVec 256) × (compDhi Dc → BitVec 256) :=
  { toFun := fun g =>
      (fun ⟨q, hq⟩ => g ⟨q, compUnion Dc ▸ Finset.mem_union_left _ hq⟩,
       fun ⟨q, hq⟩ => g ⟨q, compUnion Dc ▸ Finset.mem_union_right _ hq⟩)
    invFun := fun ⟨g1, g2⟩ ⟨q, hq⟩ =>
      if h1 : q ∈ compDlo Dc then g1 ⟨q, h1⟩
      else g2 ⟨q, (Finset.mem_union.mp ((compUnion Dc).symm ▸ hq)).resolve_left h1⟩
    left_inv := fun g => by funext ⟨q, hq⟩; dsimp only; split_ifs <;> rfl
    right_inv := fun ⟨g1, g2⟩ => by
      refine Prod.ext (funext fun ⟨q, hq⟩ => by simp [hq]) (funext fun ⟨q, hq⟩ => ?_)
      have hnot : q ∉ compDlo Dc := Finset.disjoint_right.mp (compDisj_lo_hi Dc) hq
      simp [hnot] }

private def compSplitH (Dc : Finset Query) :
    (compDhi Dc → BitVec 256) ≃ (compDm Dc → BitVec 256) × (compDw Dc → BitVec 256) :=
  { toFun := fun g =>
      (fun ⟨q, hq⟩ => g ⟨q, Finset.mem_union_left _ hq⟩,
       fun ⟨q, hq⟩ => g ⟨q, Finset.mem_union_right _ hq⟩)
    invFun := fun ⟨g1, g2⟩ ⟨q, hq⟩ =>
      if h1 : q ∈ compDm Dc then g1 ⟨q, h1⟩
      else g2 ⟨q, (Finset.mem_union.mp hq).resolve_left h1⟩
    left_inv := fun g => by funext ⟨q, hq⟩; dsimp only; split_ifs <;> rfl
    right_inv := fun ⟨g1, g2⟩ => by
      refine Prod.ext (funext fun ⟨q, hq⟩ => by simp [hq]) (funext fun ⟨q, hq⟩ => ?_)
      have hnot : q ∉ compDm Dc := Finset.disjoint_right.mp (compDisj_m_w Dc) hq
      simp [hnot] }

private noncomputable def compHOf (Dc : Finset Query) (glo : compDlo Dc → BitVec 256)
    (gm : compDm Dc → BitVec 256) (gw : compDw Dc → BitVec 256) : Hash :=
  extend Dc ∅ ((compSplitD Dc).symm (glo, (compSplitH Dc).symm (gm, gw)))

private noncomputable def compH0Of (Dc : Finset Query) (glo : compDlo Dc → BitVec 256) : Hash :=
  compHOf Dc glo (fun _ => 0) (fun _ => 0)

private theorem compHOf_lo (Dc : Finset Query) (glo : compDlo Dc → BitVec 256)
    (gm : compDm Dc → BitVec 256) (gw : compDw Dc → BitVec 256) (q : Query) (hq : q ∈ compDlo Dc) :
    compHOf Dc glo gm gw q = glo ⟨q, hq⟩ := by
  have hqc : q ∈ Dc := compUnion Dc ▸ Finset.mem_union_left _ hq
  simp [compHOf, extend, hqc, compSplitD, hq]

private theorem compHOf_m (Dc : Finset Query) (glo : compDlo Dc → BitVec 256)
    (gm : compDm Dc → BitVec 256) (gw : compDw Dc → BitVec 256) (q : Query) (hq : q ∈ compDm Dc) :
    compHOf Dc glo gm gw q = gm ⟨q, hq⟩ := by
  have hqc : q ∈ Dc := compUnion Dc ▸ Finset.mem_union_right _ (Finset.mem_union_left _ hq)
  have hnl : q ∉ compDlo Dc := Finset.disjoint_right.mp (compDisj_lo_m Dc) hq
  simp [compHOf, extend, hqc, compSplitD, compSplitH, hnl, hq]

private theorem compHOf_w (Dc : Finset Query) (glo : compDlo Dc → BitVec 256)
    (gm : compDm Dc → BitVec 256) (gw : compDw Dc → BitVec 256) (q : Query) (hq : q ∈ compDw Dc) :
    compHOf Dc glo gm gw q = gw ⟨q, hq⟩ := by
  have hqc : q ∈ Dc := compUnion Dc ▸ Finset.mem_union_right _ (Finset.mem_union_right _ hq)
  have hnl : q ∉ compDlo Dc := Finset.disjoint_right.mp (compDisj_lo_w Dc) hq
  have hnm : q ∉ compDm Dc := Finset.disjoint_right.mp (compDisj_m_w Dc) hq
  simp [compHOf, extend, hqc, compSplitD, compSplitH, hnl, hnm]

private theorem compHOf_tag_lo (Dc : Finset Query) (glo : compDlo Dc → BitVec 256)
    (gm1 gm2 : compDm Dc → BitVec 256) (gw1 gw2 : compDw Dc → BitVec 256) (q : Query)
    (hm : queryTag q ≠ TAG_H_MSG) (hw : queryTag q ≠ TAG_H_WOTS) :
    compHOf Dc glo gm1 gw1 q = compHOf Dc glo gm2 gw2 q := by
  by_cases hqc : q ∈ Dc
  · have hlo : q ∈ compDlo Dc := Finset.mem_filter.mpr ⟨hqc, hm, hw⟩
    rw [compHOf_lo Dc glo gm1 gw1 q hlo, compHOf_lo Dc glo gm2 gw2 q hlo]
  · simp [compHOf, extend, hqc]

private theorem compMem_Dw {Dc : Finset Query} (hW : allHWotsSet ⊆ Dc) (sk : SecretKey)
    (glo : compDlo Dc → BitVec 256) {l x c : Nat} (hl : l < D_LAYERS) (hx : x < nL l)
    (hc : c < htMaxCtr l) :
    wireHWots l (x / 2 ^ htHeight l) (x % 2 ^ htHeight l) c
      (canonLayerInput (compH0Of Dc glo) (skSeedOf sk) l (x * 2 ^ htBitOffset l)).1
      (canonLayerInput (compH0Of Dc glo) (skSeedOf sk) l (x * 2 ^ htBitOffset l)).2 ∈ compDw Dc := by
  exact Finset.mem_filter.mpr ⟨hW (mem_allHWotsSet hl hx hc _ _), queryTag_wireHWots ..⟩

private noncomputable def compQB {Dc : Finset Query} (hW : allHWotsSet ⊆ Dc) (sk : SecretKey)
    (glo : compDlo Dc → BitVec 256) (l x : Nat) (hl : l < D_LAYERS) (hx : x < nL l) :
    Finset (compDw Dc) :=
  (Finset.range (htMaxCtr l)).attach.image fun ⟨c, hc⟩ =>
    ⟨wireHWots l (x / 2 ^ htHeight l) (x % 2 ^ htHeight l) c
      (canonLayerInput (compH0Of Dc glo) (skSeedOf sk) l (x * 2 ^ htBitOffset l)).1
      (canonLayerInput (compH0Of Dc glo) (skSeedOf sk) l (x * 2 ^ htBitOffset l)).2,
     compMem_Dw hW sk glo hl hx (Finset.mem_range.mp hc)⟩

private theorem compQB_card {Dc : Finset Query} (hW : allHWotsSet ⊆ Dc) (sk : SecretKey)
    (glo : compDlo Dc → BitVec 256) {l x : Nat} (hl : l < D_LAYERS) (hx : x < nL l) :
    (compQB hW sk glo l x hl hx).card = htMaxCtr l := by
  unfold compQB
  rw [Finset.card_image_of_injective]
  · simp
  · intro ⟨c1, hc1⟩ ⟨c2, hc2⟩ heq
    have hq := congrArg Subtype.val heq
    have htr : x / 2 ^ htHeight l < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _)
      (lt_of_lt_of_le hx (le_trans (nL_le_HT_INST l) (by unfold HT_INST; omega)))
    have hlf : x % 2 ^ htHeight l < 2 ^ 12 :=
      lt_of_lt_of_le (Nat.mod_lt x (by positivity : 0 < 2 ^ htHeight l))
        (Nat.pow_le_pow_right (by decide) ((htHeight_le_10 hl).trans (by decide)))
    have hctr24 := htMaxCtr_lt_24 hl
    have hinj := wireHWots_inj (by unfold D_LAYERS at hl; omega) (by unfold D_LAYERS at hl; omega)
      htr htr hlf hlf (lt_trans (Finset.mem_range.mp hc1) hctr24) (lt_trans (Finset.mem_range.mp hc2) hctr24) hq
    exact Subtype.ext hinj.2.2.2.1

private theorem compQB_disj {Dc : Finset Query} (hW : allHWotsSet ⊆ Dc) (sk : SecretKey)
    (glo : compDlo Dc → BitVec 256) {l1 x1 l2 x2 : Nat}
    (hl1 : l1 < D_LAYERS) (hx1 : x1 < nL l1) (hl2 : l2 < D_LAYERS) (hx2 : x2 < nL l2)
    (hne : (l1, x1) ≠ (l2, x2)) :
    Disjoint (compQB hW sk glo l1 x1 hl1 hx1) (compQB hW sk glo l2 x2 hl2 hx2) := by
  rw [Finset.disjoint_left]
  intro q h1 h2
  simp only [compQB, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at h1 h2
  rcases h1 with ⟨c1, hc1, hq1⟩; rcases h2 with ⟨c2, hc2, hq2⟩
  have hq := congrArg Subtype.val (hq1.trans hq2.symm)
  dsimp only at hq
  have htr : ∀ l x, x < nL l → x / 2 ^ htHeight l < 2 ^ 64 := fun l x hx =>
    lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le hx (le_trans (nL_le_HT_INST l) (by unfold HT_INST; omega)))
  have hlf : ∀ l x, l < D_LAYERS → x % 2 ^ htHeight l < 2 ^ 12 := fun l x hl =>
    lt_of_lt_of_le (Nat.mod_lt x (by positivity : 0 < 2 ^ htHeight l))
      (Nat.pow_le_pow_right (by norm_num) ((htHeight_le_10 hl).trans (by norm_num)))
  have hl1' : l1 < 2 ^ 4 := by unfold D_LAYERS at hl1; omega
  have hl2' : l2 < 2 ^ 4 := by unfold D_LAYERS at hl2; omega
  have hc1' : c1 < 2 ^ 24 := lt_trans (Finset.mem_range.mp hc1) (htMaxCtr_lt_24 hl1)
  have hc2' : c2 < 2 ^ 24 := lt_trans (Finset.mem_range.mp hc2) (htMaxCtr_lt_24 hl2)
  have hinj := wireHWots_inj hl1' hl2' (htr l1 x1 hx1) (htr l2 x2 hx2) (hlf l1 x1 hl1) (hlf l2 x2 hl2) hc1' hc2' hq
  obtain ⟨hlEq, htrEq, hlfEq, _⟩ := hinj
  have hxEq : x1 = x2 := by
    rw [← Nat.div_add_mod x1 (2 ^ htHeight l1), ← Nat.div_add_mod x2 (2 ^ htHeight l2),
        htrEq, hlfEq, hlEq]
  exact hne (Prod.ext hlEq hxEq)

private theorem comp_layerFails_QB {Dc : Finset Query} (hW : allHWotsSet ⊆ Dc) (sk : SecretKey)
    (glo : compDlo Dc → BitVec 256) (gm : compDm Dc → BitVec 256) (gw : compDw Dc → BitVec 256)
    {l x : Nat} (hl : l < D_LAYERS) (hx : x < nL l) :
    layerFails (compHOf Dc glo gm gw) (skSeedOf sk) l (x * 2 ^ htBitOffset l) ↔
      ∀ q ∈ compQB hW sk glo l x hl hx, decodeHWots l (gw q) = none := by
  unfold layerFails
  rw [Nat.mul_div_cancel _ (by positivity), eval_searchLoop_eq_none_iff]
  have hcan : canonLayerInput (compHOf Dc glo gm gw) (skSeedOf sk) l (x * 2 ^ htBitOffset l) =
      canonLayerInput (compH0Of Dc glo) (skSeedOf sk) l (x * 2 ^ htBitOffset l) :=
    canonLayerInput_congr_hash (skSeedOf sk) l _ (fun q hm hw => compHOf_tag_lo Dc glo gm _ gw _ q hm hw)
  rw [hcan]
  constructor
  · intro hall q hq
    simp only [compQB, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hq
    rcases hq with ⟨c, hc, rfl⟩
    have h1 := hall c (Finset.mem_range.mp hc)
    rw [Nat.zero_add, compHOf_w Dc glo gm gw _ (compMem_Dw hW sk glo hl hx (Finset.mem_range.mp hc))] at h1
    exact h1
  · intro hall c hc
    rw [Nat.zero_add, compHOf_w Dc glo gm gw _ (compMem_Dw hW sk glo hl hx hc)]
    exact hall ⟨_, compMem_Dw hW sk glo hl hx hc⟩ (by
      simp only [compQB, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨c, Finset.mem_range.mpr hc, rfl⟩)

private noncomputable def compBadSet {Dc : Finset Query} (hW : allHWotsSet ⊆ Dc) (sk : SecretKey)
    (glo : compDlo Dc → BitVec 256) (gw : compDw Dc → BitVec 256) (l : Nat) (hl : l < D_LAYERS) :
    Finset Nat :=
  (Finset.range (nL l)).filter fun x =>
    if hx : x < nL l then ∀ q ∈ compQB hW sk glo l x hl hx, decodeHWots l (gw q) = none else False

private def compConcBad {Dc : Finset Query} (hW : allHWotsSet ⊆ Dc) (sk : SecretKey)
    (glo : compDlo Dc → BitVec 256) (gw : compDw Dc → BitVec 256) : Prop :=
  ∃ (l : Nat) (hl : l < D_LAYERS), nL l / 16 ≤ (compBadSet hW sk glo gw l hl).card

open Classical in
private theorem comp_good_pos_ge {Dc : Finset Query} (hW : allHWotsSet ⊆ Dc) (sk : SecretKey)
    (glo : compDlo Dc → BitVec 256) (gm : compDm Dc → BitVec 256) (gw : compDw Dc → BitVec 256)
    (hnc : ¬ compConcBad hW sk glo gw) :
    HT_INST - HT_INST / 4 ≤
      ((Finset.range HT_INST).filter fun pos =>
        ∀ l < D_LAYERS, ¬ layerFails (compHOf Dc glo gm gw) (skSeedOf sk) l pos).card := by
  have hbad_le : ((Finset.range HT_INST).filter fun pos =>
      ∃ l < D_LAYERS, layerFails (compHOf Dc glo gm gw) (skSeedOf sk) l pos).card ≤ HT_INST / 4 := by
    have hlayer : ∀ l (hl : l < D_LAYERS),
        ((Finset.range HT_INST).filter fun pos =>
          layerFails (compHOf Dc glo gm gw) (skSeedOf sk) l pos).card ≤ HT_INST / 16 := by
      intro l hl
      have hsub : ((Finset.range HT_INST).filter fun pos =>
            layerFails (compHOf Dc glo gm gw) (skSeedOf sk) l pos) ⊆
          (compBadSet hW sk glo gw l hl).biUnion fun x =>
            (Finset.range HT_INST).filter fun pos => pos / 2 ^ htBitOffset l = x := by
        intro pos hp; simp only [Finset.mem_filter, Finset.mem_range] at hp
        have hx : pos / 2 ^ htBitOffset l < nL l :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, nL_mul hl]; exact hp.1)
        refine Finset.mem_biUnion.mpr
          ⟨pos / 2 ^ htBitOffset l, ?_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.1, rfl⟩⟩
        simp only [compBadSet, Finset.mem_filter, Finset.mem_range, hx, ↓reduceDIte, true_and]
        rw [← comp_layerFails_QB hW sk glo gm gw hl hx]
        exact (layerFails_congr _ _ l _ pos (by rw [Nat.mul_div_cancel _ (by positivity)])).mpr hp.2
      have hcls : ∀ x, ((Finset.range HT_INST).filter fun pos => pos / 2 ^ htBitOffset l = x).card ≤ 2 ^ htBitOffset l := fun x => by
        have hsub2 : ((Finset.range HT_INST).filter fun pos => pos / 2 ^ htBitOffset l = x) ⊆
            (Finset.range (2 ^ htBitOffset l)).image fun r => x * 2 ^ htBitOffset l + r := by
          intro pos hp; simp only [Finset.mem_filter, Finset.mem_range] at hp
          refine Finset.mem_image.mpr ⟨pos % 2 ^ htBitOffset l, Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
          rw [← hp.2, Nat.mul_comm, Nat.div_add_mod]
        exact (Finset.card_le_card hsub2).trans (Finset.card_image_le.trans (by simp))
      have hcard_bad : (compBadSet hW sk glo gw l hl).card ≤ nL l / 16 := by
        by_contra hgt; push_neg at hgt; exact hnc ⟨l, hl, hgt.le⟩
      calc ((Finset.range HT_INST).filter fun pos => layerFails (compHOf Dc glo gm gw) (skSeedOf sk) l pos).card
          ≤ ((compBadSet hW sk glo gw l hl).biUnion fun x =>
              (Finset.range HT_INST).filter fun pos => pos / 2 ^ htBitOffset l = x).card := Finset.card_le_card hsub
        _ ≤ (compBadSet hW sk glo gw l hl).card * 2 ^ htBitOffset l :=
            Finset.card_biUnion_le_card_mul _ _ _ (fun x _ => hcls x)
        _ ≤ (nL l / 16) * 2 ^ htBitOffset l := Nat.mul_le_mul_right _ hcard_bad
        _ ≤ HT_INST / 16 := nL_div16_mul_le hl
    have hunion_b : ((Finset.range HT_INST).filter fun pos =>
          ∃ l < D_LAYERS, layerFails (compHOf Dc glo gm gw) (skSeedOf sk) l pos) ⊆
        (Finset.range D_LAYERS).biUnion fun l =>
          (Finset.range HT_INST).filter fun pos => layerFails (compHOf Dc glo gm gw) (skSeedOf sk) l pos := by
      intro pos hp; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion] at hp ⊢
      obtain ⟨hpos, l, hl, hlf⟩ := hp; exact ⟨l, hl, hpos, hlf⟩
    calc ((Finset.range HT_INST).filter fun pos => ∃ l < D_LAYERS, layerFails (compHOf Dc glo gm gw) (skSeedOf sk) l pos).card
        ≤ ((Finset.range D_LAYERS).biUnion fun l =>
            (Finset.range HT_INST).filter fun pos => layerFails (compHOf Dc glo gm gw) (skSeedOf sk) l pos).card :=
          Finset.card_le_card hunion_b
      _ ≤ (Finset.range D_LAYERS).card * (HT_INST / 16) :=
          Finset.card_biUnion_le_card_mul _ _ _ (fun l hl => hlayer l (Finset.mem_range.mp hl))
      _ ≤ HT_INST / 4 := by
          rw [Finset.card_range, D_LAYERS]
          have h1 : 4 * (HT_INST / 16) ≤ HT_INST / 4 := by unfold HT_INST; decide
          exact h1
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range HT_INST)
    (p := fun pos => ∀ l < D_LAYERS, ¬ layerFails (compHOf Dc glo gm gw) (skSeedOf sk) l pos)
  have hneg_eq : ((Finset.range HT_INST).filter fun pos =>
      ¬ ∀ l < D_LAYERS, ¬ layerFails (compHOf Dc glo gm gw) (skSeedOf sk) l pos) =
      ((Finset.range HT_INST).filter fun pos =>
        ∃ l < D_LAYERS, layerFails (compHOf Dc glo gm gw) (skSeedOf sk) l pos) := by
    ext pos; simp
  rw [hneg_eq, Finset.card_range] at hpart
  exact Nat.sub_le_of_le_add (by linarith [hpart, hbad_le])

private def compBlocks : Finset (Nat × Nat) :=
  (Finset.range D_LAYERS).biUnion fun l => (Finset.range (nL l)).image fun x => (l, x)

private theorem mem_compBlocks (b : Nat × Nat) : b ∈ compBlocks ↔ b.1 < D_LAYERS ∧ b.2 < nL b.1 := by
  simp only [compBlocks, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨l, hl, x, hx, rfl⟩; exact ⟨hl, hx⟩
  · rintro ⟨hl, hx⟩; exact ⟨b.1, hl, b.2, hx, rfl⟩

private def compPats (n : Nat) : Finset (List (Nat × Nat)) := blockPats compBlocks n

private theorem mem_compPats (n : Nat) (β : List (Nat × Nat)) :
    β ∈ compPats n ↔ β.length = n ∧ β.Nodup ∧ ∀ b ∈ β, b ∈ compBlocks := by
  induction n generalizing β with
  | zero =>
    simp only [compPats, blockPats, Finset.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, _, _⟩; exact List.eq_nil_of_length_eq_zero h
  | succ n ih =>
    simp only [compPats, blockPats, Finset.mem_biUnion, Finset.mem_map, Finset.mem_filter,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨b, hb, β', ⟨hβ', hnot⟩, rfl⟩
      obtain ⟨hl, hnd, hall⟩ := (ih β').mp hβ'
      refine ⟨by simp [hl], List.nodup_cons.mpr ⟨hnot, hnd⟩, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hb
      · exact hall x hx'
    · rintro ⟨hl, hnd, hall⟩
      cases β with
      | nil => simp at hl
      | cons b β' =>
        obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
        exact ⟨b, hall b (List.mem_cons_self ..), β',
          ⟨(ih β').mpr ⟨by simp at hl; omega, hnd', fun x hx => hall x (List.mem_cons_of_mem _ hx)⟩, hnot⟩, rfl⟩

private noncomputable def wBlock (b : Nat × Nat) : ENNReal :=
  ENNReal.ofReal ((4 : ℝ) / (3 * (nL b.1 : ℝ)) * ((1 : ℝ) / 2) ^ 35)

private theorem sum_compBlocks :
    ∑ b ∈ compBlocks, wBlock b = ENNReal.ofReal (((16 : ℝ) / 3) * ((1 : ℝ) / 2) ^ 35) := by
  have hdisj_B : ∀ l1 ∈ Finset.range D_LAYERS, ∀ l2 ∈ Finset.range D_LAYERS, l1 ≠ l2 →
      Disjoint ((Finset.range (nL l1)).image fun x => (l1, x)) ((Finset.range (nL l2)).image fun x => (l2, x)) := by
    intro l1 _ l2 _ hne; rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_image] at h1 h2; rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
    exact hne (Prod.mk.inj h).1.symm
  rw [compBlocks, Finset.sum_biUnion hdisj_B]
  have hterm : ∀ l ∈ Finset.range D_LAYERS,
      ∑ b ∈ (Finset.range (nL l)).image (fun x => (l, x)), wBlock b =
        ENNReal.ofReal (((4 : ℝ) / 3) * ((1 : ℝ) / 2) ^ 35) := by
    intro l hl
    have hnl_pos : (0 : ℝ) < (nL l : ℝ) := by
      have hl' := Finset.mem_range.mp hl
      have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl'; omega
      rcases this with rfl | rfl | rfl | rfl <;> (unfold nL HT_INST htBitOffset; norm_num)
    rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
    simp only [wBlock, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    have hne : (nL l : ℝ) ≠ 0 := ne_of_gt hnl_pos
    field_simp [hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, D_LAYERS, nsmul_eq_mul, Nat.cast_ofNat]
  rw [show (4 : ENNReal) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

private theorem sum_compPats_le (k : Nat) :
    ∑ β ∈ compPats k, (β.map wBlock).prod ≤
      ENNReal.ofReal ((((16 : ℝ) / 3) * ((1 : ℝ) / 2) ^ 35) ^ k) := by
  induction k with
  | zero => simp [compPats, blockPats]
  | succ k ih =>
    rw [ENNReal.ofReal_pow (by positivity), pow_succ']
    have hdisj_P : ∀ b1 ∈ compBlocks, ∀ b2 ∈ compBlocks, b1 ≠ b2 →
        Disjoint (((compPats k).filter fun β => b1 ∉ β).map ⟨List.cons b1, List.cons_injective⟩)
                 (((compPats k).filter fun β => b2 ∉ β).map ⟨List.cons b2, List.cons_injective⟩) := by
      intro b1 _ b2 _ hne; rw [Finset.disjoint_left]; intro β h1 h2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; exact hne (List.cons.inj h).1.symm
    calc ∑ β ∈ compPats (k + 1), (β.map wBlock).prod
        = ∑ b ∈ compBlocks, ∑ β ∈ (compPats k).filter (fun β => b ∉ β), wBlock b * (β.map wBlock).prod := by
          simp only [compPats] at hdisj_P
          simp only [compPats, blockPats]; rw [Finset.sum_biUnion hdisj_P]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_map]; exact Finset.sum_congr rfl fun _ _ => rfl
      _ ≤ ∑ b ∈ compBlocks, wBlock b * ∑ β ∈ compPats k, (β.map wBlock).prod := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [← Finset.mul_sum]; exact mul_le_mul' le_rfl (Finset.sum_le_sum_of_subset (Finset.filter_subset ..))
      _ = (∑ b ∈ compBlocks, wBlock b) * ∑ β ∈ compPats k, (β.map wBlock).prod := (Finset.sum_mul ..).symm
      _ ≤ ENNReal.ofReal (((16 : ℝ) / 3) * ((1 : ℝ) / 2) ^ 35) *
            ENNReal.ofReal ((((16 : ℝ) / 3) * ((1 : ℝ) / 2) ^ 35) ^ k) := by
          rw [sum_compBlocks]; exact mul_le_mul' le_rfl ih
      _ = _ := by rw [ENNReal.ofReal_pow (by positivity)]

attribute [irreducible] compBlocks compPats

private theorem completeness_final_num :
    4 * ENNReal.ofReal (((1 : ℝ) / 2) ^ 570) +
      (2 ^ 256 : ENNReal) * (ENNReal.ofReal (((1 : ℝ) / 2) ^ 386) +
        ENNReal.ofReal ((((16 : ℝ) / 3) * ((1 : ℝ) / 2) ^ 35) ^ (REJ_CAP + 1))) ≤ FAILURE := by
  have hreal : 4 * ((1 : ℝ) / 2) ^ 570 +
      (2 : ℝ) ^ 256 * (((1 : ℝ) / 2) ^ 386 + (((16 : ℝ) / 3) * ((1 : ℝ) / 2) ^ 35) ^ (REJ_CAP + 1)) ≤
      ((1 : ℝ) / 2) ^ 128 := by
    have hcap := cap_tail_real
    have h1 : (2 : ℝ) ^ 256 * ((1 : ℝ) / 2) ^ 386 = ((1 : ℝ) / 2) ^ 130 := by
      have : (386 : Nat) = 256 + 130 := by decide
      rw [this, pow_add, ← mul_assoc, ← mul_pow]
      norm_num
    have h570 : (4 : ℝ) * ((1 : ℝ) / 2) ^ 570 ≤ ((1 : ℝ) / 2) ^ 130 := by
      have hpow : ((1 : ℝ) / 2) ^ 570 ≤ ((1 : ℝ) / 2) ^ 132 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hmul : (4 : ℝ) * ((1 : ℝ) / 2) ^ 570 ≤ (4 : ℝ) * ((1 : ℝ) / 2) ^ 132 :=
        mul_le_mul_of_nonneg_left hpow (by norm_num)
      have heq : (4 : ℝ) * ((1 : ℝ) / 2) ^ 132 = ((1 : ℝ) / 2) ^ 130 := by
        have : (132 : Nat) = 2 + 130 := by decide
        rw [this, pow_add, ← mul_assoc]
        have h4 : (4 : ℝ) * ((1 : ℝ) / 2) ^ 2 = 1 := by norm_num
        rw [h4, one_mul]
      exact hmul.trans_eq heq
    have hsum : ((1 : ℝ) / 2) ^ 130 + ((1 : ℝ) / 2) ^ 130 + ((1 : ℝ) / 2) ^ 130 ≤ ((1 : ℝ) / 2) ^ 128 := by
      have : (130 : Nat) = 2 + 128 := by decide
      rw [this, pow_add]
      have h4 : ((1 : ℝ) / 2) ^ 2 = 1 / 4 := by norm_num
      rw [h4]
      have hpos : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ 128 := by positivity
      linarith
    calc 4 * ((1 : ℝ) / 2) ^ 570 +
            (2 : ℝ) ^ 256 * (((1 : ℝ) / 2) ^ 386 + (((16 : ℝ) / 3) * ((1 : ℝ) / 2) ^ 35) ^ (REJ_CAP + 1))
        = (4 * ((1 : ℝ) / 2) ^ 570 + (2 : ℝ) ^ 256 * ((1 : ℝ) / 2) ^ 386) +
            (2 : ℝ) ^ 256 * (((16 : ℝ) / 3) * ((1 : ℝ) / 2) ^ 35) ^ (REJ_CAP + 1) := by
          rw [mul_add, ← add_assoc]
      _ ≤ (((1 : ℝ) / 2) ^ 130 + ((1 : ℝ) / 2) ^ 130) + ((1 : ℝ) / 2) ^ 130 :=
            add_le_add (add_le_add h570 (le_of_eq h1)) hcap
      _ ≤ ((1 : ℝ) / 2) ^ 128 := hsum
  have hof := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)] at hof
  have h4 : ENNReal.ofReal (4 : ℝ) = (4 : ENNReal) := by norm_num
  have h256 : ENNReal.ofReal ((2 : ℝ) ^ 256) = (2 ^ 256 : ENNReal) := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rw [h4, h256] at hof
  refine hof.trans (le_of_eq ?_)
  unfold FAILURE
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div, ← ENNReal.inv_pow, one_div]

private theorem failMass_eq_card_subtype_any {β : Type} (decode : BitVec 256 → Option β)
    [d : DecidablePred (fun u : BitVec 256 => decode u = none)] :
    failMass decode =
      (@Fintype.card {u : BitVec 256 // decode u = none} (@Subtype.fintype _ _ d _) : ENNReal) / 2 ^ 256 := by
  rw [failMass_eq_card_subtype]

open Classical in
private theorem completeness_conc_bound {Dc : Finset Query} (hW : allHWotsSet ⊆ Dc)
    (sk : SecretKey) (glo : compDlo Dc → BitVec 256) :
    (Fintype.card {gw : compDw Dc → BitVec 256 // compConcBad hW sk glo gw} : ENNReal) ≤
      4 * ENNReal.ofReal (((1 : ℝ) / 2) ^ 570) * (Fintype.card (compDw Dc → BitVec 256) : ENNReal) := by
  set Tw : ENNReal := (Fintype.card (compDw Dc → BitVec 256) : ENNReal)
  have hlayer : ∀ l (hl : l < D_LAYERS),
      (Fintype.card {gw : compDw Dc → BitVec 256 // nL l / 16 ≤ (compBadSet hW sk glo gw l hl).card} : ENNReal) ≤
        ENNReal.ofReal (((1 : ℝ) / 2) ^ 570) * Tw := by
    intro l hl
    set k := nL l / 16
    let Pset := (Finset.range (nL l)).powersetCard k
    have hsub : (Finset.univ.filter fun gw : compDw Dc → BitVec 256 => k ≤ (compBadSet hW sk glo gw l hl).card) ⊆
        Pset.biUnion fun S => Finset.univ.filter fun gw : compDw Dc → BitVec 256 =>
          ∀ x ∈ S, ∀ hx : x < nL l, ∀ q ∈ compQB hW sk glo l x hl hx, decodeHWots l (gw q) = none := by
      intro gw hgw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hgw
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hgw
      refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨hSsub.trans (Finset.filter_subset ..), hScard⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro x hxS hxlt q hq
      have hxb := Finset.mem_filter.mp (hSsub hxS)
      simp only [hxlt, ↓reduceDIte] at hxb
      exact hxb.2 q hq
    have hbi : ∀ S ∈ Pset,
        (Fintype.card {gw : compDw Dc → BitVec 256 //
          ∀ x ∈ S, ∀ hx : x < nL l, ∀ q ∈ compQB hW sk glo l x hl hx, decodeHWots l (gw q) = none} : ENNReal) =
          failMass (decodeHWots l) ^ (k * htMaxCtr l) * Tw := by
      intro S hS
      obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS
      let Qunion : Finset (compDw Dc) := S.attach.biUnion fun ⟨x, hx⟩ =>
        compQB hW sk glo l x hl (Finset.mem_range.mp (hSsub hx))
      have hQcard : Qunion.card = k * htMaxCtr l := by
        rw [Finset.card_biUnion]
        · rw [Finset.sum_congr rfl (g := fun _ => htMaxCtr l)
            (fun x _ => by rcases x with ⟨x, hx⟩; exact compQB_card hW sk glo hl (Finset.mem_range.mp (hSsub hx)))]
          simp [hScard]
        · intro ⟨x1, hx1⟩ _ ⟨x2, hx2⟩ _ hne
          exact compQB_disj hW sk glo hl _ hl _ (fun h => hne (Subtype.ext (Prod.mk.inj h).2))
      have heq : Fintype.card {gw : compDw Dc → BitVec 256 //
            ∀ x ∈ S, ∀ hx : x < nL l, ∀ q ∈ compQB hW sk glo l x hl hx, decodeHWots l (gw q) = none} =
          Fintype.card {gw : compDw Dc → BitVec 256 // ∀ q ∈ Qunion, decodeHWots l (gw q) = none} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun gw => by
          simp only [Qunion, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
          constructor
          · rintro h q ⟨x, hx, hq⟩; exact h x hx (Finset.mem_range.mp (hSsub hx)) q hq
          · intro h x hx hxlt q hq; exact h q ⟨x, hx, hq⟩)
      rw [heq]
      have hrat := ratio_fun_forall Qunion (fun u => decodeHWots l u = none)
      rw [hQcard, ← failMass_eq_card_subtype_any (decodeHWots l)] at hrat
      have hTw0 : Tw ≠ 0 := card_fun_bv256_ne0 (compDw Dc)
      have hTwt : Tw ≠ ⊤ := ENNReal.natCast_ne_top _
      rw [← hrat, ENNReal.div_mul_cancel hTw0 hTwt]
    calc (Fintype.card {gw : compDw Dc → BitVec 256 // k ≤ (compBadSet hW sk glo gw l hl).card} : ENNReal)
        = ((Finset.univ.filter fun gw : compDw Dc → BitVec 256 => k ≤ (compBadSet hW sk glo gw l hl).card).card : ENNReal) := by
          rw [Fintype.card_subtype]
      _ ≤ ((∑ S ∈ Pset, (Finset.univ.filter fun gw : compDw Dc → BitVec 256 =>
            ∀ x ∈ S, ∀ hx : x < nL l, ∀ q ∈ compQB hW sk glo l x hl hx, decodeHWots l (gw q) = none).card : Nat) : ENNReal) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ = ∑ S ∈ Pset, failMass (decodeHWots l) ^ (k * htMaxCtr l) * Tw := by
          rw [Nat.cast_sum]; apply Finset.sum_congr rfl; intro S hS
          rw [← Fintype.card_subtype]; exact hbi S hS
      _ = ((nL l).choose k : ENNReal) * failMass (decodeHWots l) ^ (k * htMaxCtr l) * Tw := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_range, mul_assoc]
      _ ≤ ENNReal.ofReal (((1 : ℝ) / 2) ^ 570) * Tw :=
          mul_le_mul' (conc_tail hl) le_rfl
  have hunion_c : (Finset.univ.filter fun gw : compDw Dc → BitVec 256 => compConcBad hW sk glo gw) ⊆
      (Finset.range D_LAYERS).attach.biUnion fun ⟨l, hl⟩ =>
        Finset.univ.filter fun gw : compDw Dc → BitVec 256 => nL l / 16 ≤ (compBadSet hW sk glo gw l (Finset.mem_range.mp hl)).card := by
    intro gw hgw; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_attach, Subtype.exists] at hgw ⊢
    obtain ⟨l, hl, hc⟩ := hgw; exact ⟨l, Finset.mem_range.mpr hl, hc⟩
  calc (Fintype.card {gw : compDw Dc → BitVec 256 // compConcBad hW sk glo gw} : ENNReal)
      ≤ ∑ x ∈ (Finset.range D_LAYERS).attach,
          (Fintype.card {gw : compDw Dc → BitVec 256 // nL x.1 / 16 ≤ (compBadSet hW sk glo gw x.1 (Finset.mem_range.mp x.2)).card} : ENNReal) := by
        rw [Fintype.card_subtype]
        have h1 := (Finset.card_le_card hunion_c).trans Finset.card_biUnion_le
        have h2 : ((∑ x ∈ (Finset.range D_LAYERS).attach,
            (Finset.univ.filter fun gw : compDw Dc → BitVec 256 =>
              nL x.1 / 16 ≤ (compBadSet hW sk glo gw x.1 (Finset.mem_range.mp x.2)).card).card : Nat) : ENNReal) =
            ∑ x ∈ (Finset.range D_LAYERS).attach,
              (Fintype.card {gw : compDw Dc → BitVec 256 //
                nL x.1 / 16 ≤ (compBadSet hW sk glo gw x.1 (Finset.mem_range.mp x.2)).card} : ENNReal) := by
          rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [Fintype.card_subtype]
        exact (Nat.cast_le.mpr h1).trans (le_of_eq h2)
    _ ≤ ∑ _x ∈ (Finset.range D_LAYERS).attach, ENNReal.ofReal (((1 : ℝ) / 2) ^ 570) * Tw :=
        Finset.sum_le_sum fun x _ => hlayer x.1 (Finset.mem_range.mp x.2)
    _ = 4 * ENNReal.ofReal (((1 : ℝ) / 2) ^ 570) * Tw := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_attach, Finset.card_range, D_LAYERS, Nat.cast_ofNat, mul_assoc]

open Classical in
private theorem completeness_gw_fail {Dc : Finset Query} (hW : allHWotsSet ⊆ Dc)
    (sk : SecretKey) (glo : compDlo Dc → BitVec 256)
    (l : List (Nat × Nat)) (hnd : l.Nodup) (hB : ∀ b ∈ l, b ∈ compBlocks) :
    (Fintype.card {gw : compDw Dc → BitVec 256 //
      ∀ b ∈ l, ∀ (hl : b.1 < D_LAYERS) (hx : b.2 < nL b.1), ∀ q ∈ compQB hW sk glo b.1 b.2 hl hx, decodeHWots b.1 (gw q) = none} : ENNReal) ≤
    (l.map fun _ => ENNReal.ofReal (((1 : ℝ) / 2) ^ 35)).prod * (Fintype.card (compDw Dc → BitVec 256) : ENNReal) := by
  set Tw : ENNReal := (Fintype.card (compDw Dc → BitVec 256) : ENNReal)
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_mul]
    exact Nat.cast_le.mpr (Fintype.card_subtype_le _)
  | cons b bs ihl =>
    obtain ⟨hb_notin, hbs_nd⟩ := List.nodup_cons.mp hnd
    obtain ⟨hbl, hbx⟩ := (mem_compBlocks b).mp (hB b (List.mem_cons_self ..))
    let Qb := compQB hW sk glo b.1 b.2 hbl hbx
    have hdisj_bs : ∀ b' ∈ bs, ∀ (hl' : b'.1 < D_LAYERS) (hx' : b'.2 < nL b'.1),
        Disjoint Qb (compQB hW sk glo b'.1 b'.2 hl' hx') := fun b' hb' hl' hx' =>
      compQB_disj hW sk glo hbl hbx hl' hx' (fun h => hb_notin (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2 ▸ hb'))
    let eSp : (compDw Dc → BitVec 256) ≃ ({q : compDw Dc // q ∈ Qb} → BitVec 256) × ({q : compDw Dc // q ∉ Qb} → BitVec 256) :=
      { toFun := fun gw => (fun ⟨q, _⟩ => gw q, fun ⟨q, _⟩ => gw q)
        invFun := fun ⟨g1, g2⟩ q => if h : q ∈ Qb then g1 ⟨q, h⟩ else g2 ⟨q, h⟩
        left_inv := fun gw => by funext q; dsimp only; split_ifs <;> rfl
        right_inv := fun ⟨g1, g2⟩ => Prod.ext (funext fun ⟨q, h⟩ => by simp [h]) (funext fun ⟨q, h⟩ => by simp [h]) }
    let P1 (g1 : {q : compDw Dc // q ∈ Qb} → BitVec 256) : Prop := ∀ q, decodeHWots b.1 (g1 q) = none
    let P2 (g2 : {q : compDw Dc // q ∉ Qb} → BitVec 256) : Prop :=
      ∀ (b' : Nat × Nat) (hb' : b' ∈ bs) (hl' : b'.1 < D_LAYERS) (hx' : b'.2 < nL b'.1),
        ∀ (q : compDw Dc) (hq : q ∈ compQB hW sk glo b'.1 b'.2 hl' hx'),
          decodeHWots b'.1 (g2 ⟨q, Finset.disjoint_right.mp (hdisj_bs b' hb' hl' hx') hq⟩) = none
    have hcard_split :
        Fintype.card {gw : compDw Dc → BitVec 256 //
          ∀ b' ∈ b :: bs, ∀ (hl' : b'.1 < D_LAYERS) (hx' : b'.2 < nL b'.1), ∀ q ∈ compQB hW sk glo b'.1 b'.2 hl' hx', decodeHWots b'.1 (gw q) = none} =
        Fintype.card {g1 : {q : compDw Dc // q ∈ Qb} → BitVec 256 // P1 g1} *
        Fintype.card {g2 : {q : compDw Dc // q ∉ Qb} → BitVec 256 // P2 g2} := by
      rw [← Fintype.card_prod]
      let e1 : {gw : compDw Dc → BitVec 256 //
          ∀ b' ∈ b :: bs, ∀ (hl' : b'.1 < D_LAYERS) (hx' : b'.2 < nL b'.1), ∀ q ∈ compQB hW sk glo b'.1 b'.2 hl' hx', decodeHWots b'.1 (gw q) = none} ≃
          {g1 : {q : compDw Dc // q ∈ Qb} → BitVec 256 // P1 g1} × {g2 : {q : compDw Dc // q ∉ Qb} → BitVec 256 // P2 g2} :=
        { toFun := fun ⟨gw, hgw⟩ =>
            (⟨(eSp gw).1, fun ⟨q, hq⟩ => hgw b (List.mem_cons_self ..) hbl hbx q hq⟩,
             ⟨(eSp gw).2, fun b' hb' hl' hx' q hq => hgw b' (List.mem_cons_of_mem _ hb') hl' hx' q hq⟩)
          invFun := fun ⟨⟨g1, hg1⟩, ⟨g2, hg2⟩⟩ => ⟨eSp.symm (g1, g2), fun b' hb' hl' hx' q hq => by
            rcases List.mem_cons.mp hb' with rfl | hb'
            · have hq' : q ∈ Qb := hq; simpa [eSp, hq'] using hg1 ⟨q, hq'⟩
            · have hnot : q ∉ Qb := Finset.disjoint_right.mp (hdisj_bs b' hb' hl' hx') hq
              simpa [eSp, hnot] using hg2 b' hb' hl' hx' q hq⟩
          left_inv := fun ⟨gw, _⟩ => Subtype.ext (eSp.left_inv gw)
          right_inv := fun ⟨⟨g1, _⟩, ⟨g2, _⟩⟩ => by
            have h := eSp.right_inv (g1, g2)
            rw [Prod.mk.injEq]
            exact ⟨Subtype.ext (congrArg Prod.fst h), Subtype.ext (congrArg Prod.snd h)⟩ }
      exact Fintype.card_congr e1
    have hcard_bs :
        Fintype.card {gw : compDw Dc → BitVec 256 //
          ∀ b' ∈ bs, ∀ (hl' : b'.1 < D_LAYERS) (hx' : b'.2 < nL b'.1), ∀ q ∈ compQB hW sk glo b'.1 b'.2 hl' hx', decodeHWots b'.1 (gw q) = none} =
        Fintype.card ({q : compDw Dc // q ∈ Qb} → BitVec 256) *
        Fintype.card {g2 : {q : compDw Dc // q ∉ Qb} → BitVec 256 // P2 g2} := by
      rw [← Fintype.card_prod]
      let e2 : {gw : compDw Dc → BitVec 256 //
          ∀ b' ∈ bs, ∀ (hl' : b'.1 < D_LAYERS) (hx' : b'.2 < nL b'.1), ∀ q ∈ compQB hW sk glo b'.1 b'.2 hl' hx', decodeHWots b'.1 (gw q) = none} ≃
          ({q : compDw Dc // q ∈ Qb} → BitVec 256) × {g2 : {q : compDw Dc // q ∉ Qb} → BitVec 256 // P2 g2} :=
        { toFun := fun ⟨gw, hgw⟩ => ((eSp gw).1, ⟨(eSp gw).2, fun b' hb' hl' hx' q hq => hgw b' hb' hl' hx' q hq⟩)
          invFun := fun ⟨g1, ⟨g2, hg2⟩⟩ => ⟨eSp.symm (g1, g2), fun b' hb' hl' hx' q hq => by
            have hnot : q ∉ Qb := Finset.disjoint_right.mp (hdisj_bs b' hb' hl' hx') hq
            simpa [eSp, hnot] using hg2 b' hb' hl' hx' q hq⟩
          left_inv := fun ⟨gw, _⟩ => Subtype.ext (eSp.left_inv gw)
          right_inv := fun ⟨g1, ⟨g2, _⟩⟩ => by
            have h := eSp.right_inv (g1, g2)
            rw [Prod.mk.injEq]; exact ⟨congrArg Prod.fst h, Subtype.ext (congrArg Prod.snd h)⟩ }
      exact Fintype.card_congr e2
    have hratio1 : (Fintype.card {g1 : {q : compDw Dc // q ∈ Qb} → BitVec 256 // P1 g1} : ENNReal) /
        (Fintype.card ({q : compDw Dc // q ∈ Qb} → BitVec 256) : ENNReal) = failMass (decodeHWots b.1) ^ htMaxCtr b.1 := by
      have h1 : Fintype.card {g1 : {q : compDw Dc // q ∈ Qb} → BitVec 256 // P1 g1} =
          (Fintype.card {u : BitVec 256 // decodeHWots b.1 u = none}) ^ Qb.card := by
        let ef : {g1 : {q : compDw Dc // q ∈ Qb} → BitVec 256 // P1 g1} ≃ ({q : compDw Dc // q ∈ Qb} → {u : BitVec 256 // decodeHWots b.1 u = none}) :=
          { toFun := fun ⟨g, hg⟩ q => ⟨g q, hg q⟩
            invFun := fun f => ⟨fun q => (f q).1, fun q => (f q).2⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [Fintype.card_congr ef, Fintype.card_fun, Fintype.card_coe]
      rw [h1, Fintype.card_fun, card_bitVec_any, Fintype.card_coe, compQB_card hW sk glo hbl hbx,
          failMass_eq_card_subtype]
      simp only [Nat.cast_pow, Nat.cast_ofNat, ENNReal.div_eq_inv_mul, mul_pow, ENNReal.inv_pow]
    have hT1_ne0 : (Fintype.card ({q : compDw Dc // q ∈ Qb} → BitVec 256) : ENNReal) ≠ 0 := card_fun_bv256_ne0 _
    have hT1_net : (Fintype.card ({q : compDw Dc // q ∈ Qb} → BitVec 256) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hmul_eq : (Fintype.card {gw : compDw Dc → BitVec 256 //
          ∀ b' ∈ b :: bs, ∀ (hl' : b'.1 < D_LAYERS) (hx' : b'.2 < nL b'.1), ∀ q ∈ compQB hW sk glo b'.1 b'.2 hl' hx', decodeHWots b'.1 (gw q) = none} : ENNReal) =
        failMass (decodeHWots b.1) ^ htMaxCtr b.1 *
        (Fintype.card {gw : compDw Dc → BitVec 256 //
          ∀ b' ∈ bs, ∀ (hl' : b'.1 < D_LAYERS) (hx' : b'.2 < nL b'.1), ∀ q ∈ compQB hW sk glo b'.1 b'.2 hl' hx', decodeHWots b'.1 (gw q) = none} : ENNReal) := by
      rw [hcard_split, hcard_bs, Nat.cast_mul, Nat.cast_mul, ← hratio1, ← mul_assoc,
          ENNReal.div_mul_cancel hT1_ne0 hT1_net]
    rw [hmul_eq, List.map_cons, List.prod_cons, mul_assoc]
    exact mul_le_mul' (ht_range_fail hbl) (ihl hbs_nd fun x hx => hB x (List.mem_cons_of_mem _ hx))

private theorem M_FTS_le_2_97 : M_FTS ≤ 2 ^ 97 := by
  unfold M_FTS FTS_CTR_BITS; norm_num

attribute [local irreducible] M_FTS

private def compQs {Dc : Finset Query} (hM : allHMsgSet ⊆ Dc) (r0 : RVal) (msg : Message) :
    List (compDm Dc) :=
  (List.range M_FTS).attach.map fun ⟨t, _⟩ =>
    ⟨wireHMsg (rAt r0 t) msg, Finset.mem_filter.mpr ⟨hM (mem_allHMsgSet _ _), queryTag_wireHMsg ..⟩⟩

private theorem compQs_nodup {Dc : Finset Query} (hM : allHMsgSet ⊆ Dc) (r0 : RVal) (msg : Message) :
    (compQs hM r0 msg).Nodup := by
  unfold compQs
  apply List.Nodup.map
  · intro ⟨t1, ht1⟩ ⟨t2, ht2⟩ heq
    have hq := congrArg Subtype.val heq
    have hr := (wireHMsg_inj hq).1
    have ht1' : t1 < 2 ^ 97 := lt_of_lt_of_le (List.mem_range.mp ht1) M_FTS_le_2_97
    have ht2' : t2 < 2 ^ 97 := lt_of_lt_of_le (List.mem_range.mp ht2) M_FTS_le_2_97
    exact Subtype.ext (rAt_inj_of_lt ht1' ht2' hr)
  · exact List.nodup_attach.mpr List.nodup_range

private theorem compQs_len {Dc : Finset Query} (hM : allHMsgSet ⊆ Dc) (r0 : RVal) (msg : Message) :
    (compQs hM r0 msg).length = M_FTS := by
  simp [compQs]

private theorem compQs_map {Dc : Finset Query} (hM : allHMsgSet ⊆ Dc)
    (glo : compDlo Dc → BitVec 256) (r0 : RVal) (msg : Message)
    (gm : compDm Dc → BitVec 256) (gw : compDw Dc → BitVec 256) :
    (compQs hM r0 msg).map gm =
      ((List.range M_FTS).map fun t => wireHMsg (rAt r0 (0 + t)) msg).map (compHOf Dc glo gm gw) := by
  unfold compQs
  rw [List.map_map, List.map_map]
  conv_rhs => rw [← List.attach_map_val]
  refine List.map_congr_left fun ⟨t, _⟩ _ => ?_
  simp only [Function.comp_apply, Nat.zero_add]
  exact (compHOf_m Dc glo gm gw _ (Finset.mem_filter.mpr ⟨hM (mem_allHMsgSet _ _), queryTag_wireHMsg ..⟩)).symm

attribute [irreducible] compQs

private def compGoodU {Dc : Finset Query} (sk : SecretKey) (glo : compDlo Dc → BitVec 256)
    (gw : compDw Dc → BitVec 256) (u : BitVec 256) : Prop :=
  ∃ gd, decodeHMsg u = some gd ∧ ∀ l < D_LAYERS, ¬ layerFails (compHOf Dc glo (fun _ => 0) gw) (skSeedOf sk) l gd.pos.val

private def compHitU (b : Nat × Nat) (u : BitVec 256) : Prop :=
  ∃ gd, decodeHMsg u = some gd ∧ gd.pos.val / 2 ^ htBitOffset b.1 = b.2

private theorem compGoodU_iff_gm {Dc : Finset Query} (hW : allHWotsSet ⊆ Dc) (sk : SecretKey)
    (glo : compDlo Dc → BitVec 256) (gm : compDm Dc → BitVec 256) (gw : compDw Dc → BitVec 256) (u : BitVec 256) :
    (∃ gd, decodeHMsg u = some gd ∧ ∀ l < D_LAYERS, ¬ layerFails (compHOf Dc glo gm gw) (skSeedOf sk) l gd.pos.val) ↔
      compGoodU sk glo gw u := by
  have hlf_eq : ∀ l pos, l < D_LAYERS → pos < HT_INST →
      (layerFails (compHOf Dc glo gm gw) (skSeedOf sk) l pos ↔ layerFails (compHOf Dc glo (fun _ => 0) gw) (skSeedOf sk) l pos) := by
    intro l pos hl hpos
    have hx : pos / 2 ^ htBitOffset l < nL l := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, nL_mul hl]; exact hpos)
    have h1 := layerFails_congr (compHOf Dc glo gm gw) (skSeedOf sk) l pos (pos / 2 ^ htBitOffset l * 2 ^ htBitOffset l)
      (by rw [Nat.mul_div_cancel _ (by positivity)])
    have h2 := layerFails_congr (compHOf Dc glo (fun _ => 0) gw) (skSeedOf sk) l pos (pos / 2 ^ htBitOffset l * 2 ^ htBitOffset l)
      (by rw [Nat.mul_div_cancel _ (by positivity)])
    rw [h1, h2, comp_layerFails_QB hW sk glo gm gw hl hx, comp_layerFails_QB hW sk glo (fun _ => 0) gw hl hx]
  constructor
  · rintro ⟨gd, h1, h2⟩
    exact ⟨gd, h1, fun l hl => (hlf_eq l gd.pos.val hl gd.pos.isLt).not.mp (h2 l hl)⟩
  · rintro ⟨gd, h1, h2⟩
    exact ⟨gd, h1, fun l hl => (hlf_eq l gd.pos.val hl gd.pos.isLt).not.mpr (h2 l hl)⟩

open Classical in
private theorem compGoodU_card {Dc : Finset Query} (hW : allHWotsSet ⊆ Dc) (sk : SecretKey)
    (glo : compDlo Dc → BitVec 256) (gw : compDw Dc → BitVec 256) (hnc : ¬ compConcBad hW sk glo gw) :
    (HT_INST - HT_INST / 4) * (2 ^ PATH_BITS * N_MID ^ R_MID * N_TERM * T_GATE * Q2_HMSG * Q3_HMSG) ≤
      Fintype.card {u : BitVec 256 // compGoodU sk glo gw u} := by
  have hcc : Fintype.card {u : BitVec 256 // compGoodU sk glo gw u} =
      Fintype.card {u : BitVec 256 // ∃ gd, decodeHMsg u = some gd ∧ ∀ l < D_LAYERS, ¬ layerFails (compHOf Dc glo (fun _ => 0) gw) (skSeedOf sk) l gd.pos.val} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
  rw [hcc, card_hmsg_pos (fun pos => ∀ l < D_LAYERS, ¬ layerFails (compHOf Dc glo (fun _ => 0) gw) (skSeedOf sk) l pos.val)]
  have hpos_ge := comp_good_pos_ge hW sk glo (fun _ => 0) gw hnc
  have hfin_eq : Fintype.card {pos : Fin HT_INST // ∀ l < D_LAYERS, ¬ layerFails (compHOf Dc glo (fun _ => 0) gw) (skSeedOf sk) l pos.val} =
      ((Finset.range HT_INST).filter fun pos => ∀ l < D_LAYERS, ¬ layerFails (compHOf Dc glo (fun _ => 0) gw) (skSeedOf sk) l pos).card := by
    rw [Fintype.card_subtype]
    refine Finset.card_bij (fun a _ => a.val) (fun a ha => ?_) (fun _ _ _ _ h => Fin.ext h) (fun b hb => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at ha ⊢; exact ⟨a.isLt, ha⟩
    · simp only [Finset.mem_filter, Finset.mem_range] at hb
      exact ⟨⟨b, hb.1⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hb.2, rfl⟩
  rw [hfin_eq]
  exact Nat.mul_le_mul_right _ hpos_ge

open Classical in
private theorem compHitU_card {b : Nat × Nat} (hbl : b.1 < D_LAYERS) (hbx : b.2 < nL b.1) :
    Fintype.card {u : BitVec 256 // compHitU b u} =
      2 ^ htBitOffset b.1 * (2 ^ PATH_BITS * N_MID ^ R_MID * N_TERM * T_GATE * Q2_HMSG * Q3_HMSG) := by
  have hcc : Fintype.card {u : BitVec 256 // compHitU b u} =
      Fintype.card {u : BitVec 256 // ∃ gd, decodeHMsg u = some gd ∧ gd.pos.val / 2 ^ htBitOffset b.1 = b.2} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
  rw [hcc, card_hmsg_pos (fun pos => pos.val / 2 ^ htBitOffset b.1 = b.2)]
  have hcls : Fintype.card {pos : Fin HT_INST // pos.val / 2 ^ htBitOffset b.1 = b.2} = 2 ^ htBitOffset b.1 := by
    let ec : {pos : Fin HT_INST // pos.val / 2 ^ htBitOffset b.1 = b.2} ≃ Fin (2 ^ htBitOffset b.1) :=
      { toFun := fun ⟨pos, _⟩ => ⟨pos.val % 2 ^ htBitOffset b.1, Nat.mod_lt _ (by positivity)⟩
        invFun := fun r => ⟨⟨b.2 * 2 ^ htBitOffset b.1 + r.val, by
          have hm := nL_mul hbl
          have hle : (b.2 + 1) * 2 ^ htBitOffset b.1 ≤ HT_INST := by
            rw [← hm]; exact Nat.mul_le_mul_right _ hbx
          have := r.isLt; linarith⟩, by
          dsimp only
          rw [Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt r.isLt, Nat.add_zero]⟩
        left_inv := fun ⟨pos, hp⟩ => by
          apply Subtype.ext; apply Fin.ext; dsimp only; rw [← hp, Nat.mul_comm, Nat.div_add_mod]
        right_inv := fun r => by
          apply Fin.ext; dsimp only; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt] }
    rw [Fintype.card_congr ec, Fintype.card_fin]
  rw [hcls]

private theorem EB_imp_good {G1 G2 : BitVec 256 → Prop} (hG : ∀ u, G2 u → G1 u) :
    ∀ (As : List (BitVec 256 → Prop)) (vs : List (BitVec 256)), EB G1 As vs → EB G2 As vs
  | [], _, _ => trivial
  | _ :: _, [], h => h
  | A :: As, u :: vs, Or.inl ⟨h1, h2⟩ => Or.inl ⟨h1, EB_imp_good hG As vs h2⟩
  | A :: As, u :: vs, Or.inr ⟨hng, hrest⟩ => Or.inr ⟨fun h => hng (hG u h), EB_imp_good hG (A :: As) vs hrest⟩

private theorem completeness_msg_cover_pt_gen {Dc : Finset Query} (hW : allHWotsSet ⊆ Dc)
    (sk : SecretKey) (glo : compDlo Dc → BitVec 256) (msg : Message)
    (gm : compDm Dc → BitVec 256) (gw : compDw Dc → BitVec 256)
    (r0 : RVal) (fuel : Nat)
    (hnone : evalWithAnswerFn (compHOf Dc glo gm gw) (signTryLoopMemo (skSeedOf sk) r0 msg fuel 0 [] 0) = none) :
    let us : List (BitVec 256) := ((List.range fuel).map fun t => wireHMsg (rAt r0 (0 + t)) msg).map (compHOf Dc glo gm gw)
    (∀ u ∈ us, ¬ compGoodU sk glo gw u) ∨
    ∃ β ∈ compPats (REJ_CAP + 1),
      (∀ b ∈ β, ∀ (hl : b.1 < D_LAYERS) (hx : b.2 < nL b.1), ∀ q ∈ compQB hW sk glo b.1 b.2 hl hx, decodeHWots b.1 (gw q) = none) ∧
      EB (compGoodU sk glo gw) (β.map compHitU) us := by
  intro us
  rcases signTryLoopMemo_none_cases (compHOf Dc glo gm gw) (skSeedOf sk) r0 msg fuel 0 [] 0
      (by intro b hb; simp at hb) (by decide) hnone with hnoGood | ⟨β, hlen, hnd, hmem, heb⟩
  · left
    intro u hu
    exact fun hgu => hnoGood u hu ((compGoodU_iff_gm hW sk glo gm gw u).mpr hgu)
  · right
    have hβP : β ∈ compPats (REJ_CAP + 1) := (mem_compPats (REJ_CAP + 1) β).mpr
      ⟨Nat.sub_zero (REJ_CAP + 1) ▸ hlen, hnd, fun b hb => (mem_compBlocks b).mpr ⟨(hmem b hb).1, (hmem b hb).2.1⟩⟩
    refine ⟨β, hβP, fun b hb hl hx q hq => ?_, ?_⟩
    · have hfail := (hmem b hb).2.2.1 (b.2 * 2 ^ htBitOffset b.1) (Nat.mul_div_cancel _ (by positivity))
      exact (comp_layerFails_QB hW sk glo gm gw hl hx).mp hfail q hq
    · exact EB_imp_good (fun u hgu => (compGoodU_iff_gm hW sk glo gm gw u).mpr hgu) (β.map compHitU) us heb

private theorem completeness_msg_cover_pt {Dc : Finset Query} (hM : allHMsgSet ⊆ Dc) (hW : allHWotsSet ⊆ Dc)
    (sk : SecretKey) (glo : compDlo Dc → BitVec 256) (msg : Message)
    (gm : compDm Dc → BitVec 256) (gw : compDw Dc → BitVec 256)
    (hnone : evalWithAnswerFn (compHOf Dc glo gm gw) (signIdeal (sk, msg)) = none) :
    let r0 : RVal := rOfAns (compH0Of Dc glo (wirePrfMsg (skPrfOf sk) msg))
    (∀ u ∈ (compQs hM r0 msg).map gm, ¬ compGoodU sk glo gw u) ∨
    ∃ β ∈ compPats (REJ_CAP + 1),
      (∀ b ∈ β, ∀ (hl : b.1 < D_LAYERS) (hx : b.2 < nL b.1), ∀ q ∈ compQB hW sk glo b.1 b.2 hl hx, decodeHWots b.1 (gw q) = none) ∧
      EB (compGoodU sk glo gw) (β.map compHitU) ((compQs hM r0 msg).map gm) := by
  intro r0
  have hr0_eq : rOfAns (compHOf Dc glo gm gw (wirePrfMsg (skPrfOf sk) msg)) = r0 := by
    dsimp only [r0, compH0Of]
    congr 1; exact compHOf_tag_lo Dc glo gm _ gw _ _ (by simp [TAG_PRF_MSG, TAG_H_MSG]) (by simp [TAG_PRF_MSG, TAG_H_WOTS])
  unfold signIdeal at hnone
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, Option.map_eq_none_iff] at hnone
  rw [hr0_eq] at hnone
  have hgen := completeness_msg_cover_pt_gen hW sk glo msg gm gw r0 M_FTS hnone
  rw [← compQs_map hM glo r0 msg gm gw] at hgen
  exact hgen

open Classical in
private theorem completeness_msg_noGood {Dc : Finset Query} (hM : allHMsgSet ⊆ Dc) (hW : allHWotsSet ⊆ Dc)
    (sk : SecretKey) (glo : compDlo Dc → BitVec 256) (r0 : RVal) (msg : Message)
    (gw : compDw Dc → BitVec 256) (hnc : ¬ compConcBad hW sk glo gw) :
    (Fintype.card {gm : compDm Dc → BitVec 256 // ∀ u ∈ (compQs hM r0 msg).map gm, ¬ compGoodU sk glo gw u} : ENNReal) ≤
      ENNReal.ofReal (((1 : ℝ) / 2) ^ 386) * (Fintype.card (compDm Dc → BitVec 256) : ENNReal) := by
  set Tm : ENNReal := (Fintype.card (compDm Dc → BitVec 256) : ENNReal)
  let qs := compQs hM r0 msg
  let qsSet : Finset (compDm Dc) := qs.toFinset
  have hqsc : qsSet.card = M_FTS := by
    rw [List.toFinset_card_of_nodup (compQs_nodup hM r0 msg), compQs_len]
  have heq : Fintype.card {gm : compDm Dc → BitVec 256 // ∀ u ∈ qs.map gm, ¬ compGoodU sk glo gw u} =
      Fintype.card {gm : compDm Dc → BitVec 256 // ∀ q ∈ qsSet, ¬ compGoodU sk glo gw (gm q)} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun gm => by
      simp only [qsSet, List.mem_map, List.mem_toFinset]
      constructor
      · intro h q hq; exact h (gm q) ⟨q, hq, rfl⟩
      · rintro h _ ⟨q, hq, rfl⟩; exact h q hq)
  rw [heq]
  have hrat := ratio_fun_forall qsSet (fun u => ¬ compGoodU sk glo gw u)
  rw [hqsc] at hrat
  have hTm0 : Tm ≠ 0 := card_fun_bv256_ne0 (compDm Dc)
  have hTmt : Tm ≠ ⊤ := ENNReal.natCast_ne_top _
  have hmul_eq : (Fintype.card {gm : compDm Dc → BitVec 256 // ∀ q ∈ qsSet, ¬ compGoodU sk glo gw (gm q)} : ENNReal) =
      ((Fintype.card {u : BitVec 256 // ¬ compGoodU sk glo gw u} : ENNReal) / 2 ^ 256) ^ M_FTS * Tm := by
    rw [← hrat, ENNReal.div_mul_cancel hTm0 hTmt]
  rw [hmul_eq]
  apply mul_le_mul' _ le_rfl
  have hcompl := Fintype.card_subtype_compl (compGoodU sk glo gw)
  rw [card_bitVec_any] at hcompl
  have hge := compGoodU_card hW sk glo gw hnc
  have h34 : 3 * HMSG_PASS = 4 * ((HT_INST - HT_INST / 4) * (2 ^ PATH_BITS * N_MID ^ R_MID * N_TERM * T_GATE * Q2_HMSG * Q3_HMSG)) := by
    have h4 : 4 * (HT_INST - HT_INST / 4) = 3 * HT_INST := by unfold HT_INST; decide
    calc 3 * HMSG_PASS
        = (3 * HT_INST) * (2 ^ PATH_BITS * N_MID ^ R_MID * N_TERM * T_GATE * Q2_HMSG * Q3_HMSG) := by
            unfold HMSG_PASS; ac_rfl
      _ = (4 * (HT_INST - HT_INST / 4)) * (2 ^ PATH_BITS * N_MID ^ R_MID * N_TERM * T_GATE * Q2_HMSG * Q3_HMSG) := by rw [h4]
      _ = _ := by ac_rfl
  have hle_real : ((Fintype.card {u : BitVec 256 // ¬ compGoodU sk glo gw u} : ENNReal) / 2 ^ 256) ≤
      ENNReal.ofReal (1 - (3 * (HMSG_PASS : ℝ)) / (4 * (2 ^ 256 : ℝ))) := by
    have hsub_le : (Fintype.card {u : BitVec 256 // ¬ compGoodU sk glo gw u} : ℝ) ≤
        (2 ^ 256 : ℝ) - (3 * (HMSG_PASS : ℝ)) / 4 := by
      have h1 : (Fintype.card {u : BitVec 256 // ¬ compGoodU sk glo gw u} : ℝ) = (2 ^ 256 : ℝ) - (Fintype.card {u : BitVec 256 // compGoodU sk glo gw u} : ℝ) := by
        have hleG : Fintype.card {u : BitVec 256 // compGoodU sk glo gw u} ≤ 2 ^ 256 := by
          rw [← card_bitVec_any]; exact Fintype.card_subtype_le _
        have : Fintype.card {u : BitVec 256 // ¬ compGoodU sk glo gw u} + Fintype.card {u : BitVec 256 // compGoodU sk glo gw u} = 2 ^ 256 := by omega
        have : ((Fintype.card {u : BitVec 256 // ¬ compGoodU sk glo gw u} + Fintype.card {u : BitVec 256 // compGoodU sk glo gw u} : Nat) : ℝ) = (2 ^ 256 : ℝ) := by exact_mod_cast this
        push_cast at this; linarith
      have h2 : (3 * (HMSG_PASS : ℝ)) / 4 ≤ (Fintype.card {u : BitVec 256 // compGoodU sk glo gw u} : ℝ) := by
        have h3 : ((3 * HMSG_PASS : Nat) : ℝ) = ((4 * ((HT_INST - HT_INST / 4) * (2 ^ PATH_BITS * N_MID ^ R_MID * N_TERM * T_GATE * Q2_HMSG * Q3_HMSG)) : Nat) : ℝ) := by
          exact_mod_cast h34
        have h4 : (((HT_INST - HT_INST / 4) * (2 ^ PATH_BITS * N_MID ^ R_MID * N_TERM * T_GATE * Q2_HMSG * Q3_HMSG) : Nat) : ℝ) ≤
            (Fintype.card {u : BitVec 256 // compGoodU sk glo gw u} : ℝ) := by exact_mod_cast hge
        push_cast at h3 h4; linarith
      linarith
    have hdiv_le : (Fintype.card {u : BitVec 256 // ¬ compGoodU sk glo gw u} : ℝ) / (2 ^ 256 : ℝ) ≤
        1 - (3 * (HMSG_PASS : ℝ)) / (4 * (2 ^ 256 : ℝ)) := by
      rw [div_le_iff₀ (by positivity)]
      have : (1 - (3 * (HMSG_PASS : ℝ)) / (4 * (2 ^ 256 : ℝ))) * (2 ^ 256 : ℝ) = (2 ^ 256 : ℝ) - (3 * (HMSG_PASS : ℝ)) / 4 := by
        field_simp
      linarith
    have hof := ENNReal.ofReal_le_ofReal hdiv_le
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] at hof
    exact hof
  calc _ ≤ (ENNReal.ofReal (1 - (3 * (HMSG_PASS : ℝ)) / (4 * (2 ^ 256 : ℝ)))) ^ M_FTS :=
        pow_le_pow_left' hle_real M_FTS
    _ = ENNReal.ofReal ((1 - (3 * (HMSG_PASS : ℝ)) / (4 * (2 ^ 256 : ℝ))) ^ M_FTS) := by
        rw [ENNReal.ofReal_pow]; rw [sub_nonneg, div_le_one (by positivity)]
        have : (HMSG_PASS : ℝ) ≤ (2 ^ 256 : ℝ) := by exact_mod_cast hmsg_pass_lt.le
        linarith
    _ ≤ ENNReal.ofReal (((1 : ℝ) / 2) ^ 386) := ENNReal.ofReal_le_ofReal msg_tail_real

open Classical in
private theorem completeness_msg_pat {Dc : Finset Query} (hM : allHMsgSet ⊆ Dc) (hW : allHWotsSet ⊆ Dc)
    (sk : SecretKey) (glo : compDlo Dc → BitVec 256) (r0 : RVal) (msg : Message)
    {β : List (Nat × Nat)} (hβ : β ∈ compPats (REJ_CAP + 1)) :
    (Fintype.card {p : (compDm Dc → BitVec 256) × (compDw Dc → BitVec 256) //
        ¬ compConcBad hW sk glo p.2 ∧
        (∀ b ∈ β, ∀ (hl : b.1 < D_LAYERS) (hx : b.2 < nL b.1), ∀ q ∈ compQB hW sk glo b.1 b.2 hl hx, decodeHWots b.1 (p.2 q) = none) ∧
        EB (compGoodU sk glo p.2) (β.map compHitU) ((compQs hM r0 msg).map p.1)} : ENNReal) ≤
      (β.map wBlock).prod *
        ((Fintype.card (compDm Dc → BitVec 256) : ENNReal) * (Fintype.card (compDw Dc → BitVec 256) : ENNReal)) := by
  set Tm : ENNReal := (Fintype.card (compDm Dc → BitVec 256) : ENNReal)
  set Tw : ENNReal := (Fintype.card (compDw Dc → BitVec 256) : ENNReal)
  obtain ⟨hβlen, hβnd, hβB⟩ := (mem_compPats (REJ_CAP + 1) β).mp hβ
  have hgm_f : ∀ gw : compDw Dc → BitVec 256, ¬ compConcBad hW sk glo gw →
      (∀ b ∈ β, ∀ (hl : b.1 < D_LAYERS) (hx : b.2 < nL b.1), ∀ q ∈ compQB hW sk glo b.1 b.2 hl hx, decodeHWots b.1 (gw q) = none) →
      (Fintype.card {gm : compDm Dc → BitVec 256 // EB (compGoodU sk glo gw) (β.map compHitU) ((compQs hM r0 msg).map gm)} : ENNReal) ≤
        (β.map fun b => ENNReal.ofReal ((4 : ℝ) / (3 * (nL b.1 : ℝ)))).prod * Tm := by
    intro gw hnc hfailβ
    have hGne0 : Fintype.card {u : BitVec 256 // compGoodU sk glo gw u} ≠ 0 := by
      have hge := compGoodU_card hW sk glo gw hnc
      have hpos : 0 < (HT_INST - HT_INST / 4) * (2 ^ PATH_BITS * N_MID ^ R_MID * N_TERM * T_GATE * Q2_HMSG * Q3_HMSG) := by
        unfold HT_INST PATH_BITS N_MID R_MID N_TERM T_GATE Q2_HMSG Q3_HMSG; positivity
      omega
    have hdisj_G : ∀ A ∈ β.map compHitU, ∀ u, A u → ¬ compGoodU sk glo gw u := by
      intro A hA u hAu hGu
      simp only [List.mem_map] at hA; rcases hA with ⟨b, hb, rfl⟩
      obtain ⟨hbl, hbx⟩ := (mem_compBlocks b).mp (hβB b hb)
      rcases hAu with ⟨gd1, hd1, hdiv⟩; rcases hGu with ⟨gd2, hd2, hall⟩
      rw [hd1, Option.some.injEq] at hd2; subst hd2
      have hfail_b : layerFails (compHOf Dc glo (fun _ => 0) gw) (skSeedOf sk) b.1 gd1.pos.val := by
        rw [layerFails_congr _ _ b.1 gd1.pos.val (b.2 * 2 ^ htBitOffset b.1)
          (by rw [hdiv, Nat.mul_div_cancel _ (by positivity)])]
        exact (comp_layerFails_QB hW sk glo (fun _ => 0) gw hbl hbx).mpr (hfailβ b hb hbl hbx)
      exact hall b.1 hbl hfail_b
    have hG_cl_eq : @Fintype.card {u : BitVec 256 // compGoodU sk glo gw u} (@Subtype.fintype _ _ (fun u => Classical.propDecidable (compGoodU sk glo gw u)) _) =
        Fintype.card {u : BitVec 256 // compGoodU sk glo gw u} :=
      @Fintype.card_congr _ _ (@Subtype.fintype _ _ (fun u => Classical.propDecidable (compGoodU sk glo gw u)) _) _ (Equiv.refl _)
    have hGne0_cl : @Fintype.card {u : BitVec 256 // compGoodU sk glo gw u} (@Subtype.fintype _ _ (fun u => Classical.propDecidable (compGoodU sk glo gw u)) _) ≠ 0 := by
      rwa [hG_cl_eq]
    have heb := @card_EB_le (compDm Dc) _ _ (compGoodU sk glo gw) hGne0_cl (compQs hM r0 msg) (compQs_nodup hM r0 msg) (β.map compHitU) hdisj_G
    refine heb.trans (mul_le_mul' ?_ le_rfl)
    rw [List.map_map]
    have hprod_le : ∀ (l : List (Nat × Nat)), (∀ b ∈ l, b ∈ compBlocks) →
        (l.map fun b => (@Fintype.card {u : BitVec 256 // compHitU b u} (@Subtype.fintype _ _ (fun u => Classical.propDecidable (compHitU b u)) _) : ENNReal) /
          (@Fintype.card {u : BitVec 256 // compGoodU sk glo gw u} (@Subtype.fintype _ _ (fun u => Classical.propDecidable (compGoodU sk glo gw u)) _) : ENNReal)).prod ≤
        (l.map fun b => ENNReal.ofReal ((4 : ℝ) / (3 * (nL b.1 : ℝ)))).prod := by
      intro l; induction l with
      | nil => intro _; simp only [List.map_nil, List.prod_nil, le_refl]
      | cons b bs ihl =>
        intro hB
        simp only [List.map_cons, List.prod_cons]
        apply mul_le_mul'
        · obtain ⟨hbl, hbx⟩ := (mem_compBlocks b).mp (hB b (List.mem_cons_self ..))
          have hHit_cl_eq : @Fintype.card {u : BitVec 256 // compHitU b u} (@Subtype.fintype _ _ (fun u => Classical.propDecidable (compHitU b u)) _) =
              Fintype.card {u : BitVec 256 // compHitU b u} :=
            @Fintype.card_congr _ _ (@Subtype.fintype _ _ (fun u => Classical.propDecidable (compHitU b u)) _) _ (Equiv.refl _)
          rw [hHit_cl_eq, hG_cl_eq, compHitU_card hbl hbx]
          have hge := compGoodU_card hW sk glo gw hnc
          have hden_pos : (0 : ℝ) < (3 * (nL b.1 : ℝ)) := by
            have : b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 2 ∨ b.1 = 3 := by unfold D_LAYERS at hbl; omega
            rcases this with h | h | h | h <;> (rw [h]; unfold nL HT_INST htBitOffset; norm_num)
          have hrat_eq : ((2 ^ htBitOffset b.1 * (2 ^ PATH_BITS * N_MID ^ R_MID * N_TERM * T_GATE * Q2_HMSG * Q3_HMSG) : Nat) : ENNReal) /
              (((HT_INST - HT_INST / 4) * (2 ^ PATH_BITS * N_MID ^ R_MID * N_TERM * T_GATE * Q2_HMSG * Q3_HMSG) : Nat) : ENNReal) =
              ENNReal.ofReal ((4 : ℝ) / (3 * (nL b.1 : ℝ))) := by
            set C : Nat := 2 ^ PATH_BITS * N_MID ^ R_MID * N_TERM * T_GATE * Q2_HMSG * Q3_HMSG
            have hc_pos : C ≠ 0 := by
              dsimp only [C]; unfold PATH_BITS N_MID R_MID N_TERM T_GATE Q2_HMSG Q3_HMSG; positivity
            rw [Nat.cast_mul (2 ^ htBitOffset b.1) C, Nat.cast_mul (HT_INST - HT_INST / 4) C,
                ENNReal.mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hc_pos) (ENNReal.natCast_ne_top _)]
            rw [ENNReal.ofReal_div_of_pos hden_pos]
            have h43 : 4 * (HT_INST - HT_INST / 4) = 3 * HT_INST := by unfold HT_INST; decide
            have hmul := nL_mul hbl
            have hreal_eq : ((2 ^ htBitOffset b.1 : Nat) : ℝ) / ((HT_INST - HT_INST / 4 : Nat) : ℝ) =
                (4 : ℝ) / (3 * (nL b.1 : ℝ)) := by
              have h1 : (4 : ℝ) * ((HT_INST - HT_INST / 4 : Nat) : ℝ) = 3 * (HT_INST : ℝ) := by exact_mod_cast h43
              have h2 : (nL b.1 : ℝ) * ((2 ^ htBitOffset b.1 : Nat) : ℝ) = (HT_INST : ℝ) := by exact_mod_cast hmul
              have h3 : (0 : ℝ) < ((HT_INST - HT_INST / 4 : Nat) : ℝ) := by unfold HT_INST; norm_num
              rw [div_eq_div_iff (ne_of_gt h3) (ne_of_gt hden_pos)]; linarith
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_div_of_pos (by unfold HT_INST; norm_num : (0 : ℝ) < ((HT_INST - HT_INST / 4 : Nat) : ℝ)),
                hreal_eq, ENNReal.ofReal_div_of_pos hden_pos]
          calc _ ≤ ((2 ^ htBitOffset b.1 * (2 ^ PATH_BITS * N_MID ^ R_MID * N_TERM * T_GATE * Q2_HMSG * Q3_HMSG) : Nat) : ENNReal) /
                (((HT_INST - HT_INST / 4) * (2 ^ PATH_BITS * N_MID ^ R_MID * N_TERM * T_GATE * Q2_HMSG * Q3_HMSG) : Nat) : ENNReal) :=
                ENNReal.div_le_div_left (by exact_mod_cast hge) _
            _ = _ := hrat_eq
        · exact ihl fun x hx => hB x (List.mem_cons_of_mem _ hx)
    exact hprod_le β hβB
  have hgw_fail :
      (Fintype.card {gw : compDw Dc → BitVec 256 //
        ∀ b ∈ β, ∀ (hl : b.1 < D_LAYERS) (hx : b.2 < nL b.1), ∀ q ∈ compQB hW sk glo b.1 b.2 hl hx, decodeHWots b.1 (gw q) = none} : ENNReal) ≤
      (β.map fun _ => ENNReal.ofReal (((1 : ℝ) / 2) ^ 35)).prod * Tw :=
    completeness_gw_fail hW sk glo β hβnd hβB
  let eSig : {p : (compDm Dc → BitVec 256) × (compDw Dc → BitVec 256) //
      ¬ compConcBad hW sk glo p.2 ∧
      (∀ b ∈ β, ∀ (hl : b.1 < D_LAYERS) (hx : b.2 < nL b.1), ∀ q ∈ compQB hW sk glo b.1 b.2 hl hx, decodeHWots b.1 (p.2 q) = none) ∧
      EB (compGoodU sk glo p.2) (β.map compHitU) ((compQs hM r0 msg).map p.1)} ≃
      (gw : {gw : compDw Dc → BitVec 256 // ¬ compConcBad hW sk glo gw ∧
        ∀ b ∈ β, ∀ (hl : b.1 < D_LAYERS) (hx : b.2 < nL b.1), ∀ q ∈ compQB hW sk glo b.1 b.2 hl hx, decodeHWots b.1 (gw q) = none}) ×
      {gm : compDm Dc → BitVec 256 // EB (compGoodU sk glo gw.1) (β.map compHitU) ((compQs hM r0 msg).map gm)} :=
    { toFun := fun ⟨⟨gm, gw⟩, h1, h2, h3⟩ => ⟨⟨gw, h1, h2⟩, ⟨gm, h3⟩⟩
      invFun := fun ⟨⟨gw, h1, h2⟩, ⟨gm, h3⟩⟩ => ⟨(gm, gw), h1, h2, h3⟩
      left_inv := fun ⟨⟨_, _⟩, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ => rfl }
  rw [Fintype.card_congr eSig, Fintype.card_sigma, Nat.cast_sum]
  have hsum_le : ∑ gw : {gw : compDw Dc → BitVec 256 // ¬ compConcBad hW sk glo gw ∧
        ∀ b ∈ β, ∀ (hl : b.1 < D_LAYERS) (hx : b.2 < nL b.1), ∀ q ∈ compQB hW sk glo b.1 b.2 hl hx, decodeHWots b.1 (gw q) = none},
      (Fintype.card {gm : compDm Dc → BitVec 256 // EB (compGoodU sk glo gw.1) (β.map compHitU) ((compQs hM r0 msg).map gm)} : ENNReal) ≤
      (β.map fun b => ENNReal.ofReal ((4 : ℝ) / (3 * (nL b.1 : ℝ)))).prod * Tm *
      (Fintype.card {gw : compDw Dc → BitVec 256 //
        ∀ b ∈ β, ∀ (hl : b.1 < D_LAYERS) (hx : b.2 < nL b.1), ∀ q ∈ compQB hW sk glo b.1 b.2 hl hx, decodeHWots b.1 (gw q) = none} : ENNReal) := by
    calc _ ≤ ∑ _gw : {gw : compDw Dc → BitVec 256 // ¬ compConcBad hW sk glo gw ∧ _},
            (β.map fun b => ENNReal.ofReal ((4 : ℝ) / (3 * (nL b.1 : ℝ)))).prod * Tm :=
          Finset.sum_le_sum fun gw _ => hgm_f gw.1 gw.2.1 gw.2.2
      _ = (β.map fun b => ENNReal.ofReal ((4 : ℝ) / (3 * (nL b.1 : ℝ)))).prod * Tm *
          (Fintype.card {gw : compDw Dc → BitVec 256 // ¬ compConcBad hW sk glo gw ∧
            ∀ b ∈ β, ∀ (hl : b.1 < D_LAYERS) (hx : b.2 < nL b.1), ∀ q ∈ compQB hW sk glo b.1 b.2 hl hx, decodeHWots b.1 (gw q) = none} : ENNReal) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm]
      _ ≤ _ := mul_le_mul' le_rfl (Nat.cast_le.mpr (Fintype.card_subtype_mono _ _ fun _ h => h.2))
  refine hsum_le.trans ?_
  have hprod_mul : (β.map fun b => ENNReal.ofReal ((4 : ℝ) / (3 * (nL b.1 : ℝ)))).prod *
      (β.map fun _ => ENNReal.ofReal (((1 : ℝ) / 2) ^ 35)).prod = (β.map wBlock).prod := by
    clear hsum_le hgm_f hgw_fail eSig hβ hβlen hβnd hβB
    induction β with
    | nil => simp only [List.map_nil, List.prod_nil, mul_one]
    | cons b bs ihb =>
      simp only [List.map_cons, List.prod_cons, wBlock]
      rw [← ihb, ENNReal.ofReal_mul (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))]
      ac_rfl
  calc _ ≤ (β.map fun b => ENNReal.ofReal ((4 : ℝ) / (3 * (nL b.1 : ℝ)))).prod * Tm *
            ((β.map fun _ => ENNReal.ofReal (((1 : ℝ) / 2) ^ 35)).prod * Tw) :=
          mul_le_mul' le_rfl hgw_fail
    _ = (β.map wBlock).prod * (Tm * Tw) := by rw [← hprod_mul]; ac_rfl

open Classical in
private theorem completeness_msg_noGood_pair {Dc : Finset Query} (hM : allHMsgSet ⊆ Dc) (hW : allHWotsSet ⊆ Dc)
    (sk : SecretKey) (glo : compDlo Dc → BitVec 256) (r0 : RVal) (msg : Message) :
    (Fintype.card {p : (compDm Dc → BitVec 256) × (compDw Dc → BitVec 256) //
      ¬ compConcBad hW sk glo p.2 ∧ ∀ u ∈ (compQs hM r0 msg).map p.1, ¬ compGoodU sk glo p.2 u} : ENNReal) ≤
    ENNReal.ofReal (((1 : ℝ) / 2) ^ 386) *
      ((Fintype.card (compDm Dc → BitVec 256) : ENNReal) * (Fintype.card (compDw Dc → BitVec 256) : ENNReal)) := by
  set Tm : ENNReal := (Fintype.card (compDm Dc → BitVec 256) : ENNReal)
  set Tw : ENNReal := (Fintype.card (compDw Dc → BitVec 256) : ENNReal)
  let eNG : {p : (compDm Dc → BitVec 256) × (compDw Dc → BitVec 256) //
      ¬ compConcBad hW sk glo p.2 ∧ ∀ u ∈ (compQs hM r0 msg).map p.1, ¬ compGoodU sk glo p.2 u} ≃
      (gw : {gw : compDw Dc → BitVec 256 // ¬ compConcBad hW sk glo gw}) ×
      {gm : compDm Dc → BitVec 256 // ∀ u ∈ (compQs hM r0 msg).map gm, ¬ compGoodU sk glo gw.1 u} :=
    { toFun := fun ⟨⟨gm, gw⟩, h1, h2⟩ => ⟨⟨gw, h1⟩, ⟨gm, h2⟩⟩
      invFun := fun ⟨⟨gw, h1⟩, ⟨gm, h2⟩⟩ => ⟨(gm, gw), h1, h2⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  rw [Fintype.card_congr eNG, Fintype.card_sigma, Nat.cast_sum]
  calc _ ≤ ∑ _gw : {gw : compDw Dc → BitVec 256 // ¬ compConcBad hW sk glo gw}, ENNReal.ofReal (((1 : ℝ) / 2) ^ 386) * Tm :=
        Finset.sum_le_sum fun gw _ => completeness_msg_noGood hM hW sk glo r0 msg gw.1 gw.2
    _ = (Fintype.card {gw : compDw Dc → BitVec 256 // ¬ compConcBad hW sk glo gw} : ENNReal) * (ENNReal.ofReal (((1 : ℝ) / 2) ^ 386) * Tm) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ Tw * (ENNReal.ofReal (((1 : ℝ) / 2) ^ 386) * Tm) :=
        mul_le_mul' (Nat.cast_le.mpr (Fintype.card_subtype_le _)) le_rfl
    _ = ENNReal.ofReal (((1 : ℝ) / 2) ^ 386) * (Tm * Tw) := by ac_rfl

open Classical in
private theorem completeness_msg_bound {Dc : Finset Query} (hM : allHMsgSet ⊆ Dc) (hW : allHWotsSet ⊆ Dc)
    (sk : SecretKey) (glo : compDlo Dc → BitVec 256) (msg : Message) :
    (Fintype.card {p : (compDm Dc → BitVec 256) × (compDw Dc → BitVec 256) //
        ¬ compConcBad hW sk glo p.2 ∧ evalWithAnswerFn (compHOf Dc glo p.1 p.2) (signIdeal (sk, msg)) = none} : ENNReal) ≤
      (ENNReal.ofReal (((1 : ℝ) / 2) ^ 386) +
       ENNReal.ofReal ((((16 : ℝ) / 3) * ((1 : ℝ) / 2) ^ 35) ^ (REJ_CAP + 1))) *
      ((Fintype.card (compDm Dc → BitVec 256) : ENNReal) * (Fintype.card (compDw Dc → BitVec 256) : ENNReal)) := by
  set Tm : ENNReal := (Fintype.card (compDm Dc → BitVec 256) : ENNReal)
  set Tw : ENNReal := (Fintype.card (compDw Dc → BitVec 256) : ENNReal)
  set r0 : RVal := rOfAns (compH0Of Dc glo (wirePrfMsg (skPrfOf sk) msg))
  have hcover : (Finset.univ.filter fun p : (compDm Dc → BitVec 256) × (compDw Dc → BitVec 256) =>
        ¬ compConcBad hW sk glo p.2 ∧ evalWithAnswerFn (compHOf Dc glo p.1 p.2) (signIdeal (sk, msg)) = none) ⊆
      (Finset.univ.filter fun p : (compDm Dc → BitVec 256) × (compDw Dc → BitVec 256) =>
        ¬ compConcBad hW sk glo p.2 ∧ ∀ u ∈ (compQs hM r0 msg).map p.1, ¬ compGoodU sk glo p.2 u) ∪
      (compPats (REJ_CAP + 1)).biUnion fun β =>
        Finset.univ.filter fun p : (compDm Dc → BitVec 256) × (compDw Dc → BitVec 256) =>
          ¬ compConcBad hW sk glo p.2 ∧
          (∀ b ∈ β, ∀ (hl : b.1 < D_LAYERS) (hx : b.2 < nL b.1), ∀ q ∈ compQB hW sk glo b.1 b.2 hl hx, decodeHWots b.1 (p.2 q) = none) ∧
          EB (compGoodU sk glo p.2) (β.map compHitU) ((compQs hM r0 msg).map p.1) := by
    intro ⟨gm, gw⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_biUnion] at hp ⊢
    rcases completeness_msg_cover_pt hM hW sk glo msg gm gw hp.2 with h1 | ⟨β, hβP, h2, h3⟩
    · exact Or.inl ⟨hp.1, h1⟩
    · exact Or.inr ⟨β, hβP, hp.1, h2, h3⟩
  calc (Fintype.card {p : (compDm Dc → BitVec 256) × (compDw Dc → BitVec 256) //
          ¬ compConcBad hW sk glo p.2 ∧ evalWithAnswerFn (compHOf Dc glo p.1 p.2) (signIdeal (sk, msg)) = none} : ENNReal)
      ≤ (Fintype.card {p : (compDm Dc → BitVec 256) × (compDw Dc → BitVec 256) //
          ¬ compConcBad hW sk glo p.2 ∧ ∀ u ∈ (compQs hM r0 msg).map p.1, ¬ compGoodU sk glo p.2 u} : ENNReal) +
        ∑ β ∈ compPats (REJ_CAP + 1),
          (Fintype.card {p : (compDm Dc → BitVec 256) × (compDw Dc → BitVec 256) //
            ¬ compConcBad hW sk glo p.2 ∧
            (∀ b ∈ β, ∀ (hl : b.1 < D_LAYERS) (hx : b.2 < nL b.1), ∀ q ∈ compQB hW sk glo b.1 b.2 hl hx, decodeHWots b.1 (p.2 q) = none) ∧
            EB (compGoodU sk glo p.2) (β.map compHitU) ((compQs hM r0 msg).map p.1)} : ENNReal) := by
        rw [Fintype.card_subtype]
        have h1 := (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
        have h2 : (((Finset.univ.filter fun p : (compDm Dc → BitVec 256) × (compDw Dc → BitVec 256) =>
            ¬ compConcBad hW sk glo p.2 ∧ ∀ u ∈ (compQs hM r0 msg).map p.1, ¬ compGoodU sk glo p.2 u).card +
            ∑ β ∈ compPats (REJ_CAP + 1), (Finset.univ.filter fun p : (compDm Dc → BitVec 256) × (compDw Dc → BitVec 256) =>
              ¬ compConcBad hW sk glo p.2 ∧
              (∀ b ∈ β, ∀ (hl : b.1 < D_LAYERS) (hx : b.2 < nL b.1), ∀ q ∈ compQB hW sk glo b.1 b.2 hl hx, decodeHWots b.1 (p.2 q) = none) ∧
              EB (compGoodU sk glo p.2) (β.map compHitU) ((compQs hM r0 msg).map p.1)).card : Nat) : ENNReal) =
            (Fintype.card {p : (compDm Dc → BitVec 256) × (compDw Dc → BitVec 256) //
              ¬ compConcBad hW sk glo p.2 ∧ ∀ u ∈ (compQs hM r0 msg).map p.1, ¬ compGoodU sk glo p.2 u} : ENNReal) +
            ∑ β ∈ compPats (REJ_CAP + 1),
              (Fintype.card {p : (compDm Dc → BitVec 256) × (compDw Dc → BitVec 256) //
                ¬ compConcBad hW sk glo p.2 ∧
                (∀ b ∈ β, ∀ (hl : b.1 < D_LAYERS) (hx : b.2 < nL b.1), ∀ q ∈ compQB hW sk glo b.1 b.2 hl hx, decodeHWots b.1 (p.2 q) = none) ∧
                EB (compGoodU sk glo p.2) (β.map compHitU) ((compQs hM r0 msg).map p.1)} : ENNReal) := by
          rw [Nat.cast_add, Nat.cast_sum]
          simp_rw [Fintype.card_subtype]
        exact (Nat.cast_le.mpr h1).trans (le_of_eq h2)
    _ ≤ ENNReal.ofReal (((1 : ℝ) / 2) ^ 386) * (Tm * Tw) +
        (∑ β ∈ compPats (REJ_CAP + 1), (β.map wBlock).prod) * (Tm * Tw) := by
        rw [Finset.sum_mul]; exact add_le_add (completeness_msg_noGood_pair hM hW sk glo r0 msg) (Finset.sum_le_sum fun β hβ => completeness_msg_pat hM hW sk glo r0 msg hβ)
    _ ≤ ENNReal.ofReal (((1 : ℝ) / 2) ^ 386) * (Tm * Tw) +
        ENNReal.ofReal ((((16 : ℝ) / 3) * ((1 : ℝ) / 2) ^ 35) ^ (REJ_CAP + 1)) * (Tm * Tw) :=
        add_le_add le_rfl (mul_le_mul' (sum_compPats_le (REJ_CAP + 1)) le_rfl)
    _ = _ := (add_mul _ _ _).symm

private theorem card_splitD_eq (Dc : Finset Query) (P : (Dc → BitVec 256) → Prop)
    [d : DecidablePred P]
    [d' : ∀ glo : compDlo Dc → BitVec 256, DecidablePred (fun ghi => P ((compSplitD Dc).symm (glo, ghi)))] :
    (@Fintype.card {g : Dc → BitVec 256 // P g} (@Subtype.fintype _ _ d _) : ENNReal) =
      ∑ glo : compDlo Dc → BitVec 256,
        (@Fintype.card {ghi : compDhi Dc → BitVec 256 // P ((compSplitD Dc).symm (glo, ghi))}
          (@Subtype.fintype _ _ (d' glo) _) : ENNReal) := by
  classical
  have h1 : @Fintype.card {g : Dc → BitVec 256 // P g} (@Subtype.fintype _ _ d _) =
      Fintype.card {p : (compDlo Dc → BitVec 256) × (compDhi Dc → BitVec 256) // P ((compSplitD Dc).symm p)} :=
    @Fintype.card_congr _ _ (@Subtype.fintype _ _ d _) _
      ((compSplitD Dc).subtypeEquiv fun g => by rw [Equiv.symm_apply_apply])
  have h2 : Fintype.card {p : (compDlo Dc → BitVec 256) × (compDhi Dc → BitVec 256) // P ((compSplitD Dc).symm p)} =
      ∑ glo : compDlo Dc → BitVec 256,
        @Fintype.card {ghi : compDhi Dc → BitVec 256 // P ((compSplitD Dc).symm (glo, ghi))}
          (@Subtype.fintype _ _ (d' glo) _) := by
    simp only [Fintype.card_subtype, Finset.card_filter]
    rw [Fintype.sum_prod_type]
  rw [h1, h2, Nat.cast_sum]

open Classical in
/-- **Simultaneous Completeness (`submission_completeness`)**:
    For every `sk`, `Pr[everyMessageSucceeds sk = false] ≤ FAILURE = 2^-128`! -/
theorem submission_completeness (sub : Submission) (hs : sub.sizes = cubicSizes)
    (href : OutputRefines sub hs) : sub.Completeness := by
  intro sk
  set Dc : Finset Query := footprint (sub.everyMessageSucceeds sk) ∪ allHMsgSet ∪ allHWotsSet
  have hM : allHMsgSet ⊆ Dc := fun q hq => Finset.mem_union_left _ (Finset.mem_union_right _ hq)
  have hW : allHWotsSet ⊆ Dc := fun q hq => Finset.mem_union_right _ hq
  have hsub_foot : footprint (sub.everyMessageSucceeds sk) ⊆ Dc :=
    fun q hq => Finset.mem_union_left _ (Finset.mem_union_left _ hq)
  have hfail_some_msg : ∀ (h : Hash),
      evalWithAnswerFn h (sub.everyMessageSucceeds sk) = false →
      ∃ msg : Message, evalWithAnswerFn h (signIdeal (sk, msg)) = none := by
    intro h hf
    by_contra hall; push_neg at hall
    have hsucc : ∀ msg : Message, (evalWithAnswerFn h (sub.honest sk msg)).success = true := by
      intro msg
      cases hsg : evalWithAnswerFn h (signIdeal (sk, msg)) with
      | none => exact absurd hsg (hall msg)
      | some sig => exact honest_succeeds_of_signIdeal sub hs href h sk msg sig hsg
    have htrue : evalWithAnswerFn h (sub.everyMessageSucceeds sk) = true := by
      unfold Submission.everyMessageSucceeds
      have hall_go : ∀ (l : List Message) (acc : Bool),
          evalWithAnswerFn h (forIn l acc fun message allSucceeded => do
            let result ← sub.honest sk message
            pure (ForInStep.yield (allSucceeded && result.success))) = acc := by
        intro l; induction l with
        | nil => intro acc; simp [forIn, evalWithAnswerFn_pure]
        | cons m ms ihm =>
          intro acc
          simp only [List.forIn_cons, evalWithAnswerFn_bind, evalWithAnswerFn_pure, hsucc m, Bool.and_true]
          exact ihm acc
      simpa [evalWithAnswerFn_bind, evalWithAnswerFn_pure] using hall_go _ true
    rw [htrue] at hf; simp at hf
  have hprobEq : ∀ b : Bool,
      Pr[= b | withRandomOracle (sub.everyMessageSucceeds sk)] =
        (Fintype.card {g : Dc → BitVec 256 // evalWithAnswerFn (extend Dc ∅ g) (sub.everyMessageSucceeds sk) = b} : ENNReal) /
          (Fintype.card (Dc → BitVec 256) : ENNReal) := by
    intro b
    have heager := hashEager (sub.everyMessageSucceeds sk) Dc hsub_foot ∅
    rw [probOutput_def, withRandomOracle, heager, ← probOutput_def,
      ← probEvent_eq_eq_probOutput, probEvent_bind_eq_tsum]
    have hstep : ∀ g : Dc → BitVec 256,
        Pr[fun r => r = b | (pure (evalWithAnswerFn (extend Dc ∅ g)
            (sub.everyMessageSucceeds sk)) : ProbComp Bool)] =
          if evalWithAnswerFn (extend Dc ∅ g) (sub.everyMessageSucceeds sk) = b then 1 else 0 := by
      intro g; rw [probEvent_pure]
    simp_rw [hstep]
    let _ : SampleableType (Dc → BitVec 256) := tableSampler Dc
    have hprobUnif : ∀ g : Dc → BitVec 256,
        Pr[= g | tableDraw Dc] = (Fintype.card (Dc → BitVec 256) : ENNReal)⁻¹ := fun g => by
      unfold tableDraw; rw [probOutput_uniformSample]
    simp_rw [hprobUnif]
    rw [tsum_fintype, Finset.sum_congr rfl (fun g _ => by rw [mul_ite, mul_one, mul_zero]),
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv, ← Fintype.card_subtype]
  have hfiber : ∀ glo : compDlo Dc → BitVec 256,
      (Fintype.card {p : (compDm Dc → BitVec 256) × (compDw Dc → BitVec 256) //
          evalWithAnswerFn (compHOf Dc glo p.1 p.2) (sub.everyMessageSucceeds sk) = false} : ENNReal) ≤
        FAILURE * ((Fintype.card (compDm Dc → BitVec 256) : ENNReal) * (Fintype.card (compDw Dc → BitVec 256) : ENNReal)) := by
    intro glo
    set Tm : ENNReal := (Fintype.card (compDm Dc → BitVec 256) : ENNReal)
    set Tw : ENNReal := (Fintype.card (compDw Dc → BitVec 256) : ENNReal)
    have hsplit_all : (Finset.univ.filter fun p : (compDm Dc → BitVec 256) × (compDw Dc → BitVec 256) =>
          evalWithAnswerFn (compHOf Dc glo p.1 p.2) (sub.everyMessageSucceeds sk) = false) ⊆
        (Finset.univ.filter fun p : (compDm Dc → BitVec 256) × (compDw Dc → BitVec 256) => compConcBad hW sk glo p.2) ∪
        (Finset.univ : Finset Message).biUnion fun msg =>
          Finset.univ.filter fun p : (compDm Dc → BitVec 256) × (compDw Dc → BitVec 256) =>
            ¬ compConcBad hW sk glo p.2 ∧ evalWithAnswerFn (compHOf Dc glo p.1 p.2) (signIdeal (sk, msg)) = none := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_biUnion] at hp ⊢
      by_cases hc : compConcBad hW sk glo p.2
      · exact Or.inl hc
      · obtain ⟨msg, hmsg⟩ := hfail_some_msg _ hp
        exact Or.inr ⟨msg, hc, hmsg⟩
    have hconc_prod : (Fintype.card {p : (compDm Dc → BitVec 256) × (compDw Dc → BitVec 256) // compConcBad hW sk glo p.2} : ENNReal) =
        Tm * (Fintype.card {gw : compDw Dc → BitVec 256 // compConcBad hW sk glo gw} : ENNReal) := by
      let ec : {p : (compDm Dc → BitVec 256) × (compDw Dc → BitVec 256) // compConcBad hW sk glo p.2} ≃
          (compDm Dc → BitVec 256) × {gw : compDw Dc → BitVec 256 // compConcBad hW sk glo gw} :=
        { toFun := fun ⟨⟨gm, gw⟩, h⟩ => (gm, ⟨gw, h⟩)
          invFun := fun ⟨gm, ⟨gw, h⟩⟩ => ⟨(gm, gw), h⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
      rw [Fintype.card_congr ec, Fintype.card_prod, Nat.cast_mul]
    calc (Fintype.card {p : (compDm Dc → BitVec 256) × (compDw Dc → BitVec 256) //
            evalWithAnswerFn (compHOf Dc glo p.1 p.2) (sub.everyMessageSucceeds sk) = false} : ENNReal)
        ≤ (Fintype.card {p : (compDm Dc → BitVec 256) × (compDw Dc → BitVec 256) // compConcBad hW sk glo p.2} : ENNReal) +
          ∑ msg : Message, (Fintype.card {p : (compDm Dc → BitVec 256) × (compDw Dc → BitVec 256) //
              ¬ compConcBad hW sk glo p.2 ∧ evalWithAnswerFn (compHOf Dc glo p.1 p.2) (signIdeal (sk, msg)) = none} : ENNReal) := by
          rw [Fintype.card_subtype]
          have h1 := (Finset.card_le_card hsplit_all).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
          have h2 : (((Finset.univ.filter fun p : (compDm Dc → BitVec 256) × (compDw Dc → BitVec 256) => compConcBad hW sk glo p.2).card +
              ∑ msg : Message, (Finset.univ.filter fun p : (compDm Dc → BitVec 256) × (compDw Dc → BitVec 256) =>
                ¬ compConcBad hW sk glo p.2 ∧ evalWithAnswerFn (compHOf Dc glo p.1 p.2) (signIdeal (sk, msg)) = none).card : Nat) : ENNReal) =
              (Fintype.card {p : (compDm Dc → BitVec 256) × (compDw Dc → BitVec 256) // compConcBad hW sk glo p.2} : ENNReal) +
              ∑ msg : Message, (Fintype.card {p : (compDm Dc → BitVec 256) × (compDw Dc → BitVec 256) //
                ¬ compConcBad hW sk glo p.2 ∧ evalWithAnswerFn (compHOf Dc glo p.1 p.2) (signIdeal (sk, msg)) = none} : ENNReal) := by
            rw [Nat.cast_add, Nat.cast_sum]
            simp_rw [Fintype.card_subtype]
          exact (Nat.cast_le.mpr h1).trans (le_of_eq h2)
      _ ≤ 4 * ENNReal.ofReal (((1 : ℝ) / 2) ^ 570) * (Tm * Tw) +
          (2 ^ 256 : ENNReal) * ((ENNReal.ofReal (((1 : ℝ) / 2) ^ 386) +
            ENNReal.ofReal ((((16 : ℝ) / 3) * ((1 : ℝ) / 2) ^ 35) ^ (REJ_CAP + 1))) * (Tm * Tw)) := by
          apply add_le_add
          · rw [hconc_prod]
            exact (mul_le_mul' le_rfl (completeness_conc_bound hW sk glo)).trans (le_of_eq (by dsimp only [Tw]; ac_rfl))
          · calc _ ≤ ∑ _msg : Message, (ENNReal.ofReal (((1 : ℝ) / 2) ^ 386) +
                      ENNReal.ofReal ((((16 : ℝ) / 3) * ((1 : ℝ) / 2) ^ 35) ^ (REJ_CAP + 1))) * (Tm * Tw) :=
                  Finset.sum_le_sum fun msg _ => completeness_msg_bound hM hW sk glo msg
              _ = _ := by
                  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_bitVec_any,
                    Nat.cast_pow, Nat.cast_ofNat]
      _ = (4 * ENNReal.ofReal (((1 : ℝ) / 2) ^ 570) +
           (2 ^ 256 : ENNReal) * (ENNReal.ofReal (((1 : ℝ) / 2) ^ 386) +
             ENNReal.ofReal ((((16 : ℝ) / 3) * ((1 : ℝ) / 2) ^ 35) ^ (REJ_CAP + 1)))) * (Tm * Tw) := by
          rw [← mul_assoc ((2 ^ 256 : ENNReal)), ← add_mul]
      _ ≤ FAILURE * (Tm * Tw) := mul_le_mul' completeness_final_num le_rfl
  have hfalse_le : Pr[= false | withRandomOracle (sub.everyMessageSucceeds sk)] ≤ FAILURE := by
    rw [hprobEq false]
    have hfiberDhi : ∀ glo : compDlo Dc → BitVec 256,
        (Fintype.card {ghi : compDhi Dc → BitVec 256 //
          evalWithAnswerFn (extend Dc ∅ ((compSplitD Dc).symm (glo, ghi))) (sub.everyMessageSucceeds sk) = false} : ENNReal) ≤
        FAILURE * (Fintype.card (compDhi Dc → BitVec 256) : ENNReal) := by
      intro glo
      have hc : Fintype.card {ghi : compDhi Dc → BitVec 256 //
            evalWithAnswerFn (extend Dc ∅ ((compSplitD Dc).symm (glo, ghi))) (sub.everyMessageSucceeds sk) = false} =
          Fintype.card {p : (compDm Dc → BitVec 256) × (compDw Dc → BitVec 256) //
            evalWithAnswerFn (compHOf Dc glo p.1 p.2) (sub.everyMessageSucceeds sk) = false} :=
        Fintype.card_congr ((compSplitH Dc).subtypeEquiv fun ghi => by
          simp only [compHOf, Prod.mk.eta, Equiv.symm_apply_apply])
      have hden : Fintype.card (compDhi Dc → BitVec 256) =
          Fintype.card (compDm Dc → BitVec 256) * Fintype.card (compDw Dc → BitVec 256) := by
        rw [Fintype.card_congr (compSplitH Dc), Fintype.card_prod]
      rw [hc, hden, Nat.cast_mul]; exact hfiber glo
    have hcardAll : (Fintype.card {g : Dc → BitVec 256 // evalWithAnswerFn (extend Dc ∅ g) (sub.everyMessageSucceeds sk) = false} : ENNReal) =
        ∑ glo : compDlo Dc → BitVec 256, (Fintype.card {ghi : compDhi Dc → BitVec 256 //
          evalWithAnswerFn (extend Dc ∅ ((compSplitD Dc).symm (glo, ghi))) (sub.everyMessageSucceeds sk) = false} : ENNReal) :=
      card_splitD_eq Dc (fun g => evalWithAnswerFn (extend Dc ∅ g) (sub.everyMessageSucceeds sk) = false)
    have hcardDen : (Fintype.card (Dc → BitVec 256) : ENNReal) =
        (Fintype.card (compDlo Dc → BitVec 256) : ENNReal) * (Fintype.card (compDhi Dc → BitVec 256) : ENNReal) := by
      rw [Fintype.card_congr (compSplitD Dc), Fintype.card_prod, Nat.cast_mul]
    have hlo0 : (Fintype.card (compDlo Dc → BitVec 256) : ENNReal) ≠ 0 := card_fun_bv256_ne0 (compDlo Dc)
    have hlot : (Fintype.card (compDlo Dc → BitVec 256) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hhi0 : (Fintype.card (compDhi Dc → BitVec 256) : ENNReal) ≠ 0 := card_fun_bv256_ne0 (compDhi Dc)
    have hhit : (Fintype.card (compDhi Dc → BitVec 256) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [hcardAll, hcardDen, div_eq_mul_inv, Finset.sum_mul]; simp_rw [← div_eq_mul_inv]
    calc ∑ glo : compDlo Dc → BitVec 256,
            (Fintype.card {ghi : compDhi Dc → BitVec 256 //
              evalWithAnswerFn (extend Dc ∅ ((compSplitD Dc).symm (glo, ghi))) (sub.everyMessageSucceeds sk) = false} : ENNReal) /
            ((Fintype.card (compDlo Dc → BitVec 256) : ENNReal) * (Fintype.card (compDhi Dc → BitVec 256) : ENNReal))
        ≤ ∑ _glo : compDlo Dc → BitVec 256,
            (FAILURE * (Fintype.card (compDhi Dc → BitVec 256) : ENNReal)) /
            ((Fintype.card (compDlo Dc → BitVec 256) : ENNReal) * (Fintype.card (compDhi Dc → BitVec 256) : ENNReal)) :=
          Finset.sum_le_sum fun glo _ => ENNReal.div_le_div_right (hfiberDhi glo) _
      _ = ∑ _glo : compDlo Dc → BitVec 256, FAILURE / (Fintype.card (compDlo Dc → BitVec 256) : ENNReal) := by
          apply Finset.sum_congr rfl; intro _ _
          rw [ENNReal.mul_div_mul_right _ _ hhi0 hhit]
      _ = FAILURE := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ENNReal.div_eq_inv_mul, ← mul_assoc,
              ENNReal.mul_inv_cancel hlo0 hlot, one_mul]
  have hsum_one : Pr[= true | withRandomOracle (sub.everyMessageSucceeds sk)] +
      Pr[= false | withRandomOracle (sub.everyMessageSucceeds sk)] = 1 := by
    rw [hprobEq true, hprobEq false, ← ENNReal.add_div]
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Dc → BitVec 256)))
      (p := fun g => evalWithAnswerFn (extend Dc ∅ g) (sub.everyMessageSucceeds sk) = true)
    have hnot : (Finset.univ.filter fun g : Dc → BitVec 256 =>
        ¬ (evalWithAnswerFn (extend Dc ∅ g) (sub.everyMessageSucceeds sk) = true)) =
        Finset.univ.filter fun g : Dc → BitVec 256 =>
          evalWithAnswerFn (extend Dc ∅ g) (sub.everyMessageSucceeds sk) = false := by
      ext g; simp
    rw [hnot, Finset.card_univ, ← Fintype.card_subtype, ← Fintype.card_subtype] at hpart
    rw [← Nat.cast_add, hpart]
    exact ENNReal.div_self (card_fun_bv256_ne0 Dc) (ENNReal.natCast_ne_top _)
  rw [← hsum_one]
  exact tsub_le_iff_right.mpr (add_le_add le_rfl hfalse_le)

end ShrincsGolfCandidate.Cubic3S.Budgets

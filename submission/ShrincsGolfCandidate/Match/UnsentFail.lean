import ShrincsGolfCandidate.Match.BudCode
import ShrincsGolfCandidate.Match.UnsentLeakNum
import ShrincsGolfCandidate.Match.CovClose
import ShrincsGolfCandidate.S2795.BudFTab
import ShrincsGolfCandidate.Match.NumSheet
import ShrincsGolfCandidate.Match.Next60Num

/-! Inlined from `ShrincsGolfCandidate.Match.OfferCaps` (entry-count cut, TOP-C). -/
section
/- The single-tier fold uses the accepted word counts NS. Each root list
   allows 100 offers beyond CR for short lists and twins. -/
namespace Match2769

/-- `Sheet.caps` and `htMaxCtr_lt` -/
theorem caps : ∀ l < 4, 2 * B l * 6931471808 * (2^144)^2 ≤ (2 * (KH * NS l) * 2^144 + (KH * NS l)^2) * CR l * 10000000000 ∧ CR l < 2^24 := by decide +kernel

end Match2769

namespace Next60

/-- `Sheet.caps` and `htMaxCtr_lt` -/
theorem caps : ∀ l < 4, 2 * B l * 6931471808 * (2^144)^2 ≤ (2 * (KH * NS l) * 2^144 + (KH * NS l)^2) * CR l * 10000000000 ∧ CR l < 2^24 := Match2769.caps

end Next60
end


/-! # The 100 additional offers pay for list failures, twins and refusals.
The conditional first-read law is an explicit input to the last two results.
-/
namespace ShrincsGolfCandidate.S2769.CapU

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Budgets (RCache roRun)
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.S2795.BudF (Good Skip pr pr_bits pr_add_not)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE qE_mono qE_mul qE_add qE_pow qE_one)
open ShrincsGolfCandidate.Match (errG)
open scoped ENNReal

attribute [local instance 10] Classical.propDecidable

/-- Failure chance of a leaf of layer `l`. -/
noncomputable def pF (l : Nat) : ℝ≥0∞ := ENNReal.ofReal (S2769.Tail.pR l)

/-- Sheet and scheme agree. `CR` is the old counter cap. -/
theorem kn : ∀ l < 4, Match2769.KH = K_HIT_144 ∧ Match2769.NS l = N_SKIP l ∧ Match2769.B l = htB l ∧ if l = 0 then Match2769.CR l + 100 = mTop 4 else Match2769.CR l + 100 = mTop (l - 1) := by
  decide +kernel
theorem caps_ok : ∀ l < 4, 2 * htB l * 6931471808 * (2^144)^2 ≤ (2 * (K_HIT_144 * N_SKIP l) * 2^144 + (K_HIT_144 * N_SKIP l)^2) * Match2769.CR l * 10000000000 := by
  intro l hl
  obtain ⟨e1, e2, e4, -⟩ := kn l hl
  rw [← e1, ← e2, ← e4]
  exact (Match2769.caps l hl).1

/-- Share of counter answers that the signer takes. -/
def hit (l : Nat) : ℚ := (K_HIT_144 * N_SKIP l : Nat) / 2 ^ 144

theorem hit_nn (l : Nat) : 0 ≤ hit l := by unfold hit; positivity

theorem hit_le {l : Nat} (hl : l < 4) : hit l ≤ 1 := by
  revert l; decide +kernel

theorem miss_pow {l : Nat} (hl : l < 4) : qE (1 - hit l) ^ Match2769.CR l ≤ qE (1 / 2 ^ htB l) := by
  rw [← qE_pow (sub_nonneg.mpr (hit_le hl))]
  apply ENNReal.ofReal_le_ofReal
  have h := caps_ok l hl
  have h0 : (0 : ℝ) ≤ (hit l : ℝ) := by exact_mod_cast hit_nn l
  have h1 : (hit l : ℝ) ≤ 1 := by exact_mod_cast hit_le hl
  push_cast
  rw [← one_div_pow]
  refine S2795.Budgets.SignV.one_sub_pow_le h0 h1 ?_
  have hR : 2 * (htB l : ℝ) * 6931471808 * ((2 : ℝ) ^ 144) ^ 2 ≤
      (2 * ((K_HIT_144 * N_SKIP l : Nat) : ℝ) * 2 ^ 144 + ((K_HIT_144 * N_SKIP l : Nat) : ℝ) ^ 2) * (Match2769.CR l : ℝ) * 10000000000 := by
    exact_mod_cast h
  have e : (hit l : ℝ) = ((K_HIT_144 * N_SKIP l : Nat) : ℝ) / 2 ^ 144 := by unfold hit; push_cast; rfl
  rw [e]
  generalize K_HIT_144 * N_SKIP l = B at hR ⊢
  have hA : (0 : ℝ) < 2 ^ 144 := by positivity
  generalize (2 : ℝ) ^ 144 = A at hR hA ⊢
  have e2 : ((B : ℝ) / A + ((B : ℝ) / A) ^ 2 / 2) * Match2769.CR l = ((2 * B * A + B ^ 2) * Match2769.CR l) / (2 * A ^ 2) := by field_simp
  rw [e2, le_div_iff₀ (by positivity)]
  nlinarith

def skq (l : Nat) : ℚ := Match2769.q l / 10 ^ 7
theorem skq_nn (l : Nat) : 0 ≤ skq l := by unfold skq; positivity

theorem skips_ok : ∀ l < 4, N_SKIP l ≤ N_HTX l ∧ (N_HTX l - N_SKIP l) * 10 ^ 7 ≤ Match2769.q l * N_HTX l := by decide +kernel

section
variable {l t : Nat} (hl : l < 4) (ht : t < htCarryT l)
include hl ht

theorem pr_good : pr (Good (decodeHWotsTarget l t) (skipOK l)) = qE (hit l) := by
  have h := Bud.card_target hl ht fun v => skipOK l v = true
  rw [Bud.ranks_skip hl] at h
  generalize hm : 2 ^ 112 = m at h
  refine pr_bits _ hm.symm (Eq.trans (congrArg Finset.card ?_) h)
  ext u; simp only [Finset.mem_filter, Good]

theorem pr_skip : pr (Skip (decodeHWotsTarget l t) (skipOK l)) = qE ((K_HIT_144 * (N_HTX l - N_SKIP l) : Nat) / 2 ^ 144) := by
  have h := Bud.card_target hl ht fun v => ¬ skipOK l v = true
  have hn := Finset.card_filter_add_card_filter_not (s := Finset.range (N_HTX l)) fun r => skipOK l (unrankWots l r) = true
  rw [Bud.ranks_skip hl, Finset.card_range] at hn
  rw [show ((Finset.range (N_HTX l)).filter fun r => ¬ skipOK l (unrankWots l r) = true).card = N_HTX l - N_SKIP l by omega] at h
  generalize hm : 2 ^ 112 = m at h
  refine pr_bits _ hm.symm (Eq.trans (congrArg Finset.card ?_) h)
  ext u; simp only [Finset.mem_filter, Skip]

theorem pr_not_good : pr (fun u => ¬ Good (decodeHWotsTarget l t) (skipOK l) u) = qE (1 - hit l) := by
  have h := pr_add_not (Good (decodeHWotsTarget l t) (skipOK l))
  rw [pr_good hl ht] at h
  have h1 : qE (hit l) + qE (1 - hit l) = 1 := by rw [← qE_add (hit_nn l) (sub_nonneg.2 (hit_le hl)), add_sub_cancel, qE_one]
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (h.trans h1.symm)

theorem skip_share : pr (Skip (decodeHWotsTarget l t) (skipOK l)) ≤
    qE (skq l) * (pr (Good (decodeHWotsTarget l t) (skipOK l)) + pr (Skip (decodeHWotsTarget l t) (skipOK l))) := by
  have hn : N_SKIP l ≤ N_HTX l := skips_ok l hl |>.1
  have h := (skips_ok l hl).2
  have h2 : ((N_HTX l - N_SKIP l : Nat) : ℚ) * 10 ^ 7 ≤ Match2769.q l * N_HTX l := by exact_mod_cast h
  rw [pr_good hl ht, pr_skip hl ht, ← qE_add (hit_nn l) (by positivity), ← qE_mul (skq_nn l)]
  apply qE_mono
  unfold hit skq
  rw [← add_div, ← Nat.cast_add, ← Nat.mul_add, Nat.add_sub_cancel' hn, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [Nat.cast_mul, Nat.cast_mul, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℚ) K_HIT_144]

end


/-- Uniform charge for reaching the fourteenth refused word. -/
noncomputable def refused (l cr n : Nat) : ℝ≥0∞ :=
  (1 + pr (Skip (decodeHWotsTarget l cr) (skipOK l)) * 48) ^ n / 48 ^ (SKIP_K + 1)

theorem refused_le {l cr : Nat} (hl : l < 4) (hc : cr < htCarryT l) :
    refused l cr (Match2769.CR l + 100) ≤ ENNReal.ofReal (1 / 2 ^ 53) := by
  have small : ∀ i < 4, ((K_HIT_144 * (N_HTX i - N_SKIP i) : Nat) : ℚ) / 2 ^ 144 ≤
      1 / (48 * 80000) := by decide +kernel
  have hs : pr (Skip (decodeHWotsTarget l cr) (skipOK l)) ≤ ENNReal.ofReal (1 / (48 * 80000)) := by
    rw [pr_skip hl hc]
    refine (qE_mono (small l hl)).trans (le_of_eq ?_)
    norm_num [qE]
  have h1 : 1 + pr (Skip (decodeHWotsTarget l cr) (skipOK l)) * 48 ≤ ENNReal.ofReal (1 + 1 / 80000) := by
    refine (add_le_add_right (mul_le_mul_left hs 48) 1).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 48,
      ← ENNReal.ofReal_mul (by positivity)]
    norm_num
  have h2 : ((1 : ℝ) + 1 / 80000) ^ 80000 ≤ 2.7182818286 := by
    refine (pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (Real.add_one_le_exp _)) _).trans ?_
    rw [← Real.exp_nat_mul, show ((80000 : ℕ) : ℝ) * (1 / 80000) = 1 by norm_num]
    exact Real.exp_one_lt_d9.le
  have top : ∀ i < 4, Match2769.CR i + 100 ≤ 80000 * 17 := by decide +kernel
  have h3 : ((1 : ℝ) + 1 / 80000) ^ (Match2769.CR l + 100) ≤ 2.7182818286 ^ 17 :=
    (pow_le_pow_right₀ (by norm_num) (top l hl)).trans (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h2 17)
  unfold refused
  refine (ENNReal.div_le_div_right (pow_le_pow_left₀ bot_le h1 _) _).trans ?_
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat 48, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right h3 (by positivity)).trans ?_)
  norm_num [SKIP_K]

theorem miss_extra {l : Nat} (hl : l < 4) :
    qE (1 - hit l) ^ (Match2769.CR l + 100) ≤ ENNReal.ofReal (1 / 2 ^ htB l * (599 / 600)) := by
  have high : ∀ i < 4, 1 - hit i ≤ 56999 / 57000 := by decide +kernel
  rw [pow_add, ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' ?_ ?_
  · refine (miss_pow hl).trans (le_of_eq (congrArg ENNReal.ofReal ?_))
    push_cast
    rfl
  · have hr : qE (1 - hit l) ≤ ENNReal.ofReal (56999 / 57000) :=
      (qE_mono (high l hl)).trans (by norm_num [qE])
    refine (pow_le_pow_left₀ bot_le hr 100).trans ?_
    rw [← ENNReal.ofReal_pow (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

open ShrincsGolfCandidate.S2769.Signer (shp sqU errG_sq)
theorem errG_fts {u : Nat} (h4 : 4 ≤ u) (h7 : u < 7) :
    errG (1 / 2 ^ 126) (shp (ftsShape u)) ≤ 1 / 2 ^ 46 + 1 / 2 ^ 85 := by
  have hs : ∀ i < 7, 4 ≤ i → sqU (shp (ftsShape i)) ≤ 2 ^ 40 := by decide +kernel
  have h1 : (sqU (shp (ftsShape u)) : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hs u h7 h4
  have h2 := mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ 1 / 2 ^ 126 by positivity)
  have he : ShrincsGolfCandidate.Match.errF (1 / 2 ^ 126) (shp (ftsShape u)) ≤ 1 / 2 ^ 46 := by
    interval_cases u
    · exact Signer.err_fts4.trans (by norm_num)
    · exact Signer.err_fts5.trans (by norm_num)
    · exact Signer.err_fts6
  exact (errG_sq (κ := 1 / 2 ^ 126) (by positivity) _).trans
    (add_le_add he (h2.trans (by norm_num)))

/-- The cache is tested at entry. Later repeated guard calls are permitted. -/
def OfferFresh (c : Ctx) (ch : RCache) : Prop :=
  (∀ k i n a b, ch (c.ask k i n a b) = none) ∧
  ∀ k i a h, ∀ q ∈ asked h (c.finish k i a), ch q = none

def OfferLaw (l cr : Nat) (c : Ctx) (t : Tr) (k : Nat) (ch : RCache) : Prop :=
  Pr[fun x => x.1 = none | roRun (fullU c (accU (skipOK l) l cr) t k) ch] ≤
    ENNReal.ofReal (errG (1 / 2 ^ 126) (shp t)) +
      (qE (1 - hit l) ^ t.cap + refused l cr t.cap)

/-- The same empty-cache estimates apply to the real attempt and to the
carry-zero planted simulation, including leaves outside occupied paths. -/
structure EmptyOffers : Prop where
  ht : ∀ l tree, l < 3 → tree < 2 ^ 64 → ∀ ends parent lf cr, cr < htCarryT (l+1) →
    OfferLaw (l+1) cr (upCtx (htCtx l tree ends) (htHeight l) (l+1) parent lf)
      (htShape l) (htHeight l) ∅
  fts : ∀ pos u, 4 ≤ u → u < 7 → ∀ tops (ds : List Nat), (∀ d, ds.getD d 0 ≤ cap 0 d) →
    ∀ parent lf cr, cr < htCarryT 0 →
    OfferLaw 0 cr (upCtx (ftsCtx pos tops ds) (u+2) 0 parent lf) (ftsShape u) (u+2) ∅

private theorem errG_nonneg {κ : ℝ} (h : 0 ≤ κ) :
    ∀ s : ShrincsGolfCandidate.Match.Shp, 0 ≤ errG κ s
  | .tip _ => le_rfl
  | .join b n l r => add_nonneg (add_nonneg (errG_nonneg h l) (errG_nonneg h r))
      (add_nonneg (ShrincsGolfCandidate.Match.pr_nonneg _) (by positivity))

theorem law_le {l cr : Nat} (hl : l < 4) (hc : cr < htCarryT l) (t : Tr)
    (ht : t.cap = Match2769.CR l + 100)
    (he : errG (1 / 2 ^ 126) (shp t) + 1 / 2 ^ 53 ≤ 1 / 2 ^ htB l * (1 / 1000)) :
    ENNReal.ofReal (errG (1 / 2 ^ 126) (shp t)) +
      (qE (1 - hit l) ^ t.cap + refused l cr t.cap) ≤ pF l := by
  rw [ht]
  refine (add_le_add le_rfl (add_le_add (miss_extra hl) (refused_le hl hc))).trans ?_
  have h0 := errG_nonneg (κ := 1 / 2 ^ 126) (by positivity) (shp t)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add h0 (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold S2769.Tail.pR
  rw [show S2769.Sheet.B l = htB l from (kn _ hl).2.2.1, ← one_div]
  have h3 : (0 : ℝ) ≤ ((Match2769.q l : ℝ) / 10 ^ 7) ^ 14 := by positivity
  have h5 : (0 : ℝ) ≤ 1 / 2 ^ htB l := by positivity
  linarith

section
variable {c : Ctx} {ch : RCache} {cr : Nat}

/-- The conditional law for a fresh HT search is supplied by the memo proof. -/
theorem unsent_le {l : Nat} (hl : l < 3) (hc : cr < htCarryT (l+1))
    (hLaw : OfferLaw (l+1) cr c (htShape l) (htHeight l) ch) :
    Pr[fun x => x.1 = none | roRun (fullU c (accU (skipOK (l+1)) (l+1) cr) (htShape l) (htHeight l)) ch] ≤ pF (l+1) := by
  have eq : ∀ i < 3, (htShape i).cap = Match2769.CR (i+1) + 100 := by decide +kernel
  refine hLaw.trans (law_le (by omega) hc _ (eq _ hl) ?_)
  have he := Signer.eU_room hl
  unfold Signer.eU at he
  linarith [Signer.errG_up hl, show (1:ℝ) / 2 ^ 85 + 1 / 2 ^ 53 ≤ 1 / 2 ^ 52 by norm_num]

theorem unsent_fts_le {u : Nat} (h4 : 4 ≤ u) (h7 : u < 7) (hc : cr < htCarryT 0)
    (hLaw : OfferLaw 0 cr c (ftsShape u) (u+2) ch) :
    Pr[fun x => x.1 = none | roRun (fullU c (accU (skipOK 0) 0 cr) (ftsShape u) (u+2)) ch] ≤ pF 0 := by
  have eq : ∀ i < 7, 4 ≤ i → (ftsShape i).cap = Match2769.CR 0 + 100 := by decide +kernel
  refine hLaw.trans (law_le (by decide) hc _ (eq u h7 h4) ?_)
  exact (add_le_add_left (errG_fts h4 h7) _).trans (by norm_num [htB])

end
end ShrincsGolfCandidate.S2769.CapU

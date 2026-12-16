-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.OfferCaps
import ShrincsGolfCandidate.Match.BudCode
import ShrincsGolfCandidate.Match.CostSearch
import ShrincsGolfCandidate.S2795.BudFTab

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

open Match2769.Offers (freshFail skip layer penalty listErr miss search)
open ShrincsGolfCandidate.S2769.Signer (shp)
open ShrincsGolfCandidate.S2769.BiasedJoin (bound)

/-- Same real expression as the coverage tail, independent of its table imports. -/
noncomputable def pF (l : Nat) : ℝ≥0∞ :=
  ENNReal.ofReal (((2 : ℝ) ^ Match2769.B l)⁻¹ + ((Match2769.q l : ℝ) / 10^7)^14)

theorem pF_eq (l : Nat) : pF l = qE (Match2769.pL l) := by
  unfold pF qE Match2769.pL
  push_cast
  rw [one_div]

/-- Share of counter answers that the signer takes. -/
def hit (l : Nat) : ℚ := (K_HIT_144 * N_SKIP l : Nat) / 2 ^ 144

theorem hit_nn (l : Nat) : 0 ≤ hit l := by unfold hit; positivity

theorem hit_le {l : Nat} (hl : l < 4) : hit l ≤ 1 := by
  revert l; decide +kernel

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

end


/-- Uniform charge for reaching the fourteenth refused word. -/
noncomputable def refused (l cr n : Nat) : ℝ≥0∞ :=
  (1 + pr (Skip (decodeHWotsTarget l cr) (skipOK l)) * 48) ^ n / 48 ^ (SKIP_K + 1)

theorem refused_le {l cr : Nat} (hl : l < 4) (hc : cr < htCarryT l) :
    refused l cr (Match2769.CR l + 100) ≤ qE (1 / 2^76) := by
  have small : ∀ i < 4, ((K_HIT_144 * (N_HTX i - N_SKIP i) : Nat) : ℚ) / 2 ^ 144 ≤
      1 / (48 * 1400000) := by decide +kernel
  have hs : pr (Skip (decodeHWotsTarget l cr) (skipOK l)) ≤ ENNReal.ofReal (1 / (48 * 1400000)) := by
    rw [pr_skip hl hc]
    refine (qE_mono (small l hl)).trans (le_of_eq ?_)
    norm_num [qE]
  have h1 : 1 + pr (Skip (decodeHWotsTarget l cr) (skipOK l)) * 48 ≤
      ENNReal.ofReal (1 + 1 / 1400000) := by
    refine (add_le_add_right (mul_le_mul_left hs 48) 1).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 48,
      ← ENNReal.ofReal_mul (by positivity)]
    norm_num
  have h2 : ((1 : ℝ) + 1 / 1400000) ^ 1400000 ≤ 2.7182818286 := by
    refine (pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (Real.add_one_le_exp _)) _).trans ?_
    rw [← Real.exp_nat_mul, show ((1400000 : ℕ) : ℝ) * (1 / 1400000) = 1 by norm_num]
    exact Real.exp_one_lt_d9.le
  have top := (Match2769.offer_room l hl).2.2.1
  unfold refused
  refine (ENNReal.div_le_div_right (pow_le_pow_left₀ bot_le h1 _) _).trans ?_
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat 48, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  have h3 := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1 + 1 / 1400000) top).trans h2
  refine ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right h3 (by positivity)).trans ?_)
  norm_num [SKIP_K]

/-- The cache is tested at entry. Later repeated guard calls are permitted. -/
def OfferFresh (c : Ctx) (ch : RCache) : Prop :=
  (∀ k i n a b, ch (c.ask k i n a b) = none) ∧
  ∀ k i a h, ∀ q ∈ asked h (c.finish k i a), ch q = none

def OfferLaw (l cr : Nat) (c : Ctx) (t : Tr) (k : Nat) (ch : RCache) : Prop :=
  Pr[fun x => x.1 = none | roRun (fullU c (accU (skipOK l) l cr) t k) ch] ≤
    ENNReal.ofReal (bound * errG (1 / 2 ^ 126) (shp t)) +
      (qE (1 - hit l) ^ t.cap + refused l cr t.cap)

/-- The same empty-cache estimates apply to the real attempt and to the
carry-zero planted simulation, including leaves outside occupied paths. -/
structure EmptyOffers : Prop where
  ht : ∀ l tree, l < 3 → tree < 2 ^ 64 → ∀ ends parent lf cr, cr < htCarryT (l+1) →
    OfferLaw (l+1) cr (upCtx (htCtx l tree ends) (htHeight l) (l+1) parent lf)
      (htShape l) (htHeight l) ∅
  fts : ∀ pos u, 4 ≤ u → u < 7 → ∀ tops (ds : List Nat), (∀ d, ds.getD d 0 ≤ cap 0 d) →
    ∀ parent lf cr, cr < htCarryT 0 →
    OfferLaw 0 cr (upCtx (ftsCtx pos tops ds) (u+3) 0 parent lf) (ftsShape u) (u+3) ∅

/-- Root answers are uniform even when the child pairs use modular joins.
Only the list term needs the comparison factor. The unused part of the
scaled miss allowance covers the fourteenth refusal. -/
private theorem room {i : Nat} (hi : i < 7) (h : i ≠ 3) :
    penalty * (listErr i + 1 / 2^86) + (miss (layer i) + 1 / 2^76) ≤
      freshFail i + skip (layer i) := by
  interval_cases i <;> first | contradiction | decide +kernel

theorem penalty_cast : (penalty : ℝ) = bound := by
  unfold penalty bound
  push_cast
  rfl

theorem law_le {i l cr : Nat} (hi : i < 7) (h : i ≠ 3) (el : layer i = l)
    (hc : cr < htCarryT l) :
    ENNReal.ofReal (bound * errG (1 / 2 ^ 126) (shp (search i))) +
      (qE (1 - hit l) ^ (search i).cap + refused l cr (search i).cap) ≤
        qE (freshFail i + skip l) := by
  subst l
  have hl : layer i < 4 := by unfold layer; split <;> omega
  have cap := (Match2769.Offers.shapes i hi).2.2.1
  rw [if_neg h] at cap
  have he : ENNReal.ofReal (bound * errG (1 / 2 ^ 126) (shp (search i))) ≤
      qE (penalty * (listErr i + 1 / 2^86)) := by
    unfold qE
    rw [Rat.cast_mul, penalty_cast]
    push_cast
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Signer.row_errG i hi) (by norm_num [bound]))
  have eh : hit (layer i) = Match2769.hitRate (layer i) := by
    obtain ⟨e,_,e',_⟩ := Match2769.Offers.parameters _ hl
    unfold hit Match2769.hitRate
    rw [e,e']
  have hm : qE (1 - hit (layer i)) ^ (Match2769.CR (layer i) + 100) ≤ qE (miss (layer i)) := by
    rw [← qE_pow (sub_nonneg.mpr (hit_le hl)), eh]
    exact qE_mono (Match2769.Offers.miss_le hl)
  rw [cap]
  refine (add_le_add he (add_le_add hm (refused_le hl hc))).trans ?_
  have h₀ : 0 ≤ listErr i := by unfold listErr; positivity
  have h₁ : 0 ≤ penalty := by decide +kernel
  have h₂ : 0 ≤ miss (layer i) := by unfold miss; positivity
  rw [← qE_add h₂ (by positivity), ← qE_add (by positivity) (by positivity)]
  exact qE_mono (room hi h)

section
variable {c : Ctx} {ch : RCache} {cr : Nat}

theorem unsent_row_le {l : Nat} (hl : l < 3) (hc : cr < htCarryT (l+1))
    (hLaw : OfferLaw (l+1) cr c (htShape l) (htHeight l) ch) :
    Pr[fun x => x.1 = none | roRun (fullU c (accU (skipOK (l+1)) (l+1) cr) (htShape l) (htHeight l)) ch] ≤
      qE (freshFail l + skip (l+1)) := by
  have h := law_le (i := l) (by omega) (by omega) (if_pos hl) hc
  rw [search, if_pos (show l < 4 by omega)] at h
  exact hLaw.trans h

theorem unsent_fts_row_le {u : Nat} (h4 : 4 ≤ u) (h7 : u < 7) (hc : cr < htCarryT 0)
    (hLaw : OfferLaw 0 cr c (ftsShape u) (u+3) ch) :
    Pr[fun x => x.1 = none | roRun (fullU c (accU (skipOK 0) 0 cr) (ftsShape u) (u+3)) ch] ≤
      qE (freshFail u + skip 0) := by
  have h := law_le h7 (by omega) (if_neg (by omega : ¬u < 3)) hc
  rw [search, if_neg (by omega : ¬u < 4)] at h
  exact hLaw.trans h

theorem unsent_le {l : Nat} (hl : l < 3) (hc : cr < htCarryT (l+1))
    (hLaw : OfferLaw (l+1) cr c (htShape l) (htHeight l) ch) :
    Pr[fun x => x.1 = none | roRun (fullU c (accU (skipOK (l+1)) (l+1) cr) (htShape l) (htHeight l)) ch] ≤ pF (l+1) := by
  rw [pF_eq]
  have h := (Match2769.Offers.retry_room l (by omega) (by omega)).2
  rw [layer, if_pos hl] at h
  exact (unsent_row_le hl hc hLaw).trans (qE_mono (add_le_add h le_rfl))

theorem unsent_fts_le {u : Nat} (h4 : 4 ≤ u) (h7 : u < 7) (hc : cr < htCarryT 0)
    (hLaw : OfferLaw 0 cr c (ftsShape u) (u+3) ch) :
    Pr[fun x => x.1 = none | roRun (fullU c (accU (skipOK 0) 0 cr) (ftsShape u) (u+3)) ch] ≤ pF 0 := by
  rw [pF_eq]
  have h := (Match2769.Offers.retry_room u h7 (by omega)).2
  rw [layer, if_neg (by omega : ¬u < 3)] at h
  exact (unsent_fts_row_le h4 h7 hc hLaw).trans (qE_mono (add_le_add h le_rfl))

end
end ShrincsGolfCandidate.S2769.CapU

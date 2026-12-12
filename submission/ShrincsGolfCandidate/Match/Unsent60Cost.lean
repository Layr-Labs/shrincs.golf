import ShrincsGolfCandidate.Match.Next60Num
import ShrincsGolfCandidate.Match.UnsentTab60
import ShrincsGolfCandidate.Match.UnsentTab2
import ShrincsGolfCandidate.Match.UnsentBudGen
import ShrincsGolfCandidate.Match.UnsentLeakNum
import ShrincsGolfCandidate.Match.CostSearch

/-!
# The search costs `X` and `XK` of the 2,760 sheet hold (`Unsent60Cost.lean`)

Not used by the 2,762 entry. A search runs on any tree `t` with the lists of `Next60.tr i`.
* `joint60`: trees 0 to 2 and the few-time tops (4 to 6), offered pairs too: `E[z^calls] ≤ Sr * z^(nodes + X i - 1)`. `ask60`: with the second hash of the accepted pair, `Sr * z^(nodes + X i)`, as in `rows`.
* `top60`, `key60`: the top tree at the signing and at the keygen rate, `z^(nodes + X 3)` and `z^(nodes + XK)`.
* `hard60`: no search with offers makes more calls than its hard cap in `rows`.
* `hardAsk60`: with the second hash, row 8 (`HB 3 + mF + 1`) and rows 9 to 11.
The kernel checks on the sheet's trees (`pays`, `pays3`, `fit*`, `row60`, `hc_rows`) are in `UnsentTab60.lean`, the tables in `Unsent60Tab1.lean` and `Unsent60Tab2.lean`.
-/

set_option maxRecDepth 100000

namespace Next60.Cost

open ShrincsGolf OracleComp OracleSpec Finset
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Signer ShrincsGolfCandidate.S2769.BudU ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Budgets (zSign one_le_zSign V V_pure V_bind_le V_of_compBlocks_le RCache)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks compBlocks_bind compBlocks_pure compBlocks_hQuery)
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.Match (Shp errF errG BalAt Mo MoU MoU_rt errG_nn)
open ShrincsGolfCandidate.Match.Cost
open scoped BigOperators ENNReal

/-- The signing rate as `zR` (`UnsentBudMain.zr_zR`, without the 2,762 tables). -/
theorem zr_zR' : zr = zR 3744996 := by rw [zr, zR]; norm_num
theorem zr_hi : zr * S ≤ (18446798701602677395 : ℕ) := zr_zR' ▸ zS_rate.1
theorem zr_lo : ((18446798701602677371 : ℕ) : ℝ) ≤ zr * S := zr_zR' ▸ zS_rate.2

theorem F_mon (k : ℕ) : Mon (F k) := by
  rcases F_tb zr_one zr_hi k with h | h
  · exact h.1
  · rw [h]; intro i hi; simp at hi

theorem sq60 : ∀ i < 7, sqU (tr i) ≤ 2 ^ 40 ∧ sqs (tr i) ≤ 2 ^ 40 := by decide +kernel

theorem errG60 {i : ℕ} (hi : i < 7) {e : ℝ} (h : errF (1 / 2 ^ 126) (tr i) ≤ e) : errG (1 / 2 ^ 126) (tr i) ≤ e + 1 / 2 ^ 86 := by
  have h1 : (sqU (tr i) : ℝ) ≤ 2 ^ 40 := by exact_mod_cast (sq60 i hi).1
  have h2 : (sqU (tr i) : ℝ) * (1 / 2 ^ 126) ≤ 2 ^ 40 * (1 / 2 ^ 126) := mul_le_mul_of_nonneg_right h1 (by positivity)
  have e : (2 : ℝ) ^ 40 * (1 / 2 ^ 126) = 1 / 2 ^ 86 := by norm_num
  linarith [errG_sq (κ := 1 / 2 ^ 126) (by positivity) (tr i)]

theorem zr_half : zr ^ 1048576 ≤ 2 ^ 5 := by
  rw [zr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast 2 5]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)


/-- Short lists and twins, times the most that a search can cost. -/
theorem rare {i : ℕ} (hi : i ∈ [0, 1, 2, 4, 5, 6]) : errG (1 / 2 ^ 126) (tr i) * zr ^ hc60 i ≤ M / S := by
  have big : ∀ {e : ℝ}, errF (1 / 2 ^ 126) (tr i) ≤ e → e ≤ 1 / 2 ^ 33 → i < 7 → hc60 i ≤ 2097152 → errG (1 / 2 ^ 126) (tr i) * zr ^ hc60 i ≤ M / S := fun h he h7 hc => by
    refine (mul_le_mul (errG60 h7 (h.trans he)) ((pow_le_pow_right₀ zr_one hc).trans zr_times) (pow_nonneg (zero_le_one.trans zr_one) _) (by positivity)).trans ?_
    norm_num [M, S]
  have small : errF (1 / 2 ^ 126) (tr i) ≤ 1 / 2 ^ 31 → i < 7 → hc60 i ≤ 1048576 → errG (1 / 2 ^ 126) (tr i) * zr ^ hc60 i ≤ M / S := fun h h7 hc => by
    refine (mul_le_mul (errG60 h7 h) ((pow_le_pow_right₀ zr_one hc).trans zr_half) (pow_nonneg (zero_le_one.trans zr_one) _) (by positivity)).trans ?_
    norm_num [M, S]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact big err0 (by norm_num) (by decide) (hc_le.1 0 (by decide))
  · exact big err1 (by norm_num) (by decide) (hc_le.1 1 (by decide))
  · exact big err2 (by norm_num) (by decide) (hc_le.1 2 (by decide))
  · exact small (err4.trans (by norm_num)) (by decide) (hc_le.2 0 (by decide))
  · exact small (err5.trans (by norm_num)) (by decide) (hc_le.2 1 (by decide))
  · exact small (err6.trans (by norm_num)) (by decide) (hc_le.2 2 (by decide))

/-- The moment of lists and offers. -/
theorem mou60 {i : ℕ} (hi : i ∈ [0, 1, 2, 4, 5, 6]) (hb : BalAt merkleNodeOf rsd (tr i)) (A : Judge) (hA : (𝔼 v : BitVec 256, if A v then (1 : ℝ) else 0) = ((KH * NS (lay i) : ℕ) : ℝ) / Tt) :
    MoU merkleNodeOf rsd A zr (tr i) ≤ (J i).R / S := by
  rw [← (pays i hi).1] at hA
  have one : ∀ {a d : ℕ}, fits Ls (J i).b a d (J i).C (tr i) = true → rtU 18446798701602677371 18446798701602677395 (J i) (F a) (F d) = true → MoU merkleNodeOf rsd A zr (tr i) ≤ (J i).R / S := by
    intro a d hf h
    obtain ⟨n, l, r, hj, h1, h2, h3, h4⟩ := fits_ok hf
    rw [hj] at hb ⊢
    have k := fun s k => kind_ok (π := merkleNodeOf) (res := rsd) zr_one F rfl F_mon Ls (Ls_ok zr_one zr_hi) s k
    exact MoU_rt h zr_one zr_lo zr_hi hA hb.1 h3 h4 (F_mon a) (F_mon d) (k _ _ hb.2.1 h1) (k _ _ hb.2.2 h2)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [one fit0 j0, one fit1 j1, one fit2 j2, one fit4 j4, one fit5 j5, one fit6 j6]

/-- **Cost of a search that offers its pairs**, for every program `P` with at most the calls of `fullU` on a good hash, and never more than the hard cap. -/
theorem joint60 {i : ℕ} (hi : i ∈ [0, 1, 2, 4, 5, 6]) {t : Tr} (ht : shp t = tr i) {c : Ctx} {k : ℕ} (hc : AskInjAt c t k 0) (hf : Fits t k) (hw : WFt t) (hb : Bits t) (h1 : Signer.One c)
    (A : Judge) (hA : (𝔼 v : BitVec 256, if A v then (1 : ℝ) else 0) = ((KH * NS (lay i) : ℕ) : ℝ) / Tt) {β : Type} (P : OracleComp HashSpec β)
    (hP : ∀ h, Gd h c t k 0 → compBlocks h P ≤ compBlocks h (fullU c A t k)) (hh : ∀ h, compBlocks h P ≤ hc60 i) (ch : RCache) (h0 : ∀ k i n a b, ch (c.ask k i n a b) = none) :
    ShrincsGolfCandidate.S2795.Budgets.V zSign P ch ≤ ENNReal.ofReal (SrN (lay i) / 10 ^ 10) * zSign ^ (nodes i + X i - 1) := by
  obtain ⟨-, -, hx, hn⟩ := pays i hi
  have z0 : (0 : ℝ) ≤ zr := zero_le_one.trans zr_one
  have hM : MoU merkleNodeOf rsd A zr (shp t) ≤ (J i).R / S := by rw [ht]; exact mou60 hi (ht ▸ hb.bal) A hA
  have hE : errG (1 / 2 ^ 126) (shp t) * zr ^ hc60 i ≤ M / S := by rw [ht]; exact rare hi
  have hn : (((J i).R : ℝ) + M) * 10 ^ 10 ≤ SrN (lay i) * (pwL 18446798701602677371 16 (nodes i + X i - 1) : ℕ) := by exact_mod_cast hn
  have g := hn.trans (mul_le_mul_of_nonneg_left (pwL_le z0 zr_lo 16 _ hx) (Nat.cast_nonneg _))
  have g5 : ((J i).R : ℝ) / S + M / S ≤ SrN (lay i) / 10 ^ 10 * zr ^ (nodes i + X i - 1) := by
    rw [← add_div, div_le_iff₀ S_pos, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  rw [zr_eq, ← ENNReal.ofReal_pow z0, ← ENNReal.ofReal_mul (by positivity)]
  cases t with
  | tip r =>
    have : i < 7 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; omega
    have := pos60 i this; rw [← ht] at this; exact absurd this (lt_irrefl _)
  | join b n tl tr' =>
    exact (V_unsent_le _ _ P hc hf hw hb (fun h hg => (hP h hg).trans (searchU_lazy h _ h1 _ _ hw hg)) hh (fresh_at h0 _ _) (fun _ => h0 ..) zr zr_one).trans (ENNReal.ofReal_le_ofReal (by linarith))

theorem hard_at : ∀ t : Tr, hardAt (shp t) = t.hardAt
  | .tip _ => rfl
  | .join _ n l r => by change 2 * n + hardAt (shp l) + hardAt (shp r) = 2 * n + l.hardAt + r.hardAt; rw [hard_at l, hard_at r]

/-- **The hard cap**: rows 8 to 11 of the sheet without the leaves and the second hash. -/
theorem hard60 {i : ℕ} (hi : i ∈ [0, 1, 2, 4, 5, 6]) {t : Tr} (ht : shp t = tr i) {c : Ctx} (h1 : Signer.One c) (A : Judge) (k : ℕ) (h : Hash) : compBlocks h (fullU c A t k) ≤ hc60 i := by
  have e : compBlocks h (fullU c A t k) = (asked h (fullU c A t k)).length := by
    rw [Signer.compBlocks_asked, List.map_congr_left (g := fun _ => 1) (asked_only h _ (only_full (P := fun q => q.blocks = 1) h1 A _ _))]
    simp
  obtain ⟨n, hn, b, l, r, hj⟩ : ∃ n, n + hard2 (tr i) ≤ hc60 i ∧ ∃ b l r, tr i = .join b n l r := by
    obtain ⟨-, -, v1, v2⟩ := hard_values
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨_, Nat.add_le_add_left (v1 0 (by decide)) _, roots.1 0 (by decide)⟩, ⟨_, Nat.add_le_add_left (v1 1 (by decide)) _, roots.1 1 (by decide)⟩,
      ⟨_, Nat.add_le_add_left (v1 2 (by decide)) _, roots.1 2 (by decide)⟩, ⟨_, Nat.add_le_add_left (v2 0 (by decide)) _, roots.2 0 (by decide)⟩,
      ⟨_, Nat.add_le_add_left (v2 1 (by decide)) _, roots.2 1 (by decide)⟩, ⟨_, Nat.add_le_add_left (v2 2 (by decide)) _, roots.2 2 (by decide)⟩]
  rw [e]
  rw [← ht] at hn hj
  cases t with
  | tip r => cases hj
  | join b' n' tl tr' =>
    obtain rfl : n' = n := by injection hj
    refine (Signer.fullU_calls h _ A b' n' tl tr' _).trans (le_trans (le_of_eq ?_) hn)
    change n' + (tl.hardAt + tr'.hardAt) = n' + (hardAt (shp tl) + hardAt (shp tr'))
    rw [hard_at, hard_at]

/-- **Row 8 of the sheet**, and rows 9 to 11 without the leaves: the hard cap with the second hash of the accepted pair. -/
theorem hardAsk60 {i : ℕ} (hi : i ∈ [0, 1, 2, 4, 5, 6]) {t : Tr} (ht : shp t = tr i) {c : Ctx} (h1 : Signer.One c) (A : Judge) (k : ℕ) (h : Hash) :
    compBlocks h (askU fullU c A t k) ≤ hc60 i + 1 := by
  unfold askU
  rw [compBlocks_bind]
  refine Nat.add_le_add (hard60 hi ht h1 A k h) ?_
  cases evalWithAnswerFn h (fullU c A t k) with
  | none => exact Nat.zero_le _
  | some q =>
    dsimp only
    rw [compBlocks_bind, compBlocks_hQuery, compBlocks_pure]
    exact (h1 ..).le

/-- **The search of the scheme**: lists, offers, and the message call of the accepted pair once more. -/
theorem ask60 {i : ℕ} (hi : i ∈ [0, 1, 2, 4, 5, 6]) {t : Tr} (ht : shp t = tr i) {c : Ctx} {k : ℕ} (hc : AskInjAt c t k 0) (hf : Fits t k) (hw : WFt t) (hb : Bits t) (h1 : Signer.One c)
    (A : Judge) (hA : (𝔼 v : BitVec 256, if A v then (1 : ℝ) else 0) = ((KH * NS (lay i) : ℕ) : ℝ) / Tt) (ch : RCache) (h0 : ∀ k i n a b, ch (c.ask k i n a b) = none) :
    ShrincsGolfCandidate.S2795.Budgets.V zSign (askU fullU c A t k) ch ≤ ENNReal.ofReal (SrN (lay i) / 10 ^ 10) * zSign ^ (nodes i + X i) := by
  have e : nodes i + X i = nodes i + X i - 1 + 1 := by have := (pays i hi).2.1; omega
  rw [e, pow_succ zSign, ← mul_assoc]
  refine (V_bind_le zSign _ _ ch zSign fun x _ => ?_).trans (mul_le_mul' (joint60 hi ht hc hf hw hb h1 A hA _ (fun _ _ => le_rfl) (hard60 hi ht h1 A k) ch h0) le_rfl)
  obtain ⟨o, c'⟩ := x
  cases o with
  | none => dsimp only; rw [V_pure]; exact one_le_zSign
  | some q =>
    refine (V_of_compBlocks_le zSign one_le_zSign _ 1 (fun h => ?_) _).trans (pow_one _).le
    rw [compBlocks_bind, compBlocks_hQuery, compBlocks_pure]
    exact (h1 ..).le

/-! ### The top tree -/

section
variable {S' : Ctx → Tr → Nat → OracleComp HashSpec (Option (VT × VT))} (hS : Like S') {t : Tr} (ht : shp t = tr 3) {c : Ctx} {k : ℕ} (hc : AskInjAt c t k 0) (hf : Fits t k) (hw : WFt t) (hb : Bits t) (h1 : Signer.One c)
include ht

theorem hard3 : t.hard = hard2 (tr 3) := by
  rw [← ht]
  cases t with
  | tip r => rfl
  | join b n l r => change l.hardAt + r.hardAt = hardAt (shp l) + hardAt (shp r); rw [hard_at, hard_at]

include hS hc hf hw hb h1

/-- **The top tree when signing.** -/
theorem top60 : Pays S' (ENNReal.ofReal (zR 3744996)) c t k (nodes 3 + X 3) := by
  obtain ⟨p1, p2, -, -⟩ := pays3
  have hR : Mo merkleNodeOf rsd (zR 3744996) (shp t) 1 ≤ (19216263881894133885 : ℕ) / S := by
    obtain ⟨n, l, r, hj, a1, a2, a3, a4⟩ := fits_ok fit3.1
    have hb := hb.bal
    rw [ht, hj] at hb ⊢
    exact root_ok (zR_one _) zS_rate.1 F rfl (F_tb (zR_one _) zS_rate.1) Ls (Ls_ok (zR_one _) zS_rate.1) hb a1 a2 a3 a4 r3
  exact cost_of hS (by rw [hard3 ht]; decide +kernel) hc hf hw hb h1 (zR_one _) (zR_pow (by norm_num)) (by rw [hard3 ht]; decide +kernel) (by rw [ht]; exact (sq60 3 (by decide)).2)
    (by rw [ht]; exact weak err3 (by norm_num)) hR zS_rate.2 p1 (by simpa [Nat.ble_eq] using p2)

/-- **The top tree in keygen.** -/
theorem key60 : Pays S' (ENNReal.ofReal (zR 395263)) c t k (nodes 3 + XK) := by
  obtain ⟨-, -, p3, p4⟩ := pays3
  have hR : Mo merkleNodeOf rsd (zR 395263) (shp t) 1 ≤ (27194625523983738041 : ℕ) / S := by
    obtain ⟨n, l, r, hj, a1, a2, a3, a4⟩ := fits_ok fit3.2
    have hb := hb.bal
    rw [ht, hj] at hb ⊢
    exact root_ok (zR_one _) zK_rate.1 Fk rfl (Fk_tb (zR_one _) zK_rate.1) Lk (Lk_ok (zR_one _) zK_rate.1) hb a1 a2 a3 a4 rk
  exact cost_of hS (by rw [hard3 ht]; decide +kernel) hc hf hw hb h1 (zR_one _) (zR_pow (by norm_num)) (by rw [hard3 ht]; decide +kernel) (by rw [ht]; exact (sq60 3 (by decide)).2)
    (by rw [ht]; exact weak err3 (by norm_num)) hR (le_trans (show ((18447261662779191439 : ℕ) : ℝ) ≤ (18447261662779191444 : ℕ) by norm_num) zK_rate.2) p3 (by simpa [Nat.ble_eq] using p4)
end

end Next60.Cost

-- Modified 2026-12-18 by Kasimir for paired selection counts and routed coverage.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.CodeWCovGame
import ShrincsGolfCandidate.Match.J8Bill
set_option debug.skipKernelTC true
/-! # Half-known and known roots at the numbers of `NumSec.lean`, weighted middle code. Copy of `CovHalf.lean` (`CodeWCovHalf.lean`) -/
set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

namespace ShrincsGolfCandidate.KeyW.Half

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.CodeW.Fire
open scoped BigOperators ENNReal

export ShrincsGolfCandidate.CodeW.Half (K card_of_inj ev xor_cancel' card_ev card_of_shift un share_le pow_step hits_le okS f4B mem_sf oq_mono pr_nonneg prod_const' pr oq_nat twoB_nonneg K_bl pr_eq K_tw oq_nm oq_mul oq_add f4B_nonneg sf twoB oq_pow indB oq oneB oneB_nonneg card_sf HS Ex ev_owner ev_twin tw bl mem_tw mem_bl tw_card bl_card tw_ex two_ex two_card one one_ex one_disj child_cases Two One hs_union half_cases root_cases nd f4_events)

/-- Draws of a key with usable positions `S` (the field `dist` of `IsKey`). -/
def Draw (S : Finset HTPos) (D : ProbComp S2769.PairedVerify.Item) : Prop := ∀ g : S2769.PairedVerify.Item, Pr[= g | D] =
    if g.pos ∈ S then (g.pos.slot : ℝ≥0∞) / ((wgt S * Fintype.card Paired.Selection : Nat) : ℝ≥0∞) else 0

theorem slot_le (p : HTPos) : p.slot ≤ 36 := by unfold HTPos.slot lw; split_ifs <;> decide

def gdE : S2769.PairedVerify.Item ≃ HTPos × Paired.Selection := ⟨fun g => (g.pos, g.c), fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩

open Classical in
theorem draw_le {S : Finset HTPos} {D : ProbComp S2769.PairedVerify.Item} (hD : Draw S D) {M : Nat} (hM0 : 0 < M) (hM : M ≤ wgt S) (p : HTPos)
    (E : Paired.Selection → Prop) (k : Nat) (hk : 0 < k) (h : (Finset.univ.filter E).card * k ≤ Fintype.card Paired.Selection) :
    Pr[fun g => g.pos = p ∧ E g.c | D] ≤ 36 / M / k := by
  have h1 : Pr[fun g => g.pos = p ∧ E g.c | D] ≤ ∑ c ∈ Finset.univ.filter E, (36 : ℝ≥0∞) / ((M * Fintype.card Paired.Selection : Nat) : ℝ≥0∞) := by
    rw [probEvent_eq_tsum_ite, ← gdE.symm.tsum_eq, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single p]
    · rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun c _ => ?_
      change (if p = p ∧ E c then Pr[= (⟨p, c⟩ : S2769.PairedVerify.Item) | D] else 0) ≤ _
      by_cases hc : E c
      · rw [if_pos ⟨rfl, hc⟩, if_pos hc, hD]
        split_ifs
        · exact ENNReal.div_le_div (by exact_mod_cast slot_le p) (by exact_mod_cast Nat.mul_le_mul_right _ hM)
        · exact zero_le
      · rw [if_neg fun h => hc h.2, if_neg hc]
    · intro q _ hq
      refine Finset.sum_eq_zero fun c _ => if_neg fun h => hq h.1
    · exact fun h => absurd (Finset.mem_univ _) h
  refine h1.trans ?_
  rw [Finset.sum_const]
  exact share_le hM0 hk Fintype.card_pos h

/-- The signed digests `t` hit every event of `T` at position `p`. -/
def Hit (t : List S2769.PairedVerify.Item) (p : HTPos) (T : Finset (Nat × Nat)) : Prop := ∀ s ∈ T, ∃ c, (⟨p, c⟩ : S2769.PairedVerify.Item) ∈ t ∧ ev p.U s c

/-- **Hits at one position**: each event costs the load `n * 36 / M` over 512 or 1,024. -/
theorem hit_le {S : Finset HTPos} {D : ProbComp S2769.PairedVerify.Item} (hD : Draw S D) {M : Nat} (hM0 : 0 < M) (hM : M ≤ wgt S) (n : Nat) (p : HTPos)
    (T : Finset (Nat × Nat)) (hT : ∀ s ∈ T, okS p.U s) (hd : ∀ s ∈ T, ∀ s' ∈ T, ∀ c, ev p.U s c → ev p.U s' c → s = s') :
    Pr[fun t => Hit t p T | sampleList D n] ≤ ∏ s ∈ T, ((n * 36 : Nat) : ℝ≥0∞) / M / (K s : Nat) := by
  classical
  have h := hits_le D (fun s (g : S2769.PairedVerify.Item) => g.pos = p ∧ ev p.U s g.c) (fun s => 36 / M / (K s : Nat)) n T
    (fun s hs => draw_le hD hM0 hM p _ (K s) (by unfold K; split_ifs <;> decide) (card_ev p.uLog (by unfold HTPos.uLog; omega) s (hT s hs)))
    (fun s hs s' hs' g h h' => hd s hs s' hs' g.c h.2 h'.2)
  refine (probEvent_mono fun t _ ht s hs => ?_).trans (h.trans (le_of_eq ?_))
  · obtain ⟨c, hc, he⟩ := ht s hs
    exact ⟨_, hc, rfl, he⟩
  · rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    simp only [div_eq_mul_inv]; push_cast; ring

/-- Choices signed at position `p` (`histAt`). -/
def hist (t : List S2769.PairedVerify.Item) (p : HTPos) : Set Paired.Selection := {c | ⟨p, c⟩ ∈ t}

section
variable {S : Finset HTPos} {D : ProbComp S2769.PairedVerify.Item} {M : Nat}

theorem hs_le (hD : Draw S D) (hM0 : 0 < M) (hM : M ≤ wgt S) (n : Nat) (p : HTPos) {T : Finset (Nat × Nat)} (hT : Ex p.U T) :
    Pr[fun t => HS p.U (hist t p) T | sampleList D n] ≤ ∏ s ∈ T, oq (pr n M (K s)) :=
  (hit_le hD hM0 hM n p T hT.1 hT.2).trans (le_of_eq (Finset.prod_congr rfl fun s _ => pr_eq hM0 (by unfold K; split_ifs <;> decide)))

theorem direct_le (hD : Draw S D) (hM0 : 0 < M) (hM : M ≤ wgt S) (n : Nat) (p : HTPos) (hp : p.U = 64) (a k : Nat) (hk : k ≤ 1024) :
    Pr[fun t => HS p.U (hist t p) (tw a k ∅) | sampleList D n] ≤ oq (pr n M 1024 ^ k) :=
  (hs_le hD hM0 hM n p (hp ▸ tw_ex a k ∅)).trans (le_of_eq (prod_const' (tw_card hk (Finset.empty_subset _)) K_tw))

theorem two_le (hD : Draw S D) (hM0 : 0 < M) (hM : M ≤ wgt S) (n : Nat) (p : HTPos) :
    Pr[fun t => Two p.U (hist t p) | sampleList D n] ≤ oq (twoB n M) := by
  have c13 : (Finset.powersetCard 13 (Finset.range 16)).card ≤ 560 := by rw [Finset.card_powersetCard, Finset.card_range]; decide
  unfold twoB Two
  rw [← oq_nm, ← oq_nm, ← oq_nm, ← oq_nm]
  refine un _ _ _ _ _ (Finset.card_range 32).le fun m _ => un _ _ _ _ _ (Finset.card_range 32).le fun m' _ => ?_
  by_cases hm : m = m'
  · refine (le_of_eq ?_).trans zero_le
    rw [probEvent_eq_zero_iff]; exact fun t _ h => h.1 hm
  refine (probEvent_mono fun t _ h => h.2).trans (un _ _ _ _ _ c13 fun Q hQ => un _ _ _ _ _ c13 fun Q' hQ' => ?_)
  obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.mp hQ; obtain ⟨h1', h2'⟩ := Finset.mem_powersetCard.mp hQ'
  exact (hs_le hD hM0 hM n p (two_ex p.U m m' Q Q')).trans (le_of_eq (prod_const' (by rw [two_card hm h1 h1', h2, h2'])
    fun s hs => (Finset.mem_union.mp hs).elim (K_bl s) (K_bl s)))

theorem one_le (hD : Draw S D) (hM0 : 0 < M) (hM : M ≤ wgt S) (n : Nat) (p : HTPos) (hp : p.U = 64) :
    Pr[fun t => One p.U (hist t p) | sampleList D n] ≤ oq (oneB n M) := by
  have c13 : (Finset.powersetCard 13 (Finset.range 16)).card ≤ 560 := by rw [Finset.card_powersetCard, Finset.card_range]; decide
  unfold oneB One
  rw [← oq_nm, ← oq_nm, ← oq_nm]
  refine un _ _ _ _ _ (Finset.card_range 128).le fun h _ => un _ _ _ _ _ (Finset.card_range 8).le fun x hx => un _ _ _ _ _ c13 fun Q hQ => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.mp hQ
  refine (hs_le hD hM0 hM n p (hp ▸ one_ex (Finset.mem_range.mp hx) h1)).trans (le_of_eq ?_)
  unfold one
  rw [Finset.prod_union (one_disj h x Q), prod_const' (tw_card (by decide) (Finset.singleton_subset_iff.mpr hx)) K_tw, prod_const' (by rw [bl_card, h2]) K_bl,
    Finset.card_singleton, ← oq_mul (pow_nonneg (pr_nonneg _ _ _) _)]

open Classical in
theorem f4_prob (hD : Draw S D) (hM0 : 0 < M) (hM : M ≤ wgt S) (n : Nat) (p : HTPos) :
    Pr[fun t => F4 p.U (hist t p) | sampleList D n] ≤ oq (f4B n M) := by
  unfold f4B
  rw [← oq_nm, ← oq_nm, ← oq_nm, ← oq_nm, ← oq_nm]
  refine (probEvent_mono fun t _ h => f4_witness h).trans ?_
  refine un _ _ _ _ _ (by decide) fun r hr => un _ _ _ _ _ (by rw [Finset.card_powersetCard, Finset.card_range]; decide) fun A hA =>
    un _ _ _ _ _ (Finset.card_range 4).le fun i hi => un _ _ _ _ _ ?_ fun G hG => un _ _ _ _ _ ?_ fun f hf => ?_
  · rw [Finset.card_powersetCard]
    refine (Nat.choose_le_choose i (cand_card A (Finset.mem_powersetCard.mp hA).2)).trans ?_
    have := Finset.mem_range.mp hi
    interval_cases i <;> decide
  · rw [Finset.card_pi, Finset.prod_congr rfl fun g _ => by rw [Finset.card_powersetCard, Finset.card_range], Finset.prod_const, (Finset.mem_powersetCard.mp hG).2]
    have := Finset.mem_range.mp hi
    interval_cases i <;> decide
  · by_cases hx : r = 14 → G = ∅
    · obtain ⟨T, hT, hE, h0, hS⟩ := f4_events p.U hr hA hf hx
      refine (probEvent_mono fun t _ h => hS _ h.2).trans ((hs_le hD hM0 hM n p hE).trans (le_of_eq (prod_const' hT fun s hs => if_neg (h0 s hs))))
    · refine (le_of_eq ?_).trans zero_le
      rw [probEvent_eq_zero_iff]; exact fun t _ h => hx h.1

end

theorem U_le (p : HTPos) : p.uLog ≤ 6 := by unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> decide
theorem U_64 {p : HTPos} (h : p.U = 64) : p.sh = 2 := by
  have h1 : 2 ^ p.uLog = 2 ^ 6 := h
  have := Nat.pow_right_injective le_rfl h1
  unfold HTPos.uLog at this; omega

section
variable {S : Finset HTPos} {D : ProbComp S2769.PairedVerify.Item} {M N N2 : Nat} {A A2 : Finset HTPos}

/-- Common part: `W` covers the event up to the indirect ways, and only positions with 64 owners have `W`. -/
theorem all_le (hD : Draw S D) (hM0 : 0 < M) (hM : M ≤ wgt S) (n : Nat) (hA : ∀ p, p ∈ A) (hN : A.card ≤ N)
    (hA2 : ∀ p, p ∈ A2 ↔ p.sh = 2) (hN2 : A2.card ≤ N2) (B : HTPos → List S2769.PairedVerify.Item → Prop) (k a m : Nat) (hm : m ≤ 1024)
    (hB : ∀ p t, B p t → (F4 p.U (hist t p) ∨ Two p.U (hist t p) ∨ p.U = 64 ∧ One p.U (hist t p)) ∨
      p.U = 64 ∧ ∃ h ∈ Finset.range k, HS p.U (hist t p) (tw (a * h) m ∅)) :
    Pr[fun t => ∃ p, B p t | sampleList D n] ≤ oq (N2 * (k * pr n M 1024 ^ m) + indB N N2 n M) := by
  have h64 : ∀ p ∈ A2, p.U = 64 := fun p hp => by
    unfold HTPos.U HTPos.uLog; rw [(hA2 p).mp hp]; rfl
  have e : ∀ t, (∃ p, B p t) → (∃ p ∈ A2, ∃ h ∈ Finset.range k, HS p.U (hist t p) (tw (a * h) m ∅)) ∨
      (∃ p ∈ A, F4 p.U (hist t p)) ∨ (∃ p ∈ A, Two p.U (hist t p)) ∨
      ∃ p ∈ A2, One p.U (hist t p) := by
    rintro t ⟨p, hp⟩
    have hu := hA p
    rcases hB p t hp with (h | h | h) | h
    · exact .inr (.inl ⟨p, hu, h⟩)
    · exact .inr (.inr (.inl ⟨p, hu, h⟩))
    · exact .inr (.inr (.inr ⟨p, (hA2 p).mpr (U_64 h.1), h.2⟩))
    · exact .inl ⟨p, (hA2 p).mpr (U_64 h.1), h.2⟩
  have q0 : 0 ≤ pr n M 1024 ^ m := pow_nonneg (pr_nonneg _ _ _) _
  have q1 := f4B_nonneg n M; have q2 := twoB_nonneg n M; have q3 := oneB_nonneg n M
  unfold indB
  rw [oq_add (by positivity) (by positivity), oq_add (by positivity) (by positivity), oq_add (by positivity) (by positivity),
    ← oq_nm, ← oq_nm, ← oq_nm, ← oq_nm, ← oq_nm]
  refine (probEvent_mono fun t _ h => e t h).trans ((probEvent_or_le _ _ _).trans (add_le_add ?_ ((probEvent_or_le _ _ _).trans (add_le_add ?_
    ((probEvent_or_le _ _ _).trans (add_le_add ?_ ?_))))))
  · exact un _ _ _ _ _ hN2 fun p hp => un _ _ _ _ _ (Finset.card_range k).le fun h _ => direct_le hD hM0 hM n p (h64 p hp) _ m hm
  · exact un _ _ _ _ _ hN fun p _ => f4_prob hD hM0 hM n p
  · exact un _ _ _ _ _ hN fun p _ => two_le hD hM0 hM n p
  · exact un _ _ _ _ _ hN2 fun p hp => one_le hD hM0 hM n p (h64 p hp)

/-- **Half-known roots**, for `n` signed digests and weight `M`. -/
theorem half_gen (hD : Draw S D) (hM0 : 0 < M) (hM : M ≤ wgt S) (n : Nat) (hA : ∀ p, p ∈ A) (hN : A.card ≤ N)
    (hA2 : ∀ p, p ∈ A2 ↔ p.sh = 2) (hN2 : A2.card ≤ N2) :
    Pr[fun t => ∃ p : HTPos, View.someHalf p.U (hist t p) | sampleList D n] ≤ oq (N2 * ((128 : Nat) * pr n M 1024 ^ 8) + indB N N2 n M) := by
  refine all_le hD hM0 hM n hA hN hA2 hN2 (fun p t => View.someHalf p.U (hist t p)) 128 8 8 (by decide) fun p t ⟨o, ho, b, hb, h⟩ => ?_
  refine (half_cases (U_le p) ho hb h).imp id fun h => ⟨h.1, 2 * o + b, Finset.mem_range.mpr ?_, h.2⟩
  have h1 : p.U = 64 := h.1
  omega

/-- **Known roots**, for `n` signed digests and weight `M`. -/
theorem root_gen (hD : Draw S D) (hM0 : 0 < M) (hM : M ≤ wgt S) (n : Nat) (hA : ∀ p, p ∈ A) (hN : A.card ≤ N)
    (hA2 : ∀ p, p ∈ A2 ↔ p.sh = 2) (hN2 : A2.card ≤ N2) :
    Pr[fun t => ∃ p : HTPos, View.someRoot p.U (hist t p) | sampleList D n] ≤ oq (N2 * ((64 : Nat) * pr n M 1024 ^ 16) + indB N N2 n M) := by
  refine all_le hD hM0 hM n hA hN hA2 hN2 (fun p t => View.someRoot p.U (hist t p)) 64 16 16 (by decide) fun p t ⟨o, ho, h⟩ => ?_
  refine (root_cases (U_le p) ho h).imp id fun h => ⟨h.1, o, Finset.mem_range.mpr ?_, h.2⟩
  have h1 : p.U = 64 := h.1
  omega
end

theorem card_pos_all : (Finset.univ : Finset HTPos).card = 512 * (n1 * (512 * n3)) := by
  rw [Finset.card_univ, Fintype.card_congr htPosEquiv]
  simp only [Fintype.card_prod, Fintype.card_fin]
  rfl

/-- Positions with 64 owners: both leaves shallow. -/
def P64 : Finset HTPos := ((sf 0 512) ×ˢ (sf d1 s1) ×ˢ (sf 0 512) ×ˢ (sf d3 s3)).map
  (⟨fun x => ⟨⟨x.1.val, x.1.2⟩, ⟨x.2.1.val, x.2.1.2⟩, ⟨x.2.2.1.val, x.2.2.1.2⟩, ⟨x.2.2.2.val, x.2.2.2.2⟩⟩, fun x y h => by
    simp only [HTPos.mk.injEq] at h
    exact Prod.ext (Fin.ext (congrArg Fin.val h.1)) (Prod.ext (Fin.ext (congrArg Fin.val h.2.1)) (Prod.ext (Fin.ext (congrArg Fin.val h.2.2.1)) (Fin.ext (congrArg Fin.val h.2.2.2))))⟩ : Fin (0 + 512) × Fin (d1 + s1) × Fin (0 + 512) × Fin (d3 + s3) ↪ HTPos)
theorem card_P64 : P64.card ≤ Sheet.npos 2 := by
  unfold P64
  rw [Finset.card_map, Finset.card_product, Finset.card_product, Finset.card_product, card_sf, card_sf, card_sf]; decide +kernel
theorem sh_two (p : HTPos) : p.sh = 2 ↔ d1 ≤ p.lf1.val ∧ d3 ≤ p.lf3.val := by
  unfold HTPos.sh shallow
  simp only [show htDeep 1 = d1 from rfl, show htDeep 3 = d3 from rfl]
  split_ifs <;> omega
theorem mem_P64 (p : HTPos) : p ∈ P64 ↔ p.sh = 2 := by
  rw [sh_two]
  unfold P64
  simp only [Finset.mem_map, Finset.mem_product, mem_sf, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨x, h, rfl⟩; exact ⟨h.2.1, h.2.2.2⟩
  · exact fun h => ⟨(⟨p.lf0.val, p.lf0.2⟩, ⟨p.lf1.val, p.lf1.2⟩, ⟨p.lf2.val, p.lf2.2⟩, ⟨p.lf3.val, p.lf3.2⟩), ⟨Nat.zero_le _, h.1, Nat.zero_le _, h.2⟩, rfl⟩

theorem sheet_M : 0 < Sheet.Zm := by decide +kernel
theorem sheet_n : LIFETIME + EARLY_CAPM = Sheet.LD := by decide +kernel
theorem sheet_ind : indB (512 * (n1 * (512 * n3))) (Sheet.npos 2) Sheet.LD Sheet.Zm ≤ 1 / 2 ^ 60 := by decide +kernel
/-- Bound the sum in the root probability directly at the full 91-bit stride cap. -/
theorem sheet_root_sum :
    (Sheet.npos 2 : ℚ) * ((64 : Nat) * pr Sheet.LD Sheet.Zm 1024 ^ 16) +
      indB (512 * (n1 * (512 * n3))) (Sheet.npos 2) Sheet.LD Sheet.Zm ≤ 1 / 2 ^ 62 + 1 / 2 ^ 60 := by
  decide +kernel

/-- **`halfBad_le`**, with the definitions of `Security.lean` written out. -/
theorem halfBad_le_proof (S : Finset HTPos) (D : ProbComp S2769.PairedVerify.Item) (hD : 0 < wgt S → Draw S D) (hM : Sheet.Zm ≤ wgt S) :
    Pr[fun t => ∃ p : HTPos, View.someHalf p.U {c | (⟨p, c⟩ : S2769.PairedVerify.Item) ∈ t} | sampleList D (LIFETIME + EARLY_CAPM)] ≤
      ENNReal.ofReal (((Sheet.npos 2 * 128 : Nat) * ((Sheet.LD * 36 : Nat) / (Sheet.Zm * 1024 : ℚ)) ^ 8 + 1 / 2 ^ 19 : ℚ) : ℝ) := by
  rw [sheet_n]
  refine (half_gen (hD (sheet_M.trans_le hM)) sheet_M hM Sheet.LD Finset.mem_univ card_pos_all.le mem_P64 card_P64).trans (oq_mono ?_)
  refine add_le_add (le_of_eq ?_) (sheet_ind.trans (by norm_num))
  unfold pr; rw [Nat.cast_mul (Sheet.npos 2) 128, mul_assoc, Nat.cast_ofNat (n := 1024)]

/-- **`rootBad_le`**, with the definitions of `Security.lean` written out. -/
theorem rootBad_le_proof (S : Finset HTPos) (D : ProbComp S2769.PairedVerify.Item) (hD : 0 < wgt S → Draw S D) (hM : Sheet.Zm ≤ wgt S) :
    Pr[fun t => ∃ p : HTPos, View.someRoot p.U {c | (⟨p, c⟩ : S2769.PairedVerify.Item) ∈ t} | sampleList D (LIFETIME + EARLY_CAPM)] ≤
      ENNReal.ofReal ((1 / 2 ^ 40 : ℚ) : ℝ) := by
  rw [sheet_n]
  refine (root_gen (hD (sheet_M.trans_le hM)) sheet_M hM Sheet.LD Finset.mem_univ card_pos_all.le mem_P64 card_P64).trans (oq_mono ?_)
  exact sheet_root_sum.trans (by norm_num)

end ShrincsGolfCandidate.KeyW.Half

namespace ShrincsGolfCandidate.KeyW.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open scoped BigOperators ENNReal

export Match2769 (hb)
/-- Proved in `HalfBound.lean`. -/
theorem halfBad_le (S : Finset HTPos) (P : Prm Salt S2769.PairedVerify.Item) (hP : IsKey S P) (hM : Sheet.Zm ≤ wgt S) : Pr[HalfBad | tape P] ≤ ofQ hb := Half.halfBad_le_proof S P.dist hP.dist hM
/-- Proved in `HalfBound.lean`. -/
theorem rootBad_le (S : Finset HTPos) (P : Prm Salt S2769.PairedVerify.Item) (hP : IsKey S P) (hM : Sheet.Zm ≤ wgt S) : Pr[RootBad | tape P] ≤ ofQ (1 / 2 ^ 40) := Half.rootBad_le_proof S P.dist hP.dist hM

end ShrincsGolfCandidate.KeyW.Security

namespace ShrincsGolfCandidate.J4

/-- Both surcharges use the full tape. Only the conditional digest law is needed,
so the estimate applies before the choice of a budget window. -/
theorem halfFacts : HalfFacts where
  half := fun {S P} h hM => KeyW.Half.halfBad_le_proof S P.dist h.dist hM
  root := fun {S P} h hM => KeyW.Half.rootBad_le_proof S P.dist h.dist hM

end ShrincsGolfCandidate.J4

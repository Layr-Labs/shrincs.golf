import ShrincsGolfCandidate.S2795.HalfCover
import ShrincsGolfCandidate.S2795.Sheet

/-! # Half-known and known round-0 roots (`HalfBound.lean`)

`half_gen` and `root_gen` hold for any number `n` of signed digests and any usable weight `M`; the sheet enters at the end.
Sizes at 2,790: a half 2^-11.97, all from 8 twin signatures; indirect ways together below 2^-60; 16 twin signatures 2^-62.4.
The definitions of `Security.lean` are written out, so `Security.lean` can import this file. -/

namespace ShrincsGolfCandidate.S2795.Half

open OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.S2795.Fire
open scoped BigOperators ENNReal

set_option exponentiation.threshold 1000

/-- Choices signed at position `p` (`histAt`). -/
def hist (t : List GoodDigest) (p : HTPos) : Set Choice := {c | ⟨p, c⟩ ∈ t}

/-! ### Rational numbers as probabilities -/

noncomputable def oq (x : ℚ) : ℝ≥0∞ := ENNReal.ofReal (x : ℝ)
theorem oq_mono {a b : ℚ} (h : a ≤ b) : oq a ≤ oq b := ENNReal.ofReal_le_ofReal (by exact_mod_cast h)
theorem oq_add {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) : oq (a + b) = oq a + oq b := by
  unfold oq; rw [Rat.cast_add, ENNReal.ofReal_add (by exact_mod_cast ha) (by exact_mod_cast hb)]
theorem oq_mul {a : ℚ} (ha : 0 ≤ a) (b : ℚ) : oq (a * b) = oq a * oq b := by
  unfold oq; rw [Rat.cast_mul, ENNReal.ofReal_mul (by exact_mod_cast ha)]
theorem oq_nat (n : Nat) : oq n = n := by unfold oq; rw [Rat.cast_natCast, ENNReal.ofReal_natCast]
theorem oq_nm (n : Nat) (b : ℚ) : (n : ℝ≥0∞) * oq b = oq (n * b) := by rw [oq_mul (Nat.cast_nonneg n), oq_nat]
theorem oq_pow {a : ℚ} (ha : 0 ≤ a) (k : Nat) : oq a ^ k = oq (a ^ k) := by
  unfold oq; rw [Rat.cast_pow, ENNReal.ofReal_pow (by exact_mod_cast ha)]

/-- Price of one event: load `n * 36 / M` over `k`. -/
def pr (n M k : Nat) : ℚ := (n * 36 : Nat) / (M * k : ℚ)
theorem pr_nonneg (n M k : Nat) : 0 ≤ pr n M k := by unfold pr; positivity
theorem pr_eq {n M k : Nat} (hM : 0 < M) (hk : 0 < k) : ((n * 36 : Nat) : ℝ≥0∞) / M / k = oq (pr n M k) := by
  unfold oq pr
  have h1 : (0 : ℝ) < M := by exact_mod_cast hM
  have h2 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← div_div, Rat.cast_div, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, Rat.cast_natCast, ENNReal.ofReal_div_of_pos h2, ENNReal.ofReal_div_of_pos h1,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-! ### Union bounds -/

section
variable {S : Finset HTPos} {D : ProbComp GoodDigest} {M : Nat}

theorem hs_le (hD : Draw S D) (hM0 : 0 < M) (hM : M ≤ wgt S) (n : Nat) (p : HTPos) {T : Finset (Nat × Nat)} (hT : Ex p.U T) :
    Pr[fun t => HS p.U (hist t p) T | sampleList D n] ≤ ∏ s ∈ T, oq (pr n M (K s)) :=
  (hit_le hD hM0 hM n p T hT.1 hT.2).trans (le_of_eq (Finset.prod_congr rfl fun s _ => pr_eq hM0 (by unfold K; split_ifs <;> decide)))

theorem prod_const' {T : Finset (Nat × Nat)} {n M k c : Nat} (hc : T.card = c) (h : ∀ s ∈ T, K s = k) :
    ∏ s ∈ T, oq (pr n M (K s)) = oq (pr n M k ^ c) := by
  rw [Finset.prod_congr rfl fun s hs => by rw [h s hs], Finset.prod_const, hc, oq_pow (pr_nonneg _ _ _)]

theorem K_tw {a n : Nat} {X : Finset Nat} : ∀ s ∈ tw a n X, K s = 1024 := fun s hs => by obtain ⟨_, _, _, rfl⟩ := mem_tw.mp hs; rfl
theorem K_bl {m : Nat} {Q : Finset Nat} : ∀ s ∈ bl m Q, K s = 512 := fun s hs => by obtain ⟨_, _, rfl⟩ := mem_bl.mp hs; rfl

theorem direct_le (hD : Draw S D) (hM0 : 0 < M) (hM : M ≤ wgt S) (n : Nat) (p : HTPos) (hp : p.U = 64) (a k : Nat) (hk : k ≤ 1024) :
    Pr[fun t => HS p.U (hist t p) (tw a k ∅) | sampleList D n] ≤ oq (pr n M 1024 ^ k) :=
  (hs_le hD hM0 hM n p (hp ▸ tw_ex a k ∅)).trans (le_of_eq (prod_const' (tw_card hk (Finset.empty_subset _)) K_tw))

def twoB (n M : Nat) : ℚ := (32 : Nat) * ((32 : Nat) * ((560 : Nat) * ((560 : Nat) * pr n M 512 ^ 26)))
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

def oneB (n M : Nat) : ℚ := (128 : Nat) * ((8 : Nat) * ((560 : Nat) * (pr n M 1024 ^ 7 * pr n M 512 ^ 13)))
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

def f4B (n M : Nat) : ℚ := (12 : Nat) * ((635376 : Nat) * ((4 : Nat) * ((4960 : Nat) * ((175616 : Nat) * pr n M 512 ^ 32))))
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

/-! ### All positions -/

/-- Indirect ways, for `N` positions of which `N2` have 64 owners. -/
def indB (N N2 n M : Nat) : ℚ := N * f4B n M + (N * twoB n M + N2 * oneB n M)

theorem f4B_nonneg (n M : Nat) : 0 ≤ f4B n M := by have := pr_nonneg n M 512; unfold f4B; positivity
theorem twoB_nonneg (n M : Nat) : 0 ≤ twoB n M := by have := pr_nonneg n M 512; unfold twoB; positivity
theorem oneB_nonneg (n M : Nat) : 0 ≤ oneB n M := by have := pr_nonneg n M 512; have := pr_nonneg n M 1024; unfold oneB; positivity

theorem U_le (p : HTPos) : p.uLog ≤ 6 := by unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> decide
theorem U_64 {p : HTPos} (h : p.U = 64) : p.sh = 2 := by
  have h1 : 2 ^ p.uLog = 2 ^ 6 := h
  have := Nat.pow_right_injective le_rfl h1
  unfold HTPos.uLog at this; omega

section
variable {S : Finset HTPos} {D : ProbComp GoodDigest} {M N N2 : Nat} {A A2 : Finset HTPos}

/-- Common part: `W` covers the event up to the indirect ways, and only positions with 64 owners have `W`. -/
theorem all_le (hD : Draw S D) (hM0 : 0 < M) (hM : M ≤ wgt S) (n : Nat) (hA : ∀ p, p ∈ A) (hN : A.card ≤ N)
    (hA2 : ∀ p, p ∈ A2 ↔ p.sh = 2) (hN2 : A2.card ≤ N2) (B : HTPos → List GoodDigest → Prop) (k a m : Nat) (hm : m ≤ 1024)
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
    Pr[fun t => ∃ p : HTPos, someHalf p.U (hist t p) | sampleList D n] ≤ oq (N2 * ((128 : Nat) * pr n M 1024 ^ 8) + indB N N2 n M) := by
  refine all_le hD hM0 hM n hA hN hA2 hN2 (fun p t => someHalf p.U (hist t p)) 128 8 8 (by decide) fun p t ⟨o, ho, b, hb, h⟩ => ?_
  refine (half_cases (U_le p) ho hb h).imp id fun h => ⟨h.1, 2 * o + b, Finset.mem_range.mpr ?_, h.2⟩
  have h1 : p.U = 64 := h.1
  omega

/-- **Known roots**, for `n` signed digests and weight `M`. -/
theorem root_gen (hD : Draw S D) (hM0 : 0 < M) (hM : M ≤ wgt S) (n : Nat) (hA : ∀ p, p ∈ A) (hN : A.card ≤ N)
    (hA2 : ∀ p, p ∈ A2 ↔ p.sh = 2) (hN2 : A2.card ≤ N2) :
    Pr[fun t => ∃ p : HTPos, someRoot p.U (hist t p) | sampleList D n] ≤ oq (N2 * ((64 : Nat) * pr n M 1024 ^ 16) + indB N N2 n M) := by
  refine all_le hD hM0 hM n hA hN hA2 hN2 (fun p t => someRoot p.U (hist t p)) 64 16 16 (by decide) fun p t ⟨o, ho, h⟩ => ?_
  refine (root_cases (U_le p) ho h).imp id fun h => ⟨h.1, o, Finset.mem_range.mpr ?_, h.2⟩
  have h1 : p.U = 64 := h.1
  omega
end

/-! ### The sheet -/

theorem card_pos_all : (Finset.univ : Finset HTPos).card = 512 * (960 * (512 * 423)) := by
  rw [Finset.card_univ, Fintype.card_congr htPosEquiv]
  simp only [Fintype.card_prod, Fintype.card_fin]
  rfl

/-- Shallow leaves. -/
def sf (a b : Nat) : Finset (Fin (a + b)) := Finset.univ.filter fun i => a ≤ i.val
theorem mem_sf {a b : Nat} (i : Fin (a + b)) : i ∈ sf a b ↔ a ≤ i.val := by unfold sf; simp
theorem card_sf (a b : Nat) : (sf a b).card = b := by
  unfold sf
  rw [Finset.card_filter, Fin.sum_univ_add, Finset.sum_congr rfl fun i _ => by rw [Fin.val_castAdd, if_neg (by omega)], Finset.sum_const_zero, zero_add,
    Finset.sum_congr rfl fun i _ => by rw [Fin.val_natAdd, if_pos (by omega)], Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- Positions with 64 owners: both leaves shallow. -/
def P64 : Finset HTPos := ((sf 0 512) ×ˢ (sf 896 64) ×ˢ (sf 0 512) ×ˢ (sf 334 89)).map
  (⟨fun x => ⟨⟨x.1.val, x.1.2⟩, ⟨x.2.1.val, x.2.1.2⟩, ⟨x.2.2.1.val, x.2.2.1.2⟩, ⟨x.2.2.2.val, x.2.2.2.2⟩⟩, fun x y h => by
    simp only [HTPos.mk.injEq] at h
    exact Prod.ext (Fin.ext (congrArg Fin.val h.1)) (Prod.ext (Fin.ext (congrArg Fin.val h.2.1)) (Prod.ext (Fin.ext (congrArg Fin.val h.2.2.1)) (Fin.ext (congrArg Fin.val h.2.2.2))))⟩ : Fin (0 + 512) × Fin (896 + 64) × Fin (0 + 512) × Fin (334 + 89) ↪ HTPos)
theorem card_P64 : P64.card ≤ Sheet.npos 2 := by
  unfold P64
  rw [Finset.card_map, Finset.card_product, Finset.card_product, Finset.card_product, card_sf, card_sf, card_sf]; decide +kernel
theorem sh_two (p : HTPos) : p.sh = 2 ↔ 896 ≤ p.lf1.val ∧ 334 ≤ p.lf3.val := by
  unfold HTPos.sh shallow
  simp only [show htDeep 1 = 896 from rfl, show htDeep 3 = 334 from rfl]
  split_ifs <;> omega
theorem mem_P64 (p : HTPos) : p ∈ P64 ↔ p.sh = 2 := by
  rw [sh_two]
  unfold P64
  simp only [Finset.mem_map, Finset.mem_product, mem_sf, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨x, h, rfl⟩; exact ⟨h.2.1, h.2.2.2⟩
  · exact fun h => ⟨(⟨p.lf0.val, p.lt.1⟩, ⟨p.lf1.val, p.lt.2.1⟩, ⟨p.lf2.val, p.lt.2.2.1⟩, ⟨p.lf3.val, p.lt.2.2.2⟩), ⟨Nat.zero_le _, h.1, Nat.zero_le _, h.2⟩, rfl⟩

theorem sheet_M : 0 < Sheet.Zm := by decide +kernel
theorem sheet_n : LIFETIME + EARLY_CAP = Sheet.LD := by decide +kernel
theorem sheet_ind : indB (512 * (960 * (512 * 423))) (Sheet.npos 2) Sheet.LD Sheet.Zm ≤ 1 / 2 ^ 60 := by decide +kernel
theorem sheet_root : (Sheet.npos 2 : ℚ) * ((64 : Nat) * pr Sheet.LD Sheet.Zm 1024 ^ 16) ≤ 1 / 2 ^ 62 := by decide +kernel

/-- **`halfBad_le`**, with the definitions of `Security.lean` written out. -/
theorem halfBad_le_proof (S : Finset HTPos) (D : ProbComp GoodDigest) (hD : 0 < wgt S → Draw S D) (hM : Sheet.Zm ≤ wgt S) :
    Pr[fun t => ∃ p : HTPos, someHalf p.U {c | (⟨p, c⟩ : GoodDigest) ∈ t} | sampleList D (LIFETIME + EARLY_CAP)] ≤
      ENNReal.ofReal (((Sheet.npos 2 * 128 : Nat) * ((Sheet.LD * 36 : Nat) / (Sheet.Zm * 1024 : ℚ)) ^ 8 + 1 / 2 ^ 19 : ℚ) : ℝ) := by
  rw [sheet_n]
  refine (half_gen (hD (sheet_M.trans_le hM)) sheet_M hM Sheet.LD Finset.mem_univ card_pos_all.le mem_P64 card_P64).trans (oq_mono ?_)
  refine add_le_add (le_of_eq ?_) (sheet_ind.trans (by norm_num))
  unfold pr; rw [Nat.cast_mul (Sheet.npos 2) 128, mul_assoc, Nat.cast_ofNat (n := 1024)]

/-- **`rootBad_le`**, with the definitions of `Security.lean` written out. -/
theorem rootBad_le_proof (S : Finset HTPos) (D : ProbComp GoodDigest) (hD : 0 < wgt S → Draw S D) (hM : Sheet.Zm ≤ wgt S) :
    Pr[fun t => ∃ p : HTPos, someRoot p.U {c | (⟨p, c⟩ : GoodDigest) ∈ t} | sampleList D (LIFETIME + EARLY_CAP)] ≤
      ENNReal.ofReal ((1 / 2 ^ 40 : ℚ) : ℝ) := by
  rw [sheet_n]
  refine (root_gen (hD (sheet_M.trans_le hM)) sheet_M hM Sheet.LD Finset.mem_univ card_pos_all.le mem_P64 card_P64).trans (oq_mono ?_)
  exact (add_le_add sheet_root sheet_ind).trans (by norm_num)

end ShrincsGolfCandidate.S2795.Half

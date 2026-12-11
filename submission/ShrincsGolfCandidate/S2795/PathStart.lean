import ShrincsGolfCandidate.S2795.PathChain
/-! # The programs of rounds 0 and 1 and the start sums bound the model (`PathStart.lean`) -/
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
namespace P512E
set_option linter.unusedSectionVars false
open Finset
open ShrincsGolfCandidate.M167_2832.SplitFast (force force_eq force1 force1_eq force2 force2_eq nth mp mp_eq nth_map cond_ble)
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_congr pack_append pack_mod pack_div)
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_congr umean_mul_right umean_mul_left umean_nonneg umean_sum)
open P512S (rl rl_congr rl_succ force3_eq Bd pack_casting cdv)

/-! ### Programs -/
/-- New table, zero outside the program's range. -/
def U1G (J n q : ℕ) (w : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (U : ℕ → ℕ → ℕ → ℕ → ℕ) (c b h i : ℕ) : ℕ := if c ≤ 8 ∧ c + b + h ≤ q then U1F J n q w U 1 (c + b) c h i else 0

theorem run1_ok {p W Pw J q M : ℕ} (hp : p ≤ 1) (H : WOK (p + 1) W Pw q) (hM : 2 ^ (4 * q + 33) * M + 2 ^ (4 * q + 32) < 2 ^ W) {U : ℕ → ℕ → ℕ → ℕ → ℕ} (hU : ∀ c b k, ∑ i ∈ range (J + p), U c b k i ≤ M)
    {V : List (List (List ℕ))} (hV : RepE q V fun c b k => pkD W (J + p) (U c b k)) : ∃ V' U', (∀ k, run1 p W Pw J q (O1 (p + 1) W 0) (O1 (p + 1) W 1) V k = k V') ∧ RepE q V' (fun c b k => pkD W (J + p) (U' c b k)) ∧
      (∀ c b k, ∑ i ∈ range (J + p), U' c b k i ≤ 2 * M + (J + p)) ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = q → ∀ {ls : ℕ → ℕ} {L : ℕ → ℚ} {sc : ℚ → ℕ} {E k : ℕ}, (∀ a, 0 ≤ L a) → Bd I sc ls L (p + 1) J (J + p) E k U → Bd1 I ls L sc (p + 1) J (J + p) E k U' := by
  obtain ⟨K, w, h1, h2, h3⟩ := lw1_ok H
  have hW : 0 < W := by have := H.wd; omega
  have N : ∀ s c h o, s + h + o = q → c < min s 8 + 1 → _ := fun s c h o hs hc => newE_eq (t := 1) (c := c) hp hW (by norm_num) hs hM (h2.mass s (by omega) c hc) (κ := fun s c x e => pkD W 16 (w s c x e)) (fun _ _ _ => rfl) hU
  refine ⟨rl (min q 8 + 1) fun c => rl (q - c + 1) fun b => rl (q - c - b + 1) fun h => pkD W (J + p) (U1G J (J + p) q w U c b h), U1G J (J + p) q w U, fun k => ?_, rfl, fun c b h => ?_, fun {I} _ _ hI {ls L sc E k} hL hB p' t hp' ht l π i hi => ?_⟩
  · unfold run1
    rw [rdE_eq, h1]
    refine (rndE_eq h2.sh _ 1 hV _).trans ((force3_eq _ _).trans (congrArg k ?_))
    refine (arr_rep (q := q) fun s c h o => newE (rdF p W J (4 * q + 32)) 1 (fun s c x e => pkD W 16 (w s c x e)) (fun c b k => pkD W (J + p) (U c b k)) s c h o).trans ?_
    refine rl_congr rfl fun c hc => rl_congr rfl fun b hb => rl_congr rfl fun h hh => ?_
    refine (N (c + b) c h (q - (c + b) - h) (by omega) (by omega)).1.trans ?_
    refine pkD_congr fun i _ => ?_
    unfold U1G; rw [if_pos (by omega)]; rfl
  · unfold U1G
    split_ifs with hr
    · exact (N (c + b) c h (q - (c + b) - h) (by omega) (by omega)).2
    · simp
  · refine (bd1_ok hI (by omega) hL h3 h2.top hB p' t hp' ht l π i hi).trans (le_of_eq ?_)
    have e1 := card3 (sub32 (c := 4) (by norm_num) p' t)
    have e2 := card_oM hp' ht
    have e3 : (oM p' t).card ≤ (cm 32 p' t).card := (card_le_univ _).trans (by rw [Fintype.card_coe])
    unfold U1G; rw [if_pos (by omega)]

theorem run0_ok {p W Pw J q M : ℕ} (hp : p ≤ 1) (H : WOK (p + 1) W Pw q) (hM : 2 ^ (4 * q + 33) * M + 2 ^ (4 * q + 32) < 2 ^ W) {U : ℕ → ℕ → ℕ → ℕ → ℕ} (hU : ∀ c b k, ∑ i ∈ range (J + p), U c b k i ≤ M)
    {V : List (List (List ℕ))} (hV : RepE q V fun c b k => pkD W (J + p) (U c b k)) : ∃ U' : ℕ → ℕ → ℕ → ℕ → ℕ,
      (∀ k, run0 p W Pw J q (O0 (p + 1) W 0) (O0 (p + 1) W 1) V k = k (rl (q + 1) fun h => rl (q - h + 1) fun o => rl 2 fun c => pkD W (J + p) (U' c (q - h - o) h))) ∧
      (∀ c < 2, ∀ s h, s + h ≤ q → ∑ i ∈ range (J + p), U' c s h i ≤ 2 * M + (J + p)) ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = q → ∀ {ls : ℕ → ℕ} {L : ℕ → ℚ} {sc : ℚ → ℕ} {E k ng g : ℕ}, ng ≤ 32 → g = 1 ∨ g = 2 → (∀ a, 0 ≤ L a) → Bd1 I ls L sc (p + 1) J (J + p) E k U → Bd0 I ls L sc (p + 1) J (J + p) E k ng g (U' (g - 1)) := by
  obtain ⟨K, w, h1, h2, h3⟩ := lw0_ok H
  have hW : 0 < W := by have := H.wd; omega
  have N : ∀ s c h o, s + h + o = q → c < 2 → _ := fun s c h o hs hc => newE_eq (t := 3) (c := c) hp hW (by norm_num) hs hM (h2.mass s (by omega) c hc) (κ := fun s c x e => pkD W 16 (w s c x e)) (fun _ _ _ => rfl) hU
  refine ⟨fun c s h => U1F J (J + p) q w U 3 s c h, fun k => ?_, fun c hc s h hs => (N s c h (q - s - h) (by omega) hc).2, fun {I} _ _ hI {ls L sc E k ng g} h32 hg hL hB => bd0_ok hI h32 hg (by omega) hL h3 h2.top hB⟩
  unfold run0
  rw [rdE_eq, h1]
  refine (rndE_eq h2.sh _ 3 hV _).trans (congrArg k ?_)
  refine rl_congr rfl fun h hh => rl_congr rfl fun o ho => rl_congr rfl fun c hc => ?_
  refine (N (q - h - o) c h o (by omega) hc).1.trans ?_
  beta_reduce
  unfold U1F; rw [show q - (q - h - o) - h = o by omega]

/-! ### Start sums -/
theorem zs3_rl (n2 n3 : ℕ) : ∀ (n : ℕ) (f g : ℕ → ℕ), zs3 n2 n3 (rl (n + 1) f) (rl n g) = rl n fun h => n3 * f h + n2 * f (h + 1) + g h
  | 0, f, g => by rw [rl_succ]; rfl
  | n + 1, f, g => by
    refine Eq.trans ?_ (rl_succ n _).symm
    rw [rl_succ (n + 1) f, rl_succ n g, ← zs3_rl n2 n3 n (fun i => f (i + 1)) fun i => g (i + 1), rl_succ n fun i => f (i + 1)]
    rfl
theorem stS_rl (n2 n3 : ℕ) : ∀ (n : ℕ) (F : ℕ → ℕ → ℕ), stS n2 n3 (rl (n + 1) fun s => rl (n - s + 1) (F s)) = rl n fun s => rl (n - s) fun h => TP 1 n2 n3 F s h
  | 0, F => by rw [rl_succ]; rfl
  | n + 1, F => by
    refine Eq.trans ?_ (rl_succ n _).symm
    have ih := stS_rl n2 n3 n fun s => F (s + 1)
    have z := zs3_rl n2 n3 (n + 1) (F 0) (F 1)
    have e0 : (rl (n + 1 + 1) fun s => rl (n + 1 - s + 1) (F s)) = rl (n + 1 + 1) (F 0) :: rl (n + 1) fun s => rl (n - s + 1) (F (s + 1)) := by
      rw [rl_succ]; exact congrArg _ (rl_congr rfl fun s hs => rl_congr (by omega) fun _ _ => rfl)
    have e1 : (rl (n + 1) fun s => rl (n - s + 1) (F (s + 1))) = rl (n + 1) (F 1) :: rl n fun s => rl (n - (s + 1) + 1) (F (s + 1 + 1)) := rl_succ n _
    have r1 : stS n2 n3 (rl (n + 1 + 1) (F 0) :: rl (n + 1) fun s => rl (n - s + 1) (F (s + 1))) = zs3 n2 n3 (rl (n + 1 + 1) (F 0)) (rl (n + 1) (F 1)) :: stS n2 n3 (rl (n + 1) fun s => rl (n - s + 1) (F (s + 1))) := by rw [e1]; rfl
    rw [e0, r1, ih, z]
    refine congrArg₂ List.cons (rl_congr rfl fun h _ => ?_) (rl_congr rfl fun s hs => rl_congr (by omega) fun h _ => rfl)
    simp only [TP]; ring
theorem start_eq (n2 n3 : ℕ) : ∀ (n : ℕ) (F : ℕ → ℕ → ℕ), start n2 n3 n (rl (n + 1) fun s => rl (n - s + 1) (F s)) = ((TP 1 n2 n3)^[n] F) 0 0
  | 0, F => rfl
  | n + 1, F => by
    change force2 (stS n2 n3 _) (start n2 n3 n) = _
    rw [force2_eq, stS_rl, Function.iterate_succ_apply, ← start_eq n2 n3 n (TP 1 n2 n3 F)]
    congr 1
    exact rl_congr rfl fun s hs => rl_congr (by omega) fun _ _ => rfl
theorem ssum_ok {W n lo cn : ℕ} (hn : lo + cn ≤ n) {u : ℕ → ℕ} (hu : ∑ i ∈ range n, u i < 2 ^ W - 1) : ssum (2 ^ W - 1) (W * lo) (2 ^ (W * cn) - 1) (pkD W n u) = ∑ i ∈ range cn, u (n - lo - cn + i) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = lo + (cn + r) := ⟨n - lo - cn, by omega⟩
  have le : ∀ i < lo + (cn + r), u i ≤ ∑ i ∈ range (lo + (cn + r)), u i := fun i hi => single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
  have lt : ∀ j < lo + (cn + r), u (lo + (cn + r) - 1 - j) < 2 ^ W := fun j hj => by have := le (lo + (cn + r) - 1 - j) (by omega); omega
  unfold ssum pkD
  change Nat.land (Nat.shiftRight _ _) _ % _ = _
  rw [show Nat.land (Nat.shiftRight (pack W (lo + (cn + r)) fun j => u (lo + (cn + r) - 1 - j)) (W * lo)) (2 ^ (W * cn) - 1) = (pack W (lo + (cn + r)) fun j => u (lo + (cn + r) - 1 - j)) / 2 ^ (W * lo) % 2 ^ (W * cn) from by
    rw [← Nat.shiftRight_eq_div_pow]; exact Nat.and_two_pow_sub_one_eq_mod _ _]
  rw [pow_mul, pow_mul, pack_div (cn + r) fun i hi => lt i (by omega), pack_mod r fun i hi => lt (lo + i) (by omega)]
  have e : ∑ i ∈ range cn, u (lo + (cn + r) - 1 - (lo + i)) = ∑ i ∈ range cn, u (lo + (cn + r) - lo - cn + i) := by
    rw [← sum_range_reflect]; exact sum_congr rfl fun i hi => by rw [mem_range] at hi; congr 1; omega
  rw [← e]
  refine pack_casting cn _ (lt_of_le_of_lt ?_ hu)
  rw [e]
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => by rw [show lo + (cn + r) - lo - cn + i = r + i by omega])) ?_
  rw [show lo + (cn + r) = r + cn + lo by omega, sum_range_add _ (r + cn), sum_range_add _ r]
  omega

section
attribute [local instance 10] Classical.propDecidable
theorem TP_mean (n2 n3 D q : ℕ) (hD : D ≠ 0) (F : ℕ → ℕ → ℕ) : ((TP (((1 : ℕ) : ℚ) / (D : ℚ)) ((n2 : ℚ) / D) ((n3 : ℚ) / D))^[q] fun j k => (F j k : ℚ)) 0 0 = (((TP 1 n2 n3)^[q] F) 0 0 : ℕ) / (D : ℚ) ^ q := by
  have h := TP_cast 1 n2 n3 D 1 (by exact_mod_cast hD) q F
  simp only [div_one, mul_one] at h
  rw [h]
/-- First owners by group: `ng` groups, half of them of each parity. -/
structure NG (ng n2 n3 : ℕ) : Prop where
  le : ng ≤ 32
  pos : 0 < ng
  a : ∀ t : Fin ng, (univ.filter fun o : Fin ng => o.val % 32 = t.val % 32).card = 1
  b : ∀ t : Fin ng, (univ.filter fun o : Fin ng => o.val % 2 = t.val % 2 ∧ o.val % 32 ≠ t.val % 32).card = n2
  c : 1 + n2 + n3 = ng
theorem ng16 : NG 16 7 8 := ⟨by norm_num, by norm_num, by decide +kernel, by decide +kernel, rfl⟩
theorem ng32 : NG 32 15 16 := ⟨by norm_num, by norm_num, by decide +kernel, by decide +kernel, rfl⟩

variable {I : Type} [Fintype I] [DecidableEq I]
/-- **Model bound**: mean over all signatures of the values whose score satisfies `P`, for every target. -/
def MB (I : Type) [Fintype I] [DecidableEq I] (ls : ℕ → ℕ) (L : ℕ → ℚ) (sc : ℚ → ℕ) (m k ng g : ℕ) (P : ℕ → Prop) (B : ℚ) : Prop := ∀ (tw : Fin ng) (te : Fin g) (l0 l : L16) (π : P512S.Pth k),
  umean (I → Fin ng) (fun w => umean (I → L16) fun r => umean (I → Fin g × Om0) fun z => umean (Th1 I k) fun θ => if P (S0 ls sc w tw te l0 l π r z θ) then X0 L m w tw te l0 l π r z θ else 0) ≤ B

/-- **The start sum bounds the model**: classes `a, ..., a + cn - 1`. -/
theorem start_ok {W q n J E ng g n2 n3 lo cn c M m k : ℕ} (hng : NG ng n2 n3) (hI : Fintype.card I = q) (hn : n = J ∨ n = J + 1) (hlo : lo + cn ≤ n) (hc : c = g - 1) (hc2 : c < 2) {U' : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hM : M < 2 ^ W - 1) (mass : ∀ s h, s + h ≤ q → ∑ i ∈ range n, U' c s h i ≤ M) {ls : ℕ → ℕ} {L : ℕ → ℚ} {sc : ℚ → ℕ} (hL : ∀ a, 0 ≤ L a) (hB : Bd0 I ls L sc m J n E k ng g (U' c)) {P : ℕ → Prop}
    (hP : ∀ z, P z → n - lo - cn ≤ min z J ∧ min z J < n - lo) :
    MB I ls L sc m k ng g P ((fin W q c n2 n3 lo cn (rl (q + 1) fun h => rl (q - h + 1) fun o => rl 2 fun c => pkD W n (U' c (q - h - o) h)) : ℕ) / ((ng : ℚ) ^ q * 2 ^ E)) := by
  set F : ℕ → ℕ → ℕ := fun s h => ∑ i ∈ range cn, U' c s h (n - lo - cn + i) with hF
  have e1 : fin W q c n2 n3 lo cn (rl (q + 1) fun h => rl (q - h + 1) fun o => rl 2 fun c => pkD W n (U' c (q - h - o) h)) = ((TP 1 n2 n3)^[q] F) 0 0 := by
    unfold fin coll
    simp only [force_eq, force2_eq]
    rw [← start_eq, tb_rl]
    congr 1
    refine rl_congr rfl fun s hs => ?_
    rw [tb_rl]
    have hs' : s ≤ q := Nat.lt_succ_iff.mp hs
    refine rl_congr rfl fun h hh => ?_
    have hh' : h ≤ q - s := Nat.lt_succ_iff.mp hh
    simp only [Nat.sub_eq]
    rw [nth_rl _ _ (by omega), nth_rl _ _ (by omega), nth_rl _ _ hc2, show q - h - (q - s - h) = s by omega]
    exact ssum_ok hlo (lt_of_le_of_lt (mass s h (by omega)) hM)
  intro tw te l0 l π
  have ne : NeZero ng := ⟨hng.pos.ne'⟩
  have s := start_gen (I := I) 1 n2 tw (fun s h => (F s h : ℚ)) (hng.a tw) (hng.b tw)
  have e3 : ((ng : ℚ) - (1 : ℕ) - n2) = n3 := by rw [← hng.c]; push_cast; ring
  rw [hI, e3, TP_mean _ _ _ _ hng.pos.ne'] at s
  rw [e1, ← div_div, ← s, le_div_iff₀ (by positivity), ← umean_mul_right]
  refine umean_mono fun w => ?_
  have b := hB w tw te l0 l π
  have X0n : ∀ r z θ, 0 ≤ X0 L m w tw te l0 l π r z θ := fun r z θ => mul_nonneg (fa8_ge _ _ _ _ _ _).2 (X1_nn hL _ _ _ _ _)
  simp only [hF]
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_right (c := ∑ i ∈ range cn, umean (I → L16) (fun r => umean (I → Fin g × Om0) fun z => umean (Th1 I k) fun θ => if min (S0 ls sc w tw te l0 l π r z θ) J = n - lo - cn + i then X0 L m w tw te l0 l π r z θ else 0)) ?_ (show (0 : ℚ) ≤ 2 ^ E by positivity)) ?_
  · rw [← umean_sum]
    refine umean_mono fun r => ?_
    rw [← umean_sum]
    refine umean_mono fun z => ?_
    rw [← umean_sum]
    refine umean_mono fun θ => ?_
    have nn : ∀ i ∈ range cn, 0 ≤ if min (S0 ls sc w tw te l0 l π r z θ) J = n - lo - cn + i then X0 L m w tw te l0 l π r z θ else 0 := fun i _ => by split_ifs; exacts [X0n r z θ, le_rfl]
    split_ifs with hh
    · obtain ⟨h1, h2⟩ := hP _ hh
      refine le_trans (le_of_eq ?_) (single_le_sum nn (mem_range.mpr (show min (S0 ls sc w tw te l0 l π r z θ) J - (n - lo - cn) < cn by omega)))
      exact (if_pos (by omega)).symm
    · exact sum_nonneg nn
  · rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [mem_range] at hi
    exact b (n - lo - cn + i) (by omega)
end
end P512E

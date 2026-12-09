import ShrincsGolfCandidate.S2795.PairD0c
import ShrincsGolfCandidate.S2795.PairD0
/-! Merge terms. -/
set_option exponentiation.threshold 4000
set_option linter.unusedVariables false
namespace P512S
open PD0 P512
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_lt pack_mul pack_sum)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth nth_eq nth_map mp mp_eq cond_ble forceL_eq sum_range_map)
open Finset

/-- `famQ`. -/
noncomputable def famN (f : FamL) (g : ℕ) : Fam :=
  ⟨fun x y => ((nth 0 (nth [] f.E x) y : ℕ) : ℚ) / 2 ^ (2 * g), (f.be : ℚ) / 2 ^ 16, (f.e1 : ℚ) / 2 ^ 16, (f.e0 : ℚ) / 2 ^ 16⟩
/-- `k1Q` with `at3`. -/
noncomputable def k1N (KT : List (List (List ℕ))) (a b x : ℕ) : ℚ := ∑ y ∈ range (a + b - x + 1), kdN KT 0 a b x y
theorem k1N_nn (KT : List (List (List ℕ))) (a b x : ℕ) : 0 ≤ k1N KT a b x := sum_nonneg fun y _ => kdN_nn _ _ _ _ _ _
noncomputable def gN (f : FamL) (g x : ℕ) : ℚ := (nth 0 f.g x : ℕ) / 2 ^ g
noncomputable def wN (f : FamL) (n : ℕ) : ℚ := (nth 0 f.w n : ℕ) / 2 ^ 30

theorem famN_ok (q : ℕ) {f : FamL} (g : ℕ) (h : 0 < f.e0) : (famN f g).Ok q := by
  have : (0 : ℚ) < f.e0 := by exact_mod_cast h
  constructor <;> intros <;> simp only [famN] <;> positivity

/-! ### Checks of the hints -/
theorem gchk_ok {q : ℕ} {f : FamL} (h : gchk q f = true) (g : ℕ) {x y : ℕ} (hq : x + y ≤ q) : (famN f g).E x y ≤ gN f g x * gN f g y := by
  have h1 := allL_ok (allL_ok h x (List.mem_range.mpr (Nat.lt_succ_of_le (by omega)))) y (List.mem_range.mpr (Nat.lt_succ_of_le (show y ≤ q - x by omega)))
  have h2 : nth 0 (nth [] f.E x) y ≤ nth 0 f.g x * nth 0 f.g y := Nat.le_of_ble_eq_true h1
  have h3 : ((nth 0 (nth [] f.E x) y : ℕ) : ℚ) ≤ (nth 0 f.g x : ℕ) * (nth 0 f.g y : ℕ) := by exact_mod_cast h2
  simp only [famN, gN]
  rw [div_mul_div_comm, ← pow_add, ← two_mul]
  exact div_le_div_of_nonneg_right h3 (by positivity)

theorem wchk_ok {q : ℕ} {f : FamL} (h : wchk q f = true) (g : ℕ) {n : ℕ} (hn : n ≤ q) : (famN f g).u ^ q ≤ (wN f n * (famN f g).u ^ n) ^ 2 := by
  have h1 := allL_ok h n (List.mem_range.mpr (Nat.lt_succ_of_le hn))
  have h2 : 2 ^ 60 * (7 * f.e0 + f.e1) ^ q * 2 ^ (38 * n) ≤ nth 0 f.w n * nth 0 f.w n * (7 * f.e0 + f.e1) ^ (2 * n) * 2 ^ (19 * q) :=
    Nat.le_of_ble_eq_true h1
  have hu : (famN f g).u = ((7 * f.e0 + f.e1 : ℕ) : ℚ) / 2 ^ 19 := by
    unfold Fam.u famN; push_cast; ring
  rw [hu]
  unfold wN
  generalize 7 * f.e0 + f.e1 = U at *
  generalize nth 0 f.w n = w at *
  have h3 : (2 : ℚ) ^ 60 * (U : ℚ) ^ q * 2 ^ (38 * n) ≤ w * w * (U : ℚ) ^ (2 * n) * 2 ^ (19 * q) := by exact_mod_cast h2
  have e : ((w : ℚ) / 2 ^ 30 * ((U : ℚ) / 2 ^ 19) ^ n) ^ 2 = w * w * (U : ℚ) ^ (2 * n) / (2 ^ 60 * 2 ^ (38 * n)) := by
    rw [div_pow, div_mul_div_comm, div_pow]
    congr 1
    · ring
    · rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; congr 2; ring
  rw [e, div_pow, ← pow_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-! ### Sums over the hits -/
theorem p384 (j : ℕ) : ((2 : ℕ) ^ 384) ^ j = (2 ^ 128) ^ (3 * j + 0) := by
  rw [← pow_mul, ← pow_mul]; congr 1; omega
theorem ztab_ok {Q q : ℕ} (hQ : q ≤ Q) (hq : q ≤ 28) {KT : List (List (List ℕ))} (hK : KTchk Q KT = true)
    (hl : lowR q 65536 (cntr q 65536 KT) = true) {f : FamL} {k : List (List ℕ) → ℕ} (hk : ztab q (cntr q 65536 KT) f k ≠ 0) :
    ∃ z : ℕ → ℕ → ℕ, ztab q (cntr q 65536 KT) f k = k (rl (q + 1) fun s => rl (min s 8 + 1) (z s)) ∧ ∀ g a b, a + b ≤ q →
      (∑ x ∈ range (a + b + 1), k1N KT a b x * (famN f g).e0 ^ (a + b - x) * gN f g x) * 2 ^ (g + 64) ≤ z (a + b) (min a 8) := by
  let U : ℕ → ℕ → ℕ := fun s x => nth 0 f.g x * pw f.e0 (2 ^ 24) (s - x) / 2 ^ 24 + 1
  let z : ℕ → ℕ → ℕ := fun s c => dt (nth [] (cntr q 65536 KT) s) (rl (s + 1) (U s)) / (2 ^ 384) ^ (min s 8 - c) % 2 ^ 128
  unfold ztab at hk ⊢
  rw [fn1_eq] at hk ⊢
  obtain ⟨e1, h1⟩ := mapF_ne _ (fun s => rl (min s 8 + 1) (z s)) (fun s => ∀ x ≤ s, U s x < 2 ^ 57) _ (fun s hs k1 hk1 => by
    have hs' : s < q + 1 := List.mem_range.mp hs
    have e : mp (fun x => Nat.succ (Nat.div (Nat.mul (nth 0 f.g x) (nth 0 (pws f.e0 (Nat.succ q) (Nat.pow 2 24)) (Nat.sub s x))) (Nat.pow 2 24)))
        (List.range (Nat.succ s)) = rl (s + 1) (U s) := by
      rw [mp_eq, pws_eq]
      refine rl_congr rfl fun x hx => ?_
      rw [nth_map 0 _ (by simp only [Nat.sub_eq, Nat.succ_eq_add_one]; omega)]; rfl
    rw [fn1_eq, e] at hk1 ⊢
    obtain ⟨h1, -⟩ := cond_ne hk1
    rw [cond_tr _ _ h1, fn_eq, n9, zrow_eq, List.append_nil]
    exact ⟨rfl, fun x hx => small_ok h1 _ (List.mem_map.mpr ⟨x, List.mem_range.mpr (by omega), rfl⟩)⟩) _ hk
  refine ⟨z, e1, fun g a b hs => ?_⟩
  have U57 := h1 (a + b) (List.mem_range.mpr (Nat.lt_succ_of_le hs))
  have G := dt_ge (d := 0) hQ hq hK hl hs (by omega) U57 (β := fun x => (nth 0 f.g x : ℕ) * ((f.e0 : ℚ) / 2 ^ 16) ^ (a + b - x)) fun x hx => by
    refine le_trans ?_ (div_up _ (by positivity))
    have p := pw_le f.e0 (a + b - x) (2 ^ 24)
    rw [le_div_iff₀ (by positivity)]
    have g0 : (0 : ℚ) ≤ (nth 0 f.g x : ℕ) := by positivity
    have := mul_le_mul_of_nonneg_left p g0
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · push_cast; ring
    · push_cast; ring
  have e2 : slot 128 (dt (nth [] (cntr q 65536 KT) (a + b)) (rl (a + b + 1) (U (a + b)))) (3 * (min (a + b) 8 - min a 8) + 0) = z (a + b) (min a 8) := by
    change _ / (2 ^ 128) ^ (3 * (min (a + b) 8 - min a 8) + 0) % 2 ^ 128 = _ / (2 ^ 384) ^ (min (a + b) 8 - min a 8) % 2 ^ 128
    rw [p384]
  rw [e2] at G
  refine le_trans (le_of_eq ?_) G
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have e3 : mK (kdN KT) (((65536 : ℕ) : ℚ) / 2 ^ 16) 0 a b x = k1N KT a b x := by
    unfold mK k1N
    refine sum_congr rfl fun y _ => ?_
    rw [show ((65536 : ℕ) : ℚ) / 2 ^ 16 = 1 by norm_num, one_pow, one_mul]
  rw [e3]
  simp only [gN, famN]
  rw [pow_add]
  field_simp

theorem ctab_ok (q : ℕ) (f : FamL) (k : List (List ℕ) → ℕ) : ∃ c : ℕ → ℕ → ℕ, ctab q f k = k (rl (q + 1) fun s => rl (q - s + 1) (c s)) ∧
    ∀ g s h, s + h ≤ q → 2 ^ 40 * (famN f g).v ^ h * wN f (s + h) ≤ c s h := by
  refine ⟨fun s h => pw ((7 * f.e0 + f.be) / 8 + 1) (2 ^ 40) h * nth 0 f.w (s + h) / 2 ^ 30 + 1, ?_, fun g s h hs => ?_⟩
  · unfold ctab
    rw [fn1_eq, fn2_eq]
    refine congrArg k ?_
    rw [mp_eq, pws_eq]
    refine rl_congr rfl fun s hs => ?_
    rw [mp_eq]
    refine rl_congr rfl fun h hh => ?_
    simp only [Nat.sub_eq, Nat.succ_eq_add_one] at hs hh
    rw [nth_map 0 _ (by simp only [Nat.succ_eq_add_one]; omega)]; rfl
  · refine le_trans ?_ (div_up _ (by positivity))
    have hv : (famN f g).v ≤ (((7 * f.e0 + f.be) / 8 + 1 : ℕ) : ℚ) / 2 ^ 16 := by
      have := div_up (7 * f.e0 + f.be) (b := 8) (by norm_num)
      refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right this (by positivity))
      unfold Fam.v famN; push_cast; ring
    have v0 : 0 ≤ (famN f g).v := by unfold Fam.v famN; positivity
    have p := pw_le ((7 * f.e0 + f.be) / 8 + 1) h (2 ^ 40)
    have p2 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v0 hv h) (show (0 : ℚ) ≤ ((2 ^ 40 : ℕ) : ℚ) by positivity)).trans p
    have w0 : (0 : ℚ) ≤ (nth 0 f.w (s + h) : ℕ) := by positivity
    have := mul_le_mul_of_nonneg_right p2 w0
    unfold wN
    rw [← mul_div_assoc]
    push_cast at this ⊢
    exact div_le_div_of_nonneg_right this (by positivity)

/-! ### Root along a row -/
noncomputable def xgv (T1 T2 z1 z2 x c d : ℕ) : ℕ :=
  let a := z1 * c / T1 + 1
  let b := z2 * d / T2 + 1
  let v := x * x + (a * a + b * b)
  rt3N v (newt v (newt v (x + (a + b) + 1)))
theorem xgv_ok (T1 T2 z1 z2 x c d : ℕ) : x ^ 2 + (z1 * c / T1 + 1) ^ 2 + (z2 * d / T2 + 1) ^ 2 ≤ xgv T1 T2 z1 z2 x c d ^ 2 := by
  refine le_trans (le_of_eq ?_) (rt3N_ok (newt_ok (newt_ok (Nat.succ_pos _)).2).2)
  ring
noncomputable def xgL (T1 T2 z1 z2 : ℕ) : List ℕ → List ℕ → List ℕ → List ℕ
  | [], _, _ => []
  | x :: l, c, d => xgv T1 T2 z1 z2 x (nth 0 c 0) (nth 0 d 0) :: xgL T1 T2 z1 z2 l (tl c) (tl d)
theorem xgR_eq (T1 T2 z1 z2 : ℕ) : ∀ (l c d : List ℕ) (k : List ℕ → ℕ), xgR T1 T2 z1 z2 l c d k = k (xgL T1 T2 z1 z2 l c d)
  | [], _, _, _ => rfl
  | x :: l, c, d, k => by
    have e : xgR T1 T2 z1 z2 (x :: l) c d k = xgR T1 T2 z1 z2 l (tl c) (tl d) fun r => k (xgv T1 T2 z1 z2 x (nth 0 c 0) (nth 0 d 0) :: r) := rfl
    rw [e, xgR_eq T1 T2 z1 z2 l]; rfl
theorem xgL_rl (T1 T2 z1 z2 : ℕ) : ∀ (n : ℕ) (X C E : ℕ → ℕ), xgL T1 T2 z1 z2 (rl n X) (rl n C) (rl n E) = rl n fun h => xgv T1 T2 z1 z2 (X h) (C h) (E h)
  | 0, _, _, _ => rfl
  | n + 1, X, C, E => by
    rw [rl_succ, rl_succ n C, rl_succ n E, rl_succ, ← xgL_rl T1 T2 z1 z2 n]; rfl

/-- What `xg3` proves about one family: hints and the table `S`. -/
def FamS (q : ℕ) (KT : List (List (List ℕ))) (f : FamL) (S : ℕ → ℕ → ℕ → ℕ) : Prop := gchk q f = true ∧ wchk q f = true ∧
  ∀ g e', e' + f.t = g + 104 → ∀ a b h, a + b + h ≤ q →
    (∑ x ∈ range (a + b + 1), k1N KT a b x * (famN f g).e0 ^ (a + b - x) * gN f g x) * (famN f g).v ^ h * wN f (a + b + h) ≤
      (S (min a 8) (a + b - min a 8) h : ℕ) / 2 ^ e'

theorem famS_mk {q : ℕ} {KT : List (List (List ℕ))} {f : FamL} {z c : ℕ → ℕ → ℕ} (h1 : gchk q f = true) (h2 : wchk q f = true)
    (hz : ∀ g a b, a + b ≤ q → (∑ x ∈ range (a + b + 1), k1N KT a b x * (famN f g).e0 ^ (a + b - x) * gN f g x) * 2 ^ (g + 64) ≤ z (a + b) (min a 8))
    (hc : ∀ g s h, s + h ≤ q → 2 ^ 40 * (famN f g).v ^ h * wN f (s + h) ≤ c s h) :
    FamS q KT f fun o b h => z (o + b) o * c (o + b) h / 2 ^ f.t + 1 := by
  refine ⟨h1, h2, fun g e' he a b h hs => ?_⟩
  have a1 := hz g a b (by omega)
  have a2 := hc g (a + b) h hs
  have v0 : 0 ≤ (famN f g).v := by unfold Fam.v famN; positivity
  have w0 : 0 ≤ wN f (a + b + h) := by unfold wN; positivity
  have m := mul_le_mul a1 a2 (by positivity) (by positivity)
  dsimp only
  rw [show min a 8 + (a + b - min a 8) = a + b by omega]
  have d := div_up (z (a + b) (min a 8) * c (a + b) h) (b := 2 ^ f.t) (by positivity)
  rw [div_le_iff₀ (by positivity)] at d
  push_cast at d ⊢
  rw [le_div_iff₀ (by positivity)]
  have pt : (0 : ℚ) < 2 ^ f.t := by positivity
  refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) (m.trans d)) pt
  rw [mul_assoc _ ((2 : ℚ) ^ e'), ← pow_add, he, show g + 104 = g + 64 + 40 by omega, pow_add _ (g + 64)]
  ring

theorem xg3_ok {Q q : ℕ} (hQ : q ≤ Q) (hq : q ≤ 28) {KT : List (List (List ℕ))} (hK : KTchk Q KT = true)
    (hl : lowR q 65536 (cntr q 65536 KT) = true) {f1 f2 : FamL} {V : List (List (List ℕ))} {X : ℕ → ℕ → ℕ → ℕ} (hV : Rep q V X)
    {k : List (List (List ℕ)) → ℕ} (hk : xg3 q f1 f2 (cntr q 65536 KT) V k ≠ 0) :
    ∃ V' Y S1 S2, xg3 q f1 f2 (cntr q 65536 KT) V k = k V' ∧ Rep q V' Y ∧ FamS q KT f1 S1 ∧ FamS q KT f2 S2 ∧
      ∀ c b h, X c b h ^ 2 + S1 c b h ^ 2 + S2 c b h ^ 2 ≤ Y c b h ^ 2 := by
  unfold xg3 at hk ⊢
  obtain ⟨g1, hk⟩ := cond_ne hk
  rw [cond_tr _ _ g1]
  obtain ⟨w1, hk⟩ := cond_ne hk
  rw [cond_tr _ _ w1]
  obtain ⟨z1, e1, b1⟩ := ztab_ok hQ hq hK hl hk
  rw [e1] at hk ⊢
  obtain ⟨z2, e2, b2⟩ := ztab_ok hQ hq hK hl hk
  rw [e2] at hk ⊢
  obtain ⟨c1, e3, b3⟩ := ctab_ok q f1 _
  rw [e3] at hk ⊢
  obtain ⟨c2, e4, b4⟩ := ctab_ok q f2 _
  rw [e4] at hk ⊢
  clear hk e1 e2 e3 e4
  simp only [fn_eq]
  let Y : ℕ → ℕ → ℕ → ℕ := fun c b h => xgv (2 ^ f1.t) (2 ^ f2.t) (z1 (c + b) c) (z2 (c + b) c) (X c b h) (c1 (c + b) h) (c2 (c + b) h)
  let G : ℕ → ℕ → List ℕ := fun c b => xgL (2 ^ f1.t) (2 ^ f2.t) (nth 0 (nth [] (rl (q + 1) fun s => rl (min s 8 + 1) (z1 s)) (c + b)) c)
    (nth 0 (nth [] (rl (q + 1) fun s => rl (min s 8 + 1) (z2 s)) (c + b)) c) (nth [] (nth [] V c) b)
    (nth [] (rl (q + 1) fun s => rl (q - s + 1) (c1 s)) (c + b)) (nth [] (rl (q + 1) fun s => rl (q - s + 1) (c2 s)) (c + b))
  refine ⟨rl 9 fun c => rl (q - c + 1) (G c), Y, _, _, mapF_eq _ (fun c => rl (q - c + 1) (G c)) _ (fun c _ k1 => mapF_eq _ (G c) (List.range (q - c + 1)) (fun b _ k2 => xgR_eq _ _ _ _ _ _ _ k2) k1) _, ?_,
    famS_mk (allL_ok g1 f1 (by simp)) (allL_ok w1 f1 (by simp)) b1 b3, famS_mk (allL_ok g1 f2 (by simp)) (allL_ok w1 f2 (by simp)) b2 b4,
    fun c b h => xgv_ok _ _ _ _ _ _ _⟩
  intro c hc hcq
  rw [nth_map [] _ (by omega)]
  refine rl_congr rfl fun b hb => ?_
  change xgL _ _ _ _ _ _ _ = _
  simp only [nth_map [] _ (show c + b < q + 1 by omega)]
  rw [nth_map 0 _ (by omega), nth_map 0 _ (by omega), hV c hc hcq, nth_map [] _ (by omega), ← Nat.sub_sub q c b, xgL_rl]

/-- Merge term of one family. -/
theorem fam_mrg {q : ℕ} {KT : List (List (List ℕ))} {f : FamL} {S : ℕ → ℕ → ℕ → ℕ} (hf : FamS q KT f S) (p : 0 < f.e0) {g e' : ℕ}
    (he : e' + f.t = g + 104) {a b h a' b' h' C : ℕ} (hC : a + b + h + (a' + b' + h') + C = q) :
    mrg (k1N KT) (famN f g) a b a' b' * (famN f g).v ^ (h + h') * (famN f g).u ^ C ≤
      (S (min a 8) (a + b - min a 8) h : ℕ) / 2 ^ e' * ((S (min a' 8) (a' + b' - min a' 8) h' : ℕ) / 2 ^ e') := by
  let T : Tab := fun a b h => (S (min a 8) (a + b - min a 8) h : ℕ) / 2 ^ e'
  have T0 : ∀ a b h, 0 ≤ T a b h := fun a b h => by positivity
  have := absorb (q := q) (K1 := k1N KT) (W := fun _ _ _ => 0) (X := fun _ _ _ => 0) (G := T) (fs := [famN f g])
    (by simp only [List.mem_singleton, forall_eq]; exact famN_ok q g p) (k1N_nn KT) (fun _ _ _ _ => le_rfl) (fun a b h _ => T0 a b h)
    (fun _ => T) (fun _ _ a b h _ => T0 a b h) (fun _ => gN f g) (fun _ _ x => by unfold gN; positivity)
    (by simp only [List.mem_singleton, forall_eq]; exact fun x y h => gchk_ok hf.1 g h)
    (fun _ => wN f) (fun _ _ n => by unfold wN; positivity)
    (by simp only [List.mem_singleton, forall_eq]; exact fun n h => wchk_ok hf.2.1 g h)
    (by simp only [List.mem_singleton, forall_eq]; exact hf.2.2 g e' he)
    (fun a b h _ => by simp) hC
  simpa [d0B] using this
end P512S

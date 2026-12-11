import ShrincsGolfCandidate.S2795.PairM2Prog
import ShrincsGolfCandidate.S2795.PairKSSound

/-!
# The roots in `SQ` (`KRoot.lean`)

`SQ` holds an integer `S` for each pair of products `A`, `B` of second moments. `√A + √B ≤ S` is checked without roots:
`A + B ≤ S ^ 2` and `4 A B ≤ (S ^ 2 - A - B) ^ 2`. Then `(S ^ 2 + A - B) / (2 S)` and `(S ^ 2 + B - A) / (2 S)` are rational bounds of the two roots.
-/
namespace P512D
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
open PD0 (fn fn1 fn2 fn3)
open P512L (al)
open ShrincsGolfCandidate.M167_2832.SplitLocal (get tab)

noncomputable def p7 (N i : ℕ) : ℕ := fn (Nat.pow 2 128) fun C => fn (Nat.div N (Nat.pow C (Nat.mul 3 i))) fun n =>
  Nat.add (Nat.add (Nat.mul 4 (Nat.mod n C)) (Nat.mul 2 (Nat.mod (Nat.div n C) C))) (Nat.mod (Nat.div (Nat.div n C) C) C)
/-- Second moments, summed over the seven other leaves, per owner load. -/
noncomputable def pl (s N : ℕ) : List ℕ := tab 9 fun a => p7 N (Nat.sub (cond (Nat.ble s 8) s 8) a)
noncomputable def her (A B S : ℕ) : Bool := fn (Nat.mul S S) fun Q => fn (Nat.add A B) fun T =>
  cond (Nat.ble T Q) (fn (Nat.sub Q T) fun D => Nat.ble (Nat.mul 4 (Nat.mul A B)) (Nat.mul D D)) false
/-- One cell of `SQ`: all pairs of owner loads. -/
noncomputable def crt (s j N : ℕ) (PS : List (List ℕ)) (pa pb : List ℕ) : Bool := fn (Nat.pow 2 192) fun C => al 9 fun a => al 9 fun b =>
  cond (Nat.ble a b) (cond (Nat.ble (Nat.add a b) s) (fn (Nat.mod (Nat.div N (Nat.pow C (get 0 (get [] PS a) b))) C) fun S =>
    fn (Nat.mul (get 0 pa a) (get 0 pb b)) fun A =>
      cond (Nat.beq j 0) (Nat.ble A (Nat.mul S S)) (fn (Nat.mul (get 0 pb a) (get 0 pa b)) fun B => her A B S)) true) true
/-- **The check** of the roots. -/
noncomputable def sqC (q : ℕ) (K SQ : List (List (List ℕ))) : Bool := al (Nat.succ q) fun s => fn2 (get [] K s) fun R => fn2 (get [] SQ s) fun Q =>
  fn2 (tab 9 fun a => tab 9 fun b => P512S.pos2 s a b) fun PS => al (Nat.succ s) fun x => al (Nat.sub (Nat.succ s) (Nat.mul 2 x)) fun j =>
    fn1 (pl s (get 0 (get [] R x) (Nat.add x j))) fun pa => fn1 (pl s (get 0 (get [] R (Nat.add x j)) x)) fun pb =>
      crt s j (get 0 (get [] Q x) j) PS pa pb
end P512D

namespace P512S
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
open Finset P512L P512D
open PD0
open ShrincsGolfCandidate.M167_2832.SplitLocal (get tab get_tab)

/-- Numerator of `ks7` at scale `2 ^ 40`. -/
noncomputable def PN (K : List (List (List ℕ))) (s a x y : ℕ) : ℕ := p7 (at3' K s x y) (min s 8 - min a 8)
theorem p7_eq (N i : ℕ) : p7 N i = 4 * (N / (2 ^ 128) ^ (3 * i) % 2 ^ 128) + 2 * (N / (2 ^ 128) ^ (3 * i) / 2 ^ 128 % 2 ^ 128) +
    N / (2 ^ 128) ^ (3 * i) / 2 ^ 128 / 2 ^ 128 % 2 ^ 128 := by
  have h : ∀ C n : ℕ, Nat.add (Nat.add (Nat.mul 4 (Nat.mod n C)) (Nat.mul 2 (Nat.mod (Nat.div n C) C))) (Nat.mod (Nat.div (Nat.div n C) C) C) =
      4 * (n % C) + 2 * (n / C % C) + n / C / C % C := fun _ _ => rfl
  unfold p7
  rw [fn_eq, fn_eq]
  exact h _ _
theorem ks7_PN (K : List (List (List ℕ))) (a b x y : ℕ) : ks7 (kdQ K) a b x y = (PN K (a + b) a x y : ℚ) / 2 ^ 40 := by
  unfold ks7 kdQ PN
  rw [p7_eq]
  have e : ∀ n i j : ℕ, n / (2 ^ 128) ^ (i + j) = n / (2 ^ 128) ^ i / (2 ^ 128) ^ j := fun n i j => by rw [pow_add, Nat.div_div_eq_div_mul]
  generalize at3' K (a + b) x y = n
  generalize 3 * (min (a + b) 8 - min a 8) = i
  rw [e n i 0, e n i 1, e n i 2]
  generalize n / (2 ^ 128) ^ i = t
  have e2 : t / (2 ^ 128) ^ 2 = t / 2 ^ 128 / 2 ^ 128 := by rw [Nat.div_div_eq_div_mul, pow_two]
  rw [e2, pow_zero, pow_one, Nat.div_one]
  generalize 2 ^ 128 = C
  push_cast; ring

/-- `S` is at least the sum of the roots of `A` and `B`. -/
def Her (A B S : ℕ) : Prop := A + B ≤ S * S ∧ 4 * (A * B) ≤ (S * S - (A + B)) * (S * S - (A + B))
theorem Her.symm {A B S : ℕ} (h : Her A B S) : Her B A S := by unfold Her at *; rwa [Nat.add_comm B, Nat.mul_comm B]
theorem her_ok {A B S : ℕ} (h : her A B S = true) : Her A B S := by
  unfold her at h
  rw [fn_eq, fn_eq, cond_ble] at h
  split_ifs at h with h1
  exact ⟨h1, Nat.le_of_ble_eq_true h⟩
/-- Rational bound of the first root. -/
def rt (A B S : ℚ) : ℚ := (S ^ 2 + A - B) / (2 * S)
theorem rt_ok {A B S : ℕ} (h : Her A B S) : 0 ≤ rt A B S ∧ (A : ℚ) ≤ rt A B S ^ 2 := by
  obtain ⟨h1, h2⟩ := h
  have h3 := (Nat.cast_le (α := ℚ)).mpr h1
  have h4 := (Nat.cast_le (α := ℚ)).mpr h2
  push_cast [Nat.cast_sub h1] at h3 h4
  have hA : (0 : ℚ) ≤ A := Nat.cast_nonneg _
  have hB : (0 : ℚ) ≤ B := Nat.cast_nonneg _
  have hS : (0 : ℚ) ≤ S := Nat.cast_nonneg _
  unfold rt
  rcases hS.eq_or_lt with h0 | h0
  · rw [← h0] at h3 ⊢
    have : (A : ℚ) = 0 := by linarith
    rw [this]; simp
  · refine ⟨div_nonneg (by nlinarith) (by positivity), ?_⟩
    rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith
theorem rt_add (A B S : ℚ) (hS : 0 ≤ S) : rt A B S + rt B A S ≤ S := by
  unfold rt
  rcases hS.eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · rw [← add_div, div_le_iff₀ (by positivity)]; exact le_of_eq (by ring)

/-- Literal root for two owner loads, symmetric in the hit numbers. -/
noncomputable def Sv (SQ : List (List (List ℕ))) (s a a' x u : ℕ) : ℕ := slot 192 (at3 SQ s (min x u) (max x u - min x u)) (pos2 s a a')
theorem Sv_comm (SQ : List (List (List ℕ))) (s a a' x u : ℕ) : Sv SQ s a a' x u = Sv SQ s a a' u x := by unfold Sv; rw [min_comm, max_comm]
theorem pos2_comm (s a a' : ℕ) : pos2 s a a' = pos2 s a' a := by unfold pos2; rw [min_comm, max_comm]
theorem pos2_min (s a a' : ℕ) : pos2 s (min a 8) (min a' 8) = pos2 s a a' := by unfold pos2; simp only [min_assoc, min_self]
theorem PN_min (K : List (List (List ℕ))) (s a x y : ℕ) : PN K s (min a 8) x y = PN K s a x y := by unfold PN; simp only [min_assoc, min_self]

/-- What the check says. -/
theorem sqC_spec {q : ℕ} {K SQ : List (List (List ℕ))} (h : sqC q K SQ = true) {s x u a b : ℕ} (hs : s ≤ q) (hxu : x ≤ u) (hu : x + u ≤ s)
    (hab : a + b ≤ s) : (x = u → PN K s a x u * PN K s b u x ≤ Sv SQ s a b x u * Sv SQ s a b x u) ∧
      (x ≠ u → Her (PN K s a x u * PN K s b u x) (PN K s a u x * PN K s b x u) (Sv SQ s a b x u)) := by
  have key : ∀ a b : ℕ, a ≤ b → b < 9 → a + b ≤ s → (x = u → PN K s a x u * PN K s b u x ≤ Sv SQ s a b x u * Sv SQ s a b x u) ∧
      (x ≠ u → Her (PN K s a x u * PN K s b u x) (PN K s a u x * PN K s b x u) (Sv SQ s a b x u)) := fun a b h1 h2 h3 => by
    unfold sqC at h
    have h4 := al_iff h s (Nat.lt_succ_of_le hs)
    rw [fn2_eq, fn2_eq, fn2_eq] at h4
    have h5 := al_iff (al_iff h4 x (by omega)) (u - x) (by simp only [Nat.sub_eq, Nat.mul_eq]; omega)
    rw [fn1_eq, fn1_eq, show Nat.add x (u - x) = u from Nat.add_sub_cancel' hxu] at h5
    unfold crt at h5
    rw [fn_eq] at h5
    have h6 := al_iff (al_iff h5 a (by omega)) b h2
    rw [cond_ble, if_pos h1, cond_ble, if_pos (show Nat.add a b ≤ s from h3), fn_eq, fn_eq, cond_beq, fn_eq, get_tab _ _ (by omega : a < 9), get_tab _ _ h2] at h6
    have pp : ∀ c < 9, ∀ y z, get 0 (pl s (get 0 (get [] (get [] K s) y) z)) c = PN K s c y z := fun c hc y z => by
      unfold pl PN
      rw [get_tab _ _ hc, cond_ble, ← Nat.min_def, Nat.sub_eq, min_eq_left (by omega : c ≤ 8)]; rfl
    rw [pp a (by omega), pp b h2, pp a (by omega), pp b h2] at h6
    have sv : Nat.mod (Nat.div (get 0 (get [] (get [] SQ s) x) (u - x)) (Nat.pow (Nat.pow 2 192) (pos2 s a b))) (Nat.pow 2 192) = Sv SQ s a b x u := by
      unfold Sv; rw [min_eq_left hxu, max_eq_right hxu]; rfl
    rw [sv] at h6
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [if_pos (by omega)] at h6; exact Nat.le_of_ble_eq_true h6
    · rw [if_neg (by omega)] at h6; exact her_ok h6
  have k2 := key (min a 8) (min b 8)
  have k3 := key (min b 8) (min a 8)
  simp only [PN_min, Sv, pos2_min] at k2 k3
  rcases le_total (min a 8) (min b 8) with h' | h'
  · exact k2 h' (by omega) (by omega)
  · obtain ⟨h1, h2⟩ := k3 h' (by omega) (by omega)
    rw [pos2_comm s b a] at h1 h2
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have := h1 e; subst e; rw [Nat.mul_comm (PN K s a x x)]; exact this
    · have := (h2 e).symm
      rw [Nat.mul_comm (PN K s a x u), Nat.mul_comm (PN K s a u x)]; exact this

/-- **The literal `SQ` bounds the roots of the second moments in `K`.** -/
theorem sq_ok {q : ℕ} {K SQ : List (List (List ℕ))} (h : sqC q K SQ = true) : SQOK q (kdQ K) SQ := by
  have sp : ∀ a a' c x u, a + a' + c ≤ q → x + u ≤ a + a' + c → x ≠ u →
      Her (PN K (a + a' + c) a x u * PN K (a + a' + c) a' u x) (PN K (a + a' + c) a u x * PN K (a + a' + c) a' x u) (Sv SQ (a + a' + c) a a' x u) :=
    fun a a' c x u hs hx hn => by
      rcases le_total x u with hl | hl
      · exact (sqC_spec h hs hl hx (by omega)).2 hn
      · rw [Sv_comm]; exact ((sqC_spec h hs hl (by omega) (by omega)).2 hn.symm).symm
  refine ⟨fun a a' c x u => (if x = u then (Sv SQ (a + a' + c) a a' x u : ℚ) else
    rt ((PN K (a + a' + c) a x u * PN K (a + a' + c) a' u x : ℕ) : ℚ) ((PN K (a + a' + c) a u x * PN K (a + a' + c) a' x u : ℕ) : ℚ)
      (Sv SQ (a + a' + c) a a' x u)) / 2 ^ 40, fun a a' c x u hs hx => ?_, fun a a' c x u hs hxu hx => ?_⟩
  · rw [ks7_PN, ks7_PN, ← Nat.add_assoc a a' c, show a' + (a + c) = a + a' + c by ring, div_mul_div_comm, div_pow, ← pow_two ((2 : ℚ) ^ 40)]
    have main : 0 ≤ (if x = u then (Sv SQ (a + a' + c) a a' x u : ℚ) else
        rt ((PN K (a + a' + c) a x u * PN K (a + a' + c) a' u x : ℕ) : ℚ) ((PN K (a + a' + c) a u x * PN K (a + a' + c) a' x u : ℕ) : ℚ)
          (Sv SQ (a + a' + c) a a' x u)) ∧ ((PN K (a + a' + c) a x u * PN K (a + a' + c) a' u x : ℕ) : ℚ) ≤ (if x = u then (Sv SQ (a + a' + c) a a' x u : ℚ) else
        rt ((PN K (a + a' + c) a x u * PN K (a + a' + c) a' u x : ℕ) : ℚ) ((PN K (a + a' + c) a u x * PN K (a + a' + c) a' x u : ℕ) : ℚ)
          (Sv SQ (a + a' + c) a a' x u)) ^ 2 := by
      by_cases e : x = u
      · rw [if_pos e]
        refine ⟨Nat.cast_nonneg _, ?_⟩
        have := (sqC_spec h hs e.le hx (by omega : a + a' ≤ a + a' + c)).1 e
        rw [pow_two]; exact_mod_cast this
      · rw [if_neg e]; exact rt_ok (sp a a' c x u hs hx e)
    exact ⟨div_nonneg main.1 (by positivity), div_le_div_of_nonneg_right (by rw [← Nat.cast_mul]; exact main.2) (by positivity)⟩
  · have e0 : slot 192 (at3 SQ (a + a' + c) x (u - x)) (pos2 (a + a' + c) a a') = Sv SQ (a + a' + c) a a' x u := by
      unfold Sv; rw [min_eq_left hxu, max_eq_right hxu]
    rw [e0]
    beta_reduce
    rcases hxu.eq_or_lt with e | e
    · rw [if_pos e, if_neg (by omega), add_zero]
    · rw [if_neg e.ne, if_pos e, if_neg e.ne', ← add_div, Sv_comm SQ (a + a' + c) a a' u x]
      exact div_le_div_of_nonneg_right (rt_add _ _ _ (Nat.cast_nonneg _)) (by positivity)
end P512S

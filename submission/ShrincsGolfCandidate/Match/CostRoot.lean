-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.CostLevel

/-! The root pair, powers of the rate, and tables for whole trees. -/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match.Cost

open Shp Pair

/-! ### Powers, rounded up or down -/

def dn (a b : ℕ) : ℕ := Nat.div (Nat.mul a b) S
noncomputable def pwL (x f : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => S)
    (fun _ ih n => fn (ih (Nat.div n 2)) fun r => cond (Nat.beq (Nat.mod n 2) 1) (dn (dn r r) x) (dn r r)) f

lemma dn_le {x y : ℝ} {a b : ℕ} (hx : 0 ≤ x) (ha : a ≤ x * S) (hb : b ≤ y * S) : (dn a b : ℝ) ≤ x * y * S := by
  have s := S_pos
  have h1 : (S : ℝ) * (dn a b : ℕ) ≤ a * b := by exact_mod_cast Nat.mul_div_le (a * b) S
  have h2 : (a * b : ℝ) ≤ x * S * (y * S) := mul_le_mul ha hb (Nat.cast_nonneg _) (by positivity)
  have : (S : ℝ) * (dn a b : ℕ) ≤ S * (x * y * S) := by nlinarith
  exact le_of_mul_le_mul_left this s

lemma half (n f : ℕ) (h : n < 2 ^ (f + 1)) : n / 2 < 2 ^ f ∧ (n % 2 = 1 ∧ n = n / 2 + n / 2 + 1 ∨ ¬ n % 2 = 1 ∧ n = n / 2 + n / 2) := by
  rw [pow_succ] at h; omega

lemma beq_one (n : ℕ) : (n % 2 = 1 → Nat.beq (n % 2) 1 = true) ∧ (¬ n % 2 = 1 → Nat.beq (n % 2) 1 = false) :=
  ⟨fun h => by rw [h]; rfl, fun h => Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')⟩

lemma pwU_ge {X : ℝ} {x : ℕ} (h0 : 0 ≤ X) (hx : X * S ≤ x) : ∀ f n, n < 2 ^ f → X ^ n * S ≤ pwU x f n
  | 0, n, h => by
    obtain rfl : n = 0 := by simpa using h
    simp [pwU]
  | f + 1, n, h => by
    obtain ⟨h1, h2⟩ := half n f h
    have ih := pwU_ge h0 hx f (n / 2) h1
    have e : pwU x (f + 1) n = cond (Nat.beq (n % 2) 1) (up (up (pwU x f (n / 2)) (pwU x f (n / 2))) x) (up (pwU x f (n / 2)) (pwU x f (n / 2))) := rfl
    have u2 := up_ge (by positivity) (by positivity) ih ih
    rcases h2 with ⟨a, b⟩ | ⟨a, b⟩
    · rw [e, (beq_one n).1 a, cond_true]
      conv_lhs => rw [b, pow_succ, pow_add]
      exact up_ge (by positivity) h0 u2 hx
    · rw [e, (beq_one n).2 a, cond_false]
      conv_lhs => rw [b, pow_add]
      exact u2

lemma pwL_le {X : ℝ} {x : ℕ} (h0 : 0 ≤ X) (hx : x ≤ X * S) : ∀ f n, n < 2 ^ f → (pwL x f n : ℝ) ≤ X ^ n * S
  | 0, n, h => by
    obtain rfl : n = 0 := by simpa using h
    simp [pwL]
  | f + 1, n, h => by
    obtain ⟨h1, h2⟩ := half n f h
    have ih := pwL_le h0 hx f (n / 2) h1
    have e : pwL x (f + 1) n = cond (Nat.beq (n % 2) 1) (dn (dn (pwL x f (n / 2)) (pwL x f (n / 2))) x) (dn (pwL x f (n / 2)) (pwL x f (n / 2))) := rfl
    have u2 := dn_le (by positivity) ih ih
    rcases h2 with ⟨a, b⟩ | ⟨a, b⟩
    · rw [e, (beq_one n).1 a, cond_true]
      conv_rhs => rw [b, pow_succ, pow_add]
      exact dn_le (by positivity) u2 hx
    · rw [e, (beq_one n).2 a, cond_false]
      conv_rhs => rw [b, pow_add]
      exact u2

/-- The rate `2 ^ (16 / Q)` lies between `a / S` and `b / S`. -/
lemma rate {z : ℝ} {Q a b : ℕ} (z0 : 0 ≤ z) (hQ : Q < 2 ^ 22) (hQ0 : Q ≠ 0) (hz : z ^ Q = 2 ^ 16)
    (hb : Nat.ble (2 ^ 16 * S) (pwL b 22 Q) = true) (ha : Nat.ble (pwU a 22 Q) (2 ^ 16 * S) = true) :
    z * S ≤ b ∧ a ≤ z * S := by
  have s := S_pos
  have hb : ((2 ^ 16 * S : ℕ) : ℝ) ≤ pwL b 22 Q := by exact_mod_cast Nat.le_of_ble_eq_true hb
  have ha : (pwU a 22 Q : ℝ) ≤ ((2 ^ 16 * S : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true ha
  push_cast at ha hb
  have hz : z ^ Q = 65536 := by rw [hz]; norm_num
  constructor
  · have h := hb.trans (pwL_le (X := b / S) (by positivity) (by rw [div_mul_cancel₀ _ s.ne']) 22 Q hQ)
    have h := le_of_mul_le_mul_right h s
    rw [← hz] at h
    have := (pow_le_pow_iff_left₀ z0 (by positivity) hQ0).1 h
    rwa [le_div_iff₀ s] at this
  · have h := (pwU_ge (X := a / S) (by positivity) (by rw [div_mul_cancel₀ _ s.ne']) 22 Q hQ).trans ha
    have h := le_of_mul_le_mul_right h s
    rw [← hz] at h
    have := (pow_le_pow_iff_left₀ (by positivity) z0 hQ0).1 h
    rwa [div_le_iff₀ s] at this

/-! ### Root -/

/-- Chance of no pair after `s` entries. -/
noncomputable def ur (c s : ℕ) : ℕ := fn ((s + 1) / 2) fun n => fn (s / 2) fun m => cond (Nat.ble n (Nat.min c 8191))
  (Nat.succ (Nat.div (pwU (S - S * ((2 * c * m - m * m) * (c - n)) / (2 * c * c * c)) 13 n) W)) W

lemma Kadd (s : ℕ) : Ky Nat.add s = s := by
  change (s + 1) / 2 + s / 2 = s; omega

lemma bonf (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∀ m : ℕ, (1 - x) ^ m ≤ 1 - m * x + m ^ 2 * x ^ 2 / 2
  | 0 => by simp
  | m + 1 => by
    have ih := bonf x h0 h1 m
    have h2 : (1 - x) ^ (m + 1) ≤ (1 - m * x + m ^ 2 * x ^ 2 / 2) * (1 - x) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by linarith)
    refine h2.trans ?_
    push_cast
    have : 0 ≤ (m : ℝ) ^ 2 * x ^ 3 := by positivity
    nlinarith [sq_nonneg x]

noncomputable def rt (z b C : ℕ) (A B : List ℕ) (R : ℕ) : Bool :=
  Nat.blt C A.length && Nat.blt C B.length && Nat.blt 0 C &&
    (fun G => Nat.ble (run (ur (2 ^ b)) (lastG G 0) (thin 400 G 2 2) W 0) (R * W)) (grid Nat.add z C A B)

/-- Growing table that starts at 1. -/
def Tb (A : List ℕ) : Prop := Mon A ∧ A.getD 0 0 = S

/-! ### Whole trees -/

/-- Rule `(b, i, j, C, m, k)`: children of kinds `i`, `j` with lists of at most `C`, matched in `b` buckets, give a
node of kind `k`, for lists of at most `m`. -/
abbrev Rl := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Kind of a node. -/
def kind (L : List Rl) : Shp → Option ℕ
  | tip r => if r ≤ 512 then some 0 else none
  | join b n l r => match kind L l, kind L r with
    | some i, some j => (L.find? fun e => e.1 == b && e.2.1 == i && e.2.2.1 == j && Nat.ble l.cap e.2.2.2.1 && Nat.ble n e.2.2.2.2.1 && l.cap == r.cap).map
        fun e => e.2.2.2.2.2
    | _, _ => none

lemma t0_get (j : ℕ) (hj : j ≤ 512) : t0.getD j 0 = S := by
  rw [t0, List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
lemma t0_tb : Tb t0 := ⟨fun i hi => by
  have : t0.length = 513 := List.length_replicate
  rw [t0_get i (by omega), t0_get (i + 1) (by omega)], t0_get 0 (by omega)⟩

section
variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] {π : V → N} {res : ∀ b, N → Fin (bins b)}

/-- A rule is right for the tables `F`. -/
def Ok (z : ℝ) (F : ℕ → List ℕ) (e : Rl) : Prop := (e.2.2.2.1 < (F e.2.1).length ∧ e.2.2.2.1 < (F e.2.2.1).length) ∧ e.2.2.2.2.1 < (F e.2.2.2.2.2).length ∧
  ∀ T < (F e.2.2.2.2.2).length, rhsM (2 * e.2.2.2.1) e.1 (cost z (F e.2.1) (F e.2.2.1)) T ≤ ((F e.2.2.2.2.2).getD T 0 : ℝ) / S

end

end ShrincsGolfCandidate.Match.Cost

-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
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

lemma urM_ok (b s : ℕ) : prM b 1 s ≤ (ur (bins b) (Ky Nat.add s) : ℕ) / W := by
  rw [Kadd]
  have w := W_pos
  have S0 := S_pos
  set n := (s + 1) / 2 with hn
  set m := s / 2 with hm
  set c := bins b with hc
  have e : ur c s = cond (Nat.ble n (min c 8191)) (pwU (S - S * ((2 * c * m - m * m) * (c - n)) / (2 * c * c * c)) 13 n / W + 1) W := rfl
  rw [e]
  cases h : Nat.ble n (min c 8191)
  · rw [cond_false, div_self w.ne']; exact prM_le _ _ _
  · have h := Nat.le_of_ble_eq_true h
    have hnc : n ≤ c := h.trans (min_le_left _ _)
    have hn13 : n < 2 ^ 13 := lt_of_le_of_lt (h.trans (min_le_right _ _)) (by norm_num)
    have hmn : m ≤ n := by omega
    have c0 : 0 < c := bins_pos b
    have c0' : (0 : ℝ) < c := by exact_mod_cast c0
    have mc : (m : ℝ) ≤ c := by exact_mod_cast hmn.trans hnc
    have nc : (n : ℝ) ≤ c := by exact_mod_cast hnc
    set t : ℝ := 1 - m / c + m ^ 2 / (2 * c ^ 2) with ht
    have t1 : (1 - 1 / (Fintype.card (Fin (bins b)) : ℝ)) ^ m ≤ t := by
      have := bonf (1 / c) (by positivity) (by rw [div_le_one c0']; exact_mod_cast c0) m
      simp only [Fintype.card_fin]
      refine this.trans (le_of_eq ?_)
      rw [ht]; field_simp
    have ht1 : t ≤ 1 := by
      have : (m : ℝ) ^ 2 / (2 * c ^ 2) ≤ m / c := by
        rw [div_le_div_iff₀ (by positivity) c0']
        have : (m : ℝ) * (m * c) ≤ m * (c * c * 2) := mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
        nlinarith
      rw [ht]; linarith
    have key := pT_one_le (R := Fin (bins b)) n m (by simpa using hnc) t ht1 t1
    simp only [Fintype.card_fin] at key
    set y : ℝ := t + (1 - t) * (n / ((bins b : ℕ) : ℝ)) with hy
    have tp : 0 ≤ t := le_trans (by
      simp only [Fintype.card_fin]
      have : 1 / ((bins b : ℕ) : ℝ) ≤ 1 := by rw [div_le_one c0']; exact_mod_cast c0
      exact pow_nonneg (by linarith) _) t1
    have y0 : 0 ≤ y := add_nonneg tp (mul_nonneg (by linarith) (by positivity))
    set d := S * ((2 * c * m - m * m) * (c - n)) / (2 * c * c * c) with hd
    have m2 : m * m ≤ 2 * c * m := Nat.mul_le_mul_right m (by omega)
    have dle : (d : ℝ) ≤ S * (1 - y) := by
      have h1 : (d : ℝ) ≤ ((S * ((2 * c * m - m * m) * (c - n)) : ℕ) : ℝ) / ((2 * c * c * c : ℕ) : ℝ) := Nat.cast_div_le
      refine h1.trans (le_of_eq ?_)
      push_cast [Nat.cast_sub m2, Nat.cast_sub hnc]
      rw [hy, ht, show ((bins b : ℕ) : ℝ) = c from rfl]
      field_simp
      ring
    have hyS : y * S ≤ ((S - d : ℕ) : ℝ) := by
      have : (S : ℝ) ≤ ((S - d : ℕ) : ℝ) + d := by exact_mod_cast (le_tsub_add : S ≤ S - d + d)
      linarith
    have hp := pwU_ge y0 hyS 13 n hn13
    set R := pwU (S - d) 13 n
    have h3 : R < W * (R / W + 1) := Nat.lt_mul_div_succ _ (by decide)
    have h3' : (R : ℝ) ≤ W * ((R / W + 1 : ℕ) : ℝ) := by exact_mod_cast h3.le
    have SW : (S : ℝ) = W * W := by norm_num [S, W]
    refine key.trans ?_
    rw [cond_true, le_div_iff₀ w]
    have : y ^ n * W * W ≤ ((R / W + 1 : ℕ) : ℝ) * W := by
      rw [mul_assoc, ← SW]; linarith
    exact le_of_mul_le_mul_right this w

lemma ur_ok (b s : ℕ) : pr2 b 1 s ≤ (ur (2 ^ b) (Ky Nat.add s) : ℕ) / W := by
  simpa only [prM_pow, show bins (2^b) = 2^b from if_neg (by positivity)] using urM_ok (2^b) s

/-- The whole search: tables `A`, `B` of the two nodes below the root, lists of at most `C`, bound `R`. -/
noncomputable def rtM (z b C : ℕ) (A B : List ℕ) (R : ℕ) : Bool :=
  Nat.blt C A.length && Nat.blt C B.length && Nat.blt 0 C &&
    (fun G => Nat.ble (run (ur (bins b)) (lastG G 0) (thin 400 G 2 2) W 0) (R * W)) (grid Nat.add z C A B)

noncomputable def rt (z b C : ℕ) (A B : List ℕ) (R : ℕ) : Bool :=
  Nat.blt C A.length && Nat.blt C B.length && Nat.blt 0 C &&
    (fun G => Nat.ble (run (ur (2 ^ b)) (lastG G 0) (thin 400 G 2 2) W 0) (R * W)) (grid Nat.add z C A B)

/-- Growing table that starts at 1. -/
def Tb (A : List ℕ) : Prop := Mon A ∧ A.getD 0 0 = S

lemma rtM_ok {z : ℝ} {zn b C R : ℕ} {A B : List ℕ} (hz : 1 ≤ z) (hzn : z * S ≤ zn) (hA : Tb A) (hB : Tb B)
    (h : rtM zn b C A B R = true) : (C < A.length ∧ C < B.length) ∧ rhsM (2 * C) b (cost z A B) 1 ≤ R / S := by
  simp only [rtM, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1 := Nat.le_of_ble_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  have h3 := Nat.le_of_ble_eq_true h3
  have w := W_pos
  have K1 : ∀ s, 2 ≤ s → Ky Nat.add s < Ky Nat.add (s + 1) := fun s _ => by rw [Kadd, Kadd]; omega
  have hg := grid_ok Nat.add (by linarith) hzn h3 h1 h2
  refine ⟨⟨h1, h2⟩, rhsM_of_inv (R := _) ?_ (Nat.le_of_ble_eq_true h4)⟩
  exact run_ok (cost_mono hz hA.1 hB.1 h1 h2) (prM_anti b 1) (fun s _ => urM_ok b s) (lastG_ok 0 hg (Or.inr (by omega)))
    (fun s t h => by rw [Kadd, Kadd] at h; exact h.le) _ 0 0 W 0 (thin_ok K1 400 2 le_rfl (by rw [Kadd]; omega) hg)
    (by rw [Kadd]) (Nat.zero_le _) (by rw [div_self w.ne']; exact prM_le _ _ _)

lemma rt_ok {z : ℝ} {zn b C R : ℕ} {A B : List ℕ} (hz : 1 ≤ z) (hzn : z * S ≤ zn) (hA : Tb A) (hB : Tb B)
    (h : rt zn b C A B R = true) : (C < A.length ∧ C < B.length) ∧ rhs (2 * C) b (cost z A B) 1 ≤ R / S := by
  have he : bins (2^b) = 2^b := if_neg (by positivity)
  have hm : rtM zn (2^b) C A B R = true := by simpa only [rtM, rt, he] using h
  simpa only [rhsM, prM_pow, rhs] using rtM_ok hz hzn hA hB hm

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

theorem kind_ok [Nonempty V] {z : ℝ} (hz : 1 ≤ z) (F : ℕ → List ℕ) (F0 : F 0 = t0) (hF : ∀ k, Mon (F k)) (L : List Rl)
    (hL : ∀ e ∈ L, Ok z F e) : ∀ (s : Shp) (k : ℕ), BalAt π res s → kind L s = some k → Bd π res z s (F k)
  | tip r, k, _, h => by
    rw [kind] at h
    split_ifs at h with hr
    obtain rfl : 0 = k := by simpa using h
    intro j hj
    rw [Mo_tip, F0, t0_get j (le_trans hj hr), div_self S_pos.ne']
  | join b n l r, k, hb, h => by
    unfold kind at h
    split at h
    · rename_i i j h1 h2
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
      have m := List.mem_of_find?_eq_some he
      have p := List.find?_some he
      simp only [Bool.and_eq_true, beq_iff_eq] at p
      obtain ⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩ := p
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hL e m
      have b1 := kind_ok hz F F0 hF L hL l i hb.2.1 h1
      have b2 := kind_ok hz F F0 hF L hL r j hb.2.2 h2
      rw [← p2] at b1
      rw [← p3] at b2
      intro T hT
      refine (join_rhs hz (hF _) (hF _) a1 a2 b n T l r hb.1 p6 (Nat.le_of_ble_eq_true p4) b1 b2).trans ?_
      rw [← p1]
      exact a4 T (lt_of_le_of_lt (hT.trans (Nat.le_of_ble_eq_true p5)) a3)
    · simp at h

/-- Moment of a whole search. -/
theorem root_ok [Nonempty V] {z : ℝ} (hz : 1 ≤ z) {zn : ℕ} (hzn : z * S ≤ zn) (F : ℕ → List ℕ) (F0 : F 0 = t0) (hF : ∀ k, Tb (F k) ∨ F k = []) (L : List Rl)
    (hL : ∀ e ∈ L, Ok z F e) {b n C R i j : ℕ} {l r : Shp} (hb : BalAt π res (join b n l r)) (hl : kind L l = some i) (hr : kind L r = some j)
    (hc : l.cap = r.cap) (hC : l.cap ≤ C) (h : rtM zn b C (F i) (F j) R = true) : Mo π res z (join b n l r) 1 ≤ R / S := by
  have hM : ∀ k, Mon (F k) := fun k => by
    rcases hF k with h | h
    · exact h.1
    · rw [h]; intro i hi; simp at hi
  have ne : ∀ k, C < (F k).length → Tb (F k) := fun k hk => by
    rcases hF k with h | h
    · exact h
    · rw [h] at hk; simp at hk
  have h' := h
  simp only [rtM, Bool.and_eq_true] at h'
  obtain ⟨⟨a1, a2⟩, a3⟩ := rtM_ok hz hzn (ne i (Nat.le_of_ble_eq_true h'.1.1.1)) (ne j (Nat.le_of_ble_eq_true h'.1.1.2)) h
  exact (join_rhs hz (hM i) (hM j) a1 a2 b n 1 l r hb.1 hc hC (kind_ok hz F F0 hM L hL l i hb.2.1 hl) (kind_ok hz F F0 hM L hL r j hb.2.2 hr)).trans a3

end

end ShrincsGolfCandidate.Match.Cost

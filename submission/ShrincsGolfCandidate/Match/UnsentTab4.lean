import ShrincsGolfCandidate.Match.UnsentTab4Levels1
import ShrincsGolfCandidate.Match.UnsentTab4Levels2
import ShrincsGolfCandidate.Match.UnsentTab4Levels3
import ShrincsGolfCandidate.Match.UnsentTab4Levels4
import ShrincsGolfCandidate.Match.UnsentTab4Levels5

/-! # Search costs of 2,762: second half, rules and roots (`UnsentTab4.lean`)

Generated from the trees in `Next62Num.lean`. `v k` bounds the moment of the lazy phase below a node of kind `k`, at the signing rate;
`vk k` at the keygen rate. `kind`, `kind_ok`, `root_ok` as in
`CostRoot.lean`, with nonce ranges up to 45 instead of 40. `J l`: the joint search of tree `l`, list calls and message calls; `Y l` its calls beyond one per node. -/

set_option maxRecDepth 1000000

namespace Next62.Cost
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
open Shp



/-- Kind of a node. -/
def kind (L : List Rl) : Shp → Option ℕ
  | tip r => if r ≤ 45 then some 0 else none
  | join b n l r => match kind L l, kind L r with
    | some i, some j => (L.find? fun e => e.1 == b && e.2.1 == i && e.2.2.1 == j && Nat.ble l.cap e.2.2.2.1 && Nat.ble n e.2.2.2.2.1 && l.cap == r.cap).map
        fun e => e.2.2.2.2.2
    | _, _ => none

lemma t0_get (j : ℕ) (hj : j ≤ 45) : t0.getD j 0 = S := by
  rw [t0, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
lemma t0_tb : Tb t0 := ⟨fun i hi => by
  have : t0.length = 46 := List.length_replicate
  rw [t0_get i (by omega), t0_get (i + 1) (by omega)], t0_get 0 (by omega)⟩

section
variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)}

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
    (hc : l.cap = r.cap) (hC : l.cap ≤ C) (h : rt zn b C (F i) (F j) R = true) : Mo π res z (join b n l r) 1 ≤ R / S := by
  have hM : ∀ k, Mon (F k) := fun k => by
    rcases hF k with h | h
    · exact h.1
    · rw [h]; intro i hi; simp at hi
  have ne : ∀ k, C < (F k).length → Tb (F k) := fun k hk => by
    rcases hF k with h | h
    · exact h
    · rw [h] at hk; simp at hk
  have h' := h
  simp only [rt, Bool.and_eq_true] at h'
  obtain ⟨⟨a1, a2⟩, a3⟩ := rt_ok hz hzn (ne i (Nat.le_of_ble_eq_true h'.1.1.1)) (ne j (Nat.le_of_ble_eq_true h'.1.1.2)) h
  exact (join_rhs hz (hM i) (hM j) a1 a2 b n 1 l r hb.1 hc hC (kind_ok hz F F0 hM L hL l i hb.2.1 hl) (kind_ok hz F F0 hM L hL r j hb.2.2 hr)).trans a3

end

/-- Table of a kind. -/
def F : ℕ → List ℕ
  | 0 => t0
  | 1 => full 200 v1
  | 2 => full 200 v2
  | 3 => full 200 v3
  | 4 => full 200 v4
  | 5 => full 200 v5
  | 6 => full 200 v6
  | 7 => full 200 v7
  | 8 => full 200 v8
  | 9 => full 200 v9
  | 10 => full 200 v10
  | 11 => full 200 v11
  | 12 => full 200 v12
  | 13 => full 200 v13
  | 14 => full 200 v14
  | 15 => full 200 v15
  | 16 => full 200 v16
  | 17 => full 200 v17
  | 18 => full 200 v18
  | 19 => full 200 v19
  | 20 => full 200 v20
  | 21 => full 200 v21
  | 22 => full 200 v22
  | 23 => full 200 v23
  | 24 => full 200 v24
  | 25 => full 200 v25
  | 26 => full 200 v26
  | 27 => full 200 v27
  | 28 => full 200 v28
  | 29 => full 200 v29
  | 30 => full 200 v30
  | 31 => full 200 v31
  | 32 => full 200 v32
  | 33 => full 200 v33
  | 34 => full 200 v34
  | 35 => full 200 v35
  | 36 => full 200 v36
  | 37 => full 200 v37
  | 38 => full 200 v38
  | 39 => full 200 v39
  | 40 => full 200 v40
  | 41 => full 200 v41
  | 42 => full 200 v42
  | 43 => full 200 v43
  | 44 => full 200 v44
  | _ => []

def L : List Rl := [(0, 0, 0, 39, 360, 1), (4, 1, 1, 360, 1903, 2), (5, 2, 2, 145, 220, 3), (6, 3, 3, 220, 317, 4), (6, 4, 4, 317, 800, 5), (8, 5, 5, 800, 1649, 6), (8, 6, 6, 1649, 8113, 7), (4, 2, 2, 360, 1903, 8), (4, 8, 8, 107, 173, 9), (5, 9, 9, 173, 327, 10), (6, 10, 10, 327, 818, 11), (8, 11, 11, 818, 1676, 12), (8, 12, 12, 1676, 8233, 13), (5, 8, 8, 173, 327, 14), (6, 14, 14, 327, 818, 15), (8, 11, 15, 818, 1676, 16), (8, 12, 16, 1676, 8233, 17), (6, 8, 8, 235, 332, 18), (6, 18, 18, 332, 809, 19), (8, 19, 19, 809, 1591, 20), (8, 20, 20, 1591, 7226, 21), (3, 2, 2, 144, 188, 22), (4, 22, 22, 188, 276, 23), (5, 23, 23, 276, 493, 24), (6, 24, 24, 493, 1296, 25), (7, 25, 25, 1296, 7183, 26), (3, 1, 1, 144, 188, 27), (4, 27, 27, 188, 276, 28), (5, 28, 28, 276, 493, 29), (6, 24, 29, 493, 1296, 30), (6, 29, 29, 493, 1296, 31), (7, 30, 31, 1296, 7183, 32), (0, 0, 0, 40, 115, 40), (0, 0, 0, 40, 231, 36), (0, 0, 0, 40, 1487, 33), (10, 33, 33, 1487, 1540, 34), (8, 34, 34, 1540, 6909, 35), (4, 36, 36, 231, 1487, 37), (10, 37, 37, 1487, 1540, 38), (8, 38, 38, 1540, 6909, 39), (4, 40, 40, 115, 231, 41), (4, 41, 41, 231, 1487, 42), (10, 42, 42, 1487, 1540, 43), (8, 43, 43, 1540, 6909, 44)]

section
variable {z : ℝ} (hz : 1 ≤ z) (hzn : z * S ≤ (18446798701602677395 : ℕ))
include hz hzn

lemma q1 : Tb (F 1) ∧ Ok z F (0, 0, 0, 39, 360, 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn t0_tb.1 t0_tb.1 t0_tb.2 t0_tb.2 c1
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q2 : Tb (F 2) ∧ Ok z F (4, 1, 1, 360, 1903, 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q1 hz hzn).1.1 (q1 hz hzn).1.1 (q1 hz hzn).1.2 (q1 hz hzn).1.2 c2
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q3 : Tb (F 3) ∧ Ok z F (5, 2, 2, 145, 220, 3) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q2 hz hzn).1.1 (q2 hz hzn).1.1 (q2 hz hzn).1.2 (q2 hz hzn).1.2 c3
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q4 : Tb (F 4) ∧ Ok z F (6, 3, 3, 220, 317, 4) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q3 hz hzn).1.1 (q3 hz hzn).1.1 (q3 hz hzn).1.2 (q3 hz hzn).1.2 c4
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q5 : Tb (F 5) ∧ Ok z F (6, 4, 4, 317, 800, 5) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q4 hz hzn).1.1 (q4 hz hzn).1.1 (q4 hz hzn).1.2 (q4 hz hzn).1.2 c5
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q6 : Tb (F 6) ∧ Ok z F (8, 5, 5, 800, 1649, 6) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q5 hz hzn).1.1 (q5 hz hzn).1.1 (q5 hz hzn).1.2 (q5 hz hzn).1.2 c6
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q7 : Tb (F 7) ∧ Ok z F (8, 6, 6, 1649, 8113, 7) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q6 hz hzn).1.1 (q6 hz hzn).1.1 (q6 hz hzn).1.2 (q6 hz hzn).1.2 c7
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q8 : Tb (F 8) ∧ Ok z F (4, 2, 2, 360, 1903, 8) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q2 hz hzn).1.1 (q2 hz hzn).1.1 (q2 hz hzn).1.2 (q2 hz hzn).1.2 c8
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q9 : Tb (F 9) ∧ Ok z F (4, 8, 8, 107, 173, 9) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q8 hz hzn).1.1 (q8 hz hzn).1.1 (q8 hz hzn).1.2 (q8 hz hzn).1.2 c9
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q10 : Tb (F 10) ∧ Ok z F (5, 9, 9, 173, 327, 10) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q9 hz hzn).1.1 (q9 hz hzn).1.1 (q9 hz hzn).1.2 (q9 hz hzn).1.2 c10
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q11 : Tb (F 11) ∧ Ok z F (6, 10, 10, 327, 818, 11) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q10 hz hzn).1.1 (q10 hz hzn).1.1 (q10 hz hzn).1.2 (q10 hz hzn).1.2 c11
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q12 : Tb (F 12) ∧ Ok z F (8, 11, 11, 818, 1676, 12) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q11 hz hzn).1.1 (q11 hz hzn).1.1 (q11 hz hzn).1.2 (q11 hz hzn).1.2 c12
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q13 : Tb (F 13) ∧ Ok z F (8, 12, 12, 1676, 8233, 13) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q12 hz hzn).1.1 (q12 hz hzn).1.1 (q12 hz hzn).1.2 (q12 hz hzn).1.2 c13
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q14 : Tb (F 14) ∧ Ok z F (5, 8, 8, 173, 327, 14) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q8 hz hzn).1.1 (q8 hz hzn).1.1 (q8 hz hzn).1.2 (q8 hz hzn).1.2 c14
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q15 : Tb (F 15) ∧ Ok z F (6, 14, 14, 327, 818, 15) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q14 hz hzn).1.1 (q14 hz hzn).1.1 (q14 hz hzn).1.2 (q14 hz hzn).1.2 c15
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q16 : Tb (F 16) ∧ Ok z F (8, 11, 15, 818, 1676, 16) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q11 hz hzn).1.1 (q15 hz hzn).1.1 (q11 hz hzn).1.2 (q15 hz hzn).1.2 c16
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q17 : Tb (F 17) ∧ Ok z F (8, 12, 16, 1676, 8233, 17) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q12 hz hzn).1.1 (q16 hz hzn).1.1 (q12 hz hzn).1.2 (q16 hz hzn).1.2 c17
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q18 : Tb (F 18) ∧ Ok z F (6, 8, 8, 235, 332, 18) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q8 hz hzn).1.1 (q8 hz hzn).1.1 (q8 hz hzn).1.2 (q8 hz hzn).1.2 c18
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q19 : Tb (F 19) ∧ Ok z F (6, 18, 18, 332, 809, 19) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q18 hz hzn).1.1 (q18 hz hzn).1.1 (q18 hz hzn).1.2 (q18 hz hzn).1.2 c19
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q20 : Tb (F 20) ∧ Ok z F (8, 19, 19, 809, 1591, 20) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q19 hz hzn).1.1 (q19 hz hzn).1.1 (q19 hz hzn).1.2 (q19 hz hzn).1.2 c20
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q21 : Tb (F 21) ∧ Ok z F (8, 20, 20, 1591, 7226, 21) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q20 hz hzn).1.1 (q20 hz hzn).1.1 (q20 hz hzn).1.2 (q20 hz hzn).1.2 c21
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q22 : Tb (F 22) ∧ Ok z F (3, 2, 2, 144, 188, 22) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q2 hz hzn).1.1 (q2 hz hzn).1.1 (q2 hz hzn).1.2 (q2 hz hzn).1.2 c22
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q23 : Tb (F 23) ∧ Ok z F (4, 22, 22, 188, 276, 23) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q22 hz hzn).1.1 (q22 hz hzn).1.1 (q22 hz hzn).1.2 (q22 hz hzn).1.2 c23
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q24 : Tb (F 24) ∧ Ok z F (5, 23, 23, 276, 493, 24) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q23 hz hzn).1.1 (q23 hz hzn).1.1 (q23 hz hzn).1.2 (q23 hz hzn).1.2 c24
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q25 : Tb (F 25) ∧ Ok z F (6, 24, 24, 493, 1296, 25) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q24 hz hzn).1.1 (q24 hz hzn).1.1 (q24 hz hzn).1.2 (q24 hz hzn).1.2 c25
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q26 : Tb (F 26) ∧ Ok z F (7, 25, 25, 1296, 7183, 26) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q25 hz hzn).1.1 (q25 hz hzn).1.1 (q25 hz hzn).1.2 (q25 hz hzn).1.2 c26
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q27 : Tb (F 27) ∧ Ok z F (3, 1, 1, 144, 188, 27) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q1 hz hzn).1.1 (q1 hz hzn).1.1 (q1 hz hzn).1.2 (q1 hz hzn).1.2 c27
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q28 : Tb (F 28) ∧ Ok z F (4, 27, 27, 188, 276, 28) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q27 hz hzn).1.1 (q27 hz hzn).1.1 (q27 hz hzn).1.2 (q27 hz hzn).1.2 c28
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q29 : Tb (F 29) ∧ Ok z F (5, 28, 28, 276, 493, 29) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q28 hz hzn).1.1 (q28 hz hzn).1.1 (q28 hz hzn).1.2 (q28 hz hzn).1.2 c29
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q30 : Tb (F 30) ∧ Ok z F (6, 24, 29, 493, 1296, 30) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q24 hz hzn).1.1 (q29 hz hzn).1.1 (q24 hz hzn).1.2 (q29 hz hzn).1.2 c30
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q31 : Tb (F 31) ∧ Ok z F (6, 29, 29, 493, 1296, 31) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q29 hz hzn).1.1 (q29 hz hzn).1.1 (q29 hz hzn).1.2 (q29 hz hzn).1.2 c31
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q32 : Tb (F 32) ∧ Ok z F (7, 30, 31, 1296, 7183, 32) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q30 hz hzn).1.1 (q31 hz hzn).1.1 (q30 hz hzn).1.2 (q31 hz hzn).1.2 c32
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q33 : Tb (F 33) ∧ Ok z F (0, 0, 0, 40, 1487, 33) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn t0_tb.1 t0_tb.1 t0_tb.2 t0_tb.2 c33
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q34 : Tb (F 34) ∧ Ok z F (10, 33, 33, 1487, 1540, 34) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q33 hz hzn).1.1 (q33 hz hzn).1.1 (q33 hz hzn).1.2 (q33 hz hzn).1.2 c34
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q35 : Tb (F 35) ∧ Ok z F (8, 34, 34, 1540, 6909, 35) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q34 hz hzn).1.1 (q34 hz hzn).1.1 (q34 hz hzn).1.2 (q34 hz hzn).1.2 c35
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q36 : Tb (F 36) ∧ Ok z F (0, 0, 0, 40, 231, 36) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn t0_tb.1 t0_tb.1 t0_tb.2 t0_tb.2 c36
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q37 : Tb (F 37) ∧ Ok z F (4, 36, 36, 231, 1487, 37) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q36 hz hzn).1.1 (q36 hz hzn).1.1 (q36 hz hzn).1.2 (q36 hz hzn).1.2 c37
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q38 : Tb (F 38) ∧ Ok z F (10, 37, 37, 1487, 1540, 38) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q37 hz hzn).1.1 (q37 hz hzn).1.1 (q37 hz hzn).1.2 (q37 hz hzn).1.2 c38
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q39 : Tb (F 39) ∧ Ok z F (8, 38, 38, 1540, 6909, 39) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q38 hz hzn).1.1 (q38 hz hzn).1.1 (q38 hz hzn).1.2 (q38 hz hzn).1.2 c39
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q40 : Tb (F 40) ∧ Ok z F (0, 0, 0, 40, 115, 40) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn t0_tb.1 t0_tb.1 t0_tb.2 t0_tb.2 c40
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q41 : Tb (F 41) ∧ Ok z F (4, 40, 40, 115, 231, 41) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q40 hz hzn).1.1 (q40 hz hzn).1.1 (q40 hz hzn).1.2 (q40 hz hzn).1.2 c41
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q42 : Tb (F 42) ∧ Ok z F (4, 41, 41, 231, 1487, 42) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q41 hz hzn).1.1 (q41 hz hzn).1.1 (q41 hz hzn).1.2 (q41 hz hzn).1.2 c42
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q43 : Tb (F 43) ∧ Ok z F (10, 42, 42, 1487, 1540, 43) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q42 hz hzn).1.1 (q42 hz hzn).1.1 (q42 hz hzn).1.2 (q42 hz hzn).1.2 c43
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma q44 : Tb (F 44) ∧ Ok z F (8, 43, 43, 1540, 6909, 44) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (q43 hz hzn).1.1 (q43 hz hzn).1.1 (q43 hz hzn).1.2 (q43 hz hzn).1.2 c44
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma F_tb (k : ℕ) : Tb (F k) ∨ F k = [] := by
  by_cases h : k ≤ 44
  · interval_cases k
    · exact .inl t0_tb
    · exact .inl (q1 hz hzn).1
    · exact .inl (q2 hz hzn).1
    · exact .inl (q3 hz hzn).1
    · exact .inl (q4 hz hzn).1
    · exact .inl (q5 hz hzn).1
    · exact .inl (q6 hz hzn).1
    · exact .inl (q7 hz hzn).1
    · exact .inl (q8 hz hzn).1
    · exact .inl (q9 hz hzn).1
    · exact .inl (q10 hz hzn).1
    · exact .inl (q11 hz hzn).1
    · exact .inl (q12 hz hzn).1
    · exact .inl (q13 hz hzn).1
    · exact .inl (q14 hz hzn).1
    · exact .inl (q15 hz hzn).1
    · exact .inl (q16 hz hzn).1
    · exact .inl (q17 hz hzn).1
    · exact .inl (q18 hz hzn).1
    · exact .inl (q19 hz hzn).1
    · exact .inl (q20 hz hzn).1
    · exact .inl (q21 hz hzn).1
    · exact .inl (q22 hz hzn).1
    · exact .inl (q23 hz hzn).1
    · exact .inl (q24 hz hzn).1
    · exact .inl (q25 hz hzn).1
    · exact .inl (q26 hz hzn).1
    · exact .inl (q27 hz hzn).1
    · exact .inl (q28 hz hzn).1
    · exact .inl (q29 hz hzn).1
    · exact .inl (q30 hz hzn).1
    · exact .inl (q31 hz hzn).1
    · exact .inl (q32 hz hzn).1
    · exact .inl (q33 hz hzn).1
    · exact .inl (q34 hz hzn).1
    · exact .inl (q35 hz hzn).1
    · exact .inl (q36 hz hzn).1
    · exact .inl (q37 hz hzn).1
    · exact .inl (q38 hz hzn).1
    · exact .inl (q39 hz hzn).1
    · exact .inl (q40 hz hzn).1
    · exact .inl (q41 hz hzn).1
    · exact .inl (q42 hz hzn).1
    · exact .inl (q43 hz hzn).1
    · exact .inl (q44 hz hzn).1
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.1 h)
    right
    rw [show 44 + m + 1 = m + 45 by omega]; rfl

lemma L_ok : ∀ e ∈ L, Ok z F e := by
  simp only [L, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨(q1 hz hzn).2, (q2 hz hzn).2, (q3 hz hzn).2, (q4 hz hzn).2, (q5 hz hzn).2, (q6 hz hzn).2, (q7 hz hzn).2, (q8 hz hzn).2, (q9 hz hzn).2, (q10 hz hzn).2, (q11 hz hzn).2, (q12 hz hzn).2, (q13 hz hzn).2, (q14 hz hzn).2, (q15 hz hzn).2, (q16 hz hzn).2, (q17 hz hzn).2, (q18 hz hzn).2, (q19 hz hzn).2, (q20 hz hzn).2, (q21 hz hzn).2, (q22 hz hzn).2, (q23 hz hzn).2, (q24 hz hzn).2, (q25 hz hzn).2, (q26 hz hzn).2, (q27 hz hzn).2, (q28 hz hzn).2, (q29 hz hzn).2, (q30 hz hzn).2, (q31 hz hzn).2, (q32 hz hzn).2, (q40 hz hzn).2, (q36 hz hzn).2, (q33 hz hzn).2, (q34 hz hzn).2, (q35 hz hzn).2, (q37 hz hzn).2, (q38 hz hzn).2, (q39 hz hzn).2, (q41 hz hzn).2, (q42 hz hzn).2, (q43 hz hzn).2, (q44 hz hzn).2⟩

end

theorem r0 : rt 18446798701602677395 19 7183 (F 26) (F 32) 18948902238912304467 = true := by decide +kernel
theorem e0 : Nat.ble 18948902238912304468 (pwL 18446798701602677371 15 (414 + 8656)) = true := by decide +kernel
/-- Table of a kind. -/
def Fk : ℕ → List ℕ
  | 0 => t0
  | 1 => full 200 vk1
  | 2 => full 200 vk2
  | 3 => full 200 vk3
  | 4 => full 200 vk4
  | 5 => full 200 vk5
  | 6 => full 200 vk6
  | 7 => full 200 vk7
  | 8 => full 200 vk8
  | 9 => full 200 vk9
  | 10 => full 200 vk10
  | 11 => full 200 vk11
  | 12 => full 200 vk12
  | 13 => full 200 vk13
  | _ => []

def Lk : List Rl := [(0, 0, 0, 14, 162, 1), (4, 1, 1, 162, 144, 2), (3, 2, 2, 144, 188, 3), (4, 3, 3, 188, 276, 4), (5, 4, 4, 276, 493, 5), (6, 5, 5, 493, 1296, 6), (7, 6, 6, 1296, 7183, 7), (3, 1, 1, 144, 188, 8), (4, 8, 8, 188, 276, 9), (5, 9, 9, 276, 493, 10), (6, 5, 10, 493, 1296, 11), (6, 10, 10, 493, 1296, 12), (7, 11, 12, 1296, 7183, 13)]

section
variable {z : ℝ} (hz : 1 ≤ z) (hzn : z * S ≤ (18447261662779191468 : ℕ))
include hz hzn

lemma qk1 : Tb (Fk 1) ∧ Ok z Fk (0, 0, 0, 14, 162, 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn t0_tb.1 t0_tb.1 t0_tb.2 t0_tb.2 ck1
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma qk2 : Tb (Fk 2) ∧ Ok z Fk (4, 1, 1, 162, 144, 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (qk1 hz hzn).1.1 (qk1 hz hzn).1.1 (qk1 hz hzn).1.2 (qk1 hz hzn).1.2 ck2
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma qk3 : Tb (Fk 3) ∧ Ok z Fk (3, 2, 2, 144, 188, 3) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (qk2 hz hzn).1.1 (qk2 hz hzn).1.1 (qk2 hz hzn).1.2 (qk2 hz hzn).1.2 ck3
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma qk4 : Tb (Fk 4) ∧ Ok z Fk (4, 3, 3, 188, 276, 4) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (qk3 hz hzn).1.1 (qk3 hz hzn).1.1 (qk3 hz hzn).1.2 (qk3 hz hzn).1.2 ck4
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma qk5 : Tb (Fk 5) ∧ Ok z Fk (5, 4, 4, 276, 493, 5) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (qk4 hz hzn).1.1 (qk4 hz hzn).1.1 (qk4 hz hzn).1.2 (qk4 hz hzn).1.2 ck5
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma qk6 : Tb (Fk 6) ∧ Ok z Fk (6, 5, 5, 493, 1296, 6) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (qk5 hz hzn).1.1 (qk5 hz hzn).1.1 (qk5 hz hzn).1.2 (qk5 hz hzn).1.2 ck6
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma qk7 : Tb (Fk 7) ∧ Ok z Fk (7, 6, 6, 1296, 7183, 7) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (qk6 hz hzn).1.1 (qk6 hz hzn).1.1 (qk6 hz hzn).1.2 (qk6 hz hzn).1.2 ck7
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma qk8 : Tb (Fk 8) ∧ Ok z Fk (3, 1, 1, 144, 188, 8) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (qk1 hz hzn).1.1 (qk1 hz hzn).1.1 (qk1 hz hzn).1.2 (qk1 hz hzn).1.2 ck8
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma qk9 : Tb (Fk 9) ∧ Ok z Fk (4, 8, 8, 188, 276, 9) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (qk8 hz hzn).1.1 (qk8 hz hzn).1.1 (qk8 hz hzn).1.2 (qk8 hz hzn).1.2 ck9
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma qk10 : Tb (Fk 10) ∧ Ok z Fk (5, 9, 9, 276, 493, 10) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (qk9 hz hzn).1.1 (qk9 hz hzn).1.1 (qk9 hz hzn).1.2 (qk9 hz hzn).1.2 ck10
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma qk11 : Tb (Fk 11) ∧ Ok z Fk (6, 5, 10, 493, 1296, 11) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (qk5 hz hzn).1.1 (qk10 hz hzn).1.1 (qk5 hz hzn).1.2 (qk10 hz hzn).1.2 ck11
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma qk12 : Tb (Fk 12) ∧ Ok z Fk (6, 10, 10, 493, 1296, 12) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (qk10 hz hzn).1.1 (qk10 hz hzn).1.1 (qk10 hz hzn).1.2 (qk10 hz hzn).1.2 ck12
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma qk13 : Tb (Fk 13) ∧ Ok z Fk (7, 11, 12, 1296, 7183, 13) := by
  obtain ⟨h1, h2, h3, h4⟩ := full_ok hz hzn (qk11 hz hzn).1.1 (qk12 hz hzn).1.1 (qk11 hz hzn).1.2 (qk12 hz hzn).1.2 ck13
  exact ⟨⟨h2, h3⟩, h1, Nat.le_of_ble_eq_true (by decide +kernel), h4⟩
lemma Fk_tb (k : ℕ) : Tb (Fk k) ∨ Fk k = [] := by
  by_cases h : k ≤ 13
  · interval_cases k
    · exact .inl t0_tb
    · exact .inl (qk1 hz hzn).1
    · exact .inl (qk2 hz hzn).1
    · exact .inl (qk3 hz hzn).1
    · exact .inl (qk4 hz hzn).1
    · exact .inl (qk5 hz hzn).1
    · exact .inl (qk6 hz hzn).1
    · exact .inl (qk7 hz hzn).1
    · exact .inl (qk8 hz hzn).1
    · exact .inl (qk9 hz hzn).1
    · exact .inl (qk10 hz hzn).1
    · exact .inl (qk11 hz hzn).1
    · exact .inl (qk12 hz hzn).1
    · exact .inl (qk13 hz hzn).1
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.1 h)
    right
    rw [show 13 + m + 1 = m + 14 by omega]; rfl

lemma Lk_ok : ∀ e ∈ Lk, Ok z Fk e := by
  simp only [Lk, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨(qk1 hz hzn).2, (qk2 hz hzn).2, (qk3 hz hzn).2, (qk4 hz hzn).2, (qk5 hz hzn).2, (qk6 hz hzn).2, (qk7 hz hzn).2, (qk8 hz hzn).2, (qk9 hz hzn).2, (qk10 hz hzn).2, (qk11 hz hzn).2, (qk12 hz hzn).2, (qk13 hz hzn).2⟩

end

theorem rk0 : rt 18447261662779191468 19 7183 (Fk 7) (Fk 13) 23806261023350372817 = true := by decide +kernel
theorem ek0 : Nat.ble 23806261023350372818 (pwL 18447261662779191444 15 (414 + 8677)) = true := by decide +kernel

/-! ### Trees 0 to 2 -/

/-- Room for short lists and twins, over `S`. -/
def M : ℕ := 4398046511104
/-- Numbers of the joint searches. -/
def J : ℕ → Jn
  | 0 => ⟨6, 8113, 399989003586616526047139267315709351078, 276236235688315, 276236235688340, 18446739757519378894, 18446744073741868658, 19912811781396202029, 23850727280126330746⟩
  | 1 => ⟨6, 8233, 478810721816917678316628368689118156251, 341436225938176, 341436225938201, 18446738738770064239, 18446744073758924615, 19951715210117533182, 23143878441126401719⟩
  | _ => ⟨5, 7226, 399989003586616526047139267315709351078, 276236235688315, 276236235688340, 18446735441331225987, 18446744073774185700, 19680204611311493527, 23572120208558693468⟩
/-- Calls of a joint search beyond one per node, with the message calls. -/
def Y : ℕ → ℕ | 0 => 86250 | 1 => 75643 | _ => 82282
theorem j0 : rtU 18446798701602677371 18446798701602677395 (J 0) (F 7) (F 7) = true := by decide +kernel
theorem y0 : Nat.ble ((J 0).R + M) (pwL 18446798701602677371 17 (510 + Y 0)) = true := by decide +kernel
theorem j1 : rtU 18446798701602677371 18446798701602677395 (J 1) (F 13) (F 17) = true := by decide +kernel
theorem y1 : Nat.ble ((J 1).R + M) (pwL 18446798701602677371 17 (958 + Y 1)) = true := by decide +kernel
theorem j2 : rtU 18446798701602677371 18446798701602677395 (J 2) (F 21) (F 21) = true := by decide +kernel
theorem y2 : Nat.ble ((J 2).R + M) (pwL 18446798701602677371 17 (510 + Y 2)) = true := by decide +kernel

/-! ### Few-time tops with 16, 32 and 64 owners -/

/-- Numbers of the joint searches of the few-time tops. -/
def JF : ℕ → Jn
  | 0 => ⟨6, 6909, 448096792473235925595989672024485972042, 316030183812934, 316030183812959, 18446739135739251375, 18446744073751850357, 19182093695200606027, 22497844588572154114⟩
  | 1 => ⟨6, 6909, 448096792473235925595989672024485972042, 316030183812934, 316030183812959, 18446739135739251375, 18446744073751850357, 19284043139467000302, 22617416663937968345⟩
  | _ => ⟨6, 6909, 448096792473235925595989672024485972042, 316030183812934, 316030183812959, 18446739135739251375, 18446744073751850357, 19375371724473270160, 22724531994757113962⟩
/-- Calls of a few-time joint search beyond one per node, with the message calls. -/
def YF : ℕ → ℕ | 0 => 67027 | 1 => 68801 | _ => 70364
theorem jf0 : rtU 18446798701602677371 18446798701602677395 (JF 0) (F 35) (F 35) = true := by decide +kernel
theorem yf0 : Nat.ble ((JF 0).R + M) (pwL 18446798701602677371 17 (30 + YF 0)) = true := by decide +kernel
theorem jf1 : rtU 18446798701602677371 18446798701602677395 (JF 1) (F 39) (F 39) = true := by decide +kernel
theorem yf1 : Nat.ble ((JF 1).R + M) (pwL 18446798701602677371 17 (62 + YF 1)) = true := by decide +kernel
theorem jf2 : rtU 18446798701602677371 18446798701602677395 (JF 2) (F 44) (F 44) = true := by decide +kernel
theorem yf2 : Nat.ble ((JF 2).R + M) (pwL 18446798701602677371 17 (126 + YF 2)) = true := by decide +kernel

end Next62.Cost

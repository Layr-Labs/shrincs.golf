import Mathlib.Tactic.Ring

/-!
Little-endian bit concatenation. The first pair sits in the low bits.
Bit 0 of the result is bit 0 of byte 0.
-/

namespace ShrincsGolfCandidate.R2a.Bits

def cat : List (Nat × Nat) → Nat
  | [] => 0
  | (v, w) :: rest => v + cat rest * 2 ^ w

def sumWidths : List Nat → Nat
  | [] => 0
  | w :: ws => w + sumWidths ws

def split : List Nat → Nat → List Nat
  | [], _ => []
  | w :: ws, n => n % 2 ^ w :: split ws (n / 2 ^ w)

theorem split_length (ws : List Nat) (n : Nat) : (split ws n).length = ws.length := by
  induction ws generalizing n with
  | nil => simp [split]
  | cons w ws ih => simp [split, ih]

theorem split_cat (pairs : List (Nat × Nat))
    (h : ∀ p ∈ pairs, p.1 < 2 ^ p.2) :
    split (pairs.map Prod.snd) (cat pairs) = pairs.map Prod.fst := by
  induction pairs with
  | nil => simp [split, cat]
  | cons p rest ih =>
    rcases p with ⟨v, w⟩
    have hv : v < 2 ^ w := h (v, w) List.mem_cons_self
    have hrest : ∀ q ∈ rest, q.1 < 2 ^ q.2 := fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hpow : 0 < 2 ^ w := Nat.two_pow_pos w
    have hdiv : (v + cat rest * 2 ^ w) / 2 ^ w = cat rest := by
      rw [Nat.add_mul_div_right _ _ hpow, Nat.div_eq_of_lt hv, Nat.zero_add]
    have hmod : (v + cat rest * 2 ^ w) % 2 ^ w = v := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
    simp [cat, split, hmod, hdiv, ih hrest]

theorem cat_lt (pairs : List (Nat × Nat))
    (h : ∀ p ∈ pairs, p.1 < 2 ^ p.2) :
    cat pairs < 2 ^ sumWidths (pairs.map Prod.snd) := by
  induction pairs with
  | nil => simp [cat, sumWidths]
  | cons p rest ih =>
    rcases p with ⟨v, w⟩
    have hv : v < 2 ^ w := h (v, w) List.mem_cons_self
    have hrest : ∀ q ∈ rest, q.1 < 2 ^ q.2 := fun q hq => h q (List.mem_cons_of_mem _ hq)
    have ih' := ih hrest
    simp only [cat, List.map_cons, sumWidths]
    have hle : cat rest + 1 ≤ 2 ^ sumWidths (rest.map Prod.snd) := Nat.succ_le_of_lt ih'
    calc
      v + cat rest * 2 ^ w < 2 ^ w + cat rest * 2 ^ w := Nat.add_lt_add_right hv _
      _ = (cat rest + 1) * 2 ^ w := by ring
      _ ≤ (2 ^ sumWidths (rest.map Prod.snd)) * 2 ^ w := Nat.mul_le_mul_right _ hle
      _ = 2 ^ (w + sumWidths (rest.map Prod.snd)) := by
        rw [Nat.mul_comm, ← pow_add]

theorem cat_split (ws : List Nat) (n : Nat) (hn : n < 2 ^ sumWidths ws) :
    cat (List.zip (split ws n) ws) = n := by
  induction ws generalizing n with
  | nil =>
    simp [sumWidths, split, cat] at hn ⊢
    omega
  | cons w ws ih =>
    have hpow : 0 < 2 ^ w := Nat.two_pow_pos w
    have hnmul : n < 2 ^ w * 2 ^ sumWidths ws := by
      simpa [sumWidths, pow_add, Nat.mul_comm, Nat.add_comm] using hn
    have hdiv : n / 2 ^ w < 2 ^ sumWidths ws := Nat.div_lt_of_lt_mul hnmul
    simp only [split, cat, List.zip_cons_cons]
    rw [ih (n / 2 ^ w) hdiv, Nat.mul_comm, Nat.mod_add_div]

theorem map_snd_zip {α β : Type} (a : List α) (b : List β) (h : a.length = b.length) :
    (List.zip a b).map Prod.snd = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.zip_cons_cons, List.map_cons, List.length_cons, Nat.succ.injEq] at h ⊢
      exact congrArg (y :: ·) (ih ys h)

theorem map_fst_zip {α β : Type} (a : List α) (b : List β) (h : a.length = b.length) :
    (List.zip a b).map Prod.fst = a := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.zip_cons_cons, List.map_cons, List.length_cons, Nat.succ.injEq] at h ⊢
      exact congrArg (x :: ·) (ih ys h)

end ShrincsGolfCandidate.R2a.Bits

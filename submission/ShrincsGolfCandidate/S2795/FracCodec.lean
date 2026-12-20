-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fin.Basic

/-!
# Mixed-Radix Codec & 32-Bit Limb Kernel (`S2795/FracCodec.lean`)

Scheme-independent `Nat` mixed-radix bijection and 32-bit limb arithmetic (`divModLimbs32`,
`mulAddLimbs32`, `decodeLimbs32`, `encodeLimbs32`), reused cleanly from `Bgs4/Security/WaveD/FracCodec.lean`.
-/

namespace ShrincsGolfCandidate.S2795.FracCodec

/-! ## Mixed radix -/

def encode : List ℕ → List ℕ → ℕ
  | r :: rs, x :: xs => x + r * encode rs xs
  | _, _ => 0

def decode : List ℕ → ℕ → List ℕ
  | [], _ => []
  | r :: rs, v => v % r :: decode rs (v / r)

def valid : List ℕ → List ℕ → Bool
  | [], [] => true
  | r :: rs, x :: xs => decide (x < r) && valid rs xs
  | _, _ => false

@[simp] theorem encode_nil_left (xs : List ℕ) : encode [] xs = 0 := by cases xs <;> rfl
@[simp] theorem encode_cons (r x : ℕ) (rs xs : List ℕ) :
    encode (r :: rs) (x :: xs) = x + r * encode rs xs := rfl
@[simp] theorem decode_nil (v : ℕ) : decode [] v = [] := rfl
@[simp] theorem decode_cons (r : ℕ) (rs : List ℕ) (v : ℕ) :
    decode (r :: rs) v = v % r :: decode rs (v / r) := rfl

theorem valid_cons {r x : ℕ} {rs xs : List ℕ} :
    valid (r :: rs) (x :: xs) = true ↔ x < r ∧ valid rs xs = true := by
  simp [valid]

theorem valid_length {rs xs : List ℕ} (h : valid rs xs = true) : xs.length = rs.length := by
  induction rs generalizing xs with
  | nil => cases xs with
    | nil => rfl
    | cons _ _ => simp [valid] at h
  | cons r rs ih => cases xs with
    | nil => simp [valid] at h
    | cons x xs => simp [ih (valid_cons.mp h).2]

@[simp] theorem length_decode (rs : List ℕ) (v : ℕ) : (decode rs v).length = rs.length := by
  induction rs generalizing v with
  | nil => rfl
  | cons r rs ih => simp [ih]

theorem encode_lt {rs xs : List ℕ} (h : valid rs xs = true) : encode rs xs < rs.prod := by
  induction rs generalizing xs with
  | nil => cases xs with
    | nil => simp
    | cons _ _ => simp [valid] at h
  | cons r rs ih => cases xs with
    | nil => simp [valid] at h
    | cons x xs =>
      obtain ⟨hx, hv⟩ := valid_cons.mp h
      have he := ih hv
      rw [encode_cons, List.prod_cons]
      calc x + r * encode rs xs < r + r * encode rs xs := by omega
        _ = r * (encode rs xs + 1) := by ring
        _ ≤ r * rs.prod := Nat.mul_le_mul_left r he

theorem decode_encode {rs xs : List ℕ} (h : valid rs xs = true) : decode rs (encode rs xs) = xs := by
  induction rs generalizing xs with
  | nil => cases xs with
    | nil => rfl
    | cons _ _ => simp [valid] at h
  | cons r rs ih => cases xs with
    | nil => simp [valid] at h
    | cons x xs =>
      obtain ⟨hx, hv⟩ := valid_cons.mp h
      have hr : 0 < r := by omega
      rw [encode_cons, decode_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
        Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt hx, Nat.zero_add, ih hv]

theorem encode_decode {rs : List ℕ} {v : ℕ} (h : v < rs.prod) : encode rs (decode rs v) = v := by
  induction rs generalizing v with
  | nil => simp at h; subst h; rfl
  | cons r rs ih =>
    rw [List.prod_cons] at h
    have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
    have hq : v / r < rs.prod := (Nat.div_lt_iff_lt_mul hr).mpr (by rwa [Nat.mul_comm])
    rw [decode_cons, encode_cons, ih hq, Nat.mod_add_div]

theorem valid_decode {rs : List ℕ} {v : ℕ} (h : v < rs.prod) : valid rs (decode rs v) = true := by
  induction rs generalizing v with
  | nil => rfl
  | cons r rs ih =>
    rw [List.prod_cons] at h
    have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
    have hq : v / r < rs.prod := (Nat.div_lt_iff_lt_mul hr).mpr (by rwa [Nat.mul_comm])
    exact valid_cons.mpr ⟨Nat.mod_lt v hr, ih hq⟩

/-! ## Canonical decoder -/

def decodeChecked (rs : List ℕ) (v : ℕ) : Option (List ℕ) :=
  if v < rs.prod then some (decode rs v) else none

theorem decodeChecked_encode {rs xs : List ℕ} (h : valid rs xs = true) :
    decodeChecked rs (encode rs xs) = some xs := by
  simp [decodeChecked, encode_lt h, decode_encode h]

theorem encode_of_decodeChecked {rs xs : List ℕ} {v : ℕ} (h : decodeChecked rs v = some xs) :
    encode rs xs = v ∧ valid rs xs = true := by
  unfold decodeChecked at h
  split_ifs at h with hv
  cases h
  exact ⟨encode_decode hv, valid_decode hv⟩

theorem valid_iff_getD : ∀ (rs xs : List ℕ), valid rs xs = true ↔
    xs.length = rs.length ∧ ∀ i < xs.length, xs.getD i 0 < rs.getD i 0
  | [], [] => by simp [valid]
  | [], _ :: _ => by simp [valid]
  | _ :: _, [] => by simp [valid]
  | r :: rs, x :: xs => by
    rw [valid_cons, valid_iff_getD rs xs]
    constructor
    · rintro ⟨hx, hl, hi⟩
      refine ⟨by simp [hl], fun i hi' => ?_⟩
      cases i with
      | zero => simpa using hx
      | succ i => simpa using hi i (by simpa using hi')
    · rintro ⟨hl, hi⟩
      refine ⟨by simpa using hi 0 (by simp), by simpa using hl, fun i hi' => ?_⟩
      simpa using hi (i + 1) (by simpa using hi')

/-! ## Radix chunking -/

theorem encode_append {rs₁ xs₁ : List ℕ} (rs₂ xs₂ : List ℕ) (h : xs₁.length = rs₁.length) :
    encode (rs₁ ++ rs₂) (xs₁ ++ xs₂) = encode rs₁ xs₁ + rs₁.prod * encode rs₂ xs₂ := by
  induction rs₁ generalizing xs₁ with
  | nil => cases xs₁ with
    | nil => simp
    | cons _ _ => simp at h
  | cons r rs ih => cases xs₁ with
    | nil => simp at h
    | cons x xs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.cons_append, encode_cons, ih h, List.prod_cons]
      ring

/-! ## RV64IM 32-bit limb kernel -/

def ofLimbs : List ℕ → ℕ
  | [] => 0
  | l :: ls => l + 2 ^ 32 * ofLimbs ls

@[simp] theorem ofLimbs_nil : ofLimbs [] = 0 := rfl
@[simp] theorem ofLimbs_cons (l : ℕ) (ls : List ℕ) : ofLimbs (l :: ls) = l + 2 ^ 32 * ofLimbs ls :=
  rfl

def LimbsOK (ls : List ℕ) : Prop := ∀ l ∈ ls, l < 2 ^ 32

def divModLimbs32 (D : ℕ) : List ℕ → List ℕ × ℕ
  | [] => ([], 0)
  | l :: ls =>
    let qr := divModLimbs32 D ls
    ((qr.2 * 2 ^ 32 + l) / D :: qr.1, (qr.2 * 2 ^ 32 + l) % D)

@[simp] theorem length_divModLimbs32 (D : ℕ) (ls : List ℕ) :
    (divModLimbs32 D ls).1.length = ls.length := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp [divModLimbs32, ih]

def mulAddLimbs32 (D : ℕ) : List ℕ → ℕ → List ℕ × ℕ
  | [], c => ([], c)
  | l :: ls, c =>
    let rest := mulAddLimbs32 D ls ((l * D + c) / 2 ^ 32)
    ((l * D + c) % 2 ^ 32 :: rest.1, rest.2)

@[simp] theorem length_mulAddLimbs32 (D : ℕ) (ls : List ℕ) (c : ℕ) :
    (mulAddLimbs32 D ls c).1.length = ls.length := by
  induction ls generalizing c with
  | nil => rfl
  | cons l ls ih => simp [mulAddLimbs32, ih]

theorem mulAddLimbs32_spec (D : ℕ) (ls : List ℕ) (c : ℕ) :
    ofLimbs (mulAddLimbs32 D ls c).1 + 2 ^ (32 * ls.length) * (mulAddLimbs32 D ls c).2 =
      ofLimbs ls * D + c := by
  induction ls generalizing c with
  | nil => simp [mulAddLimbs32]
  | cons l ls ih =>
    have h := ih ((l * D + c) / 2 ^ 32)
    simp only [mulAddLimbs32, ofLimbs_cons, List.length_cons]
    have hm := Nat.mod_add_div (l * D + c) (2 ^ 32)
    rw [Nat.mul_succ, pow_add]
    calc (l * D + c) % 2 ^ 32 + 2 ^ 32 * ofLimbs (mulAddLimbs32 D ls ((l * D + c) / 2 ^ 32)).1 +
          2 ^ (32 * ls.length) * 2 ^ 32 * (mulAddLimbs32 D ls ((l * D + c) / 2 ^ 32)).2
        = (l * D + c) % 2 ^ 32 + 2 ^ 32 *
            (ofLimbs (mulAddLimbs32 D ls ((l * D + c) / 2 ^ 32)).1 +
              2 ^ (32 * ls.length) * (mulAddLimbs32 D ls ((l * D + c) / 2 ^ 32)).2) := by ring
      _ = (l * D + c) % 2 ^ 32 + 2 ^ 32 * (ofLimbs ls * D + (l * D + c) / 2 ^ 32) := by rw [h]
      _ = ((l * D + c) % 2 ^ 32 + 2 ^ 32 * ((l * D + c) / 2 ^ 32)) + 2 ^ 32 * ofLimbs ls * D := by
          ring
      _ = (l + 2 ^ 32 * ofLimbs ls) * D + c := by rw [hm]; ring

theorem mulAddStep_noOverflow {D l c : ℕ} (hD : D ≤ 2 ^ 32) (hl : l < 2 ^ 32) (hc : c < 2 ^ 32) :
    l * D + c < 2 ^ 64 ∧ (l * D + c) / 2 ^ 32 < 2 ^ 32 := by
  have hlD : l * D ≤ (2 ^ 32 - 1) * 2 ^ 32 := Nat.mul_le_mul (by omega) hD
  have h64 : l * D + c < 2 ^ 64 := by
    have : (2 ^ 32 - 1) * 2 ^ 32 + 2 ^ 32 = (2 : ℕ) ^ 64 := by norm_num
    omega
  exact ⟨h64, (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by norm_num at h64 ⊢; omega)⟩

theorem mulAddLimbs32_ok {D : ℕ} (hD : D ≤ 2 ^ 32) {ls : List ℕ} (h : LimbsOK ls) {c : ℕ}
    (hc : c < 2 ^ 32) : LimbsOK (mulAddLimbs32 D ls c).1 ∧ (mulAddLimbs32 D ls c).2 < 2 ^ 32 := by
  induction ls generalizing c with
  | nil => exact ⟨fun _ hx => by simp [mulAddLimbs32] at hx, hc⟩
  | cons l ls ih =>
    have hl : l < 2 ^ 32 := h l (by simp)
    obtain ⟨h1, h2⟩ := ih (fun x hx => h x (by simp [hx])) (mulAddStep_noOverflow hD hl hc).2
    refine ⟨?_, h2⟩
    intro x hx
    simp only [mulAddLimbs32, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.mod_lt _ (by norm_num)
    · exact h1 x hx

theorem prod_pos {rs : List ℕ} (hrs : ∀ r ∈ rs, 0 < r) : 0 < rs.prod := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (hrs r (by simp)) (ih (fun x hx => hrs x (by simp [hx])))

def encodeLimbs32 : List ℕ → List ℕ → List ℕ → List ℕ × ℕ
  | r :: rs, x :: xs, z =>
    let inner := encodeLimbs32 rs xs z
    let o := mulAddLimbs32 r inner.1 x
    (o.1, inner.2 + o.2)
  | _, _, z => (z, 0)

@[simp] theorem length_encodeLimbs32 (rs xs z : List ℕ) :
    (encodeLimbs32 rs xs z).1.length = z.length := by
  induction rs generalizing xs with
  | nil => cases xs <;> rfl
  | cons r rs ih => cases xs with
    | nil => rfl
    | cons x xs => simp [encodeLimbs32, ih]

end ShrincsGolfCandidate.S2795.FracCodec

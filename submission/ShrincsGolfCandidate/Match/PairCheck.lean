import Mathlib.Data.Nat.Factorial.Basic

/-! Integer checker for the pair tables. The soundness proof is in PairEval. -/

namespace ShrincsGolfCandidate.Match.Pair

/-- `x % Y ^ h` and `x / Y ^ h` for `Y = 2 ^ s`, by bit operations (GMP division is slow). -/
def lowD (Y h x : ℕ) : ℕ := Nat.land x (Y ^ h - 1)
def highD (s h x : ℕ) : ℕ := Nat.shiftRight x (s * h)

/-- Apply `φ` to each of the `n` lowest base-`Y` digits. -/
def red (s Y : ℕ) (φ : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => φ (x % Y)
  | f + 1, n, x => bif Nat.ble n 1 then φ (x % Y) else
      red s Y φ f (n / 2) (lowD Y (n / 2) x) + Y ^ (n / 2) * red s Y φ f (n - n / 2) (highD s (n / 2) x)

/-- The number with digits `g lo, g (lo + 1), ...`. -/
def bld (Y : ℕ) (g : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, lo => g lo
  | f + 1, n, lo => bif Nat.ble n 1 then g lo else
      bld Y g f (n / 2) lo + Y ^ (n / 2) * bld Y g f (n - n / 2) (lo + n / 2)

/-- The `n` lowest digits as a list. -/
def digs (s Y : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, x => [x % Y]
  | f + 1, n, x => bif Nat.ble n 1 then [x % Y] else
      digs s Y f (n / 2) (lowD Y (n / 2) x) ++ digs s Y f (n - n / 2) (highD s (n / 2) x)

section
variable (N K B s Y u : ℕ)

/-- Inverse of `j!` modulo `B ^ K`, from the inverse `u` of `(N - 1)!`. -/
def inv (j : ℕ) : ℕ := u * ((N - 1).factorial / j.factorial) % B ^ K

/-- One residue. -/
def start : ℕ :=
  bld (Y ^ (2 * N)) (fun n => bld Y (fun j => B ^ (n * j) * inv N K B u n * inv N K B u j % B ^ K) 7 N 0) 7 N 0

/-- Twice as many residues. -/
def next (Z : ℕ) : ℕ :=
  red (s * (2 * N)) (Y ^ (2 * N)) (fun r => red s Y (fun c => c % B ^ K) 7 N r) 7 N (lowD (Y ^ (2 * N)) N (Z * Z))

end

/-- Compare the running sum of the digits of `w` (over `C`) with the table row `r` (over `2 ^ 20`). -/
def scan (B C : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k + 1, w, acc, r => Nat.ble ((acc + w % B) * 2 ^ 20) (r % 2 ^ 21 * C) && scan B C k (w / B) (acc + w % B) (r / 2 ^ 21)

/-- Rows `t, t + 1, ...` of a table: lists of `(t + 1) / 2` and `t / 2` entries. -/
def rows (N K B Y b : ℕ) (d : List ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | t, r :: l => Nat.blt t (2 * N - 1) && Nat.blt ((2 ^ b) ^ t) B &&
      scan B ((2 ^ b) ^ t) K ((d.getD ((t + 1) / 2) 0 / Y ^ (t / 2) % Y) * ((t + 1) / 2).factorial
        * (t / 2).factorial % B ^ K) 0 r && rows N K B Y b d (t + 1) l

/-- Tables for `2 ^ (b + 1), 2 ^ (b + 2), ...` residues. -/
def tabs (N K B s Y : ℕ) : ℕ → ℕ → List (List ℕ) → Bool
  | _, _, [] => true
  | b, Z, l :: ls => rows N K B Y (b + 1) (digs (s * (2 * N)) (Y ^ (2 * N)) 7 N (lowD (Y ^ (2 * N)) N (Z * Z))) 0 l &&
      tabs N K B s Y (b + 1) (next N K B s Y Z) ls

def check (N K B s Y u : ℕ) (ls : List (List ℕ)) : Bool :=
  Nat.beq Y (2 ^ s) && Nat.blt 0 B && Nat.blt 0 N && Nat.ble N 128 && Nat.beq (u * (N - 1).factorial % B ^ K) 1 &&
    Nat.blt (N ^ 4 * (B ^ K * B ^ K)) Y && tabs N K B s Y 0 (start N K B Y u) ls

/-- Table entry: an upper bound, over `2 ^ 20`, for the chance of at most `T` pairs. -/
def ent (r T : ℕ) : ℕ := r / (2 ^ 21) ^ T % 2 ^ 21

end ShrincsGolfCandidate.Match.Pair

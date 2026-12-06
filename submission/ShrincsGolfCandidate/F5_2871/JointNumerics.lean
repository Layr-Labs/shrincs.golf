/-!
# S 2843 joint counter code: numerics and tables (standalone, core Lean only)

Written by [design] from `work/s2843/ref/params.py` and `codec.py` (DESIGN.md sections 3 and 4).
- (a) `col`, the minimal elements of the complement of the joint set A (computed by a function), and the completeness
  numeric `Σ_m 2^POS[j(m)] * Π U_l^(E_l - m_l) * 2^179 ≤ (2^51 - 1) * Π U_l^E_l`, i.e. the union bound
  `Σ_m 2^POS[j(m)] Π U_l^-m_l ≤ 2^-128 - 2^-179`, by `decide +kernel`.
- (b) the joint tables by formula: `jointList` (= JU, verify), `juBytes` (61,160 B), `jsWords` (= JS, sign,
  32768 words `start ||| col <<< 16`), their lengths, checksums equal to the python tables, and a one-pass
  consistency walk between JS and JU.
Joint vector `k_l = c_l >>> 18`; `A = {k : k0,k1,k2 < 32, k3 < col k0 k1 k2}` = `{Σ W_l k_l ≤ THETA}` in the box.
-/

namespace ShrincsGolfCandidate.F5_2871.JointNumerics

def W0 : Nat := 18996
def W1 : Nat := 20424
def W2 : Nat := 18956
def W3 : Nat := 23135
def THETA : Nat := 460124
def NA : Nat := 15290

/-- Column length: number of `k3` with `(a, b, c, k3) ∈ A` (`0` outside the box `a, b, c < 32`). -/
def col (a b c : Nat) : Nat :=
  if a < 32 then if b < 32 then if c < 32 then
    if W0 * a + W1 * b + W2 * c ≤ THETA then min 16 ((THETA - (W0 * a + W1 * b + W2 * c)) / W3 + 1) else 0
  else 0 else 0 else 0

/-! ### (a) completeness numerics -/

/-- `(a, b, c, col a b c)` is a minimal element of `N^4 \ A` iff every immediate predecessor has a longer column. -/
def isMin (a b c : Nat) : Bool :=
  let n := col a b c
  (a == 0 || decide (n < col (a - 1) b c)) && (b == 0 || decide (n < col a (b - 1) c)) &&
    (c == 0 || decide (n < col a b (c - 1)))

def minList : List (Nat × Nat × Nat × Nat) :=
  (List.range 33).flatMap fun a => (List.range 33).flatMap fun b =>
    (List.range 33).filterMap fun c => if isMin a b c then some (a, b, c, col a b c) else none

/-- `2^POS[j(m)] * Π U_l^(E_l - m_l)`, `POS = [37, 27, 17, 8]`, `U = [145, 209, 143, 430]`, `E = [25, 23, 25, 16]`. -/
def term : Nat × Nat × Nat × Nat → Nat
  | (a, b, c, d) =>
    2 ^ (if 0 < a then 37 else if 0 < b then 27 else if 0 < c then 17 else 8) *
      (145 ^ (25 - a) * 209 ^ (23 - b) * 143 ^ (25 - c) * 430 ^ (16 - d))

def termSum : Nat := minList.foldl (fun acc m => acc + term m) 0

theorem minList_length : minList.length = 2417 := by decide +kernel

/-- Every minimal element lies below `E` (so the truncated subtractions in `term` are exact). -/
theorem minList_le_E :
    minList.all (fun m => decide (m.1 ≤ 25 ∧ m.2.1 ≤ 23 ∧ m.2.2.1 ≤ 25 ∧ m.2.2.2 ≤ 16)) = true := by
  decide +kernel

/-- The completeness numeric (2417 terms). -/
theorem joint_union_bound :
    termSum * 2 ^ 179 ≤ (2 ^ 51 - 1) * (145 ^ 25 * 209 ^ 23 * 143 ^ 25 * 430 ^ 16) := by
  decide +kernel

/-! ### (b) tables -/

/-- JU: the elements of A in lex order (`k3` fastest); entry `j` = `(k0, k1, k2, k3)`. -/
def jointList : List (Nat × Nat × Nat × Nat) :=
  (List.range 32).flatMap fun a => (List.range 32).flatMap fun b => (List.range 32).flatMap fun c =>
    (List.range (col a b c)).map fun d => (a, b, c, d)

/-- JU rodata bytes: entry `j` at offset `4 j`, bytes `k0, k1, k2, k3`. -/
def juBytes : List Nat := jointList.flatMap fun m => [m.1, m.2.1, m.2.2.1, m.2.2.2]

/-- JS words: index `a <<< 10 ||| b <<< 5 ||| c`, word `start ||| col <<< 16` (start = running sum of `col`). -/
def jsWords : List Nat :=
  ((List.range 32768).foldl (fun (acc : List Nat × Nat) idx =>
      let n := col (idx / 1024) (idx / 32 % 32) (idx % 32)
      ((acc.2 + n * 65536) :: acc.1, acc.2 + n)) ([], 0)).1.reverse

def checksum (l : List Nat) : Nat :=
  (l.foldl (fun (acc : Nat × Nat) x => (acc.1 + (acc.2 + 1) * x, acc.2 + 1)) (0, 0)).1

theorem jointList_length : jointList.length = NA := by decide +kernel
theorem juBytes_length : juBytes.length = 61160 := by decide +kernel
theorem jsWords_length : jsWords.length = 32768 := by decide +kernel
/-- Equal to `Σ (i+1) * x_i` of `codec.js_bytes()` / `codec.ju_bytes()` (python). -/
theorem jsWords_checksum : checksum jsWords = 12933896992307 := by decide +kernel
theorem juBytes_checksum : checksum juBytes = 8703029324 := by decide +kernel

/-- One-pass walk: for each JS index in order, the word is `start ||| col <<< 16` with `start` the number of JU
entries consumed so far, and the next `col` JU entries are `(a, b, c, 0) .. (a, b, c, col - 1)`. -/
def walkRow (a b c : Nat) : Nat → Nat → List (Nat × Nat × Nat × Nat) → Option (List (Nat × Nat × Nat × Nat))
  | 0, _, ju => some ju
  | n + 1, d, (a', b', c', d') :: ju =>
      if a' = a ∧ b' = b ∧ c' = c ∧ d' = d then walkRow a b c n (d + 1) ju else none
  | _ + 1, _, [] => none

def walk : List Nat → Nat → Nat → List (Nat × Nat × Nat × Nat) → Bool
  | [], _, start, ju => ju.isEmpty && start == NA
  | w :: js, idx, start, ju =>
      let a := idx / 1024; let b := idx / 32 % 32; let c := idx % 32; let n := col a b c
      if w = start + n * 65536 ∧ n ≤ 16 ∧ start < 65536 then
        match walkRow a b c n 0 ju with
        | some ju' => walk js (idx + 1) (start + n) ju'
        | none => false
      else false

theorem tables_consistent : walk jsWords 0 0 jointList = true := by decide +kernel

end ShrincsGolfCandidate.F5_2871.JointNumerics

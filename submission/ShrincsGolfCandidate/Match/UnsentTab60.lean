import ShrincsGolfCandidate.Match.Next60Num
import ShrincsGolfCandidate.Match.Unsent60Tab2

/-! # Search costs of 2,757: kernel checks on the sheet's trees (`UnsentTab60.lean`) -/

set_option maxRecDepth 100000

namespace Next60.Cost

open ShrincsGolfCandidate.Match (Shp)
open ShrincsGolfCandidate.Match.Cost

/-- Layer whose message hash takes the pairs of tree `i`; calls for one value per node (leaves + internal nodes for H0-LN). -/
def lay : ℕ → ℕ | 0 => 1 | 1 => 2 | 2 => 3 | _ => 0
def nodes : ℕ → ℕ | 4 => 30 | 5 => 62 | 6 => 126 | i => 2 * Next60.N i - 2

/-- Rules of `L` ordered by `(C, n)` ascending so `kind`'s `Nat.ble` lookup picks the exact rule for every subtree. -/
def Ls : List Rl := [(0, 0, 0, 5, 15, 32), (0, 0, 0, 6, 36, 9), (0, 0, 0, 7, 49, 1), (0, 0, 0, 12, 109, 40), (0, 32, 32, 15, 109, 33), (2, 9, 9, 36, 49, 10), (3, 1, 1, 49, 71, 2), (3, 10, 10, 49, 72, 11), (3, 1, 1, 49, 72, 18), (3, 1, 1, 49, 75, 25), (3, 58, 58, 60, 122, 59), (4, 2, 2, 71, 113, 3), (4, 11, 11, 72, 115, 12), (4, 18, 18, 72, 115, 19), (4, 25, 25, 75, 118, 26), (3, 34, 34, 98, 134, 35), (3, 34, 41, 98, 134, 42), (3, 41, 41, 98, 134, 45), (4, 33, 33, 109, 98, 34), (4, 40, 40, 109, 98, 41), (5, 3, 3, 113, 198, 4), (5, 12, 12, 115, 199, 13), (5, 19, 19, 115, 199, 20), (5, 26, 26, 118, 202, 27), (3, 0, 0, 122, 60, 58), (3, 0, 0, 122, 122, 54), (3, 0, 0, 122, 1155, 51), (3, 54, 54, 122, 1155, 55), (3, 59, 59, 122, 1155, 60), (4, 35, 35, 134, 274, 36), (4, 35, 42, 134, 274, 43), (4, 45, 45, 134, 274, 46), (6, 4, 4, 198, 378, 5), (6, 13, 13, 199, 378, 14), (6, 20, 20, 199, 378, 21), (6, 27, 27, 202, 378, 28), (6, 36, 36, 274, 543, 37), (6, 36, 43, 274, 543, 44), (6, 46, 46, 274, 543, 47), (7, 28, 28, 378, 789, 29), (7, 14, 14, 378, 810, 15), (7, 14, 21, 378, 810, 22), (7, 5, 5, 378, 819, 6), (7, 37, 37, 543, 1492, 38), (7, 44, 47, 543, 1492, 48), (7, 47, 47, 543, 1492, 49), (8, 29, 29, 789, 1968, 30), (8, 15, 15, 810, 2116, 16), (8, 15, 22, 810, 2116, 23), (8, 6, 6, 819, 2164, 7), (9, 51, 51, 1155, 2151, 52), (9, 55, 55, 1155, 2151, 56), (9, 60, 60, 1155, 2151, 61), (8, 38, 38, 1492, 7183, 39), (8, 48, 49, 1492, 7183, 50), (9, 30, 30, 1968, 6644, 31), (9, 16, 16, 2116, 7806, 17), (9, 16, 23, 2116, 7806, 24), (9, 52, 52, 2151, 8076, 53), (9, 56, 56, 2151, 8076, 57), (9, 61, 61, 2151, 8076, 62), (9, 7, 7, 2164, 8181, 8)]
theorem Ls_sub : ∀ e ∈ Ls, e ∈ L := by decide
lemma Ls_ok {z : ℝ} (hz : 1 ≤ z) (hzn : z * S ≤ (18446798701602677395 : ℕ)) : ∀ e ∈ Ls, Ok z F e :=
  fun e he => L_ok hz hzn e (Ls_sub e he)

def fits (L : List Rl) (b i j C : ℕ) : Shp → Bool
  | .tip _ => false
  | .join b' _ l r => b' == b && kind L l == some i && kind L r == some j && l.cap == r.cap && Nat.ble l.cap C

theorem fits_ok {L : List Rl} {b i j C : ℕ} {s : Shp} (h : fits L b i j C s = true) : ∃ n l r, s = .join b n l r ∧ kind L l = some i ∧ kind L r = some j ∧ l.cap = r.cap ∧ l.cap ≤ C := by
  cases s with
  | tip r => cases h
  | join b' n l r =>
    simp only [fits, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩ := h
    exact ⟨n, l, r, rfl, h1, h2, h3, Nat.le_of_ble_eq_true h4⟩

theorem fit0 : fits Ls 6 8 8 8181 (tr 0) = true := by decide +kernel
theorem fit1 : fits Ls 6 17 24 7806 (tr 1) = true := by decide +kernel
theorem fit2 : fits Ls 5 31 31 6644 (tr 2) = true := by decide +kernel
theorem fit3 : fits Ls 19 39 50 7183 (tr 3) = true ∧ fits Lk 19 8 19 7183 (tr 3) = true := by decide +kernel
theorem fit4 : fits Ls 6 53 53 8076 (tr 4) = true := by decide +kernel
theorem fit5 : fits Ls 6 57 57 8076 (tr 5) = true := by decide +kernel
theorem fit6 : fits Ls 6 62 62 8076 (tr 6) = true := by decide +kernel

def M : ℕ := 2 ^ 40 + 1

theorem pays : ∀ i ∈ [0, 1, 2, 4, 5, 6], (J i).B = KH * NS (lay i) ∧ 0 < nodes i + X i ∧ nodes i + X i - 1 < 2 ^ 16 ∧
    ((J i).R + M) * 10 ^ 10 ≤ SrN (lay i) * pwL 18446798701602677371 16 (nodes i + X i - 1) := by decide +kernel

theorem row60 : (∀ i < 4, tree i + X i = N i * (Next60.L i * (w i - 1)) + ShrincsGolfCandidate.S2795.Sheet.prf (N i) + (nodes i + X i)) ∧ ∀ i < 3, nodes (4 + i) = (2 ^ (4 + i) - 2) + 2 ^ (4 + i) := by decide +kernel

theorem pos60 : ∀ i < 7, 0 < hard2 (tr i) := by decide +kernel

def hc60 (i : ℕ) : ℕ := if i < 3 then mT i + HB i else mF + HB 3
theorem hc_le : (∀ i < 3, hc60 i ≤ 2097152) ∧ ∀ i < 3, hc60 (4 + i) ≤ 1048576 := by decide +kernel
theorem roots : (∀ i < 3, ∃ b l r, tr i = .join b (mT i) l r) ∧ ∀ i < 3, ∃ b l r, tr (4 + i) = .join b mF l r := by
  constructor <;> intro i hi <;> interval_cases i <;> exact ⟨_, _, _, rfl⟩

theorem pays3 : nodes 3 + X 3 < 2 ^ 15 ∧ 19216263881894133885 + 1 ≤ pwL 18446798701602677371 15 (nodes 3 + X 3) ∧
    nodes 3 + XK < 2 ^ 15 ∧ 27194625523983738041 + 1 ≤ pwL 18447261662779191439 15 (nodes 3 + XK) := by decide +kernel

theorem hc_rows : rows.getD 8 0 = hc60 4 + 1 ∧ rows.getD 9 0 = tree 0 + hc60 0 + 1 ∧ rows.getD 10 0 = tree 1 + hc60 1 + 1 ∧
    rows.getD 11 0 = tree 2 + hc60 2 + 1 ∧ rows.getD 15 0 = FS 64 + 1 + hc60 4 + 1 := by decide +kernel

end Next60.Cost

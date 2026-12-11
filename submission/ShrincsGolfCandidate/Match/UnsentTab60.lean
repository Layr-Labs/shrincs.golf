import ShrincsGolfCandidate.Match.Next60Num
import ShrincsGolfCandidate.Match.Unsent60Tab2

/-!
# Search costs of 2,760: the kernel checks on the sheet's trees (`UnsentTab60.lean`)

The numbers that `Unsent60Cost.lean` needs, apart from the tables of `Unsent60Tab1.lean` and `Unsent60Tab2.lean`. This file imports neither the `S2795.Pair*` nor the `S2795.Path*` tables.
* `fit0` to `fit6`: the rules of `Unsent60Tab2.lean` cover the trees `tr i` of the sheet (trees 0 to 3, few-time tops with 16, 32, 64 owners).
* `pays`: **the costs `X 0` to `X 2` and `X 4` to `X 6` pay for lists, offers (the factor `Sr`), short lists and twins**; `pays3`: the same for `X 3` and `XK` at the top tree.
* `row60`, `hc_rows`: `nodes`, `X` and the hard caps are those of `rows` (row 8 is `HB 3 + mF + 1`).
-/

set_option maxRecDepth 100000

namespace Next60.Cost

open ShrincsGolfCandidate.Match (Shp)
open ShrincsGolfCandidate.Match.Cost

/-- Layer whose message hash takes the pairs of tree `i`; calls for one value per node. -/
def lay : ℕ → ℕ | 0 => 1 | 1 => 2 | 2 => 3 | _ => 0
def nodes : ℕ → ℕ | 4 => 30 | 5 => 62 | 6 => 126 | i => Next60.N i - 2

/-- Root bits, kinds of the two halves, equal list lengths of at most `C`. -/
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

theorem fit0 : fits L 6 7 7 8054 (tr 0) = true := by decide +kernel
theorem fit1 : fits L 6 14 20 8265 (tr 1) = true := by decide +kernel
theorem fit2 : fits L 5 26 26 7171 (tr 2) = true := by decide +kernel
theorem fit3 : fits L 19 33 42 7183 (tr 3) = true ∧ fits Lk 19 7 16 7183 (tr 3) = true := by decide +kernel
theorem fit4 : fits L 6 45 45 6761 (tr 4) = true := by decide +kernel
theorem fit5 : fits L 6 48 48 6761 (tr 5) = true := by decide +kernel
theorem fit6 : fits L 6 52 52 6761 (tr 6) = true := by decide +kernel
/-- Room for short lists and twins, over `S`. -/
def M : ℕ := 2 ^ 40 + 1

/-- **The cost of the sheet pays for lists, offers, short lists and twins.** -/
theorem pays : ∀ i ∈ [0, 1, 2, 4, 5, 6], (J i).B = KH * NS (lay i) ∧ 0 < nodes i + X i ∧ nodes i + X i - 1 < 2 ^ 15 ∧
    ((J i).R + M) * 10 ^ 10 ≤ SrN (lay i) * pwL 18446798701602677371 15 (nodes i + X i - 1) := by decide +kernel

/-- `nodes` and `X` are those of `rows`; a tree has `N - 2` nodes besides its leaves, a few-time top with `u` owners `2 u - 2`. -/
theorem row60 : (∀ i < 4, tree i + X i = N i * (Next60.L i * (w i - 1) + 2) + ShrincsGolfCandidate.S2795.Sheet.prf (N i) + (nodes i + X i)) ∧ ∀ i < 3, nodes (4 + i) = (2 ^ (4 + i) - 2) + 2 ^ (4 + i) := by decide +kernel

theorem pos60 : ∀ i < 7, 0 < hard2 (tr i) := by decide +kernel
/-- Most calls of a search with offers. -/
def hc60 (i : ℕ) : ℕ := if i < 3 then mT i + HB i else mF + HB 3
theorem hc_le : (∀ i < 3, hc60 i ≤ 2097152) ∧ ∀ i < 3, hc60 (4 + i) ≤ 1048576 := by decide +kernel
theorem roots : (∀ i < 3, ∃ b l r, tr i = .join b (mT i) l r) ∧ ∀ i < 3, ∃ b l r, tr (4 + i) = .join b mF l r := by
  constructor <;> intro i hi <;> interval_cases i <;> exact ⟨_, _, _, rfl⟩

/-- The hard caps are those of `rows`: `HB 3 + mF + 1` for the few-time tops (row 8), `HB l + mT l + 1` for tree `l` (rows 9 to 11, with the leaves). -/
theorem hc_rows : (∀ s < 3, hc60 (4 + s) + 1 = HB 3 + mF + 1) ∧ ∀ l < 3, hc60 l + 1 = HB l + mT l + 1 := by decide +kernel

theorem pays3 : nodes 3 + X 3 < 2 ^ 15 ∧ nodes 3 + XK < 2 ^ 15 ∧ Nat.ble (19164712031269060826 + 1) (pwL 18446798701602677371 15 (nodes 3 + X 3)) = true ∧
    Nat.ble (26511318555979273138 + 1) (pwL 18447261662779191444 15 (nodes 3 + XK)) = true ∧ hard2 (tr 3) ≤ 395263 ∧ 0 < hard2 (tr 3) := by decide +kernel


end Next60.Cost

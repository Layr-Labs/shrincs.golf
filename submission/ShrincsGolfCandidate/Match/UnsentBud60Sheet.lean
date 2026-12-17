import ShrincsGolfCandidate.Match.Next60Num
import ShrincsGolfCandidate.S2795.BudVNum

/-! # The fourteen powers of the 2,755 signing moment
Rows 1–3 and 8–10 distinguish the three owner counts on success and failure.
Rows 4–6 and 11–13 are the corresponding HT bounds.
-/

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000

namespace Next60.Bud

open ShrincsGolf
open ShrincsGolfCandidate.S2795.Budgets (zSign)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE pow_grid zSign_le)

/-- **Row `i` of the sheet**: `zSign ^ n ≤ z i` when `n` is the call count of the row. -/
theorem z_le {n : Nat} (i : Nat) (hi : i < 14) (hn : (ws.getD i (0, 0, 0, 0)).1 = n) : zSign ^ n ≤ qE (z i) := by
  have hl : i < ws.length := by rw [ws_n.2]; exact hi
  have h := List.all_eq_true.mp ws_ok (ws.getD i (0, 0, 0, 0)) (by rw [← List.getElem_eq_getD (h := hl)]; exact List.getElem_mem hl)
  obtain ⟨h1, h2⟩ := of_decide_eq_true h
  have key := pow_grid (2 ^ 14) _ _ _ _ (10 ^ 12) (by norm_num) (by norm_num) h1 h2
  rw [hn] at key
  refine key.trans (le_of_eq ?_)
  rw [qE, z]; norm_num

theorem n_top : (ws.getD 0 (0, 0, 0, 0)).1 = tree 3 + X 3 := by decide +kernel
theorem n_fs : ∀ s < 3, (ws.getD (1 + s) (0, 0, 0, 0)).1 = FS (2 ^ (4 + s)) + 1 + X (4 + s) := by decide +kernel
theorem n_zT : ∀ l < 3, (ws.getD (4 + l) (0, 0, 0, 0)).1 = tree l + X l := by decide +kernel
theorem n_op : (ws.getD 7 (0, 0, 0, 0)).1 = opC := by decide +kernel
theorem n_zC0 : ∀ s < 3, (ws.getD (8 + s) (0, 0, 0, 0)).1 =
    FS (2 ^ (4 + s)) + 1 + FB s + mF + 1 := by decide +kernel
theorem n_zC : ∀ l < 3, (ws.getD (11 + l) (0, 0, 0, 0)).1 =
    tree l + HB l + mT l + 1 := by decide +kernel

/-- The top tree: row 0. -/
theorem top_le : zSign ^ (tree 3 + X 3) ≤ qE (z 0) := z_le 0 (by decide) n_top
/-- The few-time tops with `2^(4+s)` owners, with their offers to the message hash of layer 0: rows 1 to 3. -/
theorem fs_le (s : Nat) (hs : s < 3) : zSign ^ (FS (2 ^ (4 + s)) + 1 + X (4 + s)) ≤ qE (z (1 + s)) := z_le (1 + s) (by omega) (n_fs s hs)
/-- Tree `l` with its search: rows 4 to 6. -/
theorem zT_le (l : Nat) (hl : l < 3) : zSign ^ (tree l + X l) ≤ qE (zT l) := z_le (4 + l) (by omega) (n_zT l hl)
/-- The opening of layer 3: row 7, `zT 3`. -/
theorem op_le : zSign ^ opC ≤ qE (zT 3) := z_le 7 (by decide) n_op
theorem zC0_le (s : Nat) (hs : s < 3) :
    zSign ^ (FS (2 ^ (4 + s)) + 1 + FB s + mF + 1) ≤ qE (z (8 + s)) :=
  z_le (8 + s) (by omega) (n_zC0 s hs)
theorem zC_le (l : Nat) (hl : l < 3) :
    zSign ^ (tree l + HB l + mT l + 1) ≤ qE (z (11 + l)) :=
  z_le (11 + l) (by omega) (n_zC l hl)

/-- A cache hit needs at most one coefficient group and one saved leaf. -/
theorem sib_le (l : Nat) (hl : l < 3) : zSign ^ sibC l ≤ qE (zT l) := by
  have h : ∀ i < 3, sibC i ≤ tree i + X i := by decide +kernel
  exact (pow_le_pow_right₀ ShrincsGolfCandidate.S2795.Budgets.one_le_zSign (h l hl)).trans (zT_le l hl)

/-- `zSign ≤ ZR`: the rate of every power above. -/
theorem zSign_ZR : zSign ≤ qE ShrincsGolfCandidate.S2795.Sheet.ZR := zSign_le

end Next60.Bud

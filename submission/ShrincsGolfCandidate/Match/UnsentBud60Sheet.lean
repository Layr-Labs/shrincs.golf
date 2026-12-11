import ShrincsGolfCandidate.Match.Next60Num
import ShrincsGolfCandidate.S2795.BudVNum

/-!
# The rows of the 2,760 signing moment as powers of `zSign` (`UnsentBud60Sheet.lean`)

`Next60Num` checks `ws`, `ab` and `U` as numbers: `ws_ok` (`z^n ≤ s/10^12 * 2^i` on the grid `2^-14`), `ws_n` (the calls are `rows`), `affine` (the `k i` from `ab`), `level`
and `moment` (the potential `U`). Here the rows become bounds on `zSign ^ calls`, in the form that the signer's loop reads (as `UnsentBudSheet.zq_le` for 2,762):
* `top_le`: the top tree, `tree 3 + X 3`; `fs_le`: the few-time tops with `2^(4+s)` owners, `FS + 1 + X (4+s)`;
* `zT_le`, `op_le`: trees 0 to 2 with their searches, `tree l + X l`, and the opening of layer 3;
* `zC0_le`, `zC_le`: most calls of a failed search: few-time top with offers `HB 3 + mF + 1` (row 8), tree `l` with `HB l + mT l + 1`;
* `sib_le`, `fo_le`: sibling leaves, and a few-time top searched again below an old leaf of layer 1.
`Sr` is a factor, not a power: the offers to the message hash of layer `l` (`Sr_ok`).
-/

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000

namespace Next60.Bud

open ShrincsGolf
open ShrincsGolfCandidate.S2795.Budgets (zSign)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE pow_grid zSign_le)

/-- **Row `i` of the sheet**: `zSign ^ n ≤ z i` when `n` is the call count of the row. -/
theorem z_le {n : Nat} (i : Nat) (hi : i < 16) (hn : (ws.getD i (0, 0, 0, 0)).1 = n) : zSign ^ n ≤ qE (z i) := by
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
theorem n_zC0 : (ws.getD 8 (0, 0, 0, 0)).1 = HB 3 + mF + 1 := by decide +kernel
theorem n_zC : ∀ l < 3, (ws.getD (9 + l) (0, 0, 0, 0)).1 = tree l + HB l + mT l + 1 := by decide +kernel
theorem n_sib : ∀ l < 3, (ws.getD (12 + l) (0, 0, 0, 0)).1 = sibC l := by decide +kernel
theorem n_fo : (ws.getD 15 (0, 0, 0, 0)).1 = FS 64 + 1 + HB 3 := by decide +kernel

/-- The top tree: row 0. -/
theorem top_le : zSign ^ (tree 3 + X 3) ≤ qE (z 0) := z_le 0 (by decide) n_top
/-- The few-time tops with `2^(4+s)` owners, with their offers to the message hash of layer 0: rows 1 to 3. -/
theorem fs_le (s : Nat) (hs : s < 3) : zSign ^ (FS (2 ^ (4 + s)) + 1 + X (4 + s)) ≤ qE (z (1 + s)) := z_le (1 + s) (by omega) (n_fs s hs)
/-- Tree `l` with its search: rows 4 to 6. -/
theorem zT_le (l : Nat) (hl : l < 3) : zSign ^ (tree l + X l) ≤ qE (zT l) := z_le (4 + l) (by omega) (n_zT l hl)
/-- The opening of layer 3: row 7, `zT 3`. -/
theorem op_le : zSign ^ opC ≤ qE (zT 3) := z_le 7 (by decide) n_op
/-- **Row 8**: a failed few-time top with offers makes at most `HB 3 + mF + 1` calls. -/
theorem zC0_le : zSign ^ (HB 3 + mF + 1) ≤ qE (zC 0) := z_le 8 (by decide) n_zC0
/-- A failed search in tree `l`, with all leaves of the tree: rows 9 to 11. -/
theorem zC_le (l : Nat) (hl : l < 3) : zSign ^ (tree l + HB l + mT l + 1) ≤ qE (zC (l + 1)) := by
  have e : zC (l + 1) = z (9 + l) := by unfold zC; congr 1; omega
  rw [e]; exact z_le (9 + l) (by omega) (n_zC l hl)
/-- Sibling leaves of layers 0 to 2: rows 12 to 14. -/
theorem sib_le (l : Nat) (hl : l < 3) : zSign ^ sibC l ≤ qE (sib l) := by
  have e : sib l = z (12 + l) := by interval_cases l <;> rfl
  rw [e]; exact z_le (12 + l) (by omega) (n_sib l hl)
/-- A few-time top searched again, with its hard cap: row 15. -/
theorem fo_le : zSign ^ (FS 64 + 1 + HB 3) ≤ qE (z 15) := z_le 15 (by decide) n_fo

/-- `zSign ≤ ZR`: the rate of every power above. -/
theorem zSign_ZR : zSign ≤ qE ShrincsGolfCandidate.S2795.Sheet.ZR := zSign_le

end Next60.Bud

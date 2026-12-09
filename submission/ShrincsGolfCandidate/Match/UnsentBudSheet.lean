import ShrincsGolfCandidate.Match.UnsentBudSign
import ShrincsGolfCandidate.Match.UnsentFail

/-!
# The signing moment of 2,762 (`UnsentBudSheet.lean`)

`nums`: the costs that `UnsentTab4.lean` proves, and the failure chance `φ` of the joint searches: `2 ^ -htB` and 14 skipped words. `phi_ok`: short lists, twins and refused words fit into it.
`sheet`: the arithmetic of the signing moment, with 3,135 calls to spare. `sign_of`: the signer, from the cost tables alone.
Generated.
-/

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000

namespace ShrincsGolfCandidate.S2769.BudU

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Budgets (zSign V)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE pow_grid)
open ShrincsGolfCandidate.S2795.Sheet (FS slot ZR)
open Match2769 (tree npos Z Z1 Z3 acc)

def phi : Nat → ℚ | 0 => 1 / 2 ^ 23 + (22417 / 10 ^ 7) ^ 14 | 1 => 1 / 2 ^ 28 + (4098 / 10 ^ 7) ^ 14 | _ => 1 / 2 ^ 34 + (22417 / 10 ^ 7) ^ 14
def nums : Nums where
  X := 8656
  XK := 8677
  F := fun s => [8600, 10188, 11655].getD s 0
  Y := fun l => [86897, 76595, 82921].getD l 0
  φ := phi

theorem phi_eq : ∀ l < 3, phi l = 1 / 2 ^ Match2769.B (l + 1) + (Match2769.q (l + 1) / 10 ^ 7) ^ 14 := by decide +kernel

/-- **Failure of a joint search**: the hypothesis `hφ` of `V_signIdeal_le`. -/
theorem phi_ok (l : Nat) (hl : l < 3) : ENNReal.ofReal (Signer.eU l) + qE (1 - hit (l + 1)) ^ mTop l ≤ qE (nums.φ l) := by
  have h := CapU.law_le hl
  rw [CapU.rho_hit (by omega)] at h
  refine h.trans (le_of_eq ?_)
  change _ = qE (phi l)
  rw [phi_eq l hl]
  exact congrArg ENNReal.ofReal (S2769.Tail.pR_eq (l + 1)).symm

/-- Calls `n`, and `z^n ≤ s/10^12 * 2^i` on the grid `2^-14`. -/
def wz : List (Nat × Nat × Nat × Nat) := [(394806, 1, 11252, 1609672931911), (816023, 3, 7969, 1400934165282), (870347, 3, 11771, 1645407385465), (880006, 3, 12448, 1693215528731), (974491, 4, 2677, 1119916455812), (1120, 0, 79, 1003347792754), (623523, 2, 10878, 1584404198875), (931, 0, 66, 1002796120741), (658739, 2, 13343, 1758556990416), (967903, 4, 2216, 1098286088982), (653832, 2, 13000, 1733222693323), (1597277, 6, 13503, 1770501069048), (1972242, 8, 6982, 1343640755091), (2020471, 8, 10358, 1549929020619)]
theorem wz_ok : wz.all (fun x => decide (16 * x.1 * 2 ^ 14 ≤ (2 ^ 14 * x.2.1 + x.2.2.1) * BUDGET_SIGN ∧ 2 ^ x.2.2.1 * (10 ^ 12) ^ (2 ^ 14) ≤ x.2.2.2 ^ (2 ^ 14))) = true := by decide +kernel
def zq (i : Nat) : ℚ := let x := wz.getD i (0, 0, 0, 0); (x.2.2.2 : ℚ) / 10 ^ 12 * 2 ^ x.2.1

theorem zq_le {n : Nat} (i : Nat) (hi : i < 14) (hn : (wz.getD i (0, 0, 0, 0)).1 = n) : zSign ^ n ≤ qE (zq i) := by
  have hl : i < wz.length := hi
  have h := List.all_eq_true.mp wz_ok (wz.getD i (0, 0, 0, 0)) (by rw [← List.getElem_eq_getD (h := hl)]; exact List.getElem_mem hl)
  obtain ⟨h1, h2⟩ := of_decide_eq_true h
  have key := pow_grid (2 ^ 14) _ _ _ _ (10 ^ 12) (by norm_num) (by norm_num) h1 h2
  rw [hn] at key
  refine key.trans (le_of_eq ?_)
  rw [qE, zq]; norm_num

def kq (i : Nat) : ℚ := ([10028519907851, 417419, 880270426629756, 7268926627669, 118467064659].getD i 0 : Nat) / 10 ^ 10
def uq (j : Nat) : ℚ := ([20168703785, 20266580763, 20365412323, 20465212502, 20565995612, 20667776248, 20770569295, 20874389939, 20979253667, 21085176281, 21192173905, 21300262989, 21409460323, 21519783042, 21631248638, 21743874963, 21857680249, 21972683106, 22088902542, 22206357967, 22325069209, 22445056518, 22566340574, 22688939823, 22812305614, 22820448612, 1000000].getD j 1000000 : Nat) / 10 ^ 6
def sq : ℚ := 11630715540 / 10 ^ 10

theorem n_fs : ∀ s < 3, (wz.getD (1 + s) (0, 0, 0, 0)).1 = FS (2 ^ (4 + s)) + 1 + nums.F s := by decide +kernel
theorem n_tr : ∀ l < 3, (wz.getD (8 + l) (0, 0, 0, 0)).1 = sibC (l + 1) + (lvsC l + ((htN l - 2) + nums.Y l + 1)) := by decide +kernel
theorem n_hd : ∀ l < 3, (wz.getD (11 + l) (0, 0, 0, 0)).1 = sibC (l + 1) + (lvsC l + (capU l + 1)) := by decide +kernel

/-- **The sheet.** -/
def sheet : Sheet nums where
  HF := 106140
  sk := 4098
  top := zq 0
  fo := zq 4
  sb := zq 5
  ct := zq 6
  op := zq 7
  sr := sq
  fs s := zq (1 + s)
  tr l := zq (8 + l)
  hd l := zq (11 + l)
  k := kq
  u := uq
  HF_ok := by decide +kernel
  top_le := zq_le 0 (by decide) (by decide +kernel)
  fs_le s hs := zq_le (1 + s) (by omega) (n_fs s hs)
  fo_le := zq_le 4 (by decide) (by decide +kernel)
  sb_le := zq_le 5 (by decide) (by decide +kernel)
  ct_le := zq_le 6 (by decide) (by decide +kernel)
  op_le := zq_le 7 (by decide) (by decide +kernel)
  tr_le l hl := zq_le (8 + l) (by omega) (n_tr l hl)
  hd_le l hl := zq_le (11 + l) (by omega) (n_hd l hl)
  sr_ok := by decide +kernel
  sk_ok := by decide +kernel
  miss := by decide +kernel
  one := by decide +kernel
  one' := by decide +kernel
  k_nn := by decide +kernel
  k0 := by decide +kernel
  k1 := by decide +kernel
  k2 := by decide +kernel
  k3 := by decide +kernel
  k4 := by decide +kernel
  u_one := by decide +kernel
  level := by decide +kernel
  moment := by decide +kernel

/-- **The signer with the searches `S` and `U`**: only the cost tables are left. -/
theorem sign_of {S : SearchFn} {U : WordFn} (hS : LinkS S) (hU : LinkU U) (T : Tables S U nums) (sk : SecretKey) (msg : Message) : V zSign (signIdealS S U sk msg) ∅ ≤ 2 ^ 16 :=
  V_signIdealS_le (costs_of hS hU T phi_ok) sheet sk msg

end ShrincsGolfCandidate.S2769.BudU

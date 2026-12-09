import ShrincsGolfCandidate.Match.UnsentBudSign
import ShrincsGolfCandidate.Match.UnsentFail

/-!
# The signing moment of 2,761 (`UnsentBudSheet.lean`)

`nums`: the costs that `UnsentTab4.lean` proves, and the failure chances `φ` of the joint searches of trees 0 to 2 and `ψ` of the few-time joint search:
`2 ^ -htB` and 14 skipped words. `phi_ok`, `psi_ok`: short lists, twins and refused words fit into them.
`sheet`: the arithmetic of the signing moment, with 259 calls to spare. `sign_of`: the signer, from the cost tables alone.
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

def phi : Nat → ℚ | 0 => 1 / 2 ^ 23 + (112037 / 10 ^ 7) ^ 14 | 1 => 1 / 2 ^ 28 + (58263 / 10 ^ 7) ^ 14 | _ => 1 / 2 ^ 34 + (112037 / 10 ^ 7) ^ 14
def nums : Nums where
  X := 8656
  XK := 8677
  F := fun s => [67027, 68801, 70364].getD s 0
  Y := fun l => [86250, 75643, 82282].getD l 0
  φ := phi
  ψ := 1 / 2 ^ 19 + (60095 / 10 ^ 7) ^ 14

theorem phi_eq : ∀ l < 3, phi l = 1 / 2 ^ Match2769.B (l + 1) + (Match2769.q (l + 1) / 10 ^ 7) ^ 14 := by decide +kernel
theorem psi_eq : nums.ψ = 1 / 2 ^ Match2769.B 0 + (Match2769.q 0 / 10 ^ 7) ^ 14 := by decide +kernel

/-- **Failure of a joint search**: the hypothesis `hφ` of `V_signIdeal_le`. -/
theorem phi_ok (l : Nat) (hl : l < 3) : ENNReal.ofReal (Signer.eU l) + qE (1 - hit (l + 1)) ^ mTop l ≤ qE (nums.φ l) := by
  have h := CapU.law_le hl
  rw [CapU.rho_hit (by omega)] at h
  refine h.trans (le_of_eq ?_)
  change _ = qE (phi l)
  rw [phi_eq l hl]
  exact congrArg ENNReal.ofReal (S2769.Tail.pR_eq (l + 1)).symm

/-- **Failure of the few-time joint search.** -/
theorem psi_ok : ENNReal.ofReal Signer.eF + qE (1 - hit 0) ^ mTop 4 ≤ qE nums.ψ := by
  have h := CapU.law_fts
  rw [CapU.rho_hit (by decide)] at h
  refine h.trans (le_of_eq ?_)
  rw [psi_eq]
  exact congrArg ENNReal.ofReal (S2769.Tail.pR_eq 0).symm

/-- Calls `n`, and `z^n ≤ s/10^12 * 2^i` on the grid `2^-14`. -/
def wz : List (Nat × Nat × Nat × Nat) := [(394390, 1, 11223, 1607699260850), (874451, 3, 12059, 1665578036212), (928961, 3, 15874, 1957309730418), (938716, 4, 173, 1007345847270), (1527336, 6, 8608, 1439323239307), (1588104, 6, 12861, 1723060244718), (1604936, 6, 14040, 1811184596550), (1119, 0, 79, 1003347792755), (930, 0, 66, 1002796120742), (657580, 2, 13262, 1752541056221), (965991, 4, 2082, 1092077464891), (652682, 2, 12919, 1727293426472), (1588631, 6, 12898, 1725759523001), (1956336, 8, 5869, 1281839233094), (2007935, 8, 9481, 1493476271769)]
theorem wz_ok : wz.all (fun x => decide (16 * x.1 * 2 ^ 14 ≤ (2 ^ 14 * x.2.1 + x.2.2.1) * BUDGET_SIGN ∧ 2 ^ x.2.2.1 * (10 ^ 12) ^ (2 ^ 14) ≤ x.2.2.2 ^ (2 ^ 14))) = true := by decide +kernel
def zq (i : Nat) : ℚ := let x := wz.getD i (0, 0, 0, 0); (x.2.2.2 : ℚ) / 10 ^ 12 * 2 ^ x.2.1

theorem zq_le {n : Nat} (i : Nat) (hi : i < 15) (hn : (wz.getD i (0, 0, 0, 0)).1 = n) : zSign ^ n ≤ qE (zq i) := by
  have hl : i < wz.length := hi
  have h := List.all_eq_true.mp wz_ok (wz.getD i (0, 0, 0, 0)) (by rw [← List.getElem_eq_getD (h := hl)]; exact List.getElem_mem hl)
  obtain ⟨h1, h2⟩ := of_decide_eq_true h
  have key := pow_grid (2 ^ 14) _ _ _ _ (10 ^ 12) (by norm_num) (by norm_num) h1 h2
  rw [hn] at key
  refine key.trans (le_of_eq ?_)
  rw [qE, zq]; norm_num

def kq (i : Nat) : ℚ := ([8515501899460, 245440, 134535402497428, 1121270465756, 140874814384, 980955201952].getD i 0 : Nat) / 10 ^ 10
def uq (j : Nat) : ℚ := ([20366481683, 20465318277, 20565118814, 20665897469, 20767668693, 20870447225, 20974248097, 21079086642, 21184978501, 21291939630, 21399986310, 21509135155, 21619403117, 21730807501, 21843365969, 21957096550, 22072017653, 22188148072, 22305507000, 22424114039, 22543989210, 22665152963, 22787626179, 22911427374, 23035987338, 23042686784, 1000000].getD j 1000000 : Nat) / 10 ^ 6

theorem n_fs : ∀ s < 3, (wz.getD (1 + s) (0, 0, 0, 0)).1 = FS (2 ^ (4 + s)) + 1 + (nums.F s + 1) := by decide +kernel
theorem n_fh : ∀ s < 3, (wz.getD (4 + s) (0, 0, 0, 0)).1 = FS (2 ^ (4 + s)) + 1 + (capF s + 1) := by decide +kernel
theorem n_tr : ∀ l < 3, (wz.getD (9 + l) (0, 0, 0, 0)).1 = sibC (l + 1) + (lvsC l + ((htN l - 2) + nums.Y l + 1)) := by decide +kernel
theorem n_hd : ∀ l < 3, (wz.getD (12 + l) (0, 0, 0, 0)).1 = sibC (l + 1) + (lvsC l + (capU l + 1)) := by decide +kernel

/-- **The sheet.** -/
def sheet : Sheet nums where
  top := zq 0
  sb := zq 7
  op := zq 8
  fs s := zq (1 + s)
  fh s := zq (4 + s)
  tr l := zq (9 + l)
  hd l := zq (12 + l)
  k := kq
  u := uq
  top_le := zq_le 0 (by decide) (by decide +kernel)
  fs_le s hs := zq_le (1 + s) (by omega) (n_fs s hs)
  fh_le s hs := zq_le (4 + s) (by omega) (n_fh s hs)
  sb_le := zq_le 7 (by decide) (by decide +kernel)
  op_le := zq_le 8 (by decide) (by decide +kernel)
  tr_le l hl := zq_le (9 + l) (by omega) (n_tr l hl)
  hd_le l hl := zq_le (12 + l) (by omega) (n_hd l hl)
  one := by decide +kernel
  one' := by decide +kernel
  fh_le2 := by decide +kernel
  k_nn := by decide +kernel
  k0 := by decide +kernel
  k1 := by decide +kernel
  k2 := by decide +kernel
  k3 := by decide +kernel
  k4 := by decide +kernel
  k5 := by decide +kernel
  u_one := by decide +kernel
  level := by decide +kernel
  moment := by decide +kernel

/-- **The signer with the searches `S`, `U` and `UF`**: only the cost tables are left. -/
theorem sign_of {S : SearchFn} {U UF : WordFn} (hS : LinkS S) (hU : LinkU U) (hF : LinkF UF) (T : Tables S U UF nums) (sk : SecretKey) (msg : Message) : V zSign (signIdealS S U UF sk msg) ∅ ≤ 2 ^ 16 :=
  V_signIdealS_le (costs_of hS hU hF T phi_ok psi_ok) sheet sk msg

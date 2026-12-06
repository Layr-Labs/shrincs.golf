import ShrincsGolfCandidate.F5_2871.Machine.CommonHelpers
import ShrincsGolfCandidate.F5_2871.Machine.UnrankLCode
import ShrincsGolfCandidate.F5_2871.Machine.Divmod128
import ShrincsGolfCandidate.F5_2871.UnrankL

/-!
# n2868 a1: RV64IM rank-decode unranker, layout and table build (`Machine/UnrankLBuild.lean`, mver)

n2852 port (tt): ercument layers L2 (w 53, V 470; R 0x401a8, stride 4224) and L3 (w 69, V 526; R 0x4d228, stride 4864);
n2851: L2 V 469 (S₂ = 623), dpHi L2 0x4c5d8.
n2850 (tt): three tables, L01 (43, 22, 508; layers 0 and 1), L2 (53, 21, 624), L3 (69, 20, 834), at `DpData.ADDR_DP`
(layout constants from `F5_2871/DpData.lean`, re-exported here); `DpTablesAt` has no layer guard. The tables are verify
rodata (`DpData.getMem_dpBytes`); `wots_build_dp` (58 words) now runs in sign only.

Image-generic (`{image} {base}`) specifications of the two code lists in `Machine/UnrankLCode.lean`:
* `wotsBuildDp_spec`: `wots_build_dp` (58 words, no arguments) fills the count tables `cnt w k s` (`k ≤ rkB l`,
  `s ≤ htVerifyChains l`) of all layers in `[ADDR_DP, ADDR_DP_END)`, from a zero region (`DpZero`).
* `wotsUnrank_spec`: `wots_unrank` (entry of `UNRANKL_CODE`, 113 words) writes `UnrankL.unrankL l r` as dwords at
  `ADDR_WOTS_DIG` (no stack, no other memory).
Frozen interface: `strategy/shrincs/st1/n2868/frozen_a1.md` §5 (tt). Machine algorithm = the spec recursions
(`mitmFind`, `halfFind`, `half`) of `F5_2871/UnrankL.lean`.

Table layout (layer `l`): row `k`, entry `x` at `dpEnt l k x = dpR l + dpST l * k + 8 * x`; `dpST l ≥ 8 (V + 1 + w)`,
so the `w` dwords before every row start (pads) are never written and read `0`.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.UnrankL

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.UnrankL
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub
open ShrincsGolfCandidate.F5_2871.Machine.UnrankLCode
open ShrincsGolfCandidate.F5_2871.Machine.Divmod128
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Wire
open ShrincsGolfCandidate.F5_2871.DpData

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ## §0 Layout, layer constants, `cnt` facts -/

theorem WOTS_BUILD_DP_CODE_length : WOTS_BUILD_DP_CODE.length = 58 := rfl

export ShrincsGolfCandidate.F5_2871.DpData (ADDR_DP ADDR_DP_END ADDR_DP_toNat dpLo dpR dpST dpHi dpEnt)

/-- Last entry computed for row `k`: `min (k (w - 1)) V`. -/
def dpLim (l : Fin 4) (k : Nat) : Nat := min (k * (htW l - 1)) (htVerifyChains l)

/-- The three tables' constants (machine layout included); layers 0 and 1 share the L01 table. -/
theorem layerC (l : Fin 4) :
    (l.val = 2 ∧ htW l = 53 ∧ rkA l = 10 ∧ rkB l = 11 ∧ htVerifyChains l = 468 ∧ htL l = 21 ∧
      dpLo l = 0xFE60E8 ∧ dpR l = 0xFE6290 ∧ dpST l = 4224 ∧ dpHi l = 0xFF26B8) ∨
    (l.val = 3 ∧ htW l = 69 ∧ rkA l = 10 ∧ rkB l = 10 ∧ htVerifyChains l = 526 ∧ htL l = 20 ∧
      dpLo l = 0xFF2890 ∧ dpR l = 0xFF2AB8 ∧ dpST l = 4864 ∧ dpHi l = 0xFFF930) ∨
    (l.val < 2 ∧ htW l = 43 ∧ rkA l = 11 ∧ rkB l = 11 ∧ htVerifyChains l = 416 ∧ htL l = 22 ∧
      dpLo l = 0xFDB190 ∧ dpR l = 0xFDB2E8 ∧ dpST l = 3712 ∧ dpHi l = 0xFE5F70) := by
  fin_cases l
  · right; right; decide
  · right; right; decide
  · left; decide
  · right; left; decide

/-- `DpData`'s per-layer parameters are the layer's (`w`, `rkB`, `V`). -/
theorem dpParams (l : Fin 4) : dpW l = htW l ∧ dpB l = rkB l ∧ dpV l = htVerifyChains l := by
  fin_cases l <;> decide

/-- `cnt w k s = 0` above the maximal sum `k (w - 1)`. -/
theorem cnt_eq_zero_of_gt (w : Nat) : ∀ (k s : Nat), k * (w - 1) < s → cnt w k s = 0 := by
  intro k
  induction k with
  | zero => intro s hs; simp [cnt]; omega
  | succ k ih =>
    intro s hs
    simp only [cnt]
    apply Finset.sum_eq_zero
    intro d hd
    have hdw := Finset.mem_range.mp hd
    split_ifs with hds
    · exact ih (s - d) (by rw [Nat.succ_mul] at hs; omega)
    · rfl

/-- All table entries fit a dword (`cnt_lt_two64`, frozen spec fact). -/
theorem cnt_lt64 (l : Fin 4) (k s : Nat) (hk : k ≤ rkB l) : cnt (htW l) k s < 2 ^ 64 :=
  cnt_lt_two64 l k s hk

/-! ### The build invariant: memory of the layer-`l` region as a function of progress `(k, i)` -/

/-- Expected dword at address `a` of the layer-`l` region after rows `< k` and entries `< i` of row `k`. -/
def tabVal (l : Fin 4) (k i a : Nat) : Nat :=
  if dpR l ≤ a ∧ (a - dpR l) % 8 = 0 then
    if (a - dpR l) % dpST l / 8 ≤ htVerifyChains l ∧
        ((a - dpR l) / dpST l < k ∨ ((a - dpR l) / dpST l = k ∧ (a - dpR l) % dpST l / 8 < i)) then
      cnt (htW l) ((a - dpR l) / dpST l) ((a - dpR l) % dpST l / 8)
    else 0
  else 0

def TabAt (l : Fin 4) (k i : Nat) (s : MachineState) : Prop :=
  ∀ a : Word, dpLo l ≤ a.toNat → a.toNat < dpHi l → s.getMem a = BitVec.ofNat 64 (tabVal l k i a.toNat)

theorem tabVal_ent (l : Fin 4) (k i j x : Nat) (hx : x ≤ htVerifyChains l) :
    tabVal l k i (dpEnt l j x) = if j < k ∨ (j = k ∧ x < i) then cnt (htW l) j x else 0 := by
  have key : ∀ (R ST : Nat), 8 * (x + 1) ≤ ST → ST % 8 = 0 → dpR l = R → dpST l = ST →
      tabVal l k i (dpEnt l j x) = if j < k ∨ (j = k ∧ x < i) then cnt (htW l) j x else 0 := by
    intro R ST hST h8 hR hS
    have hoff : dpEnt l j x - dpR l = ST * j + 8 * x := by unfold dpEnt; rw [hR, hS]; omega
    have hle : dpR l ≤ dpEnt l j x := by unfold dpEnt; omega
    have hST0 : 0 < ST := by omega
    have e1 : (ST * j + 8 * x) % 8 = 0 := by
      have : ST * j % 8 = 0 := by rw [Nat.mul_mod, h8, Nat.zero_mul, Nat.zero_mod]
      omega
    have e2 : (ST * j + 8 * x) / ST = j := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hST0, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have e3 : (ST * j + 8 * x) % ST / 8 = x := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega
    unfold tabVal
    rw [hoff, hS, e1, e2, e3, if_pos ⟨hle, rfl⟩]
    simp only [hx, true_and]
  rcases layerC l with ⟨_, _, _, _, hV, _, _, hR, hS, _⟩ | ⟨_, _, _, _, hV, _, _, hR, hS, _⟩ |
      ⟨_, _, _, _, hV, _, _, hR, hS, _⟩
  · exact key 0xFE6290 4224 (by omega) (by decide) hR hS
  · exact key 0xFF2AB8 4864 (by omega) (by decide) hR hS
  · exact key 0xFDB2E8 3712 (by omega) (by decide) hR hS


theorem tabVal_step (l : Fin 4) (k i a : Nat) (hi : i ≤ htVerifyChains l) :
    tabVal l k (i + 1) a = if a = dpEnt l k i then cnt (htW l) k i else tabVal l k i a := by
  by_cases ha : a = dpEnt l k i
  · subst ha; rw [if_pos rfl, tabVal_ent l _ _ _ _ hi]; simp
  · rw [if_neg ha]
    unfold dpEnt at ha
    rcases layerC l with ⟨_, hW, _, _, hV, _, _, hR, hS, _⟩ | ⟨_, hW, _, _, hV, _, _, hR, hS, _⟩ | ⟨_, hW, _, _, hV, _, _, hR, hS, _⟩ <;>
    · unfold tabVal; simp only [hR, hS, hV] at ha hi ⊢
      split_ifs <;> first | rfl | omega

theorem tabVal_row (l : Fin 4) (k a : Nat) :
    tabVal l k (dpLim l k + 1) a = tabVal l (k + 1) 0 a := by
  unfold dpLim
  rcases layerC l with ⟨_, hW, _, _, hV, _, _, hR, hS, _⟩ | ⟨_, hW, _, _, hV, _, _, hR, hS, _⟩ | ⟨_, hW, _, _, hV, _, _, hR, hS, _⟩ <;>
  · unfold tabVal; simp only [hR, hS, hV, hW]
    split_ifs <;> first
      | rfl
      | omega
      | (rw [cnt_eq_zero_of_gt _ _ _ (by omega)])
      | (rw [cnt_eq_zero_of_gt _ _ _ (by omega)]; rfl)

/-- The "minus `w`" read of the window: row `k`, entry `x - w` (a pad dword when `x < w`). -/
theorem tabVal_back (l : Fin 4) (k i x : Nat) (hx : x ≤ htVerifyChains l) :
    tabVal l (k + 1) i (dpEnt l k x - 8 * htW l) =
      if htW l ≤ x then cnt (htW l) k (x - htW l) else 0 := by
  by_cases hwx : htW l ≤ x
  · rw [if_pos hwx, show dpEnt l k x - 8 * htW l = dpEnt l k (x - htW l) by unfold dpEnt; omega,
      tabVal_ent l _ _ _ _ (by omega), if_pos (Or.inl (by omega))]
  · rw [if_neg hwx]
    unfold dpEnt
    rcases layerC l with ⟨_, hW, _, _, hV, _, _, hR, hS, _⟩ | ⟨_, hW, _, _, hV, _, _, hR, hS, _⟩ | ⟨_, hW, _, _, hV, _, _, hR, hS, _⟩ <;>
    · unfold tabVal; simp only [hR, hS, hV, hW] at hx hwx ⊢
      split_ifs <;> first | rfl | omega

/-- Region bounds of the entries. -/
theorem dpEnt_bounds (l : Fin 4) (k x : Nat) (hk : k ≤ rkB l) (hx : x ≤ htVerifyChains l) :
    dpLo l + 8 * htW l ≤ dpEnt l k x ∧ dpEnt l k x + 8 ≤ dpHi l ∧ dpEnt l k x % 8 = 0 ∧
      dpLo l + 8 * htW l = dpR l ∧ 0xFDB190 ≤ dpLo l ∧ dpHi l ≤ ADDR_DP_END := by
  unfold dpEnt
  rcases layerC l with ⟨_, hW, _, hB, hV, _, hLo, hR, hS, hHi⟩ | ⟨_, hW, _, hB, hV, _, hLo, hR, hS, hHi⟩ | ⟨_, hW, _, hB, hV, _, hLo, hR, hS, hHi⟩ <;>
  · rw [hB] at hk; rw [hV] at hx
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hW, hLo, hR, hS, hHi, ADDR_DP_END] <;> omega

theorem TabAt.read (l : Fin 4) {k i : Nat} {s : MachineState} (h : TabAt l k i s)
    (j x : Nat) (hj : j ≤ rkB l) (hx : x ≤ htVerifyChains l) :
    s.getMem (BitVec.ofNat 64 (dpEnt l j x)) =
      BitVec.ofNat 64 (if j < k ∨ (j = k ∧ x < i) then cnt (htW l) j x else 0) := by
  obtain ⟨h1, h2, _⟩ := dpEnt_bounds l j x hj hx
  have hlt : dpEnt l j x < 2 ^ 64 := by have := (dpEnt_bounds l j x hj hx).2.2.2.2.2; unfold ADDR_DP_END at this; omega
  rw [h (BitVec.ofNat 64 (dpEnt l j x)) (by rw [bv_ofNat_toNat_of_lt hlt]; omega)
    (by rw [bv_ofNat_toNat_of_lt hlt]; omega), bv_ofNat_toNat_of_lt hlt, tabVal_ent l _ _ _ _ hx]

theorem TabAt.read_back (l : Fin 4) {k i : Nat} {s : MachineState} (h : TabAt l (k + 1) i s)
    (x : Nat) (hk : k ≤ rkB l) (hx : x ≤ htVerifyChains l) :
    s.getMem (BitVec.ofNat 64 (dpEnt l k x - 8 * htW l)) =
      BitVec.ofNat 64 (if htW l ≤ x then cnt (htW l) k (x - htW l) else 0) := by
  obtain ⟨h1, h2, _, _, _, hE⟩ := dpEnt_bounds l k x hk hx
  have hlt : dpEnt l k x - 8 * htW l < 2 ^ 64 := by unfold ADDR_DP_END at hE; omega
  rw [h (BitVec.ofNat 64 (dpEnt l k x - 8 * htW l)) (by rw [bv_ofNat_toNat_of_lt hlt]; omega)
    (by rw [bv_ofNat_toNat_of_lt hlt]; omega), bv_ofNat_toNat_of_lt hlt, tabVal_back l _ _ _ hx]

theorem TabAt.write (l : Fin 4) {k i : Nat} {s t : MachineState} (h : TabAt l k i s)
    (hk : k ≤ rkB l) (hi : i ≤ htVerifyChains l)
    (ht : ∀ a, t.getMem a = if a = BitVec.ofNat 64 (dpEnt l k i) then BitVec.ofNat 64 (cnt (htW l) k i)
      else s.getMem a) : TabAt l k (i + 1) t := by
  intro a h1 h2
  have hlt : dpEnt l k i < 2 ^ 64 := by
    have := (dpEnt_bounds l k i hk hi).2.2.2.2.2; have := (dpEnt_bounds l k i hk hi).2.1
    unfold ADDR_DP_END at *; omega
  rw [ht a, tabVal_step l _ _ _ hi]
  by_cases ha : a = BitVec.ofNat 64 (dpEnt l k i)
  · rw [if_pos ha, if_pos (by rw [ha, bv_ofNat_toNat_of_lt hlt])]
  · rw [if_neg ha, if_neg (fun he => ha (by apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_toNat_of_lt hlt]; exact he)),
      h a h1 h2]

theorem TabAt.row (l : Fin 4) {k : Nat} {s : MachineState} (h : TabAt l k (dpLim l k + 1) s) :
    TabAt l (k + 1) 0 s := fun a h1 h2 => by rw [h a h1 h2, tabVal_row l]

theorem TabAt.of_getMem_eq {l : Fin 4} {k i : Nat} {s t : MachineState} (h : TabAt l k i s)
    (heq : ∀ a : Word, dpLo l ≤ a.toNat → a.toNat < dpHi l → t.getMem a = s.getMem a) : TabAt l k i t :=
  fun a h1 h2 => (heq a h1 h2).trans (h a h1 h2)

/-! ### `DpZero` (build precondition) and `DpTablesAt` (frozen interface) -/

/-- The table region reads zero (true at program start; never written before the build). -/
def DpZero (s : MachineState) : Prop :=
  ∀ a : Word, ADDR_DP.toNat ≤ a.toNat → a.toNat < ADDR_DP_END → s.getMem a = 0#64

theorem DpZero.of_getMem_eq {s t : MachineState} (h : DpZero s)
    (heq : ∀ a : Word, ADDR_DP.toNat ≤ a.toNat → a.toNat < ADDR_DP_END → t.getMem a = s.getMem a) : DpZero t :=
  fun a h1 h2 => (heq a h1 h2).trans (h a h1 h2)

theorem DpZero.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} (h : DpZero s)
    (hm : MemEqOutside ranges s t)
    (hd : ∀ rng ∈ ranges, rng.2 ≤ ADDR_DP.toNat ∨ ADDR_DP_END ≤ rng.1) : DpZero t :=
  h.of_getMem_eq fun a h1 h2 => hm a fun rng hrng => by rcases hd rng hrng with h | h <;> omega

theorem TabAt.of_zero (l : Fin 4) {s : MachineState} (h : DpZero s) : TabAt l 0 0 s := by
  intro a h1 h2
  obtain ⟨_, _, _, _, hb1, hb2⟩ := dpEnt_bounds l 0 0 (Nat.zero_le _) (Nat.zero_le _)
  rw [h a (le_trans hb1 h1) (lt_of_lt_of_le h2 hb2)]
  have hz : tabVal l 0 0 a.toNat = 0 := by
    unfold tabVal
    split_ifs with h3 h4
    · rcases h4 with ⟨_, h | ⟨_, h⟩⟩ <;> exact absurd h (Nat.not_lt_zero _)
    · rfl
    · rfl
  rw [hz]

/-- All count tables are in place: row `k ≤ rkB l`, entry `x ≤ V` of every layer `l` (n2850: no guard). -/
def DpTablesAt (s : MachineState) : Prop :=
  ∀ l : Fin 4, ∀ k x, k ≤ rkB l → x ≤ htVerifyChains l →
    s.getMem (BitVec.ofNat 64 (dpEnt l k x)) = BitVec.ofNat 64 (cnt (htW l) k x)

theorem DpTablesAt.of_getMem_eq {s t : MachineState} (h : DpTablesAt s)
    (heq : ∀ a : Word, ADDR_DP.toNat ≤ a.toNat → a.toNat < ADDR_DP_END → t.getMem a = s.getMem a) :
    DpTablesAt t := by
  intro l k x hk hx
  obtain ⟨h1, h2, _, _, h5, h6⟩ := dpEnt_bounds l k x hk hx
  have hlt : dpEnt l k x < 2 ^ 64 := by unfold ADDR_DP_END at h6; omega
  rw [heq _ (by rw [bv_ofNat_toNat_of_lt hlt, ADDR_DP_toNat]; omega)
    (by rw [bv_ofNat_toNat_of_lt hlt]; unfold ADDR_DP_END at h6 ⊢; omega)]
  exact h l k x hk hx

theorem DpTablesAt.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} (h : DpTablesAt s)
    (hm : MemEqOutside ranges s t)
    (hd : ∀ rng ∈ ranges, rng.2 ≤ ADDR_DP.toNat ∨ ADDR_DP_END ≤ rng.1) : DpTablesAt t :=
  h.of_getMem_eq fun a h1 h2 => hm a fun rng hrng => by rcases hd rng hrng with h | h <;> omega

theorem TabAt.final (l : Fin 4) {s : MachineState} (h : TabAt l (rkB l + 1) 0 s) :
    ∀ k x, k ≤ rkB l → x ≤ htVerifyChains l →
      s.getMem (BitVec.ofNat 64 (dpEnt l k x)) = BitVec.ofNat 64 (cnt (htW l) k x) := by
  intro k x hk hx
  rw [h.read l k x hk hx, if_pos (Or.inl (by omega))]


/-! ## §1 `wots_build_dp` -/

/-- Registers clobbered by `wots_build_dp` (no stack, no `ra`). -/
def wotsBuildDpClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

private def bdBlk0    : List (BitVec 32) := (WOTS_BUILD_DP_CODE.drop 0).take 1
private def bdBlkSel1 : List (BitVec 32) := (WOTS_BUILD_DP_CODE.drop 1).take 1
private def bdBlkP01  : List (BitVec 32) := (WOTS_BUILD_DP_CODE.drop 2).take 9
private def bdBlkSel2 : List (BitVec 32) := (WOTS_BUILD_DP_CODE.drop 11).take 2
private def bdBlkP2   : List (BitVec 32) := (WOTS_BUILD_DP_CODE.drop 13).take 9
private def bdBlkP3   : List (BitVec 32) := (WOTS_BUILD_DP_CODE.drop 22).take 8
private def bdBlkGo   : List (BitVec 32) := (WOTS_BUILD_DP_CODE.drop 30).take 3
private def bdBlkRow  : List (BitVec 32) := (WOTS_BUILD_DP_CODE.drop 33).take 2
private def bdBlkRowV : List (BitVec 32) := (WOTS_BUILD_DP_CODE.drop 35).take 1
private def bdBlkLim  : List (BitVec 32) := (WOTS_BUILD_DP_CODE.drop 36).take 6
private def bdBlkLoop : List (BitVec 32) := (WOTS_BUILD_DP_CODE.drop 42).take 9
private def bdBlkNext : List (BitVec 32) := (WOTS_BUILD_DP_CODE.drop 51).take 3
private def bdBlkGrp  : List (BitVec 32) := (WOTS_BUILD_DP_CODE.drop 54).take 3

shrincs_block bdSym0    := symRun {} bdBlk0    0x1000#64 4
shrincs_block bdSymSel1 := symRun {} bdBlkSel1 0x1000#64 4
shrincs_block bdSymP01  := symRun {} bdBlkP01  0x1000#64 12
shrincs_block bdSymSel2 := symRun {} bdBlkSel2 0x1000#64 4
shrincs_block bdSymP2   := symRun {} bdBlkP2   0x1000#64 12
shrincs_block bdSymP3   := symRun {} bdBlkP3   0x1000#64 12
shrincs_block bdSymGo   := symRun {} bdBlkGo   0x1000#64 6
shrincs_block bdSymRow  := symRun {} bdBlkRow  0x1000#64 4
shrincs_block bdSymRowV := symRun {} bdBlkRowV 0x1000#64 4
shrincs_block bdSymLim  := symRun {} bdBlkLim  0x1000#64 8
shrincs_block bdSymLoop := symRun {} bdBlkLoop 0x1000#64 12
shrincs_block bdSymNext := symRun {} bdBlkNext 0x1000#64 6
shrincs_block bdSymGrp  := symRun {} bdBlkGrp  0x1000#64 6

private theorem bdIndep0    : allPcIndep bdBlk0    = true := by decide
private theorem bdIndepSel1 : allPcIndep bdBlkSel1 = true := by decide
private theorem bdIndepP01  : allPcIndep bdBlkP01  = true := by decide
private theorem bdIndepSel2 : allPcIndep bdBlkSel2 = true := by decide
private theorem bdIndepP2   : allPcIndep bdBlkP2   = true := by decide
private theorem bdIndepP3   : allPcIndep bdBlkP3   = true := by decide
private theorem bdIndepGo   : allPcIndep bdBlkGo   = true := by decide
private theorem bdIndepRow  : allPcIndep bdBlkRow  = true := by decide
private theorem bdIndepRowV : allPcIndep bdBlkRowV = true := by decide
private theorem bdIndepLim  : allPcIndep bdBlkLim  = true := by decide
private theorem bdIndepLoop : allPcIndep bdBlkLoop = true := by decide
private theorem bdIndepNext : allPcIndep bdBlkNext = true := by decide
private theorem bdIndepGrp  : allPcIndep bdBlkGrp  = true := by decide

private theorem bdSub {image : Image} {base : Word} (hcode : CodeAt image base WOTS_BUILD_DP_CODE) (idx len : Nat) (blk : List (BitVec 32))
    (h : (WOTS_BUILD_DP_CODE.drop idx).take len = blk) (hb : idx + len ≤ 58) :
    CodeAt image (base + BitVec.ofNat 64 (4 * idx)) blk := by
  rw [← h]; exact CodeAt.sub hcode idx len (by rw [WOTS_BUILD_DP_CODE_length]; exact hb)

theorem accessValid_dp (a : Nat) (h1 : a + 8 ≤ ADDR_DP_END) (h2 : a % 8 = 0) :
    accessValid (BitVec.ofNat 64 a) 8 = true := by
  have hlt : a < 2 ^ 64 := by unfold ADDR_DP_END at h1; omega
  apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt hlt]
  · simp only [MEMORY_BYTES]; unfold ADDR_DP_END at h1; omega
  · exact h2

/-- Sum bound used for the window update (`2 w^(B-1) < 2^64`; n2852: `2 · 53^11 ≥ 2^64`). -/
theorem cnt_add_lt64 (l : Fin 4) (k s k' s' : Nat) (hk : k ≤ rkB l) (hk' : k' ≤ rkB l) :
    cnt (htW l) k s + cnt (htW l) k' s' < 2 ^ 64 := by
  have hB1 : 1 ≤ rkB l := by rcases layerC l with ⟨_, _, _, hB, _⟩ | ⟨_, _, _, hB, _⟩ | ⟨_, _, _, hB, _⟩ <;> omega
  have h1 := cnt_le_pow_pred (htW l) (rkB l) k s (htW_pos l) hB1 hk
  have h2 := cnt_le_pow_pred (htW l) (rkB l) k' s' (htW_pos l) hB1 hk'
  have p3 : 2 * htW l ^ (rkB l - 1) < 2 ^ 64 := by
    rcases layerC l with ⟨_, hW, _, hB, _⟩ | ⟨_, hW, _, hB, _⟩ | ⟨_, hW, _, hB, _⟩ <;> rw [hW, hB] <;> norm_num
  omega

/-- Window update in the machine's wrap-around arithmetic. -/
theorem bd_window (l : Fin 4) (k i : Nat) (hk : k + 1 ≤ rkB l) :
    BitVec.ofNat 64 (if i = 0 then 0 else cnt (htW l) (k + 1) (i - 1)) + BitVec.ofNat 64 (cnt (htW l) k i) -
      BitVec.ofNat 64 (if htW l ≤ i then cnt (htW l) k (i - htW l) else 0) =
    BitVec.ofNat 64 (cnt (htW l) (k + 1) i) := by
  have hw : 0 < htW l := by rcases layerC l with ⟨_, hW, _⟩ | ⟨_, hW, _⟩ | ⟨_, hW, _⟩ <;> omega
  have hwin := cnt_window (htW l) k i hw
  have hlt := cnt_add_lt64 l (k + 1) i k (i - htW l) hk (by omega)
  have hlt2 := cnt_add_lt64 l (k + 1) (i - 1) k i hk (by omega)
  rw [bv_ofNat_add]
  by_cases hi0 : i = 0
  · subst hi0
    have hw0 : ¬ htW l ≤ 0 := by omega
    have e : cnt (htW l) (k + 1) 0 = cnt (htW l) k 0 := by simpa [hw0] using hwin
    rw [if_pos rfl, if_neg hw0, Nat.zero_add, show BitVec.ofNat 64 0 = (0 : Word) from rfl, sub_zero, e]
  · rw [if_neg hi0]
    rw [if_pos (show 0 < i by omega)] at hwin
    by_cases hwi : htW l ≤ i
    · rw [if_pos hwi] at hwin ⊢
      rw [bv_ofNat_sub (by omega) (by omega)]; congr 1; omega
    · rw [if_neg hwi] at hwin ⊢
      rw [show BitVec.ofNat 64 0 = (0 : Word) from rfl, sub_zero]; congr 1; omega

/-- Inner loop `[32..40]`: computes row `k + 1`, entries `i .. dpLim l (k+1)`. -/
private theorem bd_inner {image : Image} {base : Word}
    (hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 42)) bdBlkLoop)
    (l : Fin 4) (k : Nat) (hk : k + 1 ≤ rkB l) :
    ∀ (n i : Nat) (s : MachineState), n + i = dpLim l (k + 1) + 1 → 0 < n →
      s.pc = base + BitVec.ofNat 64 (4 * 42) →
      s.getReg .x6 = BitVec.ofNat 64 (dpEnt l k i) →
      s.getReg .x28 = BitVec.ofNat 64 (dpEnt l k i - 8 * htW l) →
      s.getReg .x29 = BitVec.ofNat 64 (dpEnt l (k + 1) i) →
      s.getReg .x7 = BitVec.ofNat 64 (dpEnt l k (dpLim l (k + 1))) →
      s.getReg .x30 = BitVec.ofNat 64 (if i = 0 then 0 else cnt (htW l) (k + 1) (i - 1)) →
      TabAt l (k + 1) i s →
      ∃ t, Steps image s (9 * n) (9 * n) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 51) ∧
        TabAt l (k + 1) (dpLim l (k + 1) + 1) t ∧
        RegsPreserved [.x6, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside [(dpLo l, dpHi l)] s t := by
  intro n
  induction n with
  | zero => intro _ _ _ h0; omega
  | succ m ih =>
    intro i s hni _ hpc h6 h28 h29 h7 h30 htab
    have hlimV : dpLim l (k + 1) ≤ htVerifyChains l := by unfold dpLim; omega
    have hiV : i ≤ htVerifyChains l := by omega
    obtain ⟨hb1, hb2, hb3, hb4, _, hb6⟩ := dpEnt_bounds l k i (by omega) hiV
    obtain ⟨hc1, hc2, hc3, _, _, _⟩ := dpEnt_bounds l (k + 1) i hk hiV
    have hw8 : 8 * htW l ≤ dpEnt l k i := by omega
    have hobl : bdSymLoop.res.obligs s := by
      simp only [Result.obligs, bdSymLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h6, h28, h29,
        BitVec.add_zero, and_true, true_and]
      refine ⟨?_, ?_, ?_⟩ <;> first
        | exact accessValid_dp _ (by omega) hb3
        | exact accessValid_dp _ (by omega) hc3
        | exact accessValid_dp _ (by omega) (by omega)
    have hst := symRun_reloc bdSymLoop bdIndepLoop hsub s hpc hobl
    set s1 := bdSymLoop.res.st.toState s (bdSymLoop.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 42) - 0x1000#64))
      with hs1
    have hreg : RegsPreserved [.x6, .x28, .x29, .x30, .x31] s s1 := SymState.regsPreserved (by decide) s _
    have hrd1 := htab.read l k i (by omega) hiV
    rw [if_pos (Or.inl (by omega))] at hrd1
    have hrd2 := htab.read_back l i (by omega) hiV
    have hacc : s1.getReg .x30 = BitVec.ofNat 64 (cnt (htW l) (k + 1) i) := by
      rw [hs1, SymState.toState_getReg]
      simp only [bdSymLoop.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h6, h28, h30, BitVec.add_zero, hrd1, hrd2]
      exact bd_window l k i hk
    have hmem1 : ∀ a, s1.getMem a = if a = BitVec.ofNat 64 (dpEnt l (k + 1) i)
        then BitVec.ofNat 64 (cnt (htW l) (k + 1) i) else s.getMem a := by
      intro a
      rw [hs1, SymState.toState_getMem]
      simp only [bdSymLoop.res, memEval, Addr.eval, E.eval, BinOp.eval, h6, h28, h29, h30, BitVec.add_zero, hrd1, hrd2,
        bd_window l k i hk]
    have htab1 : TabAt l (k + 1) (i + 1) s1 := htab.write l hk hiV hmem1
    have hframe : MemEqOutside [(dpLo l, dpHi l)] s s1 := fun a ha => by
      rw [hmem1 a, if_neg]; intro heq; subst heq
      have hlt : dpEnt l (k + 1) i < 2 ^ 64 := by unfold ADDR_DP_END at hb6; omega
      have := ha _ (List.mem_singleton_self _); rw [bv_ofNat_toNat_of_lt hlt] at this; omega
    have hnext : ∀ (P : Nat), P + 8 < 2 ^ 64 → BitVec.ofNat 64 P + 8#64 = BitVec.ofNat 64 (P + 8) := fun P _ => by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    have e6 : dpEnt l k (i + 1) = dpEnt l k i + 8 := by unfold dpEnt; omega
    have e28 : dpEnt l k (i + 1) - 8 * htW l = dpEnt l k i - 8 * htW l + 8 := by unfold dpEnt at hw8 ⊢; omega
    have e29 : dpEnt l (k + 1) (i + 1) = dpEnt l (k + 1) i + 8 := by unfold dpEnt; omega
    have h6' : s1.getReg .x6 = BitVec.ofNat 64 (dpEnt l k (i + 1)) := by
      rw [hs1, SymState.toState_getReg]; simp only [bdSymLoop.res, RegFile.get, E.eval, BinOp.eval, h6]
      rw [e6]; exact hnext _ (by unfold ADDR_DP_END at hb6; omega)
    have h28' : s1.getReg .x28 = BitVec.ofNat 64 (dpEnt l k (i + 1) - 8 * htW l) := by
      rw [hs1, SymState.toState_getReg]; simp only [bdSymLoop.res, RegFile.get, E.eval, BinOp.eval, h28]
      rw [e28]; exact hnext _ (by unfold ADDR_DP_END at hb6; omega)
    have h29' : s1.getReg .x29 = BitVec.ofNat 64 (dpEnt l (k + 1) (i + 1)) := by
      rw [hs1, SymState.toState_getReg]; simp only [bdSymLoop.res, RegFile.get, E.eval, BinOp.eval, h29]
      rw [e29]; exact hnext _ (by unfold ADDR_DP_END at hb6; omega)
    have hpend : dpEnt l k (dpLim l (k + 1)) < 2 ^ 64 := by
      have := (dpEnt_bounds l k (dpLim l (k + 1)) (by omega) hlimV).2.2.2.2.2
      have := (dpEnt_bounds l k (dpLim l (k + 1)) (by omega) hlimV).2.1
      unfold ADDR_DP_END at *; omega
    have hcmp : (!(BitVec.ofNat 64 (dpEnt l k (dpLim l (k + 1)))).ult (BitVec.ofNat 64 (dpEnt l k i) + 8#64)) =
        decide (i + 1 ≤ dpLim l (k + 1)) := by
      rw [hnext _ (by unfold ADDR_DP_END at hb6; omega), bv_uge_eq, bv_ofNat_toNat_of_lt hpend,
        bv_ofNat_toNat_of_lt (by unfold ADDR_DP_END at hb6; omega)]
      unfold dpEnt; simp only [decide_eq_decide]; omega
    cases m with
    | zero =>
      have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 51) := by
        rw [hs1, SymState.toState_pc]
        simp only [bdSymLoop.res, E.eval, BinOp.eval, CmpOp.eval, h7, h6, hcmp, show ¬ (i + 1 ≤ dpLim l (k + 1)) by omega,
          decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ (by decide)
      refine ⟨s1, Steps.of_eq hst (by simp [bdSymLoop.res]) (by simp [bdSymLoop.res]), hs1_pc,
        by rw [show dpLim l (k + 1) + 1 = i + 1 by omega]; exact htab1, hreg, hframe⟩
    | succ m' =>
      have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 42) := by
        rw [hs1, SymState.toState_pc]
        simp only [bdSymLoop.res, E.eval, BinOp.eval, CmpOp.eval, h7, h6, hcmp, show i + 1 ≤ dpLim l (k + 1) by omega,
          decide_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ (by decide)
      obtain ⟨t, hstT, htpc, httab, htreg, htmem⟩ := ih (i + 1) s1 (by omega) (by omega) hs1_pc h6' h28' h29'
        ((hreg .x7 (by decide)).trans h7) (by rw [hacc]; simp) htab1
      refine ⟨t, Steps.of_eq (hst.trans hstT) (by simp [bdSymLoop.res]; omega) (by simp [bdSymLoop.res]; omega),
        htpc, httab, hreg.trans htreg (fun _ h => h) (fun _ h => h), hframe.trans htmem⟩


theorem bv_ofNat_mul (a b : Nat) : BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_mod]

theorem bv_shl3 (a : Nat) (h : 8 * a < 2 ^ 64) :
    BitVec.ofNat 64 a <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (8 * a) := by
  rw [show (3#64 : Word).toNat % 64 = 3 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [bv_shl_ofNat_toNat a 3 (by decide) (by omega), bv_ofNat_toNat_of_lt h]; ring

/-- Per-row step bound (head 2–3 + set-up 6 + loop 9·(lim+1) + next 3). -/
def rowSt (l : Fin 4) (j : Nat) : Nat := 12 + 9 * (dpLim l j + 1)
/-- Steps of rows `k+1 .. k+n`. -/
def rowsSt (l : Fin 4) : Nat → Nat → Nat
  | _, 0 => 0
  | k, n + 1 => rowSt l (k + 1) + rowsSt l (k + 1) n

/-- Rows `k+1 .. rkB l` (`[33..43]` loop), from `BROW` to `[54]`. -/
private theorem bd_rows {image : Image} {base : Word}
    (hsubRow : CodeAt image (base + BitVec.ofNat 64 (4 * 33)) bdBlkRow)
    (hsubRowV : CodeAt image (base + BitVec.ofNat 64 (4 * 35)) bdBlkRowV)
    (hsubLim : CodeAt image (base + BitVec.ofNat 64 (4 * 36)) bdBlkLim)
    (hsubLoop : CodeAt image (base + BitVec.ofNat 64 (4 * 42)) bdBlkLoop)
    (hsubNext : CodeAt image (base + BitVec.ofNat 64 (4 * 51)) bdBlkNext)
    (l : Fin 4) :
    ∀ (n k : Nat) (s : MachineState), n + k = rkB l → 0 < n →
      s.pc = base + BitVec.ofNat 64 (4 * 33) →
      s.getReg .x17 = BitVec.ofNat 64 (k + 1) →
      s.getReg .x15 = BitVec.ofNat 64 (dpEnt l k 0) →
      s.getReg .x11 = BitVec.ofNat 64 (8 * htW l) →
      s.getReg .x12 = BitVec.ofNat 64 (rkB l) →
      s.getReg .x13 = BitVec.ofNat 64 (htVerifyChains l) →
      s.getReg .x14 = BitVec.ofNat 64 (htW l - 1) →
      s.getReg .x16 = BitVec.ofNat 64 (dpST l) →
      TabAt l (k + 1) 0 s →
      ∃ st cy t, st ≤ rowsSt l k n ∧ cy ≤ rowsSt l k n + 3 * n ∧ Steps image s st cy t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 54) ∧
        TabAt l (rkB l + 1) 0 t ∧
        RegsPreserved [.x5, .x6, .x7, .x15, .x17, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside [(dpLo l, dpHi l)] s t := by
  intro n
  induction n with
  | zero => intro _ _ _ h0; omega
  | succ m ih =>
    intro k s hnk _ hpc h17 h15 h11 h12 h13 h14 h16 htab
    have hk1 : k + 1 ≤ rkB l := by omega
    have hC := layerC l
    have hBsmall : rkB l ≤ 11 := by rcases hC with ⟨_, _, _, hB, _⟩ | ⟨_, _, _, hB, _⟩ | ⟨_, _, _, hB, _⟩ <;> omega
    have hVsmall : htVerifyChains l ≤ 552 := by rcases hC with ⟨_, _, _, _, hV, _⟩ | ⟨_, _, _, _, hV, _⟩ | ⟨_, _, _, _, hV, _⟩ <;> omega
    have hWsmall : htW l ≤ 69 ∧ 2 ≤ htW l := by rcases hC with ⟨_, hW, _⟩ | ⟨_, hW, _⟩ | ⟨_, hW, _⟩ <;> omega
    have hlimV : dpLim l (k + 1) ≤ htVerifyChains l := by unfold dpLim; omega
    obtain ⟨hb1, hb2, hb3, hb4, _, hb6⟩ := dpEnt_bounds l k 0 (by omega) (Nat.zero_le _)
    obtain ⟨hc1, hc2, hc3, _, _, _⟩ := dpEnt_bounds l (k + 1) 0 hk1 (Nat.zero_le _)
    obtain ⟨hd1, hd2, _, _, _, _⟩ := dpEnt_bounds l k (dpLim l (k + 1)) (by omega) hlimV
    unfold ADDR_DP_END at hb6
    -- [23..24] mul t0, a4, a7; bltu t0, a3, BLIM
    have hstR := symRun_reloc bdSymRow bdIndepRow hsubRow s hpc (by simp [Result.obligs, bdSymRow.res, Oblig.all])
    set s1 := bdSymRow.res.st.toState s (bdSymRow.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 33) - 0x1000#64)) with hs1
    have hreg1 : RegsPreserved [.x5] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    have hs1_5 : s1.getReg .x5 = BitVec.ofNat 64 ((htW l - 1) * (k + 1)) := by
      rw [hs1, SymState.toState_getReg]; simp only [bdSymRow.res, RegFile.get, E.eval, BinOp.eval, h14, h17, bv_ofNat_mul]
    have hmul : (htW l - 1) * (k + 1) ≤ 68 * 12 := Nat.mul_le_mul (by omega) (by omega)
    have hcmpR : (BitVec.ofNat 64 ((htW l - 1) * (k + 1))).ult (BitVec.ofNat 64 (htVerifyChains l)) =
        decide ((htW l - 1) * (k + 1) < htVerifyChains l) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    -- reach [26] with t0 = lim
    have hhead : ∃ sth cyh s2, sth ≤ 3 ∧ cyh ≤ 6 ∧ Steps image s sth cyh s2 ∧
        s2.pc = base + BitVec.ofNat 64 (4 * 36) ∧
        s2.getReg .x5 = BitVec.ofNat 64 (dpLim l (k + 1)) ∧
        RegsPreserved [.x5] s s2 ∧ (∀ a, s2.getMem a = s.getMem a) := by
      by_cases hlt : (htW l - 1) * (k + 1) < htVerifyChains l
      · have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 36) := by
          rw [hs1, SymState.toState_pc]
          simp only [bdSymRow.res, E.eval, BinOp.eval, CmpOp.eval, h14, h17, h13, bv_ofNat_mul, hcmpR, hlt,
            decide_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ (by decide)
        refine ⟨_, _, s1, by simp [bdSymRow.res], by simp [bdSymRow.res], hstR, hs1_pc, ?_, hreg1, hmem1⟩
        rw [hs1_5]; unfold dpLim
        rw [Nat.min_eq_left (by rw [Nat.mul_comm]; exact hlt.le), Nat.mul_comm]
      · have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 35) := by
          rw [hs1, SymState.toState_pc]
          simp only [bdSymRow.res, E.eval, BinOp.eval, CmpOp.eval, h14, h17, h13, bv_ofNat_mul, hcmpR, hlt,
            decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ (by decide)
        have hstV := symRun_reloc bdSymRowV bdIndepRowV hsubRowV s1 hs1_pc (by simp [Result.obligs, bdSymRowV.res, Oblig.all])
        set s2 := bdSymRowV.res.st.toState s1 (bdSymRowV.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 35) - 0x1000#64))
          with hs2
        have hreg2 : RegsPreserved [.x5] s1 s2 := SymState.regsPreserved (by decide) s1 _
        have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 36) := by
          rw [hs2, SymState.toState_pc]; simp only [bdSymRowV.res, E.eval]
          exact bv_reloc_off base _ _ _ (by decide)
        refine ⟨_, _, s2, by simp [bdSymRow.res, bdSymRowV.res], by simp [bdSymRow.res, bdSymRowV.res],
          hstR.trans hstV, hs2_pc, ?_, hreg1.trans hreg2 (fun _ h => h) (fun _ h => h),
          fun a => (SymState.memEq_of_nil rfl s1 _ a).trans (hmem1 a)⟩
        rw [hs2, SymState.toState_getReg]
        simp only [bdSymRowV.res, RegFile.get, E.eval, BinOp.eval, (hreg1 .x13 (by decide)).trans h13, BitVec.add_zero]
        unfold dpLim
        rw [Nat.min_eq_right (by rw [Nat.mul_comm (k + 1)]; omega)]
    obtain ⟨sth, cyh, s2, hsth, hcyh, hst2, hs2_pc, hs2_5, hreg2, hmem2⟩ := hhead
    -- [26..31] set-up
    have hstL := symRun_reloc bdSymLim bdIndepLim hsubLim s2 hs2_pc (by simp [Result.obligs, bdSymLim.res, Oblig.all])
    set s3 := bdSymLim.res.st.toState s2 (bdSymLim.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 36) - 0x1000#64))
      with hs3
    have hreg3 : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s2 s3 := SymState.regsPreserved (by decide) s2 _
    have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil rfl s2 _
    have g15 : s2.getReg .x15 = BitVec.ofNat 64 (dpEnt l k 0) := (hreg2 .x15 (by decide)).trans h15
    have g11 : s2.getReg .x11 = BitVec.ofNat 64 (8 * htW l) := (hreg2 .x11 (by decide)).trans h11
    have g16 : s2.getReg .x16 = BitVec.ofNat 64 (dpST l) := (hreg2 .x16 (by decide)).trans h16
    have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 42) := by
      rw [hs3, SymState.toState_pc]; simp only [bdSymLim.res, E.eval]
      exact bv_reloc_off base _ _ _ (by decide)
    have hs3_6 : s3.getReg .x6 = BitVec.ofNat 64 (dpEnt l k 0) := by
      rw [hs3, SymState.toState_getReg]; simp only [bdSymLim.res, RegFile.get, E.eval, BinOp.eval, g15, BitVec.add_zero]
    have hs3_7 : s3.getReg .x7 = BitVec.ofNat 64 (dpEnt l k (dpLim l (k + 1))) := by
      rw [hs3, SymState.toState_getReg]
      simp only [bdSymLim.res, RegFile.get, E.eval, BinOp.eval, g15, hs2_5, BitVec.add_zero]
      rw [bv_shl3 _ (by omega), bv_ofNat_add]
      first | rfl | (congr 1; done) | (congr 1; simp only [dpEnt]; ring)
    have hs3_28 : s3.getReg .x28 = BitVec.ofNat 64 (dpEnt l k 0 - 8 * htW l) := by
      rw [hs3, SymState.toState_getReg]
      simp only [bdSymLim.res, RegFile.get, E.eval, BinOp.eval, g15, g11, BitVec.add_zero]
      exact bv_ofNat_sub (by omega) (by omega)
    have hs3_29 : s3.getReg .x29 = BitVec.ofNat 64 (dpEnt l (k + 1) 0) := by
      rw [hs3, SymState.toState_getReg]
      simp only [bdSymLim.res, RegFile.get, E.eval, BinOp.eval, g15, g16, BitVec.add_zero]
      rw [bv_ofNat_add]; congr 1; unfold dpEnt; ring
    have hs3_30 : s3.getReg .x30 = BitVec.ofNat 64 (if 0 = 0 then 0 else cnt (htW l) (k + 1) (0 - 1)) := by
      rw [hs3, SymState.toState_getReg]; simp [bdSymLim.res, RegFile.get, E.eval]
    have htab3 : TabAt l (k + 1) 0 s3 := htab.of_getMem_eq fun a _ _ => (hmem3 a).trans (hmem2 a)
    -- inner loop
    obtain ⟨s4, hst4, hs4_pc, htab4, hreg4, hmem4⟩ :=
      bd_inner hsubLoop l k hk1 (dpLim l (k + 1) + 1) 0 s3 (by omega) (by omega) hs3_pc hs3_6
        (by rw [hs3_28]) hs3_29 hs3_7 hs3_30 htab3
    -- [41..43] next
    have hstN := symRun_reloc bdSymNext bdIndepNext hsubNext s4 hs4_pc (by simp [Result.obligs, bdSymNext.res, Oblig.all])
    set s5 := bdSymNext.res.st.toState s4 (bdSymNext.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 51) - 0x1000#64))
      with hs5
    have hreg5 : RegsPreserved [.x15, .x17] s4 s5 := SymState.regsPreserved (by decide) s4 _
    have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil rfl s4 _
    have hreg34 : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] s2 s4 :=
      RegsPreserved.trans (c := [.x5, .x6, .x7, .x28, .x29, .x30, .x31]) hreg3 hreg4 (by decide) (by decide)
    have hregAll : RegsPreserved [.x5, .x6, .x7, .x15, .x17, .x28, .x29, .x30, .x31] s s5 :=
      RegsPreserved.trans (c := [.x5, .x6, .x7, .x15, .x17, .x28, .x29, .x30, .x31])
        (RegsPreserved.trans (c := [.x5, .x6, .x7, .x28, .x29, .x30, .x31]) hreg2 hreg34 (by decide) (by decide))
        hreg5 (by decide) (by decide)
    have f17 : s4.getReg .x17 = BitVec.ofNat 64 (k + 1) := by
      rw [hreg34 .x17 (by decide), hreg2 .x17 (by decide), h17]
    have f15 : s4.getReg .x15 = BitVec.ofNat 64 (dpEnt l k 0) := by rw [hreg34 .x15 (by decide), g15]
    have f16 : s4.getReg .x16 = BitVec.ofNat 64 (dpST l) := by rw [hreg34 .x16 (by decide), g16]
    have f12 : s4.getReg .x12 = BitVec.ofNat 64 (rkB l) := by
      rw [hreg34 .x12 (by decide), hreg2 .x12 (by decide), h12]
    have hs5_15 : s5.getReg .x15 = BitVec.ofNat 64 (dpEnt l (k + 1) 0) := by
      rw [hs5, SymState.toState_getReg]; simp only [bdSymNext.res, RegFile.get, E.eval, BinOp.eval, f15, f16]
      rw [bv_ofNat_add]; congr 1; unfold dpEnt; ring
    have hs5_17 : s5.getReg .x17 = BitVec.ofNat 64 (k + 1 + 1) := by
      rw [hs5, SymState.toState_getReg]; simp only [bdSymNext.res, RegFile.get, E.eval, BinOp.eval, f17]
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    have hcmpN : (!(BitVec.ofNat 64 (rkB l)).ult (BitVec.ofNat 64 (k + 1) + 1#64)) = decide (k + 2 ≤ rkB l) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, bv_uge_eq, bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by omega)]
    have htab5 : TabAt l (k + 1 + 1) 0 s5 := (htab4.row l).of_getMem_eq fun a _ _ => hmem5 a
    have hframe5 : MemEqOutside [(dpLo l, dpHi l)] s s5 := fun a ha => by
      rw [hmem5 a, hmem4 a ha, hmem3 a, hmem2 a]
    cases m with
    | zero =>
      have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 54) := by
        rw [hs5, SymState.toState_pc]
        simp only [bdSymNext.res, E.eval, BinOp.eval, CmpOp.eval, f12, f17, hcmpN, show ¬ (k + 2 ≤ rkB l) by omega,
          decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ (by decide)
      refine ⟨_, _, s5, ?_, ?_, (((hst2.trans hstL).trans hst4).trans hstN), hs5_pc,
        by rw [show rkB l + 1 = k + 1 + 1 by omega]; exact htab5, hregAll, hframe5⟩
      · simp only [rowsSt, rowSt, bdSymLim.res, bdSymNext.res]; omega
      · simp only [rowsSt, rowSt, bdSymLim.res, bdSymNext.res]; omega
    | succ m' =>
      have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 33) := by
        rw [hs5, SymState.toState_pc]
        simp only [bdSymNext.res, E.eval, BinOp.eval, CmpOp.eval, f12, f17, hcmpN, show k + 2 ≤ rkB l by omega,
          decide_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ (by decide)
      have r := fun (rr : Reg) (h : rr ∉ [.x5, .x6, .x7, .x15, .x17, .x28, .x29, .x30, .x31]) => hregAll rr h
      obtain ⟨st, cy, t, hst, hcy, hstT, htpc, httab, htreg, htmem⟩ :=
        ih (k + 1) s5 (by omega) (by omega) hs5_pc hs5_17 hs5_15 ((r .x11 (by decide)).trans h11)
          ((r .x12 (by decide)).trans h12) ((r .x13 (by decide)).trans h13) ((r .x14 (by decide)).trans h14)
          ((r .x16 (by decide)).trans h16) htab5
      refine ⟨_, _, t, ?_, ?_, ((((hst2.trans hstL).trans hst4).trans hstN).trans hstT), htpc, httab,
        hregAll.trans htreg (fun _ h => h) (fun _ h => h), hframe5.trans htmem⟩
      · simp only [rowsSt, rowSt, bdSymLim.res, bdSymNext.res] at hst ⊢; omega
      · simp only [rowsSt, rowSt, bdSymLim.res, bdSymNext.res] at hst hcy ⊢; omega


/-- Steps of one table: select ≤ 3 + params ≤ 9 + row-0 init 3 + rows + group step 3. -/
def layerSt (l : Fin 4) : Nat := 3 + 9 + 3 + rowsSt l 0 (rkB l) + 3

def L1 : Fin 4 := ⟨1, by decide⟩
def L2 : Fin 4 := ⟨2, by decide⟩
def L3 : Fin 4 := ⟨3, by decide⟩
theorem L_consts : dpLo L1 = 0xFDB190 ∧ dpHi L1 = 0xFE5F70 ∧ dpLo L2 = 0xFE60E8 ∧ dpHi L2 = 0xFF26B8 ∧
    dpLo L3 = 0xFF2890 ∧ dpHi L3 = 0xFFF930 ∧ rkB L1 = 11 ∧ rkB L2 = 11 ∧ rkB L3 = 10 := by decide

theorem layerSt_vals : layerSt L1 + layerSt L2 + layerSt L3 + 2 ≤ 87000 - 3 * 32 := by decide

/-- One table (`l ∈ {1, 2, 3}`, table index `a0 = l - 1`; layer 1 stands for the shared L01 table): from `BSEL`
    (`[1]`) to the next `BSEL` (`l < 3`) or `[57]` (`l = 3`). -/
private theorem bd_layer {image : Image} {base : Word} (hcode : CodeAt image base WOTS_BUILD_DP_CODE)
    (l : Fin 4) (hl1 : 1 ≤ l.val) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 1)) (h10 : s.getReg .x10 = BitVec.ofNat 64 (l.val - 1))
    (htab : TabAt l 0 0 s) :
    ∃ st cy t, st ≤ layerSt l ∧ cy ≤ layerSt l + 3 * rkB l ∧ Steps image s st cy t ∧
      t.pc = (if l.val < 3 then base + BitVec.ofNat 64 (4 * 1) else base + BitVec.ofNat 64 (4 * 57)) ∧
      t.getReg .x10 = BitVec.ofNat 64 l.val ∧ TabAt l (rkB l + 1) 0 t ∧
      RegsPreserved wotsBuildDpClob s t ∧ MemEqOutside [(dpLo l, dpHi l)] s t := by
  have hsubSel1 := bdSub hcode 1 1 bdBlkSel1 rfl (by decide)
  have hsubP01 := bdSub hcode 2 9 bdBlkP01 rfl (by decide)
  have hsubSel2 := bdSub hcode 11 2 bdBlkSel2 rfl (by decide)
  have hsubP2 := bdSub hcode 13 9 bdBlkP2 rfl (by decide)
  have hsubP3 := bdSub hcode 22 8 bdBlkP3 rfl (by decide)
  have hsubGo := bdSub hcode 30 3 bdBlkGo rfl (by decide)
  have hsubRow := bdSub hcode 33 2 bdBlkRow rfl (by decide)
  have hsubRowV := bdSub hcode 35 1 bdBlkRowV rfl (by decide)
  have hsubLim := bdSub hcode 36 6 bdBlkLim rfl (by decide)
  have hsubLoop := bdSub hcode 42 9 bdBlkLoop rfl (by decide)
  have hsubNext := bdSub hcode 51 3 bdBlkNext rfl (by decide)
  have hsubGrp := bdSub hcode 54 3 bdBlkGrp rfl (by decide)
  have hC := layerC l
  -- [1] bne a0, zero, B2
  have hstS := symRun_reloc bdSymSel1 bdIndepSel1 hsubSel1 s hpc (by simp [Result.obligs, bdSymSel1.res, Oblig.all])
  set s1 := bdSymSel1.res.st.toState s (bdSymSel1.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 1) - 0x1000#64))
    with hs1
  have hreg1 : RegsPreserved [] s s1 := SymState.regsPreserved (by decide) s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  -- params: reach [30] with the table registers
  have hpar : ∃ stp s2, stp ≤ 3 + 9 ∧ Steps image s stp stp s2 ∧ s2.pc = base + BitVec.ofNat 64 (4 * 30) ∧
      s2.getReg .x10 = BitVec.ofNat 64 (l.val - 1) ∧
      s2.getReg .x11 = BitVec.ofNat 64 (8 * htW l) ∧ s2.getReg .x12 = BitVec.ofNat 64 (rkB l) ∧
      s2.getReg .x13 = BitVec.ofNat 64 (htVerifyChains l) ∧ s2.getReg .x14 = BitVec.ofNat 64 (htW l - 1) ∧
      s2.getReg .x15 = BitVec.ofNat 64 (dpEnt l 0 0) ∧ s2.getReg .x16 = BitVec.ofNat 64 (dpST l) ∧
      RegsPreserved [.x5, .x11, .x12, .x13, .x14, .x15, .x16] s s2 ∧ (∀ a, s2.getMem a = s.getMem a) := by
    rcases hC with ⟨hl2, hW, _, hB, hV, _, _, hR, hS, _⟩ | ⟨hl3, hW, _, hB, hV, _, _, hR, hS, _⟩ |
        ⟨hl01, hW, _, hB, hV, _, _, hR, hS, _⟩
    · -- table L2: [1] → [11..12] → [13..21]
      have ha0 : s.getReg .x10 = 1#64 := by rw [h10, hl2]
      have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 11) := by
        rw [hs1, SymState.toState_pc]
        simp only [bdSymSel1.res, E.eval, BinOp.eval, CmpOp.eval, ha0]
        exact bv_reloc_off base _ _ _ (by decide)
      have hstS2 := symRun_reloc bdSymSel2 bdIndepSel2 hsubSel2 s1 hs1_pc
        (by simp [Result.obligs, bdSymSel2.res, Oblig.all])
      set s1b := bdSymSel2.res.st.toState s1 (bdSymSel2.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 11) - 0x1000#64))
        with hs1b
      have hreg1b : RegsPreserved [.x5] s1 s1b := SymState.regsPreserved (by decide) s1 _
      have hs1b_pc : s1b.pc = base + BitVec.ofNat 64 (4 * 13) := by
        rw [hs1b, SymState.toState_pc]
        simp only [bdSymSel2.res, E.eval, BinOp.eval, CmpOp.eval, RegFile.get, hreg1 .x10 (by decide), ha0]
        exact bv_reloc_off base _ _ _ (by decide)
      have hstP := symRun_reloc bdSymP2 bdIndepP2 hsubP2 s1b hs1b_pc (by simp [Result.obligs, bdSymP2.res, Oblig.all])
      set s2 := bdSymP2.res.st.toState s1b (bdSymP2.res.pc.eval s1b + (base + BitVec.ofNat 64 (4 * 13) - 0x1000#64))
        with hs2
      have hreg2 : RegsPreserved [.x11, .x12, .x13, .x14, .x15, .x16] s1b s2 := SymState.regsPreserved (by decide) s1b _
      refine ⟨_, s2, by simp [bdSymSel1.res, bdSymSel2.res, bdSymP2.res],
        Steps.of_eq ((hstS.trans hstS2).trans hstP) rfl (by simp [bdSymSel1.res, bdSymSel2.res, bdSymP2.res]),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        RegsPreserved.trans (c := [.x5, .x11, .x12, .x13, .x14, .x15, .x16])
          (RegsPreserved.trans (c := [.x5, .x11, .x12, .x13, .x14, .x15, .x16]) hreg1 hreg1b (by decide) (by decide))
          hreg2 (by decide) (by decide),
        fun a => (SymState.memEq_of_nil rfl s1b _ a).trans ((SymState.memEq_of_nil rfl s1 _ a).trans (hmem1 a))⟩
      · rw [hs2, SymState.toState_pc]; simp only [bdSymP2.res, E.eval]
        exact bv_reloc_off base _ _ _ (by decide)
      · rw [hreg2 .x10 (by decide), hreg1b .x10 (by decide), hreg1 .x10 (by decide), h10]
      all_goals (rw [hs2, SymState.toState_getReg]
                 simp only [bdSymP2.res, RegFile.get, E.eval, dpEnt, hW, hB, hV, hS, hR]
                 try rfl)
    · -- table L3: [1] → [11..12] → [22..29]
      have ha0 : s.getReg .x10 = 2#64 := by rw [h10, hl3]
      have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 11) := by
        rw [hs1, SymState.toState_pc]
        simp only [bdSymSel1.res, E.eval, BinOp.eval, CmpOp.eval, ha0]
        exact bv_reloc_off base _ _ _ (by decide)
      have hstS2 := symRun_reloc bdSymSel2 bdIndepSel2 hsubSel2 s1 hs1_pc
        (by simp [Result.obligs, bdSymSel2.res, Oblig.all])
      set s1b := bdSymSel2.res.st.toState s1 (bdSymSel2.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 11) - 0x1000#64))
        with hs1b
      have hreg1b : RegsPreserved [.x5] s1 s1b := SymState.regsPreserved (by decide) s1 _
      have hs1b_pc : s1b.pc = base + BitVec.ofNat 64 (4 * 22) := by
        rw [hs1b, SymState.toState_pc]
        simp only [bdSymSel2.res, E.eval, BinOp.eval, CmpOp.eval, RegFile.get, hreg1 .x10 (by decide), ha0]
        exact bv_reloc_off base _ _ _ (by decide)
      have hstP := symRun_reloc bdSymP3 bdIndepP3 hsubP3 s1b hs1b_pc (by simp [Result.obligs, bdSymP3.res, Oblig.all])
      set s2 := bdSymP3.res.st.toState s1b (bdSymP3.res.pc.eval s1b + (base + BitVec.ofNat 64 (4 * 22) - 0x1000#64))
        with hs2
      have hreg2 : RegsPreserved [.x11, .x12, .x13, .x14, .x15, .x16] s1b s2 := SymState.regsPreserved (by decide) s1b _
      refine ⟨_, s2, by simp [bdSymSel1.res, bdSymSel2.res, bdSymP3.res],
        Steps.of_eq ((hstS.trans hstS2).trans hstP) rfl (by simp [bdSymSel1.res, bdSymSel2.res, bdSymP3.res]),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        RegsPreserved.trans (c := [.x5, .x11, .x12, .x13, .x14, .x15, .x16])
          (RegsPreserved.trans (c := [.x5, .x11, .x12, .x13, .x14, .x15, .x16]) hreg1 hreg1b (by decide) (by decide))
          hreg2 (by decide) (by decide),
        fun a => (SymState.memEq_of_nil rfl s1b _ a).trans ((SymState.memEq_of_nil rfl s1 _ a).trans (hmem1 a))⟩
      · rw [hs2, SymState.toState_pc]; simp only [bdSymP3.res, E.eval]
        exact bv_reloc_off base _ _ _ (by decide)
      · rw [hreg2 .x10 (by decide), hreg1b .x10 (by decide), hreg1 .x10 (by decide), h10]
      all_goals (rw [hs2, SymState.toState_getReg]
                 simp only [bdSymP3.res, RegFile.get, E.eval, dpEnt, hW, hB, hV, hS, hR]
                 try rfl)
    · -- table L01 (l = 1): [1] → [2..10]
      have hl1' : l.val = 1 := by omega
      have ha0 : s.getReg .x10 = 0#64 := by rw [h10, hl1']
      have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 2) := by
        rw [hs1, SymState.toState_pc]
        simp only [bdSymSel1.res, E.eval, BinOp.eval, CmpOp.eval, ha0]
        exact bv_reloc_off base _ _ _ (by decide)
      have hstP := symRun_reloc bdSymP01 bdIndepP01 hsubP01 s1 hs1_pc (by simp [Result.obligs, bdSymP01.res, Oblig.all])
      set s2 := bdSymP01.res.st.toState s1 (bdSymP01.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 2) - 0x1000#64))
        with hs2
      have hreg2 : RegsPreserved [.x11, .x12, .x13, .x14, .x15, .x16] s1 s2 := SymState.regsPreserved (by decide) s1 _
      refine ⟨_, s2, by simp [bdSymSel1.res, bdSymP01.res], Steps.of_eq (hstS.trans hstP) rfl
          (by simp [bdSymSel1.res, bdSymP01.res]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        RegsPreserved.trans (c := [.x5, .x11, .x12, .x13, .x14, .x15, .x16]) hreg1 hreg2 (by decide) (by decide),
        fun a => (SymState.memEq_of_nil rfl s1 _ a).trans (hmem1 a)⟩
      · rw [hs2, SymState.toState_pc]; simp only [bdSymP01.res, E.eval]
        exact bv_reloc_off base _ _ _ (by decide)
      · rw [hreg2 .x10 (by decide), hreg1 .x10 (by decide), h10]
      all_goals (rw [hs2, SymState.toState_getReg]
                 simp only [bdSymP01.res, RegFile.get, E.eval, dpEnt, hW, hB, hV, hS, hR]
                 try rfl)
  obtain ⟨stp, s2, hstp, hst2, hs2_pc, g10, g11, g12, g13, g14, g15, g16, hreg2, hmem2⟩ := hpar
  -- [30..32] row 0: entry 0 := 1, a7 := 1
  obtain ⟨hb1, hb2, hb3, _, _, hb6⟩ := dpEnt_bounds l 0 0 (Nat.zero_le _) (Nat.zero_le _)
  have hstG := symRun_reloc bdSymGo bdIndepGo hsubGo s2 hs2_pc (by
    simp only [Result.obligs, bdSymGo.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g15, BitVec.add_zero,
      and_true, true_and]
    exact accessValid_dp _ (by omega) hb3)
  set s3 := bdSymGo.res.st.toState s2 (bdSymGo.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 30) - 0x1000#64)) with hs3
  have hreg3 : RegsPreserved [.x5, .x17] s2 s3 := SymState.regsPreserved (by decide) s2 _
  have hmem3 : ∀ a, s3.getMem a = if a = BitVec.ofNat 64 (dpEnt l 0 0) then BitVec.ofNat 64 (cnt (htW l) 0 0)
      else s2.getMem a := by
    intro a; rw [hs3, SymState.toState_getMem]
    simp only [bdSymGo.res, memEval, Addr.eval, E.eval, BinOp.eval, g15, BitVec.add_zero]
    simp [cnt]
  have htab2 : TabAt l 0 0 s2 := htab.of_getMem_eq fun a _ _ => hmem2 a
  have htab3 : TabAt l 1 0 s3 := by
    have h := htab2.write l (Nat.zero_le _) (Nat.zero_le _) hmem3
    exact TabAt.row l (by simpa [dpLim] using h)
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 33) := by
    rw [hs3, SymState.toState_pc]; simp only [bdSymGo.res, E.eval]
    exact bv_reloc_off base _ _ _ (by decide)
  have hs3_17 : s3.getReg .x17 = BitVec.ofNat 64 (0 + 1) := by
    rw [hs3, SymState.toState_getReg]; simp [bdSymGo.res, RegFile.get, E.eval]
  have hB0 : 0 < rkB l := by rcases hC with ⟨_, _, _, hB, _⟩ | ⟨_, _, _, hB, _⟩ | ⟨_, _, _, hB, _⟩ <;> omega
  obtain ⟨str, cyr, s4, hstr, hcyr, hst4, hs4_pc, htab4, hreg4, hmem4⟩ :=
    bd_rows hsubRow hsubRowV hsubLim hsubLoop hsubNext l (rkB l) 0 s3 (by omega) hB0 hs3_pc hs3_17
      ((hreg3 .x15 (by decide)).trans g15) ((hreg3 .x11 (by decide)).trans g11)
      ((hreg3 .x12 (by decide)).trans g12) ((hreg3 .x13 (by decide)).trans g13)
      ((hreg3 .x14 (by decide)).trans g14) ((hreg3 .x16 (by decide)).trans g16) htab3
  -- [54..56] next table
  have hstQ := symRun_reloc bdSymGrp bdIndepGrp hsubGrp s4 hs4_pc (by simp [Result.obligs, bdSymGrp.res, Oblig.all])
  set s5 := bdSymGrp.res.st.toState s4 (bdSymGrp.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 54) - 0x1000#64)) with hs5
  have hreg5 : RegsPreserved [.x5, .x10] s4 s5 := SymState.regsPreserved (by decide) s4 _
  have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil rfl s4 _
  have f10 : s4.getReg .x10 = BitVec.ofNat 64 (l.val - 1) := by
    rw [hreg4 .x10 (by decide), hreg3 .x10 (by decide), g10]
  have hs5_10 : s5.getReg .x10 = BitVec.ofNat 64 l.val := by
    rw [hs5, SymState.toState_getReg]; simp only [bdSymGrp.res, RegFile.get, E.eval, BinOp.eval, f10]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, show l.val - 1 + 1 = l.val by omega]
  have hcmpG : (!(2#64 : Word).ult (BitVec.ofNat 64 (l.val - 1) + 1#64)) = decide (l.val < 3) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, bv_uge_eq,
      bv_ofNat_toNat_of_lt (by omega)]
    simp only [show (2#64 : Word).toNat = 2 from rfl, decide_eq_decide]; omega
  have hs5_pc : s5.pc = (if l.val < 3 then base + BitVec.ofNat 64 (4 * 1) else base + BitVec.ofNat 64 (4 * 57)) := by
    rw [hs5, SymState.toState_pc]
    by_cases h3 : l.val < 3
    · simp only [bdSymGrp.res, E.eval, BinOp.eval, CmpOp.eval, f10, hcmpG, h3, decide_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ (by decide)
    · simp only [bdSymGrp.res, E.eval, BinOp.eval, CmpOp.eval, f10, hcmpG, h3, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ (by decide)
  have hframe : MemEqOutside [(dpLo l, dpHi l)] s s5 := fun a ha => by
    rw [hmem5 a, hmem4 a ha, hmem3 a, if_neg, hmem2 a]
    intro heq; subst heq
    have hlt : dpEnt l 0 0 < 2 ^ 64 := by unfold ADDR_DP_END at hb6; omega
    have := ha _ (List.mem_singleton_self _); rw [bv_ofNat_toNat_of_lt hlt] at this; omega
  refine ⟨_, _, s5, ?_, ?_, ((((hst2.trans hstG).trans hst4).trans hstQ)), hs5_pc, hs5_10,
    htab4.of_getMem_eq (fun a _ _ => hmem5 a), ?_, hframe⟩
  · unfold layerSt; simp only [bdSymGo.res, bdSymGrp.res]; omega
  · unfold layerSt; simp only [bdSymGo.res, bdSymGrp.res]; omega
  · exact RegsPreserved.trans (c := wotsBuildDpClob)
      (RegsPreserved.trans (c := wotsBuildDpClob)
        (RegsPreserved.trans (c := wotsBuildDpClob) hreg2 hreg3 (by decide) (by decide)) hreg4 (by decide) (by decide))
      hreg5 (by decide) (by decide)


abbrev WOTS_BUILD_DP_STEPS : Nat := 87000
abbrev WOTS_BUILD_DP_CYCLES : Nat := 87000

/-- Layer 0 reads the L01 table exactly as layer 1 does. -/
theorem dp_layer0_eq_1 (k x : Nat) :
    dpEnt ⟨0, by decide⟩ k x = dpEnt L1 k x ∧ htW ⟨0, by decide⟩ = htW L1 ∧ rkB ⟨0, by decide⟩ = rkB L1 ∧
      htVerifyChains ⟨0, by decide⟩ = htVerifyChains L1 := ⟨rfl, by decide, by decide, by decide⟩

/-- `wots_build_dp` (frozen_a1 §5; n2850: three tables): from a zero region, builds all count tables; writes only
    the region. -/
theorem wotsBuildDp_spec {image : Image} {base : Word} (hcode : CodeAt image base WOTS_BUILD_DP_CODE)
    (s : MachineState) (hpc : s.pc = base) (hz : DpZero s) :
    ∃ st cyc t, st ≤ WOTS_BUILD_DP_STEPS ∧ cyc ≤ WOTS_BUILD_DP_CYCLES ∧ Steps image s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ DpTablesAt t ∧
      RegsPreserved wotsBuildDpClob s t ∧ MemEqOutside [(ADDR_DP.toNat, ADDR_DP_END)] s t := by
  obtain ⟨hLo1, hHi1, hLo2, hHi2, hLo3, hHi3, hB1, hB2, hB3⟩ := L_consts
  -- [0] li a0, 0
  have hst0 := symRun_reloc bdSym0 bdIndep0 (bdSub hcode 0 1 bdBlk0 rfl (by decide)) s
    (by rw [hpc, show BitVec.ofNat 64 (4 * 0) = (0 : Word) from rfl]; exact (add_zero base).symm)
    (by simp [Result.obligs, bdSym0.res, Oblig.all])
  set s1 := bdSym0.res.st.toState s (bdSym0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 0) - 0x1000#64)) with hs1
  have hreg1 : RegsPreserved [.x10] s s1 := SymState.regsPreserved (by decide) s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 1) := by
    rw [hs1, SymState.toState_pc]; simp only [bdSym0.res, E.eval]
    exact bv_reloc_off base _ _ _ (by decide)
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (L1.val - 1) := by
    rw [hs1, SymState.toState_getReg]; simp [bdSym0.res, RegFile.get, E.eval, L1]
  have hz1 : DpZero s1 := hz.of_getMem_eq fun a _ _ => hmem1 a
  -- table L01 (as layer 1)
  obtain ⟨st1, cy1, t1, hst1, hcy1, hsteps1, ht1_pc, ht1_10, htab1, hreg1', hmem1'⟩ :=
    bd_layer hcode L1 (by decide) s1 hs1_pc hs1_10 (TabAt.of_zero _ hz1)
  rw [if_pos (show L1.val < 3 by decide)] at ht1_pc
  -- table L2 (its region is still zero)
  have hdis2 : ∀ a : Word, dpLo L2 ≤ a.toNat → a.toNat < dpHi L2 → t1.getMem a = s1.getMem a :=
    fun a h1 h2 => hmem1' a fun rng hrng => by
      simp only [List.mem_singleton] at hrng; subst hrng; rw [hLo1, hHi1]; rw [hLo2] at h1; rw [hHi2] at h2; right; omega
  obtain ⟨st2, cy2, t2, hst2, hcy2, hsteps2, ht2_pc, ht2_10, htab2, hreg2, hmem2⟩ :=
    bd_layer hcode L2 (by decide) t1 ht1_pc (by rw [ht1_10]; rfl) ((TabAt.of_zero _ hz1).of_getMem_eq hdis2)
  rw [if_pos (show L2.val < 3 by decide)] at ht2_pc
  -- table L3
  have hdis3 : ∀ a : Word, dpLo L3 ≤ a.toNat → a.toNat < dpHi L3 → t2.getMem a = s1.getMem a :=
    fun a h1 h2 => by
      rw [hmem2 a fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; rw [hLo2, hHi2]; rw [hLo3] at h1; right; omega]
      exact hmem1' a fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; rw [hLo1, hHi1]; rw [hLo3] at h1; right; omega
  obtain ⟨st3, cy3, t3, hst3, hcy3, hsteps3, ht3_pc, _, htab3, hreg3, hmem3⟩ :=
    bd_layer hcode L3 (by decide) t2 ht2_pc (by rw [ht2_10]; rfl) ((TabAt.of_zero _ hz1).of_getMem_eq hdis3)
  rw [if_neg (show ¬ L3.val < 3 by decide)] at ht3_pc
  -- [57] ret
  have hret := Steps.of_ret hcode 57 (by decide) t3 ht3_pc
  have hregAll : RegsPreserved wotsBuildDpClob s t3 :=
    RegsPreserved.trans (c := wotsBuildDpClob)
      (RegsPreserved.trans (c := wotsBuildDpClob)
        (RegsPreserved.trans (c := wotsBuildDpClob) hreg1 hreg1' (by decide) (fun _ h => h)) hreg2
        (fun _ h => h) (fun _ h => h)) hreg3 (fun _ h => h) (fun _ h => h)
  have hv := layerSt_vals
  rw [hB1] at hcy1; rw [hB2] at hcy2; rw [hB3] at hcy3
  -- frames of the later tables
  have hfr23 : ∀ (lt : Fin 4) (hlt : lt = L1 ∨ lt = L2) (k x : Nat), k ≤ rkB lt → x ≤ htVerifyChains lt →
      t3.getMem (BitVec.ofNat 64 (dpEnt lt k x)) = t2.getMem (BitVec.ofNat 64 (dpEnt lt k x)) := by
    intro lt hlt k x hk hx
    have hb := dpEnt_bounds lt k x hk hx
    have hlt64 : dpEnt lt k x < 2 ^ 64 := by have := hb.2.2.2.2.2; unfold ADDR_DP_END at this; omega
    apply hmem3 _ (fun rng hrng => by
      simp only [List.mem_singleton] at hrng; subst hrng
      left; rw [bv_ofNat_toNat_of_lt hlt64, hLo3]
      have := hb.2.1
      rcases hlt with rfl | rfl
      · rw [hHi1] at this; omega
      · rw [hHi2] at this; omega)
  have hfr12 : ∀ (k x : Nat), k ≤ rkB L1 → x ≤ htVerifyChains L1 →
      t2.getMem (BitVec.ofNat 64 (dpEnt L1 k x)) = t1.getMem (BitVec.ofNat 64 (dpEnt L1 k x)) := by
    intro k x hk hx
    have hb := dpEnt_bounds L1 k x hk hx
    have hlt64 : dpEnt L1 k x < 2 ^ 64 := by have := hb.2.2.2.2.2; unfold ADDR_DP_END at this; omega
    apply hmem2 _ (fun rng hrng => by
      simp only [List.mem_singleton] at hrng; subst hrng
      left; rw [bv_ofNat_toNat_of_lt hlt64, hLo2]
      have := hb.2.1; rw [hHi1] at this; omega)
  have hL1 : ∀ k x, k ≤ rkB L1 → x ≤ htVerifyChains L1 →
      t3.getMem (BitVec.ofNat 64 (dpEnt L1 k x)) = BitVec.ofNat 64 (cnt (htW L1) k x) := by
    intro k x hk hx
    rw [hfr23 L1 (Or.inl rfl) k x hk hx, hfr12 k x hk hx]
    exact htab1.final _ k x hk hx
  refine ⟨1 + st1 + st2 + st3 + 1, 1 + cy1 + cy2 + cy3 + 1, t3.setPC (t3.getReg .x1 &&& ~~~1#64),
    by show _ ≤ 87000; omega, by show _ ≤ 87000; omega,
    Steps.of_eq ((((hst0.trans hsteps1).trans hsteps2).trans hsteps3).trans hret) (by simp [bdSym0.res])
      (by simp [bdSym0.res]),
    ?_, ?_, ?_, ?_⟩
  · show t3.getReg .x1 &&& ~~~1#64 = _
    rw [hregAll .x1 (by decide)]
  · intro l k x hk hx
    rw [MachineState.getMem_setPC]
    rcases l with ⟨v, hv4⟩
    rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl
    · obtain ⟨e1, e2, e3, e4⟩ := dp_layer0_eq_1 k x
      rw [e3] at hk; rw [e4] at hx
      rw [e1, e2]; exact hL1 k x hk hx
    · exact hL1 k x hk hx
    · exact (hfr23 L2 (Or.inr rfl) k x hk hx).trans (htab2.final _ k x hk hx)
    · exact htab3.final _ k x hk hx
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregAll r hr
  · intro a ha
    rw [MachineState.getMem_setPC]
    have h0 := ha _ (List.mem_singleton_self _)
    rw [ADDR_DP_toNat] at h0
    unfold ADDR_DP_END at h0
    have e3 := hmem3 a (fun rng hrng => by
      simp only [List.mem_singleton] at hrng; subst hrng; rw [hLo3, hHi3]; omega)
    have e2 := hmem2 a (fun rng hrng => by
      simp only [List.mem_singleton] at hrng; subst hrng; rw [hLo2, hHi2]; omega)
    have e1 := hmem1' a (fun rng hrng => by
      simp only [List.mem_singleton] at hrng; subst hrng; rw [hLo1, hHi1]; omega)
    rw [e3, e2, e1, hmem1]


/-! ### `DpZero` at sign start (the verify image carries the tables as data: `DpData.getMem_dpBytes`) -/

theorem getMem_initialMachine (a : Word) : Riscv.initialMachine.getMem a = 0#64 := rfl

private theorem dp_ne_write (base : Word) (n : Nat) (a : Word)
    (hb : base.toNat + n ≤ 0xFDB190 ∨ 0xFFFBC0 ≤ base.toNat)
    (hbn : base.toNat + n < 2 ^ 64) (h1 : 0xFDB190 ≤ a.toNat) (h2 : a.toNat < 0xFFFBC0) :
    ∀ k, 8 * k < n → a ≠ base + BitVec.ofNat 64 (8 * k) := by
  intro k hk heq
  have := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem dpZero_initial_sign (sk : SecretKey) (msg : Message) :
    DpZero (initialState submission .sign (sk, msg)) := by
  have hfold : initialState submission .sign (sk, msg) =
      (((Riscv.initialMachine.writeBytesAsWords DATA_BASE rodataBytes).writeBytesAsWords
        0#64 (bytes sk)).writeBytesAsWords 48#64 (bytes msg)).setReg .x2 DATA_BASE := rfl
  intro a h1 h2
  rw [ADDR_DP_toNat] at h1; unfold ADDR_DP_END at h2
  rw [hfold, MachineState.getMem_setReg,
    getMem_writeBytesAsWords_ne _ _ _ a (dp_ne_write _ _ a (by simp [bytes]) (by simp [bytes]) h1 h2),
    getMem_writeBytesAsWords_ne _ _ _ a (dp_ne_write _ _ a (by simp [bytes]) (by simp [bytes]) h1 h2),
    getMem_writeBytesAsWords_ne _ _ _ a (dp_ne_write _ _ a (by right; decide) (by simp [rodataBytes_length]) h1 h2)]
  exact getMem_initialMachine a

end ShrincsGolfCandidate.F5_2871.Machine.UnrankL

-- Modified 2026-12-24: Full signer data compression (90,944 B -> 2,960 B, -87,984 B):
-- pre-boot pool unpack (`preBootCode` @ 0x7b20), fold table generation (`glueCode` @ 0x52a0 + `FoldGen.tabCode` @ 0x156c),
-- two-pass LZ unpack (`LzSg.stage` @ 0x5368), DP + rank install (`DpInstall.restore` @ 0x51b8 + loop @ 0x78e0),
-- and `Mid.Pack.pool` / `WDp.Dual.block` synthesis (`dualCode` @ 0x7a00) before `NttBoot.driver` @ 0x1604.
-- Credits: 8a7af343 (jackylee0424), ea9edac5 (matejbester), 451bbe68 (kasimir47), PR 996/998/1008.
import ShrincsGolfCandidate.Match.Machine.FoldRun
import ShrincsGolfCandidate.Match.Machine.DpInstall
import ShrincsGolfCandidate.Match.Machine.LzSg
import ShrincsGolfCandidate.Match.Machine.FoldGen
import ShrincsGolfCandidate.Match.Machine.CodeWDigB
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2769.Machine.Survive.Fold91 (row91)
open NttBoot Survive WDp

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

def entry := 0x3210606f#32
def rear := 0xcf1ff06f#32

def embedded := synthCode ++ LzSg.stage
theorem embedded_length : embedded.length = 173 := by
  rw [embedded, List.length_append, synth_length, LzSg.stage_length]

private theorem W_toNat {a : Nat} (h : a < 2 ^ 64) : (W a).toNat = a := by
  unfold W; exact bv_ofNat_toNat_of_lt h

private theorem chunk_len_eq (p k n : Nat) : (WDp.Dual.chunk (p, k, n)).length = 8 * n := by
  rw [WDp.Dual.chunk, wordsLE_length, WDp.Dual.cells_length]
  dsimp only; exact Nat.mul_comm n 8

private theorem out1 {a b : Nat} {s t : MachineState} (h : MemEqOutside [(a, b)] s t)
    (q : Word) (hq : q.toNat < a ∨ b ≤ q.toNat) : t.getMem q = s.getMem q :=
  h q (fun r hr => by rw [List.mem_singleton.mp hr]; exact hq)

private theorem out2 {a b c d : Nat} {s t : MachineState} (h : MemEqOutside [(a, b), (c, d)] s t)
    (q : Word) (h1 : q.toNat < a ∨ b ≤ q.toNat) (h2 : q.toNat < c ∨ d ≤ q.toNat) :
    t.getMem q = s.getMem q :=
  h q (fun r hr => by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h1
    · rw [List.mem_singleton.mp hr]; exact h2)

/-! ### 1. Hole code slices (`0x78e0 .. 0x7b94`) -/

theorem hole_slices {im : Image} (h : CodeAt im 0x78e0#64 holeCode) :
    CodeAt im 0x78e0#64 (RankBoot.CwGen.sl 13 71) ∧
    CodeAt im 0x79fc#64 [0x8ddfd06f#32] ∧
    CodeAt im 0x7a00#64 dualCode ∧
    CodeAt im 0x7b20#64 preBootCode := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e := CodeAt.sub h 0 71 (by rw [holeCode_length]; decide)
    rwa [show (holeCode.drop 0).take 71 = RankBoot.CwGen.sl 13 71 by decide +kernel] at e
  · have e := CodeAt.sub h 71 1 (by rw [holeCode_length]; decide)
    rwa [show (holeCode.drop 71).take 1 = [0x8ddfd06f#32] by decide +kernel] at e
  · have e := CodeAt.sub h 72 67 (by rw [holeCode_length]; decide)
    rwa [show (holeCode.drop 72).take 67 = dualCode by decide +kernel] at e
  · have e := CodeAt.sub h 144 13 (by rw [holeCode_length]; decide)
    rwa [show (holeCode.drop 144).take 13 = preBootCode by decide +kernel] at e

/-! ### 2. Stored data slices (`LzSg.data` @ `0xfff470`) -/

def descAll : List Byte := (LzSg.data.drop 496).take 40

theorem descAll_length : descAll.length = 40 := by decide +kernel

theorem sg_data_pool : LzSg.data.take 496 = LzSg.poolPacked := by decide +kernel

theorem descAll_odd : ∀ i < 9,
    (extractHalfword (bytesToWordLE ((descAll.drop (8 * (i / 4))).take 8)) (i % 4)).toNat =
      FoldGen.descOdd.getD i 0 := by decide +kernel

theorem descAll_even : ∀ i < 9,
    (extractHalfword (bytesToWordLE ((descAll.drop (8 * ((9 + i) / 4))).take 8)) ((9 + i) % 4)).toNat =
      FoldGen.descEven.getD i 0 := by decide +kernel

private theorem fold_p0 : (paddedFoldTable (row91 1)).take 776 =
    (Lz.natBytes 3504 Lz.sgFoldNat).take 776 := by decide +kernel
private theorem fold_p1 : (paddedFoldTable (row91 1)).drop 776 =
    ((Lz.natBytes 3504 Lz.sgFoldNat).drop 776).take 776 := by decide +kernel
private theorem fold_p2 : (paddedFoldTable (row91 0)).take 976 =
    ((Lz.natBytes 3504 Lz.sgFoldNat).drop 1552).take 976 := by decide +kernel
private theorem fold_p3 : (paddedFoldTable (row91 0)).drop 976 =
    (Lz.natBytes 3504 Lz.sgFoldNat).drop 2528 := by decide +kernel

theorem sg_fold_bytes :
    paddedFoldTable (row91 1) ++ paddedFoldTable (row91 0) =
      Lz.natBytes 3504 Lz.sgFoldNat := by
  have h1 : paddedFoldTable (row91 1) =
      (paddedFoldTable (row91 1)).take 776 ++
      (paddedFoldTable (row91 1)).drop 776 := (List.take_append_drop 776 _).symm
  have h2 : paddedFoldTable (row91 0) =
      (paddedFoldTable (row91 0)).take 976 ++
      (paddedFoldTable (row91 0)).drop 976 := (List.take_append_drop 976 _).symm
  rw [h1, h2, fold_p0, fold_p1, fold_p2, fold_p3]
  set xs := Lz.natBytes 3504 Lz.sgFoldNat
  have e3 : (xs.drop 1552).take 976 ++ xs.drop 2528 = xs.drop 1552 := by
    rw [show 2528 = 1552 + 976 by decide, ← List.drop_drop, List.take_append_drop]
  have e2 : (xs.drop 776).take 776 ++ xs.drop 1552 = xs.drop 776 := by
    rw [show 1552 = 776 + 776 by decide, ← List.drop_drop, List.take_append_drop]
  rw [List.append_assoc, e3, ← List.append_assoc (xs.take 776), List.append_assoc (xs.take 776), e2,
    List.take_append_drop]

private theorem data_take {bs : List Byte} {base n : Nat} {s : MachineState}
    (h : DataAt bs base s) (hn : n % 8 = 0) (hle : n ≤ bs.length) :
    DataAt (bs.take n) base s := by
  intro i hi
  rw [List.length_take, min_eq_left hle] at hi
  have eq := h i (by omega)
  rwa [List.drop_take, List.take_take, min_eq_left (by omega)]

private theorem data_drop {bs : List Byte} {base n : Nat} {s : MachineState}
    (h : DataAt bs base s) (hn : n % 8 = 0) (hle : n ≤ bs.length) :
    DataAt (bs.drop n) (base + n) s := by
  intro i hi
  rw [List.length_drop] at hi
  have eq := h (n / 8 + i) (by omega)
  rw [show base + 8 * (n / 8 + i) = base + n + 8 * i by omega,
      show 8 * (n / 8 + i) = n + 8 * i by omega, ← List.drop_drop] at eq
  exact eq

/-! ### 3. Fold table generation (`glueCode` @ `0x52a0` + `FoldGen.tabCode` @ `0x156c`) -/

def glueInitCode : List (BitVec 32) := glueCode.take 7
def glueMidCode : List (BitVec 32) := (glueCode.drop 7).take 3
def glueEndCode : List (BitVec 32) := glueCode.drop 10

shrincs_block glueInitBlock := symRun {} glueInitCode 0x52a0#64 8
shrincs_block glueMidBlock := symRun {} glueMidCode 0x52bc#64 4
shrincs_block glueEndBlock := symRun {} glueEndCode 0x52c8#64 2

theorem sg_fold_run {im : Image} (hG : CodeAt im 0x52a0#64 glueCode)
    (hT : CodeAt im 0x156c#64 FoldGen.tabCode) {s : MachineState}
    (hp : s.pc = 0x52a0#64) (hsp : s.getReg .x2 = W 0xfff660)
    (hdesc : DataAt descAll 0xfff660 s) (hpad : s.getMem (W 0xff4a38) = 0#64) :
    ∃ t, Steps im s 12169 17299 t ∧ t.pc = 0x5368#64 ∧ t.getReg .x2 = W 0xfff684 ∧
      DataAt (Lz.natBytes 3504 Lz.sgFoldNat) 0xff3c90 t ∧
      MemEqOutside [(0xff3c90, 0xff4a40)] s t := by
  have hc0 : CodeAt im 0x52a0#64 glueInitCode := CodeAt.sub hG 0 7 (by decide)
  have hc1 : CodeAt im 0x52bc#64 glueMidCode := CodeAt.sub hG 7 3 (by decide)
  have hc2 : CodeAt im 0x52c8#64 glueEndCode := CodeAt.sub hG 10 1 (by decide)
  have hoddLen : FoldGen.descOdd.length = 9 := rfl
  have hevenLen : FoldGen.descEven.length = 9 := rfl
  have r0 := symRun_sound glueInitBlock hc0 s hp trivial
  let u1 := glueInitBlock.res.toState s
  have u1m : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u1_1 : u1.getReg .x1 = 0x52bc#64 := rfl
  have hd1 : ∀ i < 9, (u1.getHalfword (W (0xfff660 + 2 * i))).toNat = FoldGen.descOdd.getD i 0 := by
    intro i hi
    have e0 : u1.getHalfword (W (0xfff660 + 2 * i)) = s.getHalfword (W (0xfff660 + 2 * i)) := by
      unfold MachineState.getHalfword; rw [u1m]
    rw [e0, FoldGen.half_of_dataAt hdesc (by decide) (by rw [descAll_length]; decide) i
      (by rw [descAll_length]; omega)]
    exact descAll_odd i hi
  obtain ⟨u2, r1, u2pc, hw1, u2_10, u2_2, pres1⟩ :=
    FoldGen.tab_run hT (m := 7) (w := 43) (base := 0xff3c90) (dp := 0xfff660) (ds := FoldGen.descOdd)
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      u1 rfl hsp rfl rfl rfl rfl rfl hd1
  have u2pc' : u2.pc = 0x52bc#64 := by rw [u2pc, u1_1]; rfl
  have r2 := symRun_sound glueMidBlock hc1 u2 u2pc' trivial
  let u3 := glueMidBlock.res.toState u2
  have u3m : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
  have u3_1 : u3.getReg .x1 = 0x52c8#64 := rfl
  have hd2 : ∀ i < 9, (u3.getHalfword (W (0xfff672 + 2 * i))).toNat = FoldGen.descEven.getD i 0 := by
    intro i hi
    have e0 : u3.getHalfword (W (0xfff672 + 2 * i)) = u2.getHalfword (W (0xfff672 + 2 * i)) := by
      unfold MachineState.getHalfword; rw [u3m]
    have e1 : u2.getHalfword (W (0xfff672 + 2 * i)) = u1.getHalfword (W (0xfff672 + 2 * i)) := by
      apply hw1.half (by omega) (by unfold MEMORY_BYTES; omega)
      rw [FoldGen.tabCells_length _ _ _ (by decide), hoddLen]; omega
    have e2 : u1.getHalfword (W (0xfff672 + 2 * i)) = s.getHalfword (W (0xfff672 + 2 * i)) := by
      unfold MachineState.getHalfword; rw [u1m]
    rw [e0, e1, e2, show 0xfff672 + 2 * i = 0xfff660 + 2 * (9 + i) by omega,
      FoldGen.half_of_dataAt hdesc (by decide) (by rw [descAll_length]; decide) (9 + i)
      (by rw [descAll_length]; omega)]
    exact descAll_even i hi
  obtain ⟨u4, r3, u4pc, hw2, _, u4_2, _⟩ :=
    FoldGen.tab_run hT (m := 6) (w := 54) (base := 0xff42a0) (dp := 0xfff672) (ds := FoldGen.descEven)
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      u3 rfl u2_2 (by exact u2_10) rfl rfl (pres1 .x30 (by decide)) (pres1 .x31 (by decide)) hd2
  have u4pc' : u4.pc = 0x52c8#64 := by rw [u4pc, u3_1]; rfl
  have r4 := symRun_sound glueEndBlock hc2 u4 u4pc' trivial
  let t := glueEndBlock.res.toState u4
  have tm : ∀ a, t.getMem a = u4.getMem a := SymState.memEq_of_nil rfl u4 _
  have hodd : DataAt (paddedFoldTable (row91 1)) 0xff3c90 t := by
    rw [← FoldGen.tabWords_odd1]
    apply FoldGen.dataAt_of_cells _ (by decide) (by rw [FoldGen.tabCells_length _ _ _ (by decide), hoddLen]; decide)
    intro g hg
    rw [FoldGen.w32_congr tm, hw2.out (0xff3c90 + 4 * g) (by omega)
      (by rw [FoldGen.tabCells_length _ _ _ (by decide), hoddLen] at hg; unfold MEMORY_BYTES; omega)
      (Or.inl (by rw [FoldGen.tabCells_length _ _ _ (by decide), hoddLen] at hg; omega)),
      FoldGen.w32_congr u3m]
    exact hw1.cells g hg
  have heven : DataAt (paddedFoldTable (row91 0)) 0xff42a0 t := by
    rw [← FoldGen.tabWords_even]
    apply FoldGen.dataAt_of_cells _ (by decide)
      (by rw [List.length_append, FoldGen.tabCells_length _ _ _ (by decide), hevenLen]; decide)
    intro g hg
    have hlenE : (FoldGen.tabCells 6 54 FoldGen.descEven).length = 487 := by
      rw [FoldGen.tabCells_length _ _ _ (by decide), hevenLen]
    rw [List.length_append, List.length_singleton, hlenE] at hg
    rw [FoldGen.w32_congr tm]
    by_cases hlt : g < 487
    · have h1 := hw2.cells g (by rw [hlenE]; exact hlt)
      rw [h1]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlenE]; exact hlt)]
    · obtain rfl : g = 487 := by omega
      have hcell : (FoldGen.tabCells 6 54 FoldGen.descEven ++ [0]).getD 487 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, hlenE]
      rw [hcell,
        hw2.out (0xff42a0 + 4 * 487) (by decide) (by decide) (Or.inr (by rw [hlenE])),
        FoldGen.w32_congr u3m,
        hw1.out (0xff42a0 + 4 * 487) (by decide) (by decide)
          (Or.inr (by rw [FoldGen.tabCells_length _ _ _ (by decide), hoddLen]; decide)),
        FoldGen.w32_congr u1m]
      unfold FoldGen.w32 MachineState.getWord32
      have ha : alignToDword (W (0xff42a0 + 4 * 487)) = W 0xff4a38 := by decide
      rw [ha, hpad]; decide
  have hoddLenB : (paddedFoldTable (row91 1)).length = 1552 := by
    rw [← FoldGen.tabWords_odd1, FoldGen.wordsLE_length', FoldGen.pairWords_length,
      FoldGen.tabCells_length _ _ _ (by decide), hoddLen]
  have hboth : DataAt (Lz.natBytes 3504 Lz.sgFoldNat) 0xff3c90 t := by
    rw [← sg_fold_bytes]
    exact joinData hodd heven (by rw [hoddLenB]) (by rw [hoddLenB])
  have hfr : MemEqOutside [(0xff3c90, 0xff4a40)] s t := by
    intro k hk
    simp only [List.forall_mem_singleton] at hk
    rw [tm, hw2.keys k (by rw [FoldGen.tabCells_length _ _ _ (by decide), hevenLen]; omega),
      u3m, hw1.keys k (by rw [FoldGen.tabCells_length _ _ _ (by decide), hoddLen]; omega), u1m]
  refine ⟨t, Steps.of_eq ((((r0.trans r1).trans r2).trans r3).trans r4)
    (by unfold FoldGen.tabSteps; decide) (by unfold FoldGen.tabCycles; decide),
    rfl, u4_2, hboth, hfr⟩

/-! ### 4. Generalized DP engine helpers (`CellRowAt`, `PadAt`, `transfer_pres`, `eval_emit_at`, `reflect5`) -/

def scratchAt (B k : Nat) : Nat := B + 4096 * k

private theorem out_scratch {B K k q : Nat} (hk : k + 1 ≤ K)
    (hq : q < B ∨ B + 4096 * K + 3552 ≤ q) :
    q < scratchAt B (k + 1) ∨ scratchAt B (k + 1) + 3552 ≤ q := by
  unfold scratchAt; omega

def PadAt (B : Nat) (s : MachineState) : Prop :=
  ∀ k ≤ 11, ∀ j, 1 ≤ j → j ≤ 54 → s.getMem (W (scratchAt B k - 8 * j)) = 0#64

def CellRowAt (B : Nat) (s : MachineState) (w p k : Nat) : Prop :=
  ∀ i < 444, s.getMem (W (scratchAt B k + 8 * i)) = W (WDp.count w p k i)

private theorem padAt_write {B r : Nat} {s t : MachineState} (hB : 432 ≤ B)
    (hBhi : B + 4096 * 12 ≤ MEMORY_BYTES) (h : PadAt B s)
    (fr : MemEqOutside [(scratchAt B r, scratchAt B r + 3552)] s t) : PadAt B t := by
  intro k hk j lo hi
  rw [read_away fr (by unfold scratchAt at *; omega) (by unfold scratchAt; omega)]
  exact h k hk j lo hi

private theorem cancel_term' {a b c d : Nat} (e : a + b = c + d) : W c + W d - W b = W a := by
  unfold W
  rw [bv_ofNat_add, ← e, BitVec.ofNat_add, BitVec.add_sub_cancel]

private theorem row_lag_at {B : Nat} (hB : 432 ≤ B) {s : MachineState} {w p k : Nat}
    (h : CellRowAt B s w p k) (pad : PadAt B s) (hw : 1 < w) (lim : w ≤ 54)
    (hk : k < 11) (i : Nat) (hi : i < 444) :
    s.getMem (W (scratchAt B k - 8 * widthAt w p k + 8 * i)) = W (dc w p k i (widthAt w p k)) := by
  have hb : widthAt w p k ≤ 54 := by unfold widthAt; split <;> omega
  have hs : 8 * widthAt w p k ≤ scratchAt B k := by unfold scratchAt; omega
  unfold dc
  split
  · rw [show scratchAt B k - 8 * widthAt w p k + 8 * i = scratchAt B k + 8 * (i - widthAt w p k) by omega]
    exact h _ (by omega)
  · rw [show scratchAt B k - 8 * widthAt w p k + 8 * i = scratchAt B k - 8 * (widthAt w p k - i) by omega]
    exact pad k (by omega) _ (by omega) (by omega)

private theorem window_at {B : Nat} (hB : 432 ≤ B) {s : MachineState} {w p k : Nat}
    (h : CellRowAt B s w p k) (pad : PadAt B s) (hw : 1 < w) (lim : w ≤ 54)
    (hk : k < 11) (i : Nat) (hi : i < 444) :
    saved s (scratchAt B k + 8 * i) (scratchAt B k - 8 * widthAt w p k + 8 * i) (runVal w p k i) =
      runVal w p k (i + 1) := by
  rw [saved, h _ hi, row_lag_at hB h pad hw lim hk i hi]
  cases i with
  | zero =>
    have pos : 0 < widthAt w p k := by unfold widthAt; split <;> omega
    rw [runVal, runVal, dc, if_neg (by omega), count_zero w p k hw, BitVec.zero_add]
    exact BitVec.sub_zero _
  | succ i => exact cancel_term' (count_step w p k i)

private theorem build_row_at {im : Image} {pc : Word} {B : Nat} {s : MachineState} {w p k : Nat}
    (hc : CodeAt im pc scanCode) (hp : s.pc = pc)
    (hB8 : B % 8 = 0) (hB : 432 ≤ B) (hBhi : B + 4096 * 12 ≤ MEMORY_BYTES)
    (start : ScanRegs s (scratchAt B k) (scratchAt B k - 8 * widthAt w p k) (scratchAt B (k + 1)) 444 0)
    (h : CellRowAt B s w p k) (pad : PadAt B s) (hw : 1 < w) (lim : w ≤ 54) (hk : k < 11) :
    ∃ t, Steps im s 4440 4440 t ∧ t.pc = pc + 40#64 ∧ RegsPreserved scanUsed s t ∧
      CellRowAt B t w p (k + 1) ∧ MemEqOutside [(scratchAt B (k + 1), scratchAt B (k + 1) + 3552)] s t := by
  have hb : widthAt w p k ≤ 54 := by unfold widthAt; split <;> omega
  have h1 : scratchAt B k % 8 = 0 := by unfold scratchAt; omega
  have h2 : (scratchAt B k - 8 * widthAt w p k) % 8 = 0 := by unfold scratchAt; omega
  have h3 : scratchAt B (k + 1) % 8 = 0 := by unfold scratchAt; omega
  have hk12 : 4096 * (k + 1) + 8 * 444 ≤ 4096 * 12 := by
    have : k + 1 ≤ 11 := hk
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4096 this) _) (by decide)
  have h6a : B + 4096 * (k + 1) + 8 * 444 ≤ B + 4096 * 12 := by
    rw [Nat.add_assoc]; exact Nat.add_le_add_left hk12 B
  have h4a : B + 4096 * k + 8 * 444 ≤ B + 4096 * (k + 1) + 8 * 444 :=
    Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 4096 (Nat.le_succ k)) B) _
  have h4 : scratchAt B k + 8 * 444 ≤ MEMORY_BYTES := Nat.le_trans (Nat.le_trans h4a h6a) hBhi
  have h5 : scratchAt B k - 8 * widthAt w p k + 8 * 444 ≤ MEMORY_BYTES :=
    Nat.le_trans (Nat.add_le_add_right (Nat.sub_le _ _) _) h4
  have h6 : scratchAt B (k + 1) + 8 * 444 ≤ MEMORY_BYTES := Nat.le_trans h6a hBhi
  have h7 : Apart (scratchAt B k) (scratchAt B (k + 1)) 444 := by unfold Apart scratchAt; omega
  have h8 : Apart (scratchAt B k - 8 * widthAt w p k) (scratchAt B (k + 1)) 444 := by unfold Apart scratchAt; omega
  obtain ⟨t, st, pt, rt, _, _, wt, mt⟩ :=
    scan_run hc 444 (v := runVal w p k) (s := s) hp start h1 h2 h3 h4 h5 h6 h7 h8
      (window_at hB h pad hw lim hk)
  exact ⟨t, st, pt, rt, wt, mt⟩

private theorem transfer_pres {im : Image} (hc : Engine im) {s : MachineState} {a d n : Nat}
    (hp : s.pc = 0x5190) (ha : s.getReg .x8 = W a) (hd : s.getReg .x9 = W d)
    (hn : s.getReg .x10 = W n) (pos : 0 < n) (lo : 8 ≤ a)
    (aa : a % 8 = 0) (ad : d % 8 = 0)
    (na : a + 8 * n ≤ MEMORY_BYTES) (nd : d + 8 * n ≤ MEMORY_BYTES)
    (sep : a + 8 * n ≤ d ∨ d + 8 * n + 8 ≤ a) :
    ∃ t, Steps im s (5 + 10 * n + 1 + 2) (5 + 10 * n + 1 + 2) t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      t.getReg .x5 = s.getReg .x5 ∧ t.getReg .x6 = s.getReg .x6 ∧
      t.getReg .x10 = s.getReg .x10 ∧ t.getReg .x11 = s.getReg .x11 ∧
      t.getReg .x9 = W (d + 8 * n) ∧ t.getReg .x8 = W (a + 8 * n) ∧
      (∀ i < n, t.getMem (W (d + 8 * i)) = s.getMem (W (a + 8 * i))) ∧
      MemEqOutside [(d, d + 8 * n)] s t := by
  have e := negEight lo
  have hi : a ≤ MEMORY_BYTES := by omega
  have valid : accessValid (W (a - 8)) 8 = true := by
    apply accessValid_of_nat
    · rw [W_toNat (by unfold MEMORY_BYTES at hi; omega)]; omega
    · rw [W_toNat (by unfold MEMORY_BYTES at hi; omega)]; omega
  have su := symRun_sound setCopyBlock hc.copy s hp (by
    simp only [setCopyBlock.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, ha, e, valid])
  let u := setCopyBlock.res.toState s
  have u1 : u.getReg .x1 = s.getReg .x1 := rfl
  have u3 : u.getReg .x3 = 0x51a4#64 := rfl
  have ur : ScanRegs u a (a - 8) d n (u.getMem (W (a - 8))) := by
    refine ⟨ha, ?_, hd, hn, ?_⟩
    · change s.getReg .x8 + 0xfffffffffffffff8#64 = _; rw [ha, e]
    · change s.getMem (s.getReg .x8 + 0xfffffffffffffff8#64) = s.getMem (W (a - 8)); rw [ha, e]
  obtain ⟨v, uv, vp, vr, vd, va, vw, vm⟩ := copy_run hc.scan rfl ur pos lo aa ad na nd sep
  have ret := symRun_sound exitScanBlock hc.exit v vp trivial
  have x3 : v.getReg .x3 = 0x51a4#64 := (vr .x3 (by decide)).trans u3
  have p : (exitScanBlock.res.toState v).pc = 0x51a4 := by
    change v.getReg .x3 &&& ~~~1#64 = _; rw [x3]; rfl
  have done := symRun_sound copyExitBlock hc.done _ p trivial
  refine ⟨_, ((su.trans uv).trans ret).trans done, ?_, vr .x5 (by decide), vr .x6 (by decide),
    vr .x10 (by decide), vr .x11 (by decide), vd, va, vw, vm⟩
  change v.getReg .x1 &&& ~~~1#64 = _
  rw [vr .x1 (by decide), u1]

private theorem dual_chunk_data {s : MachineState} {p k n d : Nat}
    (hn : n ≤ 444) (hk : k ≤ 11)
    (h : ∀ i < n, s.getMem (W (d + 8 * i)) = W (WDp.count 54 p k i)) :
    DataAt (WDp.Dual.chunk (p, k, n)) d s := by
  apply data_words
  intro i hi
  rw [WDp.Dual.cells_value hi (.inl hn) hk]
  rw [WDp.Dual.cells_length] at hi
  exact h i hi

private theorem dual_chunk449_data {s : MachineState} {p k d : Nat}
    (hk : k ≤ 11) (hdeg : 449 ≤ dpDegree 54 p k + 1)
    (hlo : ∀ i < 444, s.getMem (W (d + 8 * i)) = W (WDp.count 54 p k i))
    (hhi : ∀ i < 5, s.getMem (W (d + 8 * (444 + i))) = W (WDp.count 54 p k (dpDegree 54 p k - (444 + i)))) :
    DataAt (WDp.Dual.chunk (p, k, 449)) d s := by
  apply data_words
  intro i hi
  rw [WDp.Dual.cells_value hi (.inr hdeg) hk]
  rw [WDp.Dual.cells_length] at hi
  dsimp only at hi ⊢
  by_cases hlt : i < 444
  · exact hlo i hlt
  · have h1 := hhi (i - 444) (by omega)
    rw [show 444 + (i - 444) = i by omega] at h1
    rw [h1, WDp.count_reflect (w := 54) (by decide) p k i (by omega)]

private theorem eval_emit_at {im : Image} (hc : Engine im) {B p k d n : Nat} {s : MachineState}
    (hp : s.pc = 0x5170)
    (hB8 : B % 8 = 0) (hB : 432 ≤ B) (hBhi : B + 4096 * 12 ≤ d)
    (hd8 : d % 8 = 0) (hdhi : d + 8 * n ≤ MEMORY_BYTES)
    (hn1 : 1 ≤ n) (hn2 : n ≤ 444) (hk : k < 11)
    (h11 : s.getReg .x11 = W (scratchAt B k))
    (h12 : s.getReg .x12 = W (scratchAt B k - 8 * widthAt 54 p k))
    (h9 : s.getReg .x9 = W d) (h10 : s.getReg .x10 = W n)
    (hrow : CellRowAt B s 54 p k) (hpad : PadAt B s) :
    ∃ t, Steps im s (4457 + 10 * n) (4457 + 10 * n) t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      t.getReg .x5 = s.getReg .x5 ∧ t.getReg .x6 = s.getReg .x6 ∧
      t.getReg .x10 = W n ∧ t.getReg .x11 = W (scratchAt B (k + 1)) ∧
      t.getReg .x9 = W (d + 8 * n) ∧
      CellRowAt B t 54 p (k + 1) ∧ PadAt B t ∧
      (∀ i < n, t.getMem (W (d + 8 * i)) = W (WDp.count 54 p (k + 1) i)) ∧
      MemEqOutside [(scratchAt B (k + 1), scratchAt B (k + 1) + 3552), (d, d + 8 * n)] s t := by
  have st := symRun_sound setRowBlock hc.row s hp trivial
  let u := setRowBlock.res.toState s
  have u1 : u.getReg .x1 = s.getReg .x1 := rfl
  have u3 : u.getReg .x3 = 0x518c#64 := rfl
  have enext : s.getReg .x11 + 4096#64 = W (scratchAt B (k + 1)) := by
    rw [h11]; unfold W; rw [bv_ofNat_add, show scratchAt B k + 4096 = scratchAt B (k + 1) by unfold scratchAt; omega]
  have ur : ScanRegs u (scratchAt B k) (scratchAt B k - 8 * widthAt 54 p k) (scratchAt B (k + 1)) 444 0 :=
    ⟨h11, h12, enext, rfl, rfl⟩
  obtain ⟨v, uv, vp, vr, vrow, vm⟩ :=
    build_row_at hc.scan rfl hB8 hB (by omega) ur hrow hpad (by decide) (by decide) hk
  have ret := symRun_sound exitScanBlock hc.exit v vp trivial
  let w0 := exitScanBlock.res.toState v
  have w0pc : w0.pc = 0x518c := by
    change v.getReg .x3 &&& ~~~1#64 = _
    rw [vr .x3 (by decide), u3]; rfl
  have take := symRun_sound takeRowBlock hc.take w0 w0pc trivial
  let w1 := takeRowBlock.res.toState w0
  have w1_11 : w1.getReg .x11 = W (scratchAt B (k + 1)) := (vr .x11 (by decide)).trans enext
  have w1_9 : w1.getReg .x9 = W d := (vr .x9 (by decide)).trans h9
  have w1_10 : w1.getReg .x10 = W n := (vr .x10 (by decide)).trans h10
  obtain ⟨t, wt, tpc, t5, t6, t10, t11, t9, _, tw, tm⟩ :=
    transfer_pres hc (s := w1) (a := scratchAt B (k + 1)) (d := d) (n := n)
      rfl w1_11 w1_9 w1_10 hn1 (by unfold scratchAt; omega) (by unfold scratchAt; omega) hd8
      (by unfold scratchAt; omega) hdhi (.inl (by unfold scratchAt; omega))
  have vpad : PadAt B v := padAt_write hB (by omega) hpad vm
  have tpad : PadAt B t := by
    intro k' hk' j lo hi
    rw [read_away tm (by unfold scratchAt at *; omega) (by unfold scratchAt; omega)]
    exact vpad k' hk' j lo hi
  have trow : CellRowAt B t 54 p (k + 1) := by
    intro i hi
    rw [read_away tm (by unfold scratchAt at *; omega) (by unfold scratchAt; omega)]
    exact vrow i hi
  have tfr : MemEqOutside [(scratchAt B (k + 1), scratchAt B (k + 1) + 3552), (d, d + 8 * n)] s t := by
    intro q hq
    have hq1 := hq _ (List.mem_cons_self ..)
    have hq2 := hq _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact (out1 tm q hq2).trans (out1 vm q hq1)
  have steps_eq := ((((st.trans uv).trans ret).trans take).trans wt)
  change Steps im s (7 + 4440 + 1 + 1 + (5 + 10 * n + 1 + 2))
    (7 + 4440 + 1 + 1 + (5 + 10 * n + 1 + 2)) t at steps_eq
  refine ⟨t, Steps.of_eq steps_eq (by omega) (by omega),
    by rw [tpc]; change (v.getReg .x1 &&& ~~~1#64) = _; rw [vr .x1 (by decide), u1],
    t5.trans (vr .x5 (by decide)), t6.trans (vr .x6 (by decide)),
    t10.trans w1_10, t11.trans w1_11, t9, trow, tpad,
    fun i hi => (tw i hi).trans (vrow i (by omega)), tfr⟩

private theorem take_emit_at {im : Image} (hc : Engine im) {B p k d n : Nat} {s : MachineState}
    (hp : s.pc = 0x518c)
    (hB8 : B % 8 = 0) (hB : 432 ≤ B) (hBhi : B + 4096 * 12 ≤ d)
    (hd8 : d % 8 = 0) (hdhi : d + 8 * n ≤ MEMORY_BYTES)
    (hn1 : 1 ≤ n) (hn2 : n ≤ 444) (hk : k ≤ 11)
    (h11 : s.getReg .x11 = W (scratchAt B k))
    (h9 : s.getReg .x9 = W d) (h10 : s.getReg .x10 = W n)
    (hrow : CellRowAt B s 54 p k) :
    ∃ t, Steps im s (9 + 10 * n) (9 + 10 * n) t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      t.getReg .x11 = W (scratchAt B k) ∧ t.getReg .x9 = W (d + 8 * n) ∧
      DataAt (WDp.Dual.chunk (p, k, n)) d t ∧
      MemEqOutside [(d, d + 8 * n)] s t := by
  have take := symRun_sound takeRowBlock hc.take s hp trivial
  let u := takeRowBlock.res.toState s
  obtain ⟨t, ut, tpc, _, _, _, t11, t9, _, tw, tm⟩ :=
    transfer_pres hc (s := u) (a := scratchAt B k) (d := d) (n := n)
      rfl h11 h9 h10 hn1 (by unfold scratchAt; omega) (by unfold scratchAt; omega) hd8
      (by unfold scratchAt; omega) hdhi (.inl (by unfold scratchAt; omega))
  have run := take.trans ut
  change Steps im s (1 + (5 + 10 * n + 1 + 2)) (1 + (5 + 10 * n + 1 + 2)) t at run
  refine ⟨t, Steps.of_eq run (by omega) (by omega), tpc, t11.trans h11, t9,
    dual_chunk_data hn2 hk (fun i hi => (tw i hi).trans (hrow i (by omega))), tm⟩

/-! ### 5. 5-word reflection loop (`0x7a68` and `0x7adc`) -/

def reflectCode : List (BitVec 32) :=
  [0x00033383#32, 0x0074b023#32, 0xff830313#32, 0x00848493#32, 0xfe5318e3#32]

shrincs_block reflectBlock := symRun {} reflectCode 0x1000#64 6

private theorem reflect_step {im : Image} {pc : Word} (hc : CodeAt im pc reflectCode)
    {s : MachineState} {src stop dst : Nat}
    (hp : s.pc = pc) (h6 : s.getReg .x6 = W src) (h5 : s.getReg .x5 = W stop)
    (h9 : s.getReg .x9 = W dst)
    (hs8 : src % 8 = 0) (hsLo : 8 ≤ src) (hsHi : src + 8 ≤ MEMORY_BYTES)
    (hd8 : dst % 8 = 0) (hdHi : dst + 8 ≤ MEMORY_BYTES) (hst : stop < MEMORY_BYTES) :
    ∃ t, Steps im s 5 5 t ∧
      t.pc = (if src - 8 = stop then pc + 20#64 else pc) ∧
      t.getReg .x6 = W (src - 8) ∧ t.getReg .x5 = W stop ∧ t.getReg .x9 = W (dst + 8) ∧
      t.getMem (W dst) = s.getMem (W src) ∧
      MemEqOutside [(dst, dst + 8)] s t := by
  have vs : accessValid (W src + 0#64) 8 = true := by
    rw [BitVec.add_zero]; apply accessValid_of_nat <;>
    (rw [W_toNat (by unfold MEMORY_BYTES at *; omega)]; omega)
  have vd : accessValid (W dst + 0#64) 8 = true := by
    rw [BitVec.add_zero]; apply accessValid_of_nat <;>
    (rw [W_toNat (by unfold MEMORY_BYTES at *; omega)]; omega)
  have run := symRun_reloc reflectBlock rfl hc s hp (by
    simp only [Result.obligs, reflectBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      h6, h9, vs, vd, and_self])
  let q := reflectBlock.res.pc.eval s + (pc - 0x1000#64)
  let t := reflectBlock.res.st.toState s q
  have step6 : s.getReg .x6 + 0xfffffffffffffff8#64 = W (src - 8) := by rw [h6, negEight hsLo]
  have step9 : s.getReg .x9 + 8#64 = W (dst + 8) := by rw [h9]; exact bv_ofNat_add dst 8
  have fin : s.getReg .x6 + 0xfffffffffffffff8#64 = s.getReg .x5 ↔ src - 8 = stop := by
    rw [step6, h5, ← BitVec.toNat_inj, W_toNat (by unfold MEMORY_BYTES at *; omega),
      W_toNat (by unfold MEMORY_BYTES at *; omega)]
  refine ⟨t, run, ?_, step6, h5, step9, ?_, ?_⟩
  · dsimp only [t, SymState.toState_pc, q]
    simp only [reflectBlock.res, E.eval, BinOp.eval, CmpOp.eval, bne_iff_ne, ne_eq, fin]
    split_ifs
    · simpa only [BitVec.add_zero] using bv_reloc_off pc 0#64 4116#64 20#64 rfl
    · simpa only [BitVec.add_zero] using bv_reloc_off pc 0#64 4096#64 0#64 rfl
  · rw [show t = reflectBlock.res.st.toState s q from rfl, SymState.toState_getMem]
    simp only [reflectBlock.res, memEval, Addr.eval, E.eval, h6, h9,
      BitVec.add_zero, if_true]
  · change MemEqOutside [(dst, dst + 8)] s (reflectBlock.res.st.toState s q)
    apply SymState.memEqOutside
    intro kv hk b hb
    simp only [reflectBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    subst kv
    have out := hb _ (List.mem_cons_self ..)
    rintro rfl
    change (s.getReg .x9 + 0#64).toNat < dst ∨ dst + 8 ≤ (s.getReg .x9 + 0#64).toNat at out
    rw [h9, BitVec.add_zero, W_toNat (by unfold MEMORY_BYTES at *; omega)] at out
    omega

private theorem reflect_go {im : Image} {pc : Word} (hc : CodeAt im pc reflectCode) (n : Nat)
    {s : MachineState} {src dst : Nat}
    (hp : s.pc = pc) (hn : 0 < n)
    (h6 : s.getReg .x6 = W src) (h5 : s.getReg .x5 = W (src - 8 * n)) (h9 : s.getReg .x9 = W dst)
    (hs8 : src % 8 = 0) (hsLo : 8 * n ≤ src) (hsHi : src + 8 ≤ MEMORY_BYTES)
    (hd8 : dst % 8 = 0) (hdHi : dst + 8 * n ≤ MEMORY_BYTES) (hsep : src + 8 ≤ dst) :
    ∃ t, Steps im s (5 * n) (5 * n) t ∧ t.pc = pc + 20#64 ∧
      t.getReg .x9 = W (dst + 8 * n) ∧
      (∀ i < n, t.getMem (W (dst + 8 * i)) = s.getMem (W (src - 8 * i))) ∧
      MemEqOutside [(dst, dst + 8 * n)] s t := by
  induction n generalizing s src dst with
  | zero => omega
  | succ m ih =>
    obtain ⟨u, su, up, u6, u5, u9, uw, um⟩ :=
      reflect_step hc hp h6 h5 h9 hs8 (by omega) hsHi hd8 (by omega) (by omega)
    cases m with
    | zero =>
      rw [if_pos (by omega)] at up
      refine ⟨u, su, up, u9, ?_, um⟩
      intro i hi
      obtain rfl : i = 0 := by omega
      simpa only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero] using uw
    | succ m' =>
      rw [if_neg (by omega)] at up
      rw [show src - 8 * (m' + 1 + 1) = (src - 8) - 8 * (m' + 1) by omega] at u5
      obtain ⟨t, ut, tp, t9, tw, tm⟩ := ih up (by omega) u6 u5 u9
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨t, Steps.of_eq (su.trans ut) (by omega) (by omega), tp,
        by rw [t9, show dst + 8 + 8 * (m' + 1) = dst + 8 * (m' + 1 + 1) by omega], ?_, ?_⟩
      · intro i hi
        cases i with
        | zero =>
          simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero]
          rw [read_away tm (by omega) (by omega)]; exact uw
        | succ i' =>
          have h1 := tw i' (by omega)
          rw [show dst + 8 + 8 * i' = dst + 8 * (i' + 1) by omega,
              show src - 8 - 8 * i' = src - 8 * (i' + 1) by omega] at h1
          rw [h1, read_away um (by omega) (by omega)]
      · intro q hq
        have hq1 := hq _ (List.mem_cons_self ..)
        exact (out1 tm q (by omega)).trans (out1 um q (by omega))

/-! ### 6. Pre-boot (`preBootCode` @ `0x7b20 -> 0x52a0`) -/

def poolSmall : List Byte :=
  Mid.dataBytes ++ WDp.Dual.metadata ++ Mid.Pack.literals ++ Mid.Clip.constants

theorem poolSmall_length : poolSmall.length = 2128 := by
  simp only [poolSmall, List.length_append, Mid.bytes_len, Mid.Pack.lit_len, Mid.Clip.const_len]
  have h : WDp.Dual.metadata.length = 32 := by
    rw [WDp.Dual.metadata, Survive.wordsLE_length]; rfl
  rw [h]

theorem poolSmall_match : Lz.bytesMatch poolSmall Lz.sgPoolMid 0 = true := by decide +kernel

def preACode : List (BitVec 32) := preBootCode.take 5
def preBCode : List (BitVec 32) := (preBootCode.drop 5).take 5
def preCCode : List (BitVec 32) := preBootCode.drop 10

shrincs_block preABlock := symRun {} preACode 0x7b20#64 6
shrincs_block preBBlock := symRun {} preBCode 0x7b34#64 6
shrincs_block preCBlock := symRun {} preCCode 0x7b48#64 4

abbrev preBootSteps : Nat := 5 + 628 + 5 + LzSg.poolUnpackSteps + 3

theorem preBoot_run {im : Image} (hP : CodeAt im 0x7b20#64 preBootCode)
    (hE : Engine im) (hSt : CodeAt im 0x5368#64 LzSg.stage) {s : MachineState}
    (hp : s.pc = 0x7b20#64) (hsp : s.getReg .x2 = W 0xfff470)
    (hdata : DataAt LzSg.poolPacked 0xfff470 s)
    (hzero : ∀ a : Word, 0xfdf000 ≤ a.toNat → a.toNat < 0xfdf850 → s.getMem a = 0#64) :
    ∃ t k, k ≤ preBootSteps ∧ Steps im s k k t ∧ t.pc = 0x52a0#64 ∧
      t.getReg .x2 = W 0xfff660 ∧ DataAt poolSmall 0xfdf000 t ∧
      MemEqOutside [(0xfdf000, 0xfdfa40)] s t := by
  have hcA : CodeAt im 0x7b20#64 preACode := CodeAt.sub hP 0 5 (by decide)
  have hcB : CodeAt im 0x7b34#64 preBCode := CodeAt.sub hP 5 5 (by decide)
  have hcC : CodeAt im 0x7b48#64 preCCode := CodeAt.sub hP 10 3 (by decide)
  have rA := symRun_sound preABlock hcA s hp trivial
  let u1 := preABlock.res.toState s
  have u1_8 : u1.getReg .x8 = W 0xfff470 := hsp
  have u1_1 : u1.getReg .x1 = 0x7b34#64 := rfl
  have u1m : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  obtain ⟨u2, rT, u2pc, _, _, _, _, _, _, u2w, u2m⟩ :=
    transfer_pres hE (s := u1) (a := 0xfff470) (d := 0xfdf850) (n := 62)
      rfl u1_8 rfl rfl (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (.inr (by decide))
  have u2pc' : u2.pc = 0x7b34#64 := by rw [u2pc, u1_1]; rfl
  have u2data : DataAt LzSg.poolPacked 0xfdf850 u2 := by
    intro i hi
    have hlen : LzSg.poolPacked.length = 496 := by
      rw [LzSg.poolPacked, Lz.natBytes_length]
    rw [hlen] at hi
    exact (u2w i (by omega)).trans (hdata i (by omega))
  have rB := symRun_sound preBBlock hcB u2 u2pc' trivial
  let u3 := preBBlock.res.toState u2
  have u3m : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
  obtain ⟨u4, j, hj, rU, u4pc, u4pool, u4m⟩ :=
    LzSg.pool_unpack_run hSt poolSmall_length poolSmall_match u3 (retPC := 0x7b48#64) rfl rfl (by decide)
      rfl rfl rfl (fun i hi => (u3m _).trans (u2data i hi))
      (fun a lo hi => by
        rw [u3m, out1 u2m a (by omega), u1m]
        exact hzero a lo hi)
  have rC := symRun_sound preCBlock hcC u4 u4pc trivial
  let t := preCBlock.res.toState u4
  have tm : ∀ a, t.getMem a = u4.getMem a := SymState.memEq_of_nil rfl u4 _
  refine ⟨t, 5 + (5 + 10 * 62 + 1 + 2) + 5 + j + 3, by unfold preBootSteps; omega,
    (((rA.trans rT).trans rB).trans rU).trans rC, rfl, rfl,
    fun i hi => (tm _).trans (u4pool i hi), ?_⟩
  intro q hq
  have hq1 := hq _ (List.mem_cons_self ..)
  rw [tm, out1 u4m q hq1, u3m, out1 u2m q (by omega), u1m]

/-! ### 7. Dual block & `Mid.Pack.pool` synthesis (`dualCode` @ `0x7a00 -> 0x1604`) -/

def dualInitCode : List (BitVec 32) := dualCode.take 6
def dualP0SeedCode : List (BitVec 32) := (dualCode.drop 6).take 8
def dualP0CallCode : List (BitVec 32) := (dualCode.drop 14).take 2
def dualP0NextCode : List (BitVec 32) := (dualCode.drop 16).take 2
def dualP0TailACode : List (BitVec 32) := (dualCode.drop 18).take 3
def dualP0TailBCode : List (BitVec 32) := (dualCode.drop 21).take 3
def dualP0ReflInitCode : List (BitVec 32) := (dualCode.drop 24).take 2
def dualP8SeedCode : List (BitVec 32) := (dualCode.drop 31).take 9
def dualP8CallCode : List (BitVec 32) := (dualCode.drop 40).take 2
def dualP8NextCode : List (BitVec 32) := (dualCode.drop 42).take 3
def dualP8TailACode : List (BitVec 32) := (dualCode.drop 45).take 3
def dualP8DupCode : List (BitVec 32) := (dualCode.drop 48).take 2
def dualP8TailBCode : List (BitVec 32) := (dualCode.drop 50).take 3
def dualP8ReflInitCode : List (BitVec 32) := (dualCode.drop 53).take 2
def dualTailCopyCode : List (BitVec 32) := (dualCode.drop 60).take 4
def dualFinishCode : List (BitVec 32) := dualCode.drop 64

shrincs_block dualInitBlock := symRun {} dualInitCode 0x7a00#64 7
shrincs_block dualP0SeedBlock := symRun {} dualP0SeedCode 0x7a18#64 9
shrincs_block dualP0CallBlock := symRun {} dualP0CallCode 0x7a38#64 3
shrincs_block dualP0NextBlock := symRun {} dualP0NextCode 0x7a40#64 3
shrincs_block dualP0TailABlock := symRun {} dualP0TailACode 0x7a48#64 4
shrincs_block dualP0TailBBlock := symRun {} dualP0TailBCode 0x7a54#64 4
shrincs_block dualP0ReflInitBlock := symRun {} dualP0ReflInitCode 0x7a60#64 3
shrincs_block dualP8SeedBlock := symRun {} dualP8SeedCode 0x7a7c#64 10
shrincs_block dualP8CallBlock := symRun {} dualP8CallCode 0x7aa0#64 3
shrincs_block dualP8NextBlock := symRun {} dualP8NextCode 0x7aa8#64 4
shrincs_block dualP8TailABlock := symRun {} dualP8TailACode 0x7ab4#64 4
shrincs_block dualP8DupBlock := symRun {} dualP8DupCode 0x7ac0#64 3
shrincs_block dualP8TailBBlock := symRun {} dualP8TailBCode 0x7ac8#64 4
shrincs_block dualP8ReflInitBlock := symRun {} dualP8ReflInitCode 0x7ad4#64 3
shrincs_block dualTailCopyBlock := symRun {} dualTailCopyCode 0x7af0#64 5
shrincs_block dualFinishBlock := symRun {} dualFinishCode 0x7b00#64 4

private def p0Specs : Nat → Nat → List WDp.Dual.Spec
  | _, 0 => []
  | k, m + 1 => (0, k + 1, 27 + 26 * k) :: p0Specs (k + 1) m

private def p0Steps : Nat → Nat → Nat
  | _, 0 => 0
  | k, m + 1 => (4461 + 10 * (27 + 26 * k)) + p0Steps (k + 1) m

private theorem p0_loop {im : Image} (hE : Engine im) (hC : CodeAt im 0x7a38#64 dualP0CallCode)
    (hN : CodeAt im 0x7a40#64 dualP0NextCode) (m : Nat) :
    ∀ {k d : Nat} {s : MachineState},
    0 < m → k + m = 9 → d % 8 = 0 → 0xfea4e8 ≤ d → d + 8 * WDp.Dual.size (p0Specs k m) ≤ 0xfecbc0 →
    s.pc = 0x7a38#64 → s.getReg .x11 = W (scratchAt 0xfc0800 k) →
    s.getReg .x9 = W d → s.getReg .x10 = W (27 + 26 * k) → s.getReg .x5 = W 261 →
    CellRowAt 0xfc0800 s 54 0 k → PadAt 0xfc0800 s →
    ∃ t, Steps im s (p0Steps k m) (p0Steps k m) t ∧
      t.pc = 0x7a48#64 ∧ t.getReg .x11 = W (scratchAt 0xfc0800 9) ∧
      t.getReg .x9 = W (d + 8 * WDp.Dual.size (p0Specs k m)) ∧
      CellRowAt 0xfc0800 t 54 0 9 ∧ PadAt 0xfc0800 t ∧
      DataAt ((p0Specs k m).flatMap WDp.Dual.chunk) d t ∧
      MemEqOutside [(0xfc0800, 0xfcc5e0), (d, d + 8 * WDp.Dual.size (p0Specs k m))] s t := by
  induction m with
  | zero =>
    intro k d s hm; omega
  | succ m' ih =>
    intro k d s _ hkm hd8 hdLo hdHi hp h11 h9 h10 h5 hrow hpad
    have hrc := symRun_sound dualP0CallBlock hC s hp trivial
    let u1 := dualP0CallBlock.res.toState s
    have u1_1 : u1.getReg .x1 = 0x7a40#64 := rfl
    have u1_5 : u1.getReg .x5 = s.getReg .x5 := rfl
    have hw : widthAt 54 0 k = 53 := by unfold widthAt; simp
    have u1_12 : u1.getReg .x12 = W (scratchAt 0xfc0800 k - 8 * widthAt 54 0 k) := by
      change s.getReg .x11 + 0xfffffffffffffe58#64 = _
      rw [h11, hw]
      have eq : W (scratchAt 0xfc0800 k) = W (scratchAt 0xfc0800 k - 424) + 424#64 := by
        unfold W; rw [bv_ofNat_add, Nat.sub_add_cancel (by unfold scratchAt; omega)]
      rw [eq, BitVec.add_assoc]; exact BitVec.add_zero _
    have hn2 : 27 + 26 * k ≤ 444 := by omega
    have hsz : WDp.Dual.size (p0Specs k (m' + 1)) = (27 + 26 * k) + WDp.Dual.size (p0Specs (k + 1) m') := by
      simp [p0Specs, WDp.Dual.size]
    obtain ⟨u2, rE, u2pc, u2_5, _, u2_10, u2_11, u2_9, u2row, u2pad, u2w, u2fr⟩ :=
      eval_emit_at hE (B := 0xfc0800) (p := 0) (k := k) (d := d) (n := 27 + 26 * k) (s := u1) rfl
        (by decide) (by decide) (by omega) hd8 (by unfold MEMORY_BYTES; omega) (by omega) hn2 (by omega)
        h11 u1_12 h9 h10 hrow hpad
    have u2pc' : u2.pc = 0x7a40#64 := by rw [u2pc, u1_1]; rfl
    have hrn := symRun_sound dualP0NextBlock hN u2 u2pc' trivial
    let u3 := dualP0NextBlock.res.toState u2
    have u3_10 : u3.getReg .x10 = W (27 + 26 * (k + 1)) := by
      change u2.getReg .x10 + 26#64 = _
      rw [u2_10, W, bv_ofNat_add]; congr 1
    have u3_5 : u3.getReg .x5 = W 261 := (u2_5.trans u1_5).trans h5
    have hcmp : u2.getReg .x10 + 26#64 = u2.getReg .x5 ↔ k + 1 = 9 := by
      rw [show u2.getReg .x10 + 26#64 = W (27 + 26 * (k + 1)) from u3_10, u2_5, u1_5, h5,
        ← BitVec.toNat_inj, W_toNat (by omega), W_toNat (by decide)]
      omega
    have u3pc : u3.pc = (if k + 1 = 9 then 0x7a48#64 else 0x7a38#64) := by
      change (if (u2.getReg .x10 + 26#64 != u2.getReg .x5) then 0x7a38#64 else 0x7a48#64) = _
      simp only [bne_iff_ne, ne_eq, hcmp, ite_not]
    have hchunk : DataAt (WDp.Dual.chunk (0, k + 1, 27 + 26 * k)) d u3 :=
      dual_chunk_data hn2 (by omega) u2w
    have hstep1 : Steps im s (4461 + 10 * (27 + 26 * k)) (4461 + 10 * (27 + 26 * k)) u3 := by
      have r := (hrc.trans rE).trans hrn
      change Steps im s (2 + (4457 + 10 * (27 + 26 * k)) + 2) (2 + (4457 + 10 * (27 + 26 * k)) + 2) u3 at r
      exact Steps.of_eq r (by omega) (by omega)
    cases m' with
    | zero =>
      have hk8 : k + 1 = 9 := by omega
      rw [if_pos hk8] at u3pc
      have hsz0 : WDp.Dual.size (p0Specs k 1) = 27 + 26 * k := by simp [p0Specs, WDp.Dual.size]
      have hch0 : (p0Specs k 1).flatMap WDp.Dual.chunk = WDp.Dual.chunk (0, k + 1, 27 + 26 * k) := by
        simp [p0Specs]
      refine ⟨u3, Steps.of_eq hstep1 (by simp [p0Steps]) (by simp [p0Steps]),
        u3pc, by rwa [hk8] at u2_11, by rw [hsz0]; exact u2_9,
        by rwa [hk8] at u2row, u2pad, by rw [hch0]; exact hchunk, ?_⟩
      intro q hq
      have hq1 := hq _ (List.mem_cons_self ..)
      have hq2 := hq _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      dsimp only at hq1 hq2; rw [hsz0] at hq2
      exact out2 u2fr q (out_scratch (K := 10) (by omega) (by omega)) hq2
    | succ m'' =>
      rw [if_neg (by omega)] at u3pc
      obtain ⟨t, rt, tpc, t11, t9, trow, tpad, td, tfr⟩ :=
        ih (k := k + 1) (d := d + 8 * (27 + 26 * k)) (s := u3) (by omega) (by omega) (by omega)
          (by omega) (by rw [hsz] at hdHi; omega) u3pc u2_11 u2_9 u3_10 u3_5 u2row u2pad
      have hchKeep : DataAt (WDp.Dual.chunk (0, k + 1, 27 + 26 * k)) d t := by
        apply keep_data hchunk
        · intro q lo hi
          rw [chunk_len_eq] at hi
          exact out2 tfr q (by omega) (by omega)
        · rw [chunk_len_eq]; unfold MEMORY_BYTES; omega
      have hjoin : DataAt ((p0Specs k (m'' + 2)).flatMap WDp.Dual.chunk) d t := by
        simp only [p0Specs, List.flatMap_cons]
        exact joinData hchKeep td (by rw [chunk_len_eq]) (by rw [chunk_len_eq]; omega)
      refine ⟨t, Steps.of_eq (hstep1.trans rt) (by simp [p0Steps]) (by simp [p0Steps]), tpc, t11,
        by rw [t9, hsz]; congr 1; omega, trow, tpad, hjoin, ?_⟩
      intro q hq
      have hq1 := hq _ (List.mem_cons_self ..)
      have hq2 := hq _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      dsimp only at hq1 hq2; rw [hsz] at hq2
      exact (out2 tfr q hq1 (by omega)).trans (out2 u2fr q (out_scratch (K := 10) (by omega) (by omega)) (by omega))

private def p8Len (k : Nat) : Nat := 27 + 26 * k + (k + 1) / 2
private def p8Step (k : Nat) : Nat := 27 - k % 2

private def p8Specs : Nat → Nat → List WDp.Dual.Spec
  | _, 0 => []
  | k, m + 1 => (8, k + 1, p8Len k) :: p8Specs (k + 1) m

private def p8Steps : Nat → Nat → Nat
  | _, 0 => 0
  | k, m + 1 => (4462 + 10 * p8Len k) + p8Steps (k + 1) m

private theorem p8_loop {im : Image} (hE : Engine im) (hC : CodeAt im 0x7aa0#64 dualP8CallCode)
    (hN : CodeAt im 0x7aa8#64 dualP8NextCode) (m : Nat) :
    ∀ {k d : Nat} {s : MachineState},
    0 < m → k + m = 8 → d % 8 = 0 → 0xfee588 ≤ d → d + 8 * WDp.Dual.size (p8Specs k m) ≤ 0xff0388 →
    s.pc = 0x7aa0#64 → s.getReg .x11 = W (scratchAt 0xfd0800 k) →
    s.getReg .x9 = W d → s.getReg .x10 = W (p8Len k) →
    s.getReg .x6 = W (p8Step k) → s.getReg .x5 = W 239 →
    CellRowAt 0xfd0800 s 54 8 k → PadAt 0xfd0800 s →
    ∃ t, Steps im s (p8Steps k m) (p8Steps k m) t ∧
      t.pc = 0x7ab4#64 ∧ t.getReg .x11 = W (scratchAt 0xfd0800 8) ∧
      t.getReg .x9 = W (d + 8 * WDp.Dual.size (p8Specs k m)) ∧
      CellRowAt 0xfd0800 t 54 8 8 ∧ PadAt 0xfd0800 t ∧
      DataAt ((p8Specs k m).flatMap WDp.Dual.chunk) d t ∧
      MemEqOutside [(0xfd0800, 0xfdb5e0), (d, d + 8 * WDp.Dual.size (p8Specs k m))] s t := by
  induction m with
  | zero =>
    intro k d s hm; omega
  | succ m' ih =>
    intro k d s _ hkm hd8 hdLo hdHi hp h11 h9 h10 h6 h5 hrow hpad
    have hrc := symRun_sound dualP8CallBlock hC s hp trivial
    let u1 := dualP8CallBlock.res.toState s
    have u1_1 : u1.getReg .x1 = 0x7aa8#64 := rfl
    have u1_5 : u1.getReg .x5 = s.getReg .x5 := rfl
    have u1_6 : u1.getReg .x6 = s.getReg .x6 := rfl
    have hw : widthAt 54 8 k = 54 := by unfold widthAt; rw [if_pos (by omega)]
    have u1_12 : u1.getReg .x12 = W (scratchAt 0xfd0800 k - 8 * widthAt 54 8 k) := by
      change s.getReg .x11 + 0xfffffffffffffe50#64 = _
      rw [h11, hw]
      have eq : W (scratchAt 0xfd0800 k) = W (scratchAt 0xfd0800 k - 432) + 432#64 := by
        unfold W; rw [bv_ofNat_add, Nat.sub_add_cancel (by unfold scratchAt; omega)]
      rw [eq, BitVec.add_assoc]; exact BitVec.add_zero _
    have hn1 : 1 ≤ p8Len k := by unfold p8Len; omega
    have hn2 : p8Len k ≤ 444 := by unfold p8Len; omega
    have hsz : WDp.Dual.size (p8Specs k (m' + 1)) = p8Len k + WDp.Dual.size (p8Specs (k + 1) m') := by
      simp [p8Specs, WDp.Dual.size]
    obtain ⟨u2, rE, u2pc, u2_5, u2_6, u2_10, u2_11, u2_9, u2row, u2pad, u2w, u2fr⟩ :=
      eval_emit_at hE (B := 0xfd0800) (p := 8) (k := k) (d := d) (n := p8Len k) (s := u1) rfl
        (by decide) (by decide) (by omega) hd8 (by unfold MEMORY_BYTES; omega) hn1 hn2 (by omega)
        h11 u1_12 h9 h10 hrow hpad
    have u2pc' : u2.pc = 0x7aa8#64 := by rw [u2pc, u1_1]; rfl
    have hrn := symRun_sound dualP8NextBlock hN u2 u2pc' trivial
    let u3 := dualP8NextBlock.res.toState u2
    have u3_10 : u3.getReg .x10 = W (p8Len (k + 1)) := by
      change u2.getReg .x10 + u2.getReg .x6 = _
      rw [u2_10, u2_6, u1_6, h6, W, bv_ofNat_add]; congr 1; unfold p8Len p8Step; omega
    have u3_6 : u3.getReg .x6 = W (p8Step (k + 1)) := by
      change u2.getReg .x6 ^^^ 1#64 = _
      rw [u2_6, u1_6, h6]
      unfold p8Step
      have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hmod with hm | hm
      · rw [hm, show (k + 1) % 2 = 1 by omega]; decide
      · rw [hm, show (k + 1) % 2 = 0 by omega]; decide
    have u3_5 : u3.getReg .x5 = W 239 := (u2_5.trans u1_5).trans h5
    have hcmp : u2.getReg .x10 + u2.getReg .x6 = u2.getReg .x5 ↔ k + 1 = 8 := by
      rw [show u2.getReg .x10 + u2.getReg .x6 = W (p8Len (k + 1)) from u3_10, u2_5, u1_5, h5,
        ← BitVec.toNat_inj, W_toNat (by unfold p8Len; omega), W_toNat (by decide)]
      unfold p8Len; omega
    have u3pc : u3.pc = (if k + 1 = 8 then 0x7ab4#64 else 0x7aa0#64) := by
      change (if (u2.getReg .x10 + u2.getReg .x6 != u2.getReg .x5) then 0x7aa0#64 else 0x7ab4#64) = _
      simp only [bne_iff_ne, ne_eq, hcmp, ite_not]
    have hchunk : DataAt (WDp.Dual.chunk (8, k + 1, p8Len k)) d u3 :=
      dual_chunk_data hn2 (by omega) u2w
    have hstep1 : Steps im s (4462 + 10 * p8Len k) (4462 + 10 * p8Len k) u3 := by
      have r := (hrc.trans rE).trans hrn
      change Steps im s (2 + (4457 + 10 * p8Len k) + 3) (2 + (4457 + 10 * p8Len k) + 3) u3 at r
      exact Steps.of_eq r (by omega) (by omega)
    cases m' with
    | zero =>
      have hk8 : k + 1 = 8 := by omega
      rw [if_pos hk8] at u3pc
      have hsz0 : WDp.Dual.size (p8Specs k 1) = p8Len k := by simp [p8Specs, WDp.Dual.size]
      have hch0 : (p8Specs k 1).flatMap WDp.Dual.chunk = WDp.Dual.chunk (8, k + 1, p8Len k) := by
        simp [p8Specs]
      refine ⟨u3, Steps.of_eq hstep1 (by simp [p8Steps]) (by simp [p8Steps]),
        u3pc, by rwa [hk8] at u2_11, by rw [hsz0]; exact u2_9,
        by rwa [hk8] at u2row, u2pad, by rw [hch0]; exact hchunk, ?_⟩
      intro q hq
      have hq1 := hq _ (List.mem_cons_self ..)
      have hq2 := hq _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      dsimp only at hq1 hq2; rw [hsz0] at hq2
      exact out2 u2fr q (out_scratch (K := 10) (by omega) (by omega)) hq2
    | succ m'' =>
      rw [if_neg (by omega)] at u3pc
      obtain ⟨t, rt, tpc, t11, t9, trow, tpad, td, tfr⟩ :=
        ih (k := k + 1) (d := d + 8 * p8Len k) (s := u3) (by omega) (by omega) (by omega)
          (by omega) (by rw [hsz] at hdHi; omega) u3pc u2_11 u2_9 u3_10 u3_6 u3_5 u2row u2pad
      have hchKeep : DataAt (WDp.Dual.chunk (8, k + 1, p8Len k)) d t := by
        apply keep_data hchunk
        · intro q lo hi
          rw [chunk_len_eq] at hi
          exact out2 tfr q (by omega) (by omega)
        · rw [chunk_len_eq]; unfold MEMORY_BYTES; omega
      have hjoin : DataAt ((p8Specs k (m'' + 2)).flatMap WDp.Dual.chunk) d t := by
        simp only [p8Specs, List.flatMap_cons]
        exact joinData hchKeep td (by rw [chunk_len_eq]) (by rw [chunk_len_eq]; omega)
      refine ⟨t, Steps.of_eq (hstep1.trans rt) (by simp [p8Steps]) (by simp [p8Steps]), tpc, t11,
        by rw [t9, hsz]; congr 1; omega, trow, tpad, hjoin, ?_⟩
      intro q hq
      have hq1 := hq _ (List.mem_cons_self ..)
      have hq2 := hq _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      dsimp only at hq1 hq2; rw [hsz] at hq2
      exact (out2 tfr q hq1 (by omega)).trans (out2 u2fr q (out_scratch (K := 10) (by omega) (by omega)) (by omega))

private theorem dual_spec_eq :
    WDp.Dual.spec =
      [(0, 0, 1)] ++ p0Specs 0 9 ++ [(0, 10, 439), (0, 11, 449)] ++
      [(8, 0, 1)] ++ p8Specs 0 8 ++ [(8, 9, 396), (8, 9, 239), (8, 10, 449)] := by
  decide

private theorem pool_eq_parts :
    Mid.Pack.pool =
      (Mid.dataBytes ++ WDp.Dual.metadata) ++ WDp.Dual.block ++
      (Mid.Pack.literals ++ Mid.Clip.constants) ++ List.replicate 984 (0#8) := by
  simp only [Mid.Pack.pool, WDp.Dual.tables, List.append_assoc]

abbrev dualSteps : Nat := 137466

theorem dualBoot_run {im : Image} (hD : CodeAt im 0x7a00#64 dualCode) (hE : Engine im)
    {s : MachineState} (hp : s.pc = 0x7a00#64)
    (hpool : DataAt poolSmall 0xfdf000 s)
    (hzeroSc : ∀ a : Word, 0xfc0000 ≤ a.toNat → a.toNat < 0xfdf000 → s.getMem a = 0#64)
    (hzeroPad : ∀ a : Word, 0xff2598 ≤ a.toNat → a.toNat < 0xff2970 → s.getMem a = 0#64) :
    ∃ t, Steps im s dualSteps dualSteps t ∧ t.pc = 0x1604#64 ∧
      t.getReg .x2 = W 0xfe9cc0 ∧ t.getMem (W 0xfe9cb8) = 0#64 ∧
      DataAt Mid.Pack.pool 0xfe9cc0 t ∧ MemEqOutside [(0xfc0000, 0xff2598)] s t := by
  have hcInit : CodeAt im 0x7a00#64 dualInitCode := CodeAt.sub hD 0 6 (by decide)
  have hcP0S : CodeAt im 0x7a18#64 dualP0SeedCode := CodeAt.sub hD 6 8 (by decide)
  have hcP0C : CodeAt im 0x7a38#64 dualP0CallCode := CodeAt.sub hD 14 2 (by decide)
  have hcP0N : CodeAt im 0x7a40#64 dualP0NextCode := CodeAt.sub hD 16 2 (by decide)
  have hcP0TA : CodeAt im 0x7a48#64 dualP0TailACode := CodeAt.sub hD 18 3 (by decide)
  have hcP0TB : CodeAt im 0x7a54#64 dualP0TailBCode := CodeAt.sub hD 21 3 (by decide)
  have hcP0RI : CodeAt im 0x7a60#64 dualP0ReflInitCode := CodeAt.sub hD 24 2 (by decide)
  have hcP0RF : CodeAt im 0x7a68#64 reflectCode := by
    have e := CodeAt.sub hD 26 5 (by decide)
    rwa [show (dualCode.drop 26).take 5 = reflectCode by decide] at e
  have hcP8S : CodeAt im 0x7a7c#64 dualP8SeedCode := CodeAt.sub hD 31 9 (by decide)
  have hcP8C : CodeAt im 0x7aa0#64 dualP8CallCode := CodeAt.sub hD 40 2 (by decide)
  have hcP8N : CodeAt im 0x7aa8#64 dualP8NextCode := CodeAt.sub hD 42 3 (by decide)
  have hcP8TA : CodeAt im 0x7ab4#64 dualP8TailACode := CodeAt.sub hD 45 3 (by decide)
  have hcP8Dup : CodeAt im 0x7ac0#64 dualP8DupCode := CodeAt.sub hD 48 2 (by decide)
  have hcP8TB : CodeAt im 0x7ac8#64 dualP8TailBCode := CodeAt.sub hD 50 3 (by decide)
  have hcP8RI : CodeAt im 0x7ad4#64 dualP8ReflInitCode := CodeAt.sub hD 53 2 (by decide)
  have hcP8RF : CodeAt im 0x7adc#64 reflectCode := by
    have e := CodeAt.sub hD 55 5 (by decide)
    rwa [show (dualCode.drop 55).take 5 = reflectCode by decide] at e
  have hcTC : CodeAt im 0x7af0#64 dualTailCopyCode := CodeAt.sub hD 60 4 (by decide)
  have hcFin : CodeAt im 0x7b00#64 dualFinishCode := CodeAt.sub hD 64 3 (by decide)
  -- Split poolSmall into head (2080 B) and tail (48 B)
  have hHeadLen : (Mid.dataBytes ++ WDp.Dual.metadata).length = 2080 := by
    rw [List.length_append, Mid.bytes_len, WDp.Dual.metadata, Survive.wordsLE_length]; rfl
  have hTailLen : (Mid.Pack.literals ++ Mid.Clip.constants).length = 48 := by
    rw [List.length_append, Mid.Pack.lit_len, Mid.Clip.const_len]
  have hPoolSplit : poolSmall = (Mid.dataBytes ++ WDp.Dual.metadata) ++ (Mid.Pack.literals ++ Mid.Clip.constants) := by
    simp only [poolSmall, List.append_assoc]
  rw [hPoolSplit] at hpool
  obtain ⟨hPoolHead, hPoolTail⟩ := split_data (b := 0xfdf820) hpool (by rw [hHeadLen]) (by rw [hHeadLen])
  -- 1. dualInit + transfer 260 dwords (0xfdf000 -> 0xfe9cc0) + zero 0xfe9cb8
  have r0 := symRun_sound dualInitBlock hcInit s hp (by
    simp only [dualInitBlock.res, Result.obligs, Oblig.all])
  let s1 := dualInitBlock.res.toState s
  have s1_1 : s1.getReg .x1 = 0x7a18#64 := rfl
  have s1pad : s1.getMem (W 0xfe9cb8) = 0#64 := by
    change (dualInitBlock.res.st.toState s (dualInitBlock.res.pc.eval s)).getMem _ = _
    rw [SymState.toState_getMem]; rfl
  have s1fr : MemEqOutside [(0xfe9cb8, 0xfe9cc0)] s s1 := by
    change MemEqOutside _ s (dualInitBlock.res.st.toState s (dualInitBlock.res.pc.eval s))
    apply SymState.memEqOutside
    intro kv hk b hb
    simp only [dualInitBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    subst kv
    have out := hb _ (List.mem_cons_self ..)
    rintro rfl
    exact (by decide : ¬((W 0xfe9cb8).toNat < 0xfe9cb8 ∨ 0xfe9cc0 ≤ (W 0xfe9cb8).toNat)) out
  obtain ⟨s2, r1, s2pc, _, _, _, _, s2_9, _, s2w, s2fr⟩ :=
    transfer_pres hE (s := s1) (a := 0xfdf000) (d := 0xfe9cc0) (n := 260)
      rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (.inl (by decide))
  have s2pc' : s2.pc = 0x7a18#64 := by rw [s2pc, s1_1]; rfl
  have s2Head : DataAt (Mid.dataBytes ++ WDp.Dual.metadata) 0xfe9cc0 s2 := by
    intro i hi; rw [hHeadLen] at hi
    rw [s2w i (by omega), out1 s1fr _ (by rw [W_toNat (by omega)]; omega)]
    exact hPoolHead i (by rw [hHeadLen]; exact hi)
  have s2pad : s2.getMem (W 0xfe9cb8) = 0#64 :=
    (out1 s2fr _ (by decide)).trans s1pad
  have s2fr0 : MemEqOutside [(0xfe9cb8, 0xfea4e0)] s s2 := fun q hq => by
    have hq1 := hq _ (List.mem_cons_self ..)
    exact (out1 s2fr q (by omega)).trans (out1 s1fr q (by omega))
  -- 2. p=0 seed (`0x7a18..0x7a38`)
  have r2 := symRun_sound dualP0SeedBlock hcP0S s2 s2pc' (by
    simp only [dualP0SeedBlock.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, s2_9]; decide)
  let s3 := dualP0SeedBlock.res.toState s2
  have s3_9 : s3.getReg .x9 = W 0xfea4e8 := by
    change s2.getReg .x9 + 8#64 = _; rw [s2_9]; rfl
  have s3fr2 : MemEqOutside [(0xfc0800, 0xfc0808), (0xfea4e0, 0xfea4e8)] s2 s3 := by
    change MemEqOutside _ s2 (dualP0SeedBlock.res.st.toState s2 (dualP0SeedBlock.res.pc.eval s2))
    apply SymState.memEqOutside
    intro kv hk b hb
    simp only [dualP0SeedBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> rintro rfl
    · have out := hb _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      change (s2.getReg .x9 + 0#64).toNat < 0xfea4e0 ∨ 0xfea4e8 ≤ (s2.getReg .x9 + 0#64).toNat at out
      rw [s2_9] at out; exact (by decide : ¬((W 0xfea4e0 + 0#64).toNat < 0xfea4e0 ∨ 0xfea4e8 ≤ (W 0xfea4e0 + 0#64).toNat)) out
    · have out := hb _ (List.mem_cons_self ..)
      exact (by decide : ¬((W 0xfc0800).toNat < 0xfc0800 ∨ 0xfc0808 ≤ (W 0xfc0800).toNat)) out
  have s3c0 : DataAt (WDp.Dual.chunk (0, 0, 1)) 0xfea4e0 s3 := by
    apply dual_chunk_data (by decide) (by decide)
    intro i hi; obtain rfl : i = 0 := by omega
    change (dualP0SeedBlock.res.st.toState s2 (dualP0SeedBlock.res.pc.eval s2)).getMem (W 0xfea4e0) = 1#64
    rw [SymState.toState_getMem]
    simp only [dualP0SeedBlock.res, memEval, Addr.eval, E.eval, s2_9]; rfl
  have s3row : CellRowAt 0xfc0800 s3 54 0 0 := by
    intro i hi
    rw [WDp.count, Nat.zero_sub]
    cases i with
    | zero =>
      change (dualP0SeedBlock.res.st.toState s2 (dualP0SeedBlock.res.pc.eval s2)).getMem (W 0xfc0800) = 1#64
      rw [SymState.toState_getMem]
      simp only [dualP0SeedBlock.res, memEval, Addr.eval, E.eval, s2_9]; rfl
    | succ i =>
      have hto : (W (scratchAt 0xfc0800 0 + 8 * (i + 1))).toNat = scratchAt 0xfc0800 0 + 8 * (i + 1) :=
        W_toNat (by unfold scratchAt; omega)
      rw [out2 s3fr2 _ (by rw [hto]; unfold scratchAt; omega) (by rw [hto]; unfold scratchAt; omega),
          out1 s2fr0 _ (by rw [hto]; unfold scratchAt; omega),
          hzeroSc _ (by rw [hto]; unfold scratchAt; omega) (by rw [hto]; unfold scratchAt; omega)]; rfl
  have s3pad : PadAt 0xfc0800 s3 := by
    intro k hk j lo hi
    have hto : (W (scratchAt 0xfc0800 k - 8 * j)).toNat = scratchAt 0xfc0800 k - 8 * j :=
      W_toNat (by unfold scratchAt; omega)
    rw [out2 s3fr2 _ (by rw [hto]; unfold scratchAt; omega) (by rw [hto]; unfold scratchAt; omega),
        out1 s2fr0 _ (by rw [hto]; unfold scratchAt; omega),
        hzeroSc _ (by rw [hto]; unfold scratchAt; omega) (by rw [hto]; unfold scratchAt; omega)]
  -- 3. p=0 loop (9 iterations -> k=9, d=0xfec9c0)
  have hp0sz : WDp.Dual.size (p0Specs 0 9) = 1179 := by decide
  obtain ⟨s4, r3, s4pc, s4_11, s4_9, s4row, s4pad, s4d, s4fr⟩ :=
    p0_loop hE hcP0C hcP0N 9 (k := 0) (d := 0xfea4e8) (s := s3) (by decide) rfl (by decide) (by decide)
      (by rw [hp0sz]; decide) rfl rfl s3_9 rfl rfl s3row s3pad
  rw [hp0sz] at s4_9 s4fr
  -- 4. p=0 row 10 (`n=439`, 0xfec9c0 -> 0xfed778)
  have r4a := symRun_sound dualP0TailABlock hcP0TA s4 s4pc trivial
  let s4a := dualP0TailABlock.res.toState s4
  have s4a_1 : s4a.getReg .x1 = 0x7a54#64 := rfl
  have s4a_12 : s4a.getReg .x12 = W (scratchAt 0xfc0800 9 - 8 * widthAt 54 0 9) := by
    change s4.getReg .x11 + 0xfffffffffffffe58#64 = _; rw [s4_11]; rfl
  obtain ⟨s5, r4b, s5pc, _, _, _, s5_11, s5_9, s5row, s5pad, s5w, s5fr⟩ :=
    eval_emit_at hE (B := 0xfc0800) (p := 0) (k := 9) (d := 0xfec9c0) (n := 439) (s := s4a) rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      s4_11 s4a_12 s4_9 rfl s4row s4pad
  have s5pc' : s5.pc = 0x7a54#64 := by rw [s5pc, s4a_1]; rfl
  have s5c10 : DataAt (WDp.Dual.chunk (0, 10, 439)) 0xfec9c0 s5 := dual_chunk_data (by decide) (by decide) s5w
  -- 5. p=0 row 11 (`n=444`, 0xfed778 -> 0xfee558) + 5-word reflection (0xfee558 -> 0xfee580)
  have r5a := symRun_sound dualP0TailBBlock hcP0TB s5 s5pc' trivial
  let s5a := dualP0TailBBlock.res.toState s5
  have s5a_1 : s5a.getReg .x1 = 0x7a60#64 := rfl
  have s5a_12 : s5a.getReg .x12 = W (scratchAt 0xfc0800 10 - 8 * widthAt 54 0 10) := by
    change s5.getReg .x11 + 0xfffffffffffffe58#64 = _; rw [s5_11]; rfl
  obtain ⟨s6, r5b, s6pc, _, _, _, s6_11, s6_9, s6row, _, s6w, s6fr⟩ :=
    eval_emit_at hE (B := 0xfc0800) (p := 0) (k := 10) (d := 0xfed778) (n := 444) (s := s5a) rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      s5_11 s5a_12 s5_9 rfl s5row s5pad
  have s6pc' : s6.pc = 0x7a60#64 := by rw [s6pc, s5a_1]; rfl
  have r6a := symRun_sound dualP0ReflInitBlock hcP0RI s6 s6pc' trivial
  let s6a := dualP0ReflInitBlock.res.toState s6
  have s6a_6 : s6a.getReg .x6 = W (scratchAt 0xfc0800 11 + 1024) := by
    change s6.getReg .x11 + 1024#64 = _; rw [s6_11]; rfl
  have s6a_5 : s6a.getReg .x5 = W (scratchAt 0xfc0800 11 + 1024 - 8 * 5) := by
    change s6.getReg .x11 + 984#64 = _; rw [s6_11]; rfl
  obtain ⟨s7, r6b, s7pc, s7_9, s7rw, s7fr⟩ :=
    reflect_go hcP0RF 5 (s := s6a) rfl (by decide) s6a_6 s6a_5 s6_9 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have s7c11 : DataAt (WDp.Dual.chunk (0, 11, 449)) 0xfed778 s7 := by
    apply dual_chunk449_data (by decide) (by decide)
    · intro i hi; rw [read_away s7fr (by unfold MEMORY_BYTES; omega) (by omega)]; exact s6w i hi
    · intro i hi
      have h1 := s7rw i hi
      rw [show 0xfed778 + 8 * (444 + i) = 0xfee558 + 8 * i by omega, h1,
          show scratchAt 0xfc0800 11 + 1024 - 8 * i = scratchAt 0xfc0800 11 + 8 * (dpDegree 54 0 11 - (444 + i)) by
            unfold scratchAt dpDegree; omega]
      exact s6row _ (by unfold dpDegree; omega)
  -- Frame of all p=0 work (s2 -> s7): [(0xfc0800, 0xfcc5e0), (0xfea4e0, 0xfee580)]
  have s7fr2 : MemEqOutside [(0xfc0800, 0xfcc5e0), (0xfea4e0, 0xfee580)] s2 s7 := by
    intro q hq
    have hq1 := hq _ (List.mem_cons_self ..)
    have hq2 := hq _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact (out1 s7fr q (by omega)).trans
      ((out2 s6fr q (by unfold scratchAt; omega) (by omega)).trans
      ((out2 s5fr q (by unfold scratchAt; omega) (by omega)).trans
      ((out2 s4fr q hq1 (by omega)).trans
      (out2 s3fr2 q (by omega) (by omega)))))
  -- Assemble p=0 chunks at s7
  have s7p0 : DataAt (([(0, 0, 1)] ++ p0Specs 0 9 ++ [(0, 10, 439), (0, 11, 449)]).flatMap WDp.Dual.chunk) 0xfea4e0 s7 := by
    have hc0 : DataAt (WDp.Dual.chunk (0, 0, 1)) 0xfea4e0 s7 := by
      apply keep_data s3c0 _ (by rw [chunk_len_eq]; decide)
      intro q lo hi; rw [chunk_len_eq] at hi
      exact (out1 s7fr q (by omega)).trans
        ((out2 s6fr q (by unfold scratchAt; omega) (by omega)).trans
        ((out2 s5fr q (by unfold scratchAt; omega) (by omega)).trans
        (out2 s4fr q (by omega) (by omega))))
    have hcl : DataAt ((p0Specs 0 9).flatMap WDp.Dual.chunk) 0xfea4e8 s7 := by
      apply keep_data s4d _ (by rw [WDp.Dual.chunk_len, hp0sz]; decide)
      intro q lo hi; rw [WDp.Dual.chunk_len, hp0sz] at hi
      exact (out1 s7fr q (by omega)).trans
        ((out2 s6fr q (by unfold scratchAt; omega) (by omega)).trans
        (out2 s5fr q (by unfold scratchAt; omega) (by omega)))
    have hc10 : DataAt (WDp.Dual.chunk (0, 10, 439)) 0xfec9c0 s7 := by
      apply keep_data s5c10 _ (by rw [chunk_len_eq]; decide)
      intro q lo hi; rw [chunk_len_eq] at hi
      exact (out1 s7fr q (by omega)).trans
        (out2 s6fr q (by unfold scratchAt; omega) (by omega))
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have j1 := joinData hc0 hcl (by rw [chunk_len_eq]) (by rw [chunk_len_eq])
    have j2 := joinData j1 hc10
      (by rw [List.length_append, chunk_len_eq, WDp.Dual.chunk_len, hp0sz])
      (by rw [List.length_append, chunk_len_eq, WDp.Dual.chunk_len, hp0sz])
    have j3 := joinData j2 s7c11
      (by rw [List.length_append, List.length_append, chunk_len_eq, chunk_len_eq, WDp.Dual.chunk_len, hp0sz])
      (by rw [List.length_append, List.length_append, chunk_len_eq, chunk_len_eq, WDp.Dual.chunk_len, hp0sz])
    simpa only [List.append_assoc] using j3
  -- 6. p=8 seed (`0x7a7c..0x7aa0`)
  have r7 := symRun_sound dualP8SeedBlock hcP8S s7 s7pc (by
    simp only [dualP8SeedBlock.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, s7_9]; decide)
  let s8 := dualP8SeedBlock.res.toState s7
  have s8_9 : s8.getReg .x9 = W 0xfee588 := by
    change s7.getReg .x9 + 8#64 = _; rw [s7_9]; rfl
  have s8fr7 : MemEqOutside [(0xfd0800, 0xfd0808), (0xfee580, 0xfee588)] s7 s8 := by
    change MemEqOutside _ s7 (dualP8SeedBlock.res.st.toState s7 (dualP8SeedBlock.res.pc.eval s7))
    apply SymState.memEqOutside
    intro kv hk b hb
    simp only [dualP8SeedBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> rintro rfl
    · have out := hb _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      change (s7.getReg .x9 + 0#64).toNat < 0xfee580 ∨ 0xfee588 ≤ (s7.getReg .x9 + 0#64).toNat at out
      rw [s7_9] at out; exact (by decide : ¬((W 0xfee580 + 0#64).toNat < 0xfee580 ∨ 0xfee588 ≤ (W 0xfee580 + 0#64).toNat)) out
    · have out := hb _ (List.mem_cons_self ..)
      exact (by decide : ¬((W 0xfd0800).toNat < 0xfd0800 ∨ 0xfd0808 ≤ (W 0xfd0800).toNat)) out
  have s8c0 : DataAt (WDp.Dual.chunk (8, 0, 1)) 0xfee580 s8 := by
    apply dual_chunk_data (by decide) (by decide)
    intro i hi; obtain rfl : i = 0 := by omega
    change (dualP8SeedBlock.res.st.toState s7 (dualP8SeedBlock.res.pc.eval s7)).getMem (W 0xfee580) = 1#64
    rw [SymState.toState_getMem]
    simp only [dualP8SeedBlock.res, memEval, Addr.eval, E.eval, s7_9]; rfl
  have s8row : CellRowAt 0xfd0800 s8 54 8 0 := by
    intro i hi
    rw [WDp.count, Nat.zero_sub]
    cases i with
    | zero =>
      change (dualP8SeedBlock.res.st.toState s7 (dualP8SeedBlock.res.pc.eval s7)).getMem (W 0xfd0800) = 1#64
      rw [SymState.toState_getMem]
      simp only [dualP8SeedBlock.res, memEval, Addr.eval, E.eval, s7_9]; rfl
    | succ i =>
      have hto : (W (scratchAt 0xfd0800 0 + 8 * (i + 1))).toNat = scratchAt 0xfd0800 0 + 8 * (i + 1) :=
        W_toNat (by unfold scratchAt; omega)
      rw [out2 s8fr7 _ (by rw [hto]; unfold scratchAt; omega) (by rw [hto]; unfold scratchAt; omega),
          out2 s7fr2 _ (by rw [hto]; unfold scratchAt; omega) (by rw [hto]; unfold scratchAt; omega),
          out1 s2fr0 _ (by rw [hto]; unfold scratchAt; omega),
          hzeroSc _ (by rw [hto]; unfold scratchAt; omega) (by rw [hto]; unfold scratchAt; omega)]; rfl
  have s8pad : PadAt 0xfd0800 s8 := by
    intro k hk j lo hi
    have hto : (W (scratchAt 0xfd0800 k - 8 * j)).toNat = scratchAt 0xfd0800 k - 8 * j :=
      W_toNat (by unfold scratchAt; omega)
    rw [out2 s8fr7 _ (by rw [hto]; unfold scratchAt; omega) (by rw [hto]; unfold scratchAt; omega),
        out2 s7fr2 _ (by rw [hto]; unfold scratchAt; omega) (by rw [hto]; unfold scratchAt; omega),
        out1 s2fr0 _ (by rw [hto]; unfold scratchAt; omega),
        hzeroSc _ (by rw [hto]; unfold scratchAt; omega) (by rw [hto]; unfold scratchAt; omega)]
  -- 7. p=8 loop (8 iterations -> k=8, d=0xff0388)
  have hp8sz : WDp.Dual.size (p8Specs 0 8) = 960 := by decide
  obtain ⟨s9, r8, s9pc, s9_11, s9_9, s9row, s9pad, s9d, s9fr⟩ :=
    p8_loop hE hcP8C hcP8N 8 (k := 0) (d := 0xfee588) (s := s8) (by decide) rfl (by decide) (by decide)
      (by rw [hp8sz]) rfl rfl s8_9 rfl rfl rfl s8row s8pad
  rw [hp8sz] at s9_9 s9fr
  -- 8. p=8 row 9 (`n=396`, 0xff0388 -> 0xff0fe8)
  have r9a := symRun_sound dualP8TailABlock hcP8TA s9 s9pc trivial
  let s9a := dualP8TailABlock.res.toState s9
  have s9a_1 : s9a.getReg .x1 = 0x7ac0#64 := rfl
  have s9a_12 : s9a.getReg .x12 = W (scratchAt 0xfd0800 8 - 8 * widthAt 54 8 8) := by
    change s9.getReg .x11 + 0xfffffffffffffe58#64 = _; rw [s9_11]; rfl
  obtain ⟨s10, r9b, s10pc, _, _, _, s10_11, s10_9, s10row, s10pad, s10w, s10fr⟩ :=
    eval_emit_at hE (B := 0xfd0800) (p := 8) (k := 8) (d := 0xff0388) (n := 396) (s := s9a) rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      s9_11 s9a_12 s9_9 rfl s9row s9pad
  have s10pc' : s10.pc = 0x7ac0#64 := by rw [s10pc, s9a_1]; rfl
  have s10c9 : DataAt (WDp.Dual.chunk (8, 9, 396)) 0xff0388 s10 := dual_chunk_data (by decide) (by decide) s10w
  -- 9. p=8 dup row 9 (`n=239`, 0xff0fe8 -> 0xff1760)
  have r10a := symRun_sound dualP8DupBlock hcP8Dup s10 s10pc' trivial
  let s10a := dualP8DupBlock.res.toState s10
  have s10a_1 : s10a.getReg .x1 = 0x7ac8#64 := rfl
  obtain ⟨s11, r10b, s11pc, s11_11, s11_9, s11c9d, s11fr⟩ :=
    take_emit_at hE (B := 0xfd0800) (p := 8) (k := 9) (d := 0xff0fe8) (n := 239) (s := s10a) rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      s10_11 s10_9 rfl s10row
  have s11pc' : s11.pc = 0x7ac8#64 := by rw [s11pc, s10a_1]; rfl
  have s11row : CellRowAt 0xfd0800 s11 54 8 9 := fun i hi => by
    rw [read_away s11fr (by unfold scratchAt MEMORY_BYTES; omega) (by unfold scratchAt; omega)]
    exact s10row i hi
  have s11pad : PadAt 0xfd0800 s11 := fun k hk j lo hi => by
    rw [read_away s11fr (by unfold scratchAt MEMORY_BYTES; omega) (by unfold scratchAt; omega)]
    exact s10pad k hk j lo hi
  -- 10. p=8 row 10 (`n=444`, 0xff1760 -> 0xff2540) + 5-word reflection (0xff2540 -> 0xff2568)
  have r11a := symRun_sound dualP8TailBBlock hcP8TB s11 s11pc' trivial
  let s11a := dualP8TailBBlock.res.toState s11
  have s11a_1 : s11a.getReg .x1 = 0x7ad4#64 := rfl
  have s11a_12 : s11a.getReg .x12 = W (scratchAt 0xfd0800 9 - 8 * widthAt 54 8 9) := by
    change s11.getReg .x11 + 0xfffffffffffffe58#64 = _; rw [s11_11]; rfl
  obtain ⟨s12, r11b, s12pc, _, _, _, s12_11, s12_9, s12row, _, s12w, s12fr⟩ :=
    eval_emit_at hE (B := 0xfd0800) (p := 8) (k := 9) (d := 0xff1760) (n := 444) (s := s11a) rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      s11_11 s11a_12 s11_9 rfl s11row s11pad
  have s12pc' : s12.pc = 0x7ad4#64 := by rw [s12pc, s11a_1]; rfl
  have r12a := symRun_sound dualP8ReflInitBlock hcP8RI s12 s12pc' trivial
  let s12a := dualP8ReflInitBlock.res.toState s12
  have s12a_6 : s12a.getReg .x6 = W (scratchAt 0xfd0800 10 + 672) := by
    change s12.getReg .x11 + 672#64 = _; rw [s12_11]; rfl
  have s12a_5 : s12a.getReg .x5 = W (scratchAt 0xfd0800 10 + 672 - 8 * 5) := by
    change s12.getReg .x11 + 632#64 = _; rw [s12_11]; rfl
  obtain ⟨s13, r12b, s13pc, s13_9, s13rw, s13fr⟩ :=
    reflect_go hcP8RF 5 (s := s12a) rfl (by decide) s12a_6 s12a_5 s12_9 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have s13c10 : DataAt (WDp.Dual.chunk (8, 10, 449)) 0xff1760 s13 := by
    apply dual_chunk449_data (by decide) (by decide)
    · intro i hi; rw [read_away s13fr (by unfold MEMORY_BYTES; omega) (by omega)]; exact s12w i hi
    · intro i hi
      have h1 := s13rw i hi
      rw [show 0xff1760 + 8 * (444 + i) = 0xff2540 + 8 * i by omega, h1,
          show scratchAt 0xfd0800 10 + 672 - 8 * i = scratchAt 0xfd0800 10 + 8 * (dpDegree 54 8 10 - (444 + i)) by
            unfold scratchAt dpDegree; omega]
      exact s12row _ (by unfold dpDegree; omega)
  -- Frame of all p=8 work (s7 -> s13): [(0xfd0800, 0xfdb5e0), (0xfee580, 0xff2568)]
  have s13fr7 : MemEqOutside [(0xfd0800, 0xfdb5e0), (0xfee580, 0xff2568)] s7 s13 := by
    intro q hq
    have hq1 := hq _ (List.mem_cons_self ..)
    have hq2 := hq _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact (out1 s13fr q (by omega)).trans
      ((out2 s12fr q (by unfold scratchAt; omega) (by omega)).trans
      ((out1 s11fr q (by omega)).trans
      ((out2 s10fr q (by unfold scratchAt; omega) (by omega)).trans
      ((out2 s9fr q hq1 (by omega)).trans
      (out2 s8fr7 q (by omega) (by omega))))))
  -- Assemble p=8 chunks at s13
  have s13p8 : DataAt (([(8, 0, 1)] ++ p8Specs 0 8 ++ [(8, 9, 396), (8, 9, 239), (8, 10, 449)]).flatMap WDp.Dual.chunk) 0xfee580 s13 := by
    have hc0 : DataAt (WDp.Dual.chunk (8, 0, 1)) 0xfee580 s13 := by
      apply keep_data s8c0 _ (by rw [chunk_len_eq]; decide)
      intro q lo hi; rw [chunk_len_eq] at hi
      exact (out1 s13fr q (by omega)).trans
        ((out2 s12fr q (by unfold scratchAt; omega) (by omega)).trans
        ((out1 s11fr q (by omega)).trans
        ((out2 s10fr q (by unfold scratchAt; omega) (by omega)).trans
        (out2 s9fr q (by omega) (by omega)))))
    have hcl : DataAt ((p8Specs 0 8).flatMap WDp.Dual.chunk) 0xfee588 s13 := by
      apply keep_data s9d _ (by rw [WDp.Dual.chunk_len, hp8sz]; decide)
      intro q lo hi; rw [WDp.Dual.chunk_len, hp8sz] at hi
      exact (out1 s13fr q (by omega)).trans
        ((out2 s12fr q (by unfold scratchAt; omega) (by omega)).trans
        ((out1 s11fr q (by omega)).trans
        (out2 s10fr q (by unfold scratchAt; omega) (by omega))))
    have hc9a : DataAt (WDp.Dual.chunk (8, 9, 396)) 0xff0388 s13 := by
      apply keep_data s10c9 _ (by rw [chunk_len_eq]; decide)
      intro q lo hi; rw [chunk_len_eq] at hi
      exact (out1 s13fr q (by omega)).trans
        ((out2 s12fr q (by unfold scratchAt; omega) (by omega)).trans
        (out1 s11fr q (by omega)))
    have hc9b : DataAt (WDp.Dual.chunk (8, 9, 239)) 0xff0fe8 s13 := by
      apply keep_data s11c9d _ (by rw [chunk_len_eq]; decide)
      intro q lo hi; rw [chunk_len_eq] at hi
      exact (out1 s13fr q (by omega)).trans
        (out2 s12fr q (by unfold scratchAt; omega) (by omega))
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have j1 := joinData hc0 hcl (by rw [chunk_len_eq]) (by rw [chunk_len_eq])
    have j2 := joinData j1 hc9a
      (by rw [List.length_append, chunk_len_eq, WDp.Dual.chunk_len, hp8sz])
      (by rw [List.length_append, chunk_len_eq, WDp.Dual.chunk_len, hp8sz])
    have j3 := joinData j2 hc9b
      (by rw [List.length_append, List.length_append, chunk_len_eq, chunk_len_eq, WDp.Dual.chunk_len, hp8sz])
      (by rw [List.length_append, List.length_append, chunk_len_eq, chunk_len_eq, WDp.Dual.chunk_len, hp8sz])
    have j4 := joinData j3 s13c10
      (by rw [List.length_append, List.length_append, List.length_append,
        chunk_len_eq, chunk_len_eq, chunk_len_eq, WDp.Dual.chunk_len, hp8sz])
      (by rw [List.length_append, List.length_append, List.length_append,
        chunk_len_eq, chunk_len_eq, chunk_len_eq, WDp.Dual.chunk_len, hp8sz])
    simpa only [List.append_assoc] using j4
  -- 11. Copy literals + constants (6 dwords, 0xfdf820 -> 0xff2568) + finish (sp = 0xfe9cc0, j 0x1604)
  have r13a := symRun_sound dualTailCopyBlock hcTC s13 s13pc trivial
  let s13a := dualTailCopyBlock.res.toState s13
  have s13a_1 : s13a.getReg .x1 = 0x7b00#64 := rfl
  have s13am : ∀ a, s13a.getMem a = s13.getMem a := SymState.memEq_of_nil rfl s13 _
  obtain ⟨s14, r13b, s14pc, _, _, _, _, _, _, s14w, s14fr⟩ :=
    transfer_pres hE (s := s13a) (a := 0xfdf820) (d := 0xff2568) (n := 6)
      rfl rfl s13_9 rfl (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (.inl (by decide))
  have s14pc' : s14.pc = 0x7b00#64 := by rw [s14pc, s13a_1]; rfl
  have r14 := symRun_sound dualFinishBlock hcFin s14 s14pc' trivial
  let t := dualFinishBlock.res.toState s14
  have tm : ∀ a, t.getMem a = s14.getMem a := SymState.memEq_of_nil rfl s14 _
  -- Combined frame s -> t
  have hfrAll : MemEqOutside [(0xfc0000, 0xff2598)] s t := by
    intro q hq
    have hq1 := hq _ (List.mem_cons_self ..)
    rw [tm, out1 s14fr q (by omega), s13am,
        out2 s13fr7 q (by omega) (by omega),
        out2 s7fr2 q (by omega) (by omega),
        out1 s2fr0 q (by omega)]
  -- Assemble Mid.Pack.pool at t
  have tHead : DataAt (Mid.dataBytes ++ WDp.Dual.metadata) 0xfe9cc0 t := by
    apply keep_data s2Head _ (by rw [hHeadLen]; decide)
    intro q lo hi; rw [hHeadLen] at hi
    rw [tm, out1 s14fr q (by omega), s13am,
        out2 s13fr7 q (by omega) (by omega),
        out2 s7fr2 q (by omega) (by omega)]
  have tBlock : DataAt WDp.Dual.block 0xfea4e0 t := by
    rw [WDp.Dual.block, dual_spec_eq]
    have hlen0 : WDp.Dual.size ([(0, 0, 1)] ++ p0Specs 0 9 ++ [(0, 10, 439), (0, 11, 449)]) = 2068 := by decide
    have hlen8 : WDp.Dual.size ([(8, 0, 1)] ++ p8Specs 0 8 ++ [(8, 9, 396), (8, 9, 239), (8, 10, 449)]) = 2045 := by decide
    have tP0 : DataAt (([(0, 0, 1)] ++ p0Specs 0 9 ++ [(0, 10, 439), (0, 11, 449)]).flatMap WDp.Dual.chunk) 0xfea4e0 t := by
      apply keep_data s7p0 _ (by rw [WDp.Dual.chunk_len, hlen0]; decide)
      intro q lo hi; rw [WDp.Dual.chunk_len, hlen0] at hi
      rw [tm, out1 s14fr q (by omega), s13am, out2 s13fr7 q (by omega) (by omega)]
    have tP8 : DataAt (([(8, 0, 1)] ++ p8Specs 0 8 ++ [(8, 9, 396), (8, 9, 239), (8, 10, 449)]).flatMap WDp.Dual.chunk) 0xfee580 t := by
      apply keep_data s13p8 _ (by rw [WDp.Dual.chunk_len, hlen8]; decide)
      intro q lo hi; rw [WDp.Dual.chunk_len, hlen8] at hi
      rw [tm, out1 s14fr q (by omega), s13am]
    have hjoin := joinData tP0 tP8
      (by rw [WDp.Dual.chunk_len, hlen0]) (by rw [WDp.Dual.chunk_len, hlen0])
    simpa only [List.flatMap_append, List.append_assoc] using hjoin
  have tTail : DataAt (Mid.Pack.literals ++ Mid.Clip.constants) 0xff2568 t := by
    intro i hi; rw [hTailLen] at hi
    have hto : (W (0xfdf820 + 8 * i)).toNat = 0xfdf820 + 8 * i := W_toNat (by omega)
    rw [tm, s14w i (by omega), s13am,
        out2 s13fr7 _ (by rw [hto]; omega) (by rw [hto]; omega),
        out2 s7fr2 _ (by rw [hto]; omega) (by rw [hto]; omega),
        out1 s2fr0 _ (by rw [hto]; omega)]
    exact hPoolTail i (by rw [hTailLen]; exact hi)
  have tZero : DataAt (List.replicate 984 (0#8)) 0xff2598 t := by
    intro i hi
    rw [List.length_replicate] at hi
    have hto : (W (0xff2598 + 8 * i)).toNat = 0xff2598 + 8 * i := W_toNat (by omega)
    rw [out1 hfrAll _ (by rw [hto]; omega),
        hzeroPad _ (by rw [hto]; omega) (by rw [hto]; omega)]
    have hdrop : ((List.replicate 984 (0#8)).drop (8 * i)).take 8 = List.replicate 8 (0#8) := by
      rw [List.drop_replicate, List.take_replicate, min_eq_left (by omega)]
    rw [hdrop]; rfl
  have tPool : DataAt Mid.Pack.pool 0xfe9cc0 t := by
    rw [pool_eq_parts]
    have j1 := joinData tHead tBlock (by rw [hHeadLen]) (by rw [hHeadLen])
    have j2 := joinData j1 tTail
      (by rw [List.length_append, hHeadLen, WDp.Dual.block_len])
      (by rw [List.length_append, hHeadLen, WDp.Dual.block_len])
    exact joinData j2 tZero
      (by rw [List.length_append, List.length_append, hHeadLen, WDp.Dual.block_len, hTailLen])
      (by rw [List.length_append, List.length_append, hHeadLen, WDp.Dual.block_len, hTailLen])
  have tPad : t.getMem (W 0xfe9cb8) = 0#64 := by
    rw [tm, out1 s14fr _ (by decide), s13am,
        out2 s13fr7 _ (by decide) (by decide),
        out2 s7fr2 _ (by decide) (by decide)]
    exact s2pad
  have hp0st : p0Steps 0 9 = 51939 := by decide
  have hp8st : p8Steps 0 8 = 45296 := by decide
  have fullRun := ((((((((((((((((((r0.trans r1).trans r2).trans r3).trans r4a).trans r4b).trans r5a).trans
    r5b).trans r6a).trans r6b).trans r7).trans r8).trans r9a).trans r9b).trans r10a).trans r10b).trans
    r11a).trans r11b).trans r12a).trans r12b
  have fullRun' := ((fullRun.trans r13a).trans r13b).trans r14
  refine ⟨t, Steps.of_eq fullRun' (by rw [hp0st, hp8st]; decide) (by rw [hp0st, hp8st]; decide),
    rfl, rfl, tPad, tPool, hfrAll⟩

/-! ### 8. Full startup chain (`0x7b20 -> 0x1604`) -/

abbrev fullBootSteps : Nat := preBootSteps + 12169 + LzSg.stageSteps + synthSteps + dualSteps
abbrev fullBootCycles : Nat := preBootSteps + 17299 + LzSg.stageSteps + synthSteps + dualSteps

abbrev setupSteps := NttBoot.bootSteps + fullBootSteps
abbrev setupCycles := NttBoot.bootCycles + fullBootCycles

theorem full_boot_run {im : Image} (hEmb : CodeAt im 0x5144#64 embedded)
    (hHole : CodeAt im 0x78e0#64 holeCode) (hFold : CodeAt im 0x156c#64 FoldGen.tabCode)
    {pre : List Byte} (hpreLen : pre.length = 4896)
    (hmA : Lz.bytesMatch (pre ++ FoldStream.dst) Lz.sgEnd 0 = true)
    (hmB : Lz.bytesMatch RankBoot.sgCompact Lz.sgCompNat 0 = true)
    {s : MachineState} (hp : s.pc = 0x7b20#64) (hsp : s.getReg .x2 = W 0xfff470)
    (hdata : DataAt LzSg.data 0xfff470 s)
    (hzero : ∀ a : Word, 0xfc0000 ≤ a.toNat → a.toNat < 0xfff470 → s.getMem a = 0#64)
    (hzeroHi : ∀ a : Word, 0x1000000 ≤ a.toNat → s.getMem a = 0#64) :
    ∃ t m y, m ≤ fullBootSteps ∧ y ≤ fullBootCycles ∧ Steps im s m y t ∧
      t.pc = 0x1604#64 ∧ t.getReg .x2 = W 0xfe9cc0 ∧ t.getMem (W 0xfe9cb8) = 0#64 ∧
      DataAt (Mid.Pack.pool ++ pre ++ verifyData) 0xfe9cc0 t ∧
      MemEqOutside [(0xfc0000, 0x1000000)] s t := by
  have hSynth : CodeAt im 0x5144#64 synthCode := by
    have e := CodeAt.sub hEmb 0 137 (by rw [embedded_length]; decide)
    rwa [show (embedded.drop 0).take 137 = synthCode by rw [embedded, List.drop_zero, List.take_left' synth_length]] at e
  have hStage : CodeAt im 0x5368#64 LzSg.stage := by
    have e := CodeAt.sub hEmb 137 36 (by rw [embedded_length])
    rwa [show (embedded.drop 137).take 36 = LzSg.stage by
      rw [embedded, ← synth_length, List.drop_left, List.take_of_length_le (by rw [LzSg.stage_length])]] at e
  have hSched : Schedule im := schedule hSynth
  obtain ⟨hLoop, hBack, hDual, hPre⟩ := hole_slices hHole
  -- Extract poolPacked and descAll from LzSg.data
  have hPoolData : DataAt LzSg.poolPacked 0xfff470 s := by
    rw [← sg_data_pool]
    exact data_take hdata (by decide) (by rw [LzSg.data, Lz.natBytes_length]; decide)
  have hDescData : DataAt descAll 0xfff660 s := by
    exact data_take (data_drop hdata (by decide) (by rw [LzSg.data, Lz.natBytes_length]; decide))
      (by decide) (by rw [List.length_drop, LzSg.data, Lz.natBytes_length]; decide)
  -- Step 1: preBoot (`0x7b20 -> 0x52a0`)
  obtain ⟨u1, k1, hk1, r1, u1pc, u1sp, u1pool, u1fr⟩ :=
    preBoot_run hPre hSched.engine hStage hp hsp hPoolData
      (fun a lo hi => hzero a (by omega) (by omega))
  -- Step 2: FoldGen (`0x52a0 -> 0x5368`)
  have u1desc : DataAt descAll 0xfff660 u1 := by
    apply keep_data hDescData _ (by rw [descAll_length]; decide)
    intro q lo _; exact out1 u1fr q (by omega)
  have u1pad : u1.getMem (W 0xff4a38) = 0#64 :=
    (out1 u1fr _ (by decide)).trans (hzero _ (by decide) (by decide))
  obtain ⟨u2, r2, u2pc, u2sp, u2fold, u2fr⟩ :=
    sg_fold_run hSched.foldGlue hFold u1pc u1sp u1desc u1pad
  -- Step 3: LzSg (`0x5368 -> 0x51b8`)
  have hslot : CodeAt im 0x51ac#64 LzSg.slotCode := by
    have e := CodeAt.sub hSched.prepare 0 3 (by decide)
    rwa [show (prepareCode.drop 0).take 3 = LzSg.slotCode by decide] at e
  have u2data : DataAt LzSg.data 0xfff470 u2 := by
    apply keep_data hdata _ (by rw [LzSg.data, Lz.natBytes_length]; decide)
    intro q lo _; exact (out1 u2fr q (by omega)).trans (out1 u1fr q (by omega))
  have u2zero : ∀ a : Word, 0xff2970 ≤ a.toNat →
      (a.toNat < 0xff3c90 ∨ (0xff4a40 ≤ a.toNat ∧ a.toNat < 0xfff470) ∨ 0x1000000 ≤ a.toNat) →
      u2.getMem a = 0#64 := by
    intro a lo hcase
    rw [out1 u2fr a (by omega), out1 u1fr a (by omega)]
    rcases hcase with h1 | ⟨h2, h3⟩ | h4
    · exact hzero a (by omega) (by omega)
    · exact hzero a (by omega) h3
    · exact hzeroHi a h4
  obtain ⟨u3, k3, hk3, r3, u3pc, u3dst, u3comp, u3fr⟩ :=
    LzSg.run hStage hslot (dst := pre ++ FoldStream.dst) (comp := RankBoot.sgCompact)
      (by rw [List.length_append, hpreLen, FoldStream.dst_len]) hmA
      RankBoot.sgCompact_len hmB u2 u2pc u2sp u2data u2fold u2zero
  -- Step 4: DpInstall.restore (`0x51b8 -> 0x7a00`)
  have u3blank : Blank u3 := by
    intro a lo hi
    have hto : (W a).toNat = a := W_toNat (by omega)
    rw [out1 u3fr _ (by rw [hto]; omega), out1 u2fr _ (by rw [hto]; omega),
        out1 u1fr _ (by rw [hto]; omega)]
    exact hzero _ (by rw [hto]; omega) (by rw [hto]; omega)
  obtain ⟨u4, r4, u4pc, u4ver, u4fr⟩ :=
    restore hSched u3pc u3blank u3dst u3comp hpreLen hLoop hBack
  -- Step 5: dualBoot (`0x7a00 -> 0x1604`)
  have u4pool : DataAt poolSmall 0xfdf000 u4 := by
    apply keep_data u1pool _ (by rw [poolSmall_length]; decide)
    intro q lo hi; rw [poolSmall_length] at hi
    exact (out2 u4fr q (by omega) (by omega)).trans ((out1 u3fr q (by omega)).trans (out1 u2fr q (by omega)))
  have u4zeroSc : ∀ a : Word, 0xfc0000 ≤ a.toNat → a.toNat < 0xfdf000 → u4.getMem a = 0#64 := by
    intro a lo hi
    rw [out2 u4fr a (by omega) (by omega), out1 u3fr a (by omega),
        out1 u2fr a (by omega), out1 u1fr a (by omega)]
    exact hzero a lo (by omega)
  have u4zeroPad : ∀ a : Word, 0xff2598 ≤ a.toNat → a.toNat < 0xff2970 → u4.getMem a = 0#64 := by
    intro a lo hi
    rw [out2 u4fr a (by omega) (by omega), out1 u3fr a (by omega),
        out1 u2fr a (by omega), out1 u1fr a (by omega)]
    exact hzero a (by omega) (by omega)
  obtain ⟨t, r5, tpc, tsp, tpad, tpool, tfr⟩ :=
    dualBoot_run hDual hSched.engine u4pc u4pool u4zeroSc u4zeroPad
  -- Keep `pre ++ verifyData` at 0xff2970 across dualBoot and join with Mid.Pack.pool
  have hVerEq : pre ++ FoldStream.dst ++ tables ++ fixedTail = pre ++ verifyData := by
    rw [original]
    have hf : FoldStream.dst = folds := rfl
    rw [hf]; simp only [List.append_assoc]
  rw [hVerEq] at u4ver
  have tver : DataAt (pre ++ verifyData) 0xff2970 t := by
    apply keep_data u4ver _ (by rw [List.length_append, hpreLen, verifyData_length]; decide)
    intro q lo _; exact out1 tfr q (by omega)
  have tall : DataAt (Mid.Pack.pool ++ pre ++ verifyData) 0xfe9cc0 t := by
    rw [List.append_assoc]
    exact joinData tpool tver (by rw [Mid.Pack.pool_len]) (by rw [Mid.Pack.pool_len])
  have hfr : MemEqOutside [(0xfc0000, 0x1000000)] s t := by
    intro q hq
    have hq1 := hq _ (List.mem_cons_self ..)
    rw [out1 tfr q (by omega), out2 u4fr q (by omega) (by omega),
        out1 u3fr q (by omega), out1 u2fr q (by omega), out1 u1fr q (by omega)]
  refine ⟨t, k1 + 12169 + k3 + synthSteps + dualSteps, k1 + 17299 + k3 + synthSteps + dualSteps,
    by unfold fullBootSteps; omega, by unfold fullBootCycles; omega,
    (((r1.trans r2).trans r3).trans r4).trans r5, tpc, tsp, tpad, tall, hfr⟩

end ShrincsGolfCandidate.S2769.Machine.DpBoot

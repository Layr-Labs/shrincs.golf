import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.S2795.Machine.Defs

/-!
# Algebraic generator for the 7 search tables (`msWords`, 560 words)

Replaces the LEB-compressed `msWords` stream in `sgData` with a compact 81-instruction RV64IM
generator (`21` words in the unused `rep_nodem` slot at `0x1ed0`, `60` words at `0x3d60`) reading
`137` bytes of parameters (`msParams`) at `0xfffd80`.

Correctness is split cleanly into two parts:
1. A pure Lean model (`msRowGen` / `msTblGen`) matching the generator's exact `BitVec 64` operations,
   checked against `msWords` by **seven independent 80-word `decide +kernel` theorems**
   (`msTbl_eq_0` .. `msTbl_eq_6`) to keep kernel reduction tiny and OOM-proof.
2. Machine-level symbolic execution (`symRun_reloc` + `Steps.of_lbu`) proving that executing
   `CODE_ms_p1` / `CODE_ms_p2` writes `msTblGen` into `0xffe8f0 .. 0xfffa70` without touching memory
   outside `[0xffe8f0, 0xfffa70)`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.MsGen

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The 137 parameter bytes for all 7 `msWords` tables (stored at `0xfffd80 .. 0xfffe09`). -/
def msParams : List Byte := [
  144#8, 11#8, 177#8, 31#8, 9#8, 113#8, 6#8, 11#8, 32#8, 3#8, 11#8, 61#8, 1#8, 9#8, 220#8, 0#8, 9#8, 145#8, 0#8, 8#8, 97#8, 0#8, 7#8, 190#8,
  11#8, 41#8, 32#8, 9#8, 140#8, 6#8, 11#8, 50#8, 3#8, 11#8, 71#8, 1#8, 9#8, 173#8, 0#8, 8#8, 107#8, 0#8, 7#8, 92#8, 0#8, 7#8, 88#8, 0#8,
  7#8, 144#8, 11#8, 58#8, 28#8, 8#8, 55#8, 6#8, 11#8, 41#8, 3#8, 11#8, 76#8, 1#8, 9#8, 235#8, 0#8, 9#8, 122#8, 0#8, 7#8, 99#8, 0#8, 7#8,
  141#8, 14#8, 15#8, 28#8, 22#8, 16#8, 5#8, 10#8, 237#8, 1#8, 9#8, 20#8, 1#8, 8#8, 188#8, 0#8, 7#8, 144#8, 0#8, 6#8, 162#8, 0#8, 7#8, 1#8,
  40#8, 253#8, 26#8, 9#8, 4#8, 6#8, 11#8, 207#8, 5#8, 13#8, 34#8, 40#8, 253#8, 26#8, 9#8, 4#8, 6#8, 11#8, 207#8, 5#8, 13#8, 231#8, 0#8, 7#8,
  68#8, 40#8, 253#8, 26#8, 9#8, 4#8, 6#8, 11#8, 207#8, 5#8, 13#8, 231#8, 0#8, 7#8, 115#8, 0#8, 7#8]

/-- Part 1 of `ms_gen` (`21` words, placed in the unused `rep_nodem` slot at `0x1ed0`). -/
def CODE_ms_p1 : List (BitVec 32) := [
  0x00010513#32, 0x00fff5b7#32, 0x8f058593#32, 0x00000293#32, 0x00100813#32, 0x00054303#32, 0x00154383#32, 0x00250513#32, 0x01f37e13#32, 0x004e1e13#32,
  0x01c5b023#32, 0x0075b423#32, 0x0053d713#32, 0x00e5b823#32, 0xffd28e13#32, 0x01c03e33#32, 0x01c5bc23#32, 0x00535613#32, 0x00460613#32, 0x00c29913#32,
  0x6410106f#32]

/-- Part 2 of `ms_gen` (`60` words, placed at `0x3d60`, the start of `CODE_rodec_sg`). -/
def CODE_ms_p2 : List (BitVec 32) := [
  0x20090913#32, 0x00070463#32, 0x60000913#32, 0x40e609b3#32, 0x00190437#32, 0x0056e4b7#32, 0x00020a37#32, 0x04058693#32, 0x00100793#32, 0x00038e93#32,
  0x00300f93#32, 0x00300f13#32, 0x02c78063#32, 0x00054e83#32, 0x00154f03#32, 0x00254f83#32, 0x00350513#32, 0x008f1f13#32, 0x01eeeeb3#32, 0x00400f13#32,
  0x001e9e13#32, 0x01de0e33#32, 0x01ee1e33#32, 0x00fe1f33#32, 0x41e40333#32, 0x01e40433#32, 0x0066b023#32, 0x01c6b423#32, 0x01d6b823#32, 0xffdf8e13#32,
  0x01c81333#32, 0xfff30313#32, 0x0066bc23#32, 0x00ff8e33#32, 0x01c81333#32, 0x40648e33#32, 0x03c6b023#32, 0x03f6b423#32, 0x03c6bc23#32, 0x01078663#32,
  0x0296bc23#32, 0x006484b3#32, 0x006484b3#32, 0x40f98333#32, 0x01c31313#32, 0x41430333#32, 0x01230333#32, 0x00070663#32, 0x00c79463#32, 0x50000313#32,
  0x0266b823#32, 0x001a1a13#32, 0x04068693#32, 0x00178793#32, 0xf4f676e3#32, 0x28058593#32, 0x00128293#32, 0x00700e13#32, 0x01c2f463#32, 0x898fe06f#32]

/-! ### Pure Lean model of `ms_gen` -/

/-- Parameter byte `j` zero-extended to 64 bits (as `lbu` produces). -/
def pbyte (j : Nat) : Word := (msParams.getD j 0#8).zeroExtend 64

/-- Row state carried across rows `r = 1 .. R` of one table. -/
structure RowSt where
  off : Nat
  s0 : Word -- ent_ptr
  s1 : Word -- tab_ptr
  s4 : Word -- sh16
  deriving DecidableEq

/-- Output of one row `r ∈ 1 .. R`: next `RowSt` and the 8 generated 64-bit words. -/
def msRowStep (R : Nat) (Rval few tagBase s3 : Word) (r : Nat) (st : RowSt) : RowSt × List Word :=
  let rw : Word := BitVec.ofNat 64 r
  let (off', w2, w5, sh) : Nat × Word × Word × Word :=
    if r = R then (st.off, Rval, 3#64, 3#64)
    else (st.off + 3, pbyte st.off ||| (pbyte (st.off + 1) <<< 8), pbyte (st.off + 2), 4#64)
  let w1 := ((w2 <<< 1) + w2) <<< (sh.toNat % 64)
  let entStep := w1 <<< (rw.toNat % 64)
  let w0 := st.s0 - entStep
  let s0' := st.s0 + entStep
  let w3 := (1#64 <<< ((w5 - 3#64).toNat % 64)) - 1#64
  let tabStep := 1#64 <<< ((w5 + rw).toNat % 64)
  let w4 := st.s1 - tabStep
  let w7 := if r = 1 then w4 else st.s1
  let s1' := if r = 1 then st.s1 + tabStep else (st.s1 + tabStep) + tabStep
  let w6Raw := (((s3 - rw) <<< 28) - st.s4) + tagBase
  let w6 := if few ≠ 0#64 ∧ r = R then 0x500#64 else w6Raw
  let s4' := st.s4 <<< 1
  (⟨off', s0', s1', s4'⟩, [w0, w1, w2, w3, w4, w5, w6, w7])

/-- Run rows `r, r+1, ..., r+cnt-1` and collect their 8-word rows. -/
def msRowsLoop (R : Nat) (Rval few tagBase s3 : Word) : Nat → Nat → RowSt → RowSt × List Word
  | 0, _, st => (st, [])
  | cnt + 1, r, st =>
    let (st1, ws) := msRowStep R Rval few tagBase s3 r st
    let (st2, rest) := msRowsLoop R Rval few tagBase s3 cnt (r + 1) st1
    (st2, ws ++ rest)

private theorem msRowsLoop_length (R : Nat) (Rval few tagBase s3 : Word) :
    ∀ cnt r st, (msRowsLoop R Rval few tagBase s3 cnt r st).2.length = 8 * cnt := by
  intro cnt; induction cnt with
  | zero => intros; rfl
  | succ c ih =>
    intro r st
    rw [msRowsLoop]
    dsimp only [msRowStep]
    rw [List.length_append, ih]
    simp only [List.length_cons, List.length_nil]
    omega

private theorem list_getD_split (hdr rows : List Word) (R i : Nat)
    (h1 : hdr.length = 8) (h2 : rows.length = 8 * R) (hR : R ≤ 9) (hi : i < 80) :
    (hdr ++ rows ++ List.replicate (8 * (9 - R)) 0#64).getD i 0#64 =
      if i < 8 then hdr.getD i 0#64
      else if i < 8 + 8 * R then rows.getD (i - 8) 0#64
      else 0#64 := by
  simp only [List.append_assoc, List.getD_eq_getElem?_getD]
  split_ifs with h8 h8R
  · rw [List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_right (by omega), h1, List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_right (by omega), h1, List.getElem?_append_right (by omega), h2,
      List.getElem?_replicate, if_pos (by omega)]
    rfl

/-- Generate all 80 words of table `t` starting from byte offset `off`, returning `(nextOff, words80)`. -/
def msTblGen (t off : Nat) : Nat × List Word :=
  let b0 := pbyte off
  let b1 := pbyte (off + 1)
  let tip0 := (b0 &&& 31#64) <<< 4
  let few := b1 >>> 5
  let uFlag : Word := if BitVec.ult 0#64 (BitVec.ofNat 64 t + 0xfffffffffffffffd#64) then 1#64 else 0#64
  let R : Nat := (b0 >>> 5).toNat + 4
  let tagBase : Word := if few = 0#64 then (BitVec.ofNat 64 t <<< 12) + 0x200#64 else 0x600#64
  let s3 : Word := BitVec.ofNat 64 R - few
  let hdr : List Word := [tip0, b1, few, uFlag, 0#64, 0#64, 0#64, 0#64]
  let st0 : RowSt := ⟨off + 2, 0x190000#64, 0x56e000#64, 0x20000#64⟩
  let (stEnd, rows) := msRowsLoop R b1 few tagBase s3 R 1 st0
  let pad := List.replicate (8 * (9 - R)) 0#64
  (stEnd.off, hdr ++ rows ++ pad)

private theorem msTblGen_getD (t off i : Nat) (hR : (pbyte off >>> 5).toNat + 4 ≤ 9) (hi : i < 80) :
    let b0 := pbyte off
    let b1 := pbyte (off + 1)
    let tip0 := (b0 &&& 31#64) <<< 4
    let few := b1 >>> 5
    let uFlag : Word := if BitVec.ult 0#64 (BitVec.ofNat 64 t + 0xfffffffffffffffd#64) then 1#64 else 0#64
    let R := (b0 >>> 5).toNat + 4
    let tagBase : Word := if few = 0#64 then (BitVec.ofNat 64 t <<< 12) + 0x200#64 else 0x600#64
    let s3 : Word := BitVec.ofNat 64 R - few
    let st0 : RowSt := ⟨off + 2, 0x190000#64, 0x56e000#64, 0x20000#64⟩
    (msTblGen t off).2.getD i 0#64 =
      if i < 8 then ([tip0, b1, few, uFlag, 0#64, 0#64, 0#64, 0#64] : List Word).getD i 0#64
      else if i < 8 + 8 * R then (msRowsLoop R b1 few tagBase s3 R 1 st0).2.getD (i - 8) 0#64
      else 0#64 := by
  dsimp only [msTblGen]
  exact list_getD_split _ _ _ i rfl (msRowsLoop_length _ _ _ _ _ _ _ _) hR hi

private theorem hdr8_getD (a b c d : Word) (i : Nat) :
    ([a, b, c, d, 0#64, 0#64, 0#64, 0#64] : List Word).getD i 0#64 =
      if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else 0#64 := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> rfl

/-- Parameter byte offsets at the start of each table `t = 0 .. 7`. -/
def msTblOffs : List Nat := [0, 23, 49, 72, 95, 106, 120, 137]
def msTblOff (t : Nat) : Nat := msTblOffs.getD t 0

/-- Active row count `R` for each table `t = 0 .. 6`. -/
def msTblRs : List Nat := [8, 9, 8, 8, 4, 5, 6]
def msTblR (t : Nat) : Nat := msTblRs.getD t 0

/-! ### Chunked 80-word kernel checks (OOM-proof) -/

theorem msTbl_off_ok : ∀ t < 7,
    (msTblGen t (msTblOff t)).1 = msTblOff (t + 1) ∧
    (pbyte (msTblOff t) >>> 5).toNat + 4 = msTblR t ∧
    msTblR t ≤ 9 := by decide +kernel

theorem msTbl_eq_0 : (msTblGen 0 0).2 = (msWords.drop 0).take 80 := by decide +kernel
theorem msTbl_eq_1 : (msTblGen 1 23).2 = (msWords.drop 80).take 80 := by decide +kernel
theorem msTbl_eq_2 : (msTblGen 2 49).2 = (msWords.drop 160).take 80 := by decide +kernel
theorem msTbl_eq_3 : (msTblGen 3 72).2 = (msWords.drop 240).take 80 := by decide +kernel
theorem msTbl_eq_4 : (msTblGen 4 95).2 = (msWords.drop 320).take 80 := by decide +kernel
theorem msTbl_eq_5 : (msTblGen 5 106).2 = (msWords.drop 400).take 80 := by decide +kernel
theorem msTbl_eq_6 : (msTblGen 6 120).2 = (msWords.drop 480).take 80 := by decide +kernel

theorem msTbl_eq_all (t : Nat) (ht : t < 7) :
    (msTblGen t (msTblOff t)).2 = (msWords.drop (80 * t)).take 80 := by
  interval_cases t
  · exact msTbl_eq_0
  · exact msTbl_eq_1
  · exact msTbl_eq_2
  · exact msTbl_eq_3
  · exact msTbl_eq_4
  · exact msTbl_eq_5
  · exact msTbl_eq_6

theorem msTbl_word (t i : Nat) (ht : t < 7) (hi : i < 80) :
    (msTblGen t (msTblOff t)).2.getD i 0#64 = msWords.getD (80 * t + i) 0#64 := by
  rw [msTbl_eq_all t ht]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hi, ↓reduceIte]

/-! ### Symbolic execution blocks -/

private def blkP1Init : List (BitVec 32) := (CODE_ms_p1.drop 0).take 5
private def blkP1Hdr : List (BitVec 32) := (CODE_ms_p1.drop 7).take 13
private def blkP1Jump : List (BitVec 32) := (CODE_ms_p1.drop 20).take 1

private def blkTag0 : List (BitVec 32) := (CODE_ms_p2.drop 0).take 2
private def blkTag1 : List (BitVec 32) := (CODE_ms_p2.drop 2).take 1
private def blkRowInit : List (BitVec 32) := (CODE_ms_p2.drop 3).take 6
private def blkRowHead : List (BitVec 32) := (CODE_ms_p2.drop 9).take 4
private def blkRowRead : List (BitVec 32) := (CODE_ms_p2.drop 16).take 4
private def blkRowBodyA : List (BitVec 32) := (CODE_ms_p2.drop 20).take 20
private def blkTabGe2 : List (BitVec 32) := (CODE_ms_p2.drop 40).take 2
private def blkRowW6A : List (BitVec 32) := (CODE_ms_p2.drop 42).take 6
private def blkRowW6B : List (BitVec 32) := (CODE_ms_p2.drop 48).take 1
private def blkRowW6C : List (BitVec 32) := (CODE_ms_p2.drop 49).take 1
private def blkRowTail : List (BitVec 32) := (CODE_ms_p2.drop 50).take 5
private def blkTblEnd : List (BitVec 32) := (CODE_ms_p2.drop 55).take 4
private def blkTblBack : List (BitVec 32) := (CODE_ms_p2.drop 59).take 1

shrincs_block symP1Init := symRun {} blkP1Init 0x1000#64 10
shrincs_block symP1Hdr := symRun {} blkP1Hdr 0x1000#64 20
shrincs_block symP1Jump := symRun {} blkP1Jump 0x1f20#64 2

shrincs_block symTag0 := symRun {} blkTag0 0x1000#64 4
shrincs_block symTag1 := symRun {} blkTag1 0x1000#64 2
shrincs_block symRowInit := symRun {} blkRowInit 0x1000#64 10
shrincs_block symRowHead := symRun {} blkRowHead 0x1000#64 6
shrincs_block symRowRead := symRun {} blkRowRead 0x1000#64 6
shrincs_block symRowBodyA := symRun {} blkRowBodyA 0x1000#64 25
shrincs_block symTabGe2 := symRun {} blkTabGe2 0x1000#64 4
shrincs_block symRowW6A := symRun {} blkRowW6A 0x1000#64 8
shrincs_block symRowW6B := symRun {} blkRowW6B 0x1000#64 2
shrincs_block symRowW6C := symRun {} blkRowW6C 0x1000#64 2
shrincs_block symRowTail := symRun {} blkRowTail 0x1000#64 8
shrincs_block symTblEnd := symRun {} blkTblEnd 0x1000#64 6
shrincs_block symTblBack := symRun {} blkTblBack 0x3e4c#64 2

private theorem indepP1Init : allPcIndep blkP1Init = true := rfl
private theorem indepP1Hdr : allPcIndep blkP1Hdr = true := rfl
private theorem indepTag0 : allPcIndep blkTag0 = true := rfl
private theorem indepTag1 : allPcIndep blkTag1 = true := rfl
private theorem indepRowInit : allPcIndep blkRowInit = true := rfl
private theorem indepRowHead : allPcIndep blkRowHead = true := rfl
private theorem indepRowRead : allPcIndep blkRowRead = true := rfl
private theorem indepRowBodyA : allPcIndep blkRowBodyA = true := rfl
private theorem indepTabGe2 : allPcIndep blkTabGe2 = true := rfl
private theorem indepRowW6A : allPcIndep blkRowW6A = true := rfl
private theorem indepRowW6B : allPcIndep blkRowW6B = true := rfl
private theorem indepRowW6C : allPcIndep blkRowW6C = true := rfl
private theorem indepRowTail : allPcIndep blkRowTail = true := rfl
private theorem indepTblEnd : allPcIndep blkTblEnd = true := rfl

private theorem presP1Init : regFilePreserved [.x5, .x10, .x11, .x16] symP1Init.res.st.regs = true := rfl
private theorem presP1Hdr : regFilePreserved [.x10, .x12, .x14, .x18, .x28] symP1Hdr.res.st.regs = true := rfl
private theorem presTag0 : regFilePreserved [.x18] symTag0.res.st.regs = true := rfl
private theorem presTag1 : regFilePreserved [.x18] symTag1.res.st.regs = true := rfl
private theorem presRowInit : regFilePreserved [.x8, .x9, .x13, .x15, .x19, .x20] symRowInit.res.st.regs = true := rfl
private theorem presRowHead : regFilePreserved [.x29, .x30, .x31] symRowHead.res.st.regs = true := rfl
private theorem presRowRead : regFilePreserved [.x10, .x29, .x30] symRowRead.res.st.regs = true := rfl
private theorem presRowBodyA : regFilePreserved [.x6, .x8, .x28, .x30] symRowBodyA.res.st.regs = true := rfl
private theorem presTabGe2 : regFilePreserved [.x9] symTabGe2.res.st.regs = true := rfl
private theorem presRowW6A : regFilePreserved [.x6, .x9] symRowW6A.res.st.regs = true := rfl
private theorem presRowW6B : regFilePreserved [] symRowW6B.res.st.regs = true := rfl
private theorem presRowW6C : regFilePreserved [.x6] symRowW6C.res.st.regs = true := rfl
private theorem presRowTail : regFilePreserved [.x13, .x15, .x20] symRowTail.res.st.regs = true := rfl
private theorem presTblEnd : regFilePreserved [.x5, .x11, .x28] symTblEnd.res.st.regs = true := rfl

private theorem memNilP1Init : symP1Init.res.st.mem = [] := rfl
private theorem memNilTag0 : symTag0.res.st.mem = [] := rfl
private theorem memNilTag1 : symTag1.res.st.mem = [] := rfl
private theorem memNilRowInit : symRowInit.res.st.mem = [] := rfl
private theorem memNilRowHead : symRowHead.res.st.mem = [] := rfl
private theorem memNilRowRead : symRowRead.res.st.mem = [] := rfl
private theorem memNilRowW6A : symRowW6A.res.st.mem = [] := rfl
private theorem memNilRowW6B : symRowW6B.res.st.mem = [] := rfl
private theorem memNilRowW6C : symRowW6C.res.st.mem = [] := rfl
private theorem memNilTblEnd : symTblEnd.res.st.mem = [] := rfl

private theorem ofNat_ne {a b : Nat} (h : a ≠ b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro h'
  have h2 := congrArg BitVec.toNat h'
  rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at h2
  exact h h2

private theorem getByte_of_memEq {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (a : Word) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [h]

private theorem lbu_step {image : Image} {s : MachineState} {rd rs1 : Reg} {off12 : BitVec 12} {base offN : Nat}
    (hrd : rd ≠ .x0) (hf : fetch image s = some (.base (.LBU rd rs1 off12)))
    (haddr : s.getReg rs1 + signExtend12 off12 = BitVec.ofNat 64 (base + offN))
    (hlt : base + offN < 0x1000000) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = s.pc + 4#64 ∧
      t.getReg rd = (s.getByte (BitVec.ofNat 64 (base + offN))).zeroExtend 64 ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hv : accessValid (s.getReg rs1 + signExtend12 off12) 1 = true := by
    rw [haddr]; apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  refine ⟨_, Steps.of_lbu hf hv, rfl, ?_, fun r hr => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd, haddr]
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  · rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

private theorem av8 (A : Nat) (h1 : A + 8 ≤ 0x1000000) (h2 : A % 8 = 0) :
    accessValid (BitVec.ofNat 64 A) 8 = true := by
  apply accessValid_of_nat
  · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
  · rw [bv_ofNat_toNat_of_lt (by omega)]; exact h2

/-- Params `msParams` live at `0xfffd80 .. 0xfffe09`. -/
def ParamsAt (s : MachineState) : Prop :=
  ∀ i < 137, s.getByte (BitVec.ofNat 64 (0xfffd80 + i)) = msParams.getD i 0#8

private theorem ParamsAt.of_memEq {s t : MachineState} (h : ParamsAt s)
    (hm : ∀ a : Word, 0xfffa70 ≤ a.toNat → t.getMem a = s.getMem a) : ParamsAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [hm]
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega

/-! ### One row execution (`CODE_ms_p2[9..54]`) -/

private theorem row_run {image : Image} (hc2 : CodeAt image 0x3d60#64 CODE_ms_p2)
    (t R r : Nat) (ht : t < 7) (hR : R ≤ 9) (hr1 : 1 ≤ r) (hrR : r ≤ R)
    (Rval few tagBase s3 : Word) (st : RowSt) (hoff : r = R ∨ st.off + 3 ≤ 137)
    (s : MachineState) (hpc : s.pc = 0x3d60#64 + 36#64)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (0xfffd80 + st.off))
    (h13 : s.getReg .x13 = BitVec.ofNat 64 (0xffe8f0 + 640 * t + 64 * r))
    (h12 : s.getReg .x12 = BitVec.ofNat 64 R)
    (h15 : s.getReg .x15 = BitVec.ofNat 64 r)
    (h16 : s.getReg .x16 = 1#64)
    (h7 : s.getReg .x7 = Rval)
    (h14 : s.getReg .x14 = few)
    (h18 : s.getReg .x18 = tagBase)
    (h19 : s.getReg .x19 = s3)
    (h8 : s.getReg .x8 = st.s0)
    (h9 : s.getReg .x9 = st.s1)
    (h20 : s.getReg .x20 = st.s4)
    (hp : ParamsAt s) :
    let res := msRowStep R Rval few tagBase s3 r st
    ∃ k u, k ≤ 46 ∧ Steps image s k k u ∧
      u.pc = (if r + 1 ≤ R then 0x3d60#64 + 36#64 else 0x3d60#64 + 220#64) ∧
      u.getReg .x10 = BitVec.ofNat 64 (0xfffd80 + res.1.off) ∧
      u.getReg .x13 = BitVec.ofNat 64 (0xffe8f0 + 640 * t + 64 * (r + 1)) ∧
      u.getReg .x15 = BitVec.ofNat 64 (r + 1) ∧
      u.getReg .x8 = res.1.s0 ∧
      u.getReg .x9 = res.1.s1 ∧
      u.getReg .x20 = res.1.s4 ∧
      (∀ i < 8, u.getMem (BitVec.ofNat 64 (0xffe8f0 + 640 * t + 64 * r + 8 * i)) = res.2.getD i 0#64) ∧
      (∀ a : Word, a.toNat < 0xffe8f0 + 640 * t + 64 * r ∨ 0xffe8f0 + 640 * t + 64 * (r + 1) ≤ a.toNat → u.getMem a = s.getMem a) ∧
      RegsPreserved [.x6, .x8, .x9, .x10, .x13, .x15, .x20, .x28, .x29, .x30, .x31] s u := by
  set baseR := 0xffe8f0 + 640 * t + 64 * r with hbaseR
  -- Stage A: blkRowHead (9..12) + optional 3x lbu + blkRowRead (13..19) -> reach idx 20 (0x3d60 + 80)
  have hstH := symRun_reloc symRowHead indepRowHead (CodeAt.sub hc2 9 4 (by decide)) s
    (by rw [hpc]) (by simp [Result.obligs, symRowHead.res, Oblig.all])
  set sH := symRowHead.res.st.toState s (symRowHead.res.pc.eval s + ((0x3d60#64 + BitVec.ofNat 64 (4 * 9)) - 0x1000#64)) with hsH
  have hregH : RegsPreserved [.x29, .x30, .x31] s sH := SymState.regsPreserved presRowHead s _
  have hmemH : ∀ a, sH.getMem a = s.getMem a := SymState.memEq_of_nil memNilRowHead s _
  have hpcH : sH.pc = if r = R then 0x3d60#64 + 80#64 else 0x3d60#64 + 52#64 := by
    rw [hsH, SymState.toState_pc]
    simp only [symRowHead.res, E.eval, CmpOp.eval, h15, h12]
    have heq : (BitVec.ofNat 64 r == BitVec.ofNat 64 R) = decide (r = R) := by
      apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact this
      · intro h; rw [h]
    rw [heq]
    by_cases hc : r = R
    · simp only [hc, decide_true, ↓reduceIte]; bv_omega
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
  -- Unify both branches to state `sW` at idx 20 (`0x3d60 + 80`)
  let off' := if r = R then st.off else st.off + 3
  let w2 : Word := if r = R then Rval else pbyte st.off ||| (pbyte (st.off + 1) <<< 8)
  let w5 : Word := if r = R then 3#64 else pbyte (st.off + 2)
  let sh : Word := if r = R then 3#64 else 4#64
  have hW : ∃ kW sW, kW ≤ 11 ∧ Steps image s kW kW sW ∧ sW.pc = 0x3d60#64 + 80#64 ∧
      sW.getReg .x10 = BitVec.ofNat 64 (0xfffd80 + off') ∧
      sW.getReg .x29 = w2 ∧ sW.getReg .x31 = w5 ∧ sW.getReg .x30 = sh ∧
      (∀ a, sW.getMem a = s.getMem a) ∧
      RegsPreserved [.x10, .x29, .x30, .x31] s sW := by
    by_cases hc : r = R
    · refine ⟨4, sH, by decide, Steps.of_eq hstH (by simp [symRowHead.res]) (by simp [symRowHead.res]),
        by rw [hpcH, if_pos hc], ?_, ?_, ?_, ?_, hmemH,
        hregH.mono (by decide)⟩
      · rw [hregH .x10 (by decide), h10]; simp [off', hc]
      · rw [hsH, SymState.toState_getReg]; simp [symRowHead.res, RegFile.get, E.eval, h7, w2, hc]
      · rw [hsH, SymState.toState_getReg]; simp [symRowHead.res, RegFile.get, E.eval, w5, hc]
      · rw [hsH, SymState.toState_getReg]; simp [symRowHead.res, RegFile.get, E.eval, sh, hc]
    · have hoff3 : st.off + 3 ≤ 137 := hoff.resolve_left hc
      have hpcH' : sH.pc = 0x3d60#64 + 52#64 := by rw [hpcH, if_neg hc]
      have hH10 : sH.getReg .x10 = BitVec.ofNat 64 (0xfffd80 + st.off) := (hregH .x10 (by decide)).trans h10
      -- 13: lbu t4, 0(a0)
      obtain ⟨sL1, hstL1, hpcL1, hL1_29, hL1r, hL1m⟩ := lbu_step (rd := .x29) (rs1 := .x10) (off12 := 0#12)
        (base := 0xfffd80) (offN := st.off) (by decide)
        (by rw [CodeAt.fetch_at hc2 13 0x00054e83#32 rfl sH (by rw [hpcH'])]; rfl)
        (by rw [hH10, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]) (by omega)
      -- 14: lbu t5, 1(a0)
      obtain ⟨sL2, hstL2, hpcL2, hL2_30, hL2r, hL2m⟩ := lbu_step (rd := .x30) (rs1 := .x10) (off12 := 1#12)
        (base := 0xfffd80) (offN := st.off + 1) (by decide)
        (by rw [CodeAt.fetch_at hc2 14 0x00154f03#32 rfl sL1 (by rw [hpcL1, hpcH']; decide)]; rfl)
        (by rw [hL1r .x10 (by decide), hH10, show signExtend12 1#12 = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, Nat.add_assoc])
        (by omega)
      -- 15: lbu t6, 2(a0)
      obtain ⟨sL3, hstL3, hpcL3, hL3_31, hL3r, hL3m⟩ := lbu_step (rd := .x31) (rs1 := .x10) (off12 := 2#12)
        (base := 0xfffd80) (offN := st.off + 2) (by decide)
        (by rw [CodeAt.fetch_at hc2 15 0x00254f83#32 rfl sL2 (by rw [hpcL2, hpcL1, hpcH']; decide)]; rfl)
        (by rw [hL2r .x10 (by decide), hL1r .x10 (by decide), hH10, show signExtend12 2#12 = BitVec.ofNat 64 2 from rfl, bv_ofNat_add, Nat.add_assoc])
        (by omega)
      -- 16..19: blkRowRead
      have hstR := symRun_reloc symRowRead indepRowRead (CodeAt.sub hc2 16 4 (by decide)) sL3
        (by rw [hpcL3, hpcL2, hpcL1, hpcH']; decide) (by simp [Result.obligs, symRowRead.res, Oblig.all])
      set sR := symRowRead.res.st.toState sL3 (symRowRead.res.pc.eval sL3 + ((0x3d60#64 + BitVec.ofNat 64 (4 * 16)) - 0x1000#64)) with hsR
      have hregR : RegsPreserved [.x10, .x29, .x30] sL3 sR := SymState.regsPreserved presRowRead sL3 _
      have hmemR : ∀ a, sR.getMem a = sL3.getMem a := SymState.memEq_of_nil memNilRowRead sL3 _
      have hL3_29 : sL3.getReg .x29 = pbyte st.off := by
        rw [hL3r .x29 (by decide), hL2r .x29 (by decide), hL1_29, getByte_of_memEq hmemH, hp _ (by omega)]; rfl
      have hL3_30 : sL3.getReg .x30 = pbyte (st.off + 1) := by
        rw [hL3r .x30 (by decide), hL2_30, getByte_of_memEq hL1m, getByte_of_memEq hmemH, hp _ (by omega)]; rfl
      have hL3_31' : sL3.getReg .x31 = pbyte (st.off + 2) := by
        rw [hL3_31, getByte_of_memEq hL2m, getByte_of_memEq hL1m, getByte_of_memEq hmemH, hp _ (by omega)]; rfl
      have hL3_10 : sL3.getReg .x10 = BitVec.ofNat 64 (0xfffd80 + st.off) := by
        rw [hL3r .x10 (by decide), hL2r .x10 (by decide), hL1r .x10 (by decide), hH10]
      refine ⟨11, sR, by decide,
        Steps.of_eq ((((hstH.trans hstL1).trans hstL2).trans hstL3).trans hstR)
          (by simp [symRowHead.res, symRowRead.res]) (by simp [symRowHead.res, symRowRead.res]),
        by rw [hsR, SymState.toState_pc]; simp only [symRowRead.res, E.eval]; bv_omega,
        ?_, ?_, ?_, ?_, fun a => by rw [hmemR, hL3m, hL2m, hL1m, hmemH], ?_⟩
      · rw [hsR, SymState.toState_getReg]
        simp only [symRowRead.res, RegFile.get, E.eval, BinOp.eval, hL3_10, bv_ofNat_add, off', hc, ↓reduceIte, Nat.add_assoc]
      · rw [hsR, SymState.toState_getReg]
        simp only [symRowRead.res, RegFile.get, E.eval, BinOp.eval, hL3_29, hL3_30, w2, hc, ↓reduceIte]; rfl
      · rw [hregR .x31 (by decide), hL3_31']; simp [w5, hc]
      · rw [hsR, SymState.toState_getReg]; simp [symRowRead.res, RegFile.get, E.eval, sh, hc]
      · intro reg hreg
        have h29 : reg ≠ .x29 := fun h => hreg (by rw [h]; simp)
        have h30 : reg ≠ .x30 := fun h => hreg (by rw [h]; simp)
        have h31 : reg ≠ .x31 := fun h => hreg (by rw [h]; simp)
        rw [hregR reg (fun h => hreg (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
          hL3r reg h31, hL2r reg h30, hL1r reg h29,
          hregH reg (fun h => hreg (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto))]
  obtain ⟨kW, sW, hkW, hstW, hpcW, hW10, hW29, hW31, hW30, hWmem, hWreg⟩ := hW
  -- Read preserved registers at sW
  have hW8 : sW.getReg .x8 = st.s0 := (hWreg .x8 (by decide)).trans h8
  have hW9 : sW.getReg .x9 = st.s1 := (hWreg .x9 (by decide)).trans h9
  have hW12 : sW.getReg .x12 = BitVec.ofNat 64 R := (hWreg .x12 (by decide)).trans h12
  have hW13 : sW.getReg .x13 = BitVec.ofNat 64 baseR := (hWreg .x13 (by decide)).trans h13
  have hW14 : sW.getReg .x14 = few := (hWreg .x14 (by decide)).trans h14
  have hW15 : sW.getReg .x15 = BitVec.ofNat 64 r := (hWreg .x15 (by decide)).trans h15
  have hW16 : sW.getReg .x16 = 1#64 := (hWreg .x16 (by decide)).trans h16
  have hW18 : sW.getReg .x18 = tagBase := (hWreg .x18 (by decide)).trans h18
  have hW19 : sW.getReg .x19 = s3 := (hWreg .x19 (by decide)).trans h19
  have hW20 : sW.getReg .x20 = st.s4 := (hWreg .x20 (by decide)).trans h20
  -- Stage B: blkRowBodyA (20..39)
  have hstA := symRun_reloc symRowBodyA indepRowBodyA (CodeAt.sub hc2 20 20 (by decide)) sW
    (by rw [hpcW]) (by
      simp only [Result.obligs, symRowBodyA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hW13, BitVec.add_zero, bv_ofNat_add]
      repeat (first | exact trivial | exact av8 _ (by omega) (by omega) | (constructor; exact av8 _ (by omega) (by omega))))
  set sA := symRowBodyA.res.st.toState sW (symRowBodyA.res.pc.eval sW + ((0x3d60#64 + BitVec.ofNat 64 (4 * 20)) - 0x1000#64)) with hsA
  have hregA : RegsPreserved [.x6, .x8, .x28, .x30] sW sA := SymState.regsPreserved presRowBodyA sW _
  -- Abbreviations matching msRowStep
  let w1 : Word := ((w2 <<< 1) + w2) <<< (sh.toNat % 64)
  let entStep : Word := w1 <<< ((BitVec.ofNat 64 r).toNat % 64)
  let w0 : Word := st.s0 - entStep
  let s0' : Word := st.s0 + entStep
  let w3 : Word := (1#64 <<< ((w5 - 3#64).toNat % 64)) - 1#64
  let tabStep : Word := 1#64 <<< ((w5 + BitVec.ofNat 64 r).toNat % 64)
  let w4 : Word := st.s1 - tabStep
  have hA8 : sA.getReg .x8 = s0' := by
    rw [hsA, SymState.toState_getReg]
    simp only [symRowBodyA.res, RegFile.get, E.eval, BinOp.eval, hW8, hW29, hW30, hW15]; rfl
  have hA6 : sA.getReg .x6 = tabStep := by
    rw [hsA, SymState.toState_getReg]
    simp only [symRowBodyA.res, RegFile.get, E.eval, BinOp.eval, hW16, hW31, hW15]; rfl
  have hApc : sA.pc = if r = 1 then 0x3d60#64 + 168#64 else 0x3d60#64 + 160#64 := by
    rw [hsA, SymState.toState_pc]
    simp only [symRowBodyA.res, E.eval, CmpOp.eval, hW15, hW16]
    have heq : (BitVec.ofNat 64 r == 1#64) = decide (r = 1) := by
      apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact this
      · intro h; rw [h]
    by_cases hc : r = 1
    · rw [heq]; simp only [hc, decide_true, ↓reduceIte]; bv_omega
    · rw [heq]; simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
  have hAmem : ∀ a : Word, sA.getMem a =
      if a = BitVec.ofNat 64 (baseR + 56) then w4
      else if a = BitVec.ofNat 64 (baseR + 40) then w5
      else if a = BitVec.ofNat 64 (baseR + 32) then w4
      else if a = BitVec.ofNat 64 (baseR + 24) then w3
      else if a = BitVec.ofNat 64 (baseR + 16) then w2
      else if a = BitVec.ofNat 64 (baseR + 8) then w1
      else if a = BitVec.ofNat 64 baseR then w0
      else s.getMem a := by
    intro a
    rw [hsA, SymState.toState_getMem]
    have ha : ∀ k : Nat, BitVec.ofNat 64 baseR + BitVec.ofNat 64 k = BitVec.ofNat 64 (baseR + k) :=
      fun k => bv_ofNat_add _ _
    have hm3 : w5 + 0xfffffffffffffffd#64 = w5 - 3#64 := by bv_omega
    have hm1 : ∀ x : Word, x + 0xffffffffffffffff#64 = x - 1#64 := fun x => by bv_omega
    have hs1 : (1#64 : Word).toNat % 64 = 1 := rfl
    simp only [symRowBodyA.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hW13, hW8, hW9, hW15, hW16, hW29, hW30, hW31, hWmem]
    simp only [BitVec.add_zero, ha, hm3, hm1, hs1]
    rfl
  -- Stage C: optional blkTabGe2 (40..41) -> reach idx 42 (`0x3d60 + 168`)
  let w7 : Word := if r = 1 then w4 else st.s1
  let s1Mid : Word := if r = 1 then st.s1 else st.s1 + tabStep
  have hC : ∃ kC sC, kC ≤ 2 ∧ Steps image sA kC kC sC ∧ sC.pc = 0x3d60#64 + 168#64 ∧
      sC.getReg .x9 = s1Mid ∧
      (∀ a : Word, sC.getMem a = if a = BitVec.ofNat 64 (baseR + 56) then w7 else sA.getMem a) ∧
      RegsPreserved [.x9] sA sC := by
    by_cases hc : r = 1
    · refine ⟨0, sA, by decide, Steps.refl _, by rw [hApc, if_pos hc], ?_, ?_, fun _ _ => rfl⟩
      · rw [hregA .x9 (by decide), hW9]; simp [s1Mid, hc]
      · intro a; split_ifs with ha
        · subst ha; rw [hAmem]; simp [w7, hc]
        · rfl
    · have hA13 : sA.getReg .x13 = BitVec.ofNat 64 baseR := (hregA .x13 (by decide)).trans hW13
      have hA9 : sA.getReg .x9 = st.s1 := (hregA .x9 (by decide)).trans hW9
      have hstG := symRun_reloc symTabGe2 indepTabGe2 (CodeAt.sub hc2 40 2 (by decide)) sA
        (by rw [hApc, if_neg hc]) (by
          simp only [Result.obligs, symTabGe2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hA13, bv_ofNat_add]
          exact av8 _ (by omega) (by omega))
      set sG := symTabGe2.res.st.toState sA (symTabGe2.res.pc.eval sA + ((0x3d60#64 + BitVec.ofNat 64 (4 * 40)) - 0x1000#64)) with hsG
      refine ⟨2, sG, by decide, Steps.of_eq hstG (by simp [symTabGe2.res]) (by simp [symTabGe2.res]),
        by rw [hsG, SymState.toState_pc]; simp only [symTabGe2.res, E.eval]; bv_omega,
        ?_, ?_, SymState.regsPreserved presTabGe2 sA _⟩
      · rw [hsG, SymState.toState_getReg]
        simp only [symTabGe2.res, RegFile.get, E.eval, BinOp.eval, hA9, hA6, s1Mid, hc, ↓reduceIte]
      · intro a; rw [hsG, SymState.toState_getMem]
        simp only [symTabGe2.res, memEval, Addr.eval, E.eval, hA13, hA9, bv_ofNat_add, w7, hc, ↓reduceIte]
  obtain ⟨kC, sC, hkC, hstC, hpcC, hC9, hCmem, hCreg⟩ := hC
  -- Stage D: blkRowW6A (42..47) + optional W6B/W6C (48..49) -> reach idx 50 (`0x3d60 + 200`)
  have hC6 : sC.getReg .x6 = tabStep := (hCreg .x6 (by decide)).trans hA6
  have hC12 : sC.getReg .x12 = BitVec.ofNat 64 R := (hCreg .x12 (by decide)).trans ((hregA .x12 (by decide)).trans hW12)
  have hC14 : sC.getReg .x14 = few := (hCreg .x14 (by decide)).trans ((hregA .x14 (by decide)).trans hW14)
  have hC15 : sC.getReg .x15 = BitVec.ofNat 64 r := (hCreg .x15 (by decide)).trans ((hregA .x15 (by decide)).trans hW15)
  have hC18 : sC.getReg .x18 = tagBase := (hCreg .x18 (by decide)).trans ((hregA .x18 (by decide)).trans hW18)
  have hC19 : sC.getReg .x19 = s3 := (hCreg .x19 (by decide)).trans ((hregA .x19 (by decide)).trans hW19)
  have hC20 : sC.getReg .x20 = st.s4 := (hCreg .x20 (by decide)).trans ((hregA .x20 (by decide)).trans hW20)
  have hst6A := symRun_reloc symRowW6A indepRowW6A (CodeAt.sub hc2 42 6 (by decide)) sC
    (by rw [hpcC]) (by simp [Result.obligs, symRowW6A.res, Oblig.all])
  set s6A := symRowW6A.res.st.toState sC (symRowW6A.res.pc.eval sC + ((0x3d60#64 + BitVec.ofNat 64 (4 * 42)) - 0x1000#64)) with hs6A
  have hreg6A : RegsPreserved [.x6, .x9] sC s6A := SymState.regsPreserved presRowW6A sC _
  have hmem6A : ∀ a, s6A.getMem a = sC.getMem a := SymState.memEq_of_nil memNilRowW6A sC _
  let s1' : Word := s1Mid + tabStep
  let w6Raw : Word := (((s3 - BitVec.ofNat 64 r) <<< 28) - st.s4) + tagBase
  let w6 : Word := if few ≠ 0#64 ∧ r = R then 0x500#64 else w6Raw
  have h6A9 : s6A.getReg .x9 = s1' := by
    rw [hs6A, SymState.toState_getReg]
    simp only [symRowW6A.res, RegFile.get, E.eval, BinOp.eval, hC9, hC6]; rfl
  have h6A6 : s6A.getReg .x6 = w6Raw := by
    rw [hs6A, SymState.toState_getReg]
    simp only [symRowW6A.res, RegFile.get, E.eval, BinOp.eval, hC19, hC15, hC20, hC18]; rfl
  have h6Apc : s6A.pc = if few = 0#64 then 0x3d60#64 + 200#64 else 0x3d60#64 + 192#64 := by
    rw [hs6A, SymState.toState_pc]
    simp only [symRowW6A.res, E.eval, CmpOp.eval, hC14]
    by_cases hf : few = 0#64
    · simp only [hf, beq_self_eq_true, ↓reduceIte]; bv_omega
    · have hne : (few == 0#64) = false := beq_false_of_ne hf
      simp only [hne, Bool.false_eq_true, ↓reduceIte, if_neg hf]; bv_omega
  have hD : ∃ kD sD, kD ≤ 2 ∧ Steps image s6A kD kD sD ∧ sD.pc = 0x3d60#64 + 200#64 ∧
      sD.getReg .x6 = w6 ∧ (∀ a, sD.getMem a = s6A.getMem a) ∧ RegsPreserved [.x6] s6A sD := by
    by_cases hf : few = 0#64
    · refine ⟨0, s6A, by decide, Steps.refl _, by rw [h6Apc, if_pos hf],
        by rw [h6A6]; simp [w6, hf], fun _ => rfl, fun _ _ => rfl⟩
    · have hst6B := symRun_reloc symRowW6B indepRowW6B (CodeAt.sub hc2 48 1 (by decide)) s6A
        (by rw [h6Apc, if_neg hf]) (by simp [Result.obligs, symRowW6B.res, Oblig.all])
      set s6B := symRowW6B.res.st.toState s6A (symRowW6B.res.pc.eval s6A + ((0x3d60#64 + BitVec.ofNat 64 (4 * 48)) - 0x1000#64)) with hs6B
      have hreg6B : RegsPreserved [] s6A s6B := SymState.regsPreserved presRowW6B s6A _
      have hmem6B : ∀ a, s6B.getMem a = s6A.getMem a := SymState.memEq_of_nil memNilRowW6B s6A _
      have h6B15 : s6A.getReg .x15 = BitVec.ofNat 64 r := (hreg6A .x15 (by decide)).trans hC15
      have h6B12 : s6A.getReg .x12 = BitVec.ofNat 64 R := (hreg6A .x12 (by decide)).trans hC12
      have h6Bpc : s6B.pc = if r = R then 0x3d60#64 + 196#64 else 0x3d60#64 + 200#64 := by
        rw [hs6B, SymState.toState_pc]
        simp only [symRowW6B.res, E.eval, CmpOp.eval, h6B15, h6B12]
        have heq : (BitVec.ofNat 64 r != BitVec.ofNat 64 R) = decide (r ≠ R) := by
          apply Bool.eq_iff_iff.mpr; simp only [bne_iff_ne, decide_eq_true_eq]
          constructor
          · intro h he; exact h (by rw [he])
          · intro h he; have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact h this
        rw [heq]
        by_cases hrr : r = R
        · simp only [hrr, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
        · simp only [hrr, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]; bv_omega
      by_cases hrr : r = R
      · have hst6C := symRun_reloc symRowW6C indepRowW6C (CodeAt.sub hc2 49 1 (by decide)) s6B
          (by rw [h6Bpc, if_pos hrr]) (by simp [Result.obligs, symRowW6C.res, Oblig.all])
        set s6C := symRowW6C.res.st.toState s6B (symRowW6C.res.pc.eval s6B + ((0x3d60#64 + BitVec.ofNat 64 (4 * 49)) - 0x1000#64)) with hs6C
        have hreg6C : RegsPreserved [.x6] s6B s6C := SymState.regsPreserved presRowW6C s6B _
        have hmem6C : ∀ a, s6C.getMem a = s6B.getMem a := SymState.memEq_of_nil memNilRowW6C s6B _
        refine ⟨2, s6C, by decide,
          Steps.of_eq (hst6B.trans hst6C) (by simp [symRowW6B.res, symRowW6C.res]) (by simp [symRowW6B.res, symRowW6C.res]),
          by rw [hs6C, SymState.toState_pc]; simp only [symRowW6C.res, E.eval]; bv_omega,
          by rw [hs6C, SymState.toState_getReg]; simp [symRowW6C.res, RegFile.get, E.eval, w6, hf, hrr],
          fun a => (hmem6C a).trans (hmem6B a),
          hreg6B.trans hreg6C (by decide) (by decide)⟩
      · refine ⟨1, s6B, by decide, Steps.of_eq hst6B (by simp [symRowW6B.res]) (by simp [symRowW6B.res]),
          by rw [h6Bpc, if_neg hrr],
          by rw [hreg6B .x6 (by decide), h6A6]; simp [w6, hf, hrr],
          hmem6B, hreg6B.mono (by decide)⟩
  obtain ⟨kD, sD, hkD, hstD, hpcD, hD6, hDmem, hDreg⟩ := hD
  -- Stage E: blkRowTail (50..54)
  have hD13 : sD.getReg .x13 = BitVec.ofNat 64 baseR :=
    (hDreg .x13 (by decide)).trans ((hreg6A .x13 (by decide)).trans ((hCreg .x13 (by decide)).trans ((hregA .x13 (by decide)).trans hW13)))
  have hD12 : sD.getReg .x12 = BitVec.ofNat 64 R :=
    (hDreg .x12 (by decide)).trans ((hreg6A .x12 (by decide)).trans hC12)
  have hD15 : sD.getReg .x15 = BitVec.ofNat 64 r :=
    (hDreg .x15 (by decide)).trans ((hreg6A .x15 (by decide)).trans hC15)
  have hD20 : sD.getReg .x20 = st.s4 :=
    (hDreg .x20 (by decide)).trans ((hreg6A .x20 (by decide)).trans hC20)
  have hstT := symRun_reloc symRowTail indepRowTail (CodeAt.sub hc2 50 5 (by decide)) sD
    (by rw [hpcD]) (by
      simp only [Result.obligs, symRowTail.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hD13, bv_ofNat_add]
      exact av8 _ (by omega) (by omega))
  set u := symRowTail.res.st.toState sD (symRowTail.res.pc.eval sD + ((0x3d60#64 + BitVec.ofNat 64 (4 * 50)) - 0x1000#64)) with hu
  have hregT : RegsPreserved [.x13, .x15, .x20] sD u := SymState.regsPreserved presRowTail sD _
  -- Combine all steps
  have hsteps : Steps image s (kW + 20 + kC + 6 + kD + 5) (kW + 20 + kC + 6 + kD + 5) u :=
    Steps.of_eq (((((hstW.trans hstA).trans hstC).trans hst6A).trans hstD).trans hstT)
      (by simp [symRowBodyA.res, symRowW6A.res, symRowTail.res])
      (by simp [symRowBodyA.res, symRowW6A.res, symRowTail.res])
  -- Final memory characterization
  have hUmem : ∀ a : Word, u.getMem a = if a = BitVec.ofNat 64 (baseR + 48) then w6 else sC.getMem a := by
    intro a; rw [hu, SymState.toState_getMem]
    simp only [symRowTail.res, memEval, Addr.eval, E.eval, hD13, hD6, bv_ofNat_add, hDmem, hmem6A]
  have hs1'_eq : s1' = (if r = 1 then st.s1 + tabStep else (st.s1 + tabStep) + tabStep) := by
    by_cases hc : r = 1 <;> simp [s1', s1Mid, hc]
  refine ⟨kW + 20 + kC + 6 + kD + 5, u, by omega, hsteps, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu, SymState.toState_pc]
    simp only [symRowTail.res, E.eval, CmpOp.eval, BinOp.eval, hD12, hD15, bv_ofNat_add]
    have huge : (!BitVec.ult (BitVec.ofNat 64 R) (BitVec.ofNat 64 (r + 1))) = decide (r + 1 ≤ R) := by
      unfold BitVec.ult
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      by_cases hc : r + 1 ≤ R
      · have h1 : ¬ R < r + 1 := by omega
        simp [hc, h1]
      · have h1 : R < r + 1 := by omega
        simp [hc, h1]
    by_cases hc : r + 1 ≤ R
    · simp only [huge, hc, decide_true, ↓reduceIte]; bv_omega
    · simp only [huge, hc, decide_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
  · rw [hregT .x10 (by decide), hDreg .x10 (by decide), hreg6A .x10 (by decide),
      hCreg .x10 (by decide), hregA .x10 (by decide), hW10]
    simp [msRowStep, off']; split_ifs <;> rfl
  · rw [hu, SymState.toState_getReg]
    simp only [symRowTail.res, RegFile.get, E.eval, BinOp.eval, hD13, bv_ofNat_add]; congr 1
  · rw [hu, SymState.toState_getReg]
    simp only [symRowTail.res, RegFile.get, E.eval, BinOp.eval, hD15, bv_ofNat_add]
  · rw [hregT .x8 (by decide), hDreg .x8 (by decide), hreg6A .x8 (by decide), hCreg .x8 (by decide), hA8]
    simp only [msRowStep, s0', entStep, w1, w2, sh]; split_ifs <;> rfl
  · rw [hregT .x9 (by decide), hDreg .x9 (by decide), h6A9, hs1'_eq]
    simp only [msRowStep, tabStep, w5]; split_ifs <;> rfl
  · rw [hu, SymState.toState_getReg]
    simp only [symRowTail.res, RegFile.get, E.eval, BinOp.eval, hD20, msRowStep]; rfl
  · intro i hi
    rw [hUmem, hCmem, hAmem]
    interval_cases i
    · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega)),
        if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega)),
        if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega)),
        if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega)),
        if_pos (by congr 1)]
      simp only [msRowStep, w0, entStep, w1, w2, sh]; split_ifs <;> rfl
    · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega)),
        if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega)),
        if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega)),
        if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_pos rfl]
      simp only [msRowStep, w1, w2, sh]; split_ifs <;> rfl
    · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega)),
        if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega)),
        if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega)),
        if_pos rfl]
      simp only [msRowStep, w2]; split_ifs <;> rfl
    · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega)),
        if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega)),
        if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_pos rfl]
      simp only [msRowStep, w3, w5]; split_ifs <;> rfl
    · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega)),
        if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega)),
        if_pos rfl]
      simp only [msRowStep, w4, tabStep, w5]; split_ifs <;> rfl
    · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega)),
        if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_pos rfl]
      simp only [msRowStep, w5]; split_ifs <;> rfl
    · rw [if_pos rfl]
      simp only [msRowStep, w6, w6Raw]; split_ifs <;> rfl
    · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_pos rfl]
      simp only [msRowStep, w7, w4, tabStep, w5]; split_ifs <;> rfl
  · intro a ha
    rw [hUmem, hCmem, hAmem]
    have hne : ∀ k < 8, a ≠ BitVec.ofNat 64 (baseR + 8 * k) := fun k hk he => by
      rw [he, bv_ofNat_toNat_of_lt (by omega)] at ha; omega
    rw [if_neg (hne 6 (by decide)), if_neg (hne 7 (by decide)), if_neg (hne 7 (by decide)),
      if_neg (hne 5 (by decide)), if_neg (hne 4 (by decide)), if_neg (hne 3 (by decide)),
      if_neg (hne 2 (by decide)), if_neg (hne 1 (by decide)), if_neg (by simpa using hne 0 (by decide))]
  · exact (((((hWreg.mono (by decide)).trans (hregA.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hCreg.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hreg6A.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hDreg.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregT.mono (by decide)) (fun _ h => h) (fun _ h => h)

/-! ### Row loop (`r .. R`) -/

private theorem rows_run {image : Image} (hc2 : CodeAt image 0x3d60#64 CODE_ms_p2)
    (t R : Nat) (ht : t < 7) (hR : R ≤ 9) (Rval few tagBase s3 : Word) :
    ∀ cnt r (st : RowSt) (s : MachineState),
      1 ≤ r → r + cnt = R + 1 → 1 ≤ cnt →
      st.off + 3 * (cnt - 1) ≤ 137 →
      s.pc = 0x3d60#64 + 36#64 →
      s.getReg .x10 = BitVec.ofNat 64 (0xfffd80 + st.off) →
      s.getReg .x13 = BitVec.ofNat 64 (0xffe8f0 + 640 * t + 64 * r) →
      s.getReg .x12 = BitVec.ofNat 64 R →
      s.getReg .x15 = BitVec.ofNat 64 r →
      s.getReg .x16 = 1#64 →
      s.getReg .x7 = Rval →
      s.getReg .x14 = few →
      s.getReg .x18 = tagBase →
      s.getReg .x19 = s3 →
      s.getReg .x8 = st.s0 →
      s.getReg .x9 = st.s1 →
      s.getReg .x20 = st.s4 →
      ParamsAt s →
      let res := msRowsLoop R Rval few tagBase s3 cnt r st
      ∃ k u, k ≤ 46 * cnt ∧ Steps image s k k u ∧
        u.pc = 0x3d60#64 + 220#64 ∧
        u.getReg .x10 = BitVec.ofNat 64 (0xfffd80 + res.1.off) ∧
        (∀ j < 8 * cnt, u.getMem (BitVec.ofNat 64 (0xffe8f0 + 640 * t + 64 * r + 8 * j)) = res.2.getD j 0#64) ∧
        (∀ a : Word, a.toNat < 0xffe8f0 + 640 * t + 64 * r ∨ 0xffe8f0 + 640 * t + 64 * (r + cnt) ≤ a.toNat → u.getMem a = s.getMem a) ∧
        RegsPreserved [.x6, .x8, .x9, .x10, .x13, .x15, .x20, .x28, .x29, .x30, .x31] s u := by
  intro cnt
  induction cnt with
  | zero => intro _ _ _ _ _ h1; omega
  | succ cnt ih =>
    intro r st s hr1 hrc _ hoff hpc h10 h13 h12 h15 h16 h7 h14 h18 h19 h8 h9 h20 hp
    cases cnt with
    | zero =>
      have hrR : r = R := by omega
      obtain ⟨k, u, hk, hst, hupc, hu10, _, _, _, _, _, hum, huno, hreg⟩ :=
        row_run hc2 t R r ht hR hr1 (by omega) Rval few tagBase s3 st (.inl hrR) s hpc h10 h13 h12 h15 h16 h7 h14 h18 h19 h8 h9 h20 hp
      refine ⟨k, u, by omega, hst, by rw [hupc, if_neg (by omega)], hu10, ?_, huno, hreg⟩
      intro j hj
      simp only [msRowsLoop, List.append_nil]
      exact hum j hj
    | succ cnt' =>
      have hne : r ≠ R := by omega
      have hoff3 : st.off + 3 ≤ 137 := by omega
      obtain ⟨k1, u1, hk1, hst1, hu1pc, hu10, hu13, hu15, hu8, hu9, hu20, hu1m, hu1no, hreg1⟩ :=
        row_run hc2 t R r ht hR hr1 (by omega) Rval few tagBase s3 st (.inr hoff3) s hpc h10 h13 h12 h15 h16 h7 h14 h18 h19 h8 h9 h20 hp
      set st1 := (msRowStep R Rval few tagBase s3 r st).1 with hst1Def
      set ws1 := (msRowStep R Rval few tagBase s3 r st).2 with hws1Def
      have hws1len : ws1.length = 8 := by simp [hws1Def, msRowStep]
      have hst1off : st1.off = st.off + 3 := by simp [hst1Def, msRowStep, hne]
      have hp1 : ParamsAt u1 := hp.of_memEq fun a ha => hu1no a (.inr (by omega))
      obtain ⟨k2, u2, hk2, hst2, hu2pc, hu210, hu2m, hu2no, hreg2⟩ :=
        ih (r + 1) st1 u1 (by omega) (by omega) (by omega) (by omega)
          (by rw [hu1pc, if_pos (by omega)]) hu10 hu13
          ((hreg1 .x12 (by decide)).trans h12) hu15 ((hreg1 .x16 (by decide)).trans h16)
          ((hreg1 .x7 (by decide)).trans h7) ((hreg1 .x14 (by decide)).trans h14)
          ((hreg1 .x18 (by decide)).trans h18) ((hreg1 .x19 (by decide)).trans h19)
          hu8 hu9 hu20 hp1
      refine ⟨k1 + k2, u2, by omega, hst1.trans hst2, hu2pc, hu210, ?_, ?_,
        hreg1.trans hreg2 (fun _ h => h) (fun _ h => h)⟩
      · intro j hj
        rw [msRowsLoop]
        dsimp only
        rw [← hst1Def, ← hws1Def]
        by_cases hj8 : j < 8
        · have hne2 : (BitVec.ofNat 64 (0xffe8f0 + 640 * t + 64 * r + 8 * j)).toNat < 0xffe8f0 + 640 * t + 64 * (r + 1) := by
            rw [bv_ofNat_toNat_of_lt (by omega)]; omega
          rw [hu2no _ (.inl hne2), hu1m j hj8]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : j < ws1.length)]
        · have hge : j ≥ 8 := by omega
          have hidx : 0xffe8f0 + 640 * t + 64 * r + 8 * j = 0xffe8f0 + 640 * t + 64 * (r + 1) + 8 * (j - 8) := by omega
          rw [hidx, hu2m (j - 8) (by omega)]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : ws1.length ≤ j), hws1len]
      · intro a ha
        rw [hu2no a (by omega), hu1no a (by omega)]

/-! ### One table execution (`CODE_ms_p1[5..20]` + `CODE_ms_p2[0..59]`) -/

private theorem tbl_run {image : Image}
    (hc1 : CodeAt image 0x1ed0#64 CODE_ms_p1) (hc2 : CodeAt image 0x3d60#64 CODE_ms_p2)
    (t : Nat) (ht : t < 7) (s : MachineState)
    (hpc : s.pc = 0x1ed0#64 + 20#64)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 t)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (0xfffd80 + msTblOff t))
    (h11 : s.getReg .x11 = BitVec.ofNat 64 (0xffe8f0 + 640 * t))
    (h16 : s.getReg .x16 = 1#64)
    (hz : ∀ a : Word, 0xffe8f0 + 640 * t ≤ a.toNat → a.toNat < 0xffe8f0 + 640 * (t + 1) → s.getMem a = 0#64)
    (hp : ParamsAt s) :
    ∃ k u, k ≤ 450 ∧ Steps image s k k u ∧
      u.pc = (if t + 1 < 7 then 0x1ed0#64 + 20#64 else 0x3d60#64 + 240#64) ∧
      u.getReg .x5 = BitVec.ofNat 64 (t + 1) ∧
      u.getReg .x10 = BitVec.ofNat 64 (0xfffd80 + msTblOff (t + 1)) ∧
      u.getReg .x11 = BitVec.ofNat 64 (0xffe8f0 + 640 * (t + 1)) ∧
      u.getReg .x16 = 1#64 ∧
      u.getReg .x3 = s.getReg .x3 ∧ u.getReg .x4 = s.getReg .x4 ∧
      (∀ i < 80, u.getMem (BitVec.ofNat 64 (0xffe8f0 + 640 * t + 8 * i)) = msWords.getD (80 * t + i) 0#64) ∧
      (∀ a : Word, a.toNat < 0xffe8f0 + 640 * t ∨ 0xffe8f0 + 640 * (t + 1) ≤ a.toNat → u.getMem a = s.getMem a) := by
  set off := msTblOff t with hoffDef
  set R := msTblR t with hRDef
  have hok := msTbl_off_ok t ht
  have hoff_next : (msTblGen t off).1 = msTblOff (t + 1) := hok.1
  have hR_eq : (pbyte off >>> 5).toNat + 4 = R := hok.2.1
  have hR_le : R ≤ 9 := hok.2.2
  have hR_ge : 4 ≤ R := by omega
  have hoff_le : off + 2 + 3 * (R - 1) ≤ 137 := by
    have h : ∀ t' < 7, msTblOff t' + 2 + 3 * (msTblR t' - 1) ≤ 137 := by decide
    exact h t ht
  set baseT := 0xffe8f0 + 640 * t with hbaseT
  -- 5: lbu t1, 0(a0); 6: lbu t2, 1(a0)
  obtain ⟨s1, hst1, hpc1, h1_6, h1r, h1m⟩ := lbu_step (rd := .x6) (rs1 := .x10) (off12 := 0#12)
    (base := 0xfffd80) (offN := off) (by decide)
    (by rw [CodeAt.fetch_at hc1 5 0x00054303#32 rfl s (by rw [hpc])]; rfl)
    (by rw [h10, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]) (by omega)
  obtain ⟨s2, hst2, hpc2, h2_7, h2r, h2m⟩ := lbu_step (rd := .x7) (rs1 := .x10) (off12 := 1#12)
    (base := 0xfffd80) (offN := off + 1) (by decide)
    (by rw [CodeAt.fetch_at hc1 6 0x00154383#32 rfl s1 (by rw [hpc1, hpc]; decide)]; rfl)
    (by rw [h1r .x10 (by decide), h10, show signExtend12 1#12 = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, Nat.add_assoc])
    (by omega)
  have hb0 : s2.getReg .x6 = pbyte off := by rw [h2r .x6 (by decide), h1_6, hp _ (by omega)]; rfl
  have hb1 : s2.getReg .x7 = pbyte (off + 1) := by rw [h2_7, getByte_of_memEq h1m, hp _ (by omega)]; rfl
  have h2_5 : s2.getReg .x5 = BitVec.ofNat 64 t := by rw [h2r .x5 (by decide), h1r .x5 (by decide), h5]
  have h2_10 : s2.getReg .x10 = BitVec.ofNat 64 (0xfffd80 + off) := by rw [h2r .x10 (by decide), h1r .x10 (by decide), h10]
  have h2_11 : s2.getReg .x11 = BitVec.ofNat 64 baseT := by rw [h2r .x11 (by decide), h1r .x11 (by decide), h11]
  have h2_16 : s2.getReg .x16 = 1#64 := by rw [h2r .x16 (by decide), h1r .x16 (by decide), h16]
  -- 7..19: blkP1Hdr (13 insns)
  have hstHdr := symRun_reloc symP1Hdr indepP1Hdr (CodeAt.sub hc1 7 13 (by decide)) s2
    (by rw [hpc2, hpc1, hpc]; decide) (by
      simp only [Result.obligs, symP1Hdr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h2_11, BitVec.add_zero, bv_ofNat_add]
      repeat (first | exact trivial | exact av8 _ (by omega) (by omega) | (constructor; exact av8 _ (by omega) (by omega))))
  set s3 := symP1Hdr.res.st.toState s2 (symP1Hdr.res.pc.eval s2 + ((0x1ed0#64 + BitVec.ofNat 64 (4 * 7)) - 0x1000#64)) with hs3
  have hreg3 : RegsPreserved [.x10, .x12, .x14, .x18, .x28] s2 s3 := SymState.regsPreserved presP1Hdr s2 _
  -- 20: blkP1Jump (`j 0x3d60`)
  have hstJ := symRun_sound symP1Jump (CodeAt.sub hc1 20 1 (by decide)) s3
    (by rw [hs3, SymState.toState_pc]; simp only [symP1Hdr.res, E.eval]; bv_omega) trivial
  set s4 := symP1Jump.res.toState s3 with hs4
  have hreg4 : ∀ r, s4.getReg r = s3.getReg r := fun r =>
    SymState.regsPreserved (by rfl : regFilePreserved [] symP1Jump.res.st.regs = true) s3 _ r (by simp)
  have hmem4 : ∀ a, s4.getMem a = s3.getMem a := fun _ => rfl
  -- Header values
  let tip0 : Word := (pbyte off &&& 31#64) <<< 4
  let Rval : Word := pbyte (off + 1)
  let few : Word := Rval >>> 5
  let uFlag : Word := if BitVec.ult 0#64 (BitVec.ofNat 64 t + 0xfffffffffffffffd#64) then 1#64 else 0#64
  have h4_10 : s4.getReg .x10 = BitVec.ofNat 64 (0xfffd80 + (off + 2)) := by
    rw [hreg4, hs3, SymState.toState_getReg]
    simp only [symP1Hdr.res, RegFile.get, E.eval, BinOp.eval, h2_10, bv_ofNat_add, Nat.add_assoc]
  have h4_12 : s4.getReg .x12 = BitVec.ofNat 64 R := by
    rw [hreg4, hs3, SymState.toState_getReg]
    simp only [symP1Hdr.res, RegFile.get, E.eval, BinOp.eval, hb0]
    have hlt : (pbyte off >>> 5).toNat < 8 := by
      have : (pbyte off).toNat < 256 := by unfold pbyte; simp; omega
      simp [BitVec.toNat_ushiftRight]; omega
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [show (5 % 2 ^ 64 % 64) = 5 from rfl, show (4 % 2 ^ 64) = 4 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact hR_eq
  have h4_14 : s4.getReg .x14 = few := by
    rw [hreg4, hs3, SymState.toState_getReg]; simp only [symP1Hdr.res, RegFile.get, E.eval, BinOp.eval, hb1]; rfl
  have h4_18 : s4.getReg .x18 = BitVec.ofNat 64 t <<< 12 := by
    rw [hreg4, hs3, SymState.toState_getReg]; simp only [symP1Hdr.res, RegFile.get, E.eval, BinOp.eval, h2_5]; rfl
  have h4_5 : s4.getReg .x5 = BitVec.ofNat 64 t := (hreg4 .x5).trans ((hreg3 .x5 (by decide)).trans h2_5)
  have h4_7 : s4.getReg .x7 = Rval := (hreg4 .x7).trans ((hreg3 .x7 (by decide)).trans hb1)
  have h4_11 : s4.getReg .x11 = BitVec.ofNat 64 baseT := (hreg4 .x11).trans ((hreg3 .x11 (by decide)).trans h2_11)
  have h4_16 : s4.getReg .x16 = 1#64 := (hreg4 .x16).trans ((hreg3 .x16 (by decide)).trans h2_16)
  have h4mem : ∀ a : Word, s4.getMem a =
      if a = BitVec.ofNat 64 (baseT + 24) then uFlag
      else if a = BitVec.ofNat 64 (baseT + 16) then few
      else if a = BitVec.ofNat 64 (baseT + 8) then Rval
      else if a = BitVec.ofNat 64 baseT then tip0
      else s.getMem a := by
    intro a; rw [hmem4, hs3, SymState.toState_getMem]
    have ha : ∀ k : Nat, BitVec.ofNat 64 baseT + BitVec.ofNat 64 k = BitVec.ofNat 64 (baseT + k) :=
      fun k => bv_ofNat_add _ _
    simp only [symP1Hdr.res, memEval, Addr.eval, E.eval, BinOp.eval, h2_11, hb0, hb1, h2_5,
      BitVec.add_zero, ha, h2m, h1m]; rfl
  -- Part 2 setup: blkTag0 (0..1) + optional blkTag1 (2..2) + blkRowInit (3..8)
  have hstT0 := symRun_reloc symTag0 indepTag0 (CodeAt.sub hc2 0 2 (by decide)) s4
    (by change (0x3d60#64 : Word) = _; decide) (by simp [Result.obligs, symTag0.res, Oblig.all])
  set s5 := symTag0.res.st.toState s4 (symTag0.res.pc.eval s4 + ((0x3d60#64 + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs5
  have hreg5 : RegsPreserved [.x18] s4 s5 := SymState.regsPreserved presTag0 s4 _
  have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil memNilTag0 s4 _
  let tagBase : Word := if few = 0#64 then (BitVec.ofNat 64 t <<< 12) + 0x200#64 else 0x600#64
  have h5_18 : s5.getReg .x18 = (BitVec.ofNat 64 t <<< 12) + 0x200#64 := by
    rw [hs5, SymState.toState_getReg]; simp only [symTag0.res, RegFile.get, E.eval, BinOp.eval, h4_18]
  have h5pc : s5.pc = if few = 0#64 then 0x3d60#64 + 12#64 else 0x3d60#64 + 8#64 := by
    rw [hs5, SymState.toState_pc]; simp only [symTag0.res, E.eval, CmpOp.eval, h4_14]
    by_cases hf : few = 0#64
    · simp only [hf, beq_self_eq_true, ↓reduceIte]; bv_omega
    · have hne : (few == 0#64) = false := beq_false_of_ne hf
      simp only [hne, Bool.false_eq_true, ↓reduceIte, if_neg hf]; bv_omega
  have hTag : ∃ kT s6, kT ≤ 1 ∧ Steps image s5 kT kT s6 ∧ s6.pc = 0x3d60#64 + 12#64 ∧
      s6.getReg .x18 = tagBase ∧ (∀ a, s6.getMem a = s5.getMem a) ∧ RegsPreserved [.x18] s5 s6 := by
    by_cases hf : few = 0#64
    · exact ⟨0, s5, by decide, Steps.refl _, by rw [h5pc, if_pos hf], by rw [h5_18]; simp [tagBase, hf],
        fun _ => rfl, fun _ _ => rfl⟩
    · have hstT1 := symRun_reloc symTag1 indepTag1 (CodeAt.sub hc2 2 1 (by decide)) s5
        (by rw [h5pc, if_neg hf]) (by simp [Result.obligs, symTag1.res, Oblig.all])
      set s6 := symTag1.res.st.toState s5 (symTag1.res.pc.eval s5 + ((0x3d60#64 + BitVec.ofNat 64 (4 * 2)) - 0x1000#64)) with hs6
      refine ⟨1, s6, by decide, Steps.of_eq hstT1 (by simp [symTag1.res]) (by simp [symTag1.res]),
        by rw [hs6, SymState.toState_pc]; simp only [symTag1.res, E.eval]; bv_omega,
        by rw [hs6, SymState.toState_getReg]; simp [symTag1.res, RegFile.get, E.eval, tagBase, hf],
        SymState.memEq_of_nil memNilTag1 s5 _, SymState.regsPreserved presTag1 s5 _⟩
  obtain ⟨kT, s6, hkT, hstT1, h6pc, h6_18, h6mem, h6reg⟩ := hTag
  -- blkRowInit (3..8)
  have h6_12 : s6.getReg .x12 = BitVec.ofNat 64 R := (h6reg .x12 (by decide)).trans ((hreg5 .x12 (by decide)).trans h4_12)
  have h6_14 : s6.getReg .x14 = few := (h6reg .x14 (by decide)).trans ((hreg5 .x14 (by decide)).trans h4_14)
  have h6_11 : s6.getReg .x11 = BitVec.ofNat 64 baseT := (h6reg .x11 (by decide)).trans ((hreg5 .x11 (by decide)).trans h4_11)
  have hstRI := symRun_reloc symRowInit indepRowInit (CodeAt.sub hc2 3 6 (by decide)) s6
    (by rw [h6pc]) (by simp [Result.obligs, symRowInit.res, Oblig.all])
  set s7 := symRowInit.res.st.toState s6 (symRowInit.res.pc.eval s6 + ((0x3d60#64 + BitVec.ofNat 64 (4 * 3)) - 0x1000#64)) with hs7
  have hreg7 : RegsPreserved [.x8, .x9, .x13, .x15, .x19, .x20] s6 s7 := SymState.regsPreserved presRowInit s6 _
  have hmem7 : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil memNilRowInit s6 _
  let s3Val : Word := BitVec.ofNat 64 R - few
  let st0 : RowSt := ⟨off + 2, 0x190000#64, 0x56e000#64, 0x20000#64⟩
  have hp7 : ParamsAt s7 := hp.of_memEq fun a ha => by
    rw [hmem7, h6mem, hmem5, h4mem]
    have hne : ∀ k < 4, a ≠ BitVec.ofNat 64 (baseT + 8 * k) := fun k hk he => by
      rw [he, bv_ofNat_toNat_of_lt (by omega)] at ha; omega
    rw [if_neg (hne 3 (by decide)), if_neg (hne 2 (by decide)), if_neg (hne 1 (by decide)),
      if_neg (by simpa using hne 0 (by decide))]
  -- Run all R rows!
  obtain ⟨kR, s8, hkR, hstRows, h8pc, h8_10, h8m, h8no, hreg8⟩ :=
    rows_run hc2 t R ht hR_le Rval few tagBase s3Val R 1 st0 s7 (by decide) (by omega) (by omega) (by omega)
      (by rw [hs7, SymState.toState_pc]; simp only [symRowInit.res, E.eval]; bv_omega)
      ((hreg7 .x10 (by decide)).trans ((h6reg .x10 (by decide)).trans ((hreg5 .x10 (by decide)).trans h4_10)))
      (by rw [hs7, SymState.toState_getReg]; simp only [symRowInit.res, RegFile.get, E.eval, BinOp.eval, h6_11, bv_ofNat_add]; congr 1)
      ((hreg7 .x12 (by decide)).trans h6_12)
      (by rw [hs7, SymState.toState_getReg]; simp [symRowInit.res, RegFile.get, E.eval])
      ((hreg7 .x16 (by decide)).trans ((h6reg .x16 (by decide)).trans ((hreg5 .x16 (by decide)).trans h4_16)))
      ((hreg7 .x7 (by decide)).trans ((h6reg .x7 (by decide)).trans ((hreg5 .x7 (by decide)).trans h4_7)))
      ((hreg7 .x14 (by decide)).trans h6_14)
      ((hreg7 .x18 (by decide)).trans h6_18)
      (by rw [hs7, SymState.toState_getReg]; simp only [symRowInit.res, RegFile.get, E.eval, BinOp.eval, h6_12, h6_14]; rfl)
      (by rw [hs7, SymState.toState_getReg]; simp [symRowInit.res, RegFile.get, E.eval, st0])
      (by rw [hs7, SymState.toState_getReg]; simp [symRowInit.res, RegFile.get, E.eval, st0])
      (by rw [hs7, SymState.toState_getReg]; simp [symRowInit.res, RegFile.get, E.eval, st0])
      hp7
  -- Table end: blkTblEnd (55..58) + optional blkTblBack (59..59)
  have h8_5 : s8.getReg .x5 = BitVec.ofNat 64 t :=
    (hreg8 .x5 (by decide)).trans ((hreg7 .x5 (by decide)).trans ((h6reg .x5 (by decide)).trans ((hreg5 .x5 (by decide)).trans h4_5)))
  have h8_11 : s8.getReg .x11 = BitVec.ofNat 64 baseT :=
    (hreg8 .x11 (by decide)).trans ((hreg7 .x11 (by decide)).trans h6_11)
  have h8_16 : s8.getReg .x16 = 1#64 :=
    (hreg8 .x16 (by decide)).trans ((hreg7 .x16 (by decide)).trans ((h6reg .x16 (by decide)).trans ((hreg5 .x16 (by decide)).trans h4_16)))
  have hstTE := symRun_reloc symTblEnd indepTblEnd (CodeAt.sub hc2 55 4 (by decide)) s8
    (by rw [h8pc]) (by simp [Result.obligs, symTblEnd.res, Oblig.all])
  set s9 := symTblEnd.res.st.toState s8 (symTblEnd.res.pc.eval s8 + ((0x3d60#64 + BitVec.ofNat 64 (4 * 55)) - 0x1000#64)) with hs9
  have hreg9 : RegsPreserved [.x5, .x11, .x28] s8 s9 := SymState.regsPreserved presTblEnd s8 _
  have hmem9 : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil memNilTblEnd s8 _
  have h9_5 : s9.getReg .x5 = BitVec.ofNat 64 (t + 1) := by
    rw [hs9, SymState.toState_getReg]; simp only [symTblEnd.res, RegFile.get, E.eval, BinOp.eval, h8_5, bv_ofNat_add]
  have h9_11 : s9.getReg .x11 = BitVec.ofNat 64 (0xffe8f0 + 640 * (t + 1)) := by
    rw [hs9, SymState.toState_getReg]; simp only [symTblEnd.res, RegFile.get, E.eval, BinOp.eval, h8_11, bv_ofNat_add]; congr 1
  have h9_10 : s9.getReg .x10 = BitVec.ofNat 64 (0xfffd80 + msTblOff (t + 1)) := by
    rw [hreg9 .x10 (by decide), h8_10]
    have hgen : (msRowsLoop R Rval few tagBase s3Val R 1 st0).1.off = msTblOff (t + 1) := by
      have := hoff_next
      unfold msTblGen at this
      simp only [hR_eq] at this
      exact this
    rw [hgen]
  have h9_16 : s9.getReg .x16 = 1#64 := (hreg9 .x16 (by decide)).trans h8_16
  have h9_3 : s9.getReg .x3 = s.getReg .x3 :=
    (hreg9 .x3 (by decide)).trans ((hreg8 .x3 (by decide)).trans ((hreg7 .x3 (by decide)).trans
      ((h6reg .x3 (by decide)).trans ((hreg5 .x3 (by decide)).trans ((hreg4 .x3).trans
        ((hreg3 .x3 (by decide)).trans ((h2r .x3 (by decide)).trans (h1r .x3 (by decide)))))))))
  have h9_4 : s9.getReg .x4 = s.getReg .x4 :=
    (hreg9 .x4 (by decide)).trans ((hreg8 .x4 (by decide)).trans ((hreg7 .x4 (by decide)).trans
      ((h6reg .x4 (by decide)).trans ((hreg5 .x4 (by decide)).trans ((hreg4 .x4).trans
        ((hreg3 .x4 (by decide)).trans ((h2r .x4 (by decide)).trans (h1r .x4 (by decide)))))))))
  have h9pc : s9.pc = if t + 1 < 7 then 0x3e4c#64 else 0x3d60#64 + 240#64 := by
    rw [hs9, SymState.toState_pc]
    simp only [symTblEnd.res, E.eval, CmpOp.eval, BinOp.eval, h8_5, bv_ofNat_add]
    have huge : (!BitVec.ult (BitVec.ofNat 64 (t + 1)) 7#64) = decide (¬ t + 1 < 7) := by
      unfold BitVec.ult; rw [bv_ofNat_toNat_of_lt (by omega)]
      by_cases hc : t + 1 < 7 <;> simp [hc]
    by_cases hc : t + 1 < 7
    · simp only [huge, hc, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
    · simp only [huge, hc, not_false_eq_true, decide_true, ↓reduceIte]; bv_omega
  -- Memory proof on s9 (shared before optional jump back)
  have h9words : ∀ i < 80, s9.getMem (BitVec.ofNat 64 (baseT + 8 * i)) = msWords.getD (80 * t + i) 0#64 := by
    intro i hi
    rw [← msTbl_word t i ht hi, hmem9, ← hoffDef]
    have hgen := msTblGen_getD t off i (by omega) hi
    dsimp only at hgen
    simp only [hR_eq] at hgen
    rw [hgen]; clear hgen
    by_cases hi8 : i < 8
    · rw [if_pos hi8, hdr8_getD]
      have hlo : (BitVec.ofNat 64 (baseT + 8 * i)).toNat < baseT + 64 * 1 := by
        rw [bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [h8no _ (.inl hlo), hmem7, h6mem, hmem5, h4mem]
      by_cases h3 : i = 3
      · subst h3
        rw [if_pos (by congr 1), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
      · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]
        by_cases h2 : i = 2
        · subst h2
          rw [if_pos (by congr 1), if_neg (by decide), if_neg (by decide), if_pos rfl]
        · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]
          by_cases h1 : i = 1
          · subst h1
            rw [if_pos (by congr 1), if_neg (by decide), if_pos rfl]
          · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]
            by_cases h0 : i = 0
            · subst h0
              rw [if_pos (by congr 1), if_pos rfl]
            · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega)),
                hz _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
                if_neg h0, if_neg h1, if_neg h2, if_neg h3]
    · rw [if_neg hi8]
      by_cases hiR : i < 8 + 8 * R
      · rw [if_pos hiR]
        have hidx : baseT + 8 * i = baseT + 64 * 1 + 8 * (i - 8) := by omega
        rw [hidx, h8m (i - 8) (by omega)]
      · rw [if_neg hiR]
        have hhi : baseT + 64 * (1 + R) ≤ (BitVec.ofNat 64 (baseT + 8 * i)).toNat := by
          rw [bv_ofNat_toNat_of_lt (by omega)]; omega
        rw [h8no _ (.inr hhi), hmem7, h6mem, hmem5, h4mem,
          if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega)),
          if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega)),
          hz _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
  have h9out : ∀ a : Word, a.toNat < baseT ∨ 0xffe8f0 + 640 * (t + 1) ≤ a.toNat → s9.getMem a = s.getMem a := by
    intro a ha
    rw [hmem9, h8no a (by omega), hmem7, h6mem, hmem5, h4mem]
    have hne : ∀ k < 4, a ≠ BitVec.ofNat 64 (baseT + 8 * k) := fun k hk he => by
      rw [he, bv_ofNat_toNat_of_lt (by omega)] at ha; omega
    rw [if_neg (hne 3 (by decide)), if_neg (hne 2 (by decide)), if_neg (hne 1 (by decide)),
      if_neg (by simpa using hne 0 (by decide))]
  have hstBase : Steps image s (1 + 1 + 13 + 1 + 2 + kT + 6 + kR + 4) (1 + 1 + 13 + 1 + 2 + kT + 6 + kR + 4) s9 :=
    Steps.of_eq ((((((((hst1.trans hst2).trans hstHdr).trans hstJ).trans hstT0).trans hstT1).trans hstRI).trans hstRows).trans hstTE)
      (by simp [symP1Hdr.res, symP1Jump.res, symTag0.res, symRowInit.res, symTblEnd.res])
      (by simp [symP1Hdr.res, symP1Jump.res, symTag0.res, symRowInit.res, symTblEnd.res])
  by_cases hlt : t + 1 < 7
  · have hstB := symRun_sound symTblBack (CodeAt.sub hc2 59 1 (by decide)) s9
      (by rw [h9pc, if_pos hlt]) trivial
    set u := symTblBack.res.toState s9
    refine ⟨1 + 1 + 13 + 1 + 2 + kT + 6 + kR + 4 + 1, u, by omega,
      Steps.of_eq (hstBase.trans hstB) (by simp [symTblBack.res]) (by simp [symTblBack.res]),
      by rw [if_pos hlt]; rfl, h9_5, h9_10, h9_11, h9_16, h9_3, h9_4, h9words, h9out⟩
  · refine ⟨1 + 1 + 13 + 1 + 2 + kT + 6 + kR + 4, s9, by omega, hstBase,
      by rw [h9pc, if_neg hlt, if_neg hlt], h9_5, h9_10, h9_11, h9_16, h9_3, h9_4, h9words, h9out⟩

/-! ### Full 7-table loop -/

private theorem tbls_loop {image : Image}
    (hc1 : CodeAt image 0x1ed0#64 CODE_ms_p1) (hc2 : CodeAt image 0x3d60#64 CODE_ms_p2) :
    ∀ n t (s : MachineState), t + n = 6 →
      s.pc = 0x1ed0#64 + 20#64 →
      s.getReg .x5 = BitVec.ofNat 64 t →
      s.getReg .x10 = BitVec.ofNat 64 (0xfffd80 + msTblOff t) →
      s.getReg .x11 = BitVec.ofNat 64 (0xffe8f0 + 640 * t) →
      s.getReg .x16 = 1#64 →
      (∀ k < 80 * t, s.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * k)) = msWords.getD k 0#64) →
      (∀ a : Word, 0xffe8f0 + 640 * t ≤ a.toNat → a.toNat < 0xfffa70 → s.getMem a = 0#64) →
      ParamsAt s →
      ∃ k u, k ≤ 450 * (n + 1) ∧ Steps image s k k u ∧
        u.pc = 0x3d60#64 + 240#64 ∧
        u.getReg .x10 = BitVec.ofNat 64 (0xfffd80 + 137) ∧
        u.getReg .x11 = BitVec.ofNat 64 0xfffa70 ∧
        u.getReg .x3 = s.getReg .x3 ∧ u.getReg .x4 = s.getReg .x4 ∧
        (∀ k < 560, u.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * k)) = msWords.getD k 0#64) ∧
        (∀ a : Word, a.toNat < 0xffe8f0 + 640 * t ∨ 0xfffa70 ≤ a.toNat → u.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro t s htn hpc h5 h10 h11 h16 hprev hz hp
    obtain rfl : t = 6 := by omega
    obtain ⟨k, u, hk, hst, hupc, _, hu10, hu11, _, hu3, hu4, hum, huno⟩ :=
      tbl_run hc1 hc2 6 (by decide) s hpc h5 h10 h11 h16 (fun a h1 h2 => hz a h1 (by omega)) hp
    refine ⟨k, u, by omega, hst, by rw [hupc]; rfl, hu10, hu11, hu3, hu4, ?_, huno⟩
    intro i hi
    by_cases h480 : i < 480
    · rw [huno _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
      exact hprev i h480
    · rw [show 0xffe8f0 + 8 * i = 0xffe8f0 + 640 * 6 + 8 * (i - 480) by omega,
        hum (i - 480) (by omega), show 80 * 6 + (i - 480) = i by omega]
  | succ n ih =>
    intro t s htn hpc h5 h10 h11 h16 hprev hz hp
    obtain ⟨k1, u1, hk1, hst1, hu1pc, hu1_5, hu1_10, hu1_11, hu1_16, hu1_3, hu1_4, hu1m, hu1no⟩ :=
      tbl_run hc1 hc2 t (by omega) s hpc h5 h10 h11 h16 (fun a h1 h2 => hz a h1 (by omega)) hp
    have hu1pc' : u1.pc = 0x1ed0#64 + 20#64 := by rw [hu1pc, if_pos (by omega)]
    obtain ⟨k2, u2, hk2, hst2, hu2pc, hu2_10, hu2_11, hu2_3, hu2_4, hu2m, hu2no⟩ :=
      ih (t + 1) u1 (by omega) hu1pc' hu1_5 hu1_10 hu1_11 hu1_16
        (fun i hi => by
          by_cases hlt : i < 80 * t
          · rw [hu1no _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
            exact hprev i hlt
          · rw [show 0xffe8f0 + 8 * i = 0xffe8f0 + 640 * t + 8 * (i - 80 * t) by omega,
              hu1m (i - 80 * t) (by omega), show 80 * t + (i - 80 * t) = i by omega])
        (fun a h1 h2 => by rw [hu1no a (.inr h1)]; exact hz a (by omega) h2)
        (hp.of_memEq fun a ha => hu1no a (.inr (by omega)))
    refine ⟨k1 + k2, u2, by omega, hst1.trans hst2, hu2pc, hu2_10, hu2_11, hu2_3.trans hu1_3, hu2_4.trans hu1_4, hu2m, ?_⟩
    intro a ha
    rw [hu2no a (by omega), hu1no a (by omega)]

/-- Complete `ms_gen` theorem: from entry `0x1ed0` with `sp = 0xfffd80` to `0x3e50` (`0x3d60 + 240`),
writing all 560 `msWords` at `0xffe8f0 .. 0xfffa70` and leaving `a0 = 0xfffe09`, `a1 = 0xfffa70`. -/
theorem ms_gen_run {image : Image}
    (hc1 : CodeAt image 0x1ed0#64 CODE_ms_p1) (hc2 : CodeAt image 0x3d60#64 CODE_ms_p2)
    (s : MachineState) (hpc : s.pc = 0x1ed0#64) (hsp : s.getReg .x2 = 0xfffd80#64)
    (hz : ∀ a : Word, 0xffe8f0 ≤ a.toNat → a.toNat < 0xfffa70 → s.getMem a = 0#64)
    (hp : ParamsAt s) :
    ∃ k t, k ≤ 3200 ∧ Steps image s k k t ∧
      t.pc = 0x3d60#64 + 240#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (0xfffd80 + 137) ∧
      t.getReg .x11 = BitVec.ofNat 64 0xfffa70 ∧
      t.getReg .x3 = s.getReg .x3 ∧ t.getReg .x4 = s.getReg .x4 ∧
      (∀ i < 560, t.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * i)) = msWords.getD i 0#64) ∧
      (∀ a : Word, a.toNat < 0xffe8f0 ∨ 0xfffa70 ≤ a.toNat → t.getMem a = s.getMem a) := by
  have hst0 := symRun_reloc symP1Init indepP1Init (CodeAt.sub hc1 0 5 (by decide)) s
    (by rw [hpc]; decide) (by simp [Result.obligs, symP1Init.res, Oblig.all])
  set s1 := symP1Init.res.st.toState s (symP1Init.res.pc.eval s + ((0x1ed0#64 + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs1
  have hreg0 : RegsPreserved [.x5, .x10, .x11, .x16] s s1 := SymState.regsPreserved presP1Init s _
  have hmem0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil memNilP1Init s _
  obtain ⟨kL, t, hkL, hstL, htpc, ht10, ht11, ht3, ht4, htm, htno⟩ :=
    tbls_loop hc1 hc2 6 0 s1 rfl
      (by rw [hs1, SymState.toState_pc]; simp only [symP1Init.res, E.eval]; bv_omega)
      (by rw [hs1, SymState.toState_getReg]; simp [symP1Init.res, RegFile.get, E.eval])
      (by rw [hs1, SymState.toState_getReg]; simp only [symP1Init.res, RegFile.get, E.eval, hsp]; rfl)
      (by rw [hs1, SymState.toState_getReg]; simp only [symP1Init.res, RegFile.get, E.eval, BinOp.eval])
      (by rw [hs1, SymState.toState_getReg]; simp [symP1Init.res, RegFile.get, E.eval])
      (fun k hk => absurd hk (Nat.not_lt_zero k))
      (fun a h1 h2 => (hmem0 a).trans (hz a (by omega) h2))
      (hp.of_memEq fun a _ => hmem0 a)
  refine ⟨5 + kL, t, by omega,
    Steps.of_eq (hst0.trans hstL) (by simp [symP1Init.res]) (by simp [symP1Init.res]),
    htpc, ht10, ht11, ht3.trans (hreg0 .x3 (by decide)), ht4.trans (hreg0 .x4 (by decide)), htm, fun a ha => (htno a (by omega)).trans (hmem0 a)⟩

end ShrincsGolfCandidate.S2769.Machine.MsGen

import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.RodecV
import ShrincsGolfCandidate.Match.Machine.TailLZ

/-!
# The 3-stage table decoder of the sign image

1. **Stage 1 (`CODE_rodec_sg` at `0x3044` + `CODE_sg_rodec_b` at `0x3194`)**:
   Generates all 7 search tables (`msWords`, 560 words) into `[0xffe8f0, 0xfffa70)` directly from the
   165-byte `msParams` header at `SG_DB = 0xfffda0`, leaving `t1 = 0xfffa70`, `s11 = 0xffe8f0`, and `sp = 0xfffe45`.
2. **Stage 2 (`CODE_sg_rodec_ro` at `0x1ebc`)**:
   3-word setup + the shared 17-word bal7hazar loop `RodecV.CODE_rodec_loop` expanding `roWords[0..159]`
   from `0xfffe45` into `[0xfffa70, 0xffff70)` (`3116` steps), then jumping to `0x31d8`.
3. **Stage 3 (`CODE_tail_lz` at `0x31d8` + `CODE_sg_rodec_ep` at `0x321c`)**:
   Shared 17-word LZ77 tail decoder `TailLZ.run` expanding `roWords[160..177]` from `0xffffce` into
   `[0xffff70, 0x1000000)` (`972` steps), leaving `a5 = 0x1000000`, followed by `addi sp, s11, 0; j 0x1004`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.RodecS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### Data facts & pure `msWords` generator -/

theorem data_length : sgData.length = 600 := by decide +kernel

/-- All 600 bytes of `sgData = msParams ++ vfData` sit at `SG_DB = 0xfffda0`. -/
def LebAt (s : MachineState) : Prop :=
  ∀ i < 600, s.getByte (BitVec.ofNat 64 (0xfffda0 + i)) = sgData.getD i 0#8

theorem LebAt.of_getMem_eq {s t : MachineState} (h : LebAt s)
    (heq : ∀ a : Word, 0xfffda0 ≤ a.toNat → t.getMem a = s.getMem a) : LebAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem LebAt.of_writeBytesAsWords (s : MachineState) :
    LebAt (s.writeBytesAsWords 0xfffda0#64 sgData) := by
  intro i hi
  have hlen := data_length
  have h := getByte_writeBytesAsWords_eq s 0xfffda0#64 sgData (by decide) (by rw [hlen]; decide) i (by omega)
  rw [show (0xfffda0#64 : Word) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfffda0 + i) from bv_ofNat_add _ _] at h
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem LebAt.writeBytesAsWords_below {s : MachineState} (h : LebAt s)
    (base : Word) (bs : List (BitVec 8)) (hb : base.toNat + bs.length ≤ 0xfffda0) :
    LebAt (s.writeBytesAsWords base bs) := by
  refine h.of_getMem_eq fun a ha => getMem_writeBytesAsWords_ne s base bs a fun k hk heq => ?_
  have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)] at h1; omega

theorem LebAt.setReg {s : MachineState} (h : LebAt s) (r : Reg) (v : Word) : LebAt (s.setReg r v) :=
  h.of_getMem_eq fun _ _ => MachineState.getMem_setReg

/-- Number of active rows `H` for each of the 7 trees. -/
def treeHs : List Nat := [8, 9, 8, 8, 4, 5, 6]
/-- Byte offset in `msParams` where tree `t`'s 3-byte header starts (`treeOff 7 = 165`). -/
def treeOffs : List Nat := [0, 27, 57, 84, 111, 126, 144, 165]

def treeH (t : Nat) : Nat := treeHs.getD t 0
def treeOff (t : Nat) : Nat := treeOffs.getD t 0

/-- Pure RV64IM-exact computation of row `r` (`1 ≤ r ≤ H`) of tree `t` from `msParams` at `off`. -/
def genRow (t H r : Nat) (cur0 cur7 : Word) (off : Nat) : List Word × Word × Word :=
  let c5 : Word := (msParams.getD off 0#8).zeroExtend 64
  let c2 : Word := ((msParams.getD (off + 1) 0#8).zeroExtend 64 <<< 8) ||| (msParams.getD (off + 2) 0#8).zeroExtend 64
  let isFts : Word := BitVec.ofNat 64 t >>> 2
  let rw : Word := BitVec.ofNat 64 r
  let hw : Word := BitVec.ofNat 64 H
  let c1_48 : Word := c2 * 48#64
  let c1 : Word := if r = H then c1_48 >>> 1 else c1_48
  let sh : Word := c1 <<< (rw.toNat % 64)
  let c0 : Word := cur0 - sh
  let cur0' : Word := cur0 + sh
  let c3 : Word := (1#64 <<< ((c5 + 0xfffffffffffffffd#64).toNat % 64)) + 0xffffffffffffffff#64
  let d : Word := 1#64 <<< ((c5 + rw).toNat % 64)
  let c4 : Word := cur7 - d
  let c7 : Word := if r = 1 then c4 else cur7
  let cur7' : Word := cur7 + (if r = 1 then d else d <<< 1)
  let c6 : Word :=
    if isFts ≠ 0#64 ∧ r = H then 0x500#64
    else
      let base := ((((hw - rw) - isFts) <<< 28) + (isFts <<< 10)) + 0x200#64
      let withT := if isFts = 0#64 then base + (BitVec.ofNat 64 t <<< 12) else base
      withT - (0x10000#64 <<< (rw.toNat % 64))
  ([c0, c1, c2, c3, c4, c5, c6, c7], cur0', cur7')

/-- Accumulate `(cur0, cur7)` across rows `1 .. k` of tree `t`. -/
def rowState (t : Nat) : Nat → Word × Word
  | 0 => (0x190000#64, 0x56e000#64)
  | k + 1 =>
    let (c0, c7) := rowState t k
    let (_, c0', c7') := genRow t (treeH t) (k + 1) c0 c7 (treeOff t + 3 * (k + 1))
    (c0', c7')

/-- The 8 words generated for row `r` (`1 ≤ r ≤ treeH t`) of tree `t`. -/
def rowWords (t r : Nat) : List Word :=
  let (c0, c7) := rowState t (r - 1)
  (genRow t (treeH t) r c0 c7 (treeOff t + 3 * r)).1

/-- The 4 non-zero header words generated for tree `t`. -/
def hdrWords (t : Nat) : List Word :=
  let off := treeOff t
  let tip0 : Word := (msParams.getD (off + 1) 0#8).zeroExtend 64 <<< 4
  let R : Word := (msParams.getD (off + 2) 0#8).zeroExtend 64
  let isFts : Word := BitVec.ofNat 64 t >>> 2
  let hasOff : Word := if BitVec.slt (BitVec.ofNat 64 t) 3#64 then 1#64 else 0#64
  [tip0, R, isFts, hasOff]

theorem treeParam_ok : ∀ t < 7,
    1 ≤ treeH t ∧ treeH t ≤ 9 ∧
    treeOff (t + 1) = treeOff t + 3 + 3 * treeH t ∧
    treeOff (t + 1) ≤ 165 ∧
    (msParams.getD (treeOff t) 0#8).zeroExtend 64 = BitVec.ofNat 64 (treeH t) := by decide +kernel

theorem treeOff_7 : treeOff 7 = 165 := by decide

theorem slt_small : ∀ a < 16, ∀ b < 16,
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by decide

theorem hdrWords_eq : ∀ t < 7, ∀ j < 4,
    (hdrWords t).getD j 0 = msWords.getD (80 * t + j) 0 := by decide +kernel

theorem hdrZero_eq : ∀ t < 7, ∀ j < 4,
    msWords.getD (80 * t + 4 + j) 0 = 0#64 := by decide +kernel

theorem rowWords_eq : ∀ t < 7, ∀ r < 9, ∀ j < 8,
    (if r < treeH t then (rowWords t (r + 1)).getD j 0 else 0#64) =
      msWords.getD (80 * t + 8 * (r + 1) + j) 0 := by decide +kernel

private theorem sgData_ms {i : Nat} (hi : i < 165) : sgData.getD i 0#8 = msParams.getD i 0#8 := by
  have hlen : msParams.length = 165 := by decide +kernel
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, sgData, List.getElem?_append_left (by rw [hlen]; exact hi)]

private theorem sgData_vf {i : Nat} (hi : i < 435) : sgData.getD (165 + i) 0#8 = vfData.getD i 0#8 := by
  have hlen : msParams.length = 165 := by decide +kernel
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, sgData,
    List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left]

/-! ### `lbu` helper & symbolic blocks at fixed PCs -/

private theorem lbu_step {s : MachineState} {rd rs1 : Reg} {off : BitVec 12} {A : Nat}
    (hrd : rd ≠ .x0)
    (hf : fetch signImage s = some (.base (.LBU rd rs1 off)))
    (hA : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 A)
    (hlt : A + 1 ≤ 0x1000000) :
    ∃ t, Steps signImage s 1 1 t ∧ t.pc = s.pc + 4#64 ∧
      t.getReg rd = (s.getByte (BitVec.ofNat 64 A)).zeroExtend 64 ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true := by
    rw [hA]; apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have hst := TailLZ.Steps.of_lbu hf hv
  refine ⟨_, hst, rfl, ?_, fun r hr => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd, hA]
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  · rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

private def saBlk (i n : Nat) : List (BitVec 32) := (CODE_rodec_sg.drop i).take n
private def sbBlk (i n : Nat) : List (BitVec 32) := (CODE_sg_rodec_b.drop i).take n
private def scBlk (i n : Nat) : List (BitVec 32) := (CODE_sg_rodec_ro.drop i).take n

private theorem codeAt_sa (i n : Nat) (h : i + n ≤ 60) :
    CodeAt signImage (SG_PC_rodec + BitVec.ofNat 64 (4 * i)) (saBlk i n) :=
  CodeAt.sub codeAt_SG_rodec i n h

private theorem codeAt_sb (i n : Nat) (h : i + n ≤ 17) :
    CodeAt signImage (SG_PC_rodec_b + BitVec.ofNat 64 (4 * i)) (sbBlk i n) :=
  CodeAt.sub codeAt_SG_rodec_b i n h

private theorem codeAt_sc (i n : Nat) (h : i + n ≤ 21) :
    CodeAt signImage (SG_PC_rodec_ro + BitVec.ofNat 64 (4 * i)) (scBlk i n) :=
  CodeAt.sub codeAt_SG_rodec_ro i n h

shrincs_block symInit    := symRun {} (saBlk 0 5)   0x3044#64 6
shrincs_block symHdr     := symRun {} (saBlk 8 12)  0x3064#64 13
shrincs_block symR1      := symRun {} (saBlk 23 6)  0x30a0#64 7
shrincs_block symLast    := symRun {} (saBlk 29 1)  0x30b8#64 2
shrincs_block symR2      := symRun {} (saBlk 30 11) 0x30bc#64 12
shrincs_block symReq1    := symRun {} (saBlk 41 2)  0x30e8#64 3
shrincs_block symRgt1    := symRun {} (saBlk 43 1)  0x30f0#64 2
shrincs_block symR3      := symRun {} (saBlk 44 3)  0x30f4#64 4
shrincs_block symFtsChk  := symRun {} (saBlk 47 1)  0x3100#64 2
shrincs_block symFtsLast := symRun {} (saBlk 48 2)  0x3104#64 3
shrincs_block symC6Com   := symRun {} (saBlk 50 6)  0x310c#64 7
shrincs_block symC6T     := symRun {} (saBlk 56 2)  0x3124#64 3
shrincs_block symC6Sub1  := symRun {} (saBlk 58 2)  0x312c#64 3
shrincs_block symC6Sub2  := symRun {} (sbBlk 0 1)   0x3194#64 2
shrincs_block symStore   := symRun {} (sbBlk 1 11)  0x3198#64 12
shrincs_block symNextTr  := symRun {} (sbBlk 12 4)  0x31c4#64 5
shrincs_block symToRo    := symRun {} (sbBlk 16 1)  0x31d4#64 2
shrincs_block symScPre   := symRun {} (scBlk 0 3)   0x1ebc#64 4
shrincs_block symScJmp   := symRun {} (scBlk 20 1)  0x1f0c#64 2
shrincs_block symEp      := symRun {} CODE_sg_rodec_ep SG_PC_rodec_ep 4

private theorem ofNat_ne {a b : Nat} (h : a ≠ b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro h'
  have h2 := congrArg BitVec.toNat h'
  rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at h2
  exact h h2

private theorem eq_ofNat_add_iff {base a b : Nat} (ha : base + a < 2 ^ 64) (hb : base + b < 2 ^ 64) :
    (BitVec.ofNat 64 (base + a) = BitVec.ofNat 64 (base + b)) ↔ a = b := by
  constructor
  · intro h; have h2 := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at h2; omega
  · intro h; subst h; rfl

private theorem eq_ofNat_add_zero_iff {base a : Nat} (ha : base + a < 2 ^ 64) :
    (BitVec.ofNat 64 (base + a) = BitVec.ofNat 64 base) ↔ a = 0 := by
  simpa using eq_ofNat_add_iff (base := base) (a := a) (b := 0) ha (by omega)

private theorem addr_accessValid (A : Nat) (hlt : A + 8 ≤ 0x1000000) (h8 : A % 8 = 0) :
    accessValid (BitVec.ofNat 64 A) 8 = true := by
  apply accessValid_of_nat
  · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
  · rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8

private theorem row_step (t r : Nat) (ht : t < 7) (hr1 : 1 ≤ r) (hrH : r ≤ treeH t)
    (s : MachineState) (hpc : s.pc = 0x3094#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffda0 + treeOff t + 3 * r))
    (ht1 : s.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 640 * t))
    (ht2 : s.getReg .x7 = BitVec.ofNat 64 (0xffe8f0 + 640 * t + 64 * r))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 t)
    (ha6 : s.getReg .x16 = 0x10000#64)
    (ha7 : s.getReg .x17 = 1#64)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 (treeH t))
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 t >>> 2)
    (hs7 : s.getReg .x23 = (rowState t (r - 1)).1)
    (hs8 : s.getReg .x24 = (rowState t (r - 1)).2)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 r)
    (hs11 : s.getReg .x27 = 0xffe8f0#64)
    (hdata : LebAt s) :
    ∃ u k cyc, k ≤ 65 ∧ cyc ≤ 70 ∧ Steps signImage s k cyc u ∧
      u.pc = (if r < treeH t then 0x3094#64 else 0x31c4#64) ∧
      u.getReg .x2 = BitVec.ofNat 64 (0xfffda0 + treeOff t + 3 * (r + 1)) ∧
      u.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 640 * t) ∧
      u.getReg .x7 = BitVec.ofNat 64 (0xffe8f0 + 640 * t + 64 * (r + 1)) ∧
      u.getReg .x8 = BitVec.ofNat 64 t ∧
      u.getReg .x16 = 0x10000#64 ∧
      u.getReg .x17 = 1#64 ∧
      u.getReg .x20 = BitVec.ofNat 64 (treeH t) ∧
      u.getReg .x21 = BitVec.ofNat 64 t >>> 2 ∧
      u.getReg .x23 = (rowState t r).1 ∧
      u.getReg .x24 = (rowState t r).2 ∧
      u.getReg .x25 = BitVec.ofNat 64 (r + 1) ∧
      u.getReg .x27 = 0xffe8f0#64 ∧
      (∀ j < 8, u.getMem (BitVec.ofNat 64 (0xffe8f0 + 640 * t + 64 * r + 8 * j)) = (rowWords t r).getD j 0) ∧
      (∀ a : Word, a.toNat < 0xffe8f0 + 640 * t + 64 * r ∨ 0xffe8f0 + 640 * t + 64 * (r + 1) ≤ a.toNat →
        u.getMem a = s.getMem a) := by
  have htp := treeParam_ok t ht
  have hoff_le : treeOff t + 3 * r + 3 ≤ 165 := by omega
  set off := treeOff t + 3 * r
  set rowA := 0xffe8f0 + 640 * t + 64 * r
  set cur0 := (rowState t (r - 1)).1
  set cur7 := (rowState t (r - 1)).2
  set c5w : Word := (msParams.getD off 0#8).zeroExtend 64
  set c2hi : Word := (msParams.getD (off + 1) 0#8).zeroExtend 64
  set c2lo : Word := (msParams.getD (off + 2) 0#8).zeroExtend 64
  -- 3 byte loads: `lbu s10, 0(sp); lbu t5, 1(sp); lbu t6, 2(sp)`
  obtain ⟨s1, st1, p1, r1_26, r1_ne, m1⟩ := lbu_step (rd := .x26) (rs1 := .x2) (off := 0#12) (A := 0xfffda0 + off)
    (by decide)
    (by rw [CodeAt.fetch_at codeAt_SG_rodec 20 0x00014d03#32 rfl s (by rw [hpc]; rfl)]; rfl)
    (by rw [hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; congr 1; omega) (by omega)
  have r1_26' : s1.getReg .x26 = c5w := by
    rw [r1_26, hdata off (by omega), sgData_ms (by omega)]
  obtain ⟨s2, st2, p2, r2_30, r2_ne, m2⟩ := lbu_step (rd := .x30) (rs1 := .x2) (off := 1#12) (A := 0xfffda0 + (off + 1))
    (by decide)
    (by rw [CodeAt.fetch_at codeAt_SG_rodec 21 0x00114f03#32 rfl s1 (by rw [p1, hpc]; rfl)]; rfl)
    (by rw [r1_ne .x2 (by decide), hsp, show signExtend12 1#12 = 1#64 from rfl, bv_ofNat_add]; congr 1; omega) (by omega)
  have r2_30' : s2.getReg .x30 = c2hi := by
    rw [r2_30, RodecV.getByte_of_memEq m1, hdata (off + 1) (by omega), sgData_ms (by omega)]
  obtain ⟨s3, st3, p3, r3_31, r3_ne, m3⟩ := lbu_step (rd := .x31) (rs1 := .x2) (off := 2#12) (A := 0xfffda0 + (off + 2))
    (by decide)
    (by rw [CodeAt.fetch_at codeAt_SG_rodec 22 0x00214f83#32 rfl s2 (by rw [p2, p1, hpc]; rfl)]; rfl)
    (by rw [r2_ne .x2 (by decide), r1_ne .x2 (by decide), hsp, show signExtend12 2#12 = 2#64 from rfl, bv_ofNat_add]; congr 1; omega) (by omega)
  have r3_31' : s3.getReg .x31 = c2lo := by
    rw [r3_31, RodecV.getByte_of_memEq m2, RodecV.getByte_of_memEq m1, hdata (off + 2) (by omega), sgData_ms (by omega)]
  have s3_mem : ∀ a, s3.getMem a = s.getMem a := fun a => by rw [m3, m2, m1]
  have s3_reg : ∀ reg, reg ∉ [Reg.x26, .x30, .x31] → s3.getReg reg = s.getReg reg := fun reg hr => by
    rw [r3_ne reg (fun h => hr (by rw [h]; simp)), r2_ne reg (fun h => hr (by rw [h]; simp)),
      r1_ne reg (fun h => hr (by rw [h]; simp))]
  have s3_26 : s3.getReg .x26 = c5w := by rw [r3_ne .x26 (by decide), r2_ne .x26 (by decide), r1_26']
  have s3_30 : s3.getReg .x30 = c2hi := by rw [r3_ne .x30 (by decide), r2_30']
  have p3' : s3.pc = 0x30a0#64 := by rw [p3, p2, p1, hpc]; decide
  -- Block R1 (`0x30a0..0x30b8`)
  have stR1 := symRun_sound symR1 (codeAt_sa 23 6 (by decide)) s3 p3' trivial
  set s4 := symR1.res.toState s3 with hs4_def
  set c2w : Word := (c2hi <<< 8) ||| c2lo
  set c1w : Word := if r = treeH t then (c2w * 48#64) >>> 1 else c2w * 48#64
  have h5_ex : ∃ s5 k5 cyc5, k5 ≤ 10 ∧ cyc5 ≤ 13 ∧ Steps signImage s k5 cyc5 s5 ∧
      s5.pc = 0x30bc#64 ∧
      s5.getReg .x2 = BitVec.ofNat 64 (0xfffda0 + treeOff t + 3 * (r + 1)) ∧
      s5.getReg .x5 = c1w ∧
      s5.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 640 * t) ∧
      s5.getReg .x7 = BitVec.ofNat 64 rowA ∧
      s5.getReg .x8 = BitVec.ofNat 64 t ∧
      s5.getReg .x16 = 0x10000#64 ∧
      s5.getReg .x17 = 1#64 ∧
      s5.getReg .x20 = BitVec.ofNat 64 (treeH t) ∧
      s5.getReg .x21 = BitVec.ofNat 64 t >>> 2 ∧
      s5.getReg .x23 = cur0 ∧
      s5.getReg .x24 = cur7 ∧
      s5.getReg .x25 = BitVec.ofNat 64 r ∧
      s5.getReg .x26 = c5w ∧
      s5.getReg .x27 = 0xffe8f0#64 ∧
      s5.getReg .x30 = c2w ∧
      (∀ a, s5.getMem a = s.getMem a) := by
    have s4_2 : s4.getReg .x2 = BitVec.ofNat 64 (0xfffda0 + treeOff t + 3 * (r + 1)) := by
      rw [hs4_def, Result.toState, SymState.toState_getReg]
      simp only [symR1.res, RegFile.get, E.eval, BinOp.eval, s3_reg .x2 (by decide), hsp, bv_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have s4_30 : s4.getReg .x30 = c2w := by
      rw [hs4_def, Result.toState, SymState.toState_getReg]
      simp only [symR1.res, RegFile.get, E.eval, BinOp.eval, s3_30, r3_31']; rfl
    have s4_5 : s4.getReg .x5 = c2w * 48#64 := by
      rw [hs4_def, Result.toState, SymState.toState_getReg]
      simp only [symR1.res, RegFile.get, E.eval, BinOp.eval, s3_30, r3_31']; rfl
    have s4_pc : s4.pc = if s3.getReg .x25 != s3.getReg .x20 then 0x30bc#64 else 0x30b8#64 := rfl
    rw [s3_reg .x25 (by decide), s3_reg .x20 (by decide), hs9, hs4] at s4_pc
    have hneq_eq : (BitVec.ofNat 64 r != BitVec.ofNat 64 (treeH t)) = decide (r ≠ treeH t) := by
      by_cases hc : r = treeH t
      · subst hc; simp
      · rw [decide_eq_true hc, bne_iff_ne]; exact ofNat_ne hc (by omega) (by omega)
    rw [hneq_eq] at s4_pc
    by_cases hlast : r = treeH t
    · rw [if_neg (by simp [hlast])] at s4_pc
      have stL := symRun_sound symLast (codeAt_sa 29 1 (by decide)) s4 s4_pc trivial
      refine ⟨symLast.res.toState s4, _, _, by simp [symR1.res, symLast.res], by simp [symR1.res, symLast.res],
        (((st1.trans st2).trans st3).trans stR1).trans stL, rfl, s4_2, ?_,
        (s3_reg .x6 (by decide)).trans ht1, (s3_reg .x7 (by decide)).trans ht2, (s3_reg .x8 (by decide)).trans hs0,
        (s3_reg .x16 (by decide)).trans ha6, (s3_reg .x17 (by decide)).trans ha7, (s3_reg .x20 (by decide)).trans hs4,
        (s3_reg .x21 (by decide)).trans hs5, (s3_reg .x23 (by decide)).trans hs7, (s3_reg .x24 (by decide)).trans hs8,
        (s3_reg .x25 (by decide)).trans hs9, s3_26, (s3_reg .x27 (by decide)).trans hs11, s4_30, s3_mem⟩
      rw [Result.toState, SymState.toState_getReg]
      simp only [symLast.res, RegFile.get, E.eval, BinOp.eval, s4_5, c1w, hlast, ↓reduceIte]; rfl
    · rw [if_pos (by simp [hlast])] at s4_pc
      refine ⟨s4, _, _, by simp [symR1.res], by simp [symR1.res],
        ((st1.trans st2).trans st3).trans stR1, s4_pc, s4_2, ?_,
        (s3_reg .x6 (by decide)).trans ht1, (s3_reg .x7 (by decide)).trans ht2, (s3_reg .x8 (by decide)).trans hs0,
        (s3_reg .x16 (by decide)).trans ha6, (s3_reg .x17 (by decide)).trans ha7, (s3_reg .x20 (by decide)).trans hs4,
        (s3_reg .x21 (by decide)).trans hs5, (s3_reg .x23 (by decide)).trans hs7, (s3_reg .x24 (by decide)).trans hs8,
        (s3_reg .x25 (by decide)).trans hs9, s3_26, (s3_reg .x27 (by decide)).trans hs11, s4_30, s3_mem⟩
      rw [s4_5]; simp [c1w, hlast]
  obtain ⟨s5, k5, cyc5, hk5, hc5, st5, p5, r5_2, r5_5, r5_6, r5_7, r5_8, r5_16, r5_17, r5_20, r5_21, r5_23, r5_24, r5_25, r5_26, r5_27, r5_30, m5⟩ := h5_ex
  -- Block R2 (`0x30bc..0x30e8`) + `r == 1` branch -> `s6` at `0x30f4`
  have stR2 := symRun_sound symR2 (codeAt_sa 30 11 (by decide)) s5 p5 trivial
  set s5b := symR2.res.toState s5 with hs5b
  set sh : Word := c1w <<< ((BitVec.ofNat 64 r).toNat % 64)
  set c0w : Word := cur0 - sh
  set cur0' : Word := cur0 + sh
  set c3w : Word := (1#64 <<< ((c5w + 0xfffffffffffffffd#64).toNat % 64)) + 0xffffffffffffffff#64
  set dw : Word := 1#64 <<< ((c5w + BitVec.ofNat 64 r).toNat % 64)
  set c4w : Word := cur7 - dw
  set c7w : Word := if r = 1 then c4w else cur7
  set d_upd : Word := if r = 1 then dw else dw <<< 1
  have h6_ex : ∃ s6 k6 cyc6, k6 ≤ 23 ∧ cyc6 ≤ 26 ∧ Steps signImage s k6 cyc6 s6 ∧
      s6.pc = 0x30f4#64 ∧
      s6.getReg .x2 = BitVec.ofNat 64 (0xfffda0 + treeOff t + 3 * (r + 1)) ∧
      s6.getReg .x5 = c1w ∧ s6.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 640 * t) ∧
      s6.getReg .x7 = BitVec.ofNat 64 rowA ∧ s6.getReg .x8 = BitVec.ofNat 64 t ∧
      s6.getReg .x10 = c0w ∧ s6.getReg .x11 = c3w ∧ s6.getReg .x12 = c4w ∧ s6.getReg .x13 = c7w ∧
      s6.getReg .x16 = 0x10000#64 ∧ s6.getReg .x17 = 1#64 ∧
      s6.getReg .x20 = BitVec.ofNat 64 (treeH t) ∧ s6.getReg .x21 = BitVec.ofNat 64 t >>> 2 ∧
      s6.getReg .x23 = cur0' ∧ s6.getReg .x24 = cur7 ∧ s6.getReg .x25 = BitVec.ofNat 64 r ∧
      s6.getReg .x26 = c5w ∧ s6.getReg .x27 = 0xffe8f0#64 ∧ s6.getReg .x30 = c2w ∧
      s6.getReg .x31 = d_upd ∧ (∀ a, s6.getMem a = s.getMem a) := by
    have s5b_10 : s5b.getReg .x10 = c0w := by
      rw [hs5b, Result.toState, SymState.toState_getReg]
      simp only [symR2.res, RegFile.get, E.eval, BinOp.eval, r5_23, r5_5, r5_25]; rfl
    have s5b_23 : s5b.getReg .x23 = cur0' := by
      rw [hs5b, Result.toState, SymState.toState_getReg]
      simp only [symR2.res, RegFile.get, E.eval, BinOp.eval, r5_23, r5_5, r5_25]; rfl
    have s5b_11 : s5b.getReg .x11 = c3w := by
      rw [hs5b, Result.toState, SymState.toState_getReg]
      simp only [symR2.res, RegFile.get, E.eval, BinOp.eval, r5_17, r5_26]; rfl
    have s5b_31 : s5b.getReg .x31 = dw := by
      rw [hs5b, Result.toState, SymState.toState_getReg]
      simp only [symR2.res, RegFile.get, E.eval, BinOp.eval, r5_17, r5_26, r5_25]; rfl
    have s5b_12 : s5b.getReg .x12 = c4w := by
      rw [hs5b, Result.toState, SymState.toState_getReg]
      simp only [symR2.res, RegFile.get, E.eval, BinOp.eval, r5_24, r5_17, r5_26, r5_25]; rfl
    have s5b_13 : s5b.getReg .x13 = cur7 := by
      rw [hs5b, Result.toState, SymState.toState_getReg]
      simp only [symR2.res, RegFile.get, E.eval, BinOp.eval, r5_24]
    have s5b_pc : s5b.pc = if s5.getReg .x25 != s5.getReg .x17 then 0x30f0#64 else 0x30e8#64 := rfl
    rw [r5_25, r5_17] at s5b_pc
    by_cases hr1' : r = 1
    · rw [hr1', show (BitVec.ofNat 64 1 != 1#64) = false from by decide, if_neg (by decide)] at s5b_pc
      have stEq := symRun_sound symReq1 (codeAt_sa 41 2 (by decide)) s5b s5b_pc trivial
      refine ⟨symReq1.res.toState s5b, _, _, by simp [symR2.res, symReq1.res]; omega,
        by simp [symR2.res, symReq1.res]; omega, (st5.trans stR2).trans stEq, rfl,
        r5_2, r5_5, r5_6, r5_7, r5_8, s5b_10, s5b_11, s5b_12, ?_, r5_16, r5_17, r5_20, r5_21,
        s5b_23, r5_24, r5_25, r5_26, r5_27, r5_30, ?_, m5⟩
      · rw [Result.toState, SymState.toState_getReg]
        simp only [symReq1.res, RegFile.get, E.eval, BinOp.eval, s5b_12, c7w, hr1', ↓reduceIte]
      · show s5b.getReg .x31 = d_upd
        rw [s5b_31]; simp [d_upd, hr1']
    · have hne1 : (BitVec.ofNat 64 r != 1#64) = true := by
        rw [bne_iff_ne]; exact ofNat_ne hr1' (by omega) (by decide)
      rw [hne1, if_pos rfl] at s5b_pc
      have stGt := symRun_sound symRgt1 (codeAt_sa 43 1 (by decide)) s5b s5b_pc trivial
      refine ⟨symRgt1.res.toState s5b, _, _, by simp [symR2.res, symRgt1.res]; omega,
        by simp [symR2.res, symRgt1.res]; omega, (st5.trans stR2).trans stGt, rfl,
        r5_2, r5_5, r5_6, r5_7, r5_8, s5b_10, s5b_11, s5b_12, ?_, r5_16, r5_17, r5_20, r5_21,
        s5b_23, r5_24, r5_25, r5_26, r5_27, r5_30, ?_, m5⟩
      · show s5b.getReg .x13 = c7w
        rw [s5b_13]; simp [c7w, hr1']
      · rw [Result.toState, SymState.toState_getReg]
        simp only [symRgt1.res, RegFile.get, E.eval, BinOp.eval, s5b_31, d_upd, hr1', ↓reduceIte]; rfl
  obtain ⟨s6, k6, cyc6, hk6, hc6, st6, p6, r6_2, r6_5, r6_6, r6_7, r6_8, r6_10, r6_11, r6_12, r6_13,
    r6_16, r6_17, r6_20, r6_21, r6_23, r6_24, r6_25, r6_26, r6_27, r6_30, r6_31, m6⟩ := h6_ex
  -- Block R3 (`0x30f4`) + `c6` computation -> `s7` at `0x3198` (`store_row`)
  have stR3 := symRun_sound symR3 (codeAt_sa 44 3 (by decide)) s6 p6 trivial
  set s6b := symR3.res.toState s6 with hs6b
  set cur7' : Word := cur7 + d_upd
  set isFts : Word := BitVec.ofNat 64 t >>> 2
  set c6w : Word :=
    if isFts ≠ 0#64 ∧ r = treeH t then 0x500#64
    else
      let base := ((((BitVec.ofNat 64 (treeH t) - BitVec.ofNat 64 r) - isFts) <<< 28) + (isFts <<< 10)) + 0x200#64
      let withT := if isFts = 0#64 then base + (BitVec.ofNat 64 t <<< 12) else base
      withT - (0x10000#64 <<< ((BitVec.ofNat 64 r).toNat % 64))
  have h7_ex : ∃ s7 k7 cyc7, k7 ≤ 52 ∧ cyc7 ≤ 57 ∧ Steps signImage s k7 cyc7 s7 ∧
      s7.pc = 0x3198#64 ∧
      s7.getReg .x2 = BitVec.ofNat 64 (0xfffda0 + treeOff t + 3 * (r + 1)) ∧
      s7.getReg .x5 = c1w ∧ s7.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 640 * t) ∧
      s7.getReg .x7 = BitVec.ofNat 64 rowA ∧ s7.getReg .x8 = BitVec.ofNat 64 t ∧
      s7.getReg .x10 = c0w ∧ s7.getReg .x11 = c3w ∧ s7.getReg .x12 = c4w ∧
      s7.getReg .x13 = c7w ∧ s7.getReg .x14 = c6w ∧
      s7.getReg .x16 = 0x10000#64 ∧ s7.getReg .x17 = 1#64 ∧
      s7.getReg .x20 = BitVec.ofNat 64 (treeH t) ∧ s7.getReg .x21 = isFts ∧
      s7.getReg .x23 = cur0' ∧ s7.getReg .x24 = cur7' ∧ s7.getReg .x25 = BitVec.ofNat 64 r ∧
      s7.getReg .x26 = c5w ∧ s7.getReg .x27 = 0xffe8f0#64 ∧ s7.getReg .x30 = c2w ∧
      (∀ a, s7.getMem a = s.getMem a) := by
    have s6b_24 : s6b.getReg .x24 = cur7' := by
      rw [hs6b, Result.toState, SymState.toState_getReg]
      simp only [symR3.res, RegFile.get, E.eval, BinOp.eval, r6_24, r6_31]; rfl
    have s6b_14 : s6b.getReg .x14 = BitVec.ofNat 64 (treeH t) - BitVec.ofNat 64 r := by
      rw [hs6b, Result.toState, SymState.toState_getReg]
      simp only [symR3.res, RegFile.get, E.eval, BinOp.eval, r6_20, r6_25]
    have s6b_pc : s6b.pc = if s6.getReg .x21 == 0#64 then 0x310c#64 else 0x3100#64 := rfl
    rw [r6_21] at s6b_pc
    have from_com : ∀ (u0 : MachineState) (ku cu : Nat),
        ku ≤ 30 → cu ≤ 34 → Steps signImage s ku cu u0 → u0.pc = 0x310c#64 →
        ¬ (isFts ≠ 0#64 ∧ r = treeH t) →
        u0.getReg .x2 = BitVec.ofNat 64 (0xfffda0 + treeOff t + 3 * (r + 1)) →
        u0.getReg .x5 = c1w → u0.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 640 * t) →
        u0.getReg .x7 = BitVec.ofNat 64 rowA → u0.getReg .x8 = BitVec.ofNat 64 t →
        u0.getReg .x10 = c0w → u0.getReg .x11 = c3w → u0.getReg .x12 = c4w →
        u0.getReg .x13 = c7w → u0.getReg .x14 = BitVec.ofNat 64 (treeH t) - BitVec.ofNat 64 r →
        u0.getReg .x16 = 0x10000#64 → u0.getReg .x17 = 1#64 →
        u0.getReg .x20 = BitVec.ofNat 64 (treeH t) → u0.getReg .x21 = isFts →
        u0.getReg .x23 = cur0' → u0.getReg .x24 = cur7' → u0.getReg .x25 = BitVec.ofNat 64 r →
        u0.getReg .x26 = c5w → u0.getReg .x27 = 0xffe8f0#64 → u0.getReg .x30 = c2w →
        (∀ a, u0.getMem a = s.getMem a) →
        ∃ s7 k7 cyc7, k7 ≤ 52 ∧ cyc7 ≤ 57 ∧ Steps signImage s k7 cyc7 s7 ∧
          s7.pc = 0x3198#64 ∧
          s7.getReg .x2 = BitVec.ofNat 64 (0xfffda0 + treeOff t + 3 * (r + 1)) ∧
          s7.getReg .x5 = c1w ∧ s7.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 640 * t) ∧
          s7.getReg .x7 = BitVec.ofNat 64 rowA ∧ s7.getReg .x8 = BitVec.ofNat 64 t ∧
          s7.getReg .x10 = c0w ∧ s7.getReg .x11 = c3w ∧ s7.getReg .x12 = c4w ∧
          s7.getReg .x13 = c7w ∧ s7.getReg .x14 = c6w ∧
          s7.getReg .x16 = 0x10000#64 ∧ s7.getReg .x17 = 1#64 ∧
          s7.getReg .x20 = BitVec.ofNat 64 (treeH t) ∧ s7.getReg .x21 = isFts ∧
          s7.getReg .x23 = cur0' ∧ s7.getReg .x24 = cur7' ∧ s7.getReg .x25 = BitVec.ofNat 64 r ∧
          s7.getReg .x26 = c5w ∧ s7.getReg .x27 = 0xffe8f0#64 ∧ s7.getReg .x30 = c2w ∧
          (∀ a, s7.getMem a = s.getMem a) := by
      intro u0 ku cu hku hcu stu0 pu0 hnot u2 u5 u6 u7 u8 u10 u11 u12 u13 u14 u16 u17 u20 u21 u23 u24 u25 u26 u27 u30 um
      have stCom := symRun_sound symC6Com (codeAt_sa 50 6 (by decide)) u0 pu0 trivial
      set u1 := symC6Com.res.toState u0 with hu1
      set baseW : Word := ((((BitVec.ofNat 64 (treeH t) - BitVec.ofNat 64 r) - isFts) <<< 28) + (isFts <<< 10)) + 0x200#64
      have u1_14 : u1.getReg .x14 = baseW := by
        rw [hu1, Result.toState, SymState.toState_getReg]
        simp only [symC6Com.res, RegFile.get, E.eval, BinOp.eval, u14, u21]; rfl
      have u1_pc : u1.pc = if u0.getReg .x21 != 0#64 then 0x312c#64 else 0x3124#64 := rfl
      rw [u21] at u1_pc
      have finish_sub : ∀ (u2' : MachineState) (ku2 cu2 : Nat),
          ku2 ≤ 40 → cu2 ≤ 44 → Steps signImage s ku2 cu2 u2' → u2'.pc = 0x312c#64 →
          u2'.getReg .x14 = (if isFts = 0#64 then baseW + (BitVec.ofNat 64 t <<< 12) else baseW) →
          u2'.getReg .x2 = BitVec.ofNat 64 (0xfffda0 + treeOff t + 3 * (r + 1)) →
          u2'.getReg .x5 = c1w → u2'.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 640 * t) →
          u2'.getReg .x7 = BitVec.ofNat 64 rowA → u2'.getReg .x8 = BitVec.ofNat 64 t →
          u2'.getReg .x10 = c0w → u2'.getReg .x11 = c3w → u2'.getReg .x12 = c4w →
          u2'.getReg .x13 = c7w → u2'.getReg .x16 = 0x10000#64 → u2'.getReg .x17 = 1#64 →
          u2'.getReg .x20 = BitVec.ofNat 64 (treeH t) → u2'.getReg .x21 = isFts →
          u2'.getReg .x23 = cur0' → u2'.getReg .x24 = cur7' → u2'.getReg .x25 = BitVec.ofNat 64 r →
          u2'.getReg .x26 = c5w → u2'.getReg .x27 = 0xffe8f0#64 → u2'.getReg .x30 = c2w →
          (∀ a, u2'.getMem a = s.getMem a) →
          ∃ s7 k7 cyc7, k7 ≤ 52 ∧ cyc7 ≤ 57 ∧ Steps signImage s k7 cyc7 s7 ∧
            s7.pc = 0x3198#64 ∧
            s7.getReg .x2 = BitVec.ofNat 64 (0xfffda0 + treeOff t + 3 * (r + 1)) ∧
            s7.getReg .x5 = c1w ∧ s7.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 640 * t) ∧
            s7.getReg .x7 = BitVec.ofNat 64 rowA ∧ s7.getReg .x8 = BitVec.ofNat 64 t ∧
            s7.getReg .x10 = c0w ∧ s7.getReg .x11 = c3w ∧ s7.getReg .x12 = c4w ∧
            s7.getReg .x13 = c7w ∧ s7.getReg .x14 = c6w ∧
            s7.getReg .x16 = 0x10000#64 ∧ s7.getReg .x17 = 1#64 ∧
            s7.getReg .x20 = BitVec.ofNat 64 (treeH t) ∧ s7.getReg .x21 = isFts ∧
            s7.getReg .x23 = cur0' ∧ s7.getReg .x24 = cur7' ∧ s7.getReg .x25 = BitVec.ofNat 64 r ∧
            s7.getReg .x26 = c5w ∧ s7.getReg .x27 = 0xffe8f0#64 ∧ s7.getReg .x30 = c2w ∧
            (∀ a, s7.getMem a = s.getMem a) := by
        intro u2' ku2 cu2 hku2 hcu2 stu2 pu2 w14 w2 w5 w6 w7 w8 w10 w11 w12 w13 w16 w17 w20 w21 w23 w24 w25 w26 w27 w30 wm
        have stS1 := symRun_sound symC6Sub1 (codeAt_sa 58 2 (by decide)) u2' pu2 trivial
        set u3 := symC6Sub1.res.toState u2' with hu3
        have stS2 := symRun_sound symC6Sub2 (codeAt_sb 0 1 (by decide)) u3 rfl trivial
        refine ⟨symC6Sub2.res.toState u3, _, _, by simp [symC6Sub1.res, symC6Sub2.res]; omega,
          by simp [symC6Sub1.res, symC6Sub2.res]; omega, (stu2.trans stS1).trans stS2, rfl,
          w2, w5, w6, w7, w8, w10, w11, w12, w13, ?_, w16, w17, w20, w21, w23, w24, w25, w26, w27, w30, wm⟩
        have u3_31 : u3.getReg .x31 = 0x10000#64 <<< ((BitVec.ofNat 64 r).toNat % 64) := by
          rw [hu3, Result.toState, SymState.toState_getReg]
          simp only [symC6Sub1.res, RegFile.get, E.eval, BinOp.eval, w16, w25]
        have u3_14 : u3.getReg .x14 = u2'.getReg .x14 := rfl
        rw [Result.toState, SymState.toState_getReg]
        simp only [symC6Sub2.res, RegFile.get, E.eval, BinOp.eval, u3_14, u3_31, w14, c6w, if_neg hnot]; rfl
      by_cases hfts0 : isFts = 0#64
      · rw [hfts0, show ((0#64 : Word) != 0#64) = false from rfl, if_neg (by decide)] at u1_pc
        have stT := symRun_sound symC6T (codeAt_sa 56 2 (by decide)) u1 u1_pc trivial
        refine finish_sub (symC6T.res.toState u1) _ _ (by simp [symC6Com.res, symC6T.res]; omega)
          (by simp [symC6Com.res, symC6T.res]; omega) ((stu0.trans stCom).trans stT) rfl ?_
          u2 u5 u6 u7 u8 u10 u11 u12 u13 u16 u17 u20 u21 u23 u24 u25 u26 u27 u30 um
        rw [Result.toState, SymState.toState_getReg]
        simp only [symC6T.res, RegFile.get, E.eval, BinOp.eval, u1_14, show u1.getReg .x8 = u0.getReg .x8 from rfl, u8, if_pos hfts0]; rfl
      · rw [bne_iff_ne.mpr hfts0, if_pos rfl] at u1_pc
        refine finish_sub u1 _ _ (by simp [symC6Com.res]; omega) (by simp [symC6Com.res]; omega)
          (stu0.trans stCom) u1_pc (by rw [u1_14, if_neg hfts0])
          u2 u5 u6 u7 u8 u10 u11 u12 u13 u16 u17 u20 u21 u23 u24 u25 u26 u27 u30 um
    by_cases hfts0 : isFts = 0#64
    · rw [hfts0, beq_self_eq_true, if_pos rfl] at s6b_pc
      exact from_com s6b _ _ (by simp [symR3.res]; omega) (by simp [symR3.res]; omega) (st6.trans stR3)
        s6b_pc (by simp [hfts0]) r6_2 r6_5 r6_6 r6_7 r6_8 r6_10 r6_11 r6_12 r6_13 s6b_14
        r6_16 r6_17 r6_20 r6_21 r6_23 s6b_24 r6_25 r6_26 r6_27 r6_30 m6
    · rw [beq_false_of_ne hfts0, if_neg (by decide)] at s6b_pc
      have stFC := symRun_sound symFtsChk (codeAt_sa 47 1 (by decide)) s6b s6b_pc trivial
      set s6c := symFtsChk.res.toState s6b
      have s6c_pc : s6c.pc = if s6b.getReg .x14 != 0#64 then 0x310c#64 else 0x3104#64 := rfl
      rw [s6b_14] at s6c_pc
      by_cases hlast : r = treeH t
      · rw [hlast, BitVec.sub_self, show ((0#64 : Word) != 0#64) = false from rfl, if_neg (by decide)] at s6c_pc
        have stFL := symRun_sound symFtsLast (codeAt_sa 48 2 (by decide)) s6c s6c_pc trivial
        refine ⟨symFtsLast.res.toState s6c, _, _, by simp [symR3.res, symFtsChk.res, symFtsLast.res]; omega,
          by simp [symR3.res, symFtsChk.res, symFtsLast.res]; omega, ((st6.trans stR3).trans stFC).trans stFL, rfl,
          r6_2, r6_5, r6_6, r6_7, r6_8, r6_10, r6_11, r6_12, r6_13, ?_,
          r6_16, r6_17, r6_20, r6_21, r6_23, s6b_24, r6_25, r6_26, r6_27, r6_30, m6⟩
        change 0x500#64 = c6w; simp [c6w, hfts0, hlast]
      · have hsub_ne : BitVec.ofNat 64 (treeH t) - BitVec.ofNat 64 r ≠ 0#64 := by
          intro h; apply hlast
          have h1 : BitVec.ofNat 64 (treeH t) = BitVec.ofNat 64 r := by bv_omega
          have h2 := congrArg BitVec.toNat h1
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h2; omega
        rw [bne_iff_ne.mpr hsub_ne, if_pos rfl] at s6c_pc
        exact from_com s6c _ _ (by simp [symR3.res, symFtsChk.res]; omega)
          (by simp [symR3.res, symFtsChk.res]; omega) ((st6.trans stR3).trans stFC) s6c_pc
          (by simp [hlast]) r6_2 r6_5 r6_6 r6_7 r6_8 r6_10 r6_11 r6_12 r6_13 s6b_14
          r6_16 r6_17 r6_20 r6_21 r6_23 s6b_24 r6_25 r6_26 r6_27 r6_30 m6
  obtain ⟨s7, k7, cyc7, hk7, hc7, st7, p7, r7_2, r7_5, r7_6, r7_7, r7_8, r7_10, r7_11, r7_12, r7_13, r7_14,
    r7_16, r7_17, r7_20, r7_21, r7_23, r7_24, r7_25, r7_26, r7_27, r7_30, m7⟩ := h7_ex
  -- Block Store (`0x3198..0x31c4`, 11w): 8 `sd`s + `t2 += 64; s9 += 1; bge s4, s9, 0x3094`
  have hob : symStore.res.obligs s7 := by
    simp only [Result.obligs, symStore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, r7_7, BitVec.add_zero, bv_ofNat_add]
    repeat' constructor
    all_goals first | exact addr_accessValid _ (by omega) (by omega) | trivial
  have stSt := symRun_sound symStore (codeAt_sb 1 11 (by decide)) s7 p7 hob
  set u := symStore.res.toState s7 with hu
  have hu_pc : u.pc = if !BitVec.slt (BitVec.ofNat 64 (treeH t)) (BitVec.ofNat 64 (r + 1)) then 0x3094#64 else 0x31c4#64 := by
    change (if !(s7.getReg .x20).slt (s7.getReg .x25 + 1#64) then 0x3094#64 else 0x31c4#64) = _
    rw [r7_20, r7_25, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hslt_eq : (!BitVec.slt (BitVec.ofNat 64 (treeH t)) (BitVec.ofNat 64 (r + 1))) = decide (r < treeH t) := by
    rw [slt_small (treeH t) (by omega) (r + 1) (by omega)]
    by_cases hc : r < treeH t <;> simp [hc] <;> omega
  have hrs : rowState t r = (cur0', cur7') := by
    have hrm : r = (r - 1) + 1 := by omega
    conv_lhs => rw [hrm]
    unfold rowState
    simp only [genRow, cur0, cur7, cur0', cur7', sh, d_upd, dw, c1w, c2w, c5w, c2hi, c2lo, off,
      show r - 1 + 1 = r by omega]
  have hrw : rowWords t r = [c0w, c1w, c2w, c3w, c4w, c5w, c6w, c7w] := by
    unfold rowWords
    simp only [genRow, cur0, cur7, c0w, c1w, c2w, c3w, c4w, c5w, c6w, c7w, sh, dw, isFts, c5w, c2hi, c2lo, off]
  refine ⟨u, _, _, by simp [symStore.res]; omega, by simp [symStore.res]; omega, st7.trans stSt, ?_,
    r7_2, r7_6, ?_, r7_8, r7_16, r7_17, r7_20, r7_21, by rw [hrs]; exact r7_23, by rw [hrs]; exact r7_24, ?_, r7_27, ?_, ?_⟩
  · rw [hu_pc, hslt_eq]; by_cases hc : r < treeH t <;> simp [hc]
  · change s7.getReg .x7 + 64#64 = _; rw [r7_7, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
  · change s7.getReg .x25 + 1#64 = _; rw [r7_25, bv_ofNat_add]
  · intro j hj
    rw [hrw, hu, Result.toState, SymState.toState_getMem]
    have h56 : (BitVec.ofNat 64 (rowA + 8 * j) = BitVec.ofNat 64 (rowA + 56)) ↔ 8 * j = 56 := eq_ofNat_add_iff (by omega) (by omega)
    have h48 : (BitVec.ofNat 64 (rowA + 8 * j) = BitVec.ofNat 64 (rowA + 48)) ↔ 8 * j = 48 := eq_ofNat_add_iff (by omega) (by omega)
    have h40 : (BitVec.ofNat 64 (rowA + 8 * j) = BitVec.ofNat 64 (rowA + 40)) ↔ 8 * j = 40 := eq_ofNat_add_iff (by omega) (by omega)
    have h32 : (BitVec.ofNat 64 (rowA + 8 * j) = BitVec.ofNat 64 (rowA + 32)) ↔ 8 * j = 32 := eq_ofNat_add_iff (by omega) (by omega)
    have h24 : (BitVec.ofNat 64 (rowA + 8 * j) = BitVec.ofNat 64 (rowA + 24)) ↔ 8 * j = 24 := eq_ofNat_add_iff (by omega) (by omega)
    have h16 : (BitVec.ofNat 64 (rowA + 8 * j) = BitVec.ofNat 64 (rowA + 16)) ↔ 8 * j = 16 := eq_ofNat_add_iff (by omega) (by omega)
    have h8  : (BitVec.ofNat 64 (rowA + 8 * j) = BitVec.ofNat 64 (rowA + 8))  ↔ 8 * j = 8  := eq_ofNat_add_iff (by omega) (by omega)
    have h0  : (BitVec.ofNat 64 (rowA + 8 * j) = BitVec.ofNat 64 rowA)        ↔ 8 * j = 0  := eq_ofNat_add_zero_iff (by omega)
    simp only [symStore.res, memEval, Addr.eval, E.eval, r7_7, BitVec.add_zero, bv_ofNat_add,
      h56, h48, h40, h32, h24, h16, h8, h0]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [List.getD_cons_zero, List.getD_cons_succ, r7_10, r7_5, r7_30, r7_11, r7_12, r7_26, r7_14, r7_13]; rfl
  · intro a ha
    rw [hu, Result.toState, SymState.toState_getMem]
    simp only [symStore.res, memEval, Addr.eval, E.eval, r7_7, BitVec.add_zero, bv_ofNat_add]
    have hne : ∀ d < 64, a ≠ BitVec.ofNat 64 (rowA + d) := fun d hd heq => by
      rw [heq, bv_ofNat_toNat_of_lt (by omega)] at ha; omega
    rw [if_neg (hne 56 (by decide)), if_neg (hne 48 (by decide)), if_neg (hne 40 (by decide)),
      if_neg (hne 32 (by decide)), if_neg (hne 24 (by decide)), if_neg (hne 16 (by decide)),
      if_neg (hne 8 (by decide)), if_neg (by simpa using hne 0 (by decide))]
    exact m7 a

/-- All `treeH t` rows of tree `t`. -/
private theorem row_loop (t : Nat) (ht : t < 7) :
    ∀ n r (s : MachineState), r + n = treeH t → 1 ≤ r →
      s.pc = 0x3094#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffda0 + treeOff t + 3 * r) →
      s.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 640 * t) →
      s.getReg .x7 = BitVec.ofNat 64 (0xffe8f0 + 640 * t + 64 * r) →
      s.getReg .x8 = BitVec.ofNat 64 t →
      s.getReg .x16 = 0x10000#64 →
      s.getReg .x17 = 1#64 →
      s.getReg .x20 = BitVec.ofNat 64 (treeH t) →
      s.getReg .x21 = BitVec.ofNat 64 t >>> 2 →
      s.getReg .x23 = (rowState t (r - 1)).1 →
      s.getReg .x24 = (rowState t (r - 1)).2 →
      s.getReg .x25 = BitVec.ofNat 64 r →
      s.getReg .x27 = 0xffe8f0#64 →
      LebAt s →
      (∀ r' < r - 1, ∀ j < 8,
        s.getMem (BitVec.ofNat 64 (0xffe8f0 + 640 * t + 64 * (r' + 1) + 8 * j)) = (rowWords t (r' + 1)).getD j 0) →
      ∃ u k cyc, k ≤ 65 * (n + 1) ∧ cyc ≤ 70 * (n + 1) ∧ Steps signImage s k cyc u ∧
        u.pc = 0x31c4#64 ∧
        u.getReg .x2 = BitVec.ofNat 64 (0xfffda0 + treeOff (t + 1)) ∧
        u.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 640 * t) ∧
        u.getReg .x8 = BitVec.ofNat 64 t ∧
        u.getReg .x16 = 0x10000#64 ∧
        u.getReg .x17 = 1#64 ∧
        u.getReg .x27 = 0xffe8f0#64 ∧
        (∀ r' < treeH t, ∀ j < 8,
          u.getMem (BitVec.ofNat 64 (0xffe8f0 + 640 * t + 64 * (r' + 1) + 8 * j)) = (rowWords t (r' + 1)).getD j 0) ∧
        (∀ a : Word, a.toNat < 0xffe8f0 + 640 * t + 64 * r ∨ 0xffe8f0 + 640 * t + 64 * (treeH t + 1) ≤ a.toNat →
          u.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro r s hrn hr1 hpc hsp ht1 ht2 hs0 ha6 ha7 hs4 hs5 hs7 hs8 hs9 hs11 hdata hprev
    have hrH : r = treeH t := by omega
    have htp := treeParam_ok t ht
    obtain ⟨u, k, cyc, hk, hcyc, hst, upc, u2, u6, _, u8, u16, u17, _, _, _, _, _, u27, uw, um⟩ :=
      row_step t r ht hr1 (by omega) s hpc hsp ht1 ht2 hs0 ha6 ha7 hs4 hs5 hs7 hs8 hs9 hs11 hdata
    refine ⟨u, k, cyc, by omega, by omega, hst, by rw [upc, if_neg (by omega)],
      by rw [u2, show 0xfffda0 + treeOff t + 3 * (r + 1) = 0xfffda0 + treeOff (t + 1) by omega],
      u6, u8, u16, u17, u27, fun r' hr' j hj => ?_, fun a ha => um a (by omega)⟩
    by_cases heq : r' + 1 = r
    · rw [heq]; exact uw j hj
    · rw [um _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
      exact hprev r' (by omega) j hj
  | succ n ih =>
    intro r s hrn hr1 hpc hsp ht1 ht2 hs0 ha6 ha7 hs4 hs5 hs7 hs8 hs9 hs11 hdata hprev
    have htp := treeParam_ok t ht
    obtain ⟨s1, k1, c1, hk1, hc1, st1, p1, r1_2, r1_6, r1_7, r1_8, r1_16, r1_17, r1_20, r1_21, r1_23, r1_24, r1_25, r1_27, w1, m1⟩ :=
      row_step t r ht hr1 (by omega) s hpc hsp ht1 ht2 hs0 ha6 ha7 hs4 hs5 hs7 hs8 hs9 hs11 hdata
    have hdata1 : LebAt s1 := hdata.of_getMem_eq fun a ha => m1 a (.inr (by omega))
    have hprev1 : ∀ r' < r, ∀ j < 8,
        s1.getMem (BitVec.ofNat 64 (0xffe8f0 + 640 * t + 64 * (r' + 1) + 8 * j)) = (rowWords t (r' + 1)).getD j 0 := by
      intro r' hr' j hj
      by_cases heq : r' + 1 = r
      · rw [heq]; exact w1 j hj
      · rw [m1 _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
        exact hprev r' (by omega) j hj
    obtain ⟨u, k2, c2, hk2, hc2, st2, upc, u2, u6, u8, u16, u17, u27, uw, um⟩ :=
      ih (r + 1) s1 (by omega) (by omega) (by rw [p1, if_pos (by omega)]) r1_2 r1_6 r1_7 r1_8 r1_16 r1_17
        r1_20 r1_21 r1_23 r1_24 r1_25 r1_27 hdata1 hprev1
    refine ⟨u, k1 + k2, c1 + c2, by omega, by omega, st1.trans st2, upc, u2, u6, u8, u16, u17, u27, uw, fun a ha => ?_⟩
    rw [um a (by omega), m1 a (by omega)]

/-- One full tree `t` (`tree_lp` at `0x3058` through `blt s0, 7, tree_lp` at `0x31d0`). -/
private theorem tree_step (t : Nat) (ht : t < 7) (s : MachineState) (hpc : s.pc = 0x3058#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffda0 + treeOff t))
    (ht1 : s.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 640 * t))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 t)
    (ha6 : s.getReg .x16 = 0x10000#64) (ha7 : s.getReg .x17 = 1#64) (hs11 : s.getReg .x27 = 0xffe8f0#64)
    (hdata : LebAt s)
    (hzero : ∀ a : Word, 0xffe8f0 + 640 * t ≤ a.toNat → a.toNat < 0xffe8f0 + 640 * (t + 1) → s.getMem a = 0#64) :
    ∃ u k cyc, k ≤ 610 ∧ cyc ≤ 660 ∧ Steps signImage s k cyc u ∧
      u.pc = (if t + 1 < 7 then 0x3058#64 else 0x31d4#64) ∧
      u.getReg .x2 = BitVec.ofNat 64 (0xfffda0 + treeOff (t + 1)) ∧
      u.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 640 * (t + 1)) ∧
      u.getReg .x8 = BitVec.ofNat 64 (t + 1) ∧
      u.getReg .x16 = 0x10000#64 ∧ u.getReg .x17 = 1#64 ∧ u.getReg .x27 = 0xffe8f0#64 ∧
      (∀ i < 80, u.getMem (BitVec.ofNat 64 (0xffe8f0 + 640 * t + 8 * i)) = msWords.getD (80 * t + i) 0) ∧
      (∀ a : Word, a.toNat < 0xffe8f0 + 640 * t ∨ 0xffe8f0 + 640 * (t + 1) ≤ a.toNat → u.getMem a = s.getMem a) := by
  have htp := treeParam_ok t ht
  have hoff_le : treeOff t + 3 ≤ 165 := by omega
  set off := treeOff t
  -- 3 header loads: `lbu s4, 0(sp); lbu s2, 1(sp); lbu s3, 2(sp)`
  obtain ⟨s1, st1, p1, r1_20, r1_ne, m1⟩ := lbu_step (rd := .x20) (rs1 := .x2) (off := 0#12) (A := 0xfffda0 + off)
    (by decide)
    (by rw [CodeAt.fetch_at codeAt_SG_rodec 5 0x00014a03#32 rfl s (by rw [hpc]; rfl)]; rfl)
    (by rw [hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]) (by omega)
  have r1_20' : s1.getReg .x20 = BitVec.ofNat 64 (treeH t) := by
    rw [r1_20, hdata off (by omega), sgData_ms (by omega), htp.2.2.2.2]
  obtain ⟨s2, st2, p2, r2_18, r2_ne, m2⟩ := lbu_step (rd := .x18) (rs1 := .x2) (off := 1#12) (A := 0xfffda0 + (off + 1))
    (by decide)
    (by rw [CodeAt.fetch_at codeAt_SG_rodec 6 0x00114903#32 rfl s1 (by rw [p1, hpc]; rfl)]; rfl)
    (by rw [r1_ne .x2 (by decide), hsp, show signExtend12 1#12 = 1#64 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)) (by omega)
  have r2_18' : s2.getReg .x18 = (msParams.getD (off + 1) 0#8).zeroExtend 64 := by
    rw [r2_18, RodecV.getByte_of_memEq m1, hdata (off + 1) (by omega), sgData_ms (by omega)]
  obtain ⟨s3, st3, p3, r3_19, r3_ne, m3⟩ := lbu_step (rd := .x19) (rs1 := .x2) (off := 2#12) (A := 0xfffda0 + (off + 2))
    (by decide)
    (by rw [CodeAt.fetch_at codeAt_SG_rodec 7 0x00214983#32 rfl s2 (by rw [p2, p1, hpc]; rfl)]; rfl)
    (by rw [r2_ne .x2 (by decide), r1_ne .x2 (by decide), hsp, show signExtend12 2#12 = 2#64 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)) (by omega)
  have r3_19' : s3.getReg .x19 = (msParams.getD (off + 2) 0#8).zeroExtend 64 := by
    rw [r3_19, RodecV.getByte_of_memEq m2, RodecV.getByte_of_memEq m1, hdata (off + 2) (by omega), sgData_ms (by omega)]
  have s3_mem : ∀ a, s3.getMem a = s.getMem a := fun a => by rw [m3, m2, m1]
  have s3_reg : ∀ reg, reg ∉ [Reg.x18, .x19, .x20] → s3.getReg reg = s.getReg reg := fun reg hr => by
    rw [r3_ne reg (fun h => hr (by rw [h]; simp)), r2_ne reg (fun h => hr (by rw [h]; simp)),
      r1_ne reg (fun h => hr (by rw [h]; simp))]
  have s3_18 : s3.getReg .x18 = (msParams.getD (off + 1) 0#8).zeroExtend 64 := by rw [r3_ne .x18 (by decide), r2_18']
  have s3_20 : s3.getReg .x20 = BitVec.ofNat 64 (treeH t) := by rw [r3_ne .x20 (by decide), r2_ne .x20 (by decide), r1_20']
  have p3' : s3.pc = 0x3064#64 := by rw [p3, p2, p1, hpc]; decide
  -- Header block (`0x3064..0x3094`, 12w)
  have hobH : symHdr.res.obligs s3 := by
    simp only [Result.obligs, symHdr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      s3_reg .x6 (by decide), ht1, BitVec.add_zero, bv_ofNat_add]
    repeat' constructor
    all_goals first | exact addr_accessValid _ (by omega) (by omega) | trivial
  have stH := symRun_sound symHdr (codeAt_sa 8 12 (by decide)) s3 p3' hobH
  set s4 := symHdr.res.toState s3 with hs4_def
  have s4_hdr : ∀ j < 4, s4.getMem (BitVec.ofNat 64 (0xffe8f0 + 640 * t + 8 * j)) = (hdrWords t).getD j 0 := by
    intro j hj
    rw [hs4_def, Result.toState, SymState.toState_getMem]
    have h24 : (BitVec.ofNat 64 (0xffe8f0 + 640 * t + 8 * j) = BitVec.ofNat 64 (0xffe8f0 + 640 * t + 24)) ↔ 8 * j = 24 := eq_ofNat_add_iff (by omega) (by omega)
    have h16 : (BitVec.ofNat 64 (0xffe8f0 + 640 * t + 8 * j) = BitVec.ofNat 64 (0xffe8f0 + 640 * t + 16)) ↔ 8 * j = 16 := eq_ofNat_add_iff (by omega) (by omega)
    have h8  : (BitVec.ofNat 64 (0xffe8f0 + 640 * t + 8 * j) = BitVec.ofNat 64 (0xffe8f0 + 640 * t + 8))  ↔ 8 * j = 8  := eq_ofNat_add_iff (by omega) (by omega)
    have h0  : (BitVec.ofNat 64 (0xffe8f0 + 640 * t + 8 * j) = BitVec.ofNat 64 (0xffe8f0 + 640 * t))      ↔ 8 * j = 0  := eq_ofNat_add_zero_iff (by omega)
    simp only [symHdr.res, memEval, Addr.eval, E.eval, BinOp.eval,
      s3_reg .x6 (by decide), ht1, BitVec.add_zero, bv_ofNat_add, h24, h16, h8, h0]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
    · simp only [hdrWords, off, List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte,
        s3_18, r3_19', s3_reg .x8 (by decide), hs0]; try rfl
  have s4_out : ∀ a : Word, a.toNat < 0xffe8f0 + 640 * t ∨ 0xffe8f0 + 640 * t + 32 ≤ a.toNat →
      s4.getMem a = s.getMem a := by
    intro a ha
    rw [hs4_def, Result.toState, SymState.toState_getMem]
    simp only [symHdr.res, memEval, Addr.eval, E.eval, s3_reg .x6 (by decide), ht1, BitVec.add_zero, bv_ofNat_add]
    have hne : ∀ d < 32, a ≠ BitVec.ofNat 64 (0xffe8f0 + 640 * t + d) := fun d hd heq => by
      rw [heq, bv_ofNat_toNat_of_lt (by omega)] at ha; omega
    rw [if_neg (hne 24 (by decide)), if_neg (hne 16 (by decide)), if_neg (hne 8 (by decide)),
      if_neg (by simpa using hne 0 (by decide))]
    exact s3_mem a
  -- Row loop (`treeH t` rows)
  obtain ⟨s5, kR, cR, hkR, hcR, stR, p5, r5_2, r5_6, r5_8, r5_16, r5_17, r5_27, wR, mR⟩ :=
    row_loop t ht (treeH t - 1) 1 s4 (by omega) le_rfl rfl
      (by rw [hs4_def, Result.toState, SymState.toState_getReg]
          simp only [symHdr.res, RegFile.get, E.eval, BinOp.eval, s3_reg .x2 (by decide), hsp, bv_ofNat_add]
          exact congrArg (BitVec.ofNat 64) (by omega))
      ((s3_reg .x6 (by decide)).trans ht1)
      (by rw [hs4_def, Result.toState, SymState.toState_getReg]
          simp only [symHdr.res, RegFile.get, E.eval, BinOp.eval, s3_reg .x6 (by decide), ht1, bv_ofNat_add])
      ((s3_reg .x8 (by decide)).trans hs0)
      ((s3_reg .x16 (by decide)).trans ha6) ((s3_reg .x17 (by decide)).trans ha7)
      s3_20
      (by rw [hs4_def, Result.toState, SymState.toState_getReg]
          simp only [symHdr.res, RegFile.get, E.eval, BinOp.eval, s3_reg .x8 (by decide), hs0]; rfl)
      rfl rfl rfl ((s3_reg .x27 (by decide)).trans hs11)
      (hdata.of_getMem_eq fun a ha => s4_out a (.inr (by omega)))
      (fun r' hr' => absurd hr' (Nat.not_lt_zero r'))
  -- Tree footer (`0x31c4..0x31d4`, 4w)
  have stN := symRun_sound symNextTr (codeAt_sb 12 4 (by decide)) s5 p5 trivial
  set u := symNextTr.res.toState s5 with hu
  have hu_pc : u.pc = if BitVec.slt (BitVec.ofNat 64 (t + 1)) 7#64 then 0x3058#64 else 0x31d4#64 := by
    change (if (s5.getReg .x8 + 1#64).slt 7#64 then 0x3058#64 else 0x31d4#64) = _
    rw [r5_8, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hslt7 : BitVec.slt (BitVec.ofNat 64 (t + 1)) 7#64 = decide (t + 1 < 7) :=
    slt_small (t + 1) (by omega) 7 (by decide)
  refine ⟨u, _, _, by simp [symHdr.res, symNextTr.res]; omega, by simp [symHdr.res, symNextTr.res]; omega,
    ((((st1.trans st2).trans st3).trans stH).trans stR).trans stN, ?_, r5_2, ?_, ?_, r5_16, r5_17, r5_27, ?_, ?_⟩
  · rw [hu_pc, hslt7]; by_cases hc : t + 1 < 7 <;> simp [hc]
  · change s5.getReg .x6 + 640#64 = _; rw [r5_6, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
  · change s5.getReg .x8 + 1#64 = _; rw [r5_8, bv_ofNat_add]
  · intro i hi
    change s5.getMem (BitVec.ofNat 64 (0xffe8f0 + 640 * t + 8 * i)) = msWords.getD (80 * t + i) 0
    by_cases h4 : i < 4
    · rw [mR _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)), s4_hdr i h4]
      exact hdrWords_eq t ht i h4
    · by_cases h8 : i < 8
      · rw [mR _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
          s4_out _ (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
          hzero _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
        have := (hdrZero_eq t ht (i - 4) (by omega)).symm
        rwa [show 80 * t + 4 + (i - 4) = 80 * t + i by omega] at this
      · set r' := (i - 8) / 8
        set j := (i - 8) % 8
        have hij : 0xffe8f0 + 640 * t + 8 * i = 0xffe8f0 + 640 * t + 64 * (r' + 1) + 8 * j := by omega
        have hi2 : 80 * t + i = 80 * t + 8 * (r' + 1) + j := by omega
        have hreq := rowWords_eq t ht r' (by omega) j (by omega)
        rw [hij, hi2, ← hreq]
        by_cases hrH : r' < treeH t
        · rw [if_pos hrH]; exact wR r' hrH j (by omega)
        · rw [if_neg hrH,
            mR _ (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
            s4_out _ (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
            hzero _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
  · intro a ha
    change s5.getMem a = s.getMem a
    rw [mR a (by omega), s4_out a (by omega)]

/-- All 7 trees (`t = 0 .. 6`). -/
private theorem tree_loop :
    ∀ n t (s : MachineState), t + n = 6 → s.pc = 0x3058#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffda0 + treeOff t) →
      s.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 640 * t) →
      s.getReg .x8 = BitVec.ofNat 64 t →
      s.getReg .x16 = 0x10000#64 → s.getReg .x17 = 1#64 → s.getReg .x27 = 0xffe8f0#64 →
      LebAt s →
      (∀ k < 80 * t, s.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * k)) = msWords.getD k 0) →
      (∀ a : Word, 0xffe8f0 + 640 * t ≤ a.toNat → a.toNat < 0xfffa70 → s.getMem a = 0#64) →
      ∃ u k cyc, k ≤ 610 * (n + 1) ∧ cyc ≤ 660 * (n + 1) ∧ Steps signImage s k cyc u ∧
        u.pc = 0x31d4#64 ∧
        u.getReg .x2 = 0xfffe45#64 ∧
        u.getReg .x6 = 0xfffa70#64 ∧
        u.getReg .x27 = 0xffe8f0#64 ∧
        (∀ k < 560, u.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * k)) = msWords.getD k 0) ∧
        (∀ a : Word, a.toNat < 0xffe8f0 + 640 * t ∨ 0xfffa70 ≤ a.toNat → u.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro t s htn hpc hsp ht1 hs0 ha6 ha7 hs11 hdata hprev hzero
    obtain rfl : t = 6 := by omega
    obtain ⟨u, k, cyc, hk, hc, hst, upc, u2, u6, _, _, _, u27, uw, um⟩ :=
      tree_step 6 (by decide) s hpc hsp ht1 hs0 ha6 ha7 hs11 hdata (fun a h1 h2 => hzero a h1 (by omega))
    refine ⟨u, k, cyc, by omega, by omega, hst, by rw [upc]; rfl,
      by rw [u2, treeOff_7], u6, u27, fun i hi => ?_, fun a ha => um a (by omega)⟩
    by_cases h480 : i < 480
    · rw [um _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
      exact hprev i h480
    · have := uw (i - 480) (by omega)
      rwa [show 0xffe8f0 + 640 * 6 + 8 * (i - 480) = 0xffe8f0 + 8 * i by omega,
        show 80 * 6 + (i - 480) = i by omega] at this
  | succ n ih =>
    intro t s htn hpc hsp ht1 hs0 ha6 ha7 hs11 hdata hprev hzero
    obtain ⟨s1, k1, c1, hk1, hc1, st1, p1, r1_2, r1_6, r1_8, r1_16, r1_17, r1_27, w1, m1⟩ :=
      tree_step t (by omega) s hpc hsp ht1 hs0 ha6 ha7 hs11 hdata (fun a h1 h2 => hzero a h1 (by omega))
    have hprev1 : ∀ k < 80 * (t + 1), s1.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * k)) = msWords.getD k 0 := by
      intro k hk
      by_cases hlt : k < 80 * t
      · rw [m1 _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]; exact hprev k hlt
      · have := w1 (k - 80 * t) (by omega)
        rwa [show 0xffe8f0 + 640 * t + 8 * (k - 80 * t) = 0xffe8f0 + 8 * k by omega,
          show 80 * t + (k - 80 * t) = k by omega] at this
    obtain ⟨u, k2, c2, hk2, hc2, st2, upc, u2, u6, u27, uw, um⟩ :=
      ih (t + 1) s1 (by omega) (by rw [p1, if_pos (by omega)]) r1_2 r1_6 r1_8 r1_16 r1_17 r1_27
        (hdata.of_getMem_eq fun a ha => m1 a (.inr (by omega))) hprev1
        (fun a h1 h2 => (m1 a (.inr h1)).trans (hzero a (by omega) h2))
    refine ⟨u, k1 + k2, c1 + c2, by omega, by omega, st1.trans st2, upc, u2, u6, u27, uw, fun a ha => ?_⟩
    rw [um a (by omega), m1 a (by omega)]

/-! ### Top-level 3-stage sign boot decoder -/

/-- Run all 3 stages of the sign boot decoder from `SG_PC_rodec` (`0x3044`) back to `0x1004` (`sg_start[1]`):
populates all 560 words of `msWords` at `0xffe8f0 .. 0xfffa70` and all 178 words of `roWords` at `0xfffa70 .. 0x1000000`,
sets `sp = 0xffe8f0` and `a5 = 0x1000000`, preserves memory `< 0xffe8f0`, and runs in `≤ 10000` steps & cycles. -/
theorem sg_run (s : MachineState) (hpc : s.pc = SG_PC_rodec) (hsp : s.getReg .x2 = 0xfffda0#64)
    (hs0 : s.getReg .x8 = 0#64) (hleb : LebAt s)
    (hzero : ∀ a : Word, 0xffe8f0 ≤ a.toNat → a.toNat < 0xfffa70 → s.getMem a = 0#64) :
    ∃ t k cyc, k ≤ 10000 ∧ cyc ≤ 10000 ∧ Steps signImage s k cyc t ∧
      t.pc = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 0xffe8f0 ∧ t.getReg .x15 = 0x1000000#64 ∧
      (∀ k < 560, t.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * k)) = msWords.getD k 0) ∧
      (∀ k < 178, t.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * k)) = roWords.getD k 0) ∧
      (∀ a : Word, a.toNat < 0xffe8f0 → t.getMem a = s.getMem a) := by
  -- 1. Init (`0x3044..0x3058`, 5w)
  have stI := symRun_sound symInit (codeAt_sa 0 5 (by decide)) s hpc trivial
  set s1 := symInit.res.toState s
  -- 2. Stage 1: 7-tree `msWords` generator -> `s2` at `0x31d4`
  obtain ⟨s2, k1, c1, hk1, hc1, stT, p2, r2_2, r2_6, r2_27, w2, m2⟩ :=
    tree_loop 6 0 s1 rfl rfl (by change s.getReg .x2 = _; rw [hsp]; rfl) rfl
      (by change s.getReg .x8 = _; rw [hs0]) rfl rfl rfl
      (hleb.of_getMem_eq fun _ _ => rfl) (fun k hk => absurd hk (Nat.not_lt_zero k)) hzero
  -- 3. `j 0x1ebc` (`0x31d4`) + 3w Stage 2 setup (`0x1ebc..0x1ec8`)
  have stJ1 := symRun_sound symToRo (codeAt_sb 16 1 (by decide)) s2 p2 trivial
  set s3 := symToRo.res.toState s2
  have stPre := symRun_sound symScPre (codeAt_sc 0 3 (by decide)) s3 rfl trivial
  set s4 := symScPre.res.toState s3
  -- 4. Stage 2: shared 17-word bal7hazar loop at `0x1ec8`, `srcBase = 0xfffe45` (`3116` steps)
  have hcodeLoop : CodeAt signImage (SG_PC_rodec_ro + 12#64) RodecV.CODE_rodec_loop := by
    have hsub := CodeAt.sub codeAt_SG_rodec_ro 3 17 (by decide)
    have heq : (CODE_sg_rodec_ro.drop 3).take 17 = RodecV.CODE_rodec_loop := by decide +kernel
    rwa [heq] at hsub
  have s4_bytes : ∀ i < 393, s4.getByte (BitVec.ofNat 64 (0xfffe45 + i)) = vfData.getD i 0#8 := by
    intro i hi
    have hmeq : s4.getByte (BitVec.ofNat 64 (0xfffe45 + i)) = s.getByte (BitVec.ofNat 64 (0xfffe45 + i)) := by
      unfold MachineState.getByte
      rw [show s4.getMem _ = s2.getMem _ from rfl,
        m2 _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega))]
      rfl
    rw [hmeq, show 0xfffe45 + i = 0xfffda0 + (165 + i) by omega, hleb (165 + i) (by omega), sgData_vf (by omega)]
  obtain ⟨s5, stL, p5, r5_2, r5_6, w5, m5, hregL⟩ :=
    RodecV.rd_loop_run hcodeLoop 0xfffe45 (by decide) (by decide) s4 rfl r2_2 r2_6
      (by change s3.getReg .x6 + 1280#64 = _; rw [show s3.getReg .x6 = s2.getReg .x6 from rfl, r2_6]; decide)
      rfl s4_bytes
  -- 5. `j 0x31d8` (`0x1f0c`)
  have stJ2 := symRun_sound symScJmp (codeAt_sc 20 1 (by decide)) s5 (p5.trans (by decide)) trivial
  set s6 := symScJmp.res.toState s5
  -- 6. Stage 3: shared 17-word `TailLZ.run` at `0x31d8`, `srcBase = 0xffffce` (`972` steps)
  have s6_tail : TailLZ.TailAt 0xffffce s6 := by
    intro i hi
    have hmeq : s6.getByte (BitVec.ofNat 64 (0xffffce + i)) = s.getByte (BitVec.ofNat 64 (0xffffce + i)) := by
      unfold MachineState.getByte
      rw [show s6.getMem _ = s5.getMem _ from rfl,
        m5 _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)),
        show s4.getMem _ = s2.getMem _ from rfl,
        m2 _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega))]
      rfl
    rw [hmeq, show 0xffffce + i = 0xfffda0 + (165 + (393 + i)) by omega,
      hleb (165 + (393 + i)) (by omega), sgData_vf (by omega)]
    simp [TailLZ.tail42, List.getD_eq_getElem?_getD]
  obtain ⟨s7, stTail, p7, r7_15, w7, lo7, hregTail⟩ :=
    TailLZ.run codeAt_SG_tail_lz 0xffffce (by decide) (by decide) s6 rfl
      (by change s5.getReg .x2 = _; rw [r5_2]) r5_6 s6_tail
  -- 7. 2-word epilogue (`0x321c`): `addi sp, s11, 0; j 0x1004`
  have stEp := symRun_sound symEp codeAt_SG_rodec_ep s7 (p7.trans (by decide)) trivial
  set t := symEp.res.toState s7
  have r7_27 : s7.getReg .x27 = 0xffe8f0#64 := by
    rw [hregTail .x27 (by decide), show s6.getReg .x27 = s5.getReg .x27 from rfl,
      hregL .x27 (by decide), show s4.getReg .x27 = s2.getReg .x27 from rfl, r2_27]
  refine ⟨t, _, _, by simp [symInit.res, symToRo.res, symScPre.res, symScJmp.res, symEp.res]; omega,
    by simp [symInit.res, symToRo.res, symScPre.res, symScJmp.res, symEp.res]; omega,
    ((((((stI.trans stT).trans stJ1).trans stPre).trans stL).trans stJ2).trans stTail).trans stEp,
    rfl, ?_, r7_15, fun k hk => ?_, fun k hk => ?_, fun a ha => ?_⟩
  · change s7.getReg .x27 = _; exact r7_27
  · change s7.getMem _ = _
    rw [lo7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
      show s6.getMem _ = s5.getMem _ from rfl,
      m5 _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
      show s4.getMem _ = s2.getMem _ from rfl]
    exact w2 k hk
  · change s7.getMem _ = _
    by_cases h160 : k < 160
    · rw [lo7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), show s6.getMem _ = s5.getMem _ from rfl]
      exact w5 k h160
    · obtain ⟨j, rfl⟩ : ∃ j, k = 160 + j := ⟨k - 160, by omega⟩
      rw [show 0xfffa70 + 8 * (160 + j) = 0xffff70 + 8 * j by omega]
      exact w7 j (by omega)
  · change s7.getMem a = s.getMem a
    rw [lo7 a (by omega), show s6.getMem a = s5.getMem a from rfl,
      m5 a (.inl (by omega)), show s4.getMem a = s2.getMem a from rfl,
      m2 a (.inl (by omega))]
    rfl

end ShrincsGolfCandidate.S2769.Machine.RodecS

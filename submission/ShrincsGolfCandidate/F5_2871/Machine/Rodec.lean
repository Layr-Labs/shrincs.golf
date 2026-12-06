import ShrincsGolfCandidate.F5_2871.Machine.Base

/-!
# F5_2871 startup rodata decoder (`rodec`)

`signImage` carries the 400-byte stream `lebBytes` instead of the 848-byte table `rodataBytes`, so its
`dataBase` (and initial `sp`) is `0xfffe70`; `verifyImage` carries its own shorter stream `lebBytesV`
(`dataBase = 2^24 - |lebBytesV|`), which encodes the sign-only `HT_PARAMS` dwords (`roSignOnly`) as `0`.
Word `0` of both images calls `rodec`, appended after the last word, which expands the stream in place
into the table at `DATA_BASE = 0xfffcb0` and leaves `sp = DATA_BASE`: sign gets `RodataAtS` (all of
`rodataBytes`), verify `RodataAt` (all but the sign-only dwords). From there the original proofs apply.

Stream format: per dword of `rodataBytes`, its value as big-endian 7-bit groups, bit 7 set on every
byte but the last. `sp` walks the stream and `a1` the output; the output stays below the unread
stream (`dwOk`), and the two pointers meet (at `2^24`) only after the last dword.

```
rodec:    addi a1, sp, -448      # a1 = DATA_BASE
rodec_dw: li   a2, 0
rodec_b:  lb   a4, 0(sp)
          addi sp, sp, 1
          andi a5, a4, 127
          slli a2, a2, 7
          or   a2, a2, a5
          bltz a4, rodec_b
          sd   a2, 0(a1)
          addi a1, a1, 8
          bne  a1, sp, rodec_dw
          addi sp, sp, -848      # sp = DATA_BASE
```
(verify: `addi a1, sp, DATA_BASE - dataBase`, `rodecCodeV`), followed by `lui gp, 0x1; addi gp, gp, 2047`
and `j gc_tb` (sign) or `j unpack_sig2` (verify).
Cost: `1 + 4 * 106 + 6 * |stream| + 1` steps and cycles (sign `2826`), plus the call and the tail.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.Rodec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base

set_option maxRecDepth 8000

/-! ### Stream data facts -/

/-- Stream offset of dword `d` (`lebOff 106 = 400`). -/
def lebOffs : List Nat := [
  0, 2, 5, 7, 9, 11, 12, 21, 29, 30, 32, 34, 35, 36, 40, 41, 43, 44, 46, 47,
  48, 49, 50, 59, 67, 68, 70, 72, 73, 74, 78, 79, 81, 82, 84, 85, 86, 87, 88, 97,
  106, 107, 108, 110, 111, 112, 116, 117, 119, 120, 122, 123, 124, 125, 126, 134, 143, 145, 146, 148,
  149, 150, 154, 155, 157, 167, 175, 185, 191, 199, 208, 217, 226, 235, 240, 249, 253, 262, 265, 266,
  267, 276, 278, 287, 289, 294, 295, 296, 297, 306, 311, 320, 325, 334, 338, 347, 349, 350, 351, 360,
  368, 377, 385, 394, 398, 399, 400
]

def lebOff (d : Nat) : Nat := lebOffs.getD d 0

/-- The stream sits at `0xfffe70` (the images' `dataBase`). -/
def LebAt (s : MachineState) : Prop :=
  ∀ i < 400, s.getByte (BitVec.ofNat 64 (0xfffe70 + i)) = lebBytes.getD i 0#8

/-- Stream byte `j` as `lb` loads it. -/
def sbyte (j : Nat) : Word := (lebBytes.getD j 0#8).signExtend 64

/-- One `andi`/`slli`/`or` round. -/
def accStep (acc : Word) (j : Nat) : Word := (acc <<< 7) ||| (sbyte j &&& 127#64)

/-- `accStep` over stream bytes `j .. j + n - 1`. -/
def accFrom (acc : Word) (j : Nat) : Nat → Word
  | 0 => acc
  | n + 1 => accFrom (accStep acc j) (j + 1) n

/-- Dword `d`: continuation bits, decoded value, output below the unread stream, exit test. -/
abbrev DwOk (d : Nat) : Prop :=
  lebOff d < lebOff (d + 1) ∧ lebOff (d + 1) ≤ 400 ∧
  (∀ j ∈ List.range' (lebOff d) (lebOff (d + 1) - lebOff d - 1), BitVec.slt (sbyte j) 0#64 = true) ∧
  BitVec.slt (sbyte (lebOff (d + 1) - 1)) 0#64 = false ∧
  accFrom 0#64 (lebOff d) (lebOff (d + 1) - lebOff d) = rodataWord d ∧
  0xfffcb0 + 8 * (d + 1) ≤ 0xfffe70 + lebOff (d + 1) ∧
  (d + 1 < 106 ↔ 0xfffcb0 + 8 * (d + 1) ≠ 0xfffe70 + lebOff (d + 1))

theorem dwOk_all : ∀ d < 106, DwOk d := by decide +kernel

theorem lebOff_105 : lebOff 105 = 399 := by decide
theorem lebOff_106 : lebOff 106 = 400 := by decide

/-! ### Memory helpers -/

theorem getByte_of_memEq {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (a : Word) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [h]

theorem LebAt.of_getMem_eq {s t : MachineState} (h : LebAt s)
    (heq : ∀ a : Word, 0xfffe70 ≤ a.toNat → t.getMem a = s.getMem a) : LebAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem LebAt.of_writeBytesAsWords (s : MachineState) (hlen : lebBytes.length = 400) :
    LebAt (s.writeBytesAsWords 0xfffe70#64 lebBytes) := by
  intro i hi
  have h := getByte_writeBytesAsWords_eq s 0xfffe70#64 lebBytes (by decide) (by rw [hlen]; decide) i (by omega)
  rw [show (0xfffe70#64 : Word) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfffe70 + i) from bv_ofNat_add _ _] at h
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem LebAt.writeBytesAsWords_below {s : MachineState} (h : LebAt s)
    (base : Word) (bs : List (BitVec 8)) (hb : base.toNat + bs.length ≤ 0xfffe70) :
    LebAt (s.writeBytesAsWords base bs) := by
  refine h.of_getMem_eq fun a ha => getMem_writeBytesAsWords_ne s base bs a fun k hk heq => ?_
  have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)] at h1; omega

theorem LebAt.setReg {s : MachineState} (h : LebAt s) (r : Reg) (v : Word) : LebAt (s.setReg r v) :=
  h.of_getMem_eq fun _ _ => MachineState.getMem_setReg

/-- `RodataAtS` from the `106` decoded dwords. -/
theorem rodataAtS_of_words {t : MachineState}
    (h : ∀ k < 106, t.getMem (BitVec.ofNat 64 (0xfffcb0 + 8 * k)) = rodataWord k) : RodataAtS t := by
  intro i hi
  have hb : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have h1 := getByte_aligned_eq t DATA_BASE (by rw [DATA_BASE_toNat]; decide) (i / 8) (i % 8) hb
    (by rw [DATA_BASE_toNat]; unfold RODATA_LO; omega)
  have haddr : BitVec.ofNat 64 (DATA_BASE.toNat + (8 * (i / 8) + i % 8)) = DATA_BASE + BitVec.ofNat 64 i := by
    rw [DATA_BASE_toNat, show 8 * (i / 8) + i % 8 = i by omega]
    exact (bv_ofNat_add _ _).symm
  have hw : DATA_BASE + BitVec.ofNat 64 (8 * (i / 8)) = BitVec.ofNat 64 (0xfffcb0 + 8 * (i / 8)) :=
    bv_ofNat_add _ _
  rw [haddr, hw, h (i / 8) (by omega)] at h1
  rw [h1]
  unfold rodataWord
  rw [extractByte_bytesToWordLE _ _ hb, List.getElem?_take_of_lt hb, List.getElem?_drop,
    List.getD_eq_getElem?_getD, show 8 * (i / 8) + i % 8 = i by omega]
  rfl

/-! ### `lb` from an unaligned register base -/

theorem Steps.of_lb {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LB rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LB rd rs1 off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .b rd rs1 (signExtend12 off)) rfl s]
    simp [Micro.exec, hv, LoadKind.read, LoadKind.width]
  exact Steps.step hf hs (Steps.refl _)

/-! ### The `12` shared words and their blocks -/

def rodecCode : List (BitVec 32) := [
  0xe4010593#32, 0x00000613#32, 0x00010703#32, 0x00110113#32, 0x07f77793#32, 0x00761613#32,
  0x00f66633#32, 0xfe0746e3#32, 0x00c5b023#32, 0x00858593#32, 0xfc259ee3#32, 0xcb010113#32
]

private def rdBlkP : List (BitVec 32) := (rodecCode.drop 0).take 1
private def rdBlkD : List (BitVec 32) := (rodecCode.drop 1).take 1
private def rdBlkB : List (BitVec 32) := (rodecCode.drop 3).take 5
private def rdBlkT : List (BitVec 32) := (rodecCode.drop 8).take 3
private def rdBlkX : List (BitVec 32) := (rodecCode.drop 11).take 1

shrincs_block rdSymP := symRun {} rdBlkP 0x1000#64 2
shrincs_block rdSymD := symRun {} rdBlkD 0x1000#64 2
shrincs_block rdSymB := symRun {} rdBlkB 0x1000#64 6
shrincs_block rdSymT := symRun {} rdBlkT 0x1000#64 4
shrincs_block rdSymX := symRun {} rdBlkX 0x1000#64 2

private theorem rdIndepP : allPcIndep rdBlkP = true := rfl
private theorem rdIndepD : allPcIndep rdBlkD = true := rfl
private theorem rdIndepB : allPcIndep rdBlkB = true := rfl
private theorem rdIndepT : allPcIndep rdBlkT = true := rfl
private theorem rdIndepX : allPcIndep rdBlkX = true := rfl
private theorem rdPresP : regFilePreserved [.x11] rdSymP.res.st.regs = true := rfl
private theorem rdPresD : regFilePreserved [.x12] rdSymD.res.st.regs = true := rfl
private theorem rdPresB : regFilePreserved [.x2, .x12, .x15] rdSymB.res.st.regs = true := rfl
private theorem rdPresT : regFilePreserved [.x11] rdSymT.res.st.regs = true := rfl
private theorem rdPresX : regFilePreserved [.x2] rdSymX.res.st.regs = true := rfl
private theorem rdMemNilP : rdSymP.res.st.mem = [] := rfl
private theorem rdMemNilD : rdSymD.res.st.mem = [] := rfl
private theorem rdMemNilB : rdSymB.res.st.mem = [] := rfl
private theorem rdMemNilX : rdSymX.res.st.mem = [] := rfl

/-- One stream byte: `lb a4, 0(sp)` and `[addi sp, andi, slli, or, bltz]` (`6` steps). -/
private theorem rd_byte {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (j : Nat) (hj : j < 400) (hpc : s.pc = R + 8#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffe70 + j))
    (hb : s.getByte (BitVec.ofNat 64 (0xfffe70 + j)) = lebBytes.getD j 0#8) :
    ∃ t, Steps image s 6 6 t ∧
      t.pc = (if BitVec.slt (sbyte j) 0#64 = true then R + 8#64 else R + 32#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffe70 + (j + 1)) ∧
      t.getReg .x12 = accStep (s.getReg .x12) j ∧
      RegsPreserved [.x2, .x12, .x14, .x15] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hf : fetch image s = some (.base (.LB .x14 .x2 0#12)) := by
    rw [CodeAt.fetch_at hcode 2 0x00010703#32 rfl s (by rw [hpc])]; rfl
  have haddr : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffe70 + j) := by
    rw [hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : accessValid (s.getReg .x2 + signExtend12 0#12) 1 = true := by
    rw [haddr]
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have hlb := Steps.of_lb hf hv
  set s1 := (s.setReg .x14 ((s.getByte (s.getReg .x2 + signExtend12 0#12)).signExtend 64)).setPC
    (s.pc + 4#64) with hs1
  have hs1pc : s1.pc = R + BitVec.ofNat 64 (4 * 3) := by
    show s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hs1_14 : s1.getReg .x14 = sbyte j := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr, hb]; rfl
  have hs1_ne : ∀ r, r ≠ .x14 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hst := symRun_reloc rdSymB rdIndepB (CodeAt.sub hcode 3 5 (by decide)) s1 hs1pc
    (by simp [Result.obligs, rdSymB.res, Oblig.all])
  set t := rdSymB.res.st.toState s1 (rdSymB.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 3)) - 0x1000#64)) with ht
  have hregB : RegsPreserved [.x2, .x12, .x15] s1 t := SymState.regsPreserved rdPresB s1 _
  refine ⟨t, Steps.of_eq (hlb.trans hst) (by simp [rdSymB.res]) (by simp [rdSymB.res]), ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymB.res, E.eval, CmpOp.eval, hs1_14]
    by_cases hc : BitVec.slt (sbyte j) 0#64 = true
    · simp only [hc, ↓reduceIte]; bv_omega
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]; bv_omega
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymB.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x2 (by decide), hsp, bv_ofNat_add, Nat.add_assoc]
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymB.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x12 (by decide), hs1_14]
    rfl
  · intro r hr
    rw [hregB r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs1_ne r (fun h => hr (by rw [h]; simp))]
  · intro a; rw [SymState.memEq_of_nil rdMemNilB s1 _ a, hs1_mem]

/-- The bytes of one dword, from stream offset `j` to its end `e`. -/
private theorem rd_bytes {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (e : Nat) (he : e ≤ 400) (hlast : BitVec.slt (sbyte (e - 1)) 0#64 = false) :
    ∀ n j (s : MachineState), j + n + 1 = e →
      (∀ j', j ≤ j' → j' + 1 < e → BitVec.slt (sbyte j') 0#64 = true) →
      s.pc = R + 8#64 → s.getReg .x2 = BitVec.ofNat 64 (0xfffe70 + j) →
      (∀ i, j ≤ i → i < e → s.getByte (BitVec.ofNat 64 (0xfffe70 + i)) = lebBytes.getD i 0#8) →
      ∃ t, Steps image s (6 * (n + 1)) (6 * (n + 1)) t ∧ t.pc = R + 32#64 ∧
        t.getReg .x2 = BitVec.ofNat 64 (0xfffe70 + e) ∧
        t.getReg .x12 = accFrom (s.getReg .x12) j (n + 1) ∧
        RegsPreserved [.x2, .x12, .x14, .x15] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro j s hje _ hpc hsp hbytes
    obtain ⟨t, hst, htpc, ht2, ht12, hreg, hmem⟩ :=
      rd_byte hcode s j (by omega) hpc hsp (hbytes j le_rfl (by omega))
    have hl : BitVec.slt (sbyte j) 0#64 = false := by rw [show j = e - 1 by omega]; exact hlast
    refine ⟨t, hst, by rw [htpc, hl]; rfl, by rw [ht2, show j + 1 = e by omega], by rw [ht12]; rfl, hreg, hmem⟩
  | succ n ih =>
    intro j s hje hmsb hpc hsp hbytes
    obtain ⟨t1, hst1, ht1pc, ht12, ht112, hreg1, hmem1⟩ :=
      rd_byte hcode s j (by omega) hpc hsp (hbytes j le_rfl (by omega))
    have ht1pc' : t1.pc = R + 8#64 := by rw [ht1pc, hmsb j le_rfl (by omega)]; rfl
    obtain ⟨t, hst, htpc, ht2, ht12', hreg, hmem⟩ := ih (j + 1) t1 (by omega)
      (fun j' h1 h2 => hmsb j' (by omega) h2) ht1pc' ht12
      (fun i h1 h2 => by rw [getByte_of_memEq hmem1]; exact hbytes i (by omega) h2)
    refine ⟨t, Steps.of_eq (hst1.trans hst) (by omega) (by omega), htpc, ht2, ?_,
      hreg1.trans hreg (fun _ h => h) (fun _ h => h), fun a => by rw [hmem a, hmem1 a]⟩
    rw [ht12', ht112]; rfl

/-- One dword: `li a2, 0`, its bytes, then `[sd, addi, bne]`. -/
private theorem rd_dword {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (d : Nat) (hd : d < 106) (s : MachineState) (hpc : s.pc = R + 4#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffe70 + lebOff d))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (0xfffcb0 + 8 * d))
    (hbytes : ∀ i, lebOff d ≤ i → i < 400 →
      s.getByte (BitVec.ofNat 64 (0xfffe70 + i)) = lebBytes.getD i 0#8) :
    ∃ t, Steps image s (4 + 6 * (lebOff (d + 1) - lebOff d)) (4 + 6 * (lebOff (d + 1) - lebOff d)) t ∧
      t.pc = (if d + 1 < 106 then R + 4#64 else R + 44#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffe70 + lebOff (d + 1)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (0xfffcb0 + 8 * (d + 1)) ∧
      t.getMem (BitVec.ofNat 64 (0xfffcb0 + 8 * d)) = rodataWord d ∧
      (∀ a, a ≠ BitVec.ofNat 64 (0xfffcb0 + 8 * d) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x11, .x12, .x14, .x15] s t := by
  obtain ⟨hlt, hle, hmsb, hlast, hval, hgap, hcont⟩ := dwOk_all d hd
  -- `li a2, 0`
  have hstD := symRun_reloc rdSymD rdIndepD (CodeAt.sub hcode 1 1 (by decide)) s
    (by rw [hpc]) (by simp [Result.obligs, rdSymD.res, Oblig.all])
  set s1 := rdSymD.res.st.toState s (rdSymD.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 1)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 8#64 := by
    rw [hs1, SymState.toState_pc]; simp only [rdSymD.res, E.eval]; bv_omega
  have hs1_12 : s1.getReg .x12 = 0#64 := by
    rw [hs1, SymState.toState_getReg]; simp [rdSymD.res, RegFile.get, E.eval]
  have hregD : RegsPreserved [.x12] s s1 := SymState.regsPreserved rdPresD s _
  have hmemD : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilD s _
  -- the bytes
  obtain ⟨s2, hstB, hs2pc, hs2_2, hs2_12, hregB, hmemB⟩ :=
    rd_bytes hcode (lebOff (d + 1)) hle hlast (lebOff (d + 1) - lebOff d - 1) (lebOff d) s1 (by omega)
      (fun j' h1 h2 => hmsb j' (List.mem_range'_1.mpr ⟨h1, by omega⟩)) hs1pc
      (by rw [hregD .x2 (by decide), hsp])
      (fun i h1 h2 => by rw [getByte_of_memEq hmemD]; exact hbytes i h1 (by omega))
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 (0xfffcb0 + 8 * d) := by
    rw [hregB .x11 (by decide), hregD .x11 (by decide), ha1]
  -- `[sd a2, 0(a1); addi a1, a1, 8; bne a1, sp, rodec_dw]`
  have hstT := symRun_reloc rdSymT rdIndepT (CodeAt.sub hcode 8 3 (by decide)) s2
    (by rw [hs2pc]) (by
      simp only [Result.obligs, rdSymT.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2_11, BitVec.add_zero]
      apply accessValid_of_nat
      · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
      · rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  set t := rdSymT.res.st.toState s2 (rdSymT.res.pc.eval s2 + ((R + BitVec.ofNat 64 (4 * 8)) - 0x1000#64)) with ht
  have hregT : RegsPreserved [.x11] s2 t := SymState.regsPreserved rdPresT s2 _
  have ht11 : t.getReg .x11 = BitVec.ofNat 64 (0xfffcb0 + 8 * (d + 1)) := by
    rw [ht, SymState.toState_getReg]
    simp only [rdSymT.res, RegFile.get, E.eval, BinOp.eval, hs2_11, bv_ofNat_add]
    congr 1
  have ht2 : t.getReg .x2 = BitVec.ofNat 64 (0xfffe70 + lebOff (d + 1)) := by
    rw [hregT .x2 (by decide), hs2_2]
  refine ⟨t, Steps.of_eq ((hstD.trans hstB).trans hstT) (by simp [rdSymD.res, rdSymT.res]; omega)
    (by simp [rdSymD.res, rdSymT.res]; omega), ?_, ht2, ht11, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymT.res, E.eval, CmpOp.eval, BinOp.eval, hs2_11, hs2_2, bv_ofNat_add]
    by_cases hc : d + 1 < 106
    · have hne : BitVec.ofNat 64 (0xfffcb0 + 8 * d + 8) ≠ BitVec.ofNat 64 (0xfffe70 + lebOff (d + 1)) := by
        intro h; have h' := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'
        exact hcont.mp hc (by omega)
      simp only [hne, hc, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]; bv_omega
    · have heq : BitVec.ofNat 64 (0xfffcb0 + 8 * d + 8) = BitVec.ofNat 64 (0xfffe70 + lebOff (d + 1)) := by
        congr 1; by_contra h; exact hc (hcont.mpr (by omega))
      simp only [heq, hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
  · rw [ht, SymState.toState_getMem]
    simp only [rdSymT.res, memEval, Addr.eval, E.eval, hs2_11, BitVec.add_zero, ↓reduceIte]
    rw [hs2_12, hs1_12, show lebOff (d + 1) - lebOff d - 1 + 1 = lebOff (d + 1) - lebOff d by omega, hval]
  · intro a ha
    rw [ht, SymState.toState_getMem]
    simp only [rdSymT.res, memEval, Addr.eval, E.eval, hs2_11, BitVec.add_zero, ha, ↓reduceIte]
    rw [hmemB a, hmemD a]
  · exact (RegsPreserved.trans (c := [.x2, .x11, .x12, .x14, .x15]) hregD hregB (by decide) (by decide)).trans
      hregT (by decide) (by decide)

private theorem dw_addr_ne {k d : Nat} (hk : k ≠ d) (hd : d < 106) (hk' : k < 106) :
    BitVec.ofNat 64 (0xfffcb0 + 8 * k) ≠ BitVec.ofNat 64 (0xfffcb0 + 8 * d) := by
  intro h; have h' := congrArg BitVec.toNat h
  rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'; omega

/-- Dwords `d .. 105`. -/
private theorem rd_loop {image : Image} {R : Word} (hcode : CodeAt image R rodecCode) :
    ∀ n d (s : MachineState), d + n = 105 → s.pc = R + 4#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffe70 + lebOff d) →
      s.getReg .x11 = BitVec.ofNat 64 (0xfffcb0 + 8 * d) →
      (∀ k < d, s.getMem (BitVec.ofNat 64 (0xfffcb0 + 8 * k)) = rodataWord k) →
      (∀ i, lebOff d ≤ i → i < 400 →
        s.getByte (BitVec.ofNat 64 (0xfffe70 + i)) = lebBytes.getD i 0#8) →
      ∃ t, Steps image s (4 * (n + 1) + 6 * (400 - lebOff d)) (4 * (n + 1) + 6 * (400 - lebOff d)) t ∧
        t.pc = R + 44#64 ∧ t.getReg .x2 = BitVec.ofNat 64 (0xfffe70 + 400) ∧
        (∀ k < 106, t.getMem (BitVec.ofNat 64 (0xfffcb0 + 8 * k)) = rodataWord k) ∧
        (∀ a : Word, a.toNat < 0xfffcb0 → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2, .x11, .x12, .x14, .x15] s t := by
  intro n
  induction n with
  | zero =>
    intro d s hdn hpc hsp ha1 hwords hbytes
    obtain rfl : d = 105 := by omega
    obtain ⟨t, hst, htpc, ht2, _, htw, htm, hreg⟩ := rd_dword hcode 105 (by decide) s hpc hsp ha1 hbytes
    refine ⟨t, Steps.of_eq hst (by rw [lebOff_105, lebOff_106]) (by rw [lebOff_105, lebOff_106]),
      by rw [htpc]; rfl, by rw [ht2, lebOff_106], ?_, ?_, hreg⟩
    · intro k hk
      by_cases hk5 : k = 105
      · rw [hk5]; exact htw
      · rw [htm _ (dw_addr_ne hk5 (by decide) hk)]; exact hwords k (by omega)
    · intro a ha
      exact htm a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
  | succ n ih =>
    intro d s hdn hpc hsp ha1 hwords hbytes
    obtain ⟨hlt, hle, _, _, _, hgap, _⟩ := dwOk_all d (by omega)
    obtain ⟨t1, hst1, ht1pc, ht12, ht111, ht1w, ht1m, hreg1⟩ := rd_dword hcode d (by omega) s hpc hsp ha1 hbytes
    have ht1pc' : t1.pc = R + 4#64 := by rw [ht1pc, if_pos (by omega)]
    obtain ⟨t, hst, htpc, ht2, htw, htm, hreg⟩ := ih (d + 1) t1 (by omega) ht1pc' ht12 ht111
      (fun k hk => by
        by_cases hkd : k = d
        · rw [hkd]; exact ht1w
        · rw [ht1m _ (dw_addr_ne hkd (by omega) (by omega))]; exact hwords k (by omega))
      (fun i h1 h2 => by
        unfold MachineState.getByte
        rw [ht1m _ (fun h => by
          have h' := congrArg BitVec.toNat h
          rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'
          omega)]
        exact hbytes i (by omega) h2)
    refine ⟨t, Steps.of_eq (hst1.trans hst) (by omega) (by omega), htpc, ht2, htw, fun a ha => ?_,
      hreg1.trans hreg (fun _ h => h) (fun _ h => h)⟩
    rw [htm a ha, ht1m a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)]

/-- `rodec` from its entry `R` to `R + 48` (`2826` steps): `sp = DATA_BASE`, `RodataAtS`, memory below
`DATA_BASE` unchanged, only `sp`, `a1`, `a2`, `a4`, `a5` written. -/
theorem rd_run {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (hpc : s.pc = R) (hsp : s.getReg .x2 = 0xfffe70#64) (hleb : LebAt s) :
    ∃ t, Steps image s 2826 2826 t ∧ t.pc = R + 48#64 ∧ t.getReg .x2 = DATA_BASE ∧ RodataAtS t ∧
      (∀ a : Word, a.toNat < 0xfffcb0 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x11, .x12, .x14, .x15] s t := by
  -- `addi a1, sp, -448`
  have hstP := symRun_reloc rdSymP rdIndepP (CodeAt.sub hcode 0 1 (by decide)) s
    (by rw [hpc]; exact (BitVec.add_zero R).symm) (by simp [Result.obligs, rdSymP.res, Oblig.all])
  set s1 := rdSymP.res.st.toState s (rdSymP.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 4#64 := by
    rw [hs1, SymState.toState_pc]; simp only [rdSymP.res, E.eval]; bv_omega
  have hregP : RegsPreserved [.x11] s s1 := SymState.regsPreserved rdPresP s _
  have hmemP : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilP s _
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 (0xfffcb0 + 8 * 0) := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, hsp]; rfl
  obtain ⟨s2, hstL, hs2pc, hs2_2, hs2w, hs2m, hregL⟩ := rd_loop hcode 105 0 s1 rfl hs1pc
    (by rw [hregP .x2 (by decide), hsp]; rfl) hs1_11 (fun k hk => absurd hk (Nat.not_lt_zero k))
    (fun i _ h2 => by rw [getByte_of_memEq hmemP]; exact hleb i h2)
  -- `addi sp, sp, -848`
  have hstX := symRun_reloc rdSymX rdIndepX (CodeAt.sub hcode 11 1 (by decide)) s2
    (by rw [hs2pc]) (by simp [Result.obligs, rdSymX.res, Oblig.all])
  set t := rdSymX.res.st.toState s2 (rdSymX.res.pc.eval s2 + ((R + BitVec.ofNat 64 (4 * 11)) - 0x1000#64)) with ht
  have hregX : RegsPreserved [.x2] s2 t := SymState.regsPreserved rdPresX s2 _
  have hmemX : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil rdMemNilX s2 _
  refine ⟨t, Steps.of_eq ((hstP.trans hstL).trans hstX) (by simp [rdSymP.res, rdSymX.res, show lebOff 0 = 0 from rfl])
    (by simp [rdSymP.res, rdSymX.res, show lebOff 0 = 0 from rfl]), ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]; simp only [rdSymX.res, E.eval]; bv_omega
  · rw [ht, SymState.toState_getReg]; simp only [rdSymX.res, RegFile.get, E.eval, BinOp.eval, hs2_2]; rfl
  · exact rodataAtS_of_words fun k hk => by rw [hmemX]; exact hs2w k hk
  · intro a ha; rw [hmemX, hs2m a ha, hmemP]
  · exact (RegsPreserved.trans (c := [.x2, .x11, .x12, .x14, .x15]) hregP hregL (by decide) (by decide)).trans
      hregX (by decide) (by decide)


/-! ### Verify's stream `lebBytesV` (320 B at `0xfffec0`)

The same decoder with `addi a1, sp, -512`; the stream carries the sign-only dwords as `0`, so the decoded
table satisfies `RodataAt` (not `RodataAtS`). -/

/-- Stream offset of dword `d` (`lebOffV 106 = 320`). -/
def lebOffsV : List Nat := [
  0, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24,
  25, 26, 27, 28, 29, 30, 32, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47,
  48, 49, 50, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 71,
  72, 73, 74, 75, 77, 87, 95, 105, 111, 119, 128, 137, 146, 155, 160, 169, 173, 182, 185, 186,
  187, 196, 198, 207, 209, 214, 215, 216, 217, 226, 231, 240, 245, 254, 258, 267, 269, 270, 271, 280,
  288, 297, 305, 314, 318, 319, 320
]

def lebOffV (d : Nat) : Nat := lebOffsV.getD d 0

/-- The dwords verify's stream decodes to: `rodataWord` with the sign-only dwords (`roSignOnly`) as `0`. -/
def rodataWordV (k : Nat) : Word := if roSignOnly k then 0#64 else rodataWord k

/-- The stream sits at `0xfffec0` (verify's `dataBase`). -/
def LebAtV (s : MachineState) : Prop :=
  ∀ i < 320, s.getByte (BitVec.ofNat 64 (0xfffec0 + i)) = lebBytesV.getD i 0#8

/-- Stream byte `j` as `lb` loads it. -/
def sbyteV (j : Nat) : Word := (lebBytesV.getD j 0#8).signExtend 64

/-- One `andi`/`slli`/`or` round. -/
def accStepV (acc : Word) (j : Nat) : Word := (acc <<< 7) ||| (sbyteV j &&& 127#64)

/-- `accStepV` over stream bytes `j .. j + n - 1`. -/
def accFromV (acc : Word) (j : Nat) : Nat → Word
  | 0 => acc
  | n + 1 => accFromV (accStepV acc j) (j + 1) n

/-- Dword `d`: continuation bits, decoded value, output below the unread stream, exit test. -/
abbrev DwOkV (d : Nat) : Prop :=
  lebOffV d < lebOffV (d + 1) ∧ lebOffV (d + 1) ≤ 320 ∧
  (∀ j ∈ List.range' (lebOffV d) (lebOffV (d + 1) - lebOffV d - 1), BitVec.slt (sbyteV j) 0#64 = true) ∧
  BitVec.slt (sbyteV (lebOffV (d + 1) - 1)) 0#64 = false ∧
  accFromV 0#64 (lebOffV d) (lebOffV (d + 1) - lebOffV d) = rodataWordV d ∧
  0xfffcb0 + 8 * (d + 1) ≤ 0xfffec0 + lebOffV (d + 1) ∧
  (d + 1 < 106 ↔ 0xfffcb0 + 8 * (d + 1) ≠ 0xfffec0 + lebOffV (d + 1))

theorem dwOk_allV : ∀ d < 106, DwOkV d := by decide +kernel

theorem lebOff_105V : lebOffV 105 = 319 := by decide
theorem lebOff_106V : lebOffV 106 = 320 := by decide

/-! #### Memory helpers -/

theorem LebAtV.of_getMem_eq {s t : MachineState} (h : LebAtV s)
    (heq : ∀ a : Word, 0xfffec0 ≤ a.toNat → t.getMem a = s.getMem a) : LebAtV t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem LebAtV.of_writeBytesAsWords (s : MachineState) (hlen : lebBytesV.length = 320) :
    LebAtV (s.writeBytesAsWords 0xfffec0#64 lebBytesV) := by
  intro i hi
  have h := getByte_writeBytesAsWords_eq s 0xfffec0#64 lebBytesV (by decide) (by rw [hlen]; decide) i (by omega)
  rw [show (0xfffec0#64 : Word) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfffec0 + i) from bv_ofNat_add _ _] at h
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem LebAtV.writeBytesAsWords_below {s : MachineState} (h : LebAtV s)
    (base : Word) (bs : List (BitVec 8)) (hb : base.toNat + bs.length ≤ 0xfffec0) :
    LebAtV (s.writeBytesAsWords base bs) := by
  refine h.of_getMem_eq fun a ha => getMem_writeBytesAsWords_ne s base bs a fun k hk heq => ?_
  have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)] at h1; omega

theorem LebAtV.setReg {s : MachineState} (h : LebAtV s) (r : Reg) (v : Word) : LebAtV (s.setReg r v) :=
  h.of_getMem_eq fun _ _ => MachineState.getMem_setReg

/-- `RodataAt` from the `106` decoded dwords. -/
theorem rodataAt_of_wordsV {t : MachineState}
    (h : ∀ k < 106, t.getMem (BitVec.ofNat 64 (0xfffcb0 + 8 * k)) = rodataWordV k) : RodataAt t := by
  intro i hi hk
  have hb : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have h1 := getByte_aligned_eq t DATA_BASE (by rw [DATA_BASE_toNat]; decide) (i / 8) (i % 8) hb
    (by rw [DATA_BASE_toNat]; unfold RODATA_LO; omega)
  have haddr : BitVec.ofNat 64 (DATA_BASE.toNat + (8 * (i / 8) + i % 8)) = DATA_BASE + BitVec.ofNat 64 i := by
    rw [DATA_BASE_toNat, show 8 * (i / 8) + i % 8 = i by omega]
    exact (bv_ofNat_add _ _).symm
  have hw : DATA_BASE + BitVec.ofNat 64 (8 * (i / 8)) = BitVec.ofNat 64 (0xfffcb0 + 8 * (i / 8)) :=
    bv_ofNat_add _ _
  rw [haddr, hw, h (i / 8) (by omega), show rodataWordV (i / 8) = rodataWord (i / 8) by
    simp [rodataWordV, hk]] at h1
  rw [h1]
  unfold rodataWord
  rw [extractByte_bytesToWordLE _ _ hb, List.getElem?_take_of_lt hb, List.getElem?_drop,
    List.getD_eq_getElem?_getD, show 8 * (i / 8) + i % 8 = i by omega]
  rfl

/-! #### Verify's `12` words and their blocks -/

def rodecCodeV : List (BitVec 32) := [
  0xdf010593#32, 0x00000613#32, 0x00010703#32, 0x00110113#32, 0x07f77793#32, 0x00761613#32,
  0x00f66633#32, 0xfe0746e3#32, 0x00c5b023#32, 0x00858593#32, 0xfc259ee3#32, 0xcb010113#32
]

private def rdBlkPV : List (BitVec 32) := (rodecCodeV.drop 0).take 1
private def rdBlkDV : List (BitVec 32) := (rodecCodeV.drop 1).take 1
private def rdBlkBV : List (BitVec 32) := (rodecCodeV.drop 3).take 5
private def rdBlkTV : List (BitVec 32) := (rodecCodeV.drop 8).take 3
private def rdBlkXV : List (BitVec 32) := (rodecCodeV.drop 11).take 1

shrincs_block rdSymPV := symRun {} rdBlkPV 0x1000#64 2
shrincs_block rdSymDV := symRun {} rdBlkDV 0x1000#64 2
shrincs_block rdSymBV := symRun {} rdBlkBV 0x1000#64 6
shrincs_block rdSymTV := symRun {} rdBlkTV 0x1000#64 4
shrincs_block rdSymXV := symRun {} rdBlkXV 0x1000#64 2

private theorem rdIndepPV : allPcIndep rdBlkPV = true := rfl
private theorem rdIndepDV : allPcIndep rdBlkDV = true := rfl
private theorem rdIndepBV : allPcIndep rdBlkBV = true := rfl
private theorem rdIndepTV : allPcIndep rdBlkTV = true := rfl
private theorem rdIndepXV : allPcIndep rdBlkXV = true := rfl
private theorem rdPresPV : regFilePreserved [.x11] rdSymPV.res.st.regs = true := rfl
private theorem rdPresDV : regFilePreserved [.x12] rdSymDV.res.st.regs = true := rfl
private theorem rdPresBV : regFilePreserved [.x2, .x12, .x15] rdSymBV.res.st.regs = true := rfl
private theorem rdPresTV : regFilePreserved [.x11] rdSymTV.res.st.regs = true := rfl
private theorem rdPresXV : regFilePreserved [.x2] rdSymXV.res.st.regs = true := rfl
private theorem rdMemNilPV : rdSymPV.res.st.mem = [] := rfl
private theorem rdMemNilDV : rdSymDV.res.st.mem = [] := rfl
private theorem rdMemNilBV : rdSymBV.res.st.mem = [] := rfl
private theorem rdMemNilXV : rdSymXV.res.st.mem = [] := rfl

/-- One stream byte: `lb a4, 0(sp)` and `[addi sp, andi, slli, or, bltz]` (`6` steps). -/
private theorem rd_byteV {image : Image} {R : Word} (hcode : CodeAt image R rodecCodeV)
    (s : MachineState) (j : Nat) (hj : j < 320) (hpc : s.pc = R + 8#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffec0 + j))
    (hb : s.getByte (BitVec.ofNat 64 (0xfffec0 + j)) = lebBytesV.getD j 0#8) :
    ∃ t, Steps image s 6 6 t ∧
      t.pc = (if BitVec.slt (sbyteV j) 0#64 = true then R + 8#64 else R + 32#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffec0 + (j + 1)) ∧
      t.getReg .x12 = accStepV (s.getReg .x12) j ∧
      RegsPreserved [.x2, .x12, .x14, .x15] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hf : fetch image s = some (.base (.LB .x14 .x2 0#12)) := by
    rw [CodeAt.fetch_at hcode 2 0x00010703#32 rfl s (by rw [hpc])]; rfl
  have haddr : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffec0 + j) := by
    rw [hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : accessValid (s.getReg .x2 + signExtend12 0#12) 1 = true := by
    rw [haddr]
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have hlb := Steps.of_lb hf hv
  set s1 := (s.setReg .x14 ((s.getByte (s.getReg .x2 + signExtend12 0#12)).signExtend 64)).setPC
    (s.pc + 4#64) with hs1
  have hs1pc : s1.pc = R + BitVec.ofNat 64 (4 * 3) := by
    show s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hs1_14 : s1.getReg .x14 = sbyteV j := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr, hb]; rfl
  have hs1_ne : ∀ r, r ≠ .x14 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hst := symRun_reloc rdSymBV rdIndepBV (CodeAt.sub hcode 3 5 (by decide)) s1 hs1pc
    (by simp [Result.obligs, rdSymBV.res, Oblig.all])
  set t := rdSymBV.res.st.toState s1 (rdSymBV.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 3)) - 0x1000#64)) with ht
  have hregB : RegsPreserved [.x2, .x12, .x15] s1 t := SymState.regsPreserved rdPresBV s1 _
  refine ⟨t, Steps.of_eq (hlb.trans hst) (by simp [rdSymBV.res]) (by simp [rdSymBV.res]), ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymBV.res, E.eval, CmpOp.eval, hs1_14]
    by_cases hc : BitVec.slt (sbyteV j) 0#64 = true
    · simp only [hc, ↓reduceIte]; bv_omega
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]; bv_omega
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymBV.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x2 (by decide), hsp, bv_ofNat_add, Nat.add_assoc]
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymBV.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x12 (by decide), hs1_14]
    rfl
  · intro r hr
    rw [hregB r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs1_ne r (fun h => hr (by rw [h]; simp))]
  · intro a; rw [SymState.memEq_of_nil rdMemNilBV s1 _ a, hs1_mem]

/-- The bytes of one dword, from stream offset `j` to its end `e`. -/
private theorem rd_bytesV {image : Image} {R : Word} (hcode : CodeAt image R rodecCodeV)
    (e : Nat) (he : e ≤ 320) (hlast : BitVec.slt (sbyteV (e - 1)) 0#64 = false) :
    ∀ n j (s : MachineState), j + n + 1 = e →
      (∀ j', j ≤ j' → j' + 1 < e → BitVec.slt (sbyteV j') 0#64 = true) →
      s.pc = R + 8#64 → s.getReg .x2 = BitVec.ofNat 64 (0xfffec0 + j) →
      (∀ i, j ≤ i → i < e → s.getByte (BitVec.ofNat 64 (0xfffec0 + i)) = lebBytesV.getD i 0#8) →
      ∃ t, Steps image s (6 * (n + 1)) (6 * (n + 1)) t ∧ t.pc = R + 32#64 ∧
        t.getReg .x2 = BitVec.ofNat 64 (0xfffec0 + e) ∧
        t.getReg .x12 = accFromV (s.getReg .x12) j (n + 1) ∧
        RegsPreserved [.x2, .x12, .x14, .x15] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro j s hje _ hpc hsp hbytes
    obtain ⟨t, hst, htpc, ht2, ht12, hreg, hmem⟩ :=
      rd_byteV hcode s j (by omega) hpc hsp (hbytes j le_rfl (by omega))
    have hl : BitVec.slt (sbyteV j) 0#64 = false := by rw [show j = e - 1 by omega]; exact hlast
    refine ⟨t, hst, by rw [htpc, hl]; rfl, by rw [ht2, show j + 1 = e by omega], by rw [ht12]; rfl, hreg, hmem⟩
  | succ n ih =>
    intro j s hje hmsb hpc hsp hbytes
    obtain ⟨t1, hst1, ht1pc, ht12, ht112, hreg1, hmem1⟩ :=
      rd_byteV hcode s j (by omega) hpc hsp (hbytes j le_rfl (by omega))
    have ht1pc' : t1.pc = R + 8#64 := by rw [ht1pc, hmsb j le_rfl (by omega)]; rfl
    obtain ⟨t, hst, htpc, ht2, ht12', hreg, hmem⟩ := ih (j + 1) t1 (by omega)
      (fun j' h1 h2 => hmsb j' (by omega) h2) ht1pc' ht12
      (fun i h1 h2 => by rw [getByte_of_memEq hmem1]; exact hbytes i (by omega) h2)
    refine ⟨t, Steps.of_eq (hst1.trans hst) (by omega) (by omega), htpc, ht2, ?_,
      hreg1.trans hreg (fun _ h => h) (fun _ h => h), fun a => by rw [hmem a, hmem1 a]⟩
    rw [ht12', ht112]; rfl

/-- One dword: `li a2, 0`, its bytes, then `[sd, addi, bne]`. -/
private theorem rd_dwordV {image : Image} {R : Word} (hcode : CodeAt image R rodecCodeV)
    (d : Nat) (hd : d < 106) (s : MachineState) (hpc : s.pc = R + 4#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffec0 + lebOffV d))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (0xfffcb0 + 8 * d))
    (hbytes : ∀ i, lebOffV d ≤ i → i < 320 →
      s.getByte (BitVec.ofNat 64 (0xfffec0 + i)) = lebBytesV.getD i 0#8) :
    ∃ t, Steps image s (4 + 6 * (lebOffV (d + 1) - lebOffV d)) (4 + 6 * (lebOffV (d + 1) - lebOffV d)) t ∧
      t.pc = (if d + 1 < 106 then R + 4#64 else R + 44#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffec0 + lebOffV (d + 1)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (0xfffcb0 + 8 * (d + 1)) ∧
      t.getMem (BitVec.ofNat 64 (0xfffcb0 + 8 * d)) = rodataWordV d ∧
      (∀ a, a ≠ BitVec.ofNat 64 (0xfffcb0 + 8 * d) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x11, .x12, .x14, .x15] s t := by
  obtain ⟨hlt, hle, hmsb, hlast, hval, hgap, hcont⟩ := dwOk_allV d hd
  -- `li a2, 0`
  have hstD := symRun_reloc rdSymDV rdIndepDV (CodeAt.sub hcode 1 1 (by decide)) s
    (by rw [hpc]) (by simp [Result.obligs, rdSymDV.res, Oblig.all])
  set s1 := rdSymDV.res.st.toState s (rdSymDV.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 1)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 8#64 := by
    rw [hs1, SymState.toState_pc]; simp only [rdSymDV.res, E.eval]; bv_omega
  have hs1_12 : s1.getReg .x12 = 0#64 := by
    rw [hs1, SymState.toState_getReg]; simp [rdSymDV.res, RegFile.get, E.eval]
  have hregD : RegsPreserved [.x12] s s1 := SymState.regsPreserved rdPresDV s _
  have hmemD : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilDV s _
  -- the bytes
  obtain ⟨s2, hstB, hs2pc, hs2_2, hs2_12, hregB, hmemB⟩ :=
    rd_bytesV hcode (lebOffV (d + 1)) hle hlast (lebOffV (d + 1) - lebOffV d - 1) (lebOffV d) s1 (by omega)
      (fun j' h1 h2 => hmsb j' (List.mem_range'_1.mpr ⟨h1, by omega⟩)) hs1pc
      (by rw [hregD .x2 (by decide), hsp])
      (fun i h1 h2 => by rw [getByte_of_memEq hmemD]; exact hbytes i h1 (by omega))
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 (0xfffcb0 + 8 * d) := by
    rw [hregB .x11 (by decide), hregD .x11 (by decide), ha1]
  -- `[sd a2, 0(a1); addi a1, a1, 8; bne a1, sp, rodec_dw]`
  have hstT := symRun_reloc rdSymTV rdIndepTV (CodeAt.sub hcode 8 3 (by decide)) s2
    (by rw [hs2pc]) (by
      simp only [Result.obligs, rdSymTV.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2_11, BitVec.add_zero]
      apply accessValid_of_nat
      · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
      · rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  set t := rdSymTV.res.st.toState s2 (rdSymTV.res.pc.eval s2 + ((R + BitVec.ofNat 64 (4 * 8)) - 0x1000#64)) with ht
  have hregT : RegsPreserved [.x11] s2 t := SymState.regsPreserved rdPresTV s2 _
  have ht11 : t.getReg .x11 = BitVec.ofNat 64 (0xfffcb0 + 8 * (d + 1)) := by
    rw [ht, SymState.toState_getReg]
    simp only [rdSymTV.res, RegFile.get, E.eval, BinOp.eval, hs2_11, bv_ofNat_add]
    congr 1
  have ht2 : t.getReg .x2 = BitVec.ofNat 64 (0xfffec0 + lebOffV (d + 1)) := by
    rw [hregT .x2 (by decide), hs2_2]
  refine ⟨t, Steps.of_eq ((hstD.trans hstB).trans hstT) (by simp [rdSymDV.res, rdSymTV.res]; omega)
    (by simp [rdSymDV.res, rdSymTV.res]; omega), ?_, ht2, ht11, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymTV.res, E.eval, CmpOp.eval, BinOp.eval, hs2_11, hs2_2, bv_ofNat_add]
    by_cases hc : d + 1 < 106
    · have hne : BitVec.ofNat 64 (0xfffcb0 + 8 * d + 8) ≠ BitVec.ofNat 64 (0xfffec0 + lebOffV (d + 1)) := by
        intro h; have h' := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'
        exact hcont.mp hc (by omega)
      simp only [hne, hc, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]; bv_omega
    · have heq : BitVec.ofNat 64 (0xfffcb0 + 8 * d + 8) = BitVec.ofNat 64 (0xfffec0 + lebOffV (d + 1)) := by
        congr 1; by_contra h; exact hc (hcont.mpr (by omega))
      simp only [heq, hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
  · rw [ht, SymState.toState_getMem]
    simp only [rdSymTV.res, memEval, Addr.eval, E.eval, hs2_11, BitVec.add_zero, ↓reduceIte]
    rw [hs2_12, hs1_12, show lebOffV (d + 1) - lebOffV d - 1 + 1 = lebOffV (d + 1) - lebOffV d by omega, hval]
  · intro a ha
    rw [ht, SymState.toState_getMem]
    simp only [rdSymTV.res, memEval, Addr.eval, E.eval, hs2_11, BitVec.add_zero, ha, ↓reduceIte]
    rw [hmemB a, hmemD a]
  · exact (RegsPreserved.trans (c := [.x2, .x11, .x12, .x14, .x15]) hregD hregB (by decide) (by decide)).trans
      hregT (by decide) (by decide)

private theorem dw_addr_neV {k d : Nat} (hk : k ≠ d) (hd : d < 106) (hk' : k < 106) :
    BitVec.ofNat 64 (0xfffcb0 + 8 * k) ≠ BitVec.ofNat 64 (0xfffcb0 + 8 * d) := by
  intro h; have h' := congrArg BitVec.toNat h
  rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'; omega

/-- Dwords `d .. 105`. -/
private theorem rd_loopV {image : Image} {R : Word} (hcode : CodeAt image R rodecCodeV) :
    ∀ n d (s : MachineState), d + n = 105 → s.pc = R + 4#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffec0 + lebOffV d) →
      s.getReg .x11 = BitVec.ofNat 64 (0xfffcb0 + 8 * d) →
      (∀ k < d, s.getMem (BitVec.ofNat 64 (0xfffcb0 + 8 * k)) = rodataWordV k) →
      (∀ i, lebOffV d ≤ i → i < 320 →
        s.getByte (BitVec.ofNat 64 (0xfffec0 + i)) = lebBytesV.getD i 0#8) →
      ∃ t, Steps image s (4 * (n + 1) + 6 * (320 - lebOffV d)) (4 * (n + 1) + 6 * (320 - lebOffV d)) t ∧
        t.pc = R + 44#64 ∧ t.getReg .x2 = BitVec.ofNat 64 (0xfffec0 + 320) ∧
        (∀ k < 106, t.getMem (BitVec.ofNat 64 (0xfffcb0 + 8 * k)) = rodataWordV k) ∧
        (∀ a : Word, a.toNat < 0xfffcb0 → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2, .x11, .x12, .x14, .x15] s t := by
  intro n
  induction n with
  | zero =>
    intro d s hdn hpc hsp ha1 hwords hbytes
    obtain rfl : d = 105 := by omega
    obtain ⟨t, hst, htpc, ht2, _, htw, htm, hreg⟩ := rd_dwordV hcode 105 (by decide) s hpc hsp ha1 hbytes
    refine ⟨t, Steps.of_eq hst (by rw [lebOff_105V, lebOff_106V]) (by rw [lebOff_105V, lebOff_106V]),
      by rw [htpc]; rfl, by rw [ht2, lebOff_106V], ?_, ?_, hreg⟩
    · intro k hk
      by_cases hk5 : k = 105
      · rw [hk5]; exact htw
      · rw [htm _ (dw_addr_neV hk5 (by decide) hk)]; exact hwords k (by omega)
    · intro a ha
      exact htm a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
  | succ n ih =>
    intro d s hdn hpc hsp ha1 hwords hbytes
    obtain ⟨hlt, hle, _, _, _, hgap, _⟩ := dwOk_allV d (by omega)
    obtain ⟨t1, hst1, ht1pc, ht12, ht111, ht1w, ht1m, hreg1⟩ := rd_dwordV hcode d (by omega) s hpc hsp ha1 hbytes
    have ht1pc' : t1.pc = R + 4#64 := by rw [ht1pc, if_pos (by omega)]
    obtain ⟨t, hst, htpc, ht2, htw, htm, hreg⟩ := ih (d + 1) t1 (by omega) ht1pc' ht12 ht111
      (fun k hk => by
        by_cases hkd : k = d
        · rw [hkd]; exact ht1w
        · rw [ht1m _ (dw_addr_neV hkd (by omega) (by omega))]; exact hwords k (by omega))
      (fun i h1 h2 => by
        unfold MachineState.getByte
        rw [ht1m _ (fun h => by
          have h' := congrArg BitVec.toNat h
          rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'
          omega)]
        exact hbytes i (by omega) h2)
    refine ⟨t, Steps.of_eq (hst1.trans hst) (by omega) (by omega), htpc, ht2, htw, fun a ha => ?_,
      hreg1.trans hreg (fun _ h => h) (fun _ h => h)⟩
    rw [htm a ha, ht1m a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)]

/-- `rodec` from its entry `R` to `R + 48` (`2346` steps): `sp = DATA_BASE`, `RodataAt`, memory below
`DATA_BASE` unchanged, only `sp`, `a1`, `a2`, `a4`, `a5` written. -/
theorem rd_runV {image : Image} {R : Word} (hcode : CodeAt image R rodecCodeV)
    (s : MachineState) (hpc : s.pc = R) (hsp : s.getReg .x2 = 0xfffec0#64) (hleb : LebAtV s) :
    ∃ t, Steps image s 2346 2346 t ∧ t.pc = R + 48#64 ∧ t.getReg .x2 = DATA_BASE ∧ RodataAt t ∧
      (∀ a : Word, a.toNat < 0xfffcb0 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x11, .x12, .x14, .x15] s t := by
  -- `addi a1, sp, -512`
  have hstP := symRun_reloc rdSymPV rdIndepPV (CodeAt.sub hcode 0 1 (by decide)) s
    (by rw [hpc]; exact (BitVec.add_zero R).symm) (by simp [Result.obligs, rdSymPV.res, Oblig.all])
  set s1 := rdSymPV.res.st.toState s (rdSymPV.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 4#64 := by
    rw [hs1, SymState.toState_pc]; simp only [rdSymPV.res, E.eval]; bv_omega
  have hregP : RegsPreserved [.x11] s s1 := SymState.regsPreserved rdPresPV s _
  have hmemP : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilPV s _
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 (0xfffcb0 + 8 * 0) := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymPV.res, RegFile.get, E.eval, BinOp.eval, hsp]; rfl
  obtain ⟨s2, hstL, hs2pc, hs2_2, hs2w, hs2m, hregL⟩ := rd_loopV hcode 105 0 s1 rfl hs1pc
    (by rw [hregP .x2 (by decide), hsp]; rfl) hs1_11 (fun k hk => absurd hk (Nat.not_lt_zero k))
    (fun i _ h2 => by rw [getByte_of_memEq hmemP]; exact hleb i h2)
  -- `addi sp, sp, -848`
  have hstX := symRun_reloc rdSymXV rdIndepXV (CodeAt.sub hcode 11 1 (by decide)) s2
    (by rw [hs2pc]) (by simp [Result.obligs, rdSymXV.res, Oblig.all])
  set t := rdSymXV.res.st.toState s2 (rdSymXV.res.pc.eval s2 + ((R + BitVec.ofNat 64 (4 * 11)) - 0x1000#64)) with ht
  have hregX : RegsPreserved [.x2] s2 t := SymState.regsPreserved rdPresXV s2 _
  have hmemX : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil rdMemNilXV s2 _
  refine ⟨t, Steps.of_eq ((hstP.trans hstL).trans hstX) (by simp [rdSymPV.res, rdSymXV.res, show lebOffV 0 = 0 from rfl])
    (by simp [rdSymPV.res, rdSymXV.res, show lebOffV 0 = 0 from rfl]), ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]; simp only [rdSymXV.res, E.eval]; bv_omega
  · rw [ht, SymState.toState_getReg]; simp only [rdSymXV.res, RegFile.get, E.eval, BinOp.eval, hs2_2]; rfl
  · exact rodataAt_of_wordsV fun k hk => by rw [hmemX]; exact hs2w k hk
  · intro a ha; rw [hmemX, hs2m a ha, hmemP]
  · exact (RegsPreserved.trans (c := [.x2, .x11, .x12, .x14, .x15]) hregP hregL (by decide) (by decide)).trans
      hregX (by decide) (by decide)


/-! ### The two images

`rodec` is appended to both images (sign `0x2960`, verify `0x23a8`). Sign follows it with
`lui gp, 0x1; addi gp, gp, 2047; j gc_tb` (`gc_tb` builds the top-layer table and
ends `lui t0, 0x1; j sg_w1`, word `1`), verify with `lui gp, 0x1; addi gp, gp, 2047; j unpack_sig2` (word `0` was
`jal unpack_sig2`), so `ra = 0x1004` either way.
These two `addi gp` are the only writes of `x3` in either image. -/

/-- Sign tail: `lui gp, 0x1; addi gp, gp, 2047; j gc_tb`. -/
def sgRodecTail : List (BitVec 32) := [0x000011b7#32, 0x7ff18193#32, 0xa71ff06f#32]
/-- Verify tail: `lui gp, 0x1; addi gp, gp, 2047; j unpack_sig2`. -/
def vrRodecTail : List (BitVec 32) := [0x000011b7#32, 0x7ff18193#32, 0xbc5ff06f#32]

theorem codeAt_SG_rodec : CodeAt signImage 0x2960#64 rodecCode :=
  CodeAt.of_take (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem codeAt_SG_rodecTail : CodeAt signImage 0x2990#64 sgRodecTail :=
  CodeAt.of_take (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem codeAt_VR_rodec : CodeAt verifyImage 0x23a8#64 rodecCodeV :=
  CodeAt.of_take (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem codeAt_VR_rodecTail : CodeAt verifyImage 0x23d8#64 vrRodecTail :=
  CodeAt.of_take (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def sgBlkJ : List (BitVec 32) := (sgRodecTail.drop 0).take 3
private def vrBlkJ : List (BitVec 32) := (vrRodecTail.drop 0).take 3

shrincs_block rdSymJS := symRun {} sgBlkJ 0x1000#64 4
shrincs_block rdSymJ := symRun {} vrBlkJ 0x1000#64 4

private theorem rdIndepJS : allPcIndep sgBlkJ = true := rfl
private theorem rdIndepJ : allPcIndep vrBlkJ = true := rfl
private theorem rdPresJS : regFilePreserved [.x3] rdSymJS.res.st.regs = true := rfl
private theorem rdPresJ : regFilePreserved [.x3] rdSymJ.res.st.regs = true := rfl
private theorem rdMemNilJS : rdSymJS.res.st.mem = [] := rfl
private theorem rdMemNilJ : rdSymJ.res.st.mem = [] := rfl

/-- Word `0` (`jal ra, rodec`) from `0x1000`: `ra = 0x1004`, the stream untouched. -/
private theorem rd_call {image : Image} {code : List (BitVec 32)} (hcode : CodeAt image 0x1000#64 code)
    (w : BitVec 32) (off : BitVec 21) (hw : code[0]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = 0xfffe70#64) (hleb : LebAt s) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = 0x1000#64 + signExtend21 off ∧ t.getReg .x1 = 0x1004#64 ∧
      t.getReg .x2 = 0xfffe70#64 ∧ LebAt t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hf : fetch image s = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch_at hcode 0 w hw s (hpc.trans (by decide)), hdec]
  have hmem : ∀ a, ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)).getMem a = s.getMem a :=
    fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  refine ⟨_, Steps.of_jal_ra hf, by show s.pc + signExtend21 off = _; rw [hpc], ?_, ?_,
    hleb.of_getMem_eq fun a _ => hmem a, hmem⟩
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]; decide
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x1 .x2 _ (by decide), hsp]

/-- Word `0` (`jal ra, rodec`) from `0x1000`: `ra = 0x1004`, the stream untouched. -/
private theorem rd_callV {image : Image} {code : List (BitVec 32)} (hcode : CodeAt image 0x1000#64 code)
    (w : BitVec 32) (off : BitVec 21) (hw : code[0]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = 0xfffec0#64) (hleb : LebAtV s) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = 0x1000#64 + signExtend21 off ∧ t.getReg .x1 = 0x1004#64 ∧
      t.getReg .x2 = 0xfffec0#64 ∧ LebAtV t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hf : fetch image s = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch_at hcode 0 w hw s (hpc.trans (by decide)), hdec]
  have hmem : ∀ a, ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)).getMem a = s.getMem a :=
    fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  refine ⟨_, Steps.of_jal_ra hf, by show s.pc + signExtend21 off = _; rw [hpc], ?_, ?_,
    hleb.of_getMem_eq fun a _ => hmem a, hmem⟩
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]; decide
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x1 .x2 _ (by decide), hsp]

/-- Sign words `0` and `rodec`, `lui gp, 0x1; addi gp, gp, 2047; j gc_tb` (`2830` steps): at `gc_tb` with
`ra = 0x1004`, `gp = GP`, `sp = DATA_BASE`, `RodataAtS`, memory below `DATA_BASE` unchanged. -/
theorem sign_rodec (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = 0xfffe70#64)
    (hleb : LebAt s) :
    ∃ t, Steps signImage s 2830 2830 t ∧ t.pc = 0x2408#64 ∧ t.getReg .x1 = 0x1004#64 ∧
      t.getReg .x2 = DATA_BASE ∧ RodataAtS t ∧
      (∀ a : Word, a.toNat < 0xfffcb0 → t.getMem a = s.getMem a) ∧ t.getReg .x3 = GP := by
  obtain ⟨s1, hst1, hs1pc, hs1_1, hs1sp, hleb1, hmem1⟩ :=
    rd_call codeAt_SG_start 0x161010ef#32 0x1960#21 rfl rfl s hpc hsp hleb
  obtain ⟨s2, hstR, hs2pc, hs2sp, hro2, hlow2, hreg2⟩ :=
    rd_run codeAt_SG_rodec s1 (hs1pc.trans (by decide)) hs1sp hleb1
  have hstJ := symRun_reloc rdSymJS rdIndepJS (CodeAt.sub codeAt_SG_rodecTail 0 3 (by decide)) s2
    (hs2pc.trans (by decide)) (by simp [Result.obligs, rdSymJS.res, Oblig.all])
  set t := rdSymJS.res.st.toState s2
    (rdSymJS.res.pc.eval s2 + ((0x2990#64 + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with ht
  have hregJ : RegsPreserved [.x3] s2 t := SymState.regsPreserved rdPresJS s2 _
  have hmemJ : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil rdMemNilJS s2 _
  refine ⟨t, Steps.of_eq ((hst1.trans hstR).trans hstJ) (by simp [rdSymJS.res]) (by simp [rdSymJS.res]),
    ?_, ?_, ?_, hro2.of_getMem_eq fun a _ => hmemJ a, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]; simp only [rdSymJS.res, E.eval]; decide
  · rw [hregJ .x1 (by decide), hreg2 .x1 (by decide), hs1_1]
  · rw [hregJ .x2 (by decide), hs2sp]
  · intro a ha; rw [hmemJ, hlow2 a ha, hmem1]
  · rw [ht, SymState.toState_getReg]; simp [rdSymJS.res, RegFile.get, E.eval, GP]

/-- Verify words `0` and `rodecV`, `lui gp, 0x1; addi gp, gp, 2047; j unpack_sig2` (`2350` steps): at
`unpack_sig2` with `ra = 0x1004`, `gp = GP`, `sp = DATA_BASE`, `RodataAt`, memory below `DATA_BASE` unchanged. -/
theorem verify_rodec (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = 0xfffec0#64)
    (hleb : LebAtV s) :
    ∃ t, Steps verifyImage s 2350 2350 t ∧ t.pc = 0x1fa4#64 ∧ t.getReg .x1 = 0x1004#64 ∧
      t.getReg .x2 = DATA_BASE ∧ RodataAt t ∧
      (∀ a : Word, a.toNat < 0xfffcb0 → t.getMem a = s.getMem a) ∧ t.getReg .x3 = GP := by
  obtain ⟨s1, hst1, hs1pc, hs1_1, hs1sp, hleb1, hmem1⟩ :=
    rd_callV codeAt_VF_start 0x3a8010ef#32 0x13a8#21 rfl rfl s hpc hsp hleb
  obtain ⟨s2, hstR, hs2pc, hs2sp, hro2, hlow2, hreg2⟩ :=
    rd_runV codeAt_VR_rodec s1 (hs1pc.trans (by decide)) hs1sp hleb1
  have hstJ := symRun_reloc rdSymJ rdIndepJ (CodeAt.sub codeAt_VR_rodecTail 0 3 (by decide)) s2
    (hs2pc.trans (by decide)) (by simp [Result.obligs, rdSymJ.res, Oblig.all])
  set t := rdSymJ.res.st.toState s2
    (rdSymJ.res.pc.eval s2 + ((0x23d8#64 + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with ht
  have hregJ : RegsPreserved [.x3] s2 t := SymState.regsPreserved rdPresJ s2 _
  have hmemJ : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil rdMemNilJ s2 _
  refine ⟨t, Steps.of_eq ((hst1.trans hstR).trans hstJ) (by simp [rdSymJ.res]) (by simp [rdSymJ.res]),
    ?_, ?_, ?_, hro2.of_getMem_eq fun a _ => hmemJ a, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]; simp only [rdSymJ.res, E.eval]; decide
  · rw [hregJ .x1 (by decide), hreg2 .x1 (by decide), hs1_1]
  · rw [hregJ .x2 (by decide), hs2sp]
  · intro a ha; rw [hmemJ, hlow2 a ha, hmem1]
  · rw [ht, SymState.toState_getReg]; simp [rdSymJ.res, RegFile.get, E.eval, GP]

/-! ### The initial states hold the stream -/

theorem lebAt_initial_sign (sk : SecretKey) (msg : Message) :
    LebAt (initialState submission .sign (sk, msg)) := by
  have hfold : initialState submission .sign (sk, msg) =
      (((Riscv.initialMachine.writeBytesAsWords 0xfffe70#64 lebBytes).writeBytesAsWords
        0#64 (bytes sk)).writeBytesAsWords 48#64 (bytes msg)).setReg .x2 0xfffe70#64 := rfl
  rw [hfold]
  have h1 := LebAt.of_writeBytesAsWords Riscv.initialMachine lebBytes_length
  have h2 := h1.writeBytesAsWords_below 0#64 (bytes sk) (by simp [bytes])
  have h3 := h2.writeBytesAsWords_below 48#64 (bytes msg) (by simp [bytes])
  exact h3.setReg .x2 0xfffe70#64

open ShrincsGolfCandidate.F5_2871.Spec in
theorem lebAtV_initial_verify (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    LebAtV (initialState submission .verify (msg, pk, raw)) := by
  have hfold : initialState submission .verify (msg, pk, raw) =
      ((((Riscv.initialMachine.writeBytesAsWords 0xfffec0#64 lebBytesV).writeBytesAsWords
        48#64 (bytes msg)).writeBytesAsWords 32#64 (bytes pk)).writeBytesAsWords
        80#64 (bytes raw)).setReg .x2 0xfffec0#64 := rfl
  rw [hfold]
  have h1 := LebAtV.of_writeBytesAsWords Riscv.initialMachine lebBytesV_length
  have h2 := h1.writeBytesAsWords_below 48#64 (bytes msg) (by simp [bytes])
  have h3 := h2.writeBytesAsWords_below 32#64 (bytes pk) (by simp [bytes])
  have h4 := h3.writeBytesAsWords_below 80#64 (bytes raw) (by simp [bytes, SIG_BYTES])
  exact h4.setReg .x2 0xfffec0#64

end ShrincsGolfCandidate.F5_2871.Machine.Rodec

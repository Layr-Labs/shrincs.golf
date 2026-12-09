import ShrincsGolfCandidate.Match.Machine.Rod

/-!
# [zV] Start-up decoder of the verify image (`rodec`)

`verifyImage` carries `vfData` (576 bytes) instead of the 1424-byte table `roBytes`: a 432-byte stream for dwords
`0 .. 159` of `roWords`, then dwords `160 .. 177` as they are. `dataBase` (and the initial `sp`) is `0xfffe20`, so the raw
dwords already lie at their table addresses. `vf_start+0` calls `rodec` (appended after the last routine), which
decodes the stream IN PLACE to `RODATA_LO = 0xfffa70`, sets `sp = RODATA_LO` and tail-jumps to `unpack_sig`, the old callee.
The stream format and the loop are those of our decoder of the k90f tree (S2795/Machine/Rodec.lean); here the loop
test is `bltu t0, sp, dw`: after dword `d < 159` the write end is strictly below the read pointer, after the last
stream dword they meet (`0xffff70`).
```
rodec:  addi t0, sp, -848
        lui  t4, 0x30000
        slli t4, t4, 28        # t4 = 3 <<< 56
        addi t5, zero, -57
dw:     li   t1, 0
b:      lb   t2, 0(sp)
        addi sp, sp, 1
        slli t1, t1, 7
        add  t1, t1, t2
        bgez t2, b
        addi t3, t1, 56
        bltu t3, t2, store
        slli t3, t3, 3
        add  t3, t3, t0
        ld   t3, 0(t3)
        bne  t2, t5, store
        add  t3, t3, t4
store:  sd   t3, 0(t0)
        addi t0, t0, 8
        bltu t0, sp, dw
        addi sp, t0, -1280     # sp = RODATA_LO
        j    unpack_sig
```
-/

namespace ShrincsGolfCandidate.S2769.Machine.Rodec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-! ### Stream data facts -/

/-- Stream offset of dword `d` (`lebOff 160 = 432`). -/
def lebOffs : List Nat := [
  0, 1, 3, 4, 5, 6, 8, 11, 14, 19, 28, 35, 45, 48, 49, 51, 52, 53, 55, 56,
  57, 58, 60, 63, 66, 71, 81, 88, 98, 101, 103, 105, 106, 107, 108, 109, 110, 111, 113, 116,
  119, 124, 134, 141, 151, 152, 153, 155, 156, 157, 159, 160, 161, 162, 163, 164, 167, 168, 169, 170,
  171, 172, 174, 176, 177, 186, 195, 200, 205, 209, 217, 220, 221, 222, 223, 224, 225, 226, 227, 228,
  229, 230, 232, 234, 236, 238, 239, 240, 242, 244, 253, 262, 271, 272, 273, 274, 275, 276, 277, 278,
  279, 280, 281, 282, 291, 300, 302, 303, 304, 313, 315, 316, 317, 326, 327, 328, 329, 330, 331, 332,
  333, 342, 344, 345, 346, 355, 357, 358, 359, 364, 365, 366, 367, 368, 369, 370, 371, 380, 382, 383,
  384, 391, 392, 393, 394, 395, 396, 397, 398, 399, 408, 414, 415, 416, 417, 421, 422, 423, 424, 425,
  426
]

def lebOff (d : Nat) : Nat := lebOffs.getD d 0

/-- How many dwords back dword `d` is copied from; `0` for a literal, `1` for "previous + `3 <<< 56`". -/
def cpDists : List Nat := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 32, 12, 0, 0, 0, 0, 0, 0, 0, 32, 32, 0, 32, 32, 32, 32,
  32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40, 0, 0, 0, 40, 41, 0, 0, 0, 0, 0, 0
]
def cpDist (d : Nat) : Nat := cpDists.getD d 0

/-- Stream byte `j` as `lb` loads it. -/
def sbyte (j : Nat) : Word := (vfData.getD j 0#8).signExtend 64

/-- One `slli`/`add` round. -/
def accStep (acc : Word) (j : Nat) : Word := (acc <<< 7) + sbyte j

/-- `accStep` over stream bytes `j .. j + n - 1`. -/
def accFrom (acc : Word) (j : Nat) : Nat → Word
  | 0 => acc
  | n + 1 => accFrom (accStep acc j) (j + 1) n

/-- The dwords the decoder writes: the table. -/
abbrev decWord (d : Nat) : Word := roWords.getD d 0

/-- `t1` after the bytes of dword `d`. -/
def dwAcc (d : Nat) : Word := accFrom 0#64 (lebOff d) (lebOff (d + 1) - lebOff d)

/-- Dword `d`: last-byte marks, the literal or the copy (plain, or "previous + `3 <<< 56`" for the
byte `-57`), and the in-place and exit conditions. -/
abbrev DwOk (d : Nat) : Prop :=
  lebOff d < lebOff (d + 1) ∧ lebOff (d + 1) ≤ 426 ∧
  (∀ j ∈ List.range' (lebOff d) (lebOff (d + 1) - lebOff d - 1), BitVec.slt (sbyte j) 0#64 = false) ∧
  BitVec.slt (sbyte (lebOff (d + 1) - 1)) 0#64 = true ∧
  (if cpDist d = 0 then
    BitVec.ult (dwAcc d + 56#64) (sbyte (lebOff (d + 1) - 1)) = true ∧ dwAcc d + 56#64 = decWord d
  else
    BitVec.ult (dwAcc d + 56#64) (sbyte (lebOff (d + 1) - 1)) = false ∧ cpDist d ≤ d ∧
      ((dwAcc d + 56#64) <<< 3) + BitVec.ofNat 64 (0xfffa70 + 8 * d) = BitVec.ofNat 64 (0xfffa70 + 8 * (d - cpDist d)) ∧
      (if cpDist d = 1 then
        sbyte (lebOff (d + 1) - 1) = 0xffffffffffffffc7#64 ∧ decWord (d - cpDist d) + 0x0300000000000000#64 = decWord d
      else
        sbyte (lebOff (d + 1) - 1) ≠ 0xffffffffffffffc7#64 ∧ decWord (d - cpDist d) = decWord d)) ∧
  0xfffa70 + 8 * (d + 1) < 0xfffe20 + lebOff (d + 1)

theorem dwOk_all : ∀ d < 160, DwOk d := by decide +kernel

theorem lebOff_0 : lebOff 0 = 0 := by decide
theorem lebOff_end : lebOff 160 = 426 := by decide

/-- Extra steps of a copy (`slli, add, ld, bne`, and `add` for "previous + `3 <<< 56`"). -/
def cpSteps (d : Nat) : Nat := if cpDist d = 0 then 0 else if cpDist d = 1 then 5 else 4

/-- Steps for dword `d`, and for dwords `d .. d + n - 1`. -/
def dwSteps (d : Nat) : Nat := 6 + 5 * (lebOff (d + 1) - lebOff d) + cpSteps d

def dwStepsFrom (d : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => dwSteps d + dwStepsFrom (d + 1) n

theorem dwStepsFrom_all : dwStepsFrom 0 160 = 3209 := by decide +kernel

/-! ### Helpers -/

theorem getByte_of_memEq {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (a : Word) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [h]

private theorem ofNat_ne' {a b : Nat} (h : a ≠ b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro h'
  have h2 := congrArg BitVec.toNat h'
  rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at h2
  exact h h2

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

private theorem ld_step {image : Image} {s : MachineState} {rd rs1 : Reg} {A : Nat} (hrd : rd ≠ .x0)
    (hf : fetch image s = some (.base (.LD rd rs1 0#12)))
    (hA : s.getReg rs1 = BitVec.ofNat 64 A) (hlt : A + 8 ≤ 0x1000000) (h8 : A % 8 = 0) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = s.pc + 4#64 ∧ t.getReg rd = s.getMem (BitVec.ofNat 64 A) ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hA' : s.getReg rs1 + signExtend12 0#12 = BitVec.ofNat 64 A := by
    rw [hA, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : accessValid (s.getReg rs1 + signExtend12 0#12) 8 = true := by
    rw [hA']
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8
  have hs : ordinaryStep s (.base (.LD rd rs1 0#12)) =
      some ((s.setReg rd (s.getMem (s.getReg rs1 + signExtend12 0#12))).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .d rd rs1 (signExtend12 0#12)) rfl s]
    simp [Micro.exec, hv, LoadKind.read, LoadKind.width]
  refine ⟨_, Steps.step hf hs (Steps.refl _), rfl, ?_, fun r hr => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd, hA']
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  · rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

/-! ### The `21` decoder words and their blocks -/
/-! ### The `21` decoder words and their blocks -/

abbrev rodecCode : List (BitVec 32) := CODE_VF_rodec

private def rdBlkP : List (BitVec 32) := (rodecCode.drop 0).take 5
private def rdBlkD : List (BitVec 32) := (rodecCode.drop 5).take 1
private def rdBlkB : List (BitVec 32) := (rodecCode.drop 7).take 4
private def rdBlkT : List (BitVec 32) := (rodecCode.drop 11).take 2
private def rdBlkC : List (BitVec 32) := (rodecCode.drop 13).take 2
private def rdBlkE : List (BitVec 32) := (rodecCode.drop 16).take 1
private def rdBlkA : List (BitVec 32) := (rodecCode.drop 17).take 1
private def rdBlkW : List (BitVec 32) := (rodecCode.drop 18).take 3

shrincs_block rdSymP := symRun {} rdBlkP 0x1000#64 6
shrincs_block rdSymD := symRun {} rdBlkD 0x1000#64 2
shrincs_block rdSymB := symRun {} rdBlkB 0x1000#64 5
shrincs_block rdSymT := symRun {} rdBlkT 0x1000#64 3
shrincs_block rdSymC := symRun {} rdBlkC 0x1000#64 3
shrincs_block rdSymE := symRun {} rdBlkE 0x1000#64 2
shrincs_block rdSymA := symRun {} rdBlkA 0x1000#64 2
shrincs_block rdSymW := symRun {} rdBlkW 0x1000#64 4

private theorem rdIndepP : allPcIndep rdBlkP = true := rfl
private theorem rdIndepD : allPcIndep rdBlkD = true := rfl
private theorem rdIndepB : allPcIndep rdBlkB = true := rfl
private theorem rdIndepT : allPcIndep rdBlkT = true := rfl
private theorem rdIndepC : allPcIndep rdBlkC = true := rfl
private theorem rdIndepE : allPcIndep rdBlkE = true := rfl
private theorem rdIndepA : allPcIndep rdBlkA = true := rfl
private theorem rdIndepW : allPcIndep rdBlkW = true := rfl
private theorem rdPresP : regFilePreserved [.x5, .x29, .x30, .x31] rdSymP.res.st.regs = true := rfl
private theorem rdPresD : regFilePreserved [.x6] rdSymD.res.st.regs = true := rfl
private theorem rdPresB : regFilePreserved [.x2, .x6] rdSymB.res.st.regs = true := rfl
private theorem rdPresT : regFilePreserved [.x28] rdSymT.res.st.regs = true := rfl
private theorem rdPresC : regFilePreserved [.x28] rdSymC.res.st.regs = true := rfl
private theorem rdPresE : regFilePreserved [] rdSymE.res.st.regs = true := rfl
private theorem rdPresA : regFilePreserved [.x28] rdSymA.res.st.regs = true := rfl
private theorem rdPresW : regFilePreserved [.x5] rdSymW.res.st.regs = true := rfl
private theorem rdMemNilP : rdSymP.res.st.mem = [] := rfl
private theorem rdMemNilD : rdSymD.res.st.mem = [] := rfl
private theorem rdMemNilB : rdSymB.res.st.mem = [] := rfl
private theorem rdMemNilT : rdSymT.res.st.mem = [] := rfl
private theorem rdMemNilC : rdSymC.res.st.mem = [] := rfl
private theorem rdMemNilE : rdSymE.res.st.mem = [] := rfl
private theorem rdMemNilA : rdSymA.res.st.mem = [] := rfl

/-! ### The dword stream -/

/-- One stream byte: `lb t2, 0(sp)` and `[addi sp, slli, add, bgez]` (`5` steps). -/
private theorem rd_byte {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (j : Nat) (hj : j < 426) (hpc : s.pc = R + 24#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffe20 + j))
    (hb : s.getByte (BitVec.ofNat 64 (0xfffe20 + j)) = vfData.getD j 0#8) :
    ∃ t, Steps image s 5 5 t ∧
      t.pc = (if BitVec.slt (sbyte j) 0#64 = true then R + 44#64 else R + 24#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffe20 + (j + 1)) ∧
      t.getReg .x6 = accStep (s.getReg .x6) j ∧
      t.getReg .x7 = sbyte j ∧
      RegsPreserved [.x2, .x6, .x7] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hf : fetch image s = some (.base (.LB .x7 .x2 0#12)) := by
    rw [CodeAt.fetch_at hcode 6 0x00010383#32 rfl s (by rw [hpc])]; rfl
  have haddr : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffe20 + j) := by
    rw [hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : accessValid (s.getReg .x2 + signExtend12 0#12) 1 = true := by
    rw [haddr]
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have hlb := Steps.of_lb hf hv
  set s1 := (s.setReg .x7 ((s.getByte (s.getReg .x2 + signExtend12 0#12)).signExtend 64)).setPC
    (s.pc + 4#64) with hs1
  have hs1pc : s1.pc = R + BitVec.ofNat 64 (4 * 7) := by
    change s.pc + 4#64 = _; rw [hpc]; bv_omega
  have hs1_7 : s1.getReg .x7 = sbyte j := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr, hb]; rfl
  have hs1_ne : ∀ r, r ≠ .x7 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hst := symRun_reloc rdSymB rdIndepB (CodeAt.sub hcode 7 4 (by decide)) s1 hs1pc
    (by simp [Result.obligs, rdSymB.res, Oblig.all])
  set t := rdSymB.res.st.toState s1 (rdSymB.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 7)) - 0x1000#64)) with ht
  have hregB : RegsPreserved [.x2, .x6] s1 t := SymState.regsPreserved rdPresB s1 _
  refine ⟨t, Steps.of_eq (hlb.trans hst) (by simp [rdSymB.res]) (by simp [rdSymB.res]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymB.res, E.eval, CmpOp.eval, hs1_7]
    by_cases hc : BitVec.slt (sbyte j) 0#64 = true
    · simp only [hc, ↓reduceIte, Bool.not_true, Bool.false_eq_true]; bv_omega
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, ↓reduceIte, Bool.not_false, Bool.false_eq_true]; bv_omega
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymB.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x2 (by decide), hsp, bv_ofNat_add, Nat.add_assoc]
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymB.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x6 (by decide), hs1_7]
    rfl
  · rw [hregB .x7 (by decide), hs1_7]
  · intro r hr
    rw [hregB r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs1_ne r (fun h => hr (by rw [h]; simp))]
  · intro a; rw [SymState.memEq_of_nil rdMemNilB s1 _ a, hs1_mem]

/-- The bytes of one dword, from stream offset `j` to its end `e`. -/
private theorem rd_bytes {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (e : Nat) (he : e ≤ 426) (hlast : BitVec.slt (sbyte (e - 1)) 0#64 = true) :
    ∀ n j (s : MachineState), j + n + 1 = e →
      (∀ j', j ≤ j' → j' + 1 < e → BitVec.slt (sbyte j') 0#64 = false) →
      s.pc = R + 24#64 → s.getReg .x2 = BitVec.ofNat 64 (0xfffe20 + j) →
      (∀ i, j ≤ i → i < e → s.getByte (BitVec.ofNat 64 (0xfffe20 + i)) = vfData.getD i 0#8) →
      ∃ t, Steps image s (5 * (n + 1)) (5 * (n + 1)) t ∧ t.pc = R + 44#64 ∧
        t.getReg .x2 = BitVec.ofNat 64 (0xfffe20 + e) ∧
        t.getReg .x6 = accFrom (s.getReg .x6) j (n + 1) ∧
        t.getReg .x7 = sbyte (e - 1) ∧
        RegsPreserved [.x2, .x6, .x7] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro j s hje _ hpc hsp hbytes
    obtain ⟨t, hst, htpc, ht2, ht6, ht7, hreg, hmem⟩ :=
      rd_byte hcode s j (by omega) hpc hsp (hbytes j le_rfl (by omega))
    have hje' : j = e - 1 := by omega
    refine ⟨t, hst, by rw [htpc, hje', hlast]; rfl, by rw [ht2, show j + 1 = e by omega], by rw [ht6]; rfl,
      by rw [ht7, hje'], hreg, hmem⟩
  | succ n ih =>
    intro j s hje hmsb hpc hsp hbytes
    obtain ⟨t1, hst1, ht1pc, ht12, ht16, _, hreg1, hmem1⟩ :=
      rd_byte hcode s j (by omega) hpc hsp (hbytes j le_rfl (by omega))
    have ht1pc' : t1.pc = R + 24#64 := by rw [ht1pc, hmsb j le_rfl (by omega)]; rfl
    obtain ⟨t, hst, htpc, ht2, ht6', ht7, hreg, hmem⟩ := ih (j + 1) t1 (by omega)
      (fun j' h1 h2 => hmsb j' (by omega) h2) ht1pc' ht12
      (fun i h1 h2 => by rw [getByte_of_memEq hmem1]; exact hbytes i (by omega) h2)
    refine ⟨t, Steps.of_eq (hst1.trans hst) (by omega) (by omega), htpc, ht2, ?_, ht7,
      hreg1.trans hreg (fun _ h => h) (fun _ h => h), fun a => by rw [hmem a, hmem1 a]⟩
    rw [ht6', ht16]; rfl

/-- From the last byte to the store: `t3` is dword `d`, a literal (`2` steps), a copy (`6`), or the
previous dword plus `3 <<< 56` (`7`). -/
private theorem rd_value {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (d : Nat) (hd : d < 160) (s : MachineState) (hpc : s.pc = R + 44#64)
    (ha1 : s.getReg .x5 = BitVec.ofNat 64 (0xfffa70 + 8 * d))
    (ha2 : s.getReg .x6 = dwAcc d) (ha4 : s.getReg .x7 = sbyte (lebOff (d + 1) - 1))
    (h29 : s.getReg .x29 = 0x0300000000000000#64) (h30 : s.getReg .x30 = 0xffffffffffffffc7#64)
    (hwords : ∀ k < d, s.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * k)) = decWord k) :
    ∃ t, Steps image s (2 + cpSteps d) (2 + cpSteps d) t ∧
      t.pc = R + 72#64 ∧ t.getReg .x28 = decWord d ∧ RegsPreserved [.x28] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨_, _, _, _, hval, _⟩ := dwOk_all d hd
  have hstT := symRun_reloc rdSymT rdIndepT (CodeAt.sub hcode 11 2 (by decide)) s
    (by rw [hpc]) (by simp [Result.obligs, rdSymT.res, Oblig.all])
  set s1 := rdSymT.res.st.toState s (rdSymT.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 11)) - 0x1000#64)) with hs1
  have hregT : RegsPreserved [.x28] s s1 := SymState.regsPreserved rdPresT s _
  have hmemT : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilT s _
  have hs1_28 : s1.getReg .x28 = dwAcc d + 56#64 := by
    rw [hs1, SymState.toState_getReg]
    simp only [rdSymT.res, RegFile.get, E.eval, BinOp.eval, ha2]
  have hs1pc : s1.pc = if BitVec.ult (dwAcc d + 56#64) (sbyte (lebOff (d + 1) - 1)) = true
      then R + 72#64 else R + 52#64 := by
    rw [hs1, SymState.toState_pc]
    simp only [rdSymT.res, E.eval, CmpOp.eval, BinOp.eval, ha2, ha4]
    by_cases hc : BitVec.ult (dwAcc d + 56#64) (sbyte (lebOff (d + 1) - 1)) = true
    · simp only [hc, ↓reduceIte]; bv_omega
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]; bv_omega
  by_cases hcp : cpDist d = 0
  · rw [if_pos hcp] at hval
    rw [if_pos hval.1] at hs1pc
    exact ⟨s1, Steps.of_eq hstT (by simp [rdSymT.res, cpSteps, hcp]) (by simp [rdSymT.res, cpSteps, hcp]), hs1pc,
      by rw [hs1_28, hval.2], hregT, hmemT⟩
  · rw [if_neg hcp] at hval
    obtain ⟨hlt, hle, haddr, hcase⟩ := hval
    rw [hlt, if_neg (by decide)] at hs1pc
    -- `slli t3, t3, 3; add t3, t3, t0`
    have hstC := symRun_reloc rdSymC rdIndepC (CodeAt.sub hcode 13 2 (by decide)) s1
      (by rw [hs1pc]) (by simp [Result.obligs, rdSymC.res, Oblig.all])
    set s2 := rdSymC.res.st.toState s1 (rdSymC.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 13)) - 0x1000#64)) with hs2
    have hregC : RegsPreserved [.x28] s1 s2 := SymState.regsPreserved rdPresC s1 _
    have hmemC : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil rdMemNilC s1 _
    have hs2pc : s2.pc = R + 60#64 := by
      rw [hs2, SymState.toState_pc]; simp only [rdSymC.res, E.eval]; bv_omega
    have hs2_28 : s2.getReg .x28 = BitVec.ofNat 64 (0xfffa70 + 8 * (d - cpDist d)) := by
      rw [← haddr, hs2, SymState.toState_getReg]
      simp only [rdSymC.res, RegFile.get, E.eval, BinOp.eval, hs1_28, hregT .x5 (by decide), ha1]
      rfl
    -- `ld t3, 0(t3)`
    obtain ⟨s3, hst3, hs3pc, hs3_28, hs3r, hs3m⟩ := ld_step (A := 0xfffa70 + 8 * (d - cpDist d)) (by decide)
      (show fetch image s2 = some (.base (.LD .x28 .x28 0#12)) by
        rw [CodeAt.fetch_at hcode 15 0x000e3e03#32 rfl s2 (by rw [hs2pc])]; rfl)
      hs2_28 (by omega) (by omega)
    have hs3pc' : s3.pc = R + 64#64 := by rw [hs3pc]; change s2.pc + 4#64 = _; rw [hs2pc]; bv_omega
    have hs3_28' : s3.getReg .x28 = decWord (d - cpDist d) := by
      rw [hs3_28, hmemC, hmemT, hwords _ (by omega)]
    have hreg3 : RegsPreserved [.x28] s s3 := fun r hr => by
      rw [hs3r r (fun h => hr (by rw [h]; simp)), hregC r hr, hregT r hr]
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a => by rw [hs3m, hmemC, hmemT]
    have hs3_7 : s3.getReg .x7 = sbyte (lebOff (d + 1) - 1) := by rw [hreg3 .x7 (by decide), ha4]
    have hs3_30 : s3.getReg .x30 = 0xffffffffffffffc7#64 := by rw [hreg3 .x30 (by decide), h30]
    -- `bne t2, t5, store`
    have hstE := symRun_reloc rdSymE rdIndepE (CodeAt.sub hcode 16 1 (by decide)) s3
      (by rw [hs3pc']) (by simp [Result.obligs, rdSymE.res, Oblig.all])
    set s4 := rdSymE.res.st.toState s3 (rdSymE.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 16)) - 0x1000#64)) with hs4
    have hregE : RegsPreserved [] s3 s4 := SymState.regsPreserved rdPresE s3 _
    have hmemE : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil rdMemNilE s3 _
    have hs4pc : s4.pc = if (sbyte (lebOff (d + 1) - 1) != 0xffffffffffffffc7#64) = true
        then R + 72#64 else R + 68#64 := by
      rw [hs4, SymState.toState_pc]
      simp only [rdSymE.res, E.eval, CmpOp.eval, hs3_7, hs3_30]
      by_cases hc : (sbyte (lebOff (d + 1) - 1) != 0xffffffffffffffc7#64) = true
      · simp only [hc, ↓reduceIte]; bv_omega
      · simp only [hc, ↓reduceIte, Bool.false_eq_true]; bv_omega
    have hs4_28 : s4.getReg .x28 = decWord (d - cpDist d) := by rw [hregE .x28 (by simp), hs3_28']
    have hreg4 : RegsPreserved [.x28] s s4 := fun r hr => by rw [hregE r (by simp), hreg3 r hr]
    have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a => by rw [hmemE, hmem3]
    by_cases hc1 : cpDist d = 1
    · rw [if_pos hc1] at hcase
      obtain ⟨hsb, hw⟩ := hcase
      have hne : (sbyte (lebOff (d + 1) - 1) != 0xffffffffffffffc7#64) = false := by
        rw [hsb]; exact bne_self_eq_false _
      rw [hne, if_neg (by decide)] at hs4pc
      -- `add t3, t3, t4`
      have hstA := symRun_reloc rdSymA rdIndepA (CodeAt.sub hcode 17 1 (by decide)) s4
        (by rw [hs4pc]) (by simp [Result.obligs, rdSymA.res, Oblig.all])
      set s5 := rdSymA.res.st.toState s4 (rdSymA.res.pc.eval s4 + ((R + BitVec.ofNat 64 (4 * 17)) - 0x1000#64)) with hs5
      have hregA : RegsPreserved [.x28] s4 s5 := SymState.regsPreserved rdPresA s4 _
      have hmemA : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil rdMemNilA s4 _
      have hs4_29 : s4.getReg .x29 = 0x0300000000000000#64 := by
        rw [hregE .x29 (by simp), hreg3 .x29 (by decide), h29]
      refine ⟨s5, Steps.of_eq ((((hstT.trans hstC).trans hst3).trans hstE).trans hstA)
        (by simp [rdSymT.res, rdSymC.res, rdSymE.res, rdSymA.res, cpSteps, hc1])
        (by simp [rdSymT.res, rdSymC.res, rdSymE.res, rdSymA.res, cpSteps, hc1]), ?_, ?_, ?_, ?_⟩
      · rw [hs5, SymState.toState_pc]; simp only [rdSymA.res, E.eval]; bv_omega
      · rw [hs5, SymState.toState_getReg]
        simp only [rdSymA.res, RegFile.get, E.eval, BinOp.eval, hs4_28, hs4_29]
        exact hw
      · exact hreg4.trans hregA (fun _ h => h) (fun _ h => h)
      · intro a; rw [hmemA, hmem4]
    · rw [if_neg hc1] at hcase
      obtain ⟨hsb, hw⟩ := hcase
      have hne : (sbyte (lebOff (d + 1) - 1) != 0xffffffffffffffc7#64) = true := bne_iff_ne.mpr hsb
      rw [if_pos hne] at hs4pc
      refine ⟨s4, Steps.of_eq (((hstT.trans hstC).trans hst3).trans hstE)
        (by simp [rdSymT.res, rdSymC.res, rdSymE.res, cpSteps, hcp, hc1])
        (by simp [rdSymT.res, rdSymC.res, rdSymE.res, cpSteps, hcp, hc1]), hs4pc, ?_, hreg4, hmem4⟩
      rw [hs4_28, hw]

/-- One dword: `li t1, 0`, its bytes, its value, then `[sd, addi, bltu]`. -/
private theorem rd_dword {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (d : Nat) (hd : d < 160) (s : MachineState) (hpc : s.pc = R + 20#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffe20 + lebOff d))
    (ha1 : s.getReg .x5 = BitVec.ofNat 64 (0xfffa70 + 8 * d))
    (h29 : s.getReg .x29 = 0x0300000000000000#64) (h30 : s.getReg .x30 = 0xffffffffffffffc7#64) (h31 : s.getReg .x31 = 0xffff70#64)
    (hwords : ∀ k < d, s.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * k)) = decWord k)
    (hbytes : ∀ i, lebOff d ≤ i → i < 426 →
      s.getByte (BitVec.ofNat 64 (0xfffe20 + i)) = vfData.getD i 0#8) :
    ∃ t, Steps image s (dwSteps d) (dwSteps d) t ∧
      t.pc = (if d + 1 < 160 then R + 20#64 else R + 84#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffe20 + lebOff (d + 1)) ∧
      t.getReg .x5 = BitVec.ofNat 64 (0xfffa70 + 8 * (d + 1)) ∧
      t.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * d)) = decWord d ∧
      (∀ a, a ≠ BitVec.ofNat 64 (0xfffa70 + 8 * d) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x5, .x6, .x7, .x28] s t := by
  obtain ⟨hlt, hle, hmsb, hlast, _, hexit⟩ := dwOk_all d hd
  -- `li t1, 0`
  have hstD := symRun_reloc rdSymD rdIndepD (CodeAt.sub hcode 5 1 (by decide)) s
    (by rw [hpc]) (by simp [Result.obligs, rdSymD.res, Oblig.all])
  set s1 := rdSymD.res.st.toState s (rdSymD.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 5)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 24#64 := by
    rw [hs1, SymState.toState_pc]; simp only [rdSymD.res, E.eval]; bv_omega
  have hs1_6 : s1.getReg .x6 = 0#64 := by
    rw [hs1, SymState.toState_getReg]; simp [rdSymD.res, RegFile.get, E.eval]
  have hregD : RegsPreserved [.x6] s s1 := SymState.regsPreserved rdPresD s _
  have hmemD : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilD s _
  -- the bytes
  obtain ⟨s2, hstB, hs2pc, hs2_2, hs2_6, hs2_7, hregB, hmemB⟩ :=
    rd_bytes hcode (lebOff (d + 1)) hle hlast (lebOff (d + 1) - lebOff d - 1) (lebOff d) s1 (by omega)
      (fun j' h1 h2 => hmsb j' (List.mem_range'_1.mpr ⟨h1, by omega⟩)) hs1pc
      (by rw [hregD .x2 (by decide), hsp])
      (fun i h1 h2 => by rw [getByte_of_memEq hmemD]; exact hbytes i h1 (by omega))
  rw [hs1_6, show lebOff (d + 1) - lebOff d - 1 + 1 = lebOff (d + 1) - lebOff d by omega] at hs2_6
  have hs2_5 : s2.getReg .x5 = BitVec.ofNat 64 (0xfffa70 + 8 * d) := by
    rw [hregB .x5 (by decide), hregD .x5 (by decide), ha1]
  have hs2_29 : s2.getReg .x29 = 0x0300000000000000#64 := by
    rw [hregB .x29 (by decide), hregD .x29 (by decide), h29]
  have hs2_30 : s2.getReg .x30 = 0xffffffffffffffc7#64 := by
    rw [hregB .x30 (by decide), hregD .x30 (by decide), h30]
  -- the value
  have hs2_31 : s2.getReg .x31 = 0xffff70#64 := by rw [hregB .x31 (by decide), hregD .x31 (by decide), h31]
  obtain ⟨s3, hstV, hs3pc, hs3_28, hregV, hmemV⟩ := rd_value hcode d hd s2 hs2pc hs2_5 hs2_6 hs2_7 hs2_29 hs2_30
    (fun k hk => by rw [hmemB, hmemD]; exact hwords k hk)
  have hs3_5 : s3.getReg .x5 = BitVec.ofNat 64 (0xfffa70 + 8 * d) := by rw [hregV .x5 (by decide), hs2_5]
  have hs3_2 : s3.getReg .x2 = BitVec.ofNat 64 (0xfffe20 + lebOff (d + 1)) := by rw [hregV .x2 (by decide), hs2_2]
  have hs3_31 : s3.getReg .x31 = 0xffff70#64 := by rw [hregV .x31 (by decide), hs2_31]
  -- `[sd t3, 0(t0); addi t0, t0, 8; bltu t0, sp, dw]`
  have hstW := symRun_reloc rdSymW rdIndepW (CodeAt.sub hcode 18 3 (by decide)) s3
    (by rw [hs3pc]) (by
      simp only [Result.obligs, rdSymW.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_5, BitVec.add_zero]
      apply accessValid_of_nat
      · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
      · rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  set t := rdSymW.res.st.toState s3 (rdSymW.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 18)) - 0x1000#64)) with ht
  have hregW : RegsPreserved [.x5] s3 t := SymState.regsPreserved rdPresW s3 _
  refine ⟨t, Steps.of_eq (((hstD.trans hstB).trans hstV).trans hstW)
    (by simp only [rdSymD.res, rdSymW.res, dwSteps]; omega)
    (by simp only [rdSymD.res, rdSymW.res, dwSteps]; omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymW.res, E.eval, CmpOp.eval, BinOp.eval, hs3_5, hs3_31, bv_ofNat_add]
    have hult : BitVec.ult (BitVec.ofNat 64 (0xfffa70 + 8 * d + 8)) 0xffff70#64 =
        decide (d + 1 < 160) := by
      unfold BitVec.ult
      rw [bv_ofNat_toNat_of_lt (by omega)]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0xffff70 < 2 ^ 64)]
      by_cases hc : d + 1 < 160 <;> simp [hc, show 0xfffa70 + 8 * 160 = 0xffff70 by rfl] <;> omega
    by_cases hc : d + 1 < 160
    · simp only [hult, hc, decide_true, ↓reduceIte]; bv_omega
    · simp only [hult, hc, decide_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
  · rw [hregW .x2 (by decide), hs3_2]
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymW.res, RegFile.get, E.eval, BinOp.eval, hs3_5, bv_ofNat_add]
    congr 1
  · rw [ht, SymState.toState_getMem]
    simp only [rdSymW.res, memEval, Addr.eval, E.eval, hs3_5, BitVec.add_zero, ↓reduceIte, hs3_28]
  · intro a ha
    rw [ht, SymState.toState_getMem]
    simp only [rdSymW.res, memEval, Addr.eval, E.eval, hs3_5, BitVec.add_zero, ha, ↓reduceIte]
    rw [hmemV a, hmemB a, hmemD a]
  · exact ((RegsPreserved.trans (c := [.x2, .x5, .x6, .x7, .x28]) hregD hregB (by decide) (by decide)).trans
      hregV (c := [.x2, .x5, .x6, .x7, .x28]) (by decide) (by decide)).trans hregW (by decide) (by decide)

private theorem dw_addr_ne {k d : Nat} (hk : k ≠ d) (hd : d < 160) (hk' : k < 160) :
    BitVec.ofNat 64 (0xfffa70 + 8 * k) ≠ BitVec.ofNat 64 (0xfffa70 + 8 * d) :=
  ofNat_ne' (by omega) (by omega) (by omega)

/-- The store of dword `d` leaves the stream bytes from `lebOff (d + 1)` on alone. -/
private theorem data_byte_of_store {s t : MachineState} {d : Nat} (hd : d + 1 < 160)
    (hm : ∀ a, a ≠ BitVec.ofNat 64 (0xfffa70 + 8 * d) → t.getMem a = s.getMem a) (i : Nat) (hi : lebOff (d + 1) ≤ i)
    (hi' : i < 426) :
    t.getByte (BitVec.ofNat 64 (0xfffe20 + i)) = s.getByte (BitVec.ofNat 64 (0xfffe20 + i)) := by
  obtain ⟨_, _, _, _, _, hexit⟩ := dwOk_all d (by omega)
  unfold MachineState.getByte
  rw [hm _ (fun h => by
    have h' := congrArg BitVec.toNat h
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'
    omega)]

/-- Dwords `d .. 159`. -/
private theorem rd_loop {image : Image} {R : Word} (hcode : CodeAt image R rodecCode) :
    ∀ n d (s : MachineState), d + n = 159 → s.pc = R + 20#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffe20 + lebOff d) →
      s.getReg .x5 = BitVec.ofNat 64 (0xfffa70 + 8 * d) →
      s.getReg .x29 = 0x0300000000000000#64 → s.getReg .x30 = 0xffffffffffffffc7#64 →
      s.getReg .x31 = 0xffff70#64 →
      (∀ k < d, s.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * k)) = decWord k) →
      (∀ i, lebOff d ≤ i → i < 426 →
        s.getByte (BitVec.ofNat 64 (0xfffe20 + i)) = vfData.getD i 0#8) →
      ∃ t, Steps image s (dwStepsFrom d (n + 1)) (dwStepsFrom d (n + 1)) t ∧
        t.pc = R + 84#64 ∧ t.getReg .x2 = BitVec.ofNat 64 (0xfffe20 + lebOff 160) ∧ t.getReg .x5 = BitVec.ofNat 64 (0xfffa70 + 8 * 160) ∧
        (∀ k < 160, t.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * k)) = decWord k) ∧
        (∀ a : Word, (a.toNat < 0xfffa70 ∨ 0xfffa70 + 8 * 160 ≤ a.toNat) → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2, .x5, .x6, .x7, .x28] s t := by
  intro n
  induction n with
  | zero =>
    intro d s hdn hpc hsp ha1 h29 h30 h31 hwords hbytes
    obtain rfl : d = 159 := by omega
    obtain ⟨t, hst, htpc, ht2, ht5, htw, htm, hreg⟩ := rd_dword hcode 159 (by decide) s hpc hsp ha1 h29 h30 h31
      hwords hbytes
    refine ⟨t, hst, by rw [htpc]; rfl, by simpa using ht2, ht5, ?_, ?_, hreg⟩
    · intro k hk
      by_cases hk5 : k = 159
      · rw [hk5]; exact htw
      · rw [htm _ (dw_addr_ne hk5 (by decide) hk)]; exact hwords k (by omega)
    · intro a ha
      exact htm a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
  | succ n ih =>
    intro d s hdn hpc hsp ha1 h29 h30 h31 hwords hbytes
    obtain ⟨hlt, hle, _⟩ := dwOk_all d (by omega)
    obtain ⟨t1, hst1, ht1pc, ht12, ht15, ht1w, ht1m, hreg1⟩ := rd_dword hcode d (by omega) s hpc hsp ha1 h29 h30 h31
      hwords hbytes
    have ht1pc' : t1.pc = R + 20#64 := by rw [ht1pc, if_pos (by omega)]
    obtain ⟨t, hst, htpc, ht2, ht5, htw, htm, hreg⟩ := ih (d + 1) t1 (by omega) ht1pc' ht12 ht15
      (by rw [hreg1 .x29 (by decide), h29]) (by rw [hreg1 .x30 (by decide), h30]) (by rw [hreg1 .x31 (by decide), h31])
      (fun k hk => by
        by_cases hkd : k = d
        · rw [hkd]; exact ht1w
        · rw [ht1m _ (dw_addr_ne hkd (by omega) (by omega))]; exact hwords k (by omega))
      (fun i h1 h2 => by
        rw [data_byte_of_store (by omega) ht1m i h1 h2]
        exact hbytes i (by omega) h2)
    refine ⟨t, hst1.trans hst, htpc, ht2, ht5, htw, fun a ha => ?_,
      hreg1.trans hreg (fun _ h => h) (fun _ h => h)⟩
    rw [htm a ha, ht1m a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)]



private def lzStreamByte (j : Nat) : BitVec 8 := vfData.getD (426 + j) 0#8

private def rdBlkTailInit : List (BitVec 32) := (rodecCode.drop 21).take 1
private def rdBlkTailExit : List (BitVec 32) := (rodecCode.drop 36).take 1
shrincs_block rdSymTailInit := symRun {} rdBlkTailInit 0x1000#64 2
shrincs_block rdSymTailExit := symRun {} rdBlkTailExit 0x1000#64 2
private theorem rdIndepTailInit : allPcIndep rdBlkTailInit = true := rfl
private theorem rdIndepTailExit : allPcIndep rdBlkTailExit = true := rfl
private theorem rdPresTailInit : regFilePreserved [.x31] rdSymTailInit.res.st.regs = true := rfl
private theorem rdPresTailExit : regFilePreserved [.x2]  rdSymTailExit.res.st.regs = true := rfl
private theorem rdMemNilTailInit : rdSymTailInit.res.st.mem = [] := rfl
private theorem rdMemNilTailExit : rdSymTailExit.res.st.mem = [] := rfl

/-! ### Byte-LZ77 `tail18` decoder (`30` ops, `40` B -> `144` B at `0xffff70 .. 0x1000000`) -/

private def tail18Bytes : List Byte := [
  0#8, 10#8, 8#8, 6#8, 0#8, 4#8, 5#8, 6#8, 6#8, 8#8, 8#8, 6#8, 0#8, 4#8, 4#8, 4#8, 5#8, 6#8, 8#8, 8#8, 6#8, 0#8, 4#8, 4#8, 6#8, 6#8, 8#8, 8#8, 5#8, 0#8, 4#8, 3#8,
  4#8, 5#8, 6#8, 7#8, 0#8, 4#8, 10#8, 8#8, 6#8, 0#8, 4#8, 5#8, 6#8, 6#8, 8#8, 8#8, 6#8, 0#8, 4#8, 4#8, 5#8, 6#8, 8#8, 8#8, 6#8, 0#8, 4#8, 4#8, 6#8, 6#8, 8#8, 8#8,
  5#8, 0#8, 4#8, 3#8, 4#8, 5#8, 6#8, 7#8, 0#8, 4#8, 10#8, 8#8, 6#8, 0#8, 4#8, 5#8, 6#8, 6#8, 8#8, 8#8, 6#8, 0#8, 4#8, 4#8, 4#8, 5#8, 6#8, 8#8, 8#8, 6#8, 0#8, 4#8,
  4#8, 6#8, 6#8, 8#8, 8#8, 5#8, 0#8, 3#8, 4#8, 5#8, 6#8, 7#8, 0#8, 4#8, 4#8, 10#8, 8#8, 6#8, 0#8, 4#8, 5#8, 6#8, 6#8, 8#8, 8#8, 6#8, 0#8, 4#8, 4#8, 5#8, 6#8, 8#8,
  8#8, 6#8, 0#8, 4#8, 4#8, 6#8, 6#8, 8#8, 8#8, 5#8, 0#8, 3#8, 4#8, 5#8, 6#8, 7#8
]

private theorem tail18_len : tail18Bytes.length = 144 := by decide +kernel
private theorem tail18_ro : ∀ k < 18, bytesToWordLE ((tail18Bytes.drop (8 * k)).take 8) = roWords.getD (160 + k) 0 := by decide +kernel

private def lzOpCp   : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1]
private def lzOpArg  : List Nat := [0, 10, 8, 6, 0, 4, 5, 6, 6, 8, 8, 4, 4, 5, 9, 17, 5, 0, 4, 3, 17, 7, 0, 4, 37, 36, 73, 36, 37, 36]
private def lzOpLen  : List Nat := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 1, 1, 1, 7, 4, 1, 1, 1, 1, 3, 1, 1, 1, 12, 24, 29, 7, 13, 21]
private def lzOpSp   : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 25, 26, 27, 28, 30, 32, 34, 36, 38, 40]
private def lzOpOut  : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 24, 28, 29, 30, 31, 32, 35, 36, 37, 38, 50, 74, 103, 110, 123, 144]
private def lzOpStepsList : List Nat := [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 32, 9, 9, 9, 50, 32, 9, 9, 9, 9, 26, 9, 9, 9, 80, 152, 182, 50, 86, 134]

private def lzStepsFrom (k : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => lzOpStepsList.getD k 0 + lzStepsFrom (k + 1) n

private theorem lzStepsFrom_all : lzStepsFrom 0 30 = 1004 := by decide +kernel

private theorem lz_getByte_setPC (s : MachineState) (pc a : Word) :
    (s.setPC pc).getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [MachineState.getMem_setPC]

private def lzByte (i : Nat) : Byte := tail18Bytes.getD i 0#8

private abbrev LzOpOk (k : Nat) : Prop :=
  let cp := lzOpCp.getD k 0
  let arg := lzOpArg.getD k 0
  let l := lzOpLen.getD k 0
  let sp := lzOpSp.getD k 0
  let out := lzOpOut.getD k 0
  sp < lzOpSp.getD (k + 1) 0 ∧ lzOpSp.getD (k + 1) 0 ≤ 40 ∧
  out < lzOpOut.getD (k + 1) 0 ∧ lzOpOut.getD (k + 1) 0 ≤ 144 ∧
  (k + 1 < 30 → 0xffff70 + lzOpOut.getD (k + 1) 0 ≤ 16777162 + lzOpSp.getD (k + 1) 0) ∧
  (if cp = 0 then
    arg < 16 ∧ l = 1 ∧ lzOpSp.getD (k + 1) 0 = sp + 1 ∧ lzOpOut.getD (k + 1) 0 = out + 1 ∧
    lzOpStepsList.getD k 0 = 9 ∧
    lzStreamByte sp = BitVec.ofNat 8 arg ∧ lzByte out = BitVec.ofNat 8 arg
  else
    3 ≤ l ∧ l ≤ 40 ∧ 1 ≤ arg ∧ arg ≤ out ∧
    lzOpSp.getD (k + 1) 0 = sp + 2 ∧ lzOpOut.getD (k + 1) 0 = out + l ∧
    lzOpStepsList.getD k 0 = 8 + 6 * l ∧
    lzStreamByte sp = BitVec.ofNat 8 (15 + l) ∧
    lzStreamByte (sp + 1) = BitVec.ofNat 8 arg ∧
    (∀ j < l, lzByte (out - arg + j) = lzByte (out + j)))

private theorem lzOpOk_all : ∀ k < 30, LzOpOk k := by decide +kernel
private theorem lzInitBounds : lzOpSp.getD 0 0 = 0 ∧ lzOpOut.getD 0 0 = 0 ∧ lzOpSp.getD 30 0 = 40 ∧ lzOpOut.getD 30 0 = 144 := by decide

private def lzBlkLitH  : List (BitVec 32) := (rodecCode.drop 23).take 3
private def lzBlkCpH   : List (BitVec 32) := (rodecCode.drop 27).take 2
private def lzBlkIncC  : List (BitVec 32) := (rodecCode.drop 30).take 1
private def lzBlkTail1 : List (BitVec 32) := (rodecCode.drop 32).take 3
private def lzBlkTail2 : List (BitVec 32) := (rodecCode.drop 35).take 1

shrincs_block lzSymLitH  := symRun {} lzBlkLitH  0x1000#64 4
shrincs_block lzSymCpH   := symRun {} lzBlkCpH   0x1000#64 3
shrincs_block lzSymIncC  := symRun {} lzBlkIncC  0x1000#64 2
shrincs_block lzSymTail1 := symRun {} lzBlkTail1 0x1000#64 4
shrincs_block lzSymTail2 := symRun {} lzBlkTail2 0x1000#64 2

private theorem lzIndepLitH  : allPcIndep lzBlkLitH  = true := rfl
private theorem lzIndepCpH   : allPcIndep lzBlkCpH   = true := rfl
private theorem lzIndepIncC  : allPcIndep lzBlkIncC  = true := rfl
private theorem lzIndepTail1 : allPcIndep lzBlkTail1 = true := rfl
private theorem lzIndepTail2 : allPcIndep lzBlkTail2 = true := rfl

private theorem lzPresLitH  : regFilePreserved [.x2, .x28] lzSymLitH.res.st.regs = true := rfl
private theorem lzPresCpH   : regFilePreserved [.x2, .x29] lzSymCpH.res.st.regs  = true := rfl
private theorem lzPresIncC  : regFilePreserved [.x29]      lzSymIncC.res.st.regs = true := rfl
private theorem lzPresTail1 : regFilePreserved [.x5, .x28] lzSymTail1.res.st.regs = true := rfl
private theorem lzPresTail2 : regFilePreserved [] lzSymTail2.res.st.regs = true := rfl

private theorem lzMemNilLitH  : lzSymLitH.res.st.mem  = [] := rfl
private theorem lzMemNilCpH   : lzSymCpH.res.st.mem   = [] := rfl
private theorem lzMemNilIncC  : lzSymIncC.res.st.mem  = [] := rfl
private theorem lzMemNilTail1 : lzSymTail1.res.st.mem = [] := rfl
private theorem lzMemNilTail2 : lzSymTail2.res.st.mem = [] := rfl

private theorem lz_lbu_step {image : Image} {s : MachineState} {rd rs1 : Reg} (hrd : rd ≠ .x0)
    (hf : fetch image s = some (.base (.LBU rd rs1 0#12)))
    (A : Nat) (hA : s.getReg rs1 = BitVec.ofNat 64 A) (hlt : A < 0x1000000) :
    Steps image s 1 1 ((s.setReg rd ((s.getByte (BitVec.ofNat 64 A)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have ha : s.getReg rs1 + signExtend12 0#12 = BitVec.ofNat 64 A := by
    rw [hA, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : accessValid (s.getReg rs1 + signExtend12 0#12) 1 = true := by
    rw [ha]; apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have h1 := Steps.of_lbu hf hv
  rwa [ha] at h1

private theorem lz_sb_step {image : Image} {s : MachineState} (rs2 : Reg)
    (hf : fetch image s = some (.base (.SB .x5 rs2 0#12)))
    (A : Nat) (hA : s.getReg .x5 = BitVec.ofNat 64 A) (hlt : A < 0x1000000) :
    Steps image s 1 1 ((s.setByte (BitVec.ofNat 64 A) ((s.getReg rs2).truncate 8)).setPC (s.pc + 4#64)) := by
  have ha : s.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 A := by
    rw [hA, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : accessValid (s.getReg .x5 + signExtend12 0#12) 1 = true := by
    rw [ha]; apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have h1 := Steps.of_sb hf hv
  rwa [ha] at h1

private theorem lz_tail_store {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (dst : Nat) (t3val : Word) (hpc : s.pc = R + BitVec.ofNat 64 (4 * 31))
    (hdst : s.getReg .x5 = BitVec.ofNat 64 dst) (hend : s.getReg .x31 = 0x1000000#64)
    (ht3 : s.getReg .x28 = t3val) (hdstLt : dst < 0x1000000) :
    ∃ t, Steps image s
        (if BitVec.slt (t3val + 18446744073709551615#64) 0#64 = false then 4 else 5)
        (if BitVec.slt (t3val + 18446744073709551615#64) 0#64 = false then 4 else 5) t ∧
      t.pc = (if BitVec.slt (t3val + 18446744073709551615#64) 0#64 = false then R + BitVec.ofNat 64 (4 * 29)
              else if dst + 1 < 0x1000000 then R + BitVec.ofNat 64 (4 * 22)
              else R + BitVec.ofNat 64 (4 * 36)) ∧
      t.getReg .x5 = BitVec.ofNat 64 (dst + 1) ∧
      t.getReg .x28 = t3val + 18446744073709551615#64 ∧
      RegsPreserved [.x5, .x28] s t ∧
      t.getByte (BitVec.ofNat 64 dst) = (s.getReg .x7).truncate 8 ∧
      (∀ a : Word, a ≠ BitVec.ofNat 64 dst → t.getByte a = s.getByte a) ∧
      (∀ wa : Word, wa ≠ alignToDword (BitVec.ofNat 64 dst) → t.getMem wa = s.getMem wa) := by
  have hf : fetch image s = some (.base (.SB .x5 .x7 0#12)) := by
    rw [CodeAt.fetch_at hcode 31 (rodecCode.getD 31 0#32) rfl s hpc]; rfl
  have hsb := lz_sb_step .x7 hf dst hdst hdstLt
  set s1 := (s.setByte (BitVec.ofNat 64 dst) ((s.getReg .x7).truncate 8)).setPC (s.pc + 4#64) with hs1
  have hs1pc : s1.pc = R + BitVec.ofNat 64 (4 * 32) := by
    change s.pc + 4#64 = _; rw [hpc]; bv_omega
  have hs1r : ∀ r, s1.getReg r = s.getReg r := fun _ => rfl
  have hst1 := symRun_reloc lzSymTail1 lzIndepTail1 (CodeAt.sub hcode 32 3 (by decide)) s1 hs1pc
    (by simp [Result.obligs, lzSymTail1.res, Oblig.all])
  set s2 := lzSymTail1.res.st.toState s1 (lzSymTail1.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 32)) - 0x1000#64)) with hs2
  have hreg1 : RegsPreserved [.x5, .x28] s1 s2 := SymState.regsPreserved lzPresTail1 s1 _
  have hmem1 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil lzMemNilTail1 s1 _
  have hs2_dst : s2.getReg .x5 = BitVec.ofNat 64 (dst + 1) := by
    rw [hs2, SymState.toState_getReg]; simp only [lzSymTail1.res, RegFile.get, E.eval, BinOp.eval, hs1r .x5, hdst, bv_ofNat_add]
  have hs2_t3 : s2.getReg .x28 = t3val + 18446744073709551615#64 := by
    rw [hs2, SymState.toState_getReg]; simp only [lzSymTail1.res, RegFile.get, E.eval, BinOp.eval, hs1r .x28, ht3]
  have hs2_end : s2.getReg .x31 = 0x1000000#64 := by
    rw [hreg1 .x31 (by decide), hs1r .x31, hend]
  have hs2_7 : (s2.getReg .x7).truncate 8 = (s.getReg .x7).truncate 8 := by
    rw [hreg1 .x7 (by decide), hs1r .x7]
  by_cases hloop : BitVec.slt (t3val + 18446744073709551615#64) 0#64 = false
  · have hs2pc : s2.pc = R + BitVec.ofNat 64 (4 * 29) := by
      rw [hs2, SymState.toState_pc]
      simp only [lzSymTail1.res, E.eval, CmpOp.eval, BinOp.eval, hs1r .x28, ht3, hloop]
      simp only [Bool.not_false, ↓reduceIte]; bv_omega
    refine ⟨s2, Steps.of_eq (hsb.trans hst1)
      (by simp [lzSymTail1.res, hloop]) (by simp [lzSymTail1.res, hloop]),
      by rw [if_pos hloop, hs2pc], hs2_dst, hs2_t3, fun r hr => (hreg1 r hr).trans rfl, ?_, ?_, ?_⟩
    · rw [getByte_of_memEq hmem1, hs1, lz_getByte_setPC]
      exact getByte_setByte_eq s (BitVec.ofNat 64 dst) _
    · intro a hne; rw [getByte_of_memEq hmem1, hs1, lz_getByte_setPC]
      exact getByte_setByte_ne s (BitVec.ofNat 64 dst) a _ hne
    · intro wa hne; rw [hmem1, hs1, MachineState.getMem_setPC]
      exact getMem_setByte_ne s (BitVec.ofNat 64 dst) _ wa hne
  · have hloopT : BitVec.slt (t3val + 18446744073709551615#64) 0#64 = true := by
      cases hc : BitVec.slt (t3val + 18446744073709551615#64) 0#64 <;> simp_all
    have hs2pc : s2.pc = R + BitVec.ofNat 64 (4 * 35) := by
      rw [hs2, SymState.toState_pc]
      simp only [lzSymTail1.res, E.eval, CmpOp.eval, BinOp.eval, hs1r .x28, ht3, hloopT]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; bv_omega
    have hst2 := symRun_reloc lzSymTail2 lzIndepTail2 (CodeAt.sub hcode 35 1 (by decide)) s2 hs2pc
      (by simp [Result.obligs, lzSymTail2.res, Oblig.all])
    set t := lzSymTail2.res.st.toState s2 (lzSymTail2.res.pc.eval s2 + ((R + BitVec.ofNat 64 (4 * 35)) - 0x1000#64)) with ht
    have hreg2 : RegsPreserved [] s2 t := SymState.regsPreserved lzPresTail2 s2 _
    have hmem2 : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil lzMemNilTail2 s2 _
    have hult : BitVec.ult (BitVec.ofNat 64 (dst + 1)) 0x1000000#64 = decide (dst + 1 < 0x1000000) := by
      unfold BitVec.ult; rw [bv_ofNat_toNat_of_lt (by omega)]; rfl
    have htpc : t.pc = if dst + 1 < 0x1000000 then R + BitVec.ofNat 64 (4 * 22) else R + BitVec.ofNat 64 (4 * 36) := by
      rw [ht, SymState.toState_pc]
      simp only [lzSymTail2.res, E.eval, CmpOp.eval, hs2_dst, hs2_end, hult]
      by_cases hlt : dst + 1 < 0x1000000
      · simp only [hlt, decide_true, ↓reduceIte]; bv_omega
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
    refine ⟨t, Steps.of_eq ((hsb.trans hst1).trans hst2)
      (by simp [lzSymTail1.res, lzSymTail2.res, hloop]) (by simp [lzSymTail1.res, lzSymTail2.res, hloop]),
      by rw [if_neg hloop, htpc],
      by rw [hreg2 .x5 (by decide), hs2_dst],
      by rw [hreg2 .x28 (by decide), hs2_t3],
      RegsPreserved.trans (c := [.x5, .x28]) (fun r hr => (hreg1 r hr).trans rfl) hreg2 (by decide) (by decide),
      ?_, ?_, ?_⟩
    · rw [getByte_of_memEq hmem2, getByte_of_memEq hmem1, hs1, lz_getByte_setPC]
      exact getByte_setByte_eq s (BitVec.ofNat 64 dst) _
    · intro a hne; rw [getByte_of_memEq hmem2, getByte_of_memEq hmem1, hs1, lz_getByte_setPC]
      exact getByte_setByte_ne s (BitVec.ofNat 64 dst) a _ hne
    · intro wa hne; rw [hmem2, hmem1, hs1, MachineState.getMem_setPC]
      exact getMem_setByte_ne s (BitVec.ofNat 64 dst) _ wa hne

private theorem lz_lit {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (src dst : Nat) (b : Nat) (hb : b < 16)
    (hpc : s.pc = R + BitVec.ofNat 64 (4 * 22))
    (hsp : s.getReg .x2 = BitVec.ofNat 64 src) (hdst : s.getReg .x5 = BitVec.ofNat 64 dst)
    (hend : s.getReg .x31 = 0x1000000#64) (hsrc : src < 0x1000000) (hdstLt : dst < 0x1000000)
    (hsb : s.getByte (BitVec.ofNat 64 src) = BitVec.ofNat 8 b) :
    ∃ t, Steps image s 9 9 t ∧
      t.pc = (if dst + 1 < 0x1000000 then R + BitVec.ofNat 64 (4 * 22) else R + BitVec.ofNat 64 (4 * 36)) ∧
      t.getReg .x2 = BitVec.ofNat 64 (src + 1) ∧ t.getReg .x5 = BitVec.ofNat 64 (dst + 1) ∧
      RegsPreserved [.x2, .x5, .x7, .x28] s t ∧
      t.getByte (BitVec.ofNat 64 dst) = BitVec.ofNat 8 b ∧
      (∀ a : Word, a ≠ BitVec.ofNat 64 dst → t.getByte a = s.getByte a) ∧
      (∀ wa : Word, wa ≠ alignToDword (BitVec.ofNat 64 dst) → t.getMem wa = s.getMem wa) := by
  have hf1 : fetch image s = some (.base (.LBU .x7 .x2 0#12)) := by
    rw [CodeAt.fetch_at hcode 22 0x00014383#32 rfl s hpc]; rfl
  have hl1 := lz_lbu_step (by decide) hf1 src hsp hsrc
  set s1 := (s.setReg .x7 ((s.getByte (BitVec.ofNat 64 src)).zeroExtend 64)).setPC (s.pc + 4#64) with hs1
  have hs1pc : s1.pc = R + BitVec.ofNat 64 (4 * 23) := by
    change s.pc + 4#64 = _; rw [hpc]; bv_omega
  have hs1_7 : s1.getReg .x7 = BitVec.ofNat 64 b := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hsb]
    have : ∀ m < 16, (BitVec.ofNat 8 m).zeroExtend 64 = BitVec.ofNat 64 m := by decide +kernel
    exact this b hb
  have hs1_r : ∀ r, r ≠ .x7 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hreg1 : RegsPreserved [.x7] s s1 := fun r hr => hs1_r r (fun h => hr (by simp [h]))
  have hs1_m : ∀ a, s1.getMem a = s.getMem a := fun _ => rfl
  have hstH := symRun_reloc lzSymLitH lzIndepLitH (CodeAt.sub hcode 23 3 (by decide)) s1 hs1pc
    (by simp [Result.obligs, lzSymLitH.res, Oblig.all])
  set s2 := lzSymLitH.res.st.toState s1 (lzSymLitH.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 23)) - 0x1000#64)) with hs2
  have hregH : RegsPreserved [.x2, .x28] s1 s2 := SymState.regsPreserved lzPresLitH s1 _
  have hmemH : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil lzMemNilLitH s1 _
  have hs2pc : s2.pc = R + BitVec.ofNat 64 (4 * 31) := by
    rw [hs2, SymState.toState_pc]
    simp only [lzSymLitH.res, E.eval, CmpOp.eval, BinOp.eval, hs1_7]
    have hlt_b : ∀ m < 16, BitVec.slt (BitVec.ofNat 64 m + 18446744073709551600#64) 0#64 = true := by decide +kernel
    rw [hlt_b b hb]; simp only [↓reduceIte]; bv_omega
  have hs2_t3 : s2.getReg .x28 = BitVec.ofNat 64 b + 18446744073709551600#64 := by
    rw [hs2, SymState.toState_getReg]; simp only [lzSymLitH.res, RegFile.get, E.eval, BinOp.eval, hs1_7]
  have hs2_sp : s2.getReg .x2 = BitVec.ofNat 64 (src + 1) := by
    rw [hs2, SymState.toState_getReg]; simp only [lzSymLitH.res, RegFile.get, E.eval, BinOp.eval, hs1_r .x2 (by decide), hsp, bv_ofNat_add]
  have hs2_dst : s2.getReg .x5 = BitVec.ofNat 64 dst := by
    rw [hregH .x5 (by decide), hs1_r .x5 (by decide), hdst]
  have hs2_end : s2.getReg .x31 = 0x1000000#64 := by
    rw [hregH .x31 (by decide), hs1_r .x31 (by decide), hend]
  have hs2_7 : (s2.getReg .x7).truncate 8 = BitVec.ofNat 8 b := by
    rw [hregH .x7 (by decide), hs1_7]
    have : ∀ m < 16, (BitVec.ofNat 64 m).truncate 8 = BitVec.ofNat 8 m := by decide +kernel
    exact this b hb
  obtain ⟨t, hstT, htpc, htdst, _, hregT, htb, htbo, htm⟩ :=
    lz_tail_store hcode s2 dst (BitVec.ofNat 64 b + 18446744073709551600#64) hs2pc hs2_dst hs2_end hs2_t3 hdstLt
  have hslt2 : BitVec.slt ((BitVec.ofNat 64 b + 18446744073709551600#64) + 18446744073709551615#64) 0#64 = true := by
    have : ∀ m < 16, BitVec.slt ((BitVec.ofNat 64 m + 18446744073709551600#64) + 18446744073709551615#64) 0#64 = true := by decide +kernel
    exact this b hb
  rw [hslt2] at hstT htpc
  rw [if_neg (by decide)] at hstT htpc
  have hregS2 : RegsPreserved [.x2, .x5, .x7, .x28] s s2 :=
    RegsPreserved.trans (c := [.x2, .x5, .x7, .x28]) hreg1 hregH (by decide) (by decide)
  refine ⟨t, Steps.of_eq ((hl1.trans hstH).trans hstT) (by simp [lzSymLitH.res]) (by simp [lzSymLitH.res]),
    htpc, by rw [hregT .x2 (by decide), hs2_sp], htdst,
    RegsPreserved.trans (c := [.x2, .x5, .x7, .x28]) hregS2 hregT (by decide) (by decide),
    by rw [htb, hs2_7],
    fun a hne => by rw [htbo a hne, getByte_of_memEq hmemH, getByte_of_memEq hs1_m],
    fun wa hne => by rw [htm wa hne, hmemH, hs1_m]⟩

private theorem lz_cp_step {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (psrc dst : Nat) (n : Nat)
    (hpc : s.pc = R + BitVec.ofNat 64 (4 * 29))
    (hps : s.getReg .x29 = BitVec.ofNat 64 psrc) (hdst : s.getReg .x5 = BitVec.ofNat 64 dst)
    (ht3 : s.getReg .x28 = BitVec.ofNat 64 n) (hend : s.getReg .x31 = 0x1000000#64)
    (hnLt : n < 64) (hpsLt : psrc < 0x1000000) (hdstLt : dst < 0x1000000) :
    ∃ t, Steps image s (if n = 0 then 7 else 6) (if n = 0 then 7 else 6) t ∧
      t.pc = (if n = 0 then (if dst + 1 < 0x1000000 then R + BitVec.ofNat 64 (4 * 22) else R + BitVec.ofNat 64 (4 * 36))
              else R + BitVec.ofNat 64 (4 * 29)) ∧
      t.getReg .x29 = BitVec.ofNat 64 (psrc + 1) ∧ t.getReg .x5 = BitVec.ofNat 64 (dst + 1) ∧
      t.getReg .x28 = BitVec.ofNat 64 n + 18446744073709551615#64 ∧
      RegsPreserved [.x5, .x7, .x28, .x29] s t ∧
      t.getByte (BitVec.ofNat 64 dst) = s.getByte (BitVec.ofNat 64 psrc) ∧
      (∀ a : Word, a ≠ BitVec.ofNat 64 dst → t.getByte a = s.getByte a) ∧
      (∀ wa : Word, wa ≠ alignToDword (BitVec.ofNat 64 dst) → t.getMem wa = s.getMem wa) := by
  have hf1 : fetch image s = some (.base (.LBU .x7 .x29 0#12)) := by
    rw [CodeAt.fetch_at hcode 29 (rodecCode.getD 29 0#32) rfl s hpc]; rfl
  have hl1 := lz_lbu_step (by decide) hf1 psrc hps hpsLt
  set s1 := (s.setReg .x7 ((s.getByte (BitVec.ofNat 64 psrc)).zeroExtend 64)).setPC (s.pc + 4#64) with hs1
  have hs1pc : s1.pc = R + BitVec.ofNat 64 (4 * 30) := by
    change s.pc + 4#64 = _; rw [hpc]; bv_omega
  have hs1_7 : (s1.getReg .x7).truncate 8 = s.getByte (BitVec.ofNat 64 psrc) := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (BitVec.isLt _)]
  have hs1_r : ∀ r, r ≠ .x7 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hreg1 : RegsPreserved [.x7] s s1 := fun r hr => hs1_r r (fun h => hr (by simp [h]))
  have hs1_m : ∀ a, s1.getMem a = s.getMem a := fun _ => rfl
  have hstI := symRun_reloc lzSymIncC lzIndepIncC (CodeAt.sub hcode 30 1 (by decide)) s1 hs1pc
    (by simp [Result.obligs, lzSymIncC.res, Oblig.all])
  set s2 := lzSymIncC.res.st.toState s1 (lzSymIncC.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 30)) - 0x1000#64)) with hs2
  have hregI : RegsPreserved [.x29] s1 s2 := SymState.regsPreserved lzPresIncC s1 _
  have hmemI : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil lzMemNilIncC s1 _
  have hs2pc : s2.pc = R + BitVec.ofNat 64 (4 * 31) := by
    rw [hs2, SymState.toState_pc]; simp only [lzSymIncC.res, E.eval]; bv_omega
  have hs2_29 : s2.getReg .x29 = BitVec.ofNat 64 (psrc + 1) := by
    rw [hs2, SymState.toState_getReg]; simp only [lzSymIncC.res, RegFile.get, E.eval, BinOp.eval, hs1_r .x29 (by decide), hps, bv_ofNat_add]
  have hs2_dst : s2.getReg .x5 = BitVec.ofNat 64 dst := by rw [hregI .x5 (by decide), hs1_r .x5 (by decide), hdst]
  have hs2_end : s2.getReg .x31 = 0x1000000#64 := by rw [hregI .x31 (by decide), hs1_r .x31 (by decide), hend]
  have hs2_t3 : s2.getReg .x28 = BitVec.ofNat 64 n := by rw [hregI .x28 (by decide), hs1_r .x28 (by decide), ht3]
  obtain ⟨t, hstT, htpc, htdst, htt3, hregT, htb, htbo, htm⟩ :=
    lz_tail_store hcode s2 dst (BitVec.ofNat 64 n) hs2pc hs2_dst hs2_end hs2_t3 hdstLt
  have hslt : BitVec.slt (BitVec.ofNat 64 n + 18446744073709551615#64) 0#64 = decide (n = 0) := by
    have : ∀ m < 64, BitVec.slt (BitVec.ofNat 64 m + 18446744073709551615#64) 0#64 = decide (m = 0) := by decide +kernel
    exact this n hnLt
  rw [hslt] at hstT htpc
  have hsteps : (if n = 0 then 7 else 6) = 1 + lzSymIncC.res.steps + (if decide (n = 0) = false then 4 else 5) := by
    simp only [lzSymIncC.res]; by_cases hn0 : n = 0 <;> simp [hn0]
  have htpc' : t.pc = if n = 0 then (if dst + 1 < 0x1000000 then R + BitVec.ofNat 64 (4 * 22) else R + BitVec.ofNat 64 (4 * 36))
                        else R + BitVec.ofNat 64 (4 * 29) := by
    by_cases hn0 : n = 0 <;> simp only [hn0, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at htpc ⊢ <;> exact htpc
  have hregS2 : RegsPreserved [.x5, .x7, .x28, .x29] s s2 :=
    RegsPreserved.trans (c := [.x5, .x7, .x28, .x29]) hreg1 hregI (by decide) (by decide)
  refine ⟨t, Steps.of_eq ((hl1.trans hstI).trans hstT) hsteps.symm hsteps.symm,
    htpc', by rw [hregT .x29 (by decide), hs2_29], htdst, htt3,
    RegsPreserved.trans (c := [.x5, .x7, .x28, .x29]) hregS2 hregT (by decide) (by decide),
    by rw [htb, hregI .x7 (by decide), hs1_7],
    fun a hne => by rw [htbo a hne, getByte_of_memEq hmemI, getByte_of_memEq hs1_m],
    fun wa hne => by rw [htm wa hne, hmemI, hs1_m]⟩

private theorem lz_cp_loop {image : Image} {R : Word} (hcode : CodeAt image R rodecCode) :
    ∀ n out d (s : MachineState),
      n < 64 → 0xffff70 + out + n + 1 ≤ 0x1000000 → 1 ≤ d → d ≤ out →
      s.pc = R + BitVec.ofNat 64 (4 * 29) →
      s.getReg .x29 = BitVec.ofNat 64 (0xffff70 + out - d) →
      s.getReg .x5 = BitVec.ofNat 64 (0xffff70 + out) →
      s.getReg .x28 = BitVec.ofNat 64 n →
      s.getReg .x31 = 0x1000000#64 →
      (∀ i < out, s.getByte (BitVec.ofNat 64 (0xffff70 + i)) = lzByte i) →
      (∀ j ≤ n, lzByte (out - d + j) = lzByte (out + j)) →
      ∃ t, Steps image s (6 * n + 7) (6 * n + 7) t ∧
        t.pc = (if 0xffff70 + out + n + 1 < 0x1000000 then R + BitVec.ofNat 64 (4 * 22) else R + BitVec.ofNat 64 (4 * 36)) ∧
        t.getReg .x5 = BitVec.ofNat 64 (0xffff70 + out + n + 1) ∧
        RegsPreserved [.x5, .x7, .x28, .x29] s t ∧
        (∀ j ≤ n, t.getByte (BitVec.ofNat 64 (0xffff70 + out + j)) = lzByte (out + j)) ∧
        (∀ a : Word, a.toNat < 0xffff70 + out ∨ 0xffff70 + out + n + 1 ≤ a.toNat → t.getByte a = s.getByte a) ∧
        (∀ wa : Word, wa.toNat < (0xffff70 + out) - (0xffff70 + out) % 8 ∨ 0xffff70 + out + n + 1 ≤ wa.toNat → t.getMem wa = s.getMem wa) := by
  intro n
  induction n with
  | zero =>
    intro out d s _ hhi hd hdo hpc hps hdst ht3 hend hprev hdec
    obtain ⟨t, hst, htpc, _, htdst, _, hreg, hbd, hbo, hm⟩ :=
      lz_cp_step hcode s (0xffff70 + out - d) (0xffff70 + out) 0 hpc hps hdst ht3 hend (by omega) (by omega) (by omega)
    rw [if_pos rfl] at hst htpc
    refine ⟨t, hst, by simpa using htpc, by simpa [Nat.add_zero] using htdst, hreg, ?_, ?_, ?_⟩
    · intro j hj; obtain rfl : j = 0 := by omega
      rw [Nat.add_zero, hbd, show 0xffff70 + out - d = 0xffff70 + (out - d) by omega, hprev (out - d) (by omega)]
      exact hdec 0 le_rfl
    · intro a ha; exact hbo a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
    · intro wa hwa; apply hm; intro h; subst h
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at hwa
      have : (0xffff70 + out) / 8 * 8 = (0xffff70 + out) - (0xffff70 + out) % 8 := by omega
      omega
  | succ n ih =>
    intro out d s hnLt hhi hd hdo hpc hps hdst ht3 hend hprev hdec
    obtain ⟨t1, hst1, ht1pc, ht1ps, ht1dst, ht1t3, hreg1, hb1, hbo1, hm1⟩ :=
      lz_cp_step hcode s (0xffff70 + out - d) (0xffff70 + out) (n + 1) hpc hps hdst ht3 hend hnLt (by omega) (by omega)
    rw [if_neg (Nat.succ_ne_zero n)] at hst1 ht1pc
    have ht1t3' : t1.getReg .x28 = BitVec.ofNat 64 n := by
      rw [ht1t3]; change BitVec.ofNat 64 (n + 1) + 18446744073709551615#64 = _; bv_omega
    have ht1ps' : t1.getReg .x29 = BitVec.ofNat 64 (0xffff70 + (out + 1) - d) := by
      rw [ht1ps, show 0xffff70 + out - d + 1 = 0xffff70 + (out + 1) - d by omega]
    have hprev1 : ∀ i < out + 1, t1.getByte (BitVec.ofNat 64 (0xffff70 + i)) = lzByte i := fun i hi => by
      by_cases hi' : i < out
      · rw [hbo1 _ (by intro h; have h1 := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1; omega)]
        exact hprev i hi'
      · have hi_eq : i = out := by omega
        rw [hi_eq, hb1, show 0xffff70 + out - d = 0xffff70 + (out - d) by omega, hprev (out - d) (by omega)]
        exact hdec 0 (Nat.zero_le _)
    obtain ⟨t, hst2, htpc, htdst, hreg2, hbw, hbo2, hm2⟩ :=
      ih (out + 1) d t1 (by omega) (by omega) hd (by omega) ht1pc ht1ps' ht1dst ht1t3'
        (by rw [hreg1 .x31 (by decide), hend]) hprev1 (fun j hj => by
          rw [show out + 1 - d + j = out - d + (j + 1) by omega, show out + 1 + j = out + (j + 1) by omega]
          exact hdec (j + 1) (by omega))
    refine ⟨t, Steps.of_eq (hst1.trans hst2) (by omega) (by omega),
      by simpa [show 0xffff70 + (out + 1) + n + 1 = 0xffff70 + out + (n + 1) + 1 by omega] using htpc,
      by simpa [show 0xffff70 + (out + 1) + n + 1 = 0xffff70 + out + (n + 1) + 1 by omega] using htdst,
      hreg1.trans hreg2 (fun _ h => h) (fun _ h => h), ?_, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero =>
        rw [Nat.add_zero, hbo2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; left; omega), hb1,
          show 0xffff70 + out - d = 0xffff70 + (out - d) by omega, hprev (out - d) (by omega)]
        exact hdec 0 (Nat.zero_le _)
      | succ j' =>
        rw [show 0xffff70 + out + (j' + 1) = 0xffff70 + (out + 1) + j' by omega, show out + (j' + 1) = (out + 1) + j' by omega]
        exact hbw j' (by omega)
    · intro a ha; rw [hbo2 a (by omega), hbo1 a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)]
    · intro wa hwa; rw [hm2 wa (by omega)]; apply hm1; intro h; subst h
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at hwa
      have : (0xffff70 + out) / 8 * 8 = (0xffff70 + out) - (0xffff70 + out) % 8 := by omega
      omega

private theorem lz_op {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (k : Nat) (hk : k < 30) (s : MachineState)
    (hpc : s.pc = R + BitVec.ofNat 64 (4 * 22))
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (16777162 + lzOpSp.getD k 0))
    (hdst : s.getReg .x5 = BitVec.ofNat 64 (0xffff70 + lzOpOut.getD k 0))
    (hend : s.getReg .x31 = 0x1000000#64)
    (hprev : ∀ i < lzOpOut.getD k 0, s.getByte (BitVec.ofNat 64 (0xffff70 + i)) = lzByte i)
    (hstream : ∀ j, lzOpSp.getD k 0 ≤ j → j < 40 → s.getByte (BitVec.ofNat 64 (16777162 + j)) = lzStreamByte j) :
    ∃ t, Steps image s (lzOpStepsList.getD k 0) (lzOpStepsList.getD k 0) t ∧
      t.pc = (if lzOpOut.getD (k + 1) 0 < 144 then R + BitVec.ofNat 64 (4 * 22) else R + BitVec.ofNat 64 (4 * 36)) ∧
      t.getReg .x2 = BitVec.ofNat 64 (16777162 + lzOpSp.getD (k + 1) 0) ∧
      t.getReg .x5 = BitVec.ofNat 64 (0xffff70 + lzOpOut.getD (k + 1) 0) ∧
      RegsPreserved [.x2, .x5, .x7, .x28, .x29] s t ∧
      (∀ i < lzOpOut.getD (k + 1) 0, t.getByte (BitVec.ofNat 64 (0xffff70 + i)) = lzByte i) ∧
      (∀ a : Word, a.toNat < 0xffff70 + lzOpOut.getD k 0 ∨ 0xffff70 + lzOpOut.getD (k + 1) 0 ≤ a.toNat → t.getByte a = s.getByte a) ∧
      (∀ wa : Word, wa.toNat < (0xffff70 + lzOpOut.getD k 0) - (0xffff70 + lzOpOut.getD k 0) % 8 ∨ 0xffff70 + lzOpOut.getD (k + 1) 0 ≤ wa.toNat → t.getMem wa = s.getMem wa) := by
  have hok := lzOpOk_all k hk
  dsimp only [LzOpOk] at hok
  rcases hok with ⟨hsp1, hsp2, hout1, hout2, _, hcase⟩
  by_cases hcp : lzOpCp.getD k 0 = 0
  · rw [if_pos hcp] at hcase
    rcases hcase with ⟨harg, hl1, hspN, houtN, hsteps, hsb, hbo⟩
    obtain ⟨t, hst, htpc, htsp, htdst, hreg, htb, htbo, htm⟩ :=
      lz_lit hcode s (16777162 + lzOpSp.getD k 0) (0xffff70 + lzOpOut.getD k 0) (lzOpArg.getD k 0) harg
        hpc hsp hdst hend (by omega) (by omega) (by rw [hstream _ le_rfl (by omega), hsb])
    have htpc' : t.pc = if lzOpOut.getD (k + 1) 0 < 144 then R + BitVec.ofNat 64 (4 * 22) else R + BitVec.ofNat 64 (4 * 36) := by
      by_cases h144 : lzOpOut.getD (k + 1) 0 < 144
      · have hlt : 0xffff70 + lzOpOut.getD k 0 + 1 < 0x1000000 := by omega
        rw [if_pos h144]; rw [if_pos hlt] at htpc; exact htpc
      · have hnlt : ¬ (0xffff70 + lzOpOut.getD k 0 + 1 < 0x1000000) := by omega
        rw [if_neg h144]; rw [if_neg hnlt] at htpc; exact htpc
    refine ⟨t, Steps.of_eq hst (by rw [hsteps]) (by rw [hsteps]), htpc',
      by rw [htsp, hspN]; rfl, by rw [htdst, houtN]; rfl,
      fun r hr => hreg r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with h | h | h | h <;> simp [h])),
      ?_, ?_, ?_⟩
    · intro i hi
      by_cases hi' : i < lzOpOut.getD k 0
      · rw [htbo _ (by intro h; have h1 := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1; omega)]
        exact hprev i hi'
      · have hi_eq : i = lzOpOut.getD k 0 := by omega
        rw [hi_eq, htb, ← hbo]
    · intro a ha; exact htbo a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
    · intro wa hwa; apply htm; intro h; subst h
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at hwa
      have : (0xffff70 + lzOpOut.getD k 0) / 8 * 8 = (0xffff70 + lzOpOut.getD k 0) - (0xffff70 + lzOpOut.getD k 0) % 8 := by omega
      omega
  · rw [if_neg hcp] at hcase
    rcases hcase with ⟨hl3, hl40, hd1, hdOut, hspN, houtN, hsteps, hsb0, hsb1, hmatch⟩
    have hf0 : fetch image s = some (.base (.LBU .x7 .x2 0#12)) := by
      rw [CodeAt.fetch_at hcode 22 0x00014383#32 rfl s hpc]; rfl
    have hlbu0 := lz_lbu_step (by decide) hf0 (16777162 + lzOpSp.getD k 0) hsp (by omega)
    set s1 := (s.setReg .x7 ((s.getByte (BitVec.ofNat 64 (16777162 + lzOpSp.getD k 0))).zeroExtend 64)).setPC (s.pc + 4#64) with hs1
    have hs1pc : s1.pc = R + BitVec.ofNat 64 (4 * 23) := by
      change s.pc + 4#64 = _; rw [hpc]; bv_omega
    have hs1_7 : s1.getReg .x7 = BitVec.ofNat 64 (15 + lzOpLen.getD k 0) := by
      rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hstream _ le_rfl (by omega), hsb0]
      have : ∀ m < 256, (BitVec.ofNat 8 m).zeroExtend 64 = BitVec.ofNat 64 m := by decide +kernel
      exact this _ (by omega)
    have hs1_r : ∀ r, r ≠ .x7 → s1.getReg r = s.getReg r := fun r hr => by
      rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
    have hreg1 : RegsPreserved [.x7] s s1 := fun r hr => hs1_r r (fun h => hr (by simp [h]))
    have hs1_m : ∀ a, s1.getMem a = s.getMem a := fun _ => rfl
    have hstH := symRun_reloc lzSymLitH lzIndepLitH (CodeAt.sub hcode 23 3 (by decide)) s1 hs1pc
      (by simp [Result.obligs, lzSymLitH.res, Oblig.all])
    set s2 := lzSymLitH.res.st.toState s1 (lzSymLitH.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 23)) - 0x1000#64)) with hs2
    have hregH : RegsPreserved [.x2, .x28] s1 s2 := SymState.regsPreserved lzPresLitH s1 _
    have hmemH : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil lzMemNilLitH s1 _
    have hs2pc : s2.pc = R + BitVec.ofNat 64 (4 * 26) := by
      rw [hs2, SymState.toState_pc]
      simp only [lzSymLitH.res, E.eval, CmpOp.eval, BinOp.eval, hs1_7]
      have hge : ∀ l, 3 ≤ l → l ≤ 40 → BitVec.slt (BitVec.ofNat 64 (15 + l) + 18446744073709551600#64) 0#64 = false := by decide +kernel
      rw [hge _ hl3 hl40]; simp only [Bool.false_eq_true, ↓reduceIte]; bv_omega
    have hs2_2 : s2.getReg .x2 = BitVec.ofNat 64 (16777162 + lzOpSp.getD k 0 + 1) := by
      rw [hs2, SymState.toState_getReg]; simp only [lzSymLitH.res, RegFile.get, E.eval, BinOp.eval, hs1_r .x2 (by decide), hsp, bv_ofNat_add]
    have hs2_t3 : s2.getReg .x28 = BitVec.ofNat 64 (lzOpLen.getD k 0 - 1) := by
      rw [hs2, SymState.toState_getReg]; simp only [lzSymLitH.res, RegFile.get, E.eval, BinOp.eval, hs1_7]
      have : ∀ l, 3 ≤ l → l ≤ 40 → BitVec.ofNat 64 (15 + l) + 18446744073709551600#64 = BitVec.ofNat 64 (l - 1) := by decide +kernel
      exact this _ hl3 hl40
    have hf4 : fetch image s2 = some (.base (.LBU .x29 .x2 0#12)) := by
      rw [CodeAt.fetch_at hcode 26 0x00014e83#32 rfl s2 hs2pc]; rfl
    have hlbu1 := lz_lbu_step (by decide) hf4 (16777162 + lzOpSp.getD k 0 + 1) hs2_2 (by omega)
    set s3 := (s2.setReg .x29 ((s2.getByte (BitVec.ofNat 64 (16777162 + lzOpSp.getD k 0 + 1))).zeroExtend 64)).setPC (s2.pc + 4#64) with hs3
    have hs3pc : s3.pc = R + BitVec.ofNat 64 (4 * 27) := by
      change s2.pc + 4#64 = _; rw [hs2pc]; bv_omega
    have hs3_29 : s3.getReg .x29 = BitVec.ofNat 64 (lzOpArg.getD k 0) := by
      rw [hs3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
        getByte_of_memEq hmemH, getByte_of_memEq hs1_m, show BitVec.ofNat 64 (16777162 + lzOpSp.getD k 0 + 1) = BitVec.ofNat 64 (16777162 + (lzOpSp.getD k 0 + 1)) from rfl,
        hstream _ (by omega) (by omega), hsb1]
      have : ∀ m < 256, (BitVec.ofNat 8 m).zeroExtend 64 = BitVec.ofNat 64 m := by decide +kernel
      exact this _ (by omega)
    have hs3_r : ∀ r, r ≠ .x29 → s3.getReg r = s2.getReg r := fun r hr => by
      rw [hs3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
    have hreg3 : RegsPreserved [.x29] s2 s3 := fun r hr => hs3_r r (fun h => hr (by simp [h]))
    have hs3_m : ∀ a, s3.getMem a = s2.getMem a := fun _ => rfl
    have hstCH := symRun_reloc lzSymCpH lzIndepCpH (CodeAt.sub hcode 27 2 (by decide)) s3 hs3pc
      (by simp [Result.obligs, lzSymCpH.res, Oblig.all])
    set s4 := lzSymCpH.res.st.toState s3 (lzSymCpH.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 27)) - 0x1000#64)) with hs4
    have hregCH : RegsPreserved [.x2, .x29] s3 s4 := SymState.regsPreserved lzPresCpH s3 _
    have hmemCH : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil lzMemNilCpH s3 _
    have hs4pc : s4.pc = R + BitVec.ofNat 64 (4 * 29) := by rw [hs4, SymState.toState_pc]; simp only [lzSymCpH.res, E.eval]; bv_omega
    have hs4_2 : s4.getReg .x2 = BitVec.ofNat 64 (16777162 + lzOpSp.getD (k + 1) 0) := by
      rw [hs4, SymState.toState_getReg]; simp only [lzSymCpH.res, RegFile.get, E.eval, BinOp.eval, hs3_r .x2 (by decide), hs2_2, bv_ofNat_add, hspN]
      congr 1
    have hs4_dst : s4.getReg .x5 = BitVec.ofNat 64 (0xffff70 + lzOpOut.getD k 0) := by
      rw [hregCH .x5 (by decide), hs3_r .x5 (by decide), hregH .x5 (by decide), hs1_r .x5 (by decide), hdst]
    have hs4_29 : s4.getReg .x29 = BitVec.ofNat 64 (0xffff70 + lzOpOut.getD k 0 - lzOpArg.getD k 0) := by
      rw [hs4, SymState.toState_getReg]; simp only [lzSymCpH.res, RegFile.get, E.eval, BinOp.eval, hs3_r .x5 (by decide), hregH .x5 (by decide), hs1_r .x5 (by decide), hdst, hs3_29]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega : lzOpArg.getD k 0 < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : 0xffff70 + lzOpOut.getD k 0 < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : 0xffff70 + lzOpOut.getD k 0 - lzOpArg.getD k 0 < 2 ^ 64)]
      omega
    have hs4_t3 : s4.getReg .x28 = BitVec.ofNat 64 (lzOpLen.getD k 0 - 1) := by
      rw [hregCH .x28 (by decide), hs3_r .x28 (by decide), hs2_t3]
    have hs4_end : s4.getReg .x31 = 0x1000000#64 := by
      rw [hregCH .x31 (by decide), hs3_r .x31 (by decide), hregH .x31 (by decide), hs1_r .x31 (by decide), hend]
    obtain ⟨t, hstL, htpc, htdst, hregL, htb, htbo, htm⟩ :=
      lz_cp_loop hcode (lzOpLen.getD k 0 - 1) (lzOpOut.getD k 0) (lzOpArg.getD k 0) s4
        (by omega) (by omega) hd1 hdOut hs4pc hs4_29 hs4_dst hs4_t3 hs4_end
        (fun i hi => by rw [getByte_of_memEq hmemCH, getByte_of_memEq hs3_m, getByte_of_memEq hmemH, getByte_of_memEq hs1_m]; exact hprev i hi)
        (fun j hj => hmatch j (by omega))
    have htpc' : t.pc = if lzOpOut.getD (k + 1) 0 < 144 then R + BitVec.ofNat 64 (4 * 22) else R + BitVec.ofNat 64 (4 * 36) := by
      have hlen1 : lzOpOut.getD k 0 + (lzOpLen.getD k 0 - 1) + 1 = lzOpOut.getD (k + 1) 0 := by omega
      by_cases h144 : lzOpOut.getD (k + 1) 0 < 144
      · have hlt : 0xffff70 + lzOpOut.getD k 0 + (lzOpLen.getD k 0 - 1) + 1 < 0x1000000 := by omega
        rw [if_pos h144]; rw [if_pos hlt] at htpc; exact htpc
      · have hnlt : ¬ (0xffff70 + lzOpOut.getD k 0 + (lzOpLen.getD k 0 - 1) + 1 < 0x1000000) := by omega
        rw [if_neg h144]; rw [if_neg hnlt] at htpc; exact htpc
    have hregS2 : RegsPreserved [.x2, .x5, .x7, .x28, .x29] s s2 :=
      RegsPreserved.trans (c := [.x2, .x5, .x7, .x28, .x29]) hreg1 hregH (by decide) (by decide)
    have hregS4 : RegsPreserved [.x2, .x5, .x7, .x28, .x29] s2 s4 :=
      RegsPreserved.trans (c := [.x2, .x5, .x7, .x28, .x29]) hreg3 hregCH (by decide) (by decide)
    have hregAll : RegsPreserved [.x2, .x5, .x7, .x28, .x29] s t :=
      RegsPreserved.trans (c := [.x2, .x5, .x7, .x28, .x29])
        (RegsPreserved.trans (c := [.x2, .x5, .x7, .x28, .x29]) hregS2 hregS4 (by decide) (by decide))
        hregL (by decide) (by decide)
    have hsH : lzSymLitH.res.steps = 3 := rfl
    have hsC : lzSymCpH.res.steps = 2 := rfl
    have hcH : lzSymLitH.res.cycles = 3 := rfl
    have hcC : lzSymCpH.res.cycles = 2 := rfl
    refine ⟨t, Steps.of_eq ((((hlbu0.trans hstH).trans hlbu1).trans hstCH).trans hstL)
      (by rw [hsH, hsC, hsteps]; omega) (by rw [hcH, hcC, hsteps]; omega),
      htpc', by rw [hregL .x2 (by decide), hs4_2],
      by rw [htdst]; congr 1; omega, hregAll, ?_, ?_, ?_⟩
    · intro i hi
      by_cases hi' : i < lzOpOut.getD k 0
      · rw [htbo _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
          getByte_of_memEq hmemCH, getByte_of_memEq hs3_m, getByte_of_memEq hmemH, getByte_of_memEq hs1_m]
        exact hprev i hi'
      · rw [show BitVec.ofNat 64 (0xffff70 + i) = BitVec.ofNat 64 (0xffff70 + lzOpOut.getD k 0 + (i - lzOpOut.getD k 0)) from by congr 1; omega,
          htb (i - lzOpOut.getD k 0) (by omega), show lzOpOut.getD k 0 + (i - lzOpOut.getD k 0) = i by omega]
    · intro a ha
      rw [htbo a (by omega), getByte_of_memEq hmemCH, getByte_of_memEq hs3_m, getByte_of_memEq hmemH, getByte_of_memEq hs1_m]
    · intro wa hwa
      rw [htm wa (by omega), hmemCH, hs3_m, hmemH, hs1_m]

private theorem lz_loop {image : Image} {R : Word} (hcode : CodeAt image R rodecCode) :
    ∀ n k (s : MachineState), k + n + 1 = 30 →
      s.pc = R + BitVec.ofNat 64 (4 * 22) →
      s.getReg .x2 = BitVec.ofNat 64 (16777162 + lzOpSp.getD k 0) →
      s.getReg .x5 = BitVec.ofNat 64 (0xffff70 + lzOpOut.getD k 0) →
      s.getReg .x31 = 0x1000000#64 →
      (∀ i < lzOpOut.getD k 0, s.getByte (BitVec.ofNat 64 (0xffff70 + i)) = lzByte i) →
      (∀ j, lzOpSp.getD k 0 ≤ j → j < 40 → s.getByte (BitVec.ofNat 64 (16777162 + j)) = lzStreamByte j) →
      ∃ t, Steps image s (lzStepsFrom k (n + 1)) (lzStepsFrom k (n + 1)) t ∧
        t.pc = R + BitVec.ofNat 64 (4 * 36) ∧
        t.getReg .x5 = 0x1000000#64 ∧
        (∀ i < 144, t.getByte (BitVec.ofNat 64 (0xffff70 + i)) = lzByte i) ∧
        (∀ wa : Word, wa.toNat < 0xffff70 ∨ 0x1000000 ≤ wa.toNat → t.getMem wa = s.getMem wa) ∧
        RegsPreserved [.x2, .x5, .x7, .x28, .x29] s t := by
  intro n
  induction n with
  | zero =>
    intro k s hk hpc hsp hdst hend hprev hstream
    obtain rfl : k = 29 := by omega
    obtain ⟨t, hst, htpc, _, htdst, hreg, hbytes, _, hm⟩ := lz_op hcode 29 (by omega) s hpc hsp hdst hend hprev hstream
    have houtEnd : lzOpOut.getD 30 0 = 144 := lzInitBounds.2.2.2
    rw [show 29 + 1 = 30 from rfl, houtEnd] at hbytes hm
    have hlo : 0xffff70 ≤ (0xffff70 + lzOpOut.getD 29 0) - (0xffff70 + lzOpOut.getD 29 0) % 8 := by omega
    rw [houtEnd, if_neg (by decide)] at htpc
    refine ⟨t, Steps.of_eq hst (by simp [lzStepsFrom]) (by simp [lzStepsFrom]), htpc,
      by rw [htdst, houtEnd], fun i hi => hbytes i (by omega),
      fun wa hwa => hm wa (hwa.elim (fun h1 => .inl (by omega)) (fun h2 => .inr (by omega))), hreg⟩
  | succ n ih =>
    intro k s hk hpc hsp hdst hend hprev hstream
    obtain ⟨t1, hst1, ht1pc, ht1sp, ht1dst, hreg1, hprev1, hbo1, hm1⟩ :=
      lz_op hcode k (by omega) s hpc hsp hdst hend hprev hstream
    have hok1 := lzOpOk_all (k + 1) (by omega)
    dsimp only [LzOpOk] at hok1
    have hok1b : lzOpOut.getD (k + 1) 0 < lzOpOut.getD (k + 2) 0 ∧ lzOpOut.getD (k + 2) 0 ≤ 144 := ⟨hok1.2.2.1, hok1.2.2.2.1⟩
    have hout1lt : lzOpOut.getD (k + 1) 0 < 144 := by omega
    rw [if_pos hout1lt] at ht1pc
    have hok0 := lzOpOk_all k (by omega)
    dsimp only [LzOpOk] at hok0
    have hsp1_le : lzOpSp.getD k 0 ≤ lzOpSp.getD (k + 1) 0 := Nat.le_of_lt hok0.1
    have hgap : 0xffff70 + lzOpOut.getD (k + 1) 0 ≤ 16777162 + lzOpSp.getD (k + 1) 0 := hok0.2.2.2.2.1 (by omega)
    have hstream1 : ∀ j, lzOpSp.getD (k + 1) 0 ≤ j → j < 40 → t1.getByte (BitVec.ofNat 64 (16777162 + j)) = lzStreamByte j := fun j hj1 hj2 => by
      rw [hbo1 _ (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
      exact hstream j (by omega) hj2
    obtain ⟨t, hst2, htpc, htdst, hbytes, hm2, hreg2⟩ :=
      ih (k + 1) t1 (by omega) ht1pc ht1sp ht1dst (by rw [hreg1 .x31 (by decide), hend]) hprev1 hstream1
    have hlo : 0xffff70 ≤ (0xffff70 + lzOpOut.getD k 0) - (0xffff70 + lzOpOut.getD k 0) % 8 := by omega
    have hhi1 : lzOpOut.getD (k + 1) 0 ≤ 144 := by omega
    refine ⟨t, Steps.of_eq (hst1.trans hst2) (by simp [lzStepsFrom]) (by simp [lzStepsFrom]), htpc, htdst, hbytes,
      fun wa hwa => by rw [hm2 wa hwa, hm1 wa (hwa.elim (fun h1 => .inl (by omega)) (fun h2 => .inr (by omega)))],
      hreg1.trans hreg2 (fun _ h => h) (fun _ h => h)⟩

private theorem lz_word_eq_of_extractBytes {w1 w2 : Word} (h : ∀ j < 8, extractByte w1 j = extractByte w2 j) : w1 = w2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hj := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) (h (i / 8) (by omega))
  rw [extractByte_getLsbD, extractByte_getLsbD] at hj
  simpa [show i % 8 < 8 by omega, show i / 8 * 8 + i % 8 = i by omega] using hj

private theorem lz_getMem_of_getBytes (t : MachineState)
    (h : ∀ i < 144, t.getByte (BitVec.ofNat 64 (0xffff70 + i)) = lzByte i) :
    ∀ k < 18, t.getMem (BitVec.ofNat 64 (0xffff70 + 8 * k)) = roWords.getD (160 + k) 0 := by
  intro k hk
  rw [← tail18_ro k hk]
  apply lz_word_eq_of_extractBytes
  intro j hj
  have h1 := getByte_aligned_eq t 0xffff70#64 (by decide) k j hj (by rw [BitVec.toNat_ofNat]; omega)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0xffff70 < 2 ^ 64), bv_ofNat_add] at h1
  rw [← h1, h (8 * k + j) (by omega), lzByte, extractByte_bytesToWordLE _ j hj]
  have hlt1 : j < ((tail18Bytes.drop (8 * k)).take 8).length := by
    simp only [List.length_take, List.length_drop, tail18_len]; omega
  have hlt2 : 8 * k + j < tail18Bytes.length := by rw [tail18_len]; omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2,
    Option.getD_some, List.getElem_take, List.getElem_drop]

/-- The full decoder from `rodec` (`0x26e0`) to its tail `j unpack_sig` (`4220` steps). -/
theorem rd_run {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (hpc : s.pc = R) (hsp : s.getReg .x2 = 0xfffe20#64) (hleb : LebAt s) :
    ∃ t, Steps image s 4220 4220 t ∧ t.pc = R + 148#64 ∧ t.getReg .x2 = BitVec.ofNat 64 RODATA_LO ∧
      (∀ k < 178, t.getMem (BitVec.ofNat 64 (RODATA_LO + 8 * k)) = roWords.getD k 0) ∧
      (∀ a : Word, (a.toNat < RODATA_LO ∨ 0x1000000 ≤ a.toNat) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x5, .x6, .x7, .x28, .x29, .x30, .x31] s t := by
  have hstP := symRun_reloc rdSymP rdIndepP (CodeAt.sub hcode 0 5 (by decide)) s
    (by rw [hpc]; exact (BitVec.add_zero R).symm) (by simp [Result.obligs, rdSymP.res, Oblig.all])
  set s1 := rdSymP.res.st.toState s (rdSymP.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 20#64 := by rw [hs1, SymState.toState_pc]; simp only [rdSymP.res, E.eval]; bv_omega
  have hregP : RegsPreserved [.x5, .x29, .x30, .x31] s s1 := SymState.regsPreserved rdPresP s _
  have hmemP : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilP s _
  have hs1_5 : s1.getReg .x5 = BitVec.ofNat 64 (0xfffa70 + 8 * 0) := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, hsp]; rfl
  have hs1_29 : s1.getReg .x29 = 0x0300000000000000#64 := by rw [hs1, SymState.toState_getReg]; simp [rdSymP.res, RegFile.get, E.eval]
  have hs1_30 : s1.getReg .x30 = 0xffffffffffffffc7#64 := by rw [hs1, SymState.toState_getReg]; simp [rdSymP.res, RegFile.get, E.eval]
  have hs1_31 : s1.getReg .x31 = 0xffff70#64 := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, hsp]; rfl
  obtain ⟨s2, hstL, hs2pc, hs2_2, hs2_5, hs2w, hs2m, hregL⟩ :=
    rd_loop hcode 159 0 s1 rfl hs1pc
      (by rw [hregP .x2 (by decide), hsp]; rfl) hs1_5 hs1_29 hs1_30 hs1_31 (fun k hk => absurd hk (Nat.not_lt_zero k))
      (fun i _ h2 => by rw [getByte_of_memEq hmemP]; exact hleb i (by omega))
  have hstTI := symRun_reloc rdSymTailInit rdIndepTailInit (CodeAt.sub hcode 21 1 (by decide)) s2 hs2pc
    (by simp [Result.obligs, rdSymTailInit.res, Oblig.all])
  set s3 := rdSymTailInit.res.st.toState s2 (rdSymTailInit.res.pc.eval s2 + ((R + BitVec.ofNat 64 (4 * 21)) - 0x1000#64)) with hs3
  have hregTI : RegsPreserved [.x31] s2 s3 := SymState.regsPreserved rdPresTailInit s2 _
  have hmemTI : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil rdMemNilTailInit s2 _
  have hs3pc : s3.pc = R + BitVec.ofNat 64 (4 * 22) := by rw [hs3, SymState.toState_pc]; simp only [rdSymTailInit.res, E.eval]; bv_omega
  have hs3_31 : s3.getReg .x31 = 0x1000000#64 := by
    rw [hs3, SymState.toState_getReg]; simp only [rdSymTailInit.res, RegFile.get, E.eval, BinOp.eval, hs2_5]; rfl
  have hs3_2 : s3.getReg .x2 = BitVec.ofNat 64 (0xffffca + lzOpSp.getD 0 0) := by
    rw [hregTI .x2 (by decide), hs2_2, lebOff_end, lzInitBounds.1]
  have hs3_5 : s3.getReg .x5 = BitVec.ofNat 64 (0xffff70 + lzOpOut.getD 0 0) := by
    rw [hregTI .x5 (by decide), hs2_5, lzInitBounds.2.1]
  obtain ⟨s4, hstLZ, hs4pc, hs4_5, hs4_bytes, hs4_mem, hregLZ⟩ :=
    lz_loop hcode 29 0 s3 rfl hs3pc hs3_2 hs3_5 hs3_31 (fun i hi => by rw [lzInitBounds.2.1] at hi; exact absurd hi (Nat.not_lt_zero i))
      (fun j hj1 hj2 => by
        rw [getByte_of_memEq hmemTI]
        unfold MachineState.getByte
        rw [hs2m _ (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; right; omega), hmemP]
        have := hleb (426 + j) (by omega)
        rw [show 0xfffe20 + (426 + j) = 0xffffca + j by omega] at this
        exact this)
  have hstX := symRun_reloc rdSymTailExit rdIndepTailExit (CodeAt.sub hcode 36 1 (by decide)) s4 hs4pc
    (by simp [Result.obligs, rdSymTailExit.res, Oblig.all])
  set t := rdSymTailExit.res.st.toState s4 (rdSymTailExit.res.pc.eval s4 + ((R + BitVec.ofNat 64 (4 * 36)) - 0x1000#64)) with ht
  have hregX : RegsPreserved [.x2] s4 t := SymState.regsPreserved rdPresTailExit s4 _
  have hmemX : ∀ a, t.getMem a = s4.getMem a := SymState.memEq_of_nil rdMemNilTailExit s4 _
  have hP : rdSymP.res.steps = 5 := rfl
  have hTI : rdSymTailInit.res.steps = 1 := rfl
  have hTX : rdSymTailExit.res.steps = 1 := rfl
  have hPc : rdSymP.res.cycles = 5 := rfl
  have hTIc : rdSymTailInit.res.cycles = 1 := rfl
  have hTXc : rdSymTailExit.res.cycles = 1 := rfl
  refine ⟨t, Steps.of_eq (((hstP.trans hstL).trans hstTI).trans (hstLZ.trans hstX))
    (by rw [hP, hTI, hTX, dwStepsFrom_all, lzStepsFrom_all])
    (by rw [hPc, hTIc, hTXc, dwStepsFrom_all, lzStepsFrom_all]),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]; simp only [rdSymTailExit.res, E.eval]; bv_omega
  · rw [ht, SymState.toState_getReg]; simp only [rdSymTailExit.res, RegFile.get, E.eval, BinOp.eval, hs4_5]; rfl
  · intro k hk
    have h18 := lz_getMem_of_getBytes s4 hs4_bytes
    by_cases hk160 : k < 160
    · rw [hmemX, hs4_mem _ (by rw [bv_ofNat_toNat_of_lt (by unfold RODATA_LO; omega)]; left; unfold RODATA_LO; omega),
        hmemTI, hs2w k hk160]
    · have hk' : k - 160 < 18 := by omega
      rw [hmemX, show BitVec.ofNat 64 (RODATA_LO + 8 * k) = BitVec.ofNat 64 (0xffff70 + 8 * (k - 160)) from by congr 1; unfold RODATA_LO; omega,
        h18 (k - 160) hk', show 160 + (k - 160) = k by omega]
  · intro a ha
    rw [hmemX, hs4_mem a (by unfold RODATA_LO at ha; omega), hmemTI, hs2m a (by unfold RODATA_LO at ha; omega), hmemP]
  · exact RegsPreserved.trans (c := [.x2, .x5, .x6, .x7, .x28, .x29, .x30, .x31])
      (RegsPreserved.trans (c := [.x2, .x5, .x6, .x7, .x28, .x29, .x30, .x31])
        (RegsPreserved.trans (c := [.x2, .x5, .x6, .x7, .x28, .x29, .x30, .x31])
          (RegsPreserved.trans (c := [.x2, .x5, .x6, .x7, .x28, .x29, .x30, .x31])
            hregP hregL (by decide) (by decide))
          hregTI (by decide) (by decide))
        hregLZ (by decide) (by decide))
      hregX (by decide) (by decide)

theorem rd_call {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (offC offT : BitVec 21)
    (hfC : fetch image s = some (.base (.JAL .x1 offC)))
    (hR : s.pc + signExtend21 offC = R)
    (hfT : ∀ t : MachineState, t.pc = R + 148#64 → fetch image t = some (.base (.JAL .x0 offT)))
    (hsp : s.getReg .x2 = 0xfffe20#64) (hleb : LebAt s) :
    ∃ t, Steps image s 4222 4222 t ∧ t.pc = R + 148#64 + signExtend21 offT ∧
      t.getReg .x1 = s.pc + 4#64 ∧ t.getReg .x2 = BitVec.ofNat 64 RODATA_LO ∧
      (∀ k < 178, t.getMem (BitVec.ofNat 64 (RODATA_LO + 8 * k)) = decWord k) ∧
      (∀ a : Word, (a.toNat < RODATA_LO ∨ 0x1000000 ≤ a.toNat) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x1, .x2, .x5, .x6, .x7, .x28, .x29, .x30, .x31] s t := by
  have h1 := Steps.of_jal_ra hfC
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 offC) with hs1
  have hs1r : ∀ r, r ≠ .x1 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1_1 : s1.getReg .x1 = s.pc + 4#64 := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨s2, h2, hs2pc, hs2sp, hro, hmem, hreg⟩ := rd_run hcode s1 hR
    (by rw [hs1r .x2 (by decide), hsp]) (hleb.of_getMem_eq fun a _ => hs1m a)
  have h3 := Steps.of_j (hfT s2 hs2pc)
  refine ⟨s2.setPC (s2.pc + signExtend21 offT), Steps.of_eq ((h1.trans h2).trans h3) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show s2.pc + signExtend21 offT = _; rw [hs2pc]
  · rw [MachineState.getReg_setPC, hreg .x1 (by decide), hs1_1]
  · rw [MachineState.getReg_setPC, hs2sp]
  · intro k hk; rw [MachineState.getMem_setPC]; exact hro k hk
  · intro a ha; rw [MachineState.getMem_setPC, hmem a ha, hs1m]
  · intro r hr
    rw [MachineState.getReg_setPC, hreg r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs1r r (fun h => hr (by rw [h]; simp))]

theorem codeAt_rodec : CodeAt verifyImage 0x2638#64 rodecCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1422).take 38 = rodecCode := by decide +kernel
  exact h ▸ List.take_prefix 38 (verifyImage.code.drop 1422)

theorem codeAt_rodecTail : CodeAt verifyImage 0x26cc#64 [0xa14ff06f#32] := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1459).take 1 = [0xa14ff06f#32] := by decide +kernel
  exact h ▸ List.take_prefix 1 (verifyImage.code.drop 1459)

theorem vf_rodec (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = 0xfffe20#64) (hleb : LebAt s) :
    ∃ t, Steps verifyImage s 4222 4222 t ∧ t.pc = VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 RODATA_LO ∧ RodataAt t ∧
      (∀ a : Word, a.toNat < RODATA_LO → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x1, .x2, .x5, .x6, .x7, .x28, .x29, .x30, .x31] s t := by
  have hfC : fetch verifyImage s = some (.base (.JAL .x1 0x1638#21)) := by
    rw [CodeAt.fetch_at codeAt_VF_vf_start 0 0x638010ef#32 rfl s (by rw [hpc]; decide)]; rfl
  obtain ⟨t, h, p, r1, r2, ro, m, r⟩ := rd_call codeAt_rodec s 0x1638#21 0x1ff214#21 hfC (by rw [hpc]; decide)
    (fun t ht => by rw [CodeAt.fetch_at codeAt_rodecTail 0 0xa14ff06f#32 rfl t (by rw [ht]; decide)]; rfl) hsp hleb
  exact ⟨t, h, by rw [p]; decide, by rw [r1, hpc]; decide, r2, ro, fun a ha => m a (.inl ha), r⟩

end ShrincsGolfCandidate.S2769.Machine.Rodec

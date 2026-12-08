import ShrincsGolfCandidate.S2795.Machine.Rod

/-!
# Start-up table decoder (`rodec`) for the sign and verify images

`signImage` and `verifyImage` carry `roBytes` (509 bytes) in place of the 1,240-byte table `roWords`: each dword is
a big-endian string of 7-bit groups whose last byte has bit 7 set. Read with `lb`, the accumulator ends as
`N - 128`; `N - 32` is the dword, except that a single byte with group `0..31` copies the dword `32 - group` places
back. Their `dataBase` (and initial `sp`) is `0xfffe00`.

`CODE_rodec` expands the stream into a scratch area just below the table (`0xfff648 .. 0xfffb20`, disjoint from the
stream), copies the 155 dwords up to the table at `RODATA_LO = 0xfffb20`, and leaves `sp = a3 = RODATA_LO`. From there
the original proofs apply (`RodataAt`). The first-stage lemmas (`rd_byte` .. `rd_loop`) are those of the 2,803
family's decoder with the constants of this table.
-/

namespace ShrincsGolfCandidate.S2795.Machine.Rodec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.RodInit

set_option maxRecDepth 8000

/-! ### Stream data facts -/

/-- Stream offset of dword `d` (`lebOff 155 = 509`). -/
def lebOffs : List Nat := [
  0, 1, 3, 4, 5, 6, 8, 11, 14, 19, 28, 35, 45, 48, 49, 51, 53, 54, 56, 57, 58, 59, 61, 64,
  67, 72, 81, 88, 98, 101, 103, 105, 107, 108, 109, 110, 111, 112, 113, 114, 117, 118, 119, 120, 121, 122, 123, 125,
  127, 128, 130, 131, 132, 133, 134, 135, 138, 139, 140, 141, 142, 143, 145, 147, 149, 158, 168, 174, 179, 182, 189, 192,
  200, 203, 206, 209, 210, 211, 213, 215, 216, 217, 218, 220, 222, 231, 240, 249, 258, 267, 276, 285, 294, 303, 312, 321,
  330, 339, 348, 357, 366, 368, 369, 370, 379, 381, 382, 383, 392, 393, 394, 395, 396, 397, 398, 399, 408, 410, 411, 412,
  421, 423, 424, 425, 430, 431, 432, 433, 434, 435, 436, 437, 446, 449, 450, 451, 458, 459, 460, 461, 462, 463, 464, 465,
  474, 483, 489, 490, 499, 500, 504, 505, 506, 507, 508, 509]

def lebOff (d : Nat) : Nat := lebOffs.getD d 0

/-- How many dwords back dword `d` is copied from; `0` for a literal. -/
def cpDists : List Nat := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 32, 32, 0, 32, 32, 32, 32, 32, 12, 0, 0,
  0, 0, 0, 0, 0, 32, 32, 0, 32, 32, 32, 32, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 20, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]

def cpDist (d : Nat) : Nat := cpDists.getD d 0

/-- Stream byte `j` as `lb` loads it. -/
def sbyte (j : Nat) : Word := (roBytes.getD j 0#8).signExtend 64

/-- One `slli`/`add` round. -/
def accStep (acc : Word) (j : Nat) : Word := (acc <<< 7) + sbyte j

/-- `accStep` over stream bytes `j .. j + n - 1`. -/
def accFrom (acc : Word) (j : Nat) : Nat → Word
  | 0 => acc
  | n + 1 => accFrom (accStep acc j) (j + 1) n

/-- The dwords the first stage writes: the table's first 155. -/
abbrev decWord (d : Nat) : Word := roWords.getD d 0

/-- `a2` after the bytes of dword `d`. -/
def dwAcc (d : Nat) : Word := accFrom 0#64 (lebOff d) (lebOff (d + 1) - lebOff d)

/-- Dword `d`: last-byte marks, and the literal or the copy. -/
abbrev DwOk (d : Nat) : Prop :=
  lebOff d < lebOff (d + 1) ∧ lebOff (d + 1) ≤ 509 ∧
  (∀ j ∈ List.range' (lebOff d) (lebOff (d + 1) - lebOff d - 1), BitVec.slt (sbyte j) 0#64 = false) ∧
  BitVec.slt (sbyte (lebOff (d + 1) - 1)) 0#64 = true ∧
  (if cpDist d = 0 then
    BitVec.ult (dwAcc d + 96#64) (sbyte (lebOff (d + 1) - 1)) = true ∧ dwAcc d + 96#64 = decWord d
  else
    BitVec.ult (dwAcc d + 96#64) (sbyte (lebOff (d + 1) - 1)) = false ∧ cpDist d ≤ d ∧
      ((dwAcc d + 96#64) <<< 3) + BitVec.ofNat 64 (0xfff648 + 8 * d) = BitVec.ofNat 64 (0xfff648 + 8 * (d - cpDist d)) ∧
      decWord (d - cpDist d) = decWord d)

theorem dwOk_all : ∀ d < 155, DwOk d := by decide +kernel

theorem lebOff_end : lebOff 155 = 509 := by decide



/-- Steps for dword `d`, and for dwords `d .. d + n - 1`. -/
def dwSteps (d : Nat) : Nat := 6 + 5 * (lebOff (d + 1) - lebOff d) + if cpDist d = 0 then 0 else 3

def dwStepsFrom (d : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => dwSteps d + dwStepsFrom (d + 1) n

theorem dwStepsFrom_all : dwStepsFrom 0 155 = 3538 := by decide +kernel

theorem getByte_of_memEq {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (a : Word) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [h]

private theorem ofNat_ne {a b : Nat} (h : a ≠ b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro h'
  have h2 := congrArg BitVec.toNat h'
  rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at h2
  exact h h2


/-! ### `lb` and `sb` from a register base -/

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

/-! ### `ld` and `sh` from a register base -/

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


private def rdBlkP : List (BitVec 32) := (CODE_rodec.drop 0).take 2
private def rdBlkD : List (BitVec 32) := (CODE_rodec.drop 2).take 1
private def rdBlkB : List (BitVec 32) := (CODE_rodec.drop 4).take 4
private def rdBlkT : List (BitVec 32) := (CODE_rodec.drop 8).take 2
private def rdBlkC : List (BitVec 32) := (CODE_rodec.drop 10).take 2
private def rdBlkW : List (BitVec 32) := (CODE_rodec.drop 13).take 3

shrincs_block rdSymP := symRun {} rdBlkP 0x1000#64 3
shrincs_block rdSymD := symRun {} rdBlkD 0x1000#64 2
shrincs_block rdSymB := symRun {} rdBlkB 0x1000#64 5
shrincs_block rdSymT := symRun {} rdBlkT 0x1000#64 3
shrincs_block rdSymC := symRun {} rdBlkC 0x1000#64 3
shrincs_block rdSymW := symRun {} rdBlkW 0x1000#64 4

private theorem rdIndepP : allPcIndep rdBlkP = true := rfl
private theorem rdIndepD : allPcIndep rdBlkD = true := rfl
private theorem rdIndepB : allPcIndep rdBlkB = true := rfl
private theorem rdIndepT : allPcIndep rdBlkT = true := rfl
private theorem rdIndepC : allPcIndep rdBlkC = true := rfl
private theorem rdIndepW : allPcIndep rdBlkW = true := rfl
private theorem rdPresP : regFilePreserved [.x11, .x13] rdSymP.res.st.regs = true := rfl
private theorem rdPresD : regFilePreserved [.x12] rdSymD.res.st.regs = true := rfl
private theorem rdPresB : regFilePreserved [.x2, .x12] rdSymB.res.st.regs = true := rfl
private theorem rdPresT : regFilePreserved [.x15] rdSymT.res.st.regs = true := rfl
private theorem rdPresC : regFilePreserved [.x15] rdSymC.res.st.regs = true := rfl
private theorem rdPresW : regFilePreserved [.x11] rdSymW.res.st.regs = true := rfl
private theorem rdMemNilP : rdSymP.res.st.mem = [] := rfl
private theorem rdMemNilD : rdSymD.res.st.mem = [] := rfl
private theorem rdMemNilB : rdSymB.res.st.mem = [] := rfl
private theorem rdMemNilT : rdSymT.res.st.mem = [] := rfl
private theorem rdMemNilC : rdSymC.res.st.mem = [] := rfl


/-! ### Stage 1: the dword stream -/

/-- One stream byte: `lb a4, 0(sp)` and `[addi sp, slli, add, bgez]` (`5` steps). -/
private theorem rd_byte {image : Image} {R : Word} (hcode : CodeAt image R CODE_rodec)
    (s : MachineState) (j : Nat) (hj : j < 509) (hpc : s.pc = R + 12#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffe00 + j))
    (hb : s.getByte (BitVec.ofNat 64 (0xfffe00 + j)) = roBytes.getD j 0#8) :
    ∃ t, Steps image s 5 5 t ∧
      t.pc = (if BitVec.slt (sbyte j) 0#64 = true then R + 32#64 else R + 12#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffe00 + (j + 1)) ∧
      t.getReg .x12 = accStep (s.getReg .x12) j ∧
      t.getReg .x14 = sbyte j ∧
      RegsPreserved [.x2, .x12, .x14] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hf : fetch image s = some (.base (.LB .x14 .x2 0#12)) := by
    rw [CodeAt.fetch_at hcode 3 0x00010703#32 rfl s (by rw [hpc])]; rfl
  have haddr : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffe00 + j) := by
    rw [hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : accessValid (s.getReg .x2 + signExtend12 0#12) 1 = true := by
    rw [haddr]
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have hlb := Steps.of_lb hf hv
  set s1 := (s.setReg .x14 ((s.getByte (s.getReg .x2 + signExtend12 0#12)).signExtend 64)).setPC
    (s.pc + 4#64) with hs1
  have hs1pc : s1.pc = R + BitVec.ofNat 64 (4 * 4) := by
    show s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hs1_14 : s1.getReg .x14 = sbyte j := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr, hb]; rfl
  have hs1_ne : ∀ r, r ≠ .x14 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hst := symRun_reloc rdSymB rdIndepB (CodeAt.sub hcode 4 4 (by decide)) s1 hs1pc
    (by simp [Result.obligs, rdSymB.res, Oblig.all])
  set t := rdSymB.res.st.toState s1 (rdSymB.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 4)) - 0x1000#64)) with ht
  have hregB : RegsPreserved [.x2, .x12] s1 t := SymState.regsPreserved rdPresB s1 _
  refine ⟨t, Steps.of_eq (hlb.trans hst) (by simp [rdSymB.res]) (by simp [rdSymB.res]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymB.res, E.eval, CmpOp.eval, hs1_14]
    by_cases hc : BitVec.slt (sbyte j) 0#64 = true
    · simp only [hc, ↓reduceIte, Bool.not_true, Bool.false_eq_true]; bv_omega
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, ↓reduceIte, Bool.not_false, Bool.false_eq_true]; bv_omega
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymB.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x2 (by decide), hsp, bv_ofNat_add, Nat.add_assoc]
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymB.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x12 (by decide), hs1_14]
    rfl
  · rw [hregB .x14 (by decide), hs1_14]
  · intro r hr
    rw [hregB r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs1_ne r (fun h => hr (by rw [h]; simp))]
  · intro a; rw [SymState.memEq_of_nil rdMemNilB s1 _ a, hs1_mem]

/-- The bytes of one dword, from stream offset `j` to its end `e`. -/
private theorem rd_bytes {image : Image} {R : Word} (hcode : CodeAt image R CODE_rodec)
    (e : Nat) (he : e ≤ 509) (hlast : BitVec.slt (sbyte (e - 1)) 0#64 = true) :
    ∀ n j (s : MachineState), j + n + 1 = e →
      (∀ j', j ≤ j' → j' + 1 < e → BitVec.slt (sbyte j') 0#64 = false) →
      s.pc = R + 12#64 → s.getReg .x2 = BitVec.ofNat 64 (0xfffe00 + j) →
      (∀ i, j ≤ i → i < e → s.getByte (BitVec.ofNat 64 (0xfffe00 + i)) = roBytes.getD i 0#8) →
      ∃ t, Steps image s (5 * (n + 1)) (5 * (n + 1)) t ∧ t.pc = R + 32#64 ∧
        t.getReg .x2 = BitVec.ofNat 64 (0xfffe00 + e) ∧
        t.getReg .x12 = accFrom (s.getReg .x12) j (n + 1) ∧
        t.getReg .x14 = sbyte (e - 1) ∧
        RegsPreserved [.x2, .x12, .x14] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro j s hje _ hpc hsp hbytes
    obtain ⟨t, hst, htpc, ht2, ht12, ht14, hreg, hmem⟩ :=
      rd_byte hcode s j (by omega) hpc hsp (hbytes j le_rfl (by omega))
    have hje' : j = e - 1 := by omega
    refine ⟨t, hst, by rw [htpc, hje', hlast]; rfl, by rw [ht2, show j + 1 = e by omega], by rw [ht12]; rfl,
      by rw [ht14, hje'], hreg, hmem⟩
  | succ n ih =>
    intro j s hje hmsb hpc hsp hbytes
    obtain ⟨t1, hst1, ht1pc, ht12, ht112, _, hreg1, hmem1⟩ :=
      rd_byte hcode s j (by omega) hpc hsp (hbytes j le_rfl (by omega))
    have ht1pc' : t1.pc = R + 12#64 := by rw [ht1pc, hmsb j le_rfl (by omega)]; rfl
    obtain ⟨t, hst, htpc, ht2, ht12', ht14, hreg, hmem⟩ := ih (j + 1) t1 (by omega)
      (fun j' h1 h2 => hmsb j' (by omega) h2) ht1pc' ht12
      (fun i h1 h2 => by rw [getByte_of_memEq hmem1]; exact hbytes i (by omega) h2)
    refine ⟨t, Steps.of_eq (hst1.trans hst) (by omega) (by omega), htpc, ht2, ?_, ht14,
      hreg1.trans hreg (fun _ h => h) (fun _ h => h), fun a => by rw [hmem a, hmem1 a]⟩
    rw [ht12', ht112]; rfl

/-- From the last byte to the store: `a5` is dword `d`, a literal (`2` steps) or a copy (`5`). -/
private theorem rd_value {image : Image} {R : Word} (hcode : CodeAt image R CODE_rodec)
    (d : Nat) (hd : d < 155) (s : MachineState) (hpc : s.pc = R + 32#64)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (0xfff648 + 8 * d))
    (ha2 : s.getReg .x12 = dwAcc d) (ha4 : s.getReg .x14 = sbyte (lebOff (d + 1) - 1))
    (hwords : ∀ k < d, s.getMem (BitVec.ofNat 64 (0xfff648 + 8 * k)) = decWord k) :
    ∃ t, Steps image s (2 + if cpDist d = 0 then 0 else 3) (2 + if cpDist d = 0 then 0 else 3) t ∧
      t.pc = R + 52#64 ∧ t.getReg .x15 = decWord d ∧ RegsPreserved [.x15] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨_, _, _, _, hval⟩ := dwOk_all d hd
  have hstT := symRun_reloc rdSymT rdIndepT (CodeAt.sub hcode 8 2 (by decide)) s
    (by rw [hpc]) (by simp [Result.obligs, rdSymT.res, Oblig.all])
  set s1 := rdSymT.res.st.toState s (rdSymT.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 8)) - 0x1000#64)) with hs1
  have hregT : RegsPreserved [.x15] s s1 := SymState.regsPreserved rdPresT s _
  have hmemT : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilT s _
  have hs1_15 : s1.getReg .x15 = dwAcc d + 96#64 := by
    rw [hs1, SymState.toState_getReg]
    simp only [rdSymT.res, RegFile.get, E.eval, BinOp.eval, ha2]
  have hs1pc : s1.pc = if BitVec.ult (dwAcc d + 96#64) (sbyte (lebOff (d + 1) - 1)) = true
      then R + 52#64 else R + 40#64 := by
    rw [hs1, SymState.toState_pc]
    simp only [rdSymT.res, E.eval, CmpOp.eval, BinOp.eval, ha2, ha4]
    by_cases hc : BitVec.ult (dwAcc d + 96#64) (sbyte (lebOff (d + 1) - 1)) = true
    · simp only [hc, ↓reduceIte]; bv_omega
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]; bv_omega
  by_cases hcp : cpDist d = 0
  · rw [if_pos hcp] at hval
    rw [if_pos hval.1] at hs1pc
    exact ⟨s1, Steps.of_eq hstT (by simp [rdSymT.res, hcp]) (by simp [rdSymT.res, hcp]), hs1pc,
      by rw [hs1_15, hval.2], hregT, hmemT⟩
  · rw [if_neg hcp] at hval
    obtain ⟨hlt, hle, haddr, hw⟩ := hval
    rw [hlt, if_neg (by decide)] at hs1pc
    have hstC := symRun_reloc rdSymC rdIndepC (CodeAt.sub hcode 10 2 (by decide)) s1
      (by rw [hs1pc]) (by simp [Result.obligs, rdSymC.res, Oblig.all])
    set s2 := rdSymC.res.st.toState s1 (rdSymC.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 10)) - 0x1000#64)) with hs2
    have hregC : RegsPreserved [.x15] s1 s2 := SymState.regsPreserved rdPresC s1 _
    have hmemC : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil rdMemNilC s1 _
    have hs2pc : s2.pc = R + 48#64 := by
      rw [hs2, SymState.toState_pc]; simp only [rdSymC.res, E.eval]; bv_omega
    have hs2_15 : s2.getReg .x15 = BitVec.ofNat 64 (0xfff648 + 8 * (d - cpDist d)) := by
      rw [← haddr, hs2, SymState.toState_getReg]
      simp only [rdSymC.res, RegFile.get, E.eval, BinOp.eval, hs1_15, hregT .x11 (by decide), ha1]
      rfl
    obtain ⟨s3, hst3, hs3pc, hs3_15, hs3r, hs3m⟩ := ld_step (A := 0xfff648 + 8 * (d - cpDist d)) (by decide)
      (show fetch image s2 = some (.base (.LD .x15 .x15 0#12)) by
        rw [CodeAt.fetch_at hcode 12 0x0007b783#32 rfl s2 (by rw [hs2pc])]; rfl)
      hs2_15 (by omega) (by omega)
    refine ⟨s3, Steps.of_eq ((hstT.trans hstC).trans hst3) (by simp [rdSymT.res, rdSymC.res, hcp])
      (by simp [rdSymT.res, rdSymC.res, hcp]), by rw [hs3pc, hs2pc]; bv_omega, ?_, ?_, ?_⟩
    · rw [hs3_15, hmemC, hmemT, hwords _ (by omega), hw]
    · intro r hr
      rw [hs3r r (fun h => hr (by rw [h]; simp)), hregC r hr, hregT r hr]
    · intro a; rw [hs3m, hmemC, hmemT]

/-- One dword: `li a2, 0`, its bytes, its value, then `[sd, addi, bltu]`. -/
private theorem rd_dword {image : Image} {R : Word} (hcode : CodeAt image R CODE_rodec)
    (d : Nat) (hd : d < 155) (s : MachineState) (hpc : s.pc = R + 8#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffe00 + lebOff d))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (0xfff648 + 8 * d))
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 0xfffb20)
    (hwords : ∀ k < d, s.getMem (BitVec.ofNat 64 (0xfff648 + 8 * k)) = decWord k)
    (hbytes : ∀ i, lebOff d ≤ i → i < 509 →
      s.getByte (BitVec.ofNat 64 (0xfffe00 + i)) = roBytes.getD i 0#8) :
    ∃ t, Steps image s (dwSteps d) (dwSteps d) t ∧
      t.pc = (if d + 1 < 155 then R + 8#64 else R + 64#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffe00 + lebOff (d + 1)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (0xfff648 + 8 * (d + 1)) ∧
      t.getReg .x12 = dwAcc d ∧ t.getReg .x15 = decWord d ∧
      t.getMem (BitVec.ofNat 64 (0xfff648 + 8 * d)) = decWord d ∧
      (∀ a, a ≠ BitVec.ofNat 64 (0xfff648 + 8 * d) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x11, .x12, .x14, .x15] s t := by
  obtain ⟨hlt, hle, hmsb, hlast, _⟩ := dwOk_all d hd
  -- `li a2, 0`
  have hstD := symRun_reloc rdSymD rdIndepD (CodeAt.sub hcode 2 1 (by decide)) s
    (by rw [hpc]) (by simp [Result.obligs, rdSymD.res, Oblig.all])
  set s1 := rdSymD.res.st.toState s (rdSymD.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 2)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 12#64 := by
    rw [hs1, SymState.toState_pc]; simp only [rdSymD.res, E.eval]; bv_omega
  have hs1_12 : s1.getReg .x12 = 0#64 := by
    rw [hs1, SymState.toState_getReg]; simp [rdSymD.res, RegFile.get, E.eval]
  have hregD : RegsPreserved [.x12] s s1 := SymState.regsPreserved rdPresD s _
  have hmemD : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilD s _
  -- the bytes
  obtain ⟨s2, hstB, hs2pc, hs2_2, hs2_12, hs2_14, hregB, hmemB⟩ :=
    rd_bytes hcode (lebOff (d + 1)) hle hlast (lebOff (d + 1) - lebOff d - 1) (lebOff d) s1 (by omega)
      (fun j' h1 h2 => hmsb j' (List.mem_range'_1.mpr ⟨h1, by omega⟩)) hs1pc
      (by rw [hregD .x2 (by decide), hsp])
      (fun i h1 h2 => by rw [getByte_of_memEq hmemD]; exact hbytes i h1 (by omega))
  rw [hs1_12, show lebOff (d + 1) - lebOff d - 1 + 1 = lebOff (d + 1) - lebOff d by omega] at hs2_12
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 (0xfff648 + 8 * d) := by
    rw [hregB .x11 (by decide), hregD .x11 (by decide), ha1]
  -- the value
  obtain ⟨s3, hstV, hs3pc, hs3_15, hregV, hmemV⟩ := rd_value hcode d hd s2 hs2pc hs2_11 hs2_12 hs2_14
    (fun k hk => by rw [hmemB, hmemD]; exact hwords k hk)
  have hs3_11 : s3.getReg .x11 = BitVec.ofNat 64 (0xfff648 + 8 * d) := by rw [hregV .x11 (by decide), hs2_11]
  have hs3_13 : s3.getReg .x13 = BitVec.ofNat 64 0xfffb20 := by
    rw [hregV .x13 (by decide), hregB .x13 (by decide), hregD .x13 (by decide), ha3]
  -- `[sd a5, 0(a1); addi a1, a1, 8; bltu a1, a3, rodec_dw]`
  have hstW := symRun_reloc rdSymW rdIndepW (CodeAt.sub hcode 13 3 (by decide)) s3
    (by rw [hs3pc]) (by
      simp only [Result.obligs, rdSymW.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_11, BitVec.add_zero]
      apply accessValid_of_nat
      · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
      · rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  set t := rdSymW.res.st.toState s3 (rdSymW.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 13)) - 0x1000#64)) with ht
  have hregW : RegsPreserved [.x11] s3 t := SymState.regsPreserved rdPresW s3 _
  refine ⟨t, Steps.of_eq (((hstD.trans hstB).trans hstV).trans hstW)
    (by simp only [rdSymD.res, rdSymW.res, dwSteps]; omega)
    (by simp only [rdSymD.res, rdSymW.res, dwSteps]; omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymW.res, E.eval, CmpOp.eval, BinOp.eval, hs3_11, hs3_13, bv_ofNat_add]
    have hult : BitVec.ult (BitVec.ofNat 64 (0xfff648 + 8 * d + 8)) (BitVec.ofNat 64 0xfffb20) =
        decide (d + 1 < 155) := by
      unfold BitVec.ult
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
    by_cases hc : d + 1 < 155
    · simp only [hult, hc, decide_true, ↓reduceIte]; bv_omega
    · simp only [hult, hc, decide_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
  · rw [hregW .x2 (by decide), hregV .x2 (by decide), hs2_2]
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymW.res, RegFile.get, E.eval, BinOp.eval, hs3_11, bv_ofNat_add]
    congr 1
  · rw [hregW .x12 (by decide), hregV .x12 (by decide), hs2_12]; rfl
  · rw [hregW .x15 (by decide), hs3_15]
  · rw [ht, SymState.toState_getMem]
    simp only [rdSymW.res, memEval, Addr.eval, E.eval, hs3_11, BitVec.add_zero, ↓reduceIte, hs3_15]
  · intro a ha
    rw [ht, SymState.toState_getMem]
    simp only [rdSymW.res, memEval, Addr.eval, E.eval, hs3_11, BitVec.add_zero, ha, ↓reduceIte]
    rw [hmemV a, hmemB a, hmemD a]
  · exact ((RegsPreserved.trans (c := [.x2, .x11, .x12, .x14, .x15]) hregD hregB (by decide) (by decide)).trans
      hregV (c := [.x2, .x11, .x12, .x14, .x15]) (by decide) (by decide)).trans hregW (by decide) (by decide)

private theorem dw_addr_ne {k d : Nat} (hk : k ≠ d) (hd : d < 155) (hk' : k < 155) :
    BitVec.ofNat 64 (0xfff648 + 8 * k) ≠ BitVec.ofNat 64 (0xfff648 + 8 * d) :=
  ofNat_ne (by omega) (by omega) (by omega)

/-- A dword store below `0xfffb20` leaves the image data bytes alone. -/
private theorem data_byte_of_store {s t : MachineState} {d : Nat} (hd : d < 155)
    (hm : ∀ a, a ≠ BitVec.ofNat 64 (0xfff648 + 8 * d) → t.getMem a = s.getMem a) (i : Nat) (hi : i < 509) :
    t.getByte (BitVec.ofNat 64 (0xfffe00 + i)) = s.getByte (BitVec.ofNat 64 (0xfffe00 + i)) := by
  unfold MachineState.getByte
  rw [hm _ (fun h => by
    have h' := congrArg BitVec.toNat h
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'
    omega)]

/-- Dwords `d .. 154`. -/
private theorem rd_loop {image : Image} {R : Word} (hcode : CodeAt image R CODE_rodec) :
    ∀ n d (s : MachineState), d + n = 154 → s.pc = R + 8#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffe00 + lebOff d) →
      s.getReg .x11 = BitVec.ofNat 64 (0xfff648 + 8 * d) →
      s.getReg .x13 = BitVec.ofNat 64 0xfffb20 →
      (∀ k < d, s.getMem (BitVec.ofNat 64 (0xfff648 + 8 * k)) = decWord k) →
      (∀ i, lebOff d ≤ i → i < 509 →
        s.getByte (BitVec.ofNat 64 (0xfffe00 + i)) = roBytes.getD i 0#8) →
      ∃ t, Steps image s (dwStepsFrom d (n + 1)) (dwStepsFrom d (n + 1)) t ∧
        t.pc = R + 64#64 ∧ t.getReg .x2 = BitVec.ofNat 64 (0xfffe00 + 509) ∧
        t.getReg .x11 = BitVec.ofNat 64 (0xfff648 + 8 * 155) ∧
        (∀ k < 155, t.getMem (BitVec.ofNat 64 (0xfff648 + 8 * k)) = decWord k) ∧
        (∀ i, 509 ≤ i → i < 509 →
          t.getByte (BitVec.ofNat 64 (0xfffe00 + i)) = roBytes.getD i 0#8) ∧
        (∀ a : Word, a.toNat < 0xfff648 → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2, .x11, .x12, .x14, .x15] s t := by
  intro n
  induction n with
  | zero =>
    intro d s hdn hpc hsp ha1 ha3 hwords hbytes
    obtain rfl : d = 154 := by omega
    obtain ⟨hlt, hle, _⟩ := dwOk_all 154 (by decide)
    obtain ⟨t, hst, htpc, ht2, ht11, _, _, htw, htm, hreg⟩ := rd_dword hcode 154 (by decide) s hpc hsp ha1 ha3
      hwords (fun i h1 h2 => hbytes i h1 (by omega))
    refine ⟨t, hst, by rw [htpc]; rfl, by rw [ht2, lebOff_end], ht11, ?_, ?_, ?_, hreg⟩
    · intro k hk
      by_cases hk5 : k = 154
      · rw [hk5]; exact htw
      · rw [htm _ (dw_addr_ne hk5 (by decide) hk)]; exact hwords k (by omega)
    · intro i h1 h2
      rw [data_byte_of_store (by decide) htm i h2]
      exact hbytes i (by omega) h2
    · intro a ha
      exact htm a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
  | succ n ih =>
    intro d s hdn hpc hsp ha1 ha3 hwords hbytes
    obtain ⟨hlt, hle, _⟩ := dwOk_all d (by omega)
    obtain ⟨t1, hst1, ht1pc, ht12, ht111, _, _, ht1w, ht1m, hreg1⟩ := rd_dword hcode d (by omega) s hpc hsp ha1 ha3
      hwords (fun i h1 h2 => hbytes i h1 (by omega))
    have ht1pc' : t1.pc = R + 8#64 := by rw [ht1pc, if_pos (by omega)]
    obtain ⟨t, hst, htpc, ht2, ht11, htw, httail, htm, hreg⟩ := ih (d + 1) t1 (by omega) ht1pc' ht12 ht111
      (by rw [hreg1 .x13 (by decide), ha3])
      (fun k hk => by
        by_cases hkd : k = d
        · rw [hkd]; exact ht1w
        · rw [ht1m _ (dw_addr_ne hkd (by omega) (by omega))]; exact hwords k (by omega))
      (fun i h1 h2 => by
        rw [data_byte_of_store (by omega) ht1m i h2]
        exact hbytes i (by omega) h2)
    refine ⟨t, hst1.trans hst, htpc, ht2, ht11, htw, httail, fun a ha => ?_,
      hreg1.trans hreg (fun _ h => h) (fun _ h => h)⟩
    rw [htm a ha, ht1m a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)]

/-! ### The copy to the table's address -/

private def rdBlkQ : List (BitVec 32) := (CODE_rodec.drop 16).take 1
private def rdBlkY : List (BitVec 32) := (CODE_rodec.drop 17).take 4
private def rdBlkZ : List (BitVec 32) := (CODE_rodec.drop 21).take 1

shrincs_block rdSymQ := symRun {} rdBlkQ 0x1000#64 2
shrincs_block rdSymY := symRun {} rdBlkY 0x1000#64 5
shrincs_block rdSymZ := symRun {} rdBlkZ 0x1000#64 2

private theorem rdIndepQ : allPcIndep rdBlkQ = true := rfl
private theorem rdIndepY : allPcIndep rdBlkY = true := rfl
private theorem rdIndepZ : allPcIndep rdBlkZ = true := rfl
private theorem rdPresQ : regFilePreserved [.x11] rdSymQ.res.st.regs = true := rfl
private theorem rdPresY : regFilePreserved [.x11, .x15] rdSymY.res.st.regs = true := rfl
private theorem rdPresZ : regFilePreserved [.x2] rdSymZ.res.st.regs = true := rfl
private theorem rdMemNilQ : rdSymQ.res.st.mem = [] := rfl
private theorem rdMemNilZ : rdSymZ.res.st.mem = [] := rfl

/-- One dword of the copy (`[ld a5, 0(a1); sd a5, 1240(a1); addi a1, a1, 8; bltu a1, a3, cp]`). -/
private theorem cp_step {image : Image} {R : Word} (hcode : CodeAt image R CODE_rodec)
    (i : Nat) (hi : i < 155) (s : MachineState) (hpc : s.pc = R + 68#64)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (0xfff648 + 8 * i)) (ha3 : s.getReg .x13 = BitVec.ofNat 64 0xfffb20) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = (if i + 1 < 155 then R + 68#64 else R + 84#64) ∧
      t.getReg .x11 = BitVec.ofNat 64 (0xfff648 + 8 * (i + 1)) ∧
      t.getMem (BitVec.ofNat 64 (0xfffb20 + 8 * i)) = s.getMem (BitVec.ofNat 64 (0xfff648 + 8 * i)) ∧
      (∀ a, a ≠ BitVec.ofNat 64 (0xfffb20 + 8 * i) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x11, .x15] s t := by
  have hdst : BitVec.ofNat 64 (0xfff648 + 8 * i) + 1240#64 = BitVec.ofNat 64 (0xfffb20 + 8 * i) := by
    rw [show (1240#64 : Word) = BitVec.ofNat 64 1240 from rfl, bv_ofNat_add]; congr 1; omega
  have hst := symRun_reloc rdSymY rdIndepY (CodeAt.sub hcode 17 4 (by decide)) s (by rw [hpc]) (by
    simp only [Result.obligs, rdSymY.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ha1, hdst, BitVec.add_zero]
    refine ⟨?_, ?_⟩ <;>
      (apply accessValid_of_nat
       · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
       · rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
  set t := rdSymY.res.st.toState s (rdSymY.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 17)) - 0x1000#64)) with ht
  have hreg : RegsPreserved [.x11, .x15] s t := SymState.regsPreserved rdPresY s _
  refine ⟨t, Steps.of_eq hst (by simp [rdSymY.res]) (by simp [rdSymY.res]), ?_, ?_, ?_, ?_, hreg⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymY.res, E.eval, CmpOp.eval, BinOp.eval, ha1, ha3, bv_ofNat_add]
    have hult : BitVec.ult (BitVec.ofNat 64 (0xfff648 + 8 * i + 8)) (BitVec.ofNat 64 0xfffb20) = decide (i + 1 < 155) := by
      unfold BitVec.ult
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
    by_cases hc : i + 1 < 155
    · simp only [hult, hc, decide_true, ↓reduceIte]; bv_omega
    · simp only [hult, hc, decide_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymY.res, RegFile.get, E.eval, BinOp.eval, ha1, bv_ofNat_add]
    congr 1
  · rw [ht, SymState.toState_getMem]
    simp only [rdSymY.res, memEval, Addr.eval, E.eval, ha1, hdst, BitVec.add_zero, ↓reduceIte]
  · intro a ha
    rw [ht, SymState.toState_getMem]
    simp only [rdSymY.res, memEval, Addr.eval, E.eval, ha1, hdst, ha, ↓reduceIte]

/-- Dwords `i .. 154` of the copy. -/
private theorem cp_loop {image : Image} {R : Word} (hcode : CodeAt image R CODE_rodec) :
    ∀ n i (s : MachineState), i + n = 154 → s.pc = R + 68#64 →
      s.getReg .x11 = BitVec.ofNat 64 (0xfff648 + 8 * i) → s.getReg .x13 = BitVec.ofNat 64 0xfffb20 →
      (∀ k < 155, s.getMem (BitVec.ofNat 64 (0xfff648 + 8 * k)) = decWord k) →
      (∀ k < i, s.getMem (BitVec.ofNat 64 (0xfffb20 + 8 * k)) = decWord k) →
      ∃ t, Steps image s (4 * (n + 1)) (4 * (n + 1)) t ∧ t.pc = R + 84#64 ∧
        (∀ k < 155, t.getMem (BitVec.ofNat 64 (0xfffb20 + 8 * k)) = decWord k) ∧
        (∀ a : Word, a.toNat < 0xfffb20 → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x11, .x15] s t := by
  intro n
  induction n with
  | zero =>
    intro i s hin hpc ha1 ha3 hsrc hdst
    obtain rfl : i = 154 := by omega
    obtain ⟨t, hst, htpc, _, htw, htm, hreg⟩ := cp_step hcode 154 (by decide) s hpc ha1 ha3
    refine ⟨t, hst, by rw [htpc]; rfl, fun k hk => ?_, fun a ha => ?_, hreg⟩
    · by_cases hk5 : k = 154
      · rw [hk5, htw]; exact hsrc 154 (by decide)
      · rw [htm _ (ofNat_ne (by omega) (by omega) (by omega))]; exact hdst k (by omega)
    · exact htm a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
  | succ n ih =>
    intro i s hin hpc ha1 ha3 hsrc hdst
    obtain ⟨t1, hst1, ht1pc, ht111, ht1w, ht1m, hreg1⟩ := cp_step hcode i (by omega) s hpc ha1 ha3
    have ht1pc' : t1.pc = R + 68#64 := by rw [ht1pc, if_pos (by omega)]
    obtain ⟨t, hst, htpc, htw, htm, hreg⟩ := ih (i + 1) t1 (by omega) ht1pc' ht111 (by rw [hreg1 .x13 (by decide), ha3])
      (fun k hk => by rw [ht1m _ (ofNat_ne (by omega) (by omega) (by omega))]; exact hsrc k hk)
      (fun k hk => by
        by_cases hki : k = i
        · rw [hki, ht1w]; exact hsrc i (by omega)
        · rw [ht1m _ (ofNat_ne (by omega) (by omega) (by omega))]; exact hdst k (by omega))
    refine ⟨t, Steps.of_eq (hst1.trans hst) (by omega) (by omega), htpc, htw, fun a ha => ?_,
      hreg1.trans hreg (fun _ h => h) (fun _ h => h)⟩
    rw [htm a ha, ht1m a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)]

/-! ### The whole decoder -/

/-- `rodec` from its entry `R` to its last jump at `R + 88` (`4162` steps): `sp = a3 = RODATA_LO`, `RodataAt`, memory
below the scratch area unchanged, only `sp` and `a1` to `a5` written. -/
theorem rd_run {image : Image} {R : Word} (hcode : CodeAt image R CODE_rodec)
    (s : MachineState) (hpc : s.pc = R) (hsp : s.getReg .x2 = BitVec.ofNat 64 LEB_LO) (hleb : LebAt s) :
    ∃ t, Steps image s 4162 4162 t ∧ t.pc = R + 88#64 ∧ t.getReg .x2 = BitVec.ofNat 64 RODATA_LO ∧
      t.getReg .x13 = BitVec.ofNat 64 RODATA_LO ∧ Specs.RodataAt t ∧
      (∀ a : Word, a.toNat < 0xfff648 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x11, .x12, .x13, .x14, .x15] s t := by
  -- `addi a1, sp, -K; addi a3, a1, 1240`
  have hstP := symRun_reloc rdSymP rdIndepP (CodeAt.sub hcode 0 2 (by decide)) s
    (by rw [hpc]; exact (BitVec.add_zero R).symm) (by simp [Result.obligs, rdSymP.res, Oblig.all])
  set s1 := rdSymP.res.st.toState s (rdSymP.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 8#64 := by
    rw [hs1, SymState.toState_pc]; simp only [rdSymP.res, E.eval]; bv_omega
  have hregP : RegsPreserved [.x11, .x13] s s1 := SymState.regsPreserved rdPresP s _
  have hmemP : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilP s _
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 (0xfff648 + 8 * 0) := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, hsp]; rfl
  have hs1_13 : s1.getReg .x13 = BitVec.ofNat 64 0xfffb20 := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, hsp]; rfl
  -- the dword stream, into the scratch area
  obtain ⟨s2, hstL, hs2pc, _, _, hs2w, _, hs2m, hregL⟩ :=
    rd_loop hcode 154 0 s1 rfl hs1pc
      (by rw [hregP .x2 (by decide), hsp]; rfl) hs1_11 hs1_13 (fun k hk => absurd hk (Nat.not_lt_zero k))
      (fun i _ h2 => by rw [getByte_of_memEq hmemP]; exact hleb i h2)
  have hs2_13 : s2.getReg .x13 = BitVec.ofNat 64 0xfffb20 := by rw [hregL .x13 (by decide), hs1_13]
  -- `addi a1, a3, -1240`
  have hstQ := symRun_reloc rdSymQ rdIndepQ (CodeAt.sub hcode 16 1 (by decide)) s2 hs2pc
    (by simp [Result.obligs, rdSymQ.res, Oblig.all])
  set s3 := rdSymQ.res.st.toState s2 (rdSymQ.res.pc.eval s2 + ((R + BitVec.ofNat 64 (4 * 16)) - 0x1000#64)) with hs3
  have hs3pc : s3.pc = R + 68#64 := by
    rw [hs3, SymState.toState_pc]; simp only [rdSymQ.res, E.eval]; bv_omega
  have hregQ : RegsPreserved [.x11] s2 s3 := SymState.regsPreserved rdPresQ s2 _
  have hmemQ : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil rdMemNilQ s2 _
  have hs3_11 : s3.getReg .x11 = BitVec.ofNat 64 (0xfff648 + 8 * 0) := by
    rw [hs3, SymState.toState_getReg]; simp only [rdSymQ.res, RegFile.get, E.eval, BinOp.eval, hs2_13]; rfl
  -- the copy
  obtain ⟨s4, hstC, hs4pc, hs4w, hs4m, hregC⟩ := cp_loop hcode 154 0 s3 rfl hs3pc hs3_11
    (by rw [hregQ .x13 (by decide), hs2_13]) (fun k hk => by rw [hmemQ]; exact hs2w k hk)
    (fun k hk => absurd hk (Nat.not_lt_zero k))
  have hs4_13 : s4.getReg .x13 = BitVec.ofNat 64 0xfffb20 := by
    rw [hregC .x13 (by decide), hregQ .x13 (by decide), hs2_13]
  -- `addi sp, a3, 0`
  have hstZ := symRun_reloc rdSymZ rdIndepZ (CodeAt.sub hcode 21 1 (by decide)) s4 hs4pc
    (by simp [Result.obligs, rdSymZ.res, Oblig.all])
  set t := rdSymZ.res.st.toState s4 (rdSymZ.res.pc.eval s4 + ((R + BitVec.ofNat 64 (4 * 21)) - 0x1000#64)) with ht
  have hregZ : RegsPreserved [.x2] s4 t := SymState.regsPreserved rdPresZ s4 _
  have hmemZ : ∀ a, t.getMem a = s4.getMem a := SymState.memEq_of_nil rdMemNilZ s4 _
  refine ⟨t, Steps.of_eq ((((hstP.trans hstL).trans hstQ).trans hstC).trans hstZ)
    (by rw [dwStepsFrom_all]; rfl) (by rw [dwStepsFrom_all]; rfl), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]; simp only [rdSymZ.res, E.eval]; bv_omega
  · rw [ht, SymState.toState_getReg]; simp only [rdSymZ.res, RegFile.get, E.eval, BinOp.eval, hs4_13]
  · rw [hregZ .x13 (by decide), hs4_13]
  · intro k hk
    rw [hmemZ]; exact hs4w k hk
  · intro a ha
    rw [hmemZ, hs4m a (by omega), hmemQ, hs2m a ha, hmemP]
  · exact RegsPreserved.trans (c := [.x2, .x11, .x12, .x13, .x14, .x15])
      (RegsPreserved.trans (c := [.x2, .x11, .x12, .x13, .x14, .x15])
        (RegsPreserved.trans (c := [.x2, .x11, .x12, .x13, .x14, .x15])
          (RegsPreserved.trans (c := [.x2, .x11, .x12, .x13, .x14, .x15]) hregP hregL (by decide) (by decide))
          hregQ (by decide) (by decide)) hregC (by decide) (by decide)) hregZ (by decide) (by decide)

/-- Entered by `jal ra` (verify): the entry call, the decoder, and its last jump (`4164` steps). -/
theorem rd_call {image : Image} {R : Word} (hcode : CodeAt image R CODE_rodec)
    (s : MachineState) (offC offT : BitVec 21)
    (hfC : fetch image s = some (.base (.JAL .x1 offC)))
    (hR : s.pc + signExtend21 offC = R)
    (hfT : ∀ t : MachineState, t.pc = R + 88#64 → fetch image t = some (.base (.JAL .x0 offT)))
    (hsp : s.getReg .x2 = BitVec.ofNat 64 LEB_LO) (hleb : LebAt s) :
    ∃ t, Steps image s 4164 4164 t ∧ t.pc = R + 88#64 + signExtend21 offT ∧
      t.getReg .x1 = s.pc + 4#64 ∧ t.getReg .x2 = BitVec.ofNat 64 RODATA_LO ∧ Specs.RodataAt t ∧
      (∀ a : Word, a.toNat < 0xfff648 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x1, .x2, .x11, .x12, .x13, .x14, .x15] s t := by
  have h1 := Steps.of_jal_ra hfC
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 offC) with hs1
  have hs1r : ∀ r, r ≠ .x1 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1_1 : s1.getReg .x1 = s.pc + 4#64 := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨s2, h2, hs2pc, hs2sp, _, hro, hmem, hreg⟩ := rd_run hcode s1 hR
    (by rw [hs1r .x2 (by decide), hsp]) (hleb.keep fun a _ => hs1m a)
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

/-- Entered by a plain jump (sign): the jump, the decoder, and its last jump (`4164` steps). -/
theorem rd_jump {image : Image} {R : Word} (hcode : CodeAt image R CODE_rodec)
    (s : MachineState) (offC offT : BitVec 21)
    (hfC : fetch image s = some (.base (.JAL .x0 offC)))
    (hR : s.pc + signExtend21 offC = R)
    (hfT : ∀ t : MachineState, t.pc = R + 88#64 → fetch image t = some (.base (.JAL .x0 offT)))
    (hsp : s.getReg .x2 = BitVec.ofNat 64 LEB_LO) (hleb : LebAt s) :
    ∃ t, Steps image s 4164 4164 t ∧ t.pc = R + 88#64 + signExtend21 offT ∧
      t.getReg .x2 = BitVec.ofNat 64 RODATA_LO ∧ t.getReg .x13 = BitVec.ofNat 64 RODATA_LO ∧ Specs.RodataAt t ∧
      (∀ a : Word, a.toNat < 0xfff648 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x11, .x12, .x13, .x14, .x15] s t := by
  have h1 := Steps.of_j hfC
  set s1 := s.setPC (s.pc + signExtend21 offC) with hs1
  obtain ⟨s2, h2, hs2pc, hs2sp, hs2_13, hro, hmem, hreg⟩ := rd_run hcode s1 hR
    (by rw [hs1, MachineState.getReg_setPC, hsp]) (hleb.keep fun a _ => by rw [hs1, MachineState.getMem_setPC])
  have h3 := Steps.of_j (hfT s2 hs2pc)
  refine ⟨s2.setPC (s2.pc + signExtend21 offT), Steps.of_eq ((h1.trans h2).trans h3) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show s2.pc + signExtend21 offT = _; rw [hs2pc]
  · rw [MachineState.getReg_setPC, hs2sp]
  · rw [MachineState.getReg_setPC, hs2_13]
  · intro k hk; rw [MachineState.getMem_setPC]; exact hro k hk
  · intro a ha; rw [MachineState.getMem_setPC, hmem a ha, hs1, MachineState.getMem_setPC]
  · intro r hr
    rw [MachineState.getReg_setPC, hreg r hr, hs1, MachineState.getReg_setPC]

/-! ### The decoder in the two images -/

theorem codeAt_SG_rodec : CodeAt signImage (BitVec.ofNat 64 (0x1000 + 4 * 1945)) CODE_rodec := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1945).take 22 = CODE_rodec := by decide +kernel
  exact h ▸ List.take_prefix 22 (signImage.code.drop 1945)

theorem codeAt_SG_rodecTail : CodeAt signImage (BitVec.ofNat 64 (0x1000 + 4 * 1967)) CODE_rodec_tailS := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1967).take 1 = CODE_rodec_tailS := by decide +kernel
  exact h ▸ List.take_prefix 1 (signImage.code.drop 1967)

theorem codeAt_VF_rodec : CodeAt verifyImage (BitVec.ofNat 64 (0x1000 + 4 * 1223)) CODE_rodec := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1223).take 22 = CODE_rodec := by decide +kernel
  exact h ▸ List.take_prefix 22 (verifyImage.code.drop 1223)

theorem codeAt_VF_rodecTail : CodeAt verifyImage (BitVec.ofNat 64 (0x1000 + 4 * 1245)) CODE_rodec_tailV := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1245).take 1 = CODE_rodec_tailV := by decide +kernel
  exact h ▸ List.take_prefix 1 (verifyImage.code.drop 1245)

end ShrincsGolfCandidate.S2795.Machine.Rodec

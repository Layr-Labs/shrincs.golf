import ShrincsGolfCandidate.Match.Machine.IfaceSign

/-!
# Verification table decoder, first part (q60)

4e516b17's dword decoder and its proof, for the dwords `0 .. 95` of the table only: the stream is `kgStream.take 260` at
`0xfffefc`, and the loop stops when the write pointer reaches the read pointer less 479 (at `0x1000000`, read pointer `0x1000000`).
The rest of the table comes from the token stream behind it (`TailLZ`). Only the two immediates of the first and the
twentieth word differ from `Rodec.rodecCode`, which the signer keeps.
-/

namespace ShrincsGolfCandidate.S2769.Machine.KgBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-! ### Stream data facts -/

/-- Stream offset of dword `d` (`lebOff 96 = 260`). -/
def kgStream : List Byte := kgData.drop 12

def KgLebAt (s : MachineState) : Prop :=
  ∀ i < 260, s.getByte (BitVec.ofNat 64 (0xfffefc + i)) = kgStream.getD i 0#8

def lebOffs : List Nat := [
  0, 1, 3, 4, 5, 6, 8, 11, 14, 19, 28, 35,
  45, 48, 50, 52, 53, 55, 56, 57, 58, 59, 60, 61,
  62, 65, 68, 70, 73, 83, 84, 89, 90, 93, 96, 98,
  100, 104, 105, 110, 114, 118, 121, 123, 125, 129, 130, 135,
  139, 143, 145, 147, 149, 153, 154, 159, 163, 167, 169, 171,
  172, 176, 177, 182, 186, 190, 192, 194, 195, 196, 197, 202,
  206, 210, 212, 214, 215, 216, 217, 221, 225, 229, 231, 232,
  233, 237, 238, 248, 252, 253, 254, 255, 256, 257, 258, 259,
  260]

def lebOff (d : Nat) : Nat := lebOffs.getD d 0

/-- How many dwords back dword `d` is copied from; `0` for a literal, `1` for "previous + `3 <<< 56`". -/
def cpDists : List Nat := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0,
  0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def cpDist (d : Nat) : Nat := cpDists.getD d 0

/-- Stream byte `j` as `lb` loads it. -/
def sbyte (j : Nat) : Word := (kgStream.getD j 0#8).signExtend 64

/-- One `slli`/`add` round. -/
def accStep (acc : Word) (j : Nat) : Word := (acc <<< 7) + sbyte j

/-- `accStep` over stream bytes `j .. j + n - 1`. -/
def accFrom (acc : Word) (j : Nat) : Nat → Word
  | 0 => acc
  | n + 1 => accFrom (accStep acc j) (j + 1) n

/-- The dwords the decoder writes: the table. -/
abbrev decWord (d : Nat) : Word := kroWords.getD d 0

/-- `t1` after the bytes of dword `d`. -/
def dwAcc (d : Nat) : Word := accFrom 0#64 (lebOff d) (lebOff (d + 1) - lebOff d)

/-- Dword `d`: last-byte marks, the literal or the copy (plain, or "previous + `3 <<< 56`" for the
byte `-57`), and the in-place and exit conditions. -/
abbrev DwOk (d : Nat) : Prop :=
  lebOff d < lebOff (d + 1) ∧ lebOff (d + 1) ≤ 260 ∧
  (∀ j ∈ List.range' (lebOff d) (lebOff (d + 1) - lebOff d - 1), BitVec.slt (sbyte j) 0#64 = false) ∧
  BitVec.slt (sbyte (lebOff (d + 1) - 1)) 0#64 = true ∧
  (if cpDist d = 0 then
    BitVec.ult (dwAcc d + 56#64) (sbyte (lebOff (d + 1) - 1)) = true ∧ dwAcc d + 56#64 = decWord d
  else
    BitVec.ult (dwAcc d + 56#64) (sbyte (lebOff (d + 1) - 1)) = false ∧ cpDist d ≤ d ∧
      ((dwAcc d + 56#64) <<< 3) + BitVec.ofNat 64 (0xfffd00 + 8 * d) = BitVec.ofNat 64 (0xfffd00 + 8 * (d - cpDist d)) ∧
      (if cpDist d = 1 then
        sbyte (lebOff (d + 1) - 1) = 0xffffffffffffffc7#64 ∧ decWord (d - cpDist d) + 0x0300000000000000#64 = decWord d
      else
        sbyte (lebOff (d + 1) - 1) ≠ 0xffffffffffffffc7#64 ∧ decWord (d - cpDist d) = decWord d)) ∧
  (if d + 1 < 96 then 0xfffd00 + 8 * (d + 1) < 0xfffefc + lebOff (d + 1) else 0xfffefc + lebOff (d + 1) ≤ 0xfffd00 + 8 * (d + 1))

theorem dwOk_all : ∀ d < 96, DwOk d := by decide +kernel

theorem lebOff_0 : lebOff 0 = 0 := by decide
theorem lebOff_end : lebOff 96 = 260 := by decide

/-- Extra steps of a copy (`slli, add, ld, bne`, and `add` for "previous + `3 <<< 56`"). -/
def cpSteps (d : Nat) : Nat := if cpDist d = 0 then 0 else if cpDist d = 1 then 5 else 4

/-- Steps for dword `d`, and for dwords `d .. d + n - 1`. -/
def dwSteps (d : Nat) : Nat := 7 + 5 * (lebOff (d + 1) - lebOff d) + cpSteps d

def dwStepsFrom (d : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => dwSteps d + dwStepsFrom (d + 1) n

theorem dwStepsFrom_all : dwStepsFrom 0 96 = 1984 := by decide +kernel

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

def rodecCode : List (BitVec 32) := [
  0xe0410313#32, 0x30000eb7#32, 0x01ce9e93#32, 0xfc700f13#32, 0x00000293#32, 0x00010383#32,
  0x00110113#32, 0x00729293#32, 0x007282b3#32, 0xfe03d8e3#32, 0x03828e13#32, 0x007e6c63#32,
  0x003e1e13#32, 0x006e0e33#32, 0x000e3e03#32, 0x01e39463#32, 0x01de0e33#32, 0x01c33023#32,
  0x00830313#32, 0x00010f93#32, 0xfdf360e3#32]

private def rdBlkP : List (BitVec 32) := (rodecCode.drop 0).take 4
private def rdBlkD : List (BitVec 32) := (rodecCode.drop 4).take 1
private def rdBlkB : List (BitVec 32) := (rodecCode.drop 6).take 4
private def rdBlkT : List (BitVec 32) := (rodecCode.drop 10).take 2
private def rdBlkC : List (BitVec 32) := (rodecCode.drop 12).take 2
private def rdBlkE : List (BitVec 32) := (rodecCode.drop 15).take 1
private def rdBlkA : List (BitVec 32) := (rodecCode.drop 16).take 1
private def rdBlkW : List (BitVec 32) := (rodecCode.drop 17).take 4

shrincs_block rdSymP := symRun {} rdBlkP 0x1000#64 5
shrincs_block rdSymD := symRun {} rdBlkD 0x1000#64 2
shrincs_block rdSymB := symRun {} rdBlkB 0x1000#64 5
shrincs_block rdSymT := symRun {} rdBlkT 0x1000#64 3
shrincs_block rdSymC := symRun {} rdBlkC 0x1000#64 3
shrincs_block rdSymE := symRun {} rdBlkE 0x1000#64 2
shrincs_block rdSymA := symRun {} rdBlkA 0x1000#64 2
shrincs_block rdSymW := symRun {} rdBlkW 0x1000#64 5

private theorem rdIndepP : allPcIndep rdBlkP = true := rfl
private theorem rdIndepD : allPcIndep rdBlkD = true := rfl
private theorem rdIndepB : allPcIndep rdBlkB = true := rfl
private theorem rdIndepT : allPcIndep rdBlkT = true := rfl
private theorem rdIndepC : allPcIndep rdBlkC = true := rfl
private theorem rdIndepE : allPcIndep rdBlkE = true := rfl
private theorem rdIndepA : allPcIndep rdBlkA = true := rfl
private theorem rdIndepW : allPcIndep rdBlkW = true := rfl
private theorem rdPresP : regFilePreserved [.x6, .x29, .x30] rdSymP.res.st.regs = true := rfl
private theorem rdPresD : regFilePreserved [.x5] rdSymD.res.st.regs = true := rfl
private theorem rdPresB : regFilePreserved [.x2, .x5] rdSymB.res.st.regs = true := rfl
private theorem rdPresT : regFilePreserved [.x28] rdSymT.res.st.regs = true := rfl
private theorem rdPresC : regFilePreserved [.x28] rdSymC.res.st.regs = true := rfl
private theorem rdPresE : regFilePreserved [] rdSymE.res.st.regs = true := rfl
private theorem rdPresA : regFilePreserved [.x28] rdSymA.res.st.regs = true := rfl
private theorem rdPresW : regFilePreserved [.x6, .x31] rdSymW.res.st.regs = true := rfl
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
    (s : MachineState) (j : Nat) (hj : j < 260) (hpc : s.pc = R + 20#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffefc + j))
    (hb : s.getByte (BitVec.ofNat 64 (0xfffefc + j)) = kgStream.getD j 0#8) :
    ∃ t, Steps image s 5 5 t ∧
      t.pc = (if BitVec.slt (sbyte j) 0#64 = true then R + 40#64 else R + 20#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffefc + (j + 1)) ∧
      t.getReg .x5 = accStep (s.getReg .x5) j ∧
      t.getReg .x7 = sbyte j ∧
      RegsPreserved [.x2, .x5, .x7] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hf : fetch image s = some (.base (.LB .x7 .x2 0#12)) := by
    rw [CodeAt.fetch_at hcode 5 0x00010383#32 rfl s (by rw [hpc])]; rfl
  have haddr : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffefc + j) := by
    rw [hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : accessValid (s.getReg .x2 + signExtend12 0#12) 1 = true := by
    rw [haddr]
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have hlb := Steps.of_lb hf hv
  set s1 := (s.setReg .x7 ((s.getByte (s.getReg .x2 + signExtend12 0#12)).signExtend 64)).setPC
    (s.pc + 4#64) with hs1
  have hs1pc : s1.pc = R + BitVec.ofNat 64 (4 * 6) := by
    show s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hs1_7 : s1.getReg .x7 = sbyte j := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr, hb]; rfl
  have hs1_ne : ∀ r, r ≠ .x7 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hst := symRun_reloc rdSymB rdIndepB (CodeAt.sub hcode 6 4 (by decide)) s1 hs1pc
    (by simp [Result.obligs, rdSymB.res, Oblig.all])
  set t := rdSymB.res.st.toState s1 (rdSymB.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 6)) - 0x1000#64)) with ht
  have hregB : RegsPreserved [.x2, .x5] s1 t := SymState.regsPreserved rdPresB s1 _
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
    simp only [rdSymB.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x5 (by decide), hs1_7]
    rfl
  · rw [hregB .x7 (by decide), hs1_7]
  · intro r hr
    rw [hregB r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs1_ne r (fun h => hr (by rw [h]; simp))]
  · intro a; rw [SymState.memEq_of_nil rdMemNilB s1 _ a, hs1_mem]

/-- The bytes of one dword, from stream offset `j` to its end `e`. -/
private theorem rd_bytes {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (e : Nat) (he : e ≤ 260) (hlast : BitVec.slt (sbyte (e - 1)) 0#64 = true) :
    ∀ n j (s : MachineState), j + n + 1 = e →
      (∀ j', j ≤ j' → j' + 1 < e → BitVec.slt (sbyte j') 0#64 = false) →
      s.pc = R + 20#64 → s.getReg .x2 = BitVec.ofNat 64 (0xfffefc + j) →
      (∀ i, j ≤ i → i < e → s.getByte (BitVec.ofNat 64 (0xfffefc + i)) = kgStream.getD i 0#8) →
      ∃ t, Steps image s (5 * (n + 1)) (5 * (n + 1)) t ∧ t.pc = R + 40#64 ∧
        t.getReg .x2 = BitVec.ofNat 64 (0xfffefc + e) ∧
        t.getReg .x5 = accFrom (s.getReg .x5) j (n + 1) ∧
        t.getReg .x7 = sbyte (e - 1) ∧
        RegsPreserved [.x2, .x5, .x7] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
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
    have ht1pc' : t1.pc = R + 20#64 := by rw [ht1pc, hmsb j le_rfl (by omega)]; rfl
    obtain ⟨t, hst, htpc, ht2, ht6', ht7, hreg, hmem⟩ := ih (j + 1) t1 (by omega)
      (fun j' h1 h2 => hmsb j' (by omega) h2) ht1pc' ht12
      (fun i h1 h2 => by rw [getByte_of_memEq hmem1]; exact hbytes i (by omega) h2)
    refine ⟨t, Steps.of_eq (hst1.trans hst) (by omega) (by omega), htpc, ht2, ?_, ht7,
      hreg1.trans hreg (fun _ h => h) (fun _ h => h), fun a => by rw [hmem a, hmem1 a]⟩
    rw [ht6', ht16]; rfl

/-- From the last byte to the store: `t3` is dword `d`, a literal (`2` steps), a copy (`6`), or the
previous dword plus `3 <<< 56` (`7`). -/
private theorem rd_value {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (d : Nat) (hd : d < 96) (s : MachineState) (hpc : s.pc = R + 40#64)
    (ha1 : s.getReg .x6 = BitVec.ofNat 64 (0xfffd00 + 8 * d))
    (ha2 : s.getReg .x5 = dwAcc d) (ha4 : s.getReg .x7 = sbyte (lebOff (d + 1) - 1))
    (h29 : s.getReg .x29 = 0x0300000000000000#64) (h30 : s.getReg .x30 = 0xffffffffffffffc7#64)
    (hwords : ∀ k < d, s.getMem (BitVec.ofNat 64 (0xfffd00 + 8 * k)) = decWord k) :
    ∃ t, Steps image s (2 + cpSteps d) (2 + cpSteps d) t ∧
      t.pc = R + 68#64 ∧ t.getReg .x28 = decWord d ∧ RegsPreserved [.x28] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨_, _, _, _, hval, _⟩ := dwOk_all d hd
  have hstT := symRun_reloc rdSymT rdIndepT (CodeAt.sub hcode 10 2 (by decide)) s
    (by rw [hpc]) (by simp [Result.obligs, rdSymT.res, Oblig.all])
  set s1 := rdSymT.res.st.toState s (rdSymT.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 10)) - 0x1000#64)) with hs1
  have hregT : RegsPreserved [.x28] s s1 := SymState.regsPreserved rdPresT s _
  have hmemT : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilT s _
  have hs1_28 : s1.getReg .x28 = dwAcc d + 56#64 := by
    rw [hs1, SymState.toState_getReg]
    simp only [rdSymT.res, RegFile.get, E.eval, BinOp.eval, ha2]
  have hs1pc : s1.pc = if BitVec.ult (dwAcc d + 56#64) (sbyte (lebOff (d + 1) - 1)) = true
      then R + 68#64 else R + 48#64 := by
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
    -- `slli t3, t3, 3; add t3, t3, t1`
    have hstC := symRun_reloc rdSymC rdIndepC (CodeAt.sub hcode 12 2 (by decide)) s1
      (by rw [hs1pc]) (by simp [Result.obligs, rdSymC.res, Oblig.all])
    set s2 := rdSymC.res.st.toState s1 (rdSymC.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 12)) - 0x1000#64)) with hs2
    have hregC : RegsPreserved [.x28] s1 s2 := SymState.regsPreserved rdPresC s1 _
    have hmemC : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil rdMemNilC s1 _
    have hs2pc : s2.pc = R + 56#64 := by
      rw [hs2, SymState.toState_pc]; simp only [rdSymC.res, E.eval]; bv_omega
    have hs2_28 : s2.getReg .x28 = BitVec.ofNat 64 (0xfffd00 + 8 * (d - cpDist d)) := by
      rw [← haddr, hs2, SymState.toState_getReg]
      simp only [rdSymC.res, RegFile.get, E.eval, BinOp.eval, hs1_28, hregT .x6 (by decide), ha1]
      rfl
    -- `ld t3, 0(t3)`
    obtain ⟨s3, hst3, hs3pc, hs3_28, hs3r, hs3m⟩ := ld_step (A := 0xfffd00 + 8 * (d - cpDist d)) (by decide)
      (show fetch image s2 = some (.base (.LD .x28 .x28 0#12)) by
        rw [CodeAt.fetch_at hcode 14 0x000e3e03#32 rfl s2 (by rw [hs2pc])]; rfl)
      hs2_28 (by omega) (by omega)
    have hs3pc' : s3.pc = R + 60#64 := by rw [hs3pc, hs2pc]; bv_omega
    have hs3_28' : s3.getReg .x28 = decWord (d - cpDist d) := by
      rw [hs3_28, hmemC, hmemT, hwords _ (by omega)]
    have hreg3 : RegsPreserved [.x28] s s3 := fun r hr => by
      rw [hs3r r (fun h => hr (by rw [h]; simp)), hregC r hr, hregT r hr]
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a => by rw [hs3m, hmemC, hmemT]
    have hs3_7 : s3.getReg .x7 = sbyte (lebOff (d + 1) - 1) := by rw [hreg3 .x7 (by decide), ha4]
    have hs3_30 : s3.getReg .x30 = 0xffffffffffffffc7#64 := by rw [hreg3 .x30 (by decide), h30]
    -- `bne t2, t5, store`
    have hstE := symRun_reloc rdSymE rdIndepE (CodeAt.sub hcode 15 1 (by decide)) s3
      (by rw [hs3pc']) (by simp [Result.obligs, rdSymE.res, Oblig.all])
    set s4 := rdSymE.res.st.toState s3 (rdSymE.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 15)) - 0x1000#64)) with hs4
    have hregE : RegsPreserved [] s3 s4 := SymState.regsPreserved rdPresE s3 _
    have hmemE : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil rdMemNilE s3 _
    have hs4pc : s4.pc = if (sbyte (lebOff (d + 1) - 1) != 0xffffffffffffffc7#64) = true
        then R + 68#64 else R + 64#64 := by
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
      have hstA := symRun_reloc rdSymA rdIndepA (CodeAt.sub hcode 16 1 (by decide)) s4
        (by rw [hs4pc]) (by simp [Result.obligs, rdSymA.res, Oblig.all])
      set s5 := rdSymA.res.st.toState s4 (rdSymA.res.pc.eval s4 + ((R + BitVec.ofNat 64 (4 * 16)) - 0x1000#64)) with hs5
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
    (d : Nat) (hd : d < 96) (s : MachineState) (hpc : s.pc = R + 16#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffefc + lebOff d))
    (ha1 : s.getReg .x6 = BitVec.ofNat 64 (0xfffd00 + 8 * d))
    (h29 : s.getReg .x29 = 0x0300000000000000#64) (h30 : s.getReg .x30 = 0xffffffffffffffc7#64)
    (hwords : ∀ k < d, s.getMem (BitVec.ofNat 64 (0xfffd00 + 8 * k)) = decWord k)
    (hbytes : ∀ i, lebOff d ≤ i → i < 260 →
      s.getByte (BitVec.ofNat 64 (0xfffefc + i)) = kgStream.getD i 0#8) :
    ∃ t, Steps image s (dwSteps d) (dwSteps d) t ∧
      t.pc = (if d + 1 < 96 then R + 16#64 else R + 84#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffefc + lebOff (d + 1)) ∧
      t.getReg .x6 = BitVec.ofNat 64 (0xfffd00 + 8 * (d + 1)) ∧
      t.getReg .x31 = BitVec.ofNat 64 (0xfffefc + lebOff (d + 1)) ∧
      t.getMem (BitVec.ofNat 64 (0xfffd00 + 8 * d)) = decWord d ∧
      (∀ a, a ≠ BitVec.ofNat 64 (0xfffd00 + 8 * d) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x6, .x5, .x7, .x28, .x31] s t := by
  obtain ⟨hlt, hle, hmsb, hlast, _, hexit⟩ := dwOk_all d hd
  -- `li t0, 0`
  have hstD := symRun_reloc rdSymD rdIndepD (CodeAt.sub hcode 4 1 (by decide)) s
    (by rw [hpc]) (by simp [Result.obligs, rdSymD.res, Oblig.all])
  set s1 := rdSymD.res.st.toState s (rdSymD.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 4)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 20#64 := by
    rw [hs1, SymState.toState_pc]; simp only [rdSymD.res, E.eval]; bv_omega
  have hs1_5 : s1.getReg .x5 = 0#64 := by
    rw [hs1, SymState.toState_getReg]; simp [rdSymD.res, RegFile.get, E.eval]
  have hregD : RegsPreserved [.x5] s s1 := SymState.regsPreserved rdPresD s _
  have hmemD : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilD s _
  -- the bytes
  obtain ⟨s2, hstB, hs2pc, hs2_2, hs2_5, hs2_7, hregB, hmemB⟩ :=
    rd_bytes hcode (lebOff (d + 1)) hle hlast (lebOff (d + 1) - lebOff d - 1) (lebOff d) s1 (by omega)
      (fun j' h1 h2 => hmsb j' (List.mem_range'_1.mpr ⟨h1, by omega⟩)) hs1pc
      (by rw [hregD .x2 (by decide), hsp])
      (fun i h1 h2 => by rw [getByte_of_memEq hmemD]; exact hbytes i h1 (by omega))
  rw [hs1_5, show lebOff (d + 1) - lebOff d - 1 + 1 = lebOff (d + 1) - lebOff d by omega] at hs2_5
  have hs2_6 : s2.getReg .x6 = BitVec.ofNat 64 (0xfffd00 + 8 * d) := by
    rw [hregB .x6 (by decide), hregD .x6 (by decide), ha1]
  have hs2_29 : s2.getReg .x29 = 0x0300000000000000#64 := by
    rw [hregB .x29 (by decide), hregD .x29 (by decide), h29]
  have hs2_30 : s2.getReg .x30 = 0xffffffffffffffc7#64 := by
    rw [hregB .x30 (by decide), hregD .x30 (by decide), h30]
  -- the value
  obtain ⟨s3, hstV, hs3pc, hs3_28, hregV, hmemV⟩ := rd_value hcode d hd s2 hs2pc hs2_6 hs2_5 hs2_7 hs2_29 hs2_30
    (fun k hk => by rw [hmemB, hmemD]; exact hwords k hk)
  have hs3_6 : s3.getReg .x6 = BitVec.ofNat 64 (0xfffd00 + 8 * d) := by rw [hregV .x6 (by decide), hs2_6]
  have hs3_2 : s3.getReg .x2 = BitVec.ofNat 64 (0xfffefc + lebOff (d + 1)) := by rw [hregV .x2 (by decide), hs2_2]
  -- Store the word, then compare the write end against the effective read pointer.
  have hstW := symRun_reloc rdSymW rdIndepW (CodeAt.sub hcode 17 4 (by decide)) s3
    (by rw [hs3pc]) (by
      simp only [Result.obligs, rdSymW.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_6, BitVec.add_zero]
      apply accessValid_of_nat
      · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
      · rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  set t := rdSymW.res.st.toState s3 (rdSymW.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 17)) - 0x1000#64)) with ht
  have hregW : RegsPreserved [.x6, .x31] s3 t := SymState.regsPreserved rdPresW s3 _
  refine ⟨t, Steps.of_eq (((hstD.trans hstB).trans hstV).trans hstW)
    (by simp only [rdSymD.res, rdSymW.res, dwSteps]; omega)
    (by simp only [rdSymD.res, rdSymW.res, dwSteps]; omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymW.res, E.eval, CmpOp.eval, BinOp.eval, hs3_6, hs3_2]
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    have hult : BitVec.ult (BitVec.ofNat 64 (0xfffd00 + 8 * d + 8)) (BitVec.ofNat 64 (0xfffefc + lebOff (d + 1))) =
        decide (d + 1 < 96) := by
      unfold BitVec.ult
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      by_cases hc : d + 1 < 96
      · rw [if_pos hc] at hexit
        exact decide_eq_decide.mpr ⟨fun _ => hc, fun _ => by omega⟩
      · rw [if_neg hc] at hexit
        exact decide_eq_decide.mpr ⟨fun _ => by omega, fun h => absurd h hc⟩
    by_cases hc : d + 1 < 96
    · simp only [hult, hc, decide_true, ↓reduceIte]; bv_omega
    · simp only [hult, hc, decide_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
  · rw [hregW .x2 (by decide), hs3_2]
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymW.res, RegFile.get, E.eval, BinOp.eval, hs3_6, bv_ofNat_add]
    congr 1
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymW.res, RegFile.get, E.eval, BinOp.eval, hs3_2, BitVec.add_zero]
  · rw [ht, SymState.toState_getMem]
    simp only [rdSymW.res, memEval, Addr.eval, E.eval, hs3_6, BitVec.add_zero, ↓reduceIte, hs3_28]
  · intro a ha
    rw [ht, SymState.toState_getMem]
    simp only [rdSymW.res, memEval, Addr.eval, E.eval, hs3_6, BitVec.add_zero, ha, ↓reduceIte]
    rw [hmemV a, hmemB a, hmemD a]
  · exact ((RegsPreserved.trans (c := [.x2, .x6, .x5, .x7, .x28, .x31]) hregD hregB (by decide) (by decide)).trans
      hregV (c := [.x2, .x6, .x5, .x7, .x28, .x31]) (by decide) (by decide)).trans hregW (by decide) (by decide)

private theorem dw_addr_ne {k d : Nat} (hk : k ≠ d) (hd : d < 96) (hk' : k < 96) :
    BitVec.ofNat 64 (0xfffd00 + 8 * k) ≠ BitVec.ofNat 64 (0xfffd00 + 8 * d) :=
  ofNat_ne' (by omega) (by omega) (by omega)

/-- The store of dword `d` leaves the stream bytes from `lebOff (d + 1)` on alone. -/
private theorem data_byte_of_store {s t : MachineState} {d : Nat} (hd : d + 1 < 96)
    (hm : ∀ a, a ≠ BitVec.ofNat 64 (0xfffd00 + 8 * d) → t.getMem a = s.getMem a) (i : Nat) (_hi : lebOff (d + 1) ≤ i)
    (hi' : i < 260) :
    t.getByte (BitVec.ofNat 64 (0xfffefc + i)) = s.getByte (BitVec.ofNat 64 (0xfffefc + i)) := by
  obtain ⟨_, _, _, _, _, hexit⟩ := dwOk_all d (by omega)
  rw [if_pos hd] at hexit
  unfold MachineState.getByte
  rw [hm _ (fun h => by
    have h' := congrArg BitVec.toNat h
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'
    omega)]

/-- Dwords `d .. 95`. -/
private theorem rd_loop {image : Image} {R : Word} (hcode : CodeAt image R rodecCode) :
    ∀ n d (s : MachineState), d + n = 95 → s.pc = R + 16#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffefc + lebOff d) →
      s.getReg .x6 = BitVec.ofNat 64 (0xfffd00 + 8 * d) →
      s.getReg .x29 = 0x0300000000000000#64 → s.getReg .x30 = 0xffffffffffffffc7#64 →
      (∀ k < d, s.getMem (BitVec.ofNat 64 (0xfffd00 + 8 * k)) = decWord k) →
      (∀ i, lebOff d ≤ i → i < 260 →
        s.getByte (BitVec.ofNat 64 (0xfffefc + i)) = kgStream.getD i 0#8) →
      ∃ t, Steps image s (dwStepsFrom d (n + 1)) (dwStepsFrom d (n + 1)) t ∧
        t.pc = R + 84#64 ∧ t.getReg .x2 = 0x1000000#64 ∧ t.getReg .x6 = BitVec.ofNat 64 (0xfffd00 + 8 * 96) ∧
        t.getReg .x31 = 0x1000000#64 ∧
        (∀ k < 96, t.getMem (BitVec.ofNat 64 (0xfffd00 + 8 * k)) = decWord k) ∧
        (∀ a : Word, (a.toNat < 0xfffd00 ∨ 0xfffd00 + 8 * 96 ≤ a.toNat) → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2, .x6, .x5, .x7, .x28, .x31] s t := by
  intro n
  induction n with
  | zero =>
    intro d s hdn hpc hsp ha1 h29 h30 hwords hbytes
    obtain rfl : d = 95 := by omega
    obtain ⟨t, hst, htpc, ht2, ht5, ht31, htw, htm, hreg⟩ := rd_dword hcode 95 (by decide) s hpc hsp ha1 h29 h30
      hwords hbytes
    refine ⟨t, hst, by rw [htpc]; rfl, by rw [ht2, lebOff_end], ht5, by rw [ht31, lebOff_end], ?_, ?_, hreg⟩
    · intro k hk
      by_cases hk5 : k = 95
      · rw [hk5]; exact htw
      · rw [htm _ (dw_addr_ne hk5 (by decide) hk)]; exact hwords k (by omega)
    · intro a ha
      exact htm a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
  | succ n ih =>
    intro d s hdn hpc hsp ha1 h29 h30 hwords hbytes
    obtain ⟨hlt, hle, _⟩ := dwOk_all d (by omega)
    obtain ⟨t1, hst1, ht1pc, ht12, ht15, _, ht1w, ht1m, hreg1⟩ := rd_dword hcode d (by omega) s hpc hsp ha1 h29 h30
      hwords hbytes
    have ht1pc' : t1.pc = R + 16#64 := by rw [ht1pc, if_pos (by omega)]
    obtain ⟨t, hst, htpc, ht2, ht5, ht31, htw, htm, hreg⟩ := ih (d + 1) t1 (by omega) ht1pc' ht12 ht15
      (by rw [hreg1 .x29 (by decide), h29]) (by rw [hreg1 .x30 (by decide), h30])
      (fun k hk => by
        by_cases hkd : k = d
        · rw [hkd]; exact ht1w
        · rw [ht1m _ (dw_addr_ne hkd (by omega) (by omega))]; exact hwords k (by omega))
      (fun i h1 h2 => by
        rw [data_byte_of_store (by omega) ht1m i h1 h2]
        exact hbytes i (by omega) h2)
    refine ⟨t, hst1.trans hst, htpc, ht2, ht5, ht31, htw, fun a ha => ?_,
      hreg1.trans hreg (fun _ h => h) (fun _ h => h)⟩
    rw [htm a ha, ht1m a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)]


theorem rd_run {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (hpc : s.pc = R) (hsp : s.getReg .x2 = 0xfffefc#64) (hleb : KgLebAt s) :
    ∃ t, Steps image s 1988 1988 t ∧ t.pc = R + 84#64 ∧ t.getReg .x2 = 0x1000000#64 ∧
      t.getReg .x6 = 0x1000000#64 ∧ t.getReg .x31 = 0x1000000#64 ∧
      (∀ k < 96, t.getMem (BitVec.ofNat 64 (0xfffd00 + 8 * k)) = decWord k) ∧
      (∀ a : Word, (a.toNat < 0xfffd00) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x6, .x5, .x7, .x28, .x29, .x30, .x31] s t := by
  -- `addi t1, sp, -1048; lui t4, 0x30000; slli t4, t4, 28; addi t5, zero, -57`
  have hstP := symRun_reloc rdSymP rdIndepP (CodeAt.sub hcode 0 4 (by decide)) s
    (by rw [hpc]; exact (BitVec.add_zero R).symm) (by simp [Result.obligs, rdSymP.res, Oblig.all])
  set s1 := rdSymP.res.st.toState s (rdSymP.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 16#64 := by
    rw [hs1, SymState.toState_pc]; simp only [rdSymP.res, E.eval]; bv_omega
  have hregP : RegsPreserved [.x6, .x29, .x30] s s1 := SymState.regsPreserved rdPresP s _
  have hmemP : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilP s _
  have hs1_6 : s1.getReg .x6 = BitVec.ofNat 64 (0xfffd00 + 8 * 0) := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, hsp]; rfl
  have hs1_29 : s1.getReg .x29 = 0x0300000000000000#64 := by
    rw [hs1, SymState.toState_getReg]
    rfl
  have hs1_30 : s1.getReg .x30 = 0xffffffffffffffc7#64 := by
    rw [hs1, SymState.toState_getReg]
    rfl
  -- the dword stream
  obtain ⟨s2, hstL, hs2pc, hs2_2, hs2_6, hs2_31, hs2w, hs2m, hregL⟩ :=
    rd_loop hcode 95 0 s1 rfl hs1pc
      (by rw [hregP .x2 (by decide), hsp]; rfl) hs1_6 hs1_29 hs1_30 (fun k hk => absurd hk (Nat.not_lt_zero k))
      (fun i _ h2 => by rw [getByte_of_memEq hmemP]; exact hleb i (by omega))
  refine ⟨s2, Steps.of_eq (hstP.trans hstL) (by rw [dwStepsFrom_all]; rfl)
    (by rw [dwStepsFrom_all]; rfl), hs2pc, hs2_2, hs2_6, hs2_31, hs2w,
    fun a ha => (hs2m a (.inl ha)).trans (hmemP a), ?_⟩
  exact hregP.trans hregL (by decide) (by decide)


/-! ### Keygen startup boot (`CODE_KG_boot` at `0x2354`) -/

private def kgJump : List (BitVec 32) := [0x3540106f#32]
private def kgBump : List (BitVec 32) := [0x00c10113#32]
private def kgExit : List (BitVec 32) := [0xd00f8113#32, 0x00010793#32, 0xc51fe06f#32]

private theorem kg_jump : CodeAt keygenImage 0x1000#64 kgJump := by
  have h := CodeAt.sub codeAt_KG_kg_start 0 1 (by decide)
  have e : (CODE_kg_start.drop 0).take 1 = kgJump := by decide +kernel
  rwa [e] at h

private theorem kg_bump : CodeAt keygenImage 0x2354#64 kgBump := by
  have h := CodeAt.sub codeAt_KG_boot 0 1 (by decide)
  have e : (CODE_KG_boot.drop 0).take 1 = kgBump := by decide +kernel
  rwa [e] at h

private theorem kg_rodec : CodeAt keygenImage 0x2358#64 rodecCode := by
  have h := CodeAt.sub codeAt_KG_boot 1 21 (by decide)
  have e : (CODE_KG_boot.drop 1).take 21 = rodecCode := by decide +kernel
  rwa [e] at h

private theorem kg_exit : CodeAt keygenImage 0x23ac#64 kgExit := by
  have h := CodeAt.sub codeAt_KG_boot 22 3 (by decide)
  have e : (CODE_KG_boot.drop 22).take 3 = kgExit := by decide +kernel
  rwa [e] at h

shrincs_block kgJumpBlk := symRun {} kgJump 0x1000#64 4
shrincs_block kgBumpBlk := symRun {} kgBump 0x2354#64 4
shrincs_block kgExitBlk := symRun {} kgExit 0x23ac#64 6

theorem kg_run (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = 0xfffef0#64) (hleb : KgLebAt s) :
    ∃ t, Steps keygenImage s 1993 1993 t ∧ t.pc = 0x1004#64 ∧
      t.getReg .x2 = 0xfffd00#64 ∧ t.getReg .x15 = 0xfffd00#64 ∧
      (∀ k < 96, t.getMem (BitVec.ofNat 64 (0xfffd00 + 8 * k)) = kroWords.getD k 0) ∧
      (∀ a : Word, a.toNat < 0xfffd00 → t.getMem a = s.getMem a) := by
  have h1 := symRun_sound kgJumpBlk kg_jump s hpc trivial
  set s1 := kgJumpBlk.res.toState s with hs1
  have h1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have h1sp : s1.getReg .x2 = 0xfffef0#64 := (SymState.regsPreserved (clob := []) (by decide) s _ .x2 (by decide)).trans hsp
  have h2 := symRun_sound kgBumpBlk kg_bump s1 rfl trivial
  set s2 := kgBumpBlk.res.toState s1 with hs2
  have h2m : ∀ a, s2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl s1 _ a).trans (h1m a)
  have h2sp : s2.getReg .x2 = 0xfffefc#64 := by
    rw [hs2, Result.toState_getReg]; simp only [kgBumpBlk.res, RegFile.get, E.eval, BinOp.eval, h1sp]; decide
  obtain ⟨u, hu, up, _, _, u31, uw, um, _⟩ := rd_run kg_rodec s2 rfl h2sp (fun i hi => by rw [getByte_of_memEq h2m]; exact hleb i hi)
  have h3 := symRun_sound kgExitBlk kg_exit u up trivial
  set t := kgExitBlk.res.toState u with ht
  have h3m : ∀ a, t.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have h3sp : t.getReg .x2 = 0xfffd00#64 := by
    rw [ht, Result.toState_getReg]; simp only [kgExitBlk.res, RegFile.get, E.eval, BinOp.eval, u31]; decide
  have h3a5 : t.getReg .x15 = 0xfffd00#64 := by
    rw [ht, Result.toState_getReg]; simp only [kgExitBlk.res, RegFile.get, E.eval, BinOp.eval, u31]; decide
  have h3pc : t.pc = 0x1004#64 := by rw [ht, Result.toState_pc]; simp only [kgExitBlk.res, E.eval]
  refine ⟨t, Steps.of_eq (((h1.trans h2).trans hu).trans h3) rfl rfl, h3pc, h3sp, h3a5,
    fun k hk => (h3m _).trans (uw k hk), fun a ha => (h3m a).trans ((um a ha).trans (h2m a))⟩

end ShrincsGolfCandidate.S2769.Machine.KgBoot

import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.MsGen
import ShrincsGolfCandidate.Match.Machine.RodecV

/-!
# The table decoder of the sg image

`sg_start[0]` jumps to `SG_PC_rep_nodem` (`0x1ec8`), which executes:
1. `lui gp, 0x1; lui tp, 0x4` (`gp = 0x1000`, `tp = 0x4000`)
2. `MsGen.ms_gen_run` (`0x1ed0` + `0x3d60..0x3e4c`), generating all 560 `msWords` at `0xffe8f0..0xfffa70`
   from `sgData[0..137] = MsGen.msParams` at `0xfffd80..0xfffe09`
3. The 17-word LEB decoder (`0x3e64..0x3ea4`), decoding `roWords[0..159]` at `0xfffa70..0xffff70`
   from `sgData[137..563] = vfData[0..426]` at `0xfffe09..0xffffb3` (reusing `RodecV`'s verified tables)
4. `addi sp, sp, 5` (`sp = 0xffffb8`), followed by `SbNibble.sb_nib_run` (`0x3eac..0x3ecc`),
   unpacking `roWords[160..177]` at `0xffff70..0x1000000` from `sgData[568..640] = SbNibble.sbNibbles`
5. `mv a5, t0; lui sp, 0xfff; addi sp, sp, -1808; j 0x1004` (`a5 = 0x1000000`, `sp = 0xffe8f0`).
-/

namespace ShrincsGolfCandidate.S2769.Machine.RodecS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### `sgData` layout facts (reusing `MsGen`, `RodecV`, `SbNibble`) -/

theorem data_length : sgData.length = 640 := by decide +kernel

theorem sgData_params : ∀ i < 137, sgData.getD i 0#8 = MsGen.msParams.getD i 0#8 := by decide +kernel
theorem sgData_leb : ∀ i < 426, sgData.getD (137 + i) 0#8 = vfData.getD i 0#8 := by decide +kernel
theorem sgData_nib : ∀ i < 72, sgData.getD (568 + i) 0#8 = SbNibble.sbNibbles.getD i 0#8 := by decide +kernel

/-- The 640-byte packed data segment sits at `0xfffd80 = SG_DB`. -/
def DataAt (s : MachineState) : Prop :=
  ∀ i < 640, s.getByte (BitVec.ofNat 64 (0xfffd80 + i)) = sgData.getD i 0#8

theorem DataAt.of_getMem_eq {s t : MachineState} (h : DataAt s)
    (heq : ∀ a : Word, 0xfffd80 ≤ a.toNat → t.getMem a = s.getMem a) : DataAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem DataAt.of_writeBytesAsWords (s : MachineState) :
    DataAt (s.writeBytesAsWords 0xfffd80#64 sgData) := by
  intro i hi
  have hlen := data_length
  have h := getByte_writeBytesAsWords_eq s 0xfffd80#64 sgData (by decide) (by rw [hlen]; decide) i (by omega)
  rw [show (0xfffd80#64 : Word) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfffd80 + i) from bv_ofNat_add _ _] at h
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem DataAt.writeBytesAsWords_below {s : MachineState} (h : DataAt s)
    (base : Word) (bs : List (BitVec 8)) (hb : base.toNat + bs.length ≤ 0xfffd80) :
    DataAt (s.writeBytesAsWords base bs) := by
  refine h.of_getMem_eq fun a ha => getMem_writeBytesAsWords_ne s base bs a fun k hk heq => ?_
  have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)] at h1; omega

theorem DataAt.setReg {s : MachineState} (h : DataAt s) (r : Reg) (v : Word) : DataAt (s.setReg r v) :=
  h.of_getMem_eq fun _ _ => MachineState.getMem_setReg

private theorem ofNat_ne {a b : Nat} (h : a ≠ b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro h'
  have h2 := congrArg BitVec.toNat h'
  rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at h2
  exact h h2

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

/-! ### Code sub-block slices & symbolic blocks -/

private theorem sg_p1_eq : (CODE_SG_rep_nodem.drop 2).take 21 = MsGen.CODE_ms_p1 := by decide +kernel
private theorem sg_p2_eq : (CODE_rodec_sg.drop 0).take 60 = MsGen.CODE_ms_p2 := by decide +kernel
private theorem sg_nib_eq : (CODE_rodec_sg.drop 83).take 9 = SbNibble.CODE_sb_nib := by decide +kernel

private def blkGpTp : List (BitVec 32) := CODE_SG_rep_nodem.take 2
private def blkLebPre : List (BitVec 32) := (CODE_rodec_sg.drop 60).take 5
private def blkD : List (BitVec 32) := (CODE_rodec_sg.drop 65).take 1
private def blkB : List (BitVec 32) := (CODE_rodec_sg.drop 67).take 4
private def blkT : List (BitVec 32) := (CODE_rodec_sg.drop 71).take 2
private def blkC : List (BitVec 32) := (CODE_rodec_sg.drop 73).take 3
private def blkE : List (BitVec 32) := (CODE_rodec_sg.drop 77).take 1
private def blkA : List (BitVec 32) := (CODE_rodec_sg.drop 78).take 1
private def blkW : List (BitVec 32) := (CODE_rodec_sg.drop 79).take 3
private def blkPad : List (BitVec 32) := (CODE_rodec_sg.drop 82).take 1
private def blkEnd : List (BitVec 32) := (CODE_rodec_sg.drop 92).take 3

shrincs_block symGpTp := symRun {} blkGpTp 0x1000#64 4
shrincs_block symLebPre := symRun {} blkLebPre 0x1000#64 8
shrincs_block symD := symRun {} blkD 0x1000#64 2
shrincs_block symB := symRun {} blkB 0x1000#64 5
shrincs_block symT := symRun {} blkT 0x1000#64 3
shrincs_block symC := symRun {} blkC 0x1000#64 4
shrincs_block symE := symRun {} blkE 0x1000#64 2
shrincs_block symA := symRun {} blkA 0x1000#64 2
shrincs_block symW := symRun {} blkW 0x1000#64 4
shrincs_block symPad := symRun {} blkPad 0x1000#64 2
shrincs_block symEnd := symRun {} blkEnd 0x1000#64 5
shrincs_block symTail := symRun {} CODE_rodec_sg_tail SG_PC_rodec_tail 4

private theorem indepGpTp : allPcIndep blkGpTp = true := rfl
private theorem indepLebPre : allPcIndep blkLebPre = true := rfl
private theorem indepD : allPcIndep blkD = true := rfl
private theorem indepB : allPcIndep blkB = true := rfl
private theorem indepT : allPcIndep blkT = true := rfl
private theorem indepC : allPcIndep blkC = true := rfl
private theorem indepE : allPcIndep blkE = true := rfl
private theorem indepA : allPcIndep blkA = true := rfl
private theorem indepW : allPcIndep blkW = true := rfl
private theorem indepPad : allPcIndep blkPad = true := rfl
private theorem indepEnd : allPcIndep blkEnd = true := rfl

private theorem presGpTp : regFilePreserved [.x3, .x4] symGpTp.res.st.regs = true := rfl
private theorem presLebPre : regFilePreserved [.x2, .x6, .x28, .x30] symLebPre.res.st.regs = true := rfl
private theorem presD : regFilePreserved [.x7] symD.res.st.regs = true := rfl
private theorem presB : regFilePreserved [.x2, .x7] symB.res.st.regs = true := rfl
private theorem presT : regFilePreserved [.x5] symT.res.st.regs = true := rfl
private theorem presC : regFilePreserved [.x5, .x31] symC.res.st.regs = true := rfl
private theorem presE : regFilePreserved [] symE.res.st.regs = true := rfl
private theorem presA : regFilePreserved [.x5] symA.res.st.regs = true := rfl
private theorem presW : regFilePreserved [.x6] symW.res.st.regs = true := rfl
private theorem presPad : regFilePreserved [.x2] symPad.res.st.regs = true := rfl
private theorem presEnd : regFilePreserved [.x2, .x15] symEnd.res.st.regs = true := rfl

private theorem memNilGpTp : symGpTp.res.st.mem = [] := rfl
private theorem memNilLebPre : symLebPre.res.st.mem = [] := rfl
private theorem memNilD : symD.res.st.mem = [] := rfl
private theorem memNilB : symB.res.st.mem = [] := rfl
private theorem memNilT : symT.res.st.mem = [] := rfl
private theorem memNilC : symC.res.st.mem = [] := rfl
private theorem memNilE : symE.res.st.mem = [] := rfl
private theorem memNilA : symA.res.st.mem = [] := rfl
private theorem memNilPad : symPad.res.st.mem = [] := rfl
private theorem memNilEnd : symEnd.res.st.mem = [] := rfl

/-! ### The 160-word LEB loop at `0x3d60 + 260` reading from `0xfffe09` -/

private theorem rd_byte {image : Image} {R : Word} (hcode : CodeAt image R CODE_rodec_sg)
    (s : MachineState) (j : Nat) (hj : j < 426) (hpc : s.pc = R + 264#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffe09 + j))
    (hb : s.getByte (BitVec.ofNat 64 (0xfffe09 + j)) = vfData.getD j 0#8) :
    ∃ t, Steps image s 5 5 t ∧
      t.pc = (if BitVec.slt (RodecV.sbyte j) 0#64 = true then R + 284#64 else R + 264#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffe09 + (j + 1)) ∧
      t.getReg .x7 = RodecV.accStep (s.getReg .x7) j ∧
      t.getReg .x29 = RodecV.sbyte j ∧
      RegsPreserved [.x2, .x7, .x29] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hf : fetch image s = some (.base (.LB .x29 .x2 0#12)) := by
    rw [CodeAt.fetch_at hcode 66 0x00010e83#32 rfl s (by rw [hpc])]; rfl
  have haddr : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffe09 + j) := by
    rw [hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : accessValid (s.getReg .x2 + signExtend12 0#12) 1 = true := by
    rw [haddr]; apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have hlb := RodecV.Steps.of_lb hf hv
  set s1 := (s.setReg .x29 ((s.getByte (s.getReg .x2 + signExtend12 0#12)).signExtend 64)).setPC (s.pc + 4#64) with hs1
  have hs1pc : s1.pc = R + BitVec.ofNat 64 (4 * 67) := by show s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hs1_29 : s1.getReg .x29 = RodecV.sbyte j := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr, hb]; rfl
  have hs1_ne : ∀ r, r ≠ .x29 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hst := symRun_reloc symB indepB (CodeAt.sub hcode 67 4 (by decide)) s1 hs1pc
    (by simp [Result.obligs, symB.res, Oblig.all])
  set t := symB.res.st.toState s1 (symB.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 67)) - 0x1000#64)) with ht
  have hregB : RegsPreserved [.x2, .x7] s1 t := SymState.regsPreserved presB s1 _
  refine ⟨t, Steps.of_eq (hlb.trans hst) (by simp [symB.res]) (by simp [symB.res]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]; simp only [symB.res, E.eval, CmpOp.eval, hs1_29]
    by_cases hc : BitVec.slt (RodecV.sbyte j) 0#64 = true
    · simp only [hc, ↓reduceIte, Bool.not_true, Bool.false_eq_true]; bv_omega
    · simp only [Bool.not_eq_true] at hc; simp only [hc, ↓reduceIte, Bool.not_false, Bool.false_eq_true]; bv_omega
  · rw [ht, SymState.toState_getReg]
    simp only [symB.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x2 (by decide), hsp, bv_ofNat_add, Nat.add_assoc]
  · rw [ht, SymState.toState_getReg]
    simp only [symB.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x7 (by decide), hs1_29]; rfl
  · rw [hregB .x29 (by decide), hs1_29]
  · intro r hr
    rw [hregB r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs1_ne r (fun h => hr (by rw [h]; simp))]
  · intro a; rw [SymState.memEq_of_nil memNilB s1 _ a, hs1_mem]

private theorem rd_bytes {image : Image} {R : Word} (hcode : CodeAt image R CODE_rodec_sg)
    (e : Nat) (he : e ≤ 426) (hlast : BitVec.slt (RodecV.sbyte (e - 1)) 0#64 = true) :
    ∀ n j (s : MachineState), j + n + 1 = e →
      (∀ j', j ≤ j' → j' + 1 < e → BitVec.slt (RodecV.sbyte j') 0#64 = false) →
      s.pc = R + 264#64 → s.getReg .x2 = BitVec.ofNat 64 (0xfffe09 + j) →
      (∀ i, j ≤ i → i < e → s.getByte (BitVec.ofNat 64 (0xfffe09 + i)) = vfData.getD i 0#8) →
      ∃ t, Steps image s (5 * (n + 1)) (5 * (n + 1)) t ∧ t.pc = R + 284#64 ∧
        t.getReg .x2 = BitVec.ofNat 64 (0xfffe09 + e) ∧
        t.getReg .x7 = RodecV.accFrom (s.getReg .x7) j (n + 1) ∧
        t.getReg .x29 = RodecV.sbyte (e - 1) ∧
        RegsPreserved [.x2, .x7, .x29] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  intro n; induction n with
  | zero =>
    intro j s hje _ hpc hsp hbytes
    obtain ⟨t, hst, htpc, ht2, ht7, ht29, hreg, hmem⟩ := rd_byte hcode s j (by omega) hpc hsp (hbytes j le_rfl (by omega))
    have hje' : j = e - 1 := by omega
    refine ⟨t, hst, by rw [htpc, hje', hlast]; rfl, by rw [ht2, show j + 1 = e by omega], by rw [ht7]; rfl,
      by rw [ht29, hje'], hreg, hmem⟩
  | succ n ih =>
    intro j s hje hmsb hpc hsp hbytes
    obtain ⟨t1, hst1, ht1pc, ht12, ht17, _, hreg1, hmem1⟩ := rd_byte hcode s j (by omega) hpc hsp (hbytes j le_rfl (by omega))
    have ht1pc' : t1.pc = R + 264#64 := by rw [ht1pc, hmsb j le_rfl (by omega)]; rfl
    obtain ⟨t, hst, htpc, ht2, ht7', ht29, hreg, hmem⟩ := ih (j + 1) t1 (by omega)
      (fun j' h1 h2 => hmsb j' (by omega) h2) ht1pc' ht12
      (fun i h1 h2 => by rw [RodecV.getByte_of_memEq hmem1]; exact hbytes i (by omega) h2)
    refine ⟨t, Steps.of_eq (hst1.trans hst) (by omega) (by omega), htpc, ht2, ?_, ht29,
      hreg1.trans hreg (fun _ h => h) (fun _ h => h), fun a => by rw [hmem a, hmem1 a]⟩
    rw [ht7', ht17]; rfl

private theorem rd_value {image : Image} {R : Word} (hcode : CodeAt image R CODE_rodec_sg)
    (d : Nat) (hd : d < 160) (s : MachineState) (hpc : s.pc = R + 284#64)
    (ha1 : s.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + 8 * d))
    (ha2 : s.getReg .x7 = RodecV.dwAcc d) (ha4 : s.getReg .x29 = RodecV.sbyte (RodecV.lebOff (d + 1) - 1))
    (ha5 : s.getReg .x30 = 0x300000000000000#64)
    (hwords : ∀ k < d, s.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * k)) = RodecV.decWord k) :
    ∃ t, Steps image s (2 + RodecV.cpSteps d) (2 + RodecV.cpSteps d) t ∧
      t.pc = R + 316#64 ∧ t.getReg .x5 = RodecV.decWord d ∧ RegsPreserved [.x5, .x31] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨_, _, _, _, hval⟩ := RodecV.dwOk_all d hd
  have hstT := symRun_reloc symT indepT (CodeAt.sub hcode 71 2 (by decide)) s (by rw [hpc]) (by simp [Result.obligs, symT.res, Oblig.all])
  set s1 := symT.res.st.toState s (symT.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 71)) - 0x1000#64)) with hs1
  have hregT : RegsPreserved [.x5] s s1 := SymState.regsPreserved presT s _
  have hmemT : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil memNilT s _
  have hs1_5 : s1.getReg .x5 = RodecV.dwAcc d + 63#64 := by
    rw [hs1, SymState.toState_getReg]; simp only [symT.res, RegFile.get, E.eval, BinOp.eval, ha2]
  have hs1pc : s1.pc = if BitVec.ult (RodecV.dwAcc d + 63#64) (RodecV.sbyte (RodecV.lebOff (d + 1) - 1)) = true
      then R + 316#64 else R + 292#64 := by
    rw [hs1, SymState.toState_pc]; simp only [symT.res, E.eval, CmpOp.eval, BinOp.eval, ha2, ha4]
    by_cases hc : BitVec.ult (RodecV.dwAcc d + 63#64) (RodecV.sbyte (RodecV.lebOff (d + 1) - 1)) = true
    · simp only [hc, ↓reduceIte]; bv_omega
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]; bv_omega
  by_cases hcp : RodecV.cpDist d = 0
  · rw [if_pos hcp] at hval; rw [if_pos hval.1] at hs1pc
    exact ⟨s1, Steps.of_eq hstT (by simp [symT.res, RodecV.cpSteps, hcp]) (by simp [symT.res, RodecV.cpSteps, hcp]), hs1pc,
      by rw [hs1_5, hval.2], fun r hr => hregT r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)), hmemT⟩
  · rw [if_neg hcp] at hval; obtain ⟨hlt, hle, haddr, hw⟩ := hval
    rw [hlt, if_neg (by decide)] at hs1pc
    have hstC := symRun_reloc symC indepC (CodeAt.sub hcode 73 3 (by decide)) s1 (by rw [hs1pc]) (by simp [Result.obligs, symC.res, Oblig.all])
    set s2 := symC.res.st.toState s1 (symC.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 73)) - 0x1000#64)) with hs2
    have hregC : RegsPreserved [.x5, .x31] s1 s2 := SymState.regsPreserved presC s1 _
    have hmemC : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil memNilC s1 _
    have hs2pc : s2.pc = R + 304#64 := by rw [hs2, SymState.toState_pc]; simp only [symC.res, E.eval]; bv_omega
    have hs2_5 : s2.getReg .x5 = BitVec.ofNat 64 (0xfffa70 + 8 * (d - RodecV.cpDist d)) := by
      rw [← haddr, hs2, SymState.toState_getReg]
      simp only [symC.res, RegFile.get, E.eval, BinOp.eval, hs1_5, hregT .x6 (by decide), ha1]; rfl
    have hs2_31 : s2.getReg .x31 = ((RodecV.dwAcc d + 63#64) <<< 3) + 8#64 := by
      rw [hs2, SymState.toState_getReg]; simp only [symC.res, RegFile.get, E.eval, BinOp.eval, hs1_5]; rfl
    obtain ⟨s3, hst3, hs3pc, hs3_5raw, hs3r, hs3m⟩ := ld_step (A := 0xfffa70 + 8 * (d - RodecV.cpDist d)) (by decide)
      (show fetch image s2 = some (.base (.LD .x5 .x5 0#12)) by rw [CodeAt.fetch_at hcode 76 0x0002b283#32 rfl s2 (by rw [hs2pc])]; rfl)
      hs2_5 (by omega) (by omega)
    have hs3pc' : s3.pc = R + BitVec.ofNat 64 (4 * 77) := by rw [hs3pc, hs2pc]; bv_omega
    have hs3_31 : s3.getReg .x31 = ((RodecV.dwAcc d + 63#64) <<< 3) + 8#64 := by rw [hs3r .x31 (by decide), hs2_31]
    have hs3_5 : s3.getReg .x5 = RodecV.decWord (d - RodecV.cpDist d) := by rw [hs3_5raw, hmemC, hmemT, hwords _ (by omega)]
    have hstE := symRun_reloc symE indepE (CodeAt.sub hcode 77 1 (by decide)) s3 hs3pc' (by simp [Result.obligs, symE.res, Oblig.all])
    set s4 := symE.res.st.toState s3 (symE.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 77)) - 0x1000#64)) with hs4
    have hregE : RegsPreserved [] s3 s4 := SymState.regsPreserved presE s3 _
    have hmemE : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil memNilE s3 _
    have hs4pc : s4.pc = if ((RodecV.dwAcc d + 63#64) <<< 3) + 8#64 = 0#64 then R + 312#64 else R + 316#64 := by
      rw [hs4, SymState.toState_pc]; simp only [symE.res, E.eval, CmpOp.eval, hs3_31]
      by_cases hc : ((RodecV.dwAcc d + 63#64) <<< 3) + 8#64 = 0#64
      · rw [if_pos hc]; simp only [hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
      · rw [if_neg hc, if_pos (bne_iff_ne.mpr hc)]; bv_omega
    have hs4_5 : s4.getReg .x5 = RodecV.decWord (d - RodecV.cpDist d) := by rw [hregE .x5 (by decide), hs3_5]
    by_cases hc1 : RodecV.cpDist d = 1
    · rw [if_pos hc1] at hw; obtain ⟨hz, hw⟩ := hw; rw [if_pos hz] at hs4pc
      have hstA := symRun_reloc symA indepA (CodeAt.sub hcode 78 1 (by decide)) s4 (by rw [hs4pc]) (by simp [Result.obligs, symA.res, Oblig.all])
      set s5 := symA.res.st.toState s4 (symA.res.pc.eval s4 + ((R + BitVec.ofNat 64 (4 * 78)) - 0x1000#64)) with hs5
      have hregA : RegsPreserved [.x5] s4 s5 := SymState.regsPreserved presA s4 _
      have hmemA : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil memNilA s4 _
      have hs4_30 : s4.getReg .x30 = 0x300000000000000#64 := by
        rw [hregE .x30 (by decide), hs3r .x30 (by decide), hregC .x30 (by decide), hregT .x30 (by decide), ha5]
      refine ⟨s5, Steps.of_eq ((((hstT.trans hstC).trans hst3).trans hstE).trans hstA)
        (by simp [symT.res, symC.res, symE.res, symA.res, RodecV.cpSteps, hc1])
        (by simp [symT.res, symC.res, symE.res, symA.res, RodecV.cpSteps, hc1]), ?_, ?_, ?_, ?_⟩
      · rw [hs5, SymState.toState_pc]; simp only [symA.res, E.eval]; bv_omega
      · rw [hs5, SymState.toState_getReg]; simp only [symA.res, RegFile.get, E.eval, BinOp.eval, hs4_5, hs4_30]; exact hw
      · intro r hr; have h5 : r ≠ .x5 := fun h => hr (by rw [h]; simp)
        rw [hregA r (by simpa using h5), hregE r (by simp), hs3r r h5, hregC r hr, hregT r (by simpa using h5)]
      · intro a; rw [hmemA, hmemE, hs3m, hmemC, hmemT]
    · rw [if_neg hc1] at hw; obtain ⟨hnz, hw⟩ := hw; rw [if_neg hnz] at hs4pc
      refine ⟨s4, Steps.of_eq (((hstT.trans hstC).trans hst3).trans hstE)
        (by simp [symT.res, symC.res, symE.res, RodecV.cpSteps, hcp, hc1])
        (by simp [symT.res, symC.res, symE.res, RodecV.cpSteps, hcp, hc1]), hs4pc, by rw [hs4_5, hw], ?_, ?_⟩
      · intro r hr; have h5 : r ≠ .x5 := fun h => hr (by rw [h]; simp)
        rw [hregE r (by simp), hs3r r h5, hregC r hr, hregT r (by simpa using h5)]
      · intro a; rw [hmemE, hs3m, hmemC, hmemT]

private theorem rd_dword {image : Image} {R : Word} (hcode : CodeAt image R CODE_rodec_sg)
    (d : Nat) (hd : d < 160) (s : MachineState) (hpc : s.pc = R + 260#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffe09 + RodecV.lebOff d))
    (ha1 : s.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + 8 * d))
    (ha3 : s.getReg .x28 = BitVec.ofNat 64 0xffff70) (ha5 : s.getReg .x30 = 0x300000000000000#64)
    (hwords : ∀ k < d, s.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * k)) = RodecV.decWord k)
    (hbytes : ∀ i, RodecV.lebOff d ≤ i → i < 426 → s.getByte (BitVec.ofNat 64 (0xfffe09 + i)) = vfData.getD i 0#8) :
    ∃ t, Steps image s (RodecV.dwSteps d) (RodecV.dwSteps d) t ∧
      t.pc = (if d + 1 < 160 then R + 260#64 else R + 328#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffe09 + RodecV.lebOff (d + 1)) ∧
      t.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + 8 * (d + 1)) ∧
      t.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * d)) = RodecV.decWord d ∧
      (∀ a, a ≠ BitVec.ofNat 64 (0xfffa70 + 8 * d) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x6, .x7, .x29, .x5, .x31] s t := by
  obtain ⟨hlt, hle, hmsb, hlast, _⟩ := RodecV.dwOk_all d hd
  have hstD := symRun_reloc symD indepD (CodeAt.sub hcode 65 1 (by decide)) s (by rw [hpc]) (by simp [Result.obligs, symD.res, Oblig.all])
  set s1 := symD.res.st.toState s (symD.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 65)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 264#64 := by rw [hs1, SymState.toState_pc]; simp only [symD.res, E.eval]; bv_omega
  have hs1_7 : s1.getReg .x7 = 0#64 := by rw [hs1, SymState.toState_getReg]; simp [symD.res, RegFile.get, E.eval]
  have hregD : RegsPreserved [.x7] s s1 := SymState.regsPreserved presD s _
  have hmemD : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil memNilD s _
  obtain ⟨s2, hstB, hs2pc, hs2_2, hs2_7, hs2_29, hregB, hmemB⟩ :=
    rd_bytes hcode (RodecV.lebOff (d + 1)) hle hlast (RodecV.lebOff (d + 1) - RodecV.lebOff d - 1) (RodecV.lebOff d) s1 (by omega)
      (fun j' h1 h2 => hmsb j' (List.mem_range'_1.mpr ⟨h1, by omega⟩)) hs1pc
      (by rw [hregD .x2 (by decide), hsp])
      (fun i h1 h2 => by rw [RodecV.getByte_of_memEq hmemD]; exact hbytes i h1 (by omega))
  rw [hs1_7, show RodecV.lebOff (d + 1) - RodecV.lebOff d - 1 + 1 = RodecV.lebOff (d + 1) - RodecV.lebOff d by omega] at hs2_7
  have hs2_6 : s2.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + 8 * d) := by rw [hregB .x6 (by decide), hregD .x6 (by decide), ha1]
  obtain ⟨s3, hstV, hs3pc, hs3_5, hregV, hmemV⟩ := rd_value hcode d hd s2 hs2pc hs2_6 hs2_7 hs2_29
    (by rw [hregB .x30 (by decide), hregD .x30 (by decide), ha5])
    (fun k hk => by rw [hmemB, hmemD]; exact hwords k hk)
  have hs3_6 : s3.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + 8 * d) := by rw [hregV .x6 (by decide), hs2_6]
  have hs3_28 : s3.getReg .x28 = BitVec.ofNat 64 0xffff70 := by rw [hregV .x28 (by decide), hregB .x28 (by decide), hregD .x28 (by decide), ha3]
  have hstW := symRun_reloc symW indepW (CodeAt.sub hcode 79 3 (by decide)) s3 (by rw [hs3pc]) (by
    simp only [Result.obligs, symW.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_6, BitVec.add_zero]
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  set t := symW.res.st.toState s3 (symW.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 79)) - 0x1000#64)) with ht
  have hregW : RegsPreserved [.x6] s3 t := SymState.regsPreserved presW s3 _
  refine ⟨t, Steps.of_eq (((hstD.trans hstB).trans hstV).trans hstW)
    (by simp only [symD.res, symW.res, RodecV.dwSteps]; omega)
    (by simp only [symD.res, symW.res, RodecV.dwSteps]; omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [symW.res, E.eval, CmpOp.eval, BinOp.eval, hs3_6, hs3_28, bv_ofNat_add]
    have hult : BitVec.ult (BitVec.ofNat 64 (0xfffa70 + 8 * d + 8)) (BitVec.ofNat 64 0xffff70) = decide (d + 1 < 160) := by
      unfold BitVec.ult; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
    by_cases hc : d + 1 < 160
    · simp only [hult, hc, decide_true, ↓reduceIte]; bv_omega
    · simp only [hult, hc, decide_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
  · rw [hregW .x2 (by decide), hregV .x2 (by decide), hs2_2]
  · rw [ht, SymState.toState_getReg]; simp only [symW.res, RegFile.get, E.eval, BinOp.eval, hs3_6, bv_ofNat_add]; congr 1
  · rw [ht, SymState.toState_getMem]; simp only [symW.res, memEval, Addr.eval, E.eval, hs3_6, BitVec.add_zero, ↓reduceIte, hs3_5]
  · intro a ha; rw [ht, SymState.toState_getMem]
    simp only [symW.res, memEval, Addr.eval, E.eval, hs3_6, BitVec.add_zero, ha, ↓reduceIte]; rw [hmemV a, hmemB a, hmemD a]
  · exact ((RegsPreserved.trans (c := [.x2, .x6, .x7, .x29, .x5, .x31]) hregD hregB (by decide) (by decide)).trans
      hregV (c := [.x2, .x6, .x7, .x29, .x5, .x31]) (by decide) (by decide)).trans hregW (by decide) (by decide)

private theorem rd_loop {image : Image} {R : Word} (hcode : CodeAt image R CODE_rodec_sg) :
    ∀ n d (s : MachineState), d + n = 159 → s.pc = R + 260#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffe09 + RodecV.lebOff d) →
      s.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + 8 * d) →
      s.getReg .x28 = BitVec.ofNat 64 0xffff70 → s.getReg .x30 = 0x300000000000000#64 →
      (∀ k < d, s.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * k)) = RodecV.decWord k) →
      (∀ i, RodecV.lebOff d ≤ i → i < 426 → s.getByte (BitVec.ofNat 64 (0xfffe09 + i)) = vfData.getD i 0#8) →
      ∃ t, Steps image s (RodecV.dwStepsFrom d (n + 1)) (RodecV.dwStepsFrom d (n + 1)) t ∧
        t.pc = R + 328#64 ∧ t.getReg .x2 = BitVec.ofNat 64 (0xfffe09 + 426) ∧
        t.getReg .x6 = BitVec.ofNat 64 0xffff70 ∧
        (∀ k < 160, t.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * k)) = RodecV.decWord k) ∧
        (∀ a : Word, a.toNat < 0xfffa70 ∨ 0xffff70 ≤ a.toNat → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2, .x6, .x7, .x29, .x5, .x31] s t := by
  intro n; induction n with
  | zero =>
    intro d s hdn hpc hsp ha1 ha3 ha5 hwords hbytes
    obtain rfl : d = 159 := by omega
    obtain ⟨t, hst, htpc, ht2, ht6, htw, htm, hreg⟩ := rd_dword hcode 159 (by decide) s hpc hsp ha1 ha3 ha5 hwords hbytes
    refine ⟨t, hst, by rw [htpc]; rfl, by rw [ht2, RodecV.lebOff_end], ht6, ?_, ?_, hreg⟩
    · intro k hk; by_cases hk5 : k = 159
      · rw [hk5]; exact htw
      · rw [htm _ (ofNat_ne (by omega) (by omega) (by omega))]; exact hwords k (by omega)
    · intro a ha; exact htm a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
  | succ n ih =>
    intro d s hdn hpc hsp ha1 ha3 ha5 hwords hbytes
    obtain ⟨hlt, hle, _⟩ := RodecV.dwOk_all d (by omega)
    have hin := RodecV.inplace_all d (by omega)
    obtain ⟨t1, hst1, ht1pc, ht12, ht16, ht1w, ht1m, hreg1⟩ := rd_dword hcode d (by omega) s hpc hsp ha1 ha3 ha5 hwords hbytes
    have ht1pc' : t1.pc = R + 260#64 := by rw [ht1pc, if_pos (by omega)]
    obtain ⟨t, hst, htpc, ht2, ht6, htw, htm, hreg⟩ := ih (d + 1) t1 (by omega) ht1pc' ht12 ht16
      (by rw [hreg1 .x28 (by decide), ha3]) (by rw [hreg1 .x30 (by decide), ha5])
      (fun k hk => by
        by_cases hkd : k = d
        · rw [hkd]; exact ht1w
        · rw [ht1m _ (ofNat_ne (by omega) (by omega) (by omega))]; exact hwords k (by omega))
      (fun i h1 h2 => by
        unfold MachineState.getByte
        rw [ht1m _ (fun h => by
          have h' := congrArg BitVec.toNat h
          rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'; omega)]
        exact hbytes i (by omega) h2)
    refine ⟨t, hst1.trans hst, htpc, ht2, ht6, htw, fun a ha => ?_, hreg1.trans hreg (fun _ h => h) (fun _ h => h)⟩
    rw [htm a ha, ht1m a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)]

/-! ### The complete sign startup decoder -/

/-- Complete signer startup decoder from `SG_PC_rep_nodem` (`0x1ec8`) back to `0x1004`:
sets `gp = 0x1000`, `tp = 0x4000`, `sp = 0xffe8f0`, `a5 = 0x1000000`, writes all 560 `msWords` at
`0xffe8f0..0xfffa70` and all 178 `roWords` at `0xfffa70..0x1000000`, leaving memory `< 0xffe8f0` intact. -/
theorem sg_run (s : MachineState) (hpc : s.pc = SG_PC_rep_nodem) (hsp : s.getReg .x2 = 0xfffd80#64)
    (hz : ∀ a : Word, 0xffe8f0 ≤ a.toNat → a.toNat < 0xfffa70 → s.getMem a = 0#64) (hdata : DataAt s) :
    ∃ k t, k ≤ 8000 ∧ Steps signImage s k k t ∧ t.pc = 0x1004#64 ∧
      t.getReg .x2 = BitVec.ofNat 64 0xffe8f0 ∧ t.getReg .x3 = 0x1000#64 ∧
      t.getReg .x4 = 0x4000#64 ∧ t.getReg .x15 = 0x1000000#64 ∧
      (∀ i < 560, t.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * i)) = msWords.getD i 0) ∧
      (∀ i < 178, t.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * i)) = roWords.getD i 0) ∧
      (∀ a : Word, a.toNat < 0xffe8f0 → t.getMem a = s.getMem a) := by
  -- 1. `lui gp, 0x1; lui tp, 0x4` at `0x1ec8`
  have hst0 := symRun_reloc symGpTp indepGpTp (CodeAt.sub codeAt_SG_rep_nodem 0 2 (by decide)) s
    (by rw [hpc]; decide) (by simp [Result.obligs, symGpTp.res, Oblig.all])
  set s1 := symGpTp.res.st.toState s (symGpTp.res.pc.eval s + ((SG_PC_rep_nodem + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs1
  have hreg0 : RegsPreserved [.x3, .x4] s s1 := SymState.regsPreserved presGpTp s _
  have hmem0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil memNilGpTp s _
  have hs1_3 : s1.getReg .x3 = 0x1000#64 := by rw [hs1, SymState.toState_getReg]; simp [symGpTp.res, RegFile.get, E.eval]
  have hs1_4 : s1.getReg .x4 = 0x4000#64 := by rw [hs1, SymState.toState_getReg]; simp [symGpTp.res, RegFile.get, E.eval]
  -- 2. `MsGen.ms_gen_run`
  have hc1 : CodeAt signImage 0x1ed0#64 MsGen.CODE_ms_p1 := by
    have h := CodeAt.sub codeAt_SG_rep_nodem 2 21 (by decide); rw [sg_p1_eq] at h; exact h
  have hc2 : CodeAt signImage 0x3d60#64 MsGen.CODE_ms_p2 := by
    have h := CodeAt.sub codeAt_SG_rodec 0 60 (by decide); rw [sg_p2_eq] at h; exact h
  obtain ⟨kM, s2, hkM, hstM, hs2pc, hs2_10, hs2_11, hs2_3, hs2_4, hs2ms, hs2no⟩ :=
    MsGen.ms_gen_run hc1 hc2 s1
      (by rw [hs1, SymState.toState_pc]; simp only [symGpTp.res, E.eval]; decide)
      ((hreg0 .x2 (by decide)).trans hsp)
      (fun a h1 h2 => (hmem0 a).trans (hz a h1 h2))
      (fun i hi => by rw [RodecV.getByte_of_memEq hmem0, hdata i (by omega), sgData_params i hi])
  -- 3. `blkLebPre` (`CODE_rodec_sg[60..64]`)
  have hstP := symRun_reloc symLebPre indepLebPre (CodeAt.sub codeAt_SG_rodec 60 5 (by decide)) s2
    hs2pc (by simp [Result.obligs, symLebPre.res, Oblig.all])
  set s3 := symLebPre.res.st.toState s2 (symLebPre.res.pc.eval s2 + ((SG_PC_rodec + BitVec.ofNat 64 (4 * 60)) - 0x1000#64)) with hs3
  have hregP : RegsPreserved [.x2, .x6, .x28, .x30] s2 s3 := SymState.regsPreserved presLebPre s2 _
  have hmemP : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil memNilLebPre s2 _
  -- 4. 160-word LEB loop
  obtain ⟨s4, hstL, hs4pc, hs4_2, hs4_6, hs4ro, hs4no, hregL⟩ :=
    rd_loop codeAt_SG_rodec 159 0 s3 rfl
      (by rw [hs3, SymState.toState_pc]; simp only [symLebPre.res, E.eval]; decide)
      (by rw [hs3, SymState.toState_getReg]; simp only [symLebPre.res, RegFile.get, E.eval, hs2_10]; rfl)
      (by rw [hs3, SymState.toState_getReg]; simp only [symLebPre.res, RegFile.get, E.eval, hs2_11])
      (by rw [hs3, SymState.toState_getReg]; simp only [symLebPre.res, RegFile.get, E.eval, BinOp.eval, hs2_11]; rfl)
      (by rw [hs3, SymState.toState_getReg]; simp only [symLebPre.res, RegFile.get, E.eval])
      (fun k hk => absurd hk (Nat.not_lt_zero k))
      (fun i _ hi => by
        unfold MachineState.getByte
        rw [hmemP, hs2no _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)), hmem0]
        have := hdata (137 + i) (by omega)
        rw [show 0xfffd80 + (137 + i) = 0xfffe09 + i by omega] at this
        exact this.trans (sgData_leb i hi))
  -- 5. `addi sp, sp, 5`
  have hstPad := symRun_reloc symPad indepPad (CodeAt.sub codeAt_SG_rodec 82 1 (by decide)) s4
    hs4pc (by simp [Result.obligs, symPad.res, Oblig.all])
  set s5 := symPad.res.st.toState s4 (symPad.res.pc.eval s4 + ((SG_PC_rodec + BitVec.ofNat 64 (4 * 82)) - 0x1000#64)) with hs5
  have hregPad : RegsPreserved [.x2] s4 s5 := SymState.regsPreserved presPad s4 _
  have hmemPad : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil memNilPad s4 _
  -- 6. `SbNibble.sb_nib_run` (`CODE_rodec_sg[83..91]`)
  have hcNib : CodeAt signImage (SG_PC_rodec + 332#64) SbNibble.CODE_sb_nib := by
    have h := CodeAt.sub codeAt_SG_rodec 83 9 (by decide); rw [sg_nib_eq] at h; exact h
  obtain ⟨s6, hstNib, hs6pc, hs6_5, _, _, hs6nib, hs6no, hregNib⟩ :=
    SbNibble.sb_nib_run hcNib s5
      (by rw [hs5, SymState.toState_pc]; simp only [symPad.res, E.eval]; decide)
      (by rw [hs5, SymState.toState_getReg]; simp only [symPad.res, RegFile.get, E.eval, BinOp.eval, hs4_2]; rfl)
      ((hregPad .x6 (by decide)).trans hs4_6)
      (fun k hk => by
        unfold MachineState.getByte
        rw [hmemPad, hs4no _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)),
          hmemP, hs2no _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)), hmem0]
        have := hdata (568 + k) (by omega)
        rw [show 0xfffd80 + (568 + k) = 0xffffb8 + k by omega] at this
        exact this.trans (sgData_nib k hk))
  -- 7. `blkEnd` (`CODE_rodec_sg[92..94]`) + `symTail` (`j 0x1004`)
  have hstE := symRun_reloc symEnd indepEnd (CodeAt.sub codeAt_SG_rodec 92 3 (by decide)) s6
    (by rw [hs6pc]; decide) (by simp [Result.obligs, symEnd.res, Oblig.all])
  set s7 := symEnd.res.st.toState s6 (symEnd.res.pc.eval s6 + ((SG_PC_rodec + BitVec.ofNat 64 (4 * 92)) - 0x1000#64)) with hs7
  have hregE : RegsPreserved [.x2, .x15] s6 s7 := SymState.regsPreserved presEnd s6 _
  have hmemE : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil memNilEnd s6 _
  have hstT := symRun_sound symTail codeAt_SG_rodec_tail s7
    (by rw [hs7, SymState.toState_pc]; simp only [symEnd.res, E.eval]; decide) trivial
  set t := symTail.res.toState s7 with ht
  have hmemT : ∀ a, t.getMem a = s7.getMem a := fun _ => rfl
  have hsteps := ((((((hst0.trans hstM).trans hstP).trans hstL).trans hstPad).trans hstNib).trans hstE).trans hstT
  refine ⟨_, t, ?_, hsteps, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hdw : RodecV.dwStepsFrom 0 (159 + 1) = 3236 := RodecV.dwStepsFrom_all
    simp only [symGpTp.res, symLebPre.res, hdw, symPad.res, symEnd.res, symTail.res]; omega
  · change s7.getReg .x2 = _
    rw [hs7, SymState.toState_getReg]; simp [symEnd.res, RegFile.get, E.eval, BinOp.eval]
  · change s7.getReg .x3 = _
    rw [hregE .x3 (by decide), hregNib .x3 (by decide), hregPad .x3 (by decide), hregL .x3 (by decide),
      hregP .x3 (by decide), hs2_3, hs1_3]
  · change s7.getReg .x4 = _
    rw [hregE .x4 (by decide), hregNib .x4 (by decide), hregPad .x4 (by decide), hregL .x4 (by decide),
      hregP .x4 (by decide), hs2_4, hs1_4]
  · change s7.getReg .x15 = _
    rw [hs7, SymState.toState_getReg]; simp only [symEnd.res, RegFile.get, E.eval, hs6_5]
  · intro i hi
    rw [hmemT, hmemE, hs6no _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hmemPad,
      hs4no _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)), hmemP]
    exact hs2ms i hi
  · intro i hi
    by_cases h160 : i < 160
    · rw [hmemT, hmemE, hs6no _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hmemPad]
      exact hs4ro i h160
    · rw [hmemT, hmemE, show 0xfffa70 + 8 * i = 0xffff70 + 8 * (i - 160) by omega]
      have := hs6nib (i - 160) (by omega)
      rwa [show 160 + (i - 160) = i by omega] at this
  · intro a ha
    rw [hmemT, hmemE, hs6no a (by omega), hmemPad, hs4no a (.inl (by omega)), hmemP, hs2no a (.inl ha), hmem0]

end ShrincsGolfCandidate.S2769.Machine.RodecS

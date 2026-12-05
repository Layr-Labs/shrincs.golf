import ShrincsGolfCandidate.Bgs4.Machine.VerTree
import ShrincsGolfCandidate.Bgs4.Machine.CarryVer

/-!
# `verify`: the carry stubs of the hypertree loop (`VerCarryStub.lean`)

Two stubs appended after the verify image (word `VS`), reached by patched jumps:

* `S1` (word `304`, after `decode_wots`): fail if `a0 = 0`, if the payload `t2 ≥ 2^8`, or if the carried
  bits of the layer's level-0 authentication node in `NARR` are not zero; otherwise add `t2 << carryOff l`
  to the node's first word and continue at word `305`.
* `S2` (word `312`, after `ht_ver_tree`): subtract the carried byte again (restoring `NARR`), execute the
  displaced `mv tp, s2` and continue at word `313`.

`carryOff l` is read from the nibble table `0x2456`; the node is `NARR[s0]` with `s0 = 141 + htAuthBase l`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.VerCarryStub

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.VerTree
open ShrincsGolfCandidate.Bgs4.Machine.CarryVer

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

abbrev TP (k : Nat) : Word := 0x1000#64 + BitVec.ofNat 64 (4 * k)

/-- Word index of the stubs. -/
def VS : Nat := 1150

/-- `NARR` index of layer `l`'s level-0 authentication node. -/
abbrev AB (l : Nat) : Nat := 141 + htAuthBase l

def vsJ1 : List (BitVec 32) := (verifyTopCode.drop 304).take 1
def vsJ2 : List (BitVec 32) := (verifyTopCode.drop 312).take 1
def vsB1 : List (BitVec 32) := (verifyCode.drop VS).take 1
def vsB2 : List (BitVec 32) := (verifyCode.drop (VS + 1)).take 2
def vsB3a : List (BitVec 32) := (verifyCode.drop (VS + 3)).take 5
def vsB3b : List (BitVec 32) := (verifyCode.drop (VS + 8)).take 3
def vsB3c : List (BitVec 32) := (verifyCode.drop (VS + 11)).take 4
def vsB4 : List (BitVec 32) := (verifyCode.drop (VS + 15)).take 4
def vsS2a : List (BitVec 32) := (verifyCode.drop (VS + 19)).take 5
def vsS2b : List (BitVec 32) := (verifyCode.drop (VS + 24)).take 3
def vsS2c : List (BitVec 32) := (verifyCode.drop (VS + 27)).take 8

shrincs_block yJ1 := symRun {} vsJ1 0x1000#64 4
shrincs_block yJ2 := symRun {} vsJ2 0x1000#64 4
shrincs_block y1 := symRun {} vsB1 0x1000#64 4
shrincs_block y2 := symRun {} vsB2 0x1000#64 6
shrincs_block y3a := symRun {} vsB3a 0x1000#64 8
shrincs_block y3b := symRun {} vsB3b 0x1000#64 6
shrincs_block y3c := symRun {} vsB3c 0x1000#64 8
shrincs_block y4 := symRun {} vsB4 0x1000#64 8
shrincs_block yS2a := symRun {} vsS2a 0x1000#64 8
shrincs_block yS2b := symRun {} vsS2b 0x1000#64 6
shrincs_block yS2c := symRun {} vsS2c 0x1000#64 12

theorem iJ1 : allPcIndep vsJ1 = true := rfl
theorem iJ2 : allPcIndep vsJ2 = true := rfl
theorem i1 : allPcIndep vsB1 = true := rfl
theorem i2 : allPcIndep vsB2 = true := rfl
theorem i3a : allPcIndep vsB3a = true := rfl
theorem i3b : allPcIndep vsB3b = true := rfl
theorem i3c : allPcIndep vsB3c = true := rfl
theorem i4 : allPcIndep vsB4 = true := rfl
theorem iS2a : allPcIndep vsS2a = true := rfl
theorem iS2b : allPcIndep vsS2b = true := rfl
theorem iS2c : allPcIndep vsS2c = true := rfl

theorem cJ1 : CodeAt verifyImage (TP 304) vsJ1 :=
  CodeAt.sub codeAt_verifyTop 304 1 (by rw [verifyTopCode_len]; decide)
theorem cJ2 : CodeAt verifyImage (TP 312) vsJ2 :=
  CodeAt.sub codeAt_verifyTop 312 1 (by rw [verifyTopCode_len]; decide)
theorem c1 : CodeAt verifyImage (TP VS) vsB1 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem c2 : CodeAt verifyImage (TP (VS + 1)) vsB2 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem c3a : CodeAt verifyImage (TP (VS + 3)) vsB3a := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem c3b : CodeAt verifyImage (TP (VS + 8)) vsB3b := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem c3c : CodeAt verifyImage (TP (VS + 11)) vsB3c := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem c4 : CodeAt verifyImage (TP (VS + 15)) vsB4 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem cS2a : CodeAt verifyImage (TP (VS + 19)) vsS2a := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem cS2b : CodeAt verifyImage (TP (VS + 24)) vsS2b := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem cS2c : CodeAt verifyImage (TP (VS + 27)) vsS2c := CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem pJ1 : regFilePreserved [] yJ1.res.st.regs = true := rfl
theorem pJ2 : regFilePreserved [] yJ2.res.st.regs = true := rfl
theorem p1 : regFilePreserved [] y1.res.st.regs = true := rfl
theorem p2 : regFilePreserved [.x5] y2.res.st.regs = true := rfl
theorem p3a : regFilePreserved [.x6, .x12] y3a.res.st.regs = true := rfl
theorem p3b : regFilePreserved [.x12, .x28] y3b.res.st.regs = true := rfl
theorem p3c : regFilePreserved [.x29, .x30] y3c.res.st.regs = true := rfl
theorem p4 : regFilePreserved [.x29, .x30] y4.res.st.regs = true := rfl
theorem pS2a : regFilePreserved [.x6, .x7] yS2a.res.st.regs = true := rfl
theorem pS2b : regFilePreserved [.x7, .x28] yS2b.res.st.regs = true := rfl
theorem pS2c : regFilePreserved [.x4, .x29, .x30] yS2c.res.st.regs = true := rfl

theorem mJ1 : yJ1.res.st.mem = [] := rfl
theorem mJ2 : yJ2.res.st.mem = [] := rfl
theorem m1 : y1.res.st.mem = [] := rfl
theorem m2 : y2.res.st.mem = [] := rfl
theorem m3a : y3a.res.st.mem = [] := rfl
theorem m3b : y3b.res.st.mem = [] := rfl
theorem m3c : y3c.res.st.mem = [] := rfl
theorem mS2a : yS2a.res.st.mem = [] := rfl
theorem mS2b : yS2b.res.st.mem = [] := rfl

theorem narrW_AB_valid (l : Nat) (hl : l < 4) : accessValid (narrW (AB l) 0) 8 = true := by
  interval_cases l <;> decide

theorem ult_pay {pay : Nat} (hp : pay < 2 ^ CARRY_BITS) : BitVec.ult (BitVec.ofNat 64 pay) 256#64 = true := by
  unfold CARRY_BITS at hp
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
  rw [Nat.mod_eq_of_lt (by omega)]
  exact hp

/-- `S1` on an accepted answer whose payload fits and whose wire node has zero carried bits: the node's
    first word gets the payload; control returns to word `305`. -/
theorem verS1_ok (l pay : Nat) (hl : l < 4) (n : Node) (s : MachineState)
    (hpc : s.pc = TP 304)
    (h10 : s.getReg .x10 = 1#64) (h12 : s.getReg .x7 = BitVec.ofNat 64 pay)
    (h3 : s.getReg .x3 = BitVec.ofNat 64 l) (h8 : s.getReg .x8 = BitVec.ofNat 64 (AB l))
    (hw : s.getMem (narrW (AB l) 0) = nodeLo0 n)
    (hpay : pay < 2 ^ CARRY_BITS) (hz : carryTarget l n = 0) :
    ∃ t, Steps verifyImage s 20 20 t ∧ t.pc = TP 305 ∧
      t.getMem (narrW (AB l) 0) = nodeLo0 (carrySplice l n pay) ∧
      (∀ a, a ≠ narrW (AB l) 0 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x5, .x6, .x12, .x28, .x29, .x30] s t := by
  -- [304] j S1
  have st0 := symRun_reloc yJ1 iJ1 cJ1 s hpc trivial
  set s1 := yJ1.res.st.toState s (yJ1.res.pc.eval s + (TP 304 - 0x1000#64)) with hs1
  have hpc1 : s1.pc = TP VS := by simp only [hs1, SymState.toState_pc, yJ1.res, E.eval]; decide
  have hR1 : RegsPreserved [] s s1 := SymState.regsPreserved pJ1 s _
  have hM1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil mJ1 s _
  -- beqz a0
  have st1 := symRun_reloc y1 i1 c1 s1 hpc1 trivial
  set s2 := y1.res.st.toState s1 (y1.res.pc.eval s1 + (TP VS - 0x1000#64)) with hs2
  have h1_10 : s1.getReg .x10 = 1#64 := (hR1 .x10 (by decide)).trans h10
  have hpc2 : s2.pc = TP (VS + 1) := by
    simp only [hs2, SymState.toState_pc, y1.res, E.eval, CmpOp.eval, h1_10,
      show ((1#64 : Word) == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
    decide
  have hR2 : RegsPreserved [] s1 s2 := SymState.regsPreserved p1 s1 _
  have hM2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil m1 s1 _
  -- li t0, 256 ; bgeu a2, t0
  have st2 := symRun_reloc y2 i2 c2 s2 hpc2 trivial
  set s3 := y2.res.st.toState s2 (y2.res.pc.eval s2 + (TP (VS + 1) - 0x1000#64)) with hs3
  have h2_12 : s2.getReg .x7 = BitVec.ofNat 64 pay :=
    (hR2 .x7 (by decide)).trans ((hR1 .x7 (by decide)).trans h12)
  have hpc3 : s3.pc = TP (VS + 3) := by
    simp only [hs3, SymState.toState_pc, y2.res, E.eval, CmpOp.eval, h2_12, ult_pay hpay, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    decide
  have hR3 : RegsPreserved [.x5] s2 s3 := SymState.regsPreserved p2 s2 _
  have hM3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil m2 s2 _
  have hR03 : RegsPreserved [.x5] s s3 :=
    (hR1.trans hR2 (fun _ h => h) (fun _ h => h)).trans hR3 (by simp) (fun _ h => h)
  -- t1 = carryOff l
  have st3 := symRun_reloc y3a i3a c3a s3 hpc3 trivial
  set s4 := y3a.res.st.toState s3 (y3a.res.pc.eval s3 + (TP (VS + 3) - 0x1000#64)) with hs4
  have hpc4 : s4.pc = TP (VS + 8) := by simp only [hs4, SymState.toState_pc, y3a.res, E.eval]; decide
  have h3_3 : s3.getReg .x3 = BitVec.ofNat 64 l := (hR03 .x3 (by decide)).trans h3
  have h4_6 : s4.getReg .x6 = BitVec.ofNat 64 (carryOff l) := by
    simp only [hs4, SymState.toState_getReg, y3a.res, RegFile.get, E.eval, BinOp.eval, h3_3]
    exact offWord l hl
  have hR4 : RegsPreserved [.x6, .x12] s3 s4 := SymState.regsPreserved p3a s3 _
  have hM4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil m3a s3 _
  -- t2 = &NARR[s0]
  have st4 := symRun_reloc y3b i3b c3b s4 hpc4 trivial
  set s5 := y3b.res.st.toState s4 (y3b.res.pc.eval s4 + (TP (VS + 8) - 0x1000#64)) with hs5
  have hpc5 : s5.pc = TP (VS + 11) := by simp only [hs5, SymState.toState_pc, y3b.res, E.eval]; decide
  have h4_8 : s4.getReg .x8 = BitVec.ofNat 64 (AB l) :=
    (hR4 .x8 (by decide)).trans ((hR03 .x8 (by decide)).trans h8)
  have h5_7 : s5.getReg .x12 = narrW (AB l) 0 := by
    simp only [hs5, SymState.toState_getReg, y3b.res, RegFile.get, E.eval, BinOp.eval, h4_8]
    exact addrWord l hl
  have hR5 : RegsPreserved [.x12, .x28] s4 s5 := SymState.regsPreserved p3b s4 _
  have hM5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil m3b s4 _
  have h5_6 : s5.getReg .x6 = BitVec.ofNat 64 (carryOff l) := (hR5 .x6 (by decide)).trans h4_6
  have hM05 : ∀ a, s5.getMem a = s.getMem a := fun a => by rw [hM5, hM4, hM3, hM2, hM1]
  -- ld t4 ; srl ; andi ; bnez
  have hob6 : y3c.res.obligs s5 := by
    simp only [Result.obligs, y3c.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5_7, BitVec.add_zero]
    exact narrW_AB_valid l hl
  have st5 := symRun_reloc y3c i3c c3c s5 hpc5 hob6
  set s6 := y3c.res.st.toState s5 (y3c.res.pc.eval s5 + (TP (VS + 11) - 0x1000#64)) with hs6
  have h6_30v : (s5.getMem (s5.getReg .x12) >>> ((s5.getReg .x6).toNat % 64)) &&& 255#64 = 0#64 := by
    rw [h5_7, h5_6, hM05, hw, chkWord_node, hz]
  have hpc6 : s6.pc = TP (VS + 15) := by
    simp only [hs6, SymState.toState_pc, y3c.res, E.eval, CmpOp.eval, BinOp.eval, h6_30v,
      show ((0#64 : Word) != 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
    decide
  have h6_29 : s6.getReg .x29 = nodeLo0 n := by
    simp only [hs6, SymState.toState_getReg, y3c.res, RegFile.get, E.eval, h5_7]
    rw [hM05, hw]
  have hR6 : RegsPreserved [.x29, .x30] s5 s6 := SymState.regsPreserved p3c s5 _
  have hM6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil m3c s5 _
  have h6_7 : s6.getReg .x12 = narrW (AB l) 0 := (hR6 .x12 (by decide)).trans h5_7
  have h6_6 : s6.getReg .x6 = BitVec.ofNat 64 (carryOff l) := (hR6 .x6 (by decide)).trans h5_6
  have h6_12 : s6.getReg .x7 = BitVec.ofNat 64 pay :=
    (hR6 .x7 (by decide)).trans ((hR5 .x7 (by decide)).trans ((hR4 .x7 (by decide)).trans
      ((hR03 .x7 (by decide)).trans h12)))
  -- sll ; add ; sd ; j 305
  have hob7 : y4.res.obligs s6 := by
    simp only [Result.obligs, y4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h6_7, BitVec.add_zero]
    exact narrW_AB_valid l hl
  have st6 := symRun_reloc y4 i4 c4 s6 hpc6 hob7
  set s7 := y4.res.st.toState s6 (y4.res.pc.eval s6 + (TP (VS + 15) - 0x1000#64)) with hs7
  have hpc7 : s7.pc = TP 305 := by simp only [hs7, SymState.toState_pc, y4.res, E.eval]; decide
  have hR7 : RegsPreserved [.x29, .x30] s6 s7 := SymState.regsPreserved p4 s6 _
  have hM7 : ∀ a, s7.getMem a =
      if a = narrW (AB l) 0 then nodeLo0 (carrySplice l n pay) else s6.getMem a := fun a => by
    simp only [hs7, SymState.toState_getMem, y4.res, memEval, Addr.eval, E.eval, BinOp.eval, h6_7, h6_29, h6_12,
      h6_6, BitVec.add_zero, spliceWord l hz hpay]
  refine ⟨s7, Steps.of_eq ((((((st0.trans st1).trans st2).trans st3).trans st4).trans st5).trans st6)
    (by simp [yJ1.res, y1.res, y2.res, y3a.res, y3b.res, y3c.res, y4.res])
    (by simp [yJ1.res, y1.res, y2.res, y3a.res, y3b.res, y3c.res, y4.res]), hpc7, ?_, ?_, ?_⟩
  · rw [hM7, if_pos rfl]
  · intro a ha
    rw [hM7, if_neg ha, hM6, hM05]
  · have h04 : RegsPreserved [.x5, .x6, .x12] s s4 := hR03.trans hR4 (by simp) (by simp)
    have h05 : RegsPreserved [.x5, .x6, .x12, .x28] s s5 := h04.trans hR5 (by simp) (by simp)
    have h06 : RegsPreserved [.x5, .x6, .x12, .x28, .x29, .x30] s s6 := h05.trans hR6 (by simp) (by simp)
    exact h06.trans hR7 (fun _ h => h) (by simp)

/-- `S1` after a failed decode (`a0 = 0`): straight to `ver_fail`. -/
theorem verS1_fail_dw (s : MachineState) (hpc : s.pc = TP 304) (h10 : s.getReg .x10 = 0#64) :
    ∃ t, Steps verifyImage s 2 2 t ∧ t.pc = AutoLayout.VR_PC_ver_fail ∧
      (∀ a, t.getMem a = s.getMem a) ∧ RegsPreserved [] s t := by
  have st0 := symRun_reloc yJ1 iJ1 cJ1 s hpc trivial
  set s1 := yJ1.res.st.toState s (yJ1.res.pc.eval s + (TP 304 - 0x1000#64)) with hs1
  have hpc1 : s1.pc = TP VS := by simp only [hs1, SymState.toState_pc, yJ1.res, E.eval]; decide
  have hR1 : RegsPreserved [] s s1 := SymState.regsPreserved pJ1 s _
  have hM1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil mJ1 s _
  have st1 := symRun_reloc y1 i1 c1 s1 hpc1 trivial
  set s2 := y1.res.st.toState s1 (y1.res.pc.eval s1 + (TP VS - 0x1000#64)) with hs2
  have h1_10 : s1.getReg .x10 = 0#64 := (hR1 .x10 (by decide)).trans h10
  have hpc2 : s2.pc = AutoLayout.VR_PC_ver_fail := by
    simp only [hs2, SymState.toState_pc, y1.res, E.eval, CmpOp.eval, h1_10, beq_self_eq_true, ↓reduceIte]
    decide
  have hR2 : RegsPreserved [] s1 s2 := SymState.regsPreserved p1 s1 _
  have hM2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil m1 s1 _
  exact ⟨s2, Steps.of_eq (st0.trans st1) (by simp [yJ1.res, y1.res]) (by simp [yJ1.res, y1.res]), hpc2,
    fun a => by rw [hM2, hM1], hR1.trans hR2 (fun _ h => h) (fun _ h => h)⟩

/-- `S1` with a payload that does not fit the carried byte: `ver_fail`. -/
theorem verS1_fail_pay (pay : Nat) (s : MachineState) (hpc : s.pc = TP 304)
    (h10 : s.getReg .x10 = 1#64) (h12 : s.getReg .x7 = BitVec.ofNat 64 pay)
    (hp64 : pay < 2 ^ 64) (hpay : ¬ pay < 2 ^ CARRY_BITS) :
    ∃ t, Steps verifyImage s 4 4 t ∧ t.pc = AutoLayout.VR_PC_ver_fail ∧
      (∀ a, t.getMem a = s.getMem a) ∧ RegsPreserved [.x5] s t := by
  have st0 := symRun_reloc yJ1 iJ1 cJ1 s hpc trivial
  set s1 := yJ1.res.st.toState s (yJ1.res.pc.eval s + (TP 304 - 0x1000#64)) with hs1
  have hpc1 : s1.pc = TP VS := by simp only [hs1, SymState.toState_pc, yJ1.res, E.eval]; decide
  have hR1 : RegsPreserved [] s s1 := SymState.regsPreserved pJ1 s _
  have hM1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil mJ1 s _
  have st1 := symRun_reloc y1 i1 c1 s1 hpc1 trivial
  set s2 := y1.res.st.toState s1 (y1.res.pc.eval s1 + (TP VS - 0x1000#64)) with hs2
  have h1_10 : s1.getReg .x10 = 1#64 := (hR1 .x10 (by decide)).trans h10
  have hpc2 : s2.pc = TP (VS + 1) := by
    simp only [hs2, SymState.toState_pc, y1.res, E.eval, CmpOp.eval, h1_10,
      show ((1#64 : Word) == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
    decide
  have hR2 : RegsPreserved [] s1 s2 := SymState.regsPreserved p1 s1 _
  have hM2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil m1 s1 _
  have st2 := symRun_reloc y2 i2 c2 s2 hpc2 trivial
  set s3 := y2.res.st.toState s2 (y2.res.pc.eval s2 + (TP (VS + 1) - 0x1000#64)) with hs3
  have h2_12 : s2.getReg .x7 = BitVec.ofNat 64 pay :=
    (hR2 .x7 (by decide)).trans ((hR1 .x7 (by decide)).trans h12)
  have hult : BitVec.ult (BitVec.ofNat 64 pay) 256#64 = false := by
    unfold CARRY_BITS at hpay
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]
    rw [Nat.mod_eq_of_lt hp64]
    exact hpay
  have hpc3 : s3.pc = AutoLayout.VR_PC_ver_fail := by
    simp only [hs3, SymState.toState_pc, y2.res, E.eval, CmpOp.eval, h2_12, hult, Bool.not_false, ↓reduceIte]
    decide
  have hR3 : RegsPreserved [.x5] s2 s3 := SymState.regsPreserved p2 s2 _
  have hM3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil m2 s2 _
  exact ⟨s3, Steps.of_eq ((st0.trans st1).trans st2) (by simp [yJ1.res, y1.res, y2.res])
    (by simp [yJ1.res, y1.res, y2.res]), hpc3, fun a => by rw [hM3, hM2, hM1],
    (hR1.trans hR2 (fun _ h => h) (fun _ h => h)).trans hR3 (by simp) (fun _ h => h)⟩

theorem ofNat_carry_ne_zero {k : Nat} (hk : k ≠ 0) (hlt : k < 2 ^ CARRY_BITS) :
    ((BitVec.ofNat 64 k : Word) != 0#64) = true := by
  unfold CARRY_BITS at hlt
  rw [bne_iff_ne]
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  exact hk this

/-- `S1` on a wire node whose carried bits are not zero: `ver_fail`, memory untouched. -/
theorem verS1_fail_bits (l pay : Nat) (hl : l < 4) (n : Node) (s : MachineState)
    (hpc : s.pc = TP 304)
    (h10 : s.getReg .x10 = 1#64) (h12 : s.getReg .x7 = BitVec.ofNat 64 pay)
    (h3 : s.getReg .x3 = BitVec.ofNat 64 l) (h8 : s.getReg .x8 = BitVec.ofNat 64 (AB l))
    (hw : s.getMem (narrW (AB l) 0) = nodeLo0 n)
    (hpay : pay < 2 ^ CARRY_BITS) (hz : carryTarget l n ≠ 0) :
    ∃ t, Steps verifyImage s 16 16 t ∧ t.pc = AutoLayout.VR_PC_ver_fail ∧
      (∀ a, t.getMem a = s.getMem a) ∧
      RegsPreserved [.x5, .x6, .x12, .x28, .x29, .x30] s t := by
  have st0 := symRun_reloc yJ1 iJ1 cJ1 s hpc trivial
  set s1 := yJ1.res.st.toState s (yJ1.res.pc.eval s + (TP 304 - 0x1000#64)) with hs1
  have hpc1 : s1.pc = TP VS := by simp only [hs1, SymState.toState_pc, yJ1.res, E.eval]; decide
  have hR1 : RegsPreserved [] s s1 := SymState.regsPreserved pJ1 s _
  have hM1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil mJ1 s _
  have st1 := symRun_reloc y1 i1 c1 s1 hpc1 trivial
  set s2 := y1.res.st.toState s1 (y1.res.pc.eval s1 + (TP VS - 0x1000#64)) with hs2
  have h1_10 : s1.getReg .x10 = 1#64 := (hR1 .x10 (by decide)).trans h10
  have hpc2 : s2.pc = TP (VS + 1) := by
    simp only [hs2, SymState.toState_pc, y1.res, E.eval, CmpOp.eval, h1_10,
      show ((1#64 : Word) == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
    decide
  have hR2 : RegsPreserved [] s1 s2 := SymState.regsPreserved p1 s1 _
  have hM2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil m1 s1 _
  have st2 := symRun_reloc y2 i2 c2 s2 hpc2 trivial
  set s3 := y2.res.st.toState s2 (y2.res.pc.eval s2 + (TP (VS + 1) - 0x1000#64)) with hs3
  have h2_12 : s2.getReg .x7 = BitVec.ofNat 64 pay :=
    (hR2 .x7 (by decide)).trans ((hR1 .x7 (by decide)).trans h12)
  have hpc3 : s3.pc = TP (VS + 3) := by
    simp only [hs3, SymState.toState_pc, y2.res, E.eval, CmpOp.eval, h2_12, ult_pay hpay, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    decide
  have hR3 : RegsPreserved [.x5] s2 s3 := SymState.regsPreserved p2 s2 _
  have hM3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil m2 s2 _
  have hR03 : RegsPreserved [.x5] s s3 :=
    (hR1.trans hR2 (fun _ h => h) (fun _ h => h)).trans hR3 (by simp) (fun _ h => h)
  have st3 := symRun_reloc y3a i3a c3a s3 hpc3 trivial
  set s4 := y3a.res.st.toState s3 (y3a.res.pc.eval s3 + (TP (VS + 3) - 0x1000#64)) with hs4
  have hpc4 : s4.pc = TP (VS + 8) := by simp only [hs4, SymState.toState_pc, y3a.res, E.eval]; decide
  have h3_3 : s3.getReg .x3 = BitVec.ofNat 64 l := (hR03 .x3 (by decide)).trans h3
  have h4_6 : s4.getReg .x6 = BitVec.ofNat 64 (carryOff l) := by
    simp only [hs4, SymState.toState_getReg, y3a.res, RegFile.get, E.eval, BinOp.eval, h3_3]
    exact offWord l hl
  have hR4 : RegsPreserved [.x6, .x12] s3 s4 := SymState.regsPreserved p3a s3 _
  have hM4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil m3a s3 _
  have st4 := symRun_reloc y3b i3b c3b s4 hpc4 trivial
  set s5 := y3b.res.st.toState s4 (y3b.res.pc.eval s4 + (TP (VS + 8) - 0x1000#64)) with hs5
  have hpc5 : s5.pc = TP (VS + 11) := by simp only [hs5, SymState.toState_pc, y3b.res, E.eval]; decide
  have h4_8 : s4.getReg .x8 = BitVec.ofNat 64 (AB l) :=
    (hR4 .x8 (by decide)).trans ((hR03 .x8 (by decide)).trans h8)
  have h5_7 : s5.getReg .x12 = narrW (AB l) 0 := by
    simp only [hs5, SymState.toState_getReg, y3b.res, RegFile.get, E.eval, BinOp.eval, h4_8]
    exact addrWord l hl
  have hR5 : RegsPreserved [.x12, .x28] s4 s5 := SymState.regsPreserved p3b s4 _
  have hM5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil m3b s4 _
  have h5_6 : s5.getReg .x6 = BitVec.ofNat 64 (carryOff l) := (hR5 .x6 (by decide)).trans h4_6
  have hM05 : ∀ a, s5.getMem a = s.getMem a := fun a => by rw [hM5, hM4, hM3, hM2, hM1]
  have hob6 : y3c.res.obligs s5 := by
    simp only [Result.obligs, y3c.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5_7, BitVec.add_zero]
    exact narrW_AB_valid l hl
  have st5 := symRun_reloc y3c i3c c3c s5 hpc5 hob6
  set s6 := y3c.res.st.toState s5 (y3c.res.pc.eval s5 + (TP (VS + 11) - 0x1000#64)) with hs6
  have h6_30v : (s5.getMem (s5.getReg .x12) >>> ((s5.getReg .x6).toNat % 64)) &&& 255#64 =
      BitVec.ofNat 64 (carryTarget l n) := by
    rw [h5_7, h5_6, hM05, hw, chkWord_node]
  have hpc6 : s6.pc = AutoLayout.VR_PC_ver_fail := by
    simp only [hs6, SymState.toState_pc, y3c.res, E.eval, CmpOp.eval, BinOp.eval, h6_30v,
      ofNat_carry_ne_zero hz (carryTarget_lt l n), ↓reduceIte]
    decide
  have hR6 : RegsPreserved [.x29, .x30] s5 s6 := SymState.regsPreserved p3c s5 _
  have hM6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil m3c s5 _
  refine ⟨s6, Steps.of_eq (((((st0.trans st1).trans st2).trans st3).trans st4).trans st5)
    (by simp [yJ1.res, y1.res, y2.res, y3a.res, y3b.res, y3c.res])
    (by simp [yJ1.res, y1.res, y2.res, y3a.res, y3b.res, y3c.res]), hpc6,
    fun a => by rw [hM6, hM05], ?_⟩
  have h04 : RegsPreserved [.x5, .x6, .x12] s s4 := hR03.trans hR4 (by simp) (by simp)
  have h05 : RegsPreserved [.x5, .x6, .x12, .x28] s s5 := h04.trans hR5 (by simp) (by simp)
  exact h05.trans hR6 (by simp) (by simp)

/-- `S2`: after `ht_ver_tree`, the spliced word of `NARR` is restored, `tp ← s2`, and control returns to
    word `313`. -/
theorem verS2 (l pay : Nat) (hl : l < 4) (n : Node) (s : MachineState)
    (hpc : s.pc = TP 312)
    (h3 : s.getReg .x3 = BitVec.ofNat 64 l) (h8 : s.getReg .x8 = BitVec.ofNat 64 (AB l))
    (hw : s.getMem (narrW (AB l) 0) = nodeLo0 (carrySplice l n pay))
    (hpay : pay < 2 ^ CARRY_BITS) (hz : carryTarget l n = 0) :
    ∃ t, Steps verifyImage s 17 17 t ∧ t.pc = TP 313 ∧
      t.getMem (narrW (AB l) 0) = nodeLo0 n ∧
      (∀ a, a ≠ narrW (AB l) 0 → t.getMem a = s.getMem a) ∧
      t.getReg .x4 = s.getReg .x18 ∧
      RegsPreserved [.x4, .x6, .x7, .x28, .x29, .x30] s t := by
  have st0 := symRun_reloc yJ2 iJ2 cJ2 s hpc trivial
  set s1 := yJ2.res.st.toState s (yJ2.res.pc.eval s + (TP 312 - 0x1000#64)) with hs1
  have hpc1 : s1.pc = TP (VS + 19) := by simp only [hs1, SymState.toState_pc, yJ2.res, E.eval]; decide
  have hR1 : RegsPreserved [] s s1 := SymState.regsPreserved pJ2 s _
  have hM1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil mJ2 s _
  have st1 := symRun_reloc yS2a iS2a cS2a s1 hpc1 trivial
  set s2 := yS2a.res.st.toState s1 (yS2a.res.pc.eval s1 + (TP (VS + 19) - 0x1000#64)) with hs2
  have hpc2 : s2.pc = TP (VS + 24) := by simp only [hs2, SymState.toState_pc, yS2a.res, E.eval]; decide
  have h1_3 : s1.getReg .x3 = BitVec.ofNat 64 l := (hR1 .x3 (by decide)).trans h3
  have h2_6 : s2.getReg .x6 = BitVec.ofNat 64 (carryOff l) := by
    simp only [hs2, SymState.toState_getReg, yS2a.res, RegFile.get, E.eval, BinOp.eval, h1_3]
    exact offWord l hl
  have hR2 : RegsPreserved [.x6, .x7] s1 s2 := SymState.regsPreserved pS2a s1 _
  have hM2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil mS2a s1 _
  have st2 := symRun_reloc yS2b iS2b cS2b s2 hpc2 trivial
  set s3 := yS2b.res.st.toState s2 (yS2b.res.pc.eval s2 + (TP (VS + 24) - 0x1000#64)) with hs3
  have hpc3 : s3.pc = TP (VS + 27) := by simp only [hs3, SymState.toState_pc, yS2b.res, E.eval]; decide
  have h2_8 : s2.getReg .x8 = BitVec.ofNat 64 (AB l) :=
    (hR2 .x8 (by decide)).trans ((hR1 .x8 (by decide)).trans h8)
  have h3_7 : s3.getReg .x7 = narrW (AB l) 0 := by
    simp only [hs3, SymState.toState_getReg, yS2b.res, RegFile.get, E.eval, BinOp.eval, h2_8]
    exact addrWord l hl
  have hR3 : RegsPreserved [.x7, .x28] s2 s3 := SymState.regsPreserved pS2b s2 _
  have hM3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil mS2b s2 _
  have h3_6 : s3.getReg .x6 = BitVec.ofNat 64 (carryOff l) := (hR3 .x6 (by decide)).trans h2_6
  have hM03 : ∀ a, s3.getMem a = s.getMem a := fun a => by rw [hM3, hM2, hM1]
  have h3_18 : s3.getReg .x18 = s.getReg .x18 :=
    (hR3 .x18 (by decide)).trans ((hR2 .x18 (by decide)).trans (hR1 .x18 (by decide)))
  have hob4 : yS2c.res.obligs s3 := by
    simp only [Result.obligs, yS2c.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h3_7, BitVec.add_zero]
    exact narrW_AB_valid l hl
  have st3 := symRun_reloc yS2c iS2c cS2c s3 hpc3 hob4
  set s4 := yS2c.res.st.toState s3 (yS2c.res.pc.eval s3 + (TP (VS + 27) - 0x1000#64)) with hs4
  have hpc4 : s4.pc = TP 313 := by simp only [hs4, SymState.toState_pc, yS2c.res, E.eval]; decide
  have hR4 : RegsPreserved [.x4, .x29, .x30] s3 s4 := SymState.regsPreserved pS2c s3 _
  have h4_4 : s4.getReg .x4 = s.getReg .x18 := by
    simp only [hs4, SymState.toState_getReg, yS2c.res, RegFile.get, E.eval]
    exact h3_18
  have hM4 : ∀ a, s4.getMem a = if a = narrW (AB l) 0 then nodeLo0 n else s3.getMem a := fun a => by
    simp only [hs4, SymState.toState_getMem, yS2c.res, memEval, Addr.eval, E.eval, BinOp.eval, h3_7, h3_6,
      BitVec.add_zero, hM03 (narrW (AB l) 0), hw, restoreWord l hz hpay]
  refine ⟨s4, Steps.of_eq (((st0.trans st1).trans st2).trans st3)
    (by simp [yJ2.res, yS2a.res, yS2b.res, yS2c.res]) (by simp [yJ2.res, yS2a.res, yS2b.res, yS2c.res]),
    hpc4, ?_, ?_, h4_4, ?_⟩
  · rw [hM4, if_pos rfl]
  · intro a ha
    rw [hM4, if_neg ha, hM03]
  · have h02 : RegsPreserved [.x6, .x7] s s2 := hR1.trans hR2 (by simp) (fun _ h => h)
    have h03 : RegsPreserved [.x6, .x7, .x28] s s3 := h02.trans hR3 (by simp) (by simp)
    exact h03.trans hR4 (by simp) (by simp)

/-! ### The signature as the tree check sees it -/

open ShrincsGolfCandidate.Bgs4.Scheme ShrincsGolfCandidate.Bgs4.Machine.BgsTree

theorem htAuthBase_lt (l : Nat) (hl : l < 4) : htAuthBase l < MERKLE_SLOTS := by
  interval_cases l <;> decide

/-- `p` with the payload spliced into layer `l`'s level-0 authentication node. -/
def spliceSig (p : ParsedSig) (l pay : Nat) (hl : l < 4) : ParsedSig :=
  let k : Fin MERKLE_SLOTS := ⟨htAuthBase l, htAuthBase_lt l hl⟩
  let m : Fin MERKLE_SLOTS → Node := Function.update p.merkle k (carrySplice l (p.merkle k) pay)
  { p with merkle := m }

theorem spliceSig_merkle (p : ParsedSig) (l pay : Nat) (hl : l < 4) (k : Fin MERKLE_SLOTS) :
    (spliceSig p l pay hl).merkle k =
      if k.val = htAuthBase l then carrySplice l (p.merkle k) pay else p.merkle k := by
  show Function.update p.merkle _ _ k = _
  by_cases h : k.val = htAuthBase l
  · have hk : k = ⟨htAuthBase l, htAuthBase_lt l hl⟩ := Fin.ext h
    rw [if_pos h, hk, Function.update_self]
  · have hk : k ≠ ⟨htAuthBase l, htAuthBase_lt l hl⟩ := fun e => h (congrArg Fin.val e)
    rw [if_neg h, Function.update_of_ne hk]

theorem narrNodeOf_spliceSig (p : ParsedSig) (l pay : Nat) (hl : l < 4) (i : Nat) :
    narrNodeOf (spliceSig p l pay hl) i =
      if i = AB l then carrySplice l (narrNodeOf p i) pay else narrNodeOf p i := by
  have hb := htAuthBase_lt l hl
  unfold MERKLE_SLOTS at hb
  have hAB : AB l = 141 + htAuthBase l := rfl
  unfold narrNodeOf
  by_cases h1 : i < 12
  · simp only [dif_pos h1]; rw [if_neg (by omega)]; rfl
  · by_cases h2 : i = 12
    · simp only [dif_neg h1, if_pos h2]; rw [if_neg (by omega)]; rfl
    · by_cases h3 : i < 141
      · simp only [dif_neg h1, if_neg h2, dif_pos h3]; rw [if_neg (by omega)]; rfl
      · by_cases h4 : i < 181
        · simp only [dif_neg h1, if_neg h2, dif_neg h3, dif_pos h4]
          rw [spliceSig_merkle]
          by_cases he : i = AB l
          · rw [if_pos he, if_pos (by show i - 141 = htAuthBase l; omega)]
          · rw [if_neg he, if_neg (by show ¬ (i - 141 = htAuthBase l); omega)]
        · simp only [dif_neg h1, if_neg h2, dif_neg h3, dif_neg h4]; rw [if_neg (by omega)]

theorem getElem_carrySpliceAuth (l pay : Nat) (xs : List Node) (i : Nat)
    (hi : i < (carrySpliceAuth l pay xs).length) :
    (carrySpliceAuth l pay xs)[i] =
      if i = 0 then carrySplice l (xs.getD 0 0) pay else xs.getD i 0 := by
  cases xs with
  | nil => simp [carrySpliceAuth] at hi
  | cons a rest =>
    cases i with
    | zero => rfl
    | succ j =>
      have hj : j < rest.length := by
        have : (carrySpliceAuth l pay (a :: rest)).length = rest.length + 1 := rfl
        omega
      rw [if_neg (Nat.succ_ne_zero j)]
      show rest[j] = rest.getD j 0
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

theorem getElem_htAuthOf (q : ParsedSig) (l i : Nat) (h : i < (htAuthOf q l).length)
    (hb : htAuthBase l + i < MERKLE_SLOTS) :
    (htAuthOf q l)[i] = q.merkle ⟨htAuthBase l + i, hb⟩ := by
  simp only [htAuthOf, List.getElem_map, List.getElem_range]
  rw [dif_pos hb]

theorem htAuthOf_spliceSig (p : ParsedSig) (l pay : Nat) (hl : l < 4) :
    htAuthOf (spliceSig p l pay hl) l = carrySpliceAuth l pay (htAuthOf p l) := by
  have hbh : htAuthBase l + htHeight l ≤ MERKLE_SLOTS := by interval_cases l <;> decide
  have hh : 1 ≤ htHeight l := by interval_cases l <;> decide
  apply List.ext_getElem
  · rw [length_carrySpliceAuth, length_htAuthOf, length_htAuthOf]
  · intro i h1 h2
    have hi : i < htHeight l := by rw [length_htAuthOf] at h1; exact h1
    have hget : ∀ j (hj : j < htHeight l),
        (htAuthOf p l).getD j 0 = p.merkle ⟨htAuthBase l + j, by omega⟩ := by
      intro j hj
      have hjl : j < (htAuthOf p l).length := by rw [length_htAuthOf]; exact hj
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some,
        getElem_htAuthOf p l j hjl (by omega)]
    rw [getElem_carrySpliceAuth, getElem_htAuthOf _ l i h1 (by omega), spliceSig_merkle]
    by_cases h0 : i = 0
    · subst h0
      rw [if_pos rfl, if_pos (by show htAuthBase l + 0 = htAuthBase l; omega), hget 0 hh]
    · rw [if_neg h0, if_neg (by show ¬ (htAuthBase l + i = htAuthBase l); omega), hget i hi]

theorem narrW_ne {i j k : Nat} (hi : i < N_NARR) (hj : j < N_NARR) (hk : k < 32) (h : i ≠ j ∨ k ≠ 0) :
    narrW i k ≠ narrW j 0 := by
  intro heq
  have := congrArg BitVec.toNat heq
  rw [narrW_toNat hi hk, narrW_toNat hj (by decide)] at this
  omega

theorem AB_lt (l : Nat) (hl : l < 4) : AB l < N_NARR := by interval_cases l <;> decide

/-- A state that differs from an `HtInv p` state only in the first word of `NARR[AB l]`, which holds the
    spliced word, satisfies the memory part of the invariant for the spliced signature. -/
theorem narrSig_splice {p : ParsedSig} {s t : MachineState} (l pay : Nat) (hl : l < 4)
    (h : NarrSigAt s p) (hz : carryTarget l (narrNodeOf p (AB l)) = 0) (hp : pay < 2 ^ CARRY_BITS)
    (hw : t.getMem (narrW (AB l) 0) = nodeLo0 (carrySplice l (narrNodeOf p (AB l)) pay))
    (hm : ∀ a, a ≠ narrW (AB l) 0 → t.getMem a = s.getMem a) :
    NarrSigAt t (spliceSig p l pay hl) := by
  intro i hi
  have hab := AB_lt l hl
  rw [narrNodeOf_spliceSig]
  by_cases he : i = AB l
  · subst he
    rw [if_pos rfl]
    obtain ⟨_, h1, h2⟩ := h (AB l) hab
    refine ⟨hw, ?_, ?_⟩
    · rw [hm _ (narrW_ne hab hab (by decide) (Or.inr (by decide))), nodeLo1_splice l hz hp]; exact h1
    · rw [hm _ (narrW_ne hab hab (by decide) (Or.inr (by decide))), nodeHiBit_splice l hz hp]; exact h2
  · rw [if_neg he]
    obtain ⟨h0, h1, h2⟩ := h i hi
    exact ⟨by rw [hm _ (narrW_ne hi hab (by decide) (Or.inl he))]; exact h0,
      by rw [hm _ (narrW_ne hi hab (by decide) (Or.inl he))]; exact h1,
      by rw [hm _ (narrW_ne hi hab (by decide) (Or.inl he))]; exact h2⟩

/-- Restoring the first word gives back the invariant for `p`. -/
theorem narrSig_restore {p : ParsedSig} {s t : MachineState} (l pay : Nat) (hl : l < 4)
    (h : NarrSigAt s (spliceSig p l pay hl)) (hz : carryTarget l (narrNodeOf p (AB l)) = 0)
    (hp : pay < 2 ^ CARRY_BITS)
    (hw : t.getMem (narrW (AB l) 0) = nodeLo0 (narrNodeOf p (AB l)))
    (hm : ∀ a, a ≠ narrW (AB l) 0 → t.getMem a = s.getMem a) :
    NarrSigAt t p := by
  intro i hi
  have hab := AB_lt l hl
  have hi' := h i hi
  rw [narrNodeOf_spliceSig] at hi'
  by_cases he : i = AB l
  · subst he
    rw [if_pos rfl] at hi'
    obtain ⟨_, h1, h2⟩ := hi'
    refine ⟨hw, ?_, ?_⟩
    · rw [hm _ (narrW_ne hab hab (by decide) (Or.inr (by decide))), h1, nodeLo1_splice l hz hp]
    · rw [hm _ (narrW_ne hab hab (by decide) (Or.inr (by decide))), h2, nodeHiBit_splice l hz hp]
  · rw [if_neg he] at hi'
    obtain ⟨h0, h1, h2⟩ := hi'
    exact ⟨by rw [hm _ (narrW_ne hi hab (by decide) (Or.inl he))]; exact h0,
      by rw [hm _ (narrW_ne hi hab (by decide) (Or.inl he))]; exact h1,
      by rw [hm _ (narrW_ne hi hab (by decide) (Or.inl he))]; exact h2⟩

theorem htStep1Of_spliceSig (p : ParsedSig) (l pay : Nat) (hl : l < 4) (l' : Nat) :
    htStep1Of (spliceSig p l pay hl) l' = htStep1Of p l' := rfl

theorem htOthersOf_spliceSig (p : ParsedSig) (l pay : Nat) (hl : l < 4) (l' : Nat) :
    htOthersOf (spliceSig p l pay hl) l' = htOthersOf p l' := rfl

/-- The range of the one `NARR` word the stubs write. -/
def carryMem (l : Nat) : List (Nat × Nat) := [(0x3000 + 32 * AB l, 0x3000 + 32 * AB l + 8)]

theorem memEqOutside_carry {s t : MachineState} (l : Nat) (hl : l < 4)
    (h : ∀ a, a ≠ narrW (AB l) 0 → t.getMem a = s.getMem a) : MemEqOutside (carryMem l) s t := by
  intro a ha
  have h1 := ha (0x3000 + 32 * AB l, 0x3000 + 32 * AB l + 8) List.mem_cons_self
  refine h a (fun heq => ?_)
  rw [heq, narrW_toNat (AB_lt l hl) (by decide)] at h1
  simp only at h1
  omega

theorem carryMem_hi (l : Nat) : ∀ rng ∈ carryMem l, 0x3000 ≤ rng.1 := by
  intro rng hrng
  simp only [carryMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
  subst hrng
  show 0x3000 ≤ 0x3000 + 32 * AB l
  omega

end ShrincsGolfCandidate.Bgs4.Machine.VerCarryStub

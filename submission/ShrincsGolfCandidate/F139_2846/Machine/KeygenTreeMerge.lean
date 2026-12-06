import ShrincsGolfCandidate.F139_2846.Machine.KeygenMerge
import ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeMerge

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer

set_option maxRecDepth 8000

private theorem parent (lf h : Nat) (hl : lf < 256) (hh : h ≤ 8) :
    BinOp.eval (.w .srl) (BitVec.ofNat 64 lf) (BitVec.ofNat 64 h) =
      BitVec.ofNat 64 (lf / 2 ^ h) := by
  have hp := Nat.div_le_self lf (2 ^ h)
  let w := (BitVec.ofNat 64 lf).truncate 32 >>> h
  have hw : w.toNat = lf / 2 ^ h := by
    simp only [w, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.truncate_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : lf < 2 ^ 64), Nat.mod_eq_of_lt (by omega : lf < 2 ^ 32)]
  have hm : w.msb = false := by
    rw [BitVec.msb_eq_decide, hw]
    exact decide_eq_false_iff_not.mpr (by omega)
  have hShift : ((BitVec.ofNat 64 h).truncate 32).toNat % 32 = h := by
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  change (((BitVec.ofNat 64 lf).truncate 32) >>> (((BitVec.ofNat 64 h).truncate 32).toNat % 32)).signExtend 64 = _
  rw [hShift]
  change w.signExtend 64 = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_signExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hw, hm,
    Bool.false_eq_true, if_false, Nat.add_zero]

private theorem header (lf h : Nat) (hl : lf < 256) (hh : h ≤ 8) :
    (BinOp.eval (.w .sll) (BitVec.ofNat 64 h) 12#64 |||
      (BinOp.eval (.w .srl) (BitVec.ofNat 64 lf) (BitVec.ofNat 64 h) <<< 16)) + 800#64 =
      w0XmssNode 3 h (lf / 2 ^ h) := by
  have hhShift : BinOp.eval (.w .sll) (BitVec.ofNat 64 h) 12#64 =
      BitVec.ofNat 64 (h * 2 ^ 12) := by interval_cases h <;> decide
  have hp := Nat.div_le_self lf (2 ^ h)
  rw [hhShift, parent lf h hl hh, bv_or_shift_eq_add (k := 16) (by omega) (by decide) (by omega),
    show (800#64 : Word) = BitVec.ofNat 64 800 from rfl, bv_ofNat_add]
  unfold w0XmssNode
  apply congrArg (BitVec.ofNat 64)
  omega

abbrev clobbers : List Reg := [.x1, .x5, .x10, .x11, .x12, .x13, .x14, .x15]

shrincs_block mergeArgs := pathRun {} keygenImage keygen_pc_merge_m 12 0x10bc#64 SymState.init

/-- Merge a subtree's two child nodes using the parent derived from the
    saved first-leaf index and height. -/
theorem run (s : MachineState) (lf h : Nat) (left right : NodeM)
    (hl : lf < 256) (hh : h ≤ 8) (hpc : s.pc = 0x10bc#64)
    (hFirst : s.getReg .x8 = BitVec.ofNat 64 lf) (hHeight : s.getReg .x9 = BitVec.ofNat 64 h)
    (hl0 : s.getReg .x20 = (packNodeM left).1) (hl1 : s.getReg .x21 = (packNodeM left).2)
    (hr0 : s.getReg .x10 = (packNodeM right).1) (hr1 : s.getReg .x11 = (packNodeM right).2) :
    SimRun keygenImage s (qQuery (reqXmssNode 3 h (lf / 2 ^ h) 0 left right)) 26 (fun t ans c =>
      t.pc = 0x10e8#64 ∧ AnswerAt t ans ∧ RegsPreserved clobbers s t ∧
      MemEqOutside [(0x1000, 0x1040), (0x1180, 0x11a0)] s t ∧ c = ⟨26, 155, 1, 1⟩) := by
  let u := mergeArgs.res.toState s
  have ho : ∀ o ∈ mergeArgs.res.st.obl, o.holds s := by simp [mergeArgs.res]
  obtain ⟨hs, _, _⟩ :=
    pathRun_sound {} keygenImage keygen_pc_merge_m s 12 0x10bc#64 SymState.init mergeArgs.res mergeArgs ho
  rw [← hpc, SymState.init_toState] at hs
  change Steps keygenImage s 11 11 u at hs
  have hHeader : u.getReg .x10 = w0XmssNode 3 h (lf / 2 ^ h) := by
    change (BinOp.eval (.w .sll) (s.getReg .x9) 12#64 |||
      (BinOp.eval (.w .srl) (s.getReg .x8) (s.getReg .x9) <<< 16)) + 800#64 = _
    rw [hFirst, hHeight]
    exact header lf h hl hh
  have hRun := KeygenMerge.merge u _ left right rfl hHeader hl0 hl1 hr0 hr1
  refine (SimRun.steps_then hs hRun).conseq le_rfl ?_
  rintro t a c ⟨_, ⟨htPc, _, ha0, ha1, ha2, ha3, htReg, htMem, rfl⟩, _, rfl⟩ _
  have huReg : RegsPreserved [.x1, .x10, .x11, .x12, .x13, .x14] s u :=
    Base.SymState.regsPreserved (st := mergeArgs.res.st) rfl s _
  have hRa : u.getReg .x1 = 0x10e8#64 := rfl
  refine ⟨?_, ⟨ha0, ha1, ha2, ha3⟩, ?_, htMem, rfl⟩
  · rw [htPc, hRa] <;> rfl
  · exact huReg.trans htReg (by intro r hr; simp at hr ⊢; tauto) (by intro r hr; simp at hr ⊢; tauto)

end ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeMerge

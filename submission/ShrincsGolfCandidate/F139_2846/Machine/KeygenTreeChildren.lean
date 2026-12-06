import ShrincsGolfCandidate.F139_2846.Machine.CommonHelpers

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeChildren

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub

set_option maxRecDepth 8000

shrincs_block leftBlock := pathRun {} keygenImage keygen_pc_xmss_tree 9 0x1078#64 SymState.init
shrincs_block rightBlock := pathRun {} keygenImage keygen_pc_xmss_tree 10 0x1098#64 SymState.init

private theorem lowerHeight (k : Nat) (hk : k < 8) :
    BinOp.eval (.w .add) (BitVec.ofNat 64 (k + 1)) 0xffffffffffffffff#64 =
      BitVec.ofNat 64 k := by
  interval_cases k <;> decide

private theorem rightFirst (k lf : Nat) (hk : k < 8) (hl : lf + 2 ^ k < 256) :
    BinOp.eval (.w .add) (BitVec.ofNat 64 lf)
        (BinOp.eval (.w .sll) 1#64 (BitVec.ofNat 64 k)) = BitVec.ofNat 64 (lf + 2 ^ k) := by
  have hShift : BinOp.eval (.w .sll) 1#64 (BitVec.ofNat 64 k) = BitVec.ofNat 64 (2 ^ k) := by
    interval_cases k <;> decide
  rw [hShift]
  have hLf : lf < 256 := lt_of_le_of_lt (Nat.le_add_right lf _) hl
  have hPow : (2 : Nat) ^ k < 256 := lt_of_le_of_lt (Nat.le_add_left _ lf) hl
  let w := (BitVec.ofNat 64 lf).truncate 32 + (BitVec.ofNat 64 (2 ^ k)).truncate 32
  have hw : w.toNat = lf + 2 ^ k := by
    simp only [w, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by omega : lf < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (2 : Nat) ^ k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : lf < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : (2 : Nat) ^ k < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : lf + 2 ^ k < 2 ^ 32)]
  have hm : w.msb = false := by
    rw [BitVec.msb_eq_decide, hw]
    exact decide_eq_false_iff_not.mpr (by omega)
  change w.signExtend 64 = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_signExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hw, hm,
    Bool.false_eq_true, if_false, Nat.add_zero]

theorem left (s : MachineState) (k lf : Nat)
    (hk : k < 8) (hpc : s.pc = 0x1078#64)
    (hHeight : s.getReg .x10 = BitVec.ofNat 64 (k + 1))
    (hFirst : s.getReg .x8 = BitVec.ofNat 64 lf) :
    ∃ t, Steps keygenImage s 8 8 t ∧ t.pc = keygen_pc_xmss_tree ∧
      t.getReg .x1 = 0x1098#64 ∧ t.getReg .x10 = BitVec.ofNat 64 k ∧
      t.getReg .x12 = BitVec.ofNat 64 lf ∧ t.getReg .x9 = BitVec.ofNat 64 (k + 1) ∧
      t.getReg .x19 = BitVec.ofNat 64 k ∧
      RegsPreserved [.x1, .x9, .x10, .x11, .x12, .x18, .x19] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have ho : ∀ o ∈ leftBlock.res.st.obl, o.holds s := by simp [leftBlock.res]
  obtain ⟨hs, _, _⟩ :=
    pathRun_sound {} keygenImage keygen_pc_xmss_tree s 9 0x1078#64 SymState.init
      leftBlock.res leftBlock ho
  rw [← hpc, SymState.init_toState] at hs
  have hK : BinOp.eval (.w .add) (s.getReg .x10) 0xffffffffffffffff#64 =
      BitVec.ofNat 64 k := by rw [hHeight]; exact lowerHeight k hk
  exact ⟨leftBlock.res.toState s, hs, rfl, rfl, hK, hFirst, hHeight, hK,
    Base.SymState.regsPreserved (st := leftBlock.res.st) rfl s _, fun _ => rfl⟩

theorem right (s : MachineState) (k lf : Nat) (leftNode : NodeM)
    (hk : k < 8) (hl : lf + 2 ^ k < 256) (hpc : s.pc = 0x1098#64)
    (hChildHeight : s.getReg .x19 = BitVec.ofNat 64 k)
    (hFirst : s.getReg .x8 = BitVec.ofNat 64 lf)
    (hL0 : s.getReg .x10 = (packNodeM leftNode).1)
    (hL1 : s.getReg .x11 = (packNodeM leftNode).2) :
    ∃ t, Steps keygenImage s 9 9 t ∧ t.pc = keygen_pc_xmss_tree ∧
      t.getReg .x1 = 0x10bc#64 ∧ t.getReg .x10 = BitVec.ofNat 64 k ∧
      t.getReg .x12 = BitVec.ofNat 64 (lf + 2 ^ k) ∧
      t.getReg .x20 = (packNodeM leftNode).1 ∧ t.getReg .x21 = (packNodeM leftNode).2 ∧
      RegsPreserved [.x1, .x10, .x11, .x12, .x20, .x21] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have ho : ∀ o ∈ rightBlock.res.st.obl, o.holds s := by simp [rightBlock.res]
  obtain ⟨hs, _, _⟩ :=
    pathRun_sound {} keygenImage keygen_pc_xmss_tree s 10 0x1098#64 SymState.init
      rightBlock.res rightBlock ho
  rw [← hpc, SymState.init_toState] at hs
  have hLf : BinOp.eval (.w .add) (s.getReg .x8) (BinOp.eval (.w .sll) 1#64 (s.getReg .x19)) =
      BitVec.ofNat 64 (lf + 2 ^ k) := by
    rw [hFirst, hChildHeight]
    exact rightFirst k lf hk hl
  exact ⟨rightBlock.res.toState s, hs, rfl, rfl, hChildHeight, hLf, hL0, hL1,
    Base.SymState.regsPreserved (st := rightBlock.res.st) rfl s _, fun _ => rfl⟩

end ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeChildren

import ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeChildren
import ShrincsGolfCandidate.F139_2846.Machine.SignTopFrame

namespace ShrincsGolfCandidate.F139_2846.Machine.SignTopChildren

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub

set_option maxRecDepth 8000

shrincs_block leftBlock := pathRun {} signImage sign_pc_xmss_tree 9 0x15d8#64 SymState.init
shrincs_block rightBlock := pathRun {} signImage sign_pc_xmss_tree 10 0x15f8#64 SymState.init

structure ChildArgs (s : MachineState) (p : Word) (k i first : Nat) (ret : Word) : Prop where
  pc : s.pc = sign_pc_xmss_tree
  sp : s.getReg .x2 = p
  height : s.getReg .x10 = BitVec.ofNat 64 k
  index : s.getReg .x11 = BitVec.ofNat 64 i
  leaf : s.getReg .x12 = BitVec.ofNat 64 first
  returnAddr : s.getReg .x1 = ret

private theorem smallSigned (w : BitVec 32) (hw : w.toNat < 2 ^ 31) :
    (w.signExtend 64).toNat = w.toNat := by
  have hm : w.msb = false := by
    rw [BitVec.msb_eq_decide]
    exact decide_eq_false_iff_not.mpr (by omega)
  simp only [BitVec.toNat_signExtend, BitVec.toNat_setWidth, hm, Bool.false_eq_true, if_false,
    Nat.add_zero]
  have := w.isLt
  omega

private theorem doubleWord (w : Word) (hw : w < 256#64) :
    BinOp.eval (.w .sll) w 1#64 = w + w := by
  change w.toNat < 256 at hw
  change ((w.truncate 32) <<< 1).signExtend 64 = w + w
  have h : ((w.truncate 32) <<< 1).toNat = w.toNat + w.toNat := by
    simp only [BitVec.toNat_shiftLeft, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      Nat.shiftLeft_eq]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [smallSigned _ (by rw [h]; omega), h, BitVec.toNat_add]
  omega

private theorem nextWord (w : Word) (hw : w < 511#64) :
    BinOp.eval (.w .add) w 1#64 = w + 1#64 := by
  change w.toNat < 511 at hw
  change (w.truncate 32 + 1#32).signExtend 64 = w + 1#64
  have h : (w.truncate 32 + 1#32).toNat = w.toNat + 1 := by
    simp only [BitVec.toNat_add, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [smallSigned _ (by rw [h]; omega), h, BitVec.toNat_add]
  change w.toNat + 1 = (w.toNat + 1) % 2 ^ 64
  omega

private theorem doubleIndex (i : Nat) (hi : i < 256) :
    BinOp.eval (.w .sll) (BitVec.ofNat 64 i) 1#64 = BitVec.ofNat 64 (2 * i) := by
  rw [doubleWord, bv_ofNat_add, Nat.two_mul]
  change i % 2 ^ 64 < 256
  omega

private theorem nextIndex (i : Nat) (hi : i < 511) :
    BinOp.eval (.w .add) (BitVec.ofNat 64 i) 1#64 = BitVec.ofNat 64 (i + 1) := by
  rw [nextWord, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  change i % 2 ^ 64 < 511
  omega

open private lowerHeight from ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeChildren in
/-- Push the left-child call for a nonzero-height top subtree. -/
theorem left (s : MachineState) (p : Word) (k i first : Nat)
    (hk : k < 8) (hi : i < 256) (hp : s.pc = 0x15d8#64)
    (hs : s.getReg .x2 = p) (hHeight : s.getReg .x10 = BitVec.ofNat 64 (k + 1))
    (hIndex : s.getReg .x8 = BitVec.ofNat 64 i) (hFirst : s.getReg .x9 = BitVec.ofNat 64 first) :
    ∃ t, Steps signImage s 8 8 t ∧ ChildArgs t p k (2 * i) first 0x15f8#64 ∧
      t.getReg .x18 = BitVec.ofNat 64 (k + 1) ∧ t.getReg .x19 = BitVec.ofNat 64 (2 * i) ∧
      t.getReg .x20 = BitVec.ofNat 64 k ∧
      RegsPreserved [.x1, .x10, .x11, .x12, .x18, .x19, .x20] s t ∧ t.mem = s.mem := by
  have ho : ∀ o ∈ leftBlock.res.st.obl, o.holds s := by simp [leftBlock.res]
  obtain ⟨hst, _, _⟩ := pathRun_sound {} signImage sign_pc_xmss_tree s 9 0x15d8#64
    SymState.init leftBlock.res leftBlock ho
  rw [← hp, SymState.init_toState] at hst
  have hk' : BinOp.eval (.w .add) (s.getReg .x10) (-1#64) = BitVec.ofNat 64 k := by
    rw [hHeight]
    exact lowerHeight k hk
  have hi' : BinOp.eval (.w .sll) (s.getReg .x8) 1#64 = BitVec.ofNat 64 (2 * i) := by
    rw [hIndex]
    exact doubleIndex i hi
  exact ⟨_, hst, ⟨rfl, hs, hk', hi', hFirst, rfl⟩, hHeight, hi', hk',
    SymState.regsPreserved (st := leftBlock.res.st) rfl s _, rfl⟩

open private rightFirst from ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeChildren in
/-- Preserve the left result and enter the right subtree with its first leaf advanced. -/
theorem right (s : MachineState) (p : Word) (k i first : Nat) (node : NodeM)
    (hk : k < 8) (hi : i < 256) (hf : first + 2 ^ k < 256) (hp : s.pc = 0x15f8#64)
    (hs : s.getReg .x2 = p) (hHeight : s.getReg .x20 = BitVec.ofNat 64 k)
    (hChild : s.getReg .x19 = BitVec.ofNat 64 (2 * i))
    (hFirst : s.getReg .x9 = BitVec.ofNat 64 first)
    (hl : s.getReg .x10 = (packNodeM node).1) (hh : s.getReg .x11 = (packNodeM node).2) :
    ∃ t, Steps signImage s 9 9 t ∧ ChildArgs t p k (2 * i + 1) (first + 2 ^ k) 0x161c#64 ∧
      t.getReg .x21 = (packNodeM node).1 ∧ t.getReg .x22 = (packNodeM node).2 ∧
      RegsPreserved [.x1, .x10, .x11, .x12, .x21, .x22] s t ∧ t.mem = s.mem := by
  have ho : ∀ o ∈ rightBlock.res.st.obl, o.holds s := by simp [rightBlock.res]
  obtain ⟨hst, _, _⟩ := pathRun_sound {} signImage sign_pc_xmss_tree s 10 0x15f8#64
    SymState.init rightBlock.res rightBlock ho
  rw [← hp, SymState.init_toState] at hst
  have hf' : BinOp.eval (.w .add) (s.getReg .x9) (BinOp.eval (.w .sll) 1#64 (s.getReg .x20)) =
      BitVec.ofNat 64 (first + 2 ^ k) := by
    rw [hFirst, hHeight]
    exact rightFirst k first hk hf
  have hc : BinOp.eval (.w .add) (s.getReg .x19) 1#64 = BitVec.ofNat 64 (2 * i + 1) := by
    rw [hChild]
    exact nextIndex (2 * i) (by omega)
  exact ⟨_, hst, ⟨rfl, hs, hHeight, hc, hf', rfl⟩, hl, hh,
    SymState.regsPreserved (st := rightBlock.res.st) rfl s _, rfl⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignTopChildren

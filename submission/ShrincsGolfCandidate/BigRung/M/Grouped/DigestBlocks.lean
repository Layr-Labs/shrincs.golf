import ShrincsGolfCandidate.BigRung.Image.GroupedImages
import ShrincsGolfCandidate.BigRung.M.Dig.DECODE
import ShrincsGolfCandidate.BigRung.M.Lib.Block

namespace ShrincsGolfCandidate.BigRung.M.Grouped.DigestBlocks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Image (verifyImage)
open Lib (block)

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

shrincs_block enter := pathRun {} verifyImage 0x1830 2 0x1078 SymState.init
shrincs_block accept := pathRun {} verifyImage 0x107c 2 0x1834 SymState.init
shrincs_block increment := pathRun {} verifyImage 0x1848 5 0x1838 SymState.init
shrincs_block store := pathRun {} verifyImage 0x1068 3 0x184c SymState.init
shrincs_block reject := pathRun {} verifyImage 0x110c 2 0x1854 SymState.init
shrincs_block hashArgs := pathRun {} verifyImage 0x1138 4 0x1068 SymState.init

def tag (n : Nat) : Word := BitVec.ofNat 64 (256*n+14)

theorem tag_next (n : Nat) : tag n + 256 = tag (n+1) := by
  unfold tag
  change BitVec.ofNat 64 (256*n+14) + BitVec.ofNat 64 256 = _
  rw [← BitVec.ofNat_add]
  congr 1

theorem tag_low (n : Nat) (hn : n < 2^55) :
    (tag n >>> 8) &&& 63 = BitVec.ofNat 64 (n%64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [tag, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  change (((256*n+14)%2^64)/256) &&& (2^6-1) = (n%64)%2^64
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem judge (s : MachineState) (pc : s.pc = 0x1078) :
    ∃ t, Steps verifyImage s 2 2 t ∧ t.pc = (if s.getReg .x10 ≠ 0 then 0x1838 else 0x1834) ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ a,t.getMem a=s.getMem a := by
  let u := enter.res.toState s
  have a : Steps verifyImage s 1 1 u := (block enter s pc (by simp [enter.res])).1
  have pu : u.pc = 0x1830 := rfl
  have f : fetch verifyImage u = some (.base (.BNE .x10 .x0 8)) := by unfold fetch; rw [pu]; rfl
  have b := Dig.DECODE.bne_steps f
  refine ⟨_,a.trans b,?_,rfl,fun _=>rfl⟩
  change (if s.getReg .x10 ≠ 0 then u.pc+signExtend13 8 else u.pc+4) = _
  rw [pu]
  split <;> rfl

theorem accepted (s : MachineState) (pc : s.pc = 0x1078) (ok : s.getReg .x10 = 0) :
    ∃ t, Steps verifyImage s 3 3 t ∧ t.pc=0x107c ∧ t.getReg .x2=s.getReg .x2 ∧
      ∀ a,t.getMem a=s.getMem a := by
  obtain ⟨u,a,pu,sp,mem⟩ := judge s pc
  rw [if_neg (not_not_intro ok)] at pu
  exact ⟨_,a.trans (block accept u pu (by simp [accept.res])).1,rfl,sp,mem⟩

private theorem inspect (s : MachineState) (pc : s.pc = 0x1078) (miss : s.getReg .x10 ≠ 0) :
    ∃ t, Steps verifyImage s 7 7 t ∧
      t.pc = (if ((s.getMem 256 + 256) >>> 8) &&& 63 = 0 then 0x1854 else 0x184c) ∧
      t.getReg .x6 = s.getMem 256 + 256 ∧ t.getReg .x2 = s.getReg .x2 ∧
      ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨v,a,pv,vsp,vm⟩ := judge s pc
  rw [if_pos miss] at pv
  let u := increment.res.toState v
  have b : Steps verifyImage v 4 4 u :=
    (block increment v pv (by simp [increment.res])).1
  have pu : u.pc = 0x1848 := rfl
  have f : fetch verifyImage u = some (.base (.BEQ .x7 .x0 12)) := by unfold fetch; rw [pu]; rfl
  have c := Rv.Steps.branch f
    (show classify (.base (.BEQ .x7 .x0 12)) = some (.branch .eq .x7 .x0 (signExtend13 12)) from rfl) rfl
  refine ⟨_, (a.trans b).trans c, ?_, congrArg (·+256) (vm 256), vsp, vm⟩
  change (if CmpOp.eq.eval (((v.getMem 256+256) >>> 8) &&& 63) 0 then u.pc+signExtend13 12 else u.pc+4) = _
  rw [pu,vm]
  simp [CmpOp.eval]
  split <;> rfl

theorem exhausted (s : MachineState) (pc : s.pc = 0x1078) (miss : s.getReg .x10 ≠ 0)
    (last : ((s.getMem 256+256) >>> 8) &&& 63 = 0) :
    ∃ t, Steps verifyImage s 8 8 t ∧ t.pc = 0x110c := by
  obtain ⟨u,a,pu,_⟩ := inspect s pc miss
  rw [if_pos last] at pu
  exact ⟨_,a.trans (block reject u pu (by simp [reject.res])).1,rfl⟩

theorem again (s : MachineState) (pc : s.pc = 0x1078) (miss : s.getReg .x10 ≠ 0)
    (next : ((s.getMem 256+256) >>> 8) &&& 63 ≠ 0) :
    ∃ t, Steps verifyImage s 9 9 t ∧ t.pc = 0x1068 ∧ t.getReg .x2 = s.getReg .x2 ∧
      ∀ a, t.getMem a = if a=256 then s.getMem 256+256 else s.getMem a := by
  obtain ⟨u,a,pu,ux,usp,um⟩ := inspect s pc miss
  rw [if_neg next] at pu
  refine ⟨_,a.trans (block store u pu (by simp [store.res])).1,rfl,usp,?_⟩
  intro x
  change (if x=256 then u.getReg .x6 else u.getMem x) = _
  rw [ux,um]

theorem hash_args (s : MachineState) (pc : s.pc=0x1068) :
    ∃ t, Steps verifyImage s 3 3 t ∧ t.pc=0x1138 ∧ t.getReg .x10=256 ∧
      t.getReg .x11=64 ∧ t.getReg .x31=0x1074 ∧ t.getReg .x2=s.getReg .x2 ∧
      ∀ a, t.getMem a=s.getMem a :=
  ⟨_,(block hashArgs s pc (by simp [hashArgs.res])).1,rfl,rfl,rfl,rfl,rfl,fun _=>rfl⟩

end ShrincsGolfCandidate.BigRung.M.Grouped.DigestBlocks
#print axioms ShrincsGolfCandidate.BigRung.M.Grouped.DigestBlocks.again

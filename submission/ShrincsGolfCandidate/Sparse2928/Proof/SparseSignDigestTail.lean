import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignDecodeReturn
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignDigestCommon
namespace ShrincsGolfCandidate.Sparse2928.SignDigestTail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon SignDigestCommon SignDecodeDivWord
set_option maxRecDepth 10000
set_option maxHeartbeats 700000
def counter (s : MachineState) (n : Nat) : Prop := (s.getMem ctrAddr).extractLsb' 0 32=BitVec.ofNat 32 n
def readWord (s : MachineState) := LoadKind.w.fromWord (s.getMem ctrAddr) 0
def entry (a:Word) := pin (pin SymState.init .x23 ctrAddr) .x10 a
shrincs_block yes := symRunAux {} (Images.signCode.drop 1601) 0x2904 2 (entry 1)
theorem yes_steps (s:MachineState) (pc:s.pc=0x2904) (atCtr:s.getReg .x23=ctrAddr)(tag:s.getReg .x10=1) : Steps Images.signImage s 2 2 (yes.res.toState s) :=
  block_steps yes (codeAt_drop Images.signImage 0x2904 1601 rfl (by decide)) trivial (pin_entry (pin_entry (init_entry s pc) atCtr) tag)
shrincs_block no := symRunAux {} (Images.signCode.drop 1601) 0x2904 2 (entry 0)
theorem no_steps (s:MachineState) (pc:s.pc=0x2904) (atCtr:s.getReg .x23=ctrAddr)(tag:s.getReg .x10=0) : Steps Images.signImage s 2 2 (no.res.toState s) :=
  block_steps no (codeAt_drop Images.signImage 0x2904 1601 rfl (by decide)) trivial (pin_entry (pin_entry (init_entry s pc) atCtr) tag)
shrincs_block bump := symRunAux {} (Images.signCode.drop 1603) 0x290c 4 (pin SymState.init .x23 ctrAddr)
theorem bump_steps (s:MachineState) (pc:s.pc=0x290c) (atCtr:s.getReg .x23=ctrAddr) : Steps Images.signImage s 4 4 (bump.res.toState s) :=
  block_steps bump (codeAt_drop Images.signImage 0x290c 1603 rfl (by decide)) trivial (pin_entry (init_entry s pc) atCtr)
shrincs_block test := symRunAux {} (Images.signCode.drop 1607) 0x291c 2 SymState.init
theorem test_steps (s:MachineState) (pc:s.pc=0x291c) : Steps Images.signImage s 2 2 (test.res.toState s) :=
  block_steps test (codeAt_drop Images.signImage 0x291c 1607 rfl (by decide)) trivial (init_entry s pc)

theorem read_eq (s : MachineState) (n : Nat) (h:counter s n) (cap:n<2^25) : readWord s=W n := by
  change ((s.getMem ctrAddr).extractLsb' 0 32).signExtend 64=_
  rw [h]
  have m:(BitVec.ofNat 32 n).msb=false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega :n<2^32)];omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false m,BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32≤64) (by omega : n<2^32)]

def inc (w : Word) := ((w.truncate 32)+1#32).signExtend 64
theorem inc_nat (n : Nat) (hn:n<2^25) : inc (W n)=W (n+1) := by
  have tr : (W n).truncate 32=BitVec.ofNat 32 n := by apply BitVec.eq_of_toNat_eq;simp [BitVec.truncate,BitVec.toNat_ofNat]
  unfold inc;rw [tr,show 1#32=BitVec.ofNat 32 1 by rfl,BitVec.ofNat_add_ofNat]
  have small : (BitVec.ofNat 32 (n+1)).msb=false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega :n+1<2^32)];omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false small,BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32≤64) (by omega : n+1<2^32)]

private theorem ifs (p q : Prop) [Decidable p] [Decidable q] (a b : Word) (h:p↔q) :
    (if p then a else b)=(if q then a else b) := by
  by_cases hp:p
  · simp only [if_pos hp,if_pos (h.mp hp)]
  · simp only [if_neg hp,if_neg (fun t=>hp (h.mpr t))]

theorem checked_pc (s : MachineState) (n : Nat) (h:s.getReg .x11=W n) (cap:n≤2^25) :
    (test.res.toState s).pc=(if n=2^25 then 0x2a7c else 0x2924) := by
  have ep : test.res.pc=E.ite .eq (.reg .x11) (.c 0x2000000) (.c 0x2a7c) (.c 0x2924) :=rfl
  simp only [Result.toState,SymState.toState_pc,ep,E.eval,CmpOp.eval];apply ifs
  rw [h];simp only [beq_iff_eq]
  constructor
  · intro e;have eq:=congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega :n<2^64)] at eq;exact eq
  · intro e;subst n;rfl

theorem bumped_pc (s : MachineState) (n : Nat) (h:s.getReg .x11=W n) (cap:n<2^25) :
    (bump.res.toState s).pc=(if n+1<2^25 then 0x2868 else 0x291c) := by
  have ep : bump.res.pc=E.ite .eq (.bin (.w .srl) (.bin (.w .add) (.reg .x11) (.c 1)) (.c 25)) (.c 0) (.c 0x2868) (.c 0x291c) := rfl
  simp only [Result.toState,SymState.toState_pc,ep,E.eval,CmpOp.eval];apply ifs
  change (BinOp.eval (.w .srl) (inc (s.getReg .x11)) 25 == 0)=true ↔ _
  rw [h,inc_nat n cap]
  have tr : (W (n+1)).truncate 32=BitVec.ofNat 32 (n+1) := by apply BitVec.eq_of_toNat_eq;simp [BitVec.toNat_ofNat]
  change ((((W (n+1)).truncate 32 >>> (25:Nat)).signExtend 64) == 0)=true ↔ _
  rw [tr,beq_iff_eq]
  by_cases l:n+1<2^25
  · have zero:(BitVec.ofNat 32 (n+1) >>> 25)=0 := by
      apply BitVec.eq_of_toNat_eq;simp only [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega :n+1<2^32),Nat.shiftRight_eq_div_pow];exact Nat.div_eq_of_lt l
    rw [zero];exact iff_of_true rfl l
  · have eq:n+1=2^25:=by omega
    rw [eq];decide

end ShrincsGolfCandidate.Sparse2928.SignDigestTail

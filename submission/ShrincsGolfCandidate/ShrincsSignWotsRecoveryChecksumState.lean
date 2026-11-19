import ShrincsGolfCandidate.ShrincsWotsChecksum
import ShrincsGolfCandidate.ShrincsSignWotsRecoveryMessageDigits

/-! The compiled checksum register before its three digits are stored. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsRecoveryChecksumState
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsWotsChecksum
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 200000

shrincs_block beforeDigits := pathRun {} ShrincsMachine.signImage 6924 1000 6848 ShrincsSignWotsRecoveryDecode.entry
shrincs_expr checksumExpr := beforeDigits.res.st.regs.get .x10

def byteWord (s : MachineState) (i : Nat) : Word :=
  (((if i < 8 then s.getMem 16776160#64 else s.getMem 16776152#64) >>> (8*(i%8))).setWidth 8).setWidth 64

def nibbleWord (s : MachineState) (i : Nat) : Word :=
  (byteWord s i &&& 15#64) + (byteWord s i >>> 4)

def accumulator (s : MachineState) : Nat → Word
  | 0 => 0
  | n+1 => step (accumulator s n) (nibbleWord s n)

private theorem narrow_sub (a b : Word) :
    (a-b).setWidth 32 = a.setWidth 32 - b.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hb := b.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
  norm_num at ha hb ⊢
  omega

private theorem first_neg (a b : Word) :
    -((a+b).setWidth 32) = ((-b)+(-a)).setWidth 32 := by
  have hn : (-(a+b)).setWidth 32 = -((a+b).setWidth 32) := by
    simpa using narrow_sub 0 (a+b)
  rw [← hn]
  have he : -(a+b) = -b + -a := by
    rw [BitVec.neg_add, BitVec.sub_eq_add_neg, BitVec.add_comm]
  rw [he]

theorem register_eq (s : MachineState) :
    (beforeDigits.res.toState s).getReg .x10 = accumulator s 16 := by
  change (beforeDigits.res.st.regs.get .x10).eval s = _
  rw [checksumExpr]
  norm_num [checksumExpr.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    LoadKind.fromWord, StoreKind.merge, alignToDword, byteOffset, extractByte,
    accumulator, nibbleWord, byteWord, ShrincsWotsChecksum.step, narrow_sub]
  simp only [← narrow_sub, first_neg]


theorem nibble_bound (s : MachineState) (i : Nat) : (nibbleWord s i).toNat ≤ 30 := by
  have hb : (byteWord s i).toNat < 256 := by
    simp only [byteWord, BitVec.toNat_setWidth]
    omega
  have hl : (byteWord s i).toNat &&& 15 ≤ 15 := Nat.and_le_right
  simp only [nibbleWord, BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ofNat,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  norm_num at hl ⊢
  omega

theorem accumulator_eq (s : MachineState) (n : Nat) :
    accumulator s n = machineChecksum (fun i => (nibbleWord s i).toNat) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [accumulator, machineChecksum, ih, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem register_nat (s : MachineState) :
    ((beforeDigits.res.toState s).getReg .x10).toNat =
      checksum (fun i => (nibbleWord s i).toNat) 16 := by
  rw [register_eq, accumulator_eq, machine_eq _ _ (by decide)
    (by intro i hi; exact nibble_bound s i), BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by have h := checksum_max (fun i => (nibbleWord s i).toNat); omega)

theorem register_bound (s : MachineState) :
    ((beforeDigits.res.toState s).getReg .x10).toNat ≤ 480 := by
  rw [register_nat]
  exact checksum_max _

end ShrincsGolfCandidate.ShrincsSignWotsRecoveryChecksumState
#print axioms ShrincsGolfCandidate.ShrincsSignWotsRecoveryChecksumState.register_eq

#print axioms ShrincsGolfCandidate.ShrincsSignWotsRecoveryChecksumState.register_bound

import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWireCounter
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWireStream
namespace ShrincsGolfCandidate.Sparse2928.SignWireCounter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
open SignWireState
open SignWireBit (W)
set_option maxRecDepth 18000
set_option maxHeartbeats 1000000

theorem limits (p : Fin 5) : 0<width p ∧ width p≤25 ∧ 23168≤atBit p ∧ atBit p+width p≤23422 := by revert p;decide +kernel
theorem field (w : Wire.Signature) (p : Fin 5) : counter w p = (w.extractLsb' (atBit p) (width p)).setWidth 32 := by
  fin_cases p
  · exact congrArg (BitVec.setWidth 32) (Wire.raw_forest w)
  · exact congrArg (BitVec.setWidth 32) (Wire.raw_ht0 w)
  · exact congrArg (BitVec.setWidth 32) (Wire.raw_ht1 w)
  · exact congrArg (BitVec.setWidth 32) (Wire.raw_ht2 w)
  · exact congrArg (BitVec.setWidth 32) (Wire.raw_ht3 w)

theorem actual_bit (s : MachineState) (w : Wire.Signature) (p : Fin 5) (i : Fin (width p))
    (v:s.getReg .x11=(counter w p).zeroExtend 64) :
    ((fromReg i.val).eval s).getLsbD 0=w.getLsbD (atBit p+i.val) := by
  have b:=limits p
  change (s.getReg .x11 >>> ((W i.val).toNat%64)).getLsbD 0=_
  rw [v,show (W i.val).toNat=i.val from Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  simp only [BitVec.getLsbD_ushiftRight,BitVec.zeroExtend,BitVec.getLsbD_setWidth,Nat.add_zero,
    show i.val<64 by omega,decide_true,Bool.true_and]
  rw [field]
  simp only [BitVec.getLsbD_setWidth,BitVec.getLsbD_extractLsb',i.isLt,show i.val<32 by omega,decide_true,Bool.true_and]

structure Kept (s t : MachineState) : Prop where
  regs : ∀ r,r∈preserved→t.getReg r=s.getReg r
  frame : ∀ a, outside a → t.getMem a=s.getMem a
theorem stepsFor (s : MachineState) (w : Wire.Signature) (p : Fin 5) (n : Nat) (bound:n≤width p)
    (cur:Cursor s p 0) (value:s.getReg .x11=(counter w p).zeroExtend 64) (initial:Stream s w 362 (atBit p)) :
    ∃ t,Steps Images.signImage s (n*17) (n*17) t ∧ Cursor t p n ∧ Stream t w 362 (atBit p+n) ∧ Kept s t := by
  induction n with
  | zero=>exact ⟨s,.refl s,cur,initial,fun _ _=>rfl,fun _ _=>rfl⟩
  | succ n ih =>
    obtain ⟨t,path,c,acc,fr⟩:=ih (by omega)
    let j:Fin (width p):=⟨n,by omega⟩
    obtain ⟨u,more,last,regs,mem⟩:=run t p j c
    have lim:=limits p
    have v:t.getReg .x11=(counter w p).zeroExtend 64:=(fr.regs _ (by decide)).trans value
    have put:=appendBit t.mem w 362 (atBit p+n) ((fromReg n).eval t) (by decide) (by omega) (by omega) (actual_bit t w p j v) acc
    refine ⟨u,(path.trans more).of_eq (Nat.succ_mul n 17).symm (Nat.succ_mul n 17).symm,last,?_,fun r hr=>(regs r hr).trans (fr.regs r hr),?_⟩
    · change Stored u.mem w _ _;rw [mem];exact put
    · intro a out;have nmem:=congrFun mem a
      have ne:a≠SignWireBit.addr (atBit p+n):=outside_ne out _ (by omega)
      apply nmem.trans
      unfold SignWireBit.ram
      rw [if_neg ne];exact fr.frame a out
end ShrincsGolfCandidate.Sparse2928.SignWireCounter
#print axioms ShrincsGolfCandidate.Sparse2928.SignWireCounter.stepsFor

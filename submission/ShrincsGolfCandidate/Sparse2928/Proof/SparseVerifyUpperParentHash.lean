import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperParent
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestPairs
namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperParent
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open VerifyUpperBlocks VerifyWotsDigitStep
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000

def half (v:Word) : Word :=
  BinOp.eval (.w .sra) (v+BinOp.eval (.w .srl) v 31) 1

private theorem half_num (n:Fin 1024):half (W n.val)=W (n.val/2) := by revert n;decide +kernel

theorem header (l j n:Nat) (hl:l<4) (hj:j<10) (hn:n<1024) (x y:BitVec 1) :
    (iter l j+(W n <<< (16:Nat)))+((topBit64 y <<< 41) ||| (topBit64 x <<< 40)) =
      Frames.header (Frames.base 0 2 l n j 0) (topBit64 x ||| (topBit64 y <<< 1)) := by
  rw [VerifyForestPairs.mask_shift]
  let m:=topBit64 x ||| (topBit64 y <<< 1)
  have small:m.toNat<4:=by revert x y;decide +kernel
  apply BitVec.eq_of_toNat_eq
  rw [Frames.header,BitVec.toNat_append,←Nat.shiftLeft_add_eq_or_of_lt (Frames.base 0 2 l n j 0).isLt]
  change ((iter l j+(W n <<< (16:Nat)))+(m <<< 40)).toNat=_
  simp only [iter,W,Frames.base,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,
    BitVec.extractLsb'_toNat,Nat.shiftRight_zero,Nat.shiftLeft_eq,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
  dsimp [m] at small ⊢
  omega

structure HashInput (s:MachineState) (l j ix:Nat) (tree:Word) (left right:Node129) : Prop where
  pc:s.pc=0x1f28
  stack:s.getReg .x2=sp
  lowHeader:s.getReg .x14=iter l j
  index:s.getReg .x18=W ix
  address:s.getReg .x9=tree
  lo:s.getReg .x5=left.1
  hi:s.getReg .x6=left.2.1
  bit:s.getReg .x17=topBit64 left.2.2
  lo2:s.getReg .x11=right.1
  hi2:s.getReg .x10=right.2.1
  bit2:s.getReg .x12=topBit64 right.2.2

theorem packet (s:MachineState) (l j:Nat) (ix:Fin 1024) (tree:Word) (left right:Node129)
    (hl:l<4) (hj:j<10) (h:HashInput s l j ix.val tree left right) :
    let t:=issue.res.toState s
    Steps Images.verifyImage s 21 21 t ∧ fetch Images.verifyImage t=some (.base .ECALL) ∧
    t.getReg .x5=0 ∧ t.getReg .x12=0xffe838 ∧ t.getReg .x18=W (ix.val/2) ∧
    hashArgumentsValid t=true ∧ hashInput t=Frames.pairRequest 2 l (ix.val/2) j tree left right := by
  intro t
  have srcR:t.getReg .x10=0xffe858:=rfl
  have lenR:t.getReg .x11=64:=rfl
  have dstR:t.getReg .x12=0xffe838:=rfl
  have hx:t.getReg .x18=half (s.getReg .x18):=rfl
  have idx:=hx.trans ((congrArg half h.index).trans (half_num ix))
  refine ⟨path_steps issue trivial (pin_entry (init_entry s h.pc) h.stack),path_ecall issue trivial rfl,rfl,dstR,idx,?_,?_⟩
  · unfold hashArgumentsValid;rw [srcR,lenR,dstR];decide
  · rw [hashInput_words t 0xffe858 0 srcR lenR (by decide) (by decide)]
    unfold Frames.pairRequest
    apply qBlock1_congr
    · change (s.getReg .x14+(half (s.getReg .x18) <<< (16:Nat)))+
        ((s.getReg .x12 <<< (41:Nat)) ||| (s.getReg .x17 <<< (40:Nat)))=_
      rw [h.lowHeader,h.index,half_num,h.bit2,h.bit]
      exact header l j (ix.val/2) hl hj (by have:=ix.isLt;omega) _ _
    · exact h.address
    · exact h.lo
    · exact h.hi
    · exact h.lo2
    · exact h.hi2
    · rfl
    · rfl

end ShrincsGolfCandidate.Sparse2928.VerifyUpperParent
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyUpperParent.packet

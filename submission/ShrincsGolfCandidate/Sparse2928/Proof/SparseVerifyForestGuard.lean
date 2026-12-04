import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestLeaves
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestPairs

namespace ShrincsGolfCandidate.Sparse2928.VerifyForestLeaves
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks
set_option maxRecDepth 20000
set_option maxHeartbeats 600000
set_option exponentiation.threshold 1200

structure Guard (s : MachineState) (layer ix : Nat) (addr : Word) (tip : Node129) (child : Option Node129) : Prop where
  machine : Start s child.isSome
  base : s.getReg .x29+s.getReg .x18+1024=VerifyForestPairs.raw 4 layer ix 0
  address : s.getReg .x1=addr
  lo : s.getReg .x10=tip.1
  hi : s.getReg .x11=tip.2.1
  bit : s.getReg .x12=topBit64 tip.2.2
  earlier : ∀ c,child=some c → s.getMem result=c.1 ∧ s.getMem (result+8)=c.2.1 ∧ s.getMem (result+16)=topBit64 c.2.2

def guardQuery (l ix : Nat) (addr : Word) (tip : Node129) : Option Node129 → Query
  | none => Frames.stepRequest 4 l ix 0 0 addr tip
  | some c => Frames.pairRequest 4 l ix 0 addr tip c

private theorem tag (s : MachineState) (layer ix : Nat) (tip y : Node129)
    (h : s.getReg .x29+s.getReg .x18+1024=VerifyForestPairs.raw 4 layer ix 0) (lc : layer<11) (ic : ix<64) :
    (s.getReg .x29+s.getReg .x18+((topBit64 tip.2.2 ||| (topBit64 y.2.2 <<< 1)) <<< 40))+1024 =
    Frames.header (Frames.base 0 4 layer ix 0 0) (topBit64 tip.2.2 ||| (topBit64 y.2.2 <<< 1)) := by
  change ((s.getReg .x29+s.getReg .x18)+((topBit64 tip.2.2 ||| (topBit64 y.2.2 <<< 1)) <<< 40))+(1024:Word)=_
  rw [add_right_comm (s.getReg .x29+s.getReg .x18) _ (1024:Word),h,←VerifyForestPairs.mask_shift]
  exact VerifyForestPairs.header_ok _ _ _ _ (by decide) lc ic (by decide) _ _

theorem inputs (s : MachineState) (l ix : Nat) (addr : Word) (tip : Node129) (child : Option Node129)
    (h : Guard s l ix addr tip child) (lc : l<11) (ic : ix<64) :
    hashInput (ready child.isSome s)=guardQuery l ix addr tip child := by
  obtain ⟨_,_,_,_,_,srcReg,sz,_⟩:=toHash s _ h.machine
  rw [hashInput_words _ src 0 srcReg sz (by decide) (by decide)]
  cases child with
  | none =>
    apply qBlock1_congr
    · change ((s.getReg .x29+s.getReg .x18)+(((s.getReg .x12 <<< (0:Nat)) ||| (0:Word)) <<< 40))+1024=_
      simp only [BitVec.shiftLeft_zero]
      rw [h.bit]
      have H:=tag s l ix tip (0,0,0) h.base lc ic
      simpa [topBit64] using H
    · exact h.address
    · exact h.lo
    · exact h.hi
    · rfl
    · rfl
    · rfl
    · rfl
  | some y =>
    obtain ⟨lo,hi,bit⟩:=h.earlier y rfl
    apply qBlock1_congr
    · change ((s.getReg .x29+s.getReg .x18)+(((s.getMem (result + 16) <<< (1:Nat)) ||| ((s.getReg .x12 <<< 0) ||| 0)) <<< 40))+1024=_
      rw [h.bit,bit]
      have join (a b : BitVec 1) :
          ((topBit64 b <<< (1:Nat)) ||| ((topBit64 a <<< (0:Nat)) ||| (0:Word))) = topBit64 a ||| (topBit64 b <<< (1:Nat)) := by revert a b;decide +kernel
      rw [join]
      exact tag s l ix tip y h.base lc ic
    · exact h.address
    · exact h.lo
    · exact h.hi
    · exact lo
    · exact hi
    · rfl
    · rfl

theorem query (answer : Tape) (n : Nat) (s : MachineState) (l ix : Nat) (addr : Word) (tip : Node129)
    (child : Option Node129) (h : Guard s l ix addr tip child) (lc : l<11) (ic : ix<64) :
    let q:=guardQuery l ix addr tip child
    let t:=writeHash (ready child.isSome s) (answer n q)
    ∃ k, Trace Images.verifyImage answer n s (k+1) (k+130) 1 1 t ∧ k≤75 ∧ t.pc=0x1974 := by
  intro q t
  obtain ⟨k,p,b,ec,sel,sr,sz,dr⟩:=toHash s _ h.machine
  have valid : hashArgumentsValid (ready child.isSome s)=true := by unfold hashArgumentsValid;rw [sr,sz,dr];decide
  have queryEq:=inputs s l ix addr tip child h lc ic
  have one : Trace Images.verifyImage answer n (ready child.isSome s) 1 (ORACLE_QUERY_RISCV_CYCLES*1) 1 1 t :=
    by
      cases child <;> exact Trace.oneHash ec sel valid queryEq (show 0<6 by decide)
  exact ⟨k,by simpa only [Nat.add_comm 1 k, ORACLE_QUERY_RISCV_CYCLES, Nat.mul_one] using Trace.ordinary p one,b,by cases child <;> rfl⟩

end ShrincsGolfCandidate.Sparse2928.VerifyForestLeaves
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyForestLeaves.query

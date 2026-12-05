import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestGuard
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignLeafGather
namespace ShrincsGolfCandidate.Sparse2928.SignLeafCommit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
set_option maxRecDepth 16000
set_option maxHeartbeats 600000
set_option exponentiation.threshold 1024
abbrev sp := SignLeafGather.sp
abbrev src := SignLeafGather.src
abbrev dst : Nat := 0xffdc98
def init := pin (pin SymState.init .x2 sp) .x22 0xffdc98
shrincs_block send := pathRun {} Images.signImage 0 16 0x1c40 init

def mask (tip : Node129) : Option Node129 → Word
  | none=>topBit64 tip.2.2
  | some c=>topBit64 tip.2.2 ||| (topBit64 c.2.2 <<< (1:Nat))
def childLo : Option Node129 → Word | none=>0 | some c=>c.1
def childHi : Option Node129 → Word | none=>0 | some c=>c.2.1

structure Input (s : MachineState) (l i : Nat) (addr : Word) (tip : Node129) (child : Option Node129) : Prop where
  pc : s.pc=0x1c40
  stack : s.getReg .x2=sp
  buf : s.getReg .x22=0xffdc98
  raw : s.getMem 0xffaa60 + s.getReg .x26=VerifyForestPairs.raw 4 l i 0
  address : s.getReg .x9=addr
  bits : s.getReg .x13=mask tip child
  low : s.getMem 0xffdcc8=tip.1
  high : s.getMem 0xffdcd0=tip.2.1
  childLow : s.getMem 0xffdcd8=childLo child
  childHigh : s.getMem 0xffdce0=childHi child
  zero6 : s.getMem 0xffdce8=0
  zero7 : s.getMem 0xffdcf0=0

def held (r:Reg) := !([Reg.x5,.x10,.x11,.x12,.x13,.x26].contains r)
def keeps (ad : Word) := (ad.toNat < src ∨ src+16≤ad.toNat) ∧ (ad.toNat < dst ∨ dst+32≤ad.toNat)
structure Out (s t : MachineState) (a : BitVec 256) : Prop where
  pc : t.pc=0x1c7c
  lo : t.getMem 0xffdc98=a.extractLsb' 0 64
  hi : t.getMem 0xffdca0=a.extractLsb' 64 64
  next : t.getMem 0xffdca8=a.extractLsb' 128 64
  regs (r) : held r=true → t.getReg r=s.getReg r
  mem (ad) : keeps ad → t.getMem ad=s.getMem ad

theorem issue (ans:Tape) (n : Nat) (l : Fin 11) (i : Fin 16) (addr : Word)
    (tip : Node129) (child : Option Node129) (s : MachineState) (h : Input s l i addr tip child) :
    let query:=VerifyForestLeaves.guardQuery l i addr tip child
    ∃ t,Trace Images.signImage ans n s 15 144 1 1 t ∧ Out s t (ans n query) := by
  intro query
  let v:=send.res.toState s
  have path:=path_steps send (s:=s) trivial (pin_entry (pin_entry (init_entry s h.pc) h.stack) h.buf)
  have sr:v.getReg .x10=BitVec.ofNat 64 src:=rfl
  have ln:v.getReg .x11=64:=rfl
  have de:v.getReg .x12=BitVec.ofNat 64 dst:=rfl
  have small : i.val<64 := by have :=i.isLt;omega
  have tag (y:BitVec 1) : VerifyForestPairs.raw 4 l i 0+((topBit64 tip.2.2 ||| (topBit64 y <<< (1:Nat))) <<< (40:Nat)) =
     Frames.header (Frames.base 0 4 l i 0 0) (topBit64 tip.2.2 ||| (topBit64 y <<< (1:Nat))) :=by
    rw [←VerifyForestPairs.mask_shift];exact VerifyForestPairs.header_ok 4 _ _ 0 (by decide) l.isLt small (by decide) _ _
  have pkt : hashInput v=query :=by
    rw [hashInput_words v src 0 sr ln (by decide) (by decide)]
    cases child with
    | none =>
      apply qBlock1_congr
      · change s.getMem 0xffaa60+s.getReg .x26+(s.getReg .x13 <<< (40:Nat))=_
        rw [h.raw,h.bits];simpa [mask,topBit64] using tag 0
      · exact h.address
      · exact h.low
      · exact h.high
      · exact h.childLow
      · exact h.childHigh
      · exact h.zero6
      · exact h.zero7
    | some c=>
      apply qBlock1_congr
      · change s.getMem 0xffaa60+s.getReg .x26+(s.getReg .x13 <<< (40:Nat))=_
        rw [h.raw,h.bits];exact tag c.2.2
      · exact h.address
      · exact h.low
      · exact h.high
      · exact h.childLow
      · exact h.childHigh
      · exact h.zero6
      · exact h.zero7
  have valid : hashArgumentsValid v=true :=by unfold hashArgumentsValid;rw [sr,ln,de];decide
  have sha := Trace.oneHash (answer:=ans) (i:=n) (s:=v) (path_ecall send trivial rfl) (show v.getReg .x5=0 by rfl) valid pkt
    (show query.1<6 from by cases child <;> exact (show 0<6 by decide))
  have qb : query.blocks=1 := by cases child <;> rfl
  rw [qb] at sha
  let t:=writeHash v (ans n query)
  have it:=writeHash_words v (ans n query) (BitVec.ofNat 64 dst) de
  refine ⟨t,Trace.ordinary path sha,?_,?_,?_,?_,?_,?_⟩
  · rfl
  · change (writeHash v _).getMem _=_;rw [it];rfl
  · change (writeHash v _).getMem _=_;rw [it];rfl
  · change (writeHash v _).getMem _=_;rw [it];rfl
  · intro r hr;cases r <;> first | cases (show false=true from hr) | exact h.stack.symm | exact h.buf.symm | rfl
  · intro ad ha
    have hd : ad.toNat<dst ∨ dst+24<ad.toNat := by have :=ha.2;omega
    exact (writeHash_frame_outside v _ ad (BitVec.ofNat 64 dst) de (by decide) hd).trans (result_frame_outside_constants send.res s src (src+16) ad ha.1 (by decide +kernel))
end ShrincsGolfCandidate.Sparse2928.SignLeafCommit
#print axioms ShrincsGolfCandidate.Sparse2928.SignLeafCommit.issue

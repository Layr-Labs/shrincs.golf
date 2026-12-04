import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestBlocks
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestChain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks
set_option maxHeartbeats 600000
set_option maxRecDepth 18000

def base (s i j k : Nat) : Word := BitVec.ofNat 64 (768+4096*s+65536*i+2^28*j+2^33*k)

theorem advance (s i j k : Nat) : base s i j k+0x200000000=base s i j (k+1) := by
  unfold base
  change BitVec.ofNat 64 _+BitVec.ofNat 64 8589934592=_
  rw [←BitVec.ofNat_add]
  apply congrArg (BitVec.ofNat 64)
  rw [Nat.mul_add,Nat.mul_one,Nat.add_assoc,show 2^33=8589934592 by decide]

theorem tagged (s i j k : Nat) (hs : s<11) (hi : i<16) (hj : j<5) (hk : k<12) (b : BitVec 1) :
    base s i j k+(topBit64 b <<< 40)=Frames.header (Frames.base 0 3 s i j k) (topBit64 b) := by
  apply BitVec.eq_of_toNat_eq
  rw [Frames.header,BitVec.toNat_append,←Nat.shiftLeft_add_eq_or_of_lt (Frames.base 0 3 s i j k).isLt]
  simp only [base,topBit64,Frames.base,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,
    BitVec.extractLsb'_toNat,Nat.shiftRight_zero,Nat.shiftLeft_eq]
  have bit:=b.isLt;change b.toNat<2 at bit;omega

structure State (b : Bank) (s : MachineState) (layer i j k count : Nat) (addr : Word) (x : Node129) : Prop where
  stack : s.getReg .x2=sp
  stride : s.getReg .x17=0x200000000
  headerWord : s.getReg (header b)=base layer i j k
  countWord : s.getReg (counter b)=BitVec.ofNat 64 count
  lowerWord : s.getReg (lower b)=x.1
  upperWord : s.getReg (upper b)=x.2.1
  topWord : s.getReg (top b)=topBit64 x.2.2
  address : s.getMem 0xffe850=addr
  zero4 : s.getMem 0xffe868=0
  zero5 : s.getMem 0xffe870=0
  zero6 : s.getMem 0xffe878=0
  zero7 : s.getMem 0xffe880=0

theorem image_query (b : Bank) (s : MachineState) (l i j k n : Nat) (addr : Word) (x : Node129)
    (hs : State b s l i j k n addr x) (hl : l<11) (hi : i<16) (hj : j<5) (hk : k<12) :
    let t:=(prepare b).toState s
    hashArgumentsValid t=true ∧ hashInput t=Frames.stepRequest 3 l i j k addr x := by
  intro t
  have srcReg : t.getReg .x10=BitVec.ofNat 64 src := by cases b <;> rfl
  have sz : t.getReg .x11=64 := by cases b <;> rfl
  have dstReg : t.getReg .x12=BitVec.ofNat 64 dst := by cases b <;> rfl
  have head : t.getMem 0xffe848 = s.getReg (header b)+(s.getReg (top b) <<< 40) := by cases b <;> rfl
  have lo : t.getMem 0xffe858=s.getReg (lower b) := by cases b <;> rfl
  have up : t.getMem 0xffe860=s.getReg (upper b) := by cases b <;> rfl
  constructor
  · unfold hashArgumentsValid;rw [srcReg,sz,dstReg];decide
  · rw [hashInput_words t src 0 srcReg sz (by decide) (by decide)]
    unfold Frames.stepRequest
    apply qBlock1_congr
    · change t.getMem 0xffe848=_
      rw [head,hs.headerWord,hs.topWord];apply tagged <;> assumption
    · cases b <;> exact hs.address
    · exact lo.trans hs.lowerWord
    · exact up.trans hs.upperWord
    · cases b <;> exact hs.zero4
    · cases b <;> exact hs.zero5
    · cases b <;> exact hs.zero6
    · cases b <;> exact hs.zero7

def keeps (b : Bank) (r : Reg) : Bool :=
  match b with
  | .edge => !([Reg.x5,.x6,.x10,.x11,.x12,.x14].contains r)
  | .own => !([Reg.x5,.x6,.x10,.x11,.x12,.x14,.x29,.x30,.x31].contains r)
  | .sibling => !([Reg.x5,.x6,.x10,.x11,.x12,.x14].contains r)

structure Frame (b : Bank) (s t : MachineState) : Prop where
  regs : ∀ r,keeps b r=true → t.getReg r=s.getReg r
  mem : ∀ a : Word,(a.toNat<dst ∨ dst+32≤a.toNat) → (a.toNat<src ∨ src+32≤a.toNat) → t.getMem a=s.getMem a

theorem Frame.trans {b s t u} (f : Frame b s t) (g : Frame b t u) : Frame b s u :=
  ⟨fun r hr=>(g.regs r hr).trans (f.regs r hr),fun a h₁ h₂=>(g.mem a h₁ h₂).trans (f.mem a h₁ h₂)⟩

private theorem lowbit (a : BitVec 256) : a.extractLsb' 128 64 &&& 1=topBit64 (a.extractLsb' 128 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and,BitVec.extractLsb'_toNat,topBit64,BitVec.toNat_ofNat]
  simp [Nat.and_one_is_mod,Nat.mod_mod_of_dvd]
  omega

theorem round_frame (b : Bank) (s : MachineState) (a : BitVec 256) (stack : s.getReg .x2=sp) :
    Frame b s (stateAfter b s a) := by
  constructor
  · intro r hr
    cases b <;> cases r <;> first | cases (show false=true from hr) | exact stack.symm | rfl
  · intro x hd hs
    have m : (stateAfter b s a).getMem x=(writeHash ((prepare b).toState s) a).getMem x := by cases b <;> rfl
    rw [m,writeHash_frame_outside _ _ _ (BitVec.ofNat 64 dst) (by cases b <;> rfl) (by decide)]
    · exact frame_prepare b s x hs
    · change x.toNat<dst ∨ dst+24<x.toNat;omega

theorem outputs (b : Bank) (s : MachineState) (a : BitVec 256) :
    let t:=stateAfter b s a
    t.getReg (lower b)=a.extractLsb' 0 64 ∧ t.getReg (upper b)=a.extractLsb' 64 64 ∧
      t.getReg (top b)=topBit64 (a.extractLsb' 128 1) := by
  let mid:=writeHash ((prepare b).toState s) a
  have dr : ((prepare b).toState s).getReg .x12=BitVec.ofNat 64 dst := by cases b <;> rfl
  have lo : mid.getMem 0xffe828=a.extractLsb' 0 64 := by rw [writeHash_words _ a _ dr];rfl
  have hi : mid.getMem 0xffe830=a.extractLsb' 64 64 := by rw [writeHash_words _ a _ dr];rfl
  have bit : mid.getMem 0xffe838=a.extractLsb' 128 64 := by rw [writeHash_words _ a _ dr];rfl
  have L : (stateAfter b s a).getReg (lower b)=mid.getMem 0xffe828 := by cases b <;> rfl
  have H : (stateAfter b s a).getReg (upper b)=mid.getMem 0xffe830 := by cases b <;> rfl
  have T : (stateAfter b s a).getReg (top b)=mid.getMem 0xffe838 &&& 1 := by cases b <;> rfl
  exact ⟨L.trans lo,H.trans hi,T.trans (by rw [bit,lowbit])⟩

end ShrincsGolfCandidate.Sparse2928.VerifyForestChain

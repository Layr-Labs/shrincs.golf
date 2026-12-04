import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperBlocks
namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperChain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyUpperBlocks
set_option maxHeartbeats 600000
set_option maxRecDepth 18000

def base (s i j k : Nat) : Word := BitVec.ofNat 64 (4096*s+65536*i+2^28*j+2^33*k)

theorem advance (s i j k : Nat) : base s i j k+0x200000000=base s i j (k+1) := by
  unfold base
  change BitVec.ofNat 64 _+BitVec.ofNat 64 8589934592=_
  rw [←BitVec.ofNat_add]
  apply congrArg (BitVec.ofNat 64)
  rw [Nat.mul_add,Nat.mul_one,Nat.add_assoc,show 2^33=8589934592 by decide]

theorem tagged (s i j k : Nat) (hs : s<4) (hi : i<1024) (hj : j<22) (hk : k<71) (b : BitVec 1) :
    base s i j k+(topBit64 b <<< 40)=Frames.header (Frames.base 0 0 s i j k) (topBit64 b) := by
  apply BitVec.eq_of_toNat_eq
  rw [Frames.header,BitVec.toNat_append,←Nat.shiftLeft_add_eq_or_of_lt (Frames.base 0 0 s i j k).isLt]
  simp only [base,topBit64,Frames.base,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,
    BitVec.extractLsb'_toNat,Nat.shiftRight_zero,Nat.shiftLeft_eq]
  have bit:=b.isLt;change b.toNat<2 at bit;omega

structure State (s : MachineState) (layer i j k count : Nat) (addr : Word) (x : Node129) : Prop where
  stack : s.getReg .x2=sp
  stride : s.getReg .x6=0x200000000
  headerWord : s.getReg .x29=base layer i j k
  countWord : s.getReg .x28=BitVec.ofNat 64 count
  lowerWord : s.getReg .x10=x.1
  upperWord : s.getReg .x11=x.2.1
  topWord : s.getReg .x12=topBit64 x.2.2
  address : s.getMem 0xffe860=addr
  zero4 : s.getMem 0xffe878=0
  zero5 : s.getMem 0xffe880=0
  zero6 : s.getMem 0xffe888=0
  zero7 : s.getMem 0xffe890=0

theorem image_query (s : MachineState) (l i j k n : Nat) (addr : Word) (x : Node129)
    (hs : State s l i j k n addr x) (hl : l<4) (hi : i<1024) (hj : j<22) (hk : k<71) :
    let t:=prepare.res.toState s
    hashArgumentsValid t=true ∧ hashInput t=Frames.stepRequest 0 l i j k addr x := by
  intro t
  have srcReg : t.getReg .x10=BitVec.ofNat 64 src := by rfl
  have sz : t.getReg .x11=64 := by rfl
  have dstReg : t.getReg .x12=BitVec.ofNat 64 dst := by rfl
  have head : t.getMem 0xffe858 = s.getReg .x29+(s.getReg .x12 <<< 40) := by rfl
  have lo : t.getMem 0xffe868=s.getReg .x10 := by rfl
  have up : t.getMem 0xffe870=s.getReg .x11 := by rfl
  constructor
  · unfold hashArgumentsValid;rw [srcReg,sz,dstReg];decide
  · rw [hashInput_words t src 0 srcReg sz (by decide) (by decide)]
    unfold Frames.stepRequest
    apply qBlock1_congr
    · change t.getMem 0xffe858=_
      rw [head,hs.headerWord,hs.topWord];apply tagged <;> assumption
    · exact hs.address
    · exact lo.trans hs.lowerWord
    · exact up.trans hs.upperWord
    · exact hs.zero4
    · exact hs.zero5
    · exact hs.zero6
    · exact hs.zero7

def keeps (r:Reg) : Bool := r∉[Reg.x5,.x10,.x11,.x12,.x28,.x29]
structure Frame (s t : MachineState) : Prop where
  regs : ∀ r,keeps r=true → t.getReg r=s.getReg r
  mem : ∀ a : Word,(a.toNat<dst ∨ dst+32≤a.toNat) → (a.toNat<src ∨ src+32≤a.toNat) → t.getMem a=s.getMem a

theorem Frame.trans {s t u} (f : Frame s t) (g : Frame t u) : Frame s u :=
  ⟨fun r hr=>(g.regs r hr).trans (f.regs r hr),fun a h₁ h₂=>(g.mem a h₁ h₂).trans (f.mem a h₁ h₂)⟩

private theorem lowbit (a : BitVec 256) : a.extractLsb' 128 64 &&& 1=topBit64 (a.extractLsb' 128 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and,BitVec.extractLsb'_toNat,topBit64,BitVec.toNat_ofNat]
  simp [Nat.and_one_is_mod,Nat.mod_mod_of_dvd]
  omega

theorem round_frame (s : MachineState) (a : BitVec 256) (stack : s.getReg .x2=sp) :
    Frame s (stateAfter s a) := by
  constructor
  · intro r hr
    cases r <;> first | cases (show false=true from hr) | exact stack.symm | rfl
  · intro x hd hs
    have m : (stateAfter s a).getMem x=(writeHash (prepare.res.toState s) a).getMem x := by rfl
    rw [m,writeHash_frame_outside _ _ _ (BitVec.ofNat 64 dst) (by rfl) (by decide)]
    · exact frame_prepare s x hs
    · change x.toNat<dst ∨ dst+24<x.toNat;omega

theorem outputs (s : MachineState) (a : BitVec 256) :
    let t:=stateAfter s a
    t.getReg .x10=a.extractLsb' 0 64 ∧ t.getReg .x11=a.extractLsb' 64 64 ∧
      t.getReg .x12=topBit64 (a.extractLsb' 128 1) := by
  let mid:=writeHash (prepare.res.toState s) a
  have dr : (prepare.res.toState s).getReg .x12=BitVec.ofNat 64 dst := by rfl
  have lo : mid.getMem 0xffe838=a.extractLsb' 0 64 := by rw [writeHash_words _ a _ dr];rfl
  have hi : mid.getMem 0xffe840=a.extractLsb' 64 64 := by rw [writeHash_words _ a _ dr];rfl
  have bit : mid.getMem 0xffe848=a.extractLsb' 128 64 := by rw [writeHash_words _ a _ dr];rfl
  have L : (stateAfter s a).getReg .x10=mid.getMem 0xffe838 := by rfl
  have H : (stateAfter s a).getReg .x11=mid.getMem 0xffe840 := by rfl
  have T : (stateAfter s a).getReg .x12=mid.getMem 0xffe848 &&& 1 := by rfl
  exact ⟨L.trans lo,H.trans hi,T.trans (by rw [bit,lowbit])⟩

end ShrincsGolfCandidate.Sparse2928.VerifyUpperChain

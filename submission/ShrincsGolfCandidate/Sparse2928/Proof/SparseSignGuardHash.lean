import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestChain
namespace ShrincsGolfCandidate.Sparse2928.SignGuardClimb
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
set_option exponentiation.threshold 1024
set_option maxHeartbeats 750000
set_option maxRecDepth 15000

abbrev sp : Word := 0xffa9c0
abbrev src : Nat := 0xffdcb8
abbrev dst : Nat := 0xffaae8
def pinned := pin (pin SymState.init .x2 sp) .x22 0xffdc98
def reads := pin (pin SymState.init .x2 sp) .x24 0x200000000
shrincs_block send := pathRun {} Images.signImage 0 12 0x1de0 pinned
shrincs_block resume := symRunAux {} (Images.signCode.drop 900) 0x1e10 8 reads

structure Values (s : MachineState) (l leaf d step : Nat) (addr : Word) (x : Node129) : Prop where
  stack : s.getReg .x2=sp
  buf : s.getReg .x22=0xffdc98
  one : s.getReg .x24=0x200000000
  header : s.getReg .x23=VerifyForestChain.base l leaf d step
  low : s.getReg .x10=x.1
  high : s.getReg .x11=x.2.1
  top : s.getReg .x12=topBit64 x.2.2
  address : s.getMem 0xffdcc0=addr
  z4 : s.getMem 0xffdcd8=0
  z5 : s.getMem 0xffdce0=0
  z6 : s.getMem 0xffdce8=0
  z7 : s.getMem 0xffdcf0=0

def post (s : MachineState) (y : BitVec 256) := resume.res.toState (writeHash (send.res.toState s) y)
def keep (r : Reg) := !([Reg.x5,.x10,.x11,.x12,.x30,.x26,.x23].contains r)
def outside (a : Word) := (a.toNat<src ∨ src+32≤a.toNat) ∧ (a.toNat<dst ∨ dst+32≤a.toNat)
structure Frame (s t : MachineState) : Prop where
  regs (r : Reg) : keep r=true → t.getReg r=s.getReg r
  mem (a : Word) : outside a → t.getMem a=s.getMem a

theorem post_frame (s : MachineState) (y : BitVec 256) (stack : s.getReg .x2=sp)
    (buf : s.getReg .x22=0xffdc98) (one : s.getReg .x24=0x200000000) : Frame s (post s y) := by
  constructor
  · intro r hr;cases r <;> first | cases (show false=true from hr) | exact stack.symm | exact buf.symm | exact one.symm | rfl
  · intro a ha
    have mem : (post s y).getMem a=(writeHash (send.res.toState s) y).getMem a :=rfl
    rw [mem,writeHash_frame_outside _ _ _ (BitVec.ofNat 64 dst) (by rfl) (by decide)]
    · exact result_frame_outside_constants send.res s src (src+32) a ha.1 (by decide +kernel)
    · change a.toNat<dst ∨ dst+24<a.toNat
      have := ha.2;omega

theorem word_top (a : BitVec 256) : a.extractLsb' 128 64 &&& 1=topBit64 (a.extractLsb' 128 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and,BitVec.extractLsb'_toNat,topBit64,BitVec.toNat_ofNat]
  simp [Nat.and_one_is_mod,Nat.mod_mod_of_dvd]
  omega

theorem round (ans : Tape) (n l i j k : Nat) (addr : Word) (x : Node129) (s : MachineState)
    (pc : s.pc=0x1de0) (save : s.getReg .x28≠0)
    (hl:l<11) (hi:i<16) (hj:j<5) (hk:k<12) (h:Values s l i j k addr x) :
    let a:=ans n (Frames.stepRequest 3 l i j k addr x)
    let t:=post s a
    Trace Images.signImage ans n s 20 149 1 1 t ∧ t.pc=0x1dcc ∧
      Values t l i j (k+1) addr (loNode129 a) ∧ Frame s t ∧
      t.getReg .x30=BinOp.eval (.w .add) (s.getReg .x30) (-1) ∧
      t.getReg .x26=BinOp.eval (.w .add) (s.getReg .x26) (-1) := by
  intro a t
  let v:=send.res.toState s
  have first:=path_steps send (s:=s) trivial (pin_entry (pin_entry (init_entry s pc) h.stack) h.buf)
  have ir:v.getReg .x10=BitVec.ofNat 64 src:=rfl
  have le:v.getReg .x11=64:=rfl
  have de:v.getReg .x12=BitVec.ofNat 64 dst:=rfl
  have valid:hashArgumentsValid v=true:=by unfold hashArgumentsValid;rw [ir,le,de];decide
  have pkt:hashInput v=Frames.stepRequest 3 l i j k addr x:=by
    rw [hashInput_words v src 0 ir le (by decide) (by decide)]
    apply qBlock1_congr
    · change s.getReg .x23+(s.getReg .x12 <<< 40)=_
      rw [h.header,h.top,VerifyForestChain.tagged l i j k hl hi hj hk]
    · exact h.address
    · exact h.low
    · exact h.high
    · exact h.z4
    · exact h.z5
    · exact h.z6
    · exact h.z7
  let u:=writeHash v a
  have sha : Trace Images.signImage ans n v 1 (ORACLE_QUERY_RISCV_CYCLES*1) 1 1 u :=
    Trace.oneHash (path_ecall send trivial rfl) rfl valid pkt (show 0<6 by decide)
  have last:=block_steps resume (codeAt_drop Images.signImage 0x1e10 900 rfl (by decide)) (s:=u) trivial
    (pin_entry (pin_entry (init_entry u (by rfl)) (by rfl)) h.one)
  have w:=writeHash_words v a (BitVec.ofNat 64 dst) de
  have lo:u.getMem 0xffaae8=a.extractLsb' 0 64:=by rw [w];rfl
  have hi':u.getMem 0xffaaf0=a.extractLsb' 64 64:=by rw [w];rfl
  have top:u.getMem 0xffaaf8=a.extractLsb' 128 64:=by rw [w];rfl
  have f:=post_frame s a h.stack h.buf h.one
  refine ⟨(Trace.ordinary first sha).trans (Trace.ofSteps last),?_,?_,f,rfl,rfl⟩
  · change (if !(s.getReg .x28==0) then (0x1dcc:Word) else 0x1e30)=_
    rw [beq_eq_false_iff_ne.mpr save];rfl
  · refine ⟨rfl,rfl,rfl,?_,lo,hi',?_,?_,?_,?_,?_,?_⟩
    · change s.getReg .x23+0x200000000=_
      rw [h.header,VerifyForestChain.advance]
    · change u.getMem 0xffaaf8 &&& 1=_
      rw [top,word_top];rfl
    · change u.getMem 0xffdcc0=_
      exact (writeHash_frame_outside _ _ _ _ de (by decide) (Or.inr (by decide))).trans h.address
    · exact (f.mem _ (by unfold outside;decide)).trans h.z4
    · exact (f.mem _ (by unfold outside;decide)).trans h.z5
    · exact (f.mem _ (by unfold outside;decide)).trans h.z6
    · exact (f.mem _ (by unfold outside;decide)).trans h.z7

end ShrincsGolfCandidate.Sparse2928.SignGuardClimb
#print axioms ShrincsGolfCandidate.Sparse2928.SignGuardClimb.round

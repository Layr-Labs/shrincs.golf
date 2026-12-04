import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperChain
namespace ShrincsGolfCandidate.Sparse2928.SignHtWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
set_option exponentiation.threshold 1024
set_option maxHeartbeats 750000
set_option maxRecDepth 15000

abbrev sp : Word := 0xff7960
abbrev src : Nat := 0xffdc98
abbrev dst : Nat := 0xffde58
def pinned := pin (pin SymState.init .x2 sp) .x24 (BitVec.ofNat 64 src)
def reads := pin (pin SymState.init .x24 (BitVec.ofNat 64 src)) .x8 1
shrincs_block send := pathRun {} Images.signImage 0 14 0x24e0 pinned
shrincs_block resume := symRunAux {} (Images.signCode.drop 1350) 0x2518 9 reads

structure Values (s : MachineState) (l leaf d step : Nat) (addr : Word) (x : Node129) : Prop where
  stack : s.getReg .x2=sp
  buf : s.getReg .x24=BitVec.ofNat 64 src
  one : s.getReg .x8=1
  header : s.getReg .x18=VerifyUpperChain.base l leaf d step
  low : s.getReg .x10=x.1
  high : s.getReg .x11=x.2.1
  top : s.getReg .x12=topBit64 x.2.2
  address : s.getMem 0xffdca0=addr
  z4 : s.getMem 0xffdcb8=0
  z5 : s.getMem 0xffdcc0=0
  z6 : s.getMem 0xffdcc8=0
  z7 : s.getMem 0xffdcd0=0

def post (s : MachineState) (y : BitVec 256) := resume.res.toState (writeHash (send.res.toState s) y)
def keep (r : Reg) := !([Reg.x5,.x10,.x11,.x12,.x13,.x16,.x17,.x18].contains r)
def outside (a : Word) := (a.toNat<src ∨ src+32≤a.toNat) ∧ (a.toNat<dst ∨ dst+32≤a.toNat)
structure Frame (s t : MachineState) : Prop where
  regs (r : Reg) : keep r=true → t.getReg r=s.getReg r
  mem (a : Word) : outside a → t.getMem a=s.getMem a

theorem post_frame (s : MachineState) (y : BitVec 256) (stack : s.getReg .x2=sp)
    (buf : s.getReg .x24=BitVec.ofNat 64 src) (one : s.getReg .x8=1) : Frame s (post s y) := by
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
    (pc : s.pc=0x24e0) (save : s.getReg .x15≠0)
    (hl:l<4) (hi:i<1024) (hj:j<22) (hk:k<71) (h:Values s l i j k addr x) :
    let a:=ans n (Frames.stepRequest 0 l i j k addr x)
    let t:=post s a
    Trace Images.signImage ans n s 23 152 1 1 t ∧ t.pc=0x24cc ∧
      Values t l i j (k+1) addr (loNode129 a) ∧ Frame s t ∧
      t.getReg .x13=BinOp.eval (.w .add) (s.getReg .x13) (-1) ∧
      t.getReg .x16=BinOp.eval (.w .add) (s.getReg .x16) (-1) := by
  intro a t
  let v:=send.res.toState s
  have first:=path_steps send (s:=s) trivial (pin_entry (pin_entry (init_entry s pc) h.stack) h.buf)
  have ir:v.getReg .x10=BitVec.ofNat 64 src:=rfl
  have le:v.getReg .x11=64:=rfl
  have de:v.getReg .x12=BitVec.ofNat 64 dst:=rfl
  have valid:hashArgumentsValid v=true:=by unfold hashArgumentsValid;rw [ir,le,de];decide
  have pkt:hashInput v=Frames.stepRequest 0 l i j k addr x:=by
    rw [hashInput_words v src 0 ir le (by decide) (by decide)]
    apply qBlock1_congr
    · change s.getReg .x18+(s.getReg .x12 <<< 40)=_
      rw [h.header,h.top,VerifyUpperChain.tagged l i j k hl hi hj hk]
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
  have last:=block_steps resume (codeAt_drop Images.signImage 0x2518 1350 rfl (by decide)) (s:=u) trivial
    (pin_entry (pin_entry (init_entry u (by rfl)) (by rfl)) h.one)
  have w:=writeHash_words v a (BitVec.ofNat 64 dst) de
  have lo:u.getMem 0xffde58=a.extractLsb' 0 64:=by rw [w];rfl
  have hi':u.getMem 0xffde60=a.extractLsb' 64 64:=by rw [w];rfl
  have top:u.getMem 0xffde68=a.extractLsb' 128 64:=by rw [w];rfl
  have f:=post_frame s a h.stack h.buf h.one
  refine ⟨(Trace.ordinary first sha).trans (Trace.ofSteps last),?_,?_,f,rfl,rfl⟩
  · change (if !(s.getReg .x15==0) then (0x24cc:Word) else 0x253c)=_
    rw [beq_eq_false_iff_ne.mpr save];rfl
  · refine ⟨rfl,rfl,rfl,?_,lo,hi',?_,?_,?_,?_,?_,?_⟩
    · change s.getReg .x18+0x200000000=_
      rw [h.header,VerifyUpperChain.advance]
    · change u.getMem 0xffde68 &&& 1=_
      rw [top,word_top];rfl
    · change u.getMem 0xffdca0=_
      exact (writeHash_frame_outside _ _ _ _ de (by decide) (Or.inl (by decide))).trans h.address
    · exact (f.mem _ (by unfold outside;decide)).trans h.z4
    · exact (f.mem _ (by unfold outside;decide)).trans h.z5
    · exact (f.mem _ (by unfold outside;decide)).trans h.z6
    · exact (f.mem _ (by unfold outside;decide)).trans h.z7

end ShrincsGolfCandidate.Sparse2928.SignHtWalk
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtWalk.round

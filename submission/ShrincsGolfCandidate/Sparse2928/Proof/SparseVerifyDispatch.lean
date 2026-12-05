import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeView
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyHmsg
namespace ShrincsGolfCandidate.Sparse2928.VerifyDispatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon Requests VerifyHmsg
set_option maxRecDepth 10000
set_option maxHeartbeats 750000

def dispatch (v: Word) := pin (pin SymState.init .x2 sp) .x10 v
shrincs_block live := pathRun {} Images.verifyImage 0x16b4 12 0x20f4 (dispatch 1)
shrincs_block dead := pathRun {} Images.verifyImage 0x22c8 5 0x20f4 (dispatch 0)
def outside (a : Word) := VerifyDecodeFrame.outside a ∧
  (a.toNat<0xffea88 ∨ 0xffeaa8≤a.toNat) ∧ (a.toNat<0xffeae8 ∨ 0xffeb08≤a.toNat)
abbrev kept (r : Reg) := r∈[Reg.x2,.x3,.x4,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27]
structure Common (s t : MachineState) : Prop where
  regs : ∀ r,kept r → t.getReg r=s.getReg r
  mem : ∀ a,outside a → t.getMem a=s.getMem a
structure ForestEntry (s t : MachineState) (coord : DigestGate.Coordinates) : Prop where
  pc : t.pc=0x16b4
  ret : t.getReg .x1=0x2110
  room : t.getReg .x10=0xffeae8
  reader : t.getReg .x12=0xffeb08
  sig : t.getReg .x13=s.getReg .x9
  fields : VerifyDecodeView.Reader t coord

def called (s : MachineState) (a : BitVec 256) := copyReply.res.toState (writeHash (call.res.toState s) a)

private theorem reached (s : MachineState) (a : BitVec 256) (stack:s.getReg .x2=sp) : Common s (called s a) := by
  constructor
  · intro r hr
    cases r <;> first | exact stack.symm | rfl | exact False.elim (absurd hr (by decide))
  · intro addr ha
    let c:=call.res.toState s
    let wr:=writeHash c a
    have copy := result_frame_outside_constants copyReply.res wr 0xffeae8 0xffeb08 addr ha.2.2 (by decide +kernel)
    have hash := writeHash_frame_outside c a addr (BitVec.ofNat 64 dst) rfl (by decide) (by
      rcases ha.2.1 with l|h;exact Or.inl l;exact Or.inr (by change 0xffeaa0<addr.toNat;omega))
    exact copy.trans hash

private theorem forest_fields {s t c} (h : VerifyDecodeView.Reader s c) (mem:t.mem=s.mem) :
    VerifyDecodeView.Reader t c := by
  have e (a : Word) : t.getWord32 a=s.getWord32 a := congrArg (fun m=>VerifyDecodeReadback.read32 m a) mem
  refine ⟨⟨(congrFun mem _).trans h.pos,(congrArg BitVec.toNat (e _)).trans h.initial,
    fun j => (congrArg BitVec.toNat (e _)).trans (h.owners j),fun j => (congrArg BitVec.toNat (e _)).trans (h.edges j)⟩,
    fun j k => (congrArg BitVec.toNat (e _)).trans (h.middle j k),
    fun k => (congrArg BitVec.toNat (e _)).trans (h.terminal k)⟩

theorem run (answer : Tape) (i : Nat) (s : MachineState) (m : Message) (p : Wire.Decoded)
    (pc : s.pc=0x20b4) (stack : s.getReg .x2=sp)
    (words : ∀ j : Fin 8,s.getMem (BitVec.ofNat 64 (src+8*j.val))=inputWords m p j)
    (data : VerifyDecodeData.Present s) :
    let a:=answer i (_root_.Sparse2928.digestQ p.forest.toNat p.nonce m)
    ∃ k c t,Trace Images.verifyImage answer i s k c 1 1 t ∧ k≤8130 ∧ c≤8260 ∧ Common s t ∧
      (match DigestGate.read a with | none => t.pc=0x22c8 ∧ t.getReg .x10=0 | some coord => ForestEntry s t coord) := by
  intro a
  let u:=called s a
  obtain ⟨k,c,trace,kb,cb,pc1,sp1,ptr,mem,tab⟩:=start answer i s m p pc stack words
  have present : VerifyDecodeData.Present u := fun addr lim=>(tab addr lim).trans (data addr lim)
  obtain ⟨k',c',t,path,kb',cb',abi,out⟩:=VerifyDecodeComplete.decode u a pc1 sp1 rfl ptr rfl mem present
  have before:=trace.trans (Trace.ofSteps path)
  have ff:=reached s a stack
  have sp2 : t.getReg .x2=sp := (abi.regs .x2 (by decide)).trans sp1
  have both : Common s t := ⟨fun r hr => (abi.regs r (by cases r <;> first | decide | exact False.elim (absurd hr (by decide)))).trans
    (ff.regs r hr), fun addr ha=>(abi.mem addr ha.1).trans (ff.mem addr ha)⟩
  cases hd:DigestGate.read a with
  | none =>
    rw [hd] at out
    have branch:=path_steps (s:=t) dead trivial (pin_entry (pin_entry (init_entry t abi.pc) sp2) out)
    have cf : Common s (dead.res.toState t) := by
      refine ⟨?_,both.mem⟩;intro r hr
      apply Eq.trans _ (both.regs r hr)
      cases r <;> first | exact sp2.symm | rfl | exact False.elim (absurd hr (by decide))
    refine ⟨_,_,_,before.trans (Trace.ofSteps branch),?_,?_,cf,rfl,rfl⟩
    · change 3+(k'+k)≤8130;omega
    · change c+c'+3≤8260;omega
  | some coord =>
    rw [hd] at out
    have branch:=path_steps (s:=t) live trivial (pin_entry (pin_entry (init_entry t abi.pc) sp2) out.1)
    have cf : Common s (live.res.toState t) := by
      refine ⟨?_,both.mem⟩;intro r hr
      apply Eq.trans _ (both.regs r hr)
      cases r <;> first | exact sp2.symm | rfl | exact False.elim (absurd hr (by decide))
    refine ⟨_,_,_,before.trans (Trace.ofSteps branch),?_,?_,cf,
      ⟨rfl,rfl,rfl,rfl,both.regs .x9 (by decide),forest_fields (VerifyDecodeView.view a coord t hd out.2) rfl⟩⟩
    · change 7+(k'+k)≤8130;omega
    · change c+c'+7≤8260;omega
end ShrincsGolfCandidate.Sparse2928.VerifyDispatch
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyDispatch.run

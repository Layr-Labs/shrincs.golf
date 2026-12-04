import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestOuterBlocks
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestBoundary
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks VerifyForestPairs VerifyForestOuter
set_option maxRecDepth 12000
set_option maxHeartbeats 650000
abbrev callerSP : Word := 0xffea70

def incoming := pin (pin (pin (pin SymState.init .x2 callerSP) .x10 result) .x12 reader) .x13 signature
shrincs_block enter := pathRun {} Images.verifyImage 0x177c 41 0x16b8 incoming
def outPin := pin pinned .x19 result
shrincs_block beginOuter := pathRun {} Images.verifyImage 0x1c30 10 0x1b84 outPin
shrincs_block exitOuter := symRunAux {} (Images.verifyCode.drop 794) 0x1c68 18 outPin

def savedOffset : Reg → Option Nat
  | .x1=>some 712 | .x8=>some 704 | .x9=>some 696 | .x18=>some 688 | .x19=>some 680
  | .x20=>some 672 | .x21=>some 664 | .x22=>some 656 | .x23=>some 648 | .x24=>some 640
  | .x25=>some 632 | .x26=>some 624 | .x27=>some 616 | _=>none

structure Record (caller s : MachineState) : Prop where
  saved : ∀ r n,savedOffset r=some n → s.getMem (sp+BitVec.ofNat 64 n)=caller.getReg r

structure Call (s : MachineState) : Prop where
  pc : s.pc=0x16b8
  stack : s.getReg .x2=callerSP
  output : s.getReg .x10=result
  input : s.getReg .x12=reader
  sig : s.getReg .x13=signature

theorem enter_steps (s : MachineState) (h : Call s) :
    let t:=enter.res.toState s
    Steps Images.verifyImage s 40 40 t ∧ t.pc=0x177c ∧ Record s t ∧ t.getReg .x2=sp ∧
    t.getReg .x17=0x200000000 ∧ t.getReg .x22=0xffe888 ∧ t.getReg .x19=result ∧
    t.getReg .x10=10 ∧ t.getMem (sp+8)=signature ∧ t.getMem (sp+40)=reader ∧ t.getMem (sp+48)=result := by
  intro t
  have pins : incoming.toState s 0x16b8=s := pin_entry (pin_entry (pin_entry (pin_entry
    (init_entry s h.pc) h.stack) h.output) h.input) h.sig
  refine ⟨path_steps enter trivial pins,rfl,⟨?_⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  intro r n off
  cases r <;> simp [savedOffset] at off <;> subst n <;> rfl

theorem begin_steps (s : MachineState) (pc:s.pc=0x1b84) (stack:s.getReg .x2=sp) (out:s.getReg .x19=result)
    (rd:s.getReg .x18=reader) (sig:s.getMem (sp+8)=signature) :
    let t:=beginOuter.res.toState s
    Steps Images.verifyImage s 10 10 t ∧ Head 0 t ∧ t.getReg .x17=hd 0 ∧
    t.getReg .x6=0x10000000 ∧ t.getReg .x16=ptr 6 ∧ t.getReg .x19=result ∧
    t.getReg .x11=s.getMem result ∧ t.getReg .x10=s.getMem (result+8) ∧ t.getReg .x12=s.getMem (result+16) ∧
    ∀ a,t.getMem a=s.getMem a := by
  intro t
  have pins : outPin.toState s 0x1b84=s := pin_entry (pin_entry (init_entry s pc) stack) out
  refine ⟨path_steps beginOuter trivial pins,⟨rfl,rfl,rd,?_,rfl⟩,rfl,rfl,?_,rfl,rfl,rfl,rfl,fun _=>rfl⟩
  · change s.getMem (sp+8)+1328=_
    rw [sig];rfl
  · change s.getMem (sp+8)+1472=_
    rw [sig];rfl

theorem exit_steps (caller s : MachineState) (pc:s.pc=0x1c68) (stack:s.getReg .x2=sp) (out:s.getReg .x19=result)
    (r : Record caller s) (ret:caller.getReg .x1=0x2128) :
    let t:=exitOuter.res.toState s
    Steps Images.verifyImage s 18 18 t ∧ t.pc=0x2128 ∧ t.getReg .x2=callerSP ∧
    t.getMem result=s.getReg .x11 ∧ t.getMem (result+8)=s.getReg .x10 ∧ t.getMem (result+16)=0 ∧
    (∀ k n,savedOffset k=some n → t.getReg k=caller.getReg k) ∧
    (∀ a : Word,(a.toNat<result.toNat ∨ result.toNat+24≤a.toNat) → t.getMem a=s.getMem a) := by
  intro t
  have pin : outPin.toState s 0x1c68=s := pin_entry (pin_entry (init_entry s pc) stack) out
  have code:=codeAt_drop Images.verifyImage 0x1c68 794 rfl (by decide)
  have ra: s.getMem (sp+BitVec.ofNat 64 712)=0x2128 := (r.saved .x1 712 rfl).trans ret
  refine ⟨block_steps exitOuter code trivial pin,?_,rfl,rfl,rfl,rfl,?_,?_⟩
  · change (s.getMem (sp+BitVec.ofNat 64 712) &&& ~~~1#64)=_
    rw [ra];rfl
  · intro k n off
    have eq:=r.saved k n off
    cases k <;> simp [savedOffset] at off <;> subst n <;> exact eq
  · intro a outside
    exact result_frame_outside_constants exitOuter.res s result.toNat (result.toNat+24) a outside (by decide +kernel)

end ShrincsGolfCandidate.Sparse2928.VerifyForestBoundary
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyForestBoundary.exit_steps

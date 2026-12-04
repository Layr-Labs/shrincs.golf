import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeGate
import ShrincsGolfCandidate.Sparse2928.Proof.SparsePublicVerify
namespace ShrincsGolfCandidate.Sparse2928.VerifyHmsg
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon Requests
set_option maxHeartbeats 700000
set_option maxRecDepth 12000

abbrev sp : Word := 0xffea70
abbrev src : Nat := 0xffeb08
abbrev dst : Nat := 0xffea88

def atStack := pin SymState.init .x2 sp
shrincs_block call := pathRun {} Images.verifyImage 0 5 0x20b4 atStack
shrincs_block copyReply := pathRun {} Images.verifyImage 0x101c 13 0x20c8 atStack

def inputWords (m : Message) (p : Wire.Decoded) : Fin 8→Word :=
  ![BitVec.ofNat 64 (3+2^32*(p.forest.toNat%2^25)),p.nonce.extractLsb' 0 64,p.nonce.extractLsb' 64 64,
    _root_.Sparse2928.mword m 0,_root_.Sparse2928.mword m 1,_root_.Sparse2928.mword m 2,_root_.Sparse2928.mword m 3,0]

theorem start (answer : Tape) (i : Nat) (s : MachineState) (m : Message) (p : Wire.Decoded)
    (pc : s.pc=0x20b4) (stack : s.getReg .x2=sp)
    (words : ∀ j : Fin 8,s.getMem (BitVec.ofNat 64 (src+8*j.val))=inputWords m p j) :
    let q:=_root_.Sparse2928.digestQ p.forest.toNat p.nonce m
    let a:=answer i q
    let u:=copyReply.res.toState (writeHash (call.res.toState s) a)
    ∃ k c,Trace Images.verifyImage answer i s k c 1 1 u ∧ k≤25 ∧ c≤155 ∧ u.pc=0x101c ∧
      u.getReg .x2=sp ∧ u.getReg .x10=0xffeae8 ∧ VerifyDecodeGate.words u a ∧
      (∀ addr : Word,0xfffe00≤addr.toNat→u.getMem addr=s.getMem addr) := by
  intro q a u
  let t:=call.res.toState s
  let after:=writeHash t a
  have before:=path_steps call (s:=s) trivial (pin_entry (init_entry s pc) stack)
  have packet : hashInput t=q := by
    rw [hashInput_words t src 0 rfl rfl (by decide) (by decide)]
    unfold q _root_.Sparse2928.digestQ qBlock1 packWords
    apply congrArg (fun v => (⟨0,BitVec.ofNat 512 v⟩ : Query))
    exact Finset.sum_congr rfl fun j _ => congrArg (fun v : Word => v.toNat*2^(64*j.val)) (words j)
  have valid : hashArgumentsValid t=true := by
    unfold hashArgumentsValid
    change hashArgumentsValid (((initialMachine.setReg .x10 (BitVec.ofNat 64 src)).setReg .x11 64).setReg .x12 (BitVec.ofNat 64 dst))=true
    decide
  have hash : Trace Images.verifyImage answer i t 1 (ORACLE_QUERY_RISCV_CYCLES*1) 1 1 after :=
    Trace.oneHash (path_ecall call trivial rfl) rfl valid packet (show 0<6 by decide)
  have copy:=path_steps copyReply (s:=after) trivial (pin_entry (init_entry after (show after.pc=0x20c8 by rfl)) (show after.getReg .x2=sp by rfl))
  have run:=(Trace.ordinary before hash).trans (Trace.ofSteps copy)
  have w := writeHash_words t a (BitVec.ofNat 64 dst) (by rfl)
  refine ⟨_,_,run,by decide,by decide,rfl,rfl,rfl,?_,?_⟩
  · intro j;fin_cases j
    · change after.getMem 0xffea88=_
      rw [w];rfl
    · change after.getMem 0xffea90=_
      rw [w];rfl
    · change after.getMem 0xffea98=_
      rw [w];rfl
    · change after.getMem 0xffeaa0=_
      rw [w];rfl
  · intro addr ge
    exact (result_frame_const_above copyReply.res after 0xfffe00 addr ge (by decide +kernel)).trans
      (writeHash_frame_above t a addr (BitVec.ofNat 64 dst) rfl (by change 0xffeaa0<addr.toNat;omega))

theorem gate (answer : Tape) (i : Nat) (s : MachineState) (m : Message) (p : Wire.Decoded)
    (pc : s.pc=0x20b4) (stack : s.getReg .x2=sp)
    (words : ∀ j : Fin 8,s.getMem (BitVec.ofNat 64 (src+8*j.val))=inputWords m p j)
    (tables : VerifyDecodeGate.Constants s) :
    let a:=answer i (_root_.Sparse2928.digestQ p.forest.toNat p.nonce m)
    ∃ k c t,Trace Images.verifyImage answer i s k c 1 1 t ∧ k≤165 ∧ c≤295 ∧
      (if (DigestGate.decode a).isSome then t.pc=0x11f8 else t.pc=0x141c ∧ t.getReg .x10=0) := by
  intro a
  obtain ⟨k,c,run,hk,hc,pc2,stack2,buf,mem,frame⟩ := start answer i s m p pc stack words
  have t2 : VerifyDecodeGate.Constants _ :=
    ⟨(frame 0xfffe00 (by decide)).trans tables.top,(frame 0xfffe08 (by decide)).trans tables.low,
      (frame 0xfffe10 (by decide)).trans tables.mid,(frame 0xfffe18 (by decide)).trans tables.upper⟩
  obtain ⟨k',c',u,path,hk',hc',fr,out⟩:=VerifyDecodeGate.run _ a pc2 stack2 buf mem t2
  exact ⟨_,_,u,run.trans (Trace.ofSteps path),by omega,by omega,out⟩

end ShrincsGolfCandidate.Sparse2928.VerifyHmsg
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyHmsg.gate

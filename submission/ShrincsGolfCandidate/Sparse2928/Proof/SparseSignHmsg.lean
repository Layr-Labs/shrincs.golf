import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignDecodeGate
import ShrincsGolfCandidate.Sparse2928.Proof.SparsePublicVerify
namespace ShrincsGolfCandidate.Sparse2928.SignHmsg
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon Requests
set_option maxHeartbeats 700000
set_option maxRecDepth 12000

abbrev sp : Word := 0xffdee0
abbrev src : Nat := 0xffdf18
abbrev dst : Nat := 0xffe0d8

def atStack := pin SymState.init .x2 sp
shrincs_block call := pathRun {} Images.signImage 0 5 0x28c4 atStack
shrincs_block copyReply := pathRun {} Images.signImage 0x101c 13 0x28d8 atStack

def inputWords (m : Message) (salt : BitVec 128) (counter : Nat) : Fin 8→Word :=
  ![BitVec.ofNat 64 (3+2^32*(counter%2^25)),salt.extractLsb' 0 64,salt.extractLsb' 64 64,
    _root_.Sparse2928.mword m 0,_root_.Sparse2928.mword m 1,_root_.Sparse2928.mword m 2,_root_.Sparse2928.mword m 3,0]

theorem start (answer : Tape) (i : Nat) (s : MachineState) (m : Message) (salt : BitVec 128) (counter : Nat)
    (pc : s.pc=0x28c4) (stack : s.getReg .x2=sp)
    (words : ∀ j : Fin 8,s.getMem (BitVec.ofNat 64 (src+8*j.val))=inputWords m salt counter j) :
    let q:=_root_.Sparse2928.digestQ counter salt m
    let a:=answer i q
    let u:=copyReply.res.toState (writeHash (call.res.toState s) a)
    ∃ k c,Trace Images.signImage answer i s k c 1 1 u ∧ k≤25 ∧ c≤155 ∧ u.pc=0x101c ∧
      u.getReg .x2=sp ∧ u.getReg .x10=0xffdf78 ∧ SignDecodeGate.words u a ∧
      (∀ addr : Word,0xfffdf0≤addr.toNat→u.getMem addr=s.getMem addr) := by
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
  have hash : Trace Images.signImage answer i t 1 (ORACLE_QUERY_RISCV_CYCLES*1) 1 1 after :=
    Trace.oneHash (path_ecall call trivial rfl) rfl valid packet (show 0<6 by decide)
  have copy:=path_steps copyReply (s:=after) trivial (pin_entry (init_entry after (show after.pc=0x28d8 by rfl)) (show after.getReg .x2=sp by rfl))
  have run:=(Trace.ordinary before hash).trans (Trace.ofSteps copy)
  have w := writeHash_words t a (BitVec.ofNat 64 dst) (by rfl)
  refine ⟨_,_,run,by decide,by decide,rfl,rfl,rfl,?_,?_⟩
  · intro j;fin_cases j
    · change after.getMem 0xffe0d8=_
      rw [w];rfl
    · change after.getMem 0xffe0e0=_
      rw [w];rfl
    · change after.getMem 0xffe0e8=_
      rw [w];rfl
    · change after.getMem 0xffe0f0=_
      rw [w];rfl
  · intro addr ge
    exact (result_frame_const_above copyReply.res after 0xfffdf0 addr ge (by decide +kernel)).trans
      (writeHash_frame_above t a addr (BitVec.ofNat 64 dst) rfl (by change 0xffe0f0<addr.toNat;omega))

end ShrincsGolfCandidate.Sparse2928.SignHmsg
#print axioms ShrincsGolfCandidate.Sparse2928.SignHmsg.start

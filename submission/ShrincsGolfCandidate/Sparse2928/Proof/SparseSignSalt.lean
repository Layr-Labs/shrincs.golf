import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignDigestSearch
namespace ShrincsGolfCandidate.Sparse2928.SignSalt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon Requests SignDigestCommon SignDecodeDivWord
set_option maxRecDepth 12000
set_option maxHeartbeats 850000
def start := pin SymState.init .x2 SignHmsg.sp
def after := pin (pin SymState.init .x2 SignHmsg.sp) .x9 sigBase
shrincs_block query := pathRun {} Images.signImage 0 6 0x2834 start
/- The reply is copied into the signature through an appended stub that clears the two bytes
   above its first 112 bits (`slli 16; srli 16` on the second word), so the stored nonce is
   `nonceOf reply`. -/
shrincs_block record := pathRun {} Images.signImage 0x2868 16 0x2848 after

theorem nonce_low (y : BitVec 256) : (_root_.Sparse2928.nonceOf y).extractLsb' 0 64=y.extractLsb' 0 64 :=
  BitVec.extractLsb'_append_eq_right
theorem nonce_high (y : BitVec 256) :
    (_root_.Sparse2928.nonceOf y).extractLsb' 64 64=(y.extractLsb' 64 64 <<< 16) >>> 16 :=
  BitVec.extractLsb'_append_eq_left

def packet (sk : SecretKey) (m : Message) : Fin 8 → Word := ![2,(sk.extractLsb' 0 128).extractLsb' 0 64,
  (sk.extractLsb' 0 128).extractLsb' 64 64,_root_.Sparse2928.mword m 0,_root_.Sparse2928.mword m 1,
  _root_.Sparse2928.mword m 2,_root_.Sparse2928.mword m 3,0]

structure Pre (s : MachineState) (sk : SecretKey) (m : Message) : Prop where
  pc : s.pc=0x2834
  sp : s.getReg .x2=SignHmsg.sp
  sig : s.getReg .x9=sigBase
  msg : s.getReg .x19=48
  ptr : s.getReg .x23=ctrAddr
  ctr : SignDigestTail.counter s 0
  data : SignDecodeData.Present s
  raw (i : Fin 4) : s.getMem (W (48+8*i.val))=_root_.Sparse2928.mword m i.val
  input (i : Fin 8) : s.getMem (W (0xffdf98+8*i.val))=packet sk m i

def outside (a : Word) := (a.toNat<0xffdf18 ∨ 0xffdf38≤a.toNat) ∧ (a.toNat<0xffe168 ∨ 0xffe178≤a.toNat)
structure Frame (s t : MachineState) : Prop where
  mem : ∀ a,outside a → t.getMem a=s.getMem a
  regs : ∀ r : Reg,r∈[.x2,.x3,.x4,.x9,.x18,.x19,.x22,.x23,.x24,.x25,.x26,.x27] → t.getReg r=s.getReg r
local instance (a : Word) : Decidable (outside a) := by unfold outside;infer_instance

theorem issue (answer : Tape) (i : Nat) (s : MachineState) (sk : SecretKey) (m : Message) (ready:Pre s sk m) :
    let q:=_root_.Sparse2928.saltQ (sk.extractLsb' 0 128) m
    let reply:=answer i q
    let salt:=_root_.Sparse2928.nonceOf reply
    ∃ k c t, Trace Images.signImage answer i s k c 1 1 t ∧ k≤20 ∧ c≤150 ∧
      t.pc=0x2868 ∧ Registers t ∧ Sources t m salt ∧ t.getReg .x11=0 ∧ SignDigestTail.counter t 0 ∧
      SignDecodeData.Present t ∧ Frame s t := by
  intro q reply salt
  let z:=query.res.toState s
  let w:=writeHash z reply
  let t:=record.res.toState w
  have p0:=path_steps query (s:=s) trivial (pin_entry (init_entry s ready.pc) ready.sp)
  have inp : hashInput z=q := by
    rw [hashInput_words z 0xffdf98 0 rfl rfl (by decide) (by decide)]
    unfold q _root_.Sparse2928.saltQ qBlock1 packWords
    apply congrArg (fun v=>(⟨0,BitVec.ofNat 512 v⟩:Query))
    exact Finset.sum_congr rfl fun j _ => congrArg (fun word : Word=>word.toNat*2^(64*j.val)) (ready.input j)
  have valid : hashArgumentsValid z=true := by
    unfold hashArgumentsValid
    change hashArgumentsValid (((initialMachine.setReg .x10 0xffdf98).setReg .x11 64).setReg .x12 0xffdf18)=true
    decide
  have oracle : Trace Images.signImage answer i z 1 (ORACLE_QUERY_RISCV_CYCLES*1) 1 1 w :=
    Trace.oneHash (path_ecall query trivial rfl) rfl valid inp (show 0<6 by decide)
  have sig:w.getReg .x9=sigBase:=ready.sig
  have p1:=path_steps record (s:=w) trivial (pin_entry (pin_entry (init_entry w (show w.pc=0x2848 by rfl)) (show w.getReg .x2=SignHmsg.sp by rfl)) sig)
  have path:=(Trace.ordinary p0 oracle).trans (Trace.ofSteps p1)
  have f:Frame s t := by
    constructor
    · intro a h
      have save:=result_frame_outside_constants record.res w 0xffe168 0xffe178 a h.2 (by decide +kernel)
      have hash:=writeHash_frame_outside z reply a (W 0xffdf18) rfl (by decide) (by
        rcases h.1 with l|hi;exact Or.inl l;exact Or.inr (by change 0xffdf30<a.toNat;omega))
      exact save.trans hash
    · intro r hr;cases r <;> first | rfl | exact ready.sp.symm | exact ready.sig.symm | exact False.elim (absurd hr (by decide))
  have result:=writeHash_words z reply (W 0xffdf18) rfl
  refine ⟨_,_,t,path,by decide,by decide,rfl,⟨rfl,rfl,rfl,ready.msg,rfl,rfl,ready.ptr⟩,
    ⟨?_,?_,?_⟩,rfl,?_,?_,f⟩
  · change w.getMem 0xffdf18=_
    change (writeHash z reply).getMem 0xffdf18=_
    rw [result];change reply.extractLsb' 0 64=_
    exact (nonce_low reply).symm
  · have hi : w.getMem 0xffdf20=reply.extractLsb' 64 64 := by
      change (writeHash z reply).getMem 0xffdf20=_
      rw [result];rfl
    change (w.getMem 0xffdf20 <<< 16) >>> 16=_
    rw [hi];exact (nonce_high reply).symm
  · intro j;exact (f.mem _ (by fin_cases j <;> decide +kernel)).trans (ready.raw j)
  · exact (congrArg (fun w : Word=>w.extractLsb' 0 32) (f.mem ctrAddr (by decide +kernel))).trans ready.ctr
  · intro a ge;exact (f.mem a (by unfold outside;omega)).trans (ready.data a ge)
end ShrincsGolfCandidate.Sparse2928.SignSalt
#print axioms ShrincsGolfCandidate.Sparse2928.SignSalt.issue

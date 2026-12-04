import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignFront
namespace ShrincsGolfCandidate.Sparse2928.SignForestEnter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon Requests SignDigestCommon SignDecodeDivWord
set_option maxRecDepth 16000
set_option maxHeartbeats 800000
def pinned := pin (pin (pin SymState.init .x2 SignHmsg.sp) .x9 sigBase) .x18 0
shrincs_block forest := pathRun {} Images.signImage 0x16b4 8 0x2924 pinned
shrincs_block endFail := pathRun {} Images.signImage 0 3 0x2a7c SymState.init
local instance (x:Word) : Decidable (SignDigestAttempt.outside x) := by
  unfold SignDigestAttempt.outside SignDecodeFrame.outside;infer_instance
local instance (x:Word) : Decidable (SignSalt.outside x) := by unfold SignSalt.outside;infer_instance

private theorem high (s : MachineState) (a:Word) (ha:0xffdef0≤a.toNat) :
    (forest.res.toState s).getMem a=s.getMem a :=
  result_frame_const_above forest.res s 0xffdef0 a ha (by decide +kernel)

theorem reader (s : MachineState) (c : DigestGate.Coordinates) (v : SignDecodeView.Reader s c) :
    SignDecodeView.Reader (forest.res.toState s) c := by
  have eq (a : Word) (ha:0xffdef0≤(alignToDword a).toNat) : (forest.res.toState s).getWord32 a=s.getWord32 a :=
    congrArg (fun n=>extractWord32 n (byteOffset a/4)) (high s _ ha)
  refine ⟨⟨(high s _ (by decide)).trans v.pos,(congrArg BitVec.toNat (eq _ (by decide))).trans v.initial,?_,?_⟩,?_,?_⟩
  · intro j; exact (congrArg BitVec.toNat (eq _ (by fin_cases j <;> decide +kernel))).trans (v.owners j)
  · intro j; exact (congrArg BitVec.toNat (eq _ (by fin_cases j <;> decide +kernel))).trans (v.edges j)
  · intro j k;exact (congrArg BitVec.toNat (eq _ (by fin_cases j <;> fin_cases k <;> decide +kernel))).trans (v.middle j k)
  · intro k;exact (congrArg BitVec.toNat (eq _ (by fin_cases k <;> decide +kernel))).trans (v.terminal k)

structure Entry (t : MachineState) (sk : SecretKey) (salt : BitVec 128) (n : Nat) (c : DigestGate.Coordinates) : Prop where
  pc : t.pc=0x16b4
  ra : t.getReg .x1=0x293c
  stack : t.getReg .x2=SignHmsg.sp
  output : t.getReg .x10=0xffe0d8
  seedAddr : t.getReg .x12=16
  readerAddr : t.getReg .x13=0xffdf98
  signature : t.getReg .x14=sigBase
  fields : SignDecodeView.Reader t c
  ctr : SignDigestTail.counter t n
  nonce0 : t.getMem sigBase=salt.extractLsb' 0 64
  nonce1 : t.getMem (sigBase+8)=salt.extractLsb' 64 64
  key0 : t.getMem 16=sk.extractLsb' 128 64
  key1 : t.getMem 24=sk.extractLsb' 192 64
  saveRA : t.getMem (SignPrep.address 0)=0x2df8
  saveOut : t.getMem (SignPrep.address 1)=80

def Post (t : MachineState) (sk : SecretKey) (r : BitVec 128) : Option (Nat × DigestGate.Coordinates)→Prop
  | none => fetch Images.signImage t=some (.base .ECALL) ∧ t.getReg .x5=1 ∧ t.getReg .x10=1
  | some (n,c) => Entry t sk r n c

private theorem enter (t : MachineState) (sk : SecretKey) (salt : BitVec 128) (n : Nat) (co : DigestGate.Coordinates)
    (pc:t.pc=0x2924) (regs:Registers t) (skT:t.getReg .x18=0) (count:SignDigestTail.counter t n) (fields:SignDecodeView.Reader t co)
    (nonce0:t.getMem sigBase=salt.extractLsb' 0 64) (nonce1:t.getMem (sigBase+8)=salt.extractLsb' 64 64)
    (key0:t.getMem 16=sk.extractLsb' 128 64) (key1:t.getMem 24=sk.extractLsb' 192 64)
    (ra:t.getMem (SignPrep.address 0)=0x2df8) (wout:t.getMem (SignPrep.address 1)=80) :
    ∃ u, Steps Images.signImage t 6 6 u ∧ Entry u sk salt n co := by
  have call:=path_steps (s:=t) forest trivial (pin_entry (pin_entry (pin_entry (init_entry t pc) regs.stack) regs.sig) skT)
  have fr (a : Word) (ha:a≠0xffdee8) : (forest.res.toState t).getMem a=t.getMem a := by
    apply Result.toState_getMem_frame;intro p hp e0
    change p∈[(_, _)] at hp;simp only [List.mem_singleton] at hp;subst p;exact ha e0
  exact ⟨_,call,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,reader t co fields,
    (congrArg (fun w : Word=>w.extractLsb' 0 32) (fr ctrAddr (by decide))).trans count,
    (fr _ (by decide)).trans nonce0,(fr _ (by decide)).trans nonce1,(fr _ (by decide)).trans key0,(fr _ (by decide)).trans key1,
    (fr _ (by decide)).trans ra,(fr _ (by decide)).trans wout⟩⟩

private theorem reject (t : MachineState) (pc:t.pc=0x2a7c) (sk : SecretKey) (salt : BitVec 128) :
    ∃ u,Steps Images.signImage t 2 2 u ∧ Post u sk salt none :=
  ⟨_,path_steps (s:=t) endFail trivial (init_entry t pc),path_ecall endFail trivial rfl,rfl,rfl⟩

theorem of_fuel (answer : Tape) (i : Nat) (sk : SecretKey) (m : Message) (fuel : Nat) (full : 0+fuel=2^25) (positive : 0<fuel) :
    let input:=SignFront.loaded sk m
    let random:=_root_.Sparse2928.nonceOf (answer i (_root_.Sparse2928.saltQ (sk.extractLsb' 0 128) m))
    let found:=SignDigestSearch.scan answer m random (i+1) 0 fuel
    ∃ k c t, Trace Images.signImage answer i input k c (1+found.2) (1+found.2) t ∧ k≤18700+8650*(1+found.2) ∧
      c≤18700+8650*(1+found.2) ∧ found.2≤fuel ∧ Post t sk random found.1 := by
  intro input random found
  obtain ⟨k,c,s,init,ki,ci,pre,sk0,ret,outptr,raw⟩:=SignFront.prepared sk m
  obtain ⟨q,e,v,hash,q1,e1,atLoop,regs,src,zero,ctr,table,f⟩:=SignSalt.issue answer i s sk m pre
  obtain ⟨k',c',t,tr,kb,cb,limit,pf,res⟩:=SignDigestSearch.driver answer m random fuel (i+1) 0 v
    full positive atLoop regs src table zero ctr
  change SignDigestSearch.Post t found.1 at res
  have whole:=(Trace.ordinary init hash).trans tr
  have cur:=SignDigestSearch.kept pf regs
  have fresh:=SignDigestSearch.sources pf src
  have skT:t.getReg .x18=0:=(pf.regs .x18 (by decide)).trans ((f.regs .x18 (by decide)).trans sk0)
  change k'≤8650*found.2 at kb
  change c'≤8650*found.2 at cb
  cases hd:found.1 with
  | none =>
    rw [hd] at res
    obtain ⟨u,final,result⟩:=reject t res.1 sk random
    exact ⟨_,_,u,whole.trans (Trace.ofSteps final),by omega,by omega,limit,result⟩
  | some pair =>
    obtain ⟨n,co⟩:=pair
    rw [hd] at res
    obtain ⟨pc,rc,count,fields⟩:=res
    have safe (a : Word) (during:SignDigestAttempt.outside a) (salting:SignSalt.outside a) (ne:a≠ctrAddr) :
        t.getMem a=s.getMem a :=(pf.mem a during ne).trans (f.mem a salting)
    obtain ⟨u,call,result⟩:=enter t sk random n co pc cur skT count fields fresh.salt0 fresh.salt1
      ((safe _ (by decide +kernel) (by decide +kernel) (by decide)).trans (raw 2))
      ((safe _ (by decide +kernel) (by decide +kernel) (by decide)).trans (raw 3))
      ((safe _ (by decide +kernel) (by decide +kernel) (by decide)).trans ret)
      ((safe _ (by decide +kernel) (by decide +kernel) (by decide)).trans outptr)
    exact ⟨_,_,u,whole.trans (Trace.ofSteps call),by omega,by omega,limit,result⟩
theorem run (answer : Tape) (i : Nat) (sk : SecretKey) (m : Message) :
    let input:=SignFront.loaded sk m
    let random:=_root_.Sparse2928.nonceOf (answer i (_root_.Sparse2928.saltQ (sk.extractLsb' 0 128) m))
    let found:=SignDigestSearch.scan answer m random (i+1) 0 (2^25)
    ∃ k c t, Trace Images.signImage answer i input k c (1+found.2) (1+found.2) t ∧ k≤18700+8650*(1+found.2) ∧
      c≤18700+8650*(1+found.2) ∧ found.2≤2^25 ∧ Post t sk random found.1 :=
  of_fuel answer i sk m (2^25) (by decide) (by decide)
end ShrincsGolfCandidate.Sparse2928.SignForestEnter
#print axioms ShrincsGolfCandidate.Sparse2928.SignForestEnter.run

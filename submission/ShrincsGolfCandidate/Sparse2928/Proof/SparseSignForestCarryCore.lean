import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignDigestCarry
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignPreparedCarry
namespace ShrincsGolfCandidate.Sparse2928.SignForestEnter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon Requests SignDigestCommon SignDecodeDivWord
set_option maxRecDepth 16000
set_option maxHeartbeats 800000
local instance (x:Word) : Decidable (SignDigestAttempt.outside x) := by
  unfold SignDigestAttempt.outside SignDecodeFrame.outside;infer_instance
local instance (x:Word) : Decidable (SignSalt.outside x) := by unfold SignSalt.outside;infer_instance
open private reject high from ShrincsGolfCandidate.Sparse2928.Proof.SparseSignForestEnter
def CarryPost (s:MachineState) (sk:SecretKey) (r:BitVec 128) : Option (Nat×DigestGate.Coordinates)→Prop
  | none=>Post s sk r none
  | some (n,co)=>Entry s sk r n co ∧ SignController.Static s sk r n ∧ ∀ l,s.getWord32 (SignWotsCall.addr l)=0

private theorem enter_direct (t : MachineState) (sk : SecretKey) (salt : BitVec 128) (n : Nat) (co : DigestGate.Coordinates)
    (pc:t.pc=0x2924) (regs:Registers t) (skT:t.getReg .x18=0) (count:SignDigestTail.counter t n) (fields:SignDecodeView.Reader t co)
    (nonce0:t.getMem sigBase=salt.extractLsb' 0 64) (nonce1:t.getMem (sigBase+8)=salt.extractLsb' 64 64)
    (key0:t.getMem 16=sk.extractLsb' 128 64) (key1:t.getMem 24=sk.extractLsb' 192 64)
    (ra:t.getMem (SignPrep.address 0)=0x2df8) (wout:t.getMem (SignPrep.address 1)=80) :
    Steps Images.signImage t 6 6 (forest.res.toState t) ∧ Entry (forest.res.toState t) sk salt n co := by
  have call:=path_steps (s:=t) forest trivial (pin_entry (pin_entry (pin_entry (init_entry t pc) regs.stack) regs.sig) skT)
  have fr (a : Word) (ha:a≠0xffdee8) : (forest.res.toState t).getMem a=t.getMem a := by
    apply Result.toState_getMem_frame;intro p hp e0
    change p∈[(_, _)] at hp;simp only [List.mem_singleton] at hp;subst p;exact ha e0
  exact ⟨call,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,reader t co fields,
    (congrArg (fun w : Word=>w.extractLsb' 0 32) (fr ctrAddr (by decide))).trans count,
    (fr _ (by decide)).trans nonce0,(fr _ (by decide)).trans nonce1,(fr _ (by decide)).trans key0,(fr _ (by decide)).trans key1,
    (fr _ (by decide)).trans ra,(fr _ (by decide)).trans wout⟩⟩

def ReadyCarry (sk:SecretKey) (m:Message):Prop:=
  ∃ k c t,Steps Images.signImage (SignFront.loaded sk m) k c t ∧ k≤18650 ∧ c≤18650 ∧ SignSalt.Pre t sk m ∧
      t.getReg .x18=0 ∧ t.getMem (SignPrep.address 0)=0x2df8 ∧ t.getMem (SignPrep.address 1)=80 ∧
      (∀ i : Fin 4,t.getMem (W (8*i.val))=sk.extractLsb' (64*i.val) 64) ∧ SignController.PreparedCarry t

theorem of_fuel_carry (answer : Tape) (i : Nat) (sk : SecretKey) (m : Message) (fuel : Nat) (full : 0+fuel=2^25) (positive : 0<fuel) (prepared:ReadyCarry sk m) :
    let input:=SignFront.loaded sk m
    let random:=_root_.Sparse2928.nonceOf (answer i (_root_.Sparse2928.saltQ (sk.extractLsb' 0 128) m))
    let found:=SignDigestSearch.scan answer m random (i+1) 0 fuel
    ∃ k c t, Trace Images.signImage answer i input k c (1+found.2) (1+found.2) t ∧ k≤28000+690*found.2 ∧
      c≤28000+690*found.2 ∧ found.2≤fuel ∧ CarryPost t sk random found.1 := by
  intro input random found
  obtain ⟨k,c,s,init,ki,ci,pre,sk0,ret,outptr,raw,fields0⟩:=prepared
  obtain ⟨q,e,v,hash,q1,e1,atLoop,regs,src,zero,ctr,table,f⟩:=SignSalt.issue answer i s sk m pre
  obtain ⟨k',c',t,tr,kb,cb,limit,pf,neighbor,res⟩:=SignDigestSearch.driver_carry answer m random fuel (i+1) 0 v
    full positive atLoop regs src table zero ctr
  change SignDigestSearch.Post t found.1 at res
  have whole:=(Trace.ordinary init hash).trans tr
  have cur:=SignDigestSearch.kept pf regs
  have fresh:=SignDigestSearch.sources pf src
  have skT:t.getReg .x18=0:=(pf.regs .x18 (by decide)).trans ((f.regs .x18 (by decide)).trans sk0)
  change k'≤8650+690*found.2 at kb
  change c'≤8650+690*found.2 at cb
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
    let u:=forest.res.toState t
    obtain ⟨call,result⟩:=enter_direct t sk random n co pc cur skT count fields fresh.salt0 fresh.salt1
      ((safe _ (by decide +kernel) (by decide +kernel) (by decide)).trans (raw 2))
      ((safe _ (by decide +kernel) (by decide +kernel) (by decide)).trans (raw 3))
      ((safe _ (by decide +kernel) (by decide +kernel) (by decide)).trans ret)
      ((safe _ (by decide +kernel) (by decide +kernel) (by decide)).trans outptr)
    have finalWord (a:Word) (ha:0xffdef0≤a.toNat) (during:SignDigestAttempt.outside a) (salting:SignSalt.outside a) (ne:a≠ctrAddr):
        u.getMem a=s.getMem a:=(high t a ha).trans (safe a during salting ne)
    have oldTab:=SignDigestSearch.table pf table
    have nonce (a:Fin 2):u.getMem (W (0xffe168+8*a.val))=random.extractLsb' (64*a.val) 64:=by
      fin_cases a
      · exact result.nonce0
      · exact result.nonce1
    refine ⟨_,_,u,whole.trans (Trace.ofSteps call),by omega,by omega,limit,result,
      ⟨rfl,(finalWord _ (by decide) (by decide) (by decide) (by decide)).trans fields0.ctrPtr,
       (finalWord _ (by decide) (by decide) (by decide) (by decide)).trans fields0.nodePtr,
       result.key0,result.key1,nonce,result.ctr,result.saveRA,result.saveOut,
       (finalWord _ (by decide) (by decide) (by decide) (by decide)).trans fields0.finalRa,
       fun a lower=>(high t a (by omega)).trans (oldTab a lower)⟩,?_⟩
    intro l
    by_cases z:l=0
    · subst l
      have uT:(u.getMem ctrAddr).extractLsb' 32 32=(t.getMem ctrAddr).extractLsb' 32 32:=congrArg (fun w:Word=>w.extractLsb' 32 32) (high t ctrAddr (by decide))
      have vS:(v.getMem ctrAddr).extractLsb' 32 32=(s.getMem ctrAddr).extractLsb' 32 32:=congrArg (fun w:Word=>w.extractLsb' 32 32) (f.mem ctrAddr (by decide))
      exact uT.trans (neighbor.trans (vS.trans (fields0.zero 0)))
    · let a:=alignToDword (SignWotsCall.addr l)
      have good:0xffdef0≤a.toNat ∧ SignDigestAttempt.outside a ∧ SignSalt.outside a ∧ a≠ctrAddr:=by
        clear * - l z;revert l;decide +kernel
      exact (congrArg (fun w:Word=>extractWord32 w (byteOffset (SignWotsCall.addr l)/4))
        (finalWord a good.1 good.2.1 good.2.2.1 good.2.2.2)).trans (fields0.zero l)
end ShrincsGolfCandidate.Sparse2928.SignForestEnter
#print axioms ShrincsGolfCandidate.Sparse2928.SignForestEnter.of_fuel_carry

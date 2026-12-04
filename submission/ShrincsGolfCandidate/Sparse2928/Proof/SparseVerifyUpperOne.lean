import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperControl
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyKeyFinish
namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open _root_.Sparse2928.Digits VerifyWotsDigitStep
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

def query (p:Wire.Decoded) (pos:Fin (2^36)) (l:Fin 4) (x:Node129):Query:=
  _root_.Sparse2928.wordQ l (leaf pos l).val (PublicVerify.counter p l) (tree pos l) (PublicVerify.flatten x)

def nextRoot (ans:Tape) (n:Nat) (p:Wire.Decoded) (pos:Fin (2^36)) (l:Fin 4) (a:BitVec 256):Node129:=
  VerifyUpperBody.output ans (n+1) p l (leaf pos l).val (tree pos l) (a.extractLsb' 0 64) (a.extractLsb' 64 64)

def result (ans:Tape) (n:Nat) (p:Wire.Decoded) (pos:Fin (2^36)) (l:Fin 4) (x:Node129):Option Node129:=
  let a:=ans n (query p pos l x)
  if wotsAccept l (a.extractLsb' 0 64) (a.extractLsb' 64 64) then some (nextRoot ans n p pos l a) else none

theorem eval_round (h:Hash) (n:Nat) (p:Wire.Decoded) (pos:Fin (2^36)) (l:Fin 4) (x:Node129):
    evalWithAnswerFn h (PublicVerify.upper p l (index pos l) x)=result (fun _=>h) n p pos l x :=
  VerifyUpperBody.upper h (n+1) p l (index pos l) x

private theorem narrow (ans:Tape) (n:Nat) (p:Wire.Decoded) (pos:Fin (2^36)) (l:Fin 4) (a:BitVec 256):
    (nextRoot ans n p pos l a).2.2=0:=by
  have posH:0<htH l:=(by decide +kernel :∀ l:Fin 4,0<htH l) l
  unfold nextRoot VerifyUpperBody.output
  generalize H:htH l=nh at posH ⊢
  cases nh with
  | zero=>omega
  | succ j=>
    unfold VerifyUpperClimb.root
    split
    · rfl
    · rename_i h;exfalso;omega

structure Returned (s:MachineState) (p:Wire.Decoded) (pk:PublicKey) (pos:Fin (2^36)) (l:Fin 4) (x:Node129):Prop where
  pc:s.pc=0x21ac
  history:Public s p pk
  regs:remaining s pos l
  value:VerifyForestClose.Stored s x

def stepBound (l:Fin 4):Nat:=3079+28*htL l+17*htTargetSum l+40*htH l
def cycleBound (l:Fin 4):Nat:=4111+28*htL l+146*htTargetSum l+169*htH l
def rate (b:Bool) (l:Fin 4):Nat:=1+(htTargetSum l+((if b then 6 else 1)+htH l))

theorem one (ans:Tape) (idx:Nat) (s:MachineState) (p:Wire.Decoded) (pk:PublicKey) (pos:Fin (2^36))
    (l:Fin 4) (root:Node129) (h:State s p pk pos l root):
    let out:=result ans idx p pos l root
    ∃ k c t,Trace Images.verifyImage ans idx s k c (if out.isSome then rate true l else 1)
        (if out.isSome then rate false l else 1) t ∧ k≤stepBound l ∧ c≤cycleBound l ∧
      match out with
      | none=> t.pc=0x22c8 ∧ t.getReg .x10=0 ∧ VerifyTail.Return t
      | some cur=>Returned t p pk pos l cur :=by
  intro out
  let target:=leaf pos l
  let addr:=tree pos l
  let a:=ans idx (query p pos l root)
  let lo:=a.extractLsb' 0 64
  let hi:=a.extractLsb' 64 64
  let u:=(dispatch l).toState s
  obtain ⟨pu,raU,pubU,remU,arg⟩:=issue s p pk pos l root h
  have small:(low target).toNat=target.val:=(by decide +kernel :∀ j:Fin 1024,(low j).toNat=j.val) target
  have counter:(ctr p l).toNat=PublicVerify.counter p l:=Nat.mod_eq_of_lt (counterBound p l)
  obtain ⟨n0,c0,v,challenge,k0,b0,pcV,spV,status,saved,fr,digs⟩:=
    VerifyWotsWord.run ans idx u l (low target) (ctr p l) addr root arg raU pubU.data
  rw [small,counter] at status digs
  have status':v.getReg .x10=if wotsAccept l lo hi then 1 else 0:=status
  have remV:=moveRemaining remU saved
  have pubV:Public v p pk:=pubU.move spV ((saved _ (by decide)).trans pubU.pkReg)
    (fun aa b=>fr aa (by unfold stackSafe at b;omega))
  have start:=Trace.ordinary pu challenge
  cases ok:wotsAccept l lo hi with
  | false=>
    have bad:out=none:=by change (if wotsAccept l lo hi then _ else _)=_;rw [ok];rfl
    rw [bad]
    obtain ⟨p1,pc1,r1,sv⟩:=rejected v pcV (by simpa [ok] using status') pubV.returnState
    have tr:=start.trans (Trace.ofSteps p1)
    exact ⟨_,_,_,tr,by unfold stepBound;omega,by unfold cycleBound;omega,pc1,r1,sv⟩
  | true=>
    let new:=nextRoot ans idx p pos l a
    have ok':out=some new:=by change (if wotsAccept l lo hi then _ else _)=_;rw [ok];rfl
    rw [ok']
    let w:=setup.res.toState v
    obtain ⟨pw,input,pubW,remW⟩:=accepted v p pk pos l lo hi pcV (by simpa [ok] using status') pubV remV (digs ok)
    obtain ⟨k1,c1,t,path,k1B,c1B,f⟩:=VerifyVtree.run ans (idx+1) w p l target addr lo hi input
    have eq:=VerifyUpperGather.total l lo hi ok
    rw [eq] at path k1B c1B
    have prep:=start.trans (Trace.ofSteps pw)
    have tr:=prep.trans path
    have pubT:Public t p pk:=pubW.move f.stack ((f.regs .x8 1136 rfl).trans pubW.pkReg)
      (fun aa b=>f.mem aa (by unfold stackSafe at b;omega) (by unfold stackSafe at b;omega))
    have remT:remaining t pos l:=by
      rcases remW with ⟨ly,tr,lf,co,tab,no,re,off,on,ht,len⟩
      exact ⟨(f.regs .x18 1120 rfl).trans ly,(f.regs .x19 1112 rfl).trans tr,(f.regs .x9 1128 rfl).trans lf,
       (f.regs .x20 1104 rfl).trans co,(f.regs .x21 1096 rfl).trans tab,(f.regs .x22 1088 rfl).trans no,
       (f.regs .x23 1080 rfl).trans re,(f.regs .x24 1072 rfl).trans off,(f.regs .x25 1064 rfl).trans on,
       (f.passthrough .x26 (.inl rfl)).trans ht,(f.passthrough .x27 (.inr rfl)).trans len⟩
    refine ⟨_,_,_,tr,by unfold stepBound;omega,by unfold cycleBound;omega,⟨f.pc,pubT,remT,f.lo,f.hi,?_⟩⟩
    change t.getMem 0xffeaf8=topBit64 (nextRoot ans idx p pos l a).2.2
    rw [narrow];exact f.top

end ShrincsGolfCandidate.Sparse2928.VerifyUpperLoop
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyUpperLoop.one

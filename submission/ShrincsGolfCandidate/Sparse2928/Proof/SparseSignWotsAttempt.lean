import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWotsWord
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWotsCall
namespace ShrincsGolfCandidate.Sparse2928.SignWotsAttempt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
open _root_.Sparse2928.Digits SignWotsCall
set_option maxRecDepth 16000
set_option maxHeartbeats 700000

def q (l : Fin 4) (lf : BitVec 12) (tree : Word) (root : Node129) (n : Nat) :=
  _root_.Sparse2928.wordQ l lf.toNat n tree (PublicVerify.flatten root)
def slots (s : MachineState) (l : Fin 4) (digits : Fin (htL l)→Nat) :=
  ∀ j:Fin (htL l), s.getWord32 (SignWotsBodies.slot j.val) = (W (digits j)).truncate 32
theorem near : ∀ l:Fin 4,safe (alignToDword (addr l)) ∧ safe (alignToDword (neighbor l)) := by decide +kernel

theorem attempt (answer:Tape) (i : Nat) (s : MachineState) (l : Fin 4) (lf : BitVec 12) (tree : Word)
    (root:Node129) (n:Nat) (pc:s.pc=0x2a18) (regs:Registers s l lf tree) (source:Source s root)
    (data:SignDecodeData.Present s) (atN:s.getReg .x14=W n) (cnt:ctr s l n) (under:n<cap l) :
    let a:=answer i (q l lf tree root n)
    ∃ k c t,Trace Images.signImage answer i s k c 1 1 t ∧ k≤368 ∧ c≤617 ∧ t.pc=0x2a4c ∧
      Registers t l lf tree ∧ ctr t l n ∧ Frame s t l ∧
      t.getReg .x10=(if (PublicSign.readDigits l a).isSome then 1 else 0) ∧
      ∀ ds,PublicSign.readDigits l a=some ds → slots t l ds := by
  intro a
  have capLim:=caps l
  have small:n<2^24:=by omega
  obtain ⟨v,entry,rin,ra,kept0,f0⟩:=SignWotsCall.run s l lf tree root n pc regs source atN small
  have tab:SignDecodeData.Present v:=fun ad h=>(f0 ad (Or.inr (by omega))).trans (data ad h)
  obtain ⟨k,c,t,op,kb,cb,done,stack,value,saved,f,pass⟩:=
    SignWotsWord.run answer i v l lf (BitVec.ofNat 24 n) tree root rin ra tab
  have cv:(BitVec.ofNat 24 n).toNat=n:=Nat.mod_eq_of_lt small
  rw [cv] at value pass
  have eq (ad:Word) (outside:safe ad):t.getMem ad=s.getMem ad :=
    (f ad ⟨outside.1,by rcases outside.2 with h|h;exact Or.inl (by omega);exact Or.inr h⟩).trans (f0 ad (by rcases outside.2 with h|h;exact Or.inl h;exact Or.inr (by omega)))
  have f32 (x : Word) (ss:safe (alignToDword x)) : t.getWord32 x=s.getWord32 x :=
    congrArg (fun z=>extractWord32 z (byteOffset x/4)) (eq _ ss)
  have base : Frame s t l:=⟨SignWotsFrame.trans kept0 saved,f32 _ (near l).2,fun ad h _=>eq ad h⟩
  refine ⟨_,_,t,Trace.ordinary entry op,by omega,by omega,done,kept base regs stack,(f32 _ (near l).1).trans cnt,base,?_,?_⟩
  · change t.getReg .x10=(if (if wotsAccept l (a.extractLsb' 0 64) (a.extractLsb' 64 64) then _ else none).isSome then 1 else 0)
    cases ev:wotsAccept l (a.extractLsb' 0 64) (a.extractLsb' 64 64)
    all_goals change t.getReg .x10=(if wotsAccept l (a.extractLsb' 0 64) (a.extractLsb' 64 64) then 1 else 0) at value
    all_goals rw [ev] at value;exact value
  · intro ds h
    dsimp only [PublicSign.readDigits] at h
    split at h
    next ok=>injection h with e;subst ds;exact pass ok
    next=>contradiction
end ShrincsGolfCandidate.Sparse2928.SignWotsAttempt
#print axioms ShrincsGolfCandidate.Sparse2928.SignWotsAttempt.attempt

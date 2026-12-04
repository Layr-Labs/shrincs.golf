import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestCrown
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestOuter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks VerifyForestPairs
open VerifyForestBoundary (Record savedOffset callerSP)
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

def lanes : Nat → Nat → List (Fin 6)
  | 0,_=>[]
  | n+1,j=>if h:j<6 then ⟨j,h⟩::lanes n (j+1) else []

def parents (i : Fin 64) (addr : Word) (sib : Fin 6 → Node129) (cur : Node129) (js : List (Fin 6)) :=
  js.foldlM (fun own j=>PublicVerify.parent 6 0 (index i j) j.val addr own (sib j)) cur

theorem fixedOne (h : Hash) (i : Fin 64) (j : Fin 6) (addr : Word) (cur sib : Node129) :
    evalWithAnswerFn h (PublicVerify.parent 6 0 (index i j) j.val addr cur sib)=
      Frames.asWide (loNode (h (pairQ j i addr cur sib))) := by
  have order : PublicVerify.ordered (index i j) cur sib =
      (first (parity i j) cur sib,second (parity i j) cur sib) := by
    by_cases e:index i j%2=0 <;> simp [PublicVerify.ordered,parity,first,second,e]
  unfold PublicVerify.parent
  rw [order]
  rfl

theorem eval_lanes (h : Hash) (i : Fin 64) (addr : Word) (sib : Fin 6 → Node129)
    (fuel j n : Nat) (cur : Node129) :
    evalWithAnswerFn h (parents i addr sib cur (lanes fuel j))=onTape (fun _=>h) i addr sib fuel j n cur := by
  induction fuel generalizing j n cur with
  | zero => rfl
  | succ f ih =>
    by_cases jl:j<6
    · simp only [lanes,onTape,dif_pos jl,parents,List.foldlM_cons,evalWithAnswerFn_bind]
      rw [fixedOne];exact ih (j+1) (n+1) _
    · simp only [lanes,onTape,dif_neg jl];rfl

theorem preservesRecord {caller s t} (r:Record caller s) (keep:∀a:Word,keepMem a→t.getMem a=s.getMem a) :
    Record caller t := by
  constructor
  intro k n off
  have mem:keepMem (sp+BitVec.ofNat 64 n) := by
    cases k <;> simp [savedOffset] at off <;> subst n <;> unfold keepMem <;> decide
  exact (keep _ mem).trans (r.saved k n off)

theorem finish (h : Hash) (caller s : MachineState) (cur : Node129) (i : Fin 64) (addr : Word)
    (sib : Fin 6 → Node129) (n : Nat) (pc : s.pc=0x1b80) (stack : s.getReg .x2=sp)
    (out : s.getReg .x19=result) (rd:s.getReg .x18=reader) (sig:s.getMem (sp+8)=signature)
    (lo:s.getMem result=cur.1) (hi:s.getMem (result+8)=cur.2.1) (bit:s.getMem (result+16)=topBit64 cur.2.2)
    (d:Data s i addr sib) (rec:Record caller s) (ret:caller.getReg .x1=0x2110) :
    let node:=evalWithAnswerFn h (parents i addr sib cur (List.finRange 6))
    ∃ t k c,Trace Images.verifyImage (fun _=>h) n s k c 6 6 t ∧ k≤292 ∧ c≤1066 ∧
      t.pc=0x2110 ∧ t.getReg .x2=callerSP ∧ t.getMem result=node.1 ∧ t.getMem (result+8)=node.2.1 ∧
      t.getMem (result+16)=0 ∧ (∀ k n,savedOffset k=some n→t.getReg k=caller.getReg k) ∧
      (∀ a:Word,keepMem a→(a.toNat<result.toNat ∨ result.toNat+24≤a.toNat)→t.getMem a=s.getMem a) := by
  intro node
  obtain ⟨p,start,preserve⟩:=beginRun s cur pc stack out rd sig lo hi bit
  have startData:=d.preserve (fun a _=>preserve a)
  obtain ⟨t,k,c,tr,kb,cb,done,keeps⟩:=run (fun _=>h) i addr sib 6 0 n _ cur (by decide) start startData
  have origin : ∀ a,keepMem a→t.getMem a=s.getMem a := fun a ha=>(keeps a ha).trans (preserve a)
  have doneRec:=preservesRecord rec origin
  obtain ⟨endTr,rpc,rsp,nlo,nhi,nb,nreg,nmem⟩:=VerifyForestBoundary.exit_steps caller t done.pc done.stack done.output doneRec ret
  have eq:node=onTape (fun _=>h) i addr sib 6 0 n cur := by
    change evalWithAnswerFn h (parents i addr sib cur (List.finRange 6))=_
    rw [show List.finRange 6=lanes 6 0 by decide +kernel];exact eval_lanes h i addr sib 6 0 n cur
  refine ⟨_,_,_,(Trace.ordinary p tr).trans (Trace.ofSteps endTr),by omega,by omega,rpc,rsp,?_,?_,nb,nreg,
    fun a h1 h2=>(nmem a h2).trans (origin a h1)⟩
  · rw [eq];exact nlo.trans done.low
  · rw [eq];exact nhi.trans done.high

end ShrincsGolfCandidate.Sparse2928.VerifyForestOuter
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyForestOuter.finish

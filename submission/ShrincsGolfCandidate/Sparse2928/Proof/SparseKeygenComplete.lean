import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenReduce
import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenReturn
import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenCost
namespace ShrincsGolfCandidate.Sparse2928.KeygenComplete
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
set_option maxHeartbeats 850000
set_option maxRecDepth 16000

def seedRow (answer : Tape) (i : Nat) (sk : SecretKey) (j : Nat) : Node :=
  if h:j<256 then KeygenAllLeaves.leaves answer i sk ⟨j,h⟩ else (0,0)
def rootOn (answer : Tape) (i : Nat) (sk : SecretKey) :=
  KeygenReduce.parentRow answer (i+363776) (seedRow answer i sk) 8 0

theorem root_const (h : Hash) (i : Nat) (sk : SecretKey) : rootOn (fun _ => h) i sk=Frames.topNode h sk 8 0 := by
  have all (l : Nat) (hl : l≤8) (j : Nat) (hj : j<KeygenLevels.count l) :
      KeygenReduce.parentRow (fun _ => h) (i+363776) (seedRow (fun _ => h) i sk) l j=Frames.topNode h sk l j := by
    induction l generalizing j with
    | zero =>
      change j<256 at hj
      change seedRow _ _ _ j=Frames.topLeaf h sk j
      rw [seedRow,dif_pos hj];exact KeygenAllLeaves.fixed h i sk ⟨j,hj⟩
    | succ n ih =>
      have double (l : Fin 8) : KeygenLevels.count l.val=2*KeygenLevels.count (l.val+1) := by revert l;decide +kernel
      have d:=double ⟨n,by omega⟩
      change KeygenLevels.count n=2*KeygenLevels.count (n+1) at d
      unfold KeygenReduce.parentRow Frames.topNode
      unfold KeygenPairRound.combine
      rw [ih (by omega) (2*j) (by omega),ih (by omega) (2*j+1) (by omega)]
  exact all 8 (by decide) 0 (by decide +kernel)

theorem trace (answer : Tape) (i : Nat) (sk : SecretKey) :
    ∃ k c t,Trace Images.keygenImage answer i (KeygenLoader.loaded sk) k c 365311 364031 t ∧
      k≤11600000 ∧ c≤66200000 ∧ fetch Images.keygenImage t=some (.base .ECALL) ∧
      t.getReg .x5=1 ∧ t.getReg .x10=0 ∧
      readOutput Images.submission.sizes Images.submission.layout .keygen t=Spec.packNode16 (rootOn answer i sk) := by
  obtain ⟨s,k,c,v,tr,hk,hc,row,pc,sp,buf,tree,env⟩:=KeygenInit.generated answer i sk
  obtain ⟨u,prepared,level,mem⟩:=KeygenLevels.beginTree v pc sp buf tree row.counter env
  have initial : KeygenReduce.Nodes u 256 (seedRow answer i sk) := by
    intro j hj k;unfold seedRow;rw [dif_pos hj]
    exact (mem _).trans (row.words ⟨j,hj⟩ hj k)
  obtain ⟨w,reduced,last,nodes⟩:=KeygenReduce.run answer (i+363776) u _ level initial 8 (by decide)
  have root (k : Fin 3) :=nodes 0 (by decide +kernel) k
  obtain ⟨f,t,output,fn,halt,svc,exit,result⟩:=KeygenReturn.run w (rootOn answer i sk) last.pc last.common (root 0) (root 1)
  have sequence:=tr.trans ((Trace.ordinary prepared reduced).trans (Trace.ofSteps output))
  have offsets : KeygenReduce.offset 8=255 :=by decide +kernel
  refine ⟨_,_,t,sequence.costs rfl rfl (by rw [offsets]) (by rw [offsets]),
    by rw [offsets];omega,by rw [offsets];omega,halt,svc,exit,result⟩

theorem summary (h : Hash) (sk : SecretKey) :
    let p:=Images.submission.run .keygen sk
    (evalWithAnswerFn h p).output=some (evalWithAnswerFn h (PublicKeygen.keygen sk)) ∧
    (evalWithAnswerFn h p).compressions=365311 ∧ Spec.hashCalls h p=364031 ∧
    (evalWithAnswerFn h p).cycles≤66200001 := by
  obtain ⟨k,c,t,path,hk,hc,ecall,service,exit,result⟩:=trace (fun _=>h) 0 sk
  let fuel:=CYCLE_LIMIT-k-1
  have enough : fuel+1+k=CYCLE_LIMIT := by unfold fuel CYCLE_LIMIT;omega
  have halted:=execute_halt fuel ecall service
  rw [if_pos exit] at halted
  have ev:=path.evaluate (fuel+1)
  rw [enough,halted] at ev
  dsimp only
  unfold Submission.run
  simp only [evalWithAnswerFn_bind,Spec.hashCalls_bind]
  change evalWithAnswerFn h (execute (Images.submission.image .keygen) CYCLE_LIMIT (initialState Images.submission .keygen sk))=_ ∧
    Spec.hashCalls h (execute (Images.submission.image .keygen) CYCLE_LIMIT (initialState Images.submission .keygen sk))=_ at ev
  rw [ev.1,ev.2]
  refine ⟨?_,rfl,?_,?_⟩
  · change some (readOutput Images.submission.sizes Images.submission.layout .keygen t)=_
    rw [result,root_const,PublicKeygen.eval_keygen];rfl
  · simp [Spec.hashCalls_pure]
  · change c+1≤66200001;omega
theorem bounded (sk : SecretKey) : Spec.AllQueriesBounded (Images.submission.run .keygen sk) := by
  unfold Submission.run
  apply Spec.allQueriesBounded_bind _ (fun _=>Spec.allQueriesBounded_pure _)
  apply allQueriesBounded_of_tapes _ 0
  intro answer
  obtain ⟨k,c,t,path,hk,_,halt,svc,_,_⟩:=trace answer 0 sk
  let fuel:=CYCLE_LIMIT-k-1
  have enough : fuel+1+k=CYCLE_LIMIT :=by unfold fuel CYCLE_LIMIT;omega
  rw [←enough]
  apply path.boundedOn
  rw [execute_halt fuel halt svc];rfl

/-- Key generation neither reads nor writes the signature buffer: the same facts hold for the
    submission with the transmitted signature size. -/
theorem publicSummary (h : Hash) (sk : SecretKey) :
    let p:=Images.publicSubmission.run .keygen sk
    (evalWithAnswerFn h p).output=some (evalWithAnswerFn h (PublicKeygen.keygen sk)) ∧
    (evalWithAnswerFn h p).compressions=365311 ∧ Spec.hashCalls h p=364031 ∧
    (evalWithAnswerFn h p).cycles≤66200001 := summary h sk

theorem publicBounded (sk : SecretKey) :
    Spec.AllQueriesBounded (Images.publicSubmission.run .keygen sk) := bounded sk

end ShrincsGolfCandidate.Sparse2928.KeygenComplete
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenComplete.trace
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenComplete.summary
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenComplete.bounded
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenComplete.publicSummary
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenComplete.publicBounded

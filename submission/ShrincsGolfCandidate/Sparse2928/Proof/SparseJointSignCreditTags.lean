import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointSignCredit
namespace ShrincsGolfCandidate.Sparse2928.SignCredit
open ShrincsGolf V3 V3.Requests JointSecurity PublicSign PublicVerify
set_option maxHeartbeats 380000
set_option maxRecDepth 9000

theorem word_addresses (h:Hash)(q:Nat→Query)(l:Fin 4)(fuel i:Nat)(x:Query)(mem:x∈wordCalls h q l fuel i):
    ∃ j : Nat, i ≤ j ∧ j < (i + fuel) ∧ x = q j:=by
  induction fuel generalizing i with
  | zero=>simp [wordCalls] at mem
  | succ n ih=>
    rw [wordCalls,List.mem_cons] at mem
    rcases mem with e | tail
    · exact ⟨i,Nat.le_refl _,by omega,e⟩
    · cases hit:readDigits l (h (q i)) with
      | some d=>simp [hit] at tail
      | none=>rw [hit] at tail;obtain ⟨j,lo,hi,e⟩:=ih (i+1) tail;exact ⟨j,by omega,by omega,e⟩

theorem layers_tag (h:Hash)(sk:SecretKey)(p:Position)(ls:List (Fin 4))(a:Option Acc)(x:Query)(mem:x∈layerCalls h sk p ls a):
    _root_.Sparse2928.tag x=4:=by
  induction ls generalizing a with
  | nil=>simp [layerCalls] at mem
  | cons l ls ih=>
    cases a with
    | none=>simp [layerCalls] at mem
    | some a=>
      rw [layerCalls,List.mem_append] at mem
      rcases mem with one|tail
      · obtain ⟨j,_,_,eq⟩:=word_addresses _ _ _ _ _ _ one
        rw [eq];exact (_root_.Sparse2928.word_domain l (UpperSecurity.rowLeaf p l) j (UpperSecurity.rowTree p l) (flatten a.current)).1
      · exact ih _ tail

theorem charged_tag (h:Hash)(sk:SecretKey)(choice:Option (Nat×SampleTape.Fields))(x:Query)(mem:x∈charged h sk choice):
    _root_.Sparse2928.tag x=4:=by
  cases choice with
  | none=>simp [charged] at mem
  | some z=>rcases z with ⟨n,t⟩;exact layers_tag h sk t.1 _ _ x mem

theorem charged_not_secret (h:Hash)(sk:SecretKey)(choice:Option (Nat×SampleTape.Fields))(x:Query)(mem:x∈charged h sk choice):
    ¬UpperSecurity.SecretHit sk x:=by
  have ht:=charged_tag h sk choice x mem
  intro key
  rcases key with first|second
  · obtain ⟨_,other⟩:=first
    omega
  · obtain ⟨_,other⟩:=second
    omega
end ShrincsGolfCandidate.Sparse2928.SignCredit
#print axioms ShrincsGolfCandidate.Sparse2928.SignCredit.charged_tag

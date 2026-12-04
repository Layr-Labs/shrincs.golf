import ShrincsGolfCandidate.Sparse2928.Proof.SparseWordPrefix

namespace ShrincsGolfCandidate.Sparse2928.WordSecurity
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3.Requests
open scoped ENNReal
set_option maxHeartbeats 450000
set_option maxRecDepth 7600
attribute [local instance] Classical.propDecidable

attribute [local irreducible] V3.SecTransfer.footprint
private theorem mem_eq (x y : Query) (s : Finset Query) (h : x=y) (m : y∈s) : x∈s := h.symm ▸ m

open private tail_mem head_mem from ShrincsGolfCandidate.V3.SecTransfer in
theorem footprint_trace {α : Type} (h : Hash) (p : OracleComp World α) (z : α×List Query)
    (ran : z∈support (trace h p)) (q : Query) (mem : q∈z.2) : q∈V3.SecTransfer.footprint p := by
  induction p using OracleComp.inductionOn generalizing z with
  | pure a=>have e:z=(a,[]):=by simpa only [trace,construct_pure,mem_support_pure_iff] using ran
            rw [e] at mem;cases mem
  | query_bind next k ih=>
    simp only [trace,construct_query_bind,mem_support_bind_iff,support_map] at ran
    obtain ⟨x,_,y,inside,rfl⟩:=ran
    rcases next with coin|read
    · exact tail_mem (.inl coin) k x (ih x y inside mem)
    · change q∈read::y.2 at mem
      have choices : q=read ∨ q∈y.2:=List.mem_cons.mp mem
      have first:=head_mem read k
      exact choices.elim (fun e=>mem_eq q read _ e first) (fun later=>tail_mem (.inr read) k x (ih x y inside later))

theorem single_fee (e : Finset Query) (q : Query) :
    (∑d:e,if d.val=q then rate d.val else 0)≤rate q := by
  classical
  by_cases yes:q∈e
  · let k : e:=⟨q,yes⟩
    have same (d : e) : (if d.val=q then rate d.val else 0)=(if d=k then rate q else 0) := by
      by_cases eq:d=k
      · subst d;simp [k]
      · simp [eq,show d.val≠q from fun v=>eq (Subtype.ext v)]
    simp_rw [same]
    simp
  · have all (d : e) : d.val≠q:=fun eq=>yes (eq ▸ d.property)
    simp [all]

theorem fee_le_trace (e : Finset Query) (qs : List Query) :
    (∑d:e,if d.val∈qs then rate d.val else 0)≤(qs.map rate).sum := by
  classical
  induction qs with
  | nil=>simp
  | cons q qs ih=>
    have per (d : e) : (if d.val∈q::qs then rate d.val else 0)≤
        (if d.val=q then rate d.val else 0)+(if d.val∈qs then rate d.val else 0) := by
      by_cases a:d.val=q <;> by_cases b:d.val∈qs <;> simp [a,b]
    have bound:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>per i)
    rw [Finset.sum_add_distrib] at bound
    exact bound.trans (add_le_add (single_fee e q) ih)

def tag4count (qs : List Query) : Nat := (qs.filter (fun q=>decide (_root_.Sparse2928.tag q=4))).length

theorem by_tag (qs : List Query) : (qs.map rate).sum=(tag4count qs:ENNReal)*V3.BlindCore.risk := by
  induction qs with
  | nil=>simp [tag4count]
  | cons q qs ih=>
    by_cases yes:_root_.Sparse2928.tag q=4
    · have n : tag4count (q::qs)=tag4count qs+1 := by simp [tag4count,yes]
      rw [List.map_cons,List.sum_cons,ih,n,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact add_comm _ _
        |>.trans (by rw [rate,if_pos yes])
    · have n : tag4count (q::qs)=tag4count qs := by simp [tag4count,yes]
      rw [List.map_cons,List.sum_cons,ih,n,rate,if_neg yes,zero_add]

theorem support_scoped {α : Type} (E : Finset Query) (p : OracleComp World α) (Eok : V3.SecTransfer.footprint p⊆E)
    (out : Hash×(α×List Query)) (ran : out∈support (eagerTrace E p)) :
    ∀q∈out.2.2,q∈E := by
  simp only [eagerTrace,mem_support_bind_iff,support_map] at ran
  obtain ⟨w,_,z,yes,rfl⟩:=ran
  intro q mem;exact Eok (footprint_trace _ p z yes q mem)

/-- All fresh, repeated, signer and verifier ODIG reads in the actual Q-call prefix:
the charge is exactly one 128-bit target factor per tagged physical call, expressed
in the same experiment as the tag-zero and MDIG invoices. -/
theorem word_budget {α : Type} (E : Finset Query) (p : OracleComp World α) (sk : SecretKey) (n : Nat)
    (scope : V3.SecTransfer.footprint p⊆E) :
    Pr[fun z=>∃q∈z.2.2.take n,UpperSecurity.WordThreat z.1 sk q | eagerTrace E p] ≤
      expectedValue (eagerTrace E p) (fun z=>(tag4count (z.2.2.take n):ENNReal)*V3.BlindCore.risk) := by
  refine (probEvent_mono (fun z hz threat=>?_)).trans ((distinct_prefix E sk p n).trans ?_)
  · obtain ⟨q,mem,hit⟩:=threat
    exact ⟨⟨q,support_scoped E p scope z hz q (List.mem_of_mem_take mem)⟩,mem,hit⟩
  · apply expectedValue_mono;intro z
    exact (fee_le_trace E _).trans_eq (by_tag _)

theorem winning_word_budget {α : Type} (E : Finset Query) (p : OracleComp World α) (sk : SecretKey) (n : Nat)
    (scope : V3.SecTransfer.footprint p⊆E) :
    Pr[fun z=>z.2.2.length≤n ∧ ∃q∈z.2.2,UpperSecurity.WordThreat z.1 sk q | eagerTrace E p] ≤
      expectedValue (eagerTrace E p) (fun z=>(tag4count (z.2.2.take n):ENNReal)*V3.BlindCore.risk) := by
  exact (probEvent_mono'' (fun z h=>by simpa only [List.take_of_length_le h.1] using h.2)).trans (word_budget E p sk n scope)

end ShrincsGolfCandidate.Sparse2928.WordSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.WordSecurity.word_budget
#print axioms ShrincsGolfCandidate.Sparse2928.WordSecurity.winning_word_budget

import ShrincsGolfCandidate.Sparse2928.Proof.SparseSaltLedger
namespace ShrincsGolfCandidate.V3.SparseAdvance

open ShrincsGolf Requests SecCodec Spec BgsCode OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

open private pending settle from ShrincsGolfCandidate.Sparse2928.Proof.SparseAdvanceBase
open private expectedValue_bind expectedValue_pure expectedValue_const from ShrincsGolfCandidate.V3.BlindCore
open private debt mark rate escrow balance from ShrincsGolfCandidate.Sparse2928.Proof.SparseSaltLedger

noncomputable def selectivePort : SparseSalt.Ledger.Port State where
  answer:=programmed
  freshRaw s q:=(s.cache q).isNone
  freshSign s m:=(s.signed m).isNone
  rawLaw:=by
    intro s q fresh _
    have empty:s.cache q=none:=Option.isNone_iff_eq_none.mp fresh
    simp only [programmed,ordinary,StateT.run,raw,randomOracle.run_eq,empty,Functor.map_map,
      probEvent_map,probEvent_bind_eq_expectedValue,Function.comp_def,probEvent_pure]
    change Pr[fun z=>SparseSalt.gate z.1=true | (HashSpec.randomOracle q).run s.cache]≤_
    rw [randomOracle.run_eq,empty]
    simp only [probEvent_bind_eq_expectedValue,probEvent_pure,expectedValue_ite_one]
    exact SparseSalt.gate_probability.le
  signLaw:=by
    intro s m fresh qs
    have empty:s.signed m=none:=Option.isNone_iff_eq_none.mp fresh
    simp only [programmed,StateT.run,signFrom,empty,Functor.map_map,probEvent_map,Function.comp_def,effective_fst]
    change Pr[(fun x:BitVec 256=>∃q∈qs,Matches m (SparseSalt.nodeOfSalt (SparseSalt.saltOf x)) q) ∘ Prod.fst | draw]≤_
    rw [←probEvent_map,←probEvent_evalSPMF,draw_randomizer,probEvent_evalSPMF]
    exact SparseSalt.salt_trace _ _

private def Covers (s:State) (qs:List Query):Prop :=
  ∀ m,s.signed m=none→∀ q r a,Matches m r q→s.cache q=some a→SparseSalt.gate a=true→q∈qs

private theorem covers_initial : Covers initial []:=by simp [Covers,initial]

private theorem install_covers {s:State} {qs:List Query} (h:Covers s qs)
    (m:Message) (r:Row):Covers (install s m r) (settle m qs):=by
  intro n fresh q v a matched seen good
  have ne:n≠m:=by rintro rfl;simp [install] at fresh
  have old:s.signed n=none:=by simpa only [install,Function.update_of_ne ne] using fresh
  have miss:programmedAnswer m r q=none:=by
    cases eq:programmedAnswer m r q with
    | none=>rfl
    | some _=>exact (ne (matches_message matched (programmedAnswer_address eq))).elim
  rw [install_cache,miss,Option.none_or] at seen
  simp only [settle,List.mem_filter,Bool.not_eq_true',decide_eq_false_iff_not]
  refine ⟨h _ old q v a matched seen good,?_⟩
  rintro ⟨c,w,whereq⟩
  exact ne (matches_message matched (show Matches m w q from ⟨c,whereq⟩))

private theorem raw_covers {s:State} {qs:List Query} (h:Covers s qs) (q:Query)
    (out:BitVec 256×State) (run:out∈support (raw q s)):
    Covers out.2 (debt selectivePort s qs (.inl (.inr q)) out.1):=by
  rw [raw,support_map] at run
  obtain ⟨⟨v,c⟩,ran,rfl⟩:=run
  rw [randomOracle.run_eq] at ran
  cases memo:s.cache q with
  | some prev=>
    simp only [memo,mem_support_pure_iff,Prod.mk.injEq] at ran
    obtain ⟨rfl,rfl⟩:=ran
    simpa [debt,selectivePort,memo] using h
  | none=>
    simp only [memo,mem_support_bind_iff,mem_support_pure_iff,Prod.mk.injEq] at ran
    obtain ⟨v,_,rfl,rfl⟩:=ran
    intro m unsigned qr rr a matched seen good
    by_cases eq:qr=q
    · subst qr
      have va:v=a:=Option.some.inj ((QueryCache.cacheQuery_self s.cache q v).symm.trans seen)
      have tag:_root_.Sparse2928.tag q=3:=by obtain ⟨ctr,rfl⟩:=matched;exact _root_.Sparse2928.digest_domain ..
      simp [debt,selectivePort,memo,tag,va,good]
    · have old:s.cache qr=some a:=by
        change s.cache.cacheQuery q v qr=some a at seen
        rwa [QueryCache.cacheQuery_of_ne _ _ eq] at seen
      have member:=h m unsigned qr rr a matched old good
      change qr ∈ (if selectivePort.freshRaw s q && (_root_.Sparse2928.tag q==3) && SparseSalt.gate v then q::qs else qs)
      split
      · exact List.mem_cons_of_mem _ member
      · exact member

private def probes : TapeSpec.Domain → List Query
  | .inl (.inr q) => [q]
  | _ => []

private def AdvanceMark (s : SparseAdvance.State) :
    (q : TapeSpec.Domain) → TapeSpec.Range q → Prop
  | .inr m, r => s.signed m = none ∧ SparseAdvance.advance s m r
  | _, _ => False

private theorem advance_covers (s:State) (qs:List Query) (h:Covers s qs)
    (q:TapeSpec.Domain) (out:TapeSpec.Range q×State) (run:out∈support ((programmed q).run s)):
    Covers out.2 (debt selectivePort s qs q out.1):=by
  cases q with
  | inl w=>cases w with
    | inl n=>
      simp only [programmed,ordinary,StateT.run,support_map] at run
      obtain ⟨_,_,rfl⟩:=run;exact h
    | inr q=>exact raw_covers h _ _ run
  | inr m=>
    cases prev:s.signed m with
    | some r=>
      simp only [programmed,StateT.run,signFrom,prev,map_pure,mem_support_pure_iff] at run
      subst out;simpa [debt,selectivePort,prev] using h
    | none=>
      simp only [programmed,StateT.run,signFrom,prev,Functor.map_map,support_map] at run
      obtain ⟨r,_,rfl⟩:=run
      simpa [debt,selectivePort,prev,Function.comp_def] using install_covers h m (effective s m r)

private theorem mark_le (s:State) (qs:List Query) (h:Covers s qs)
    (q:TapeSpec.Domain) (v:TapeSpec.Range q) (flag:AdvanceMark s q v):
    mark selectivePort s qs q v:=by
  cases q with
  | inl w=>cases w <;> cases flag
  | inr m=>
    obtain ⟨fresh,q,matched,a,seen,good⟩:=flag
    refine ⟨by change (s.signed m).isNone=true;simp [fresh],q,?_,?_⟩
    · simp only [pending,List.mem_filter,decide_eq_true_eq]
      rcases matched with ⟨ctr,atq⟩
      exact ⟨h m fresh q (saltNode v.1) a ⟨ctr,atq⟩ seen good,ctr,saltNode v.1,atq⟩
    · rw [←SparseSalt.actual_salt];exact matched

structure AdvanceObserved (α : Type) where
  output : α
  state : SparseAdvance.State
  calls : List Query
  hit : Bool

noncomputable def advanceObserved {α : Type} (p : OracleComp TapeSpec α) :
    SparseAdvance.State → ProbComp (AdvanceObserved α) := by
  classical
  exact OracleComp.construct (fun a s => pure ⟨a, s, [], false⟩) (fun q _ rec s => do
    let (v, s') ← (programmed q).run s
    (fun z => {z with
      calls := probes q ++ z.calls
      hit := decide (AdvanceMark s q v) || z.hit}) <$> rec v s') p

private theorem advance_charge {α:Type} (p:OracleComp TapeSpec α) (s:State) (qs:List Query) (inv:Covers s qs):
    Pr[fun z=>z.hit=true | advanceObserved p s] ≤
      expectedValue (advanceObserved p s) (fun z=>(z.calls.map advanceRate).sum)+ escrow qs := by
  classical
  induction p using OracleComp.inductionOn generalizing s qs with
  | pure a=>simp [advanceObserved,construct_pure,expectedValue_pure]
  | query_bind q k ih=>
    let next:=(programmed q).run s
    let rest (x:TapeSpec.Range q×State):=advanceObserved (k x.1) x.2
    let upd (x:TapeSpec.Range q×State) (z:AdvanceObserved α):={z with
      calls:=probes q++z.calls,hit:=decide (AdvanceMark s q x.1)||z.hit}
    let bill (z:AdvanceObserved α):=(z.calls.map advanceRate).sum
    have ident:(probes q|>.map advanceRate).sum=rate q:=by cases q with
      | inl w=>cases w <;> simp [probes,rate]
      | inr m=>rfl
    change Pr[fun z=>z.hit=true | next >>=fun x=>upd x <$>rest x] ≤
      expectedValue (next >>=fun x=>upd x <$>rest x) bill + escrow qs
    rw [probEvent_bind_eq_expectedValue,expectedValue_bind]
    calc
      _ ≤ expectedValue next (fun x=>expectedValue (rest x) bill+escrow (debt selectivePort s qs q x.1)+
              if mark selectivePort s qs q x.1 then 1 else 0) := by
        apply expectedValue_mono_of_support;intro x hx
        rw [probEvent_map]
        by_cases hit:mark selectivePort s qs q x.1
        · simp only [hit,if_true];exact probEvent_le_one.trans le_add_self
        · have no:¬AdvanceMark s q x.1:=fun f=>hit (mark_le s qs inv q x.1 f)
          simp only [hit,if_false,add_zero,upd,Function.comp_def,no,decide_false,Bool.false_or]
          exact ih x.1 x.2 _ (advance_covers s qs inv q x hx)
      _ = expectedValue next (fun x=>expectedValue (rest x) bill)+
          (Pr[fun x=>mark selectivePort s qs q x.1 | next]+
            expectedValue next (fun x=>escrow (debt selectivePort s qs q x.1))) := by
        simp only [expectedValue_add,expectedValue_ite_one];ac_rfl
      _ ≤ expectedValue next (fun x=>expectedValue (rest x) bill)+(rate q+escrow qs) :=
        add_le_add le_rfl (balance selectivePort s qs q)
      _ = _ := by
        simp only [map_eq_pure_bind,expectedValue_bind,expectedValue_pure,upd,bill,List.map_append,
          List.sum_append,ident,expectedValue_add,expectedValue_const];ac_rfl

/-- The prior-digest event is paid for by the raw-query transcript. The
    ledger discharges each pending query at the signer's first use of its message. -/
theorem advance_monitor_bound {α : Type} (p : OracleComp TapeSpec α) :
    Pr[fun z => z.hit = true | advanceObserved p SparseAdvance.initial] ≤
      expectedValue (advanceObserved p SparseAdvance.initial) (fun z => (z.calls.map advanceRate).sum) := by
  simpa [escrow] using
    advance_charge p SparseAdvance.initial [] covers_initial

private theorem advanceObserved_query {α : Type} (q : TapeSpec.Domain)
    (k : TapeSpec.Range q → OracleComp TapeSpec α) (s : SparseAdvance.State) :
    advanceObserved ((TapeSpec.query q : OracleComp TapeSpec _) >>= k) s =
      ((programmed q).run s >>= fun x =>
        (fun z => {z with
          calls := probes q ++ z.calls
          hit := @decide (AdvanceMark s q x.1) (Classical.propDecidable _) || z.hit}) <$>
        advanceObserved (k x.1) x.2) := by
  simp only [advanceObserved, construct_query_bind]


end ShrincsGolfCandidate.V3.SparseAdvance

#print axioms ShrincsGolfCandidate.V3.SparseAdvance.advance_monitor_bound

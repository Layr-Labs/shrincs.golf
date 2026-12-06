import ShrincsGolfCandidate.Caps2833.Security.HmsgOrigin

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.HmsgBill
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest Logical PublicPlant Blind Issued ResidualCoins
open CacheWalk AdaptiveBalance JournalSalt
open scoped ENNReal Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def Produces (q:Query)(y:Advance.Answer):Event→Prop
 | .publicRead r v=>r=q ∧ v=y
 | .row m x _ (some (i,v))=>wire m x i=q ∧ v=y
 | .row _ _ _ none=>False
def Born(s:SaltAccount.State)(l:Log):Prop:=∀q y,s.cache q=some y → Advance.hmsgAccept y=true →
 ∃e∈l.events,Produces q y e
private theorem append_origin {es:List Event}{q:Query}{y:Advance.Answer}(e:Event)
 (k:∃e∈es,Produces q y e):∃v∈e::es,Produces q y v:=by
 obtain ⟨v,hv,src⟩:=k;exact ⟨v,List.mem_cons_of_mem _ hv,src⟩

theorem row_origin (E:Finset Query)(m:Message)(l:Log)(s:SaltAccount.State)(base:Born s l)
 (o:Transition (Advance.Answer×Option Nat) SaltAccount.State)(ho:o∈support (SaltAccount.step E (.inr m) s))
 (z:Trace (Option Pick×Log) SaltAccount.State)(run:From E (rowResult m o.result.1 l o.result.2) o.state z)
 (live:z.result.1.isSome):Born z.state z.result.2:=by
 unfold rowResult at run
 split at run
 · obtain rfl:=(from_pure ..).mp run;contradiction
 · cases win:o.result.2 with
   | none=>
     rw [win] at run;obtain rfl:=(from_pure ..).mp run
     intro q y got yes
     rcases accepted_row E s m o ho q y got yes with old|⟨j,bad,_⟩
     · exact append_origin _ (base q y old yes)
     · rw [win] at bad;contradiction
   | some j=>
     rw [win] at run
     obtain ⟨read,hr,rest,hrest,rfl⟩:=(from_step ..).mp run
     obtain rfl:=(from_pure ..).mp hrest
     obtain ⟨v,cached⟩:=row_winner E s m o ho j win
     rw [repeated E o.state _ v cached,mem_support_pure_iff] at hr;subst read
     intro q y got yes
     rcases accepted_row E s m o ho q y got yes with old|⟨i,stop,addr⟩
     · exact append_origin _ (base q y old yes)
     · obtain rfl:=Option.some.inj (stop.symm.trans win)
       exact ⟨_,List.mem_cons_self,addr,Option.some.inj ((addr ▸ cached).symm.trans got)⟩

theorem one_origin [DecidableEq Vertex](E:Finset Query)(t:Table Vertex)(aux:Aux E)(q:Script.Domain)(l:Log)
 (c:SaltAccount.State)(out:Trace (Option (Script.Range q)×Log) SaltAccount.State)
 (base:Born c l)(h:From E (one E t aux q l) c out)(active:out.result.1.isSome):Born out.state out.result.2:=by
 cases q with
 | inr m=>
   obtain ⟨o,ho,z,hz,rfl⟩:=(from_step ..).mp h
   exact row_origin E m l c base o ho z hz active
 | inl req=>
   cases req with
   | inr d=>obtain rfl:=(from_pure ..).mp h;exact base
   | inl r=>
     unfold one at h
     cases f:l.machine.fuel with
     | zero=>rw [f] at h;obtain rfl:=(from_pure ..).mp h;contradiction
     | succ k=>
       rw [f] at h
       by_cases inc:r∈E
       · simp only [dif_pos inc] at h
         obtain ⟨o,ho,z,hz,rfl⟩:=(from_step ..).mp h
         obtain rfl:=(from_pure ..).mp hz
         intro q y got yes
         rcases raw_origin E c r o ho q y got with old|⟨same,_,_,reply⟩
         · exact append_origin _ (base q y old yes)
         · exact ⟨_,List.mem_cons_self,same,reply⟩
       · simp only [dif_neg inc] at h;obtain rfl:=(from_pure ..).mp h;exact base

theorem atomic_origin [DecidableEq Vertex] {A:Type}(E:Finset Query)(t:Table Vertex)(aux:Aux E)
 (p:OracleComp Script A)(l:Log)(s:SaltAccount.State)(out:Trace (Option A×Log) SaltAccount.State)
 (base:Born s l)(run:From E (atomic E t aux p l) s out)(done:out.result.1.isSome):Born out.state out.result.2:=by
 induction p using OracleComp.inductionOn generalizing l s out with
 | pure x=>obtain rfl:=(from_pure ..).mp run;exact base
 | query_bind q tail ih=>
   simp only [atomic,construct_query_bind] at run
   obtain ⟨left,L,right,R,val,st,_,_⟩:=split_play E (one E t aux q l) _ s out run
   rw [val] at done ⊢
   rw [st]
   cases stop:left.result.1 with
   | none=>rw [stop] at R;obtain rfl:=(from_pure ..).mp R;contradiction
   | some v=>
     rw [stop] at R
     exact ih v left.result.2 left.state right (one_origin E t aux q l s left base L (by simp [stop])) R done

theorem active_origin [DecidableEq Vertex](E:Finset Query)(t:Table Vertex)(aux:Aux E)(plan:SharedCoins.Plan)(Q:Nat)
 (out:Trace (Option Bool×Log) SaltAccount.State)(run:From E (active E t aux plan Q) SaltAccount.start out)
 (done:out.result.1.isSome):Born out.state out.result.2:=
 atomic_origin E t aux (game plan) (startLog t Q) SaltAccount.start out (fun _ _ h _=>by cases h) run done
theorem active_prediction [DecidableEq Vertex](E:Finset Query)(t:Table Vertex)(aux:Aux E)(plan:SharedCoins.Plan)(Q:Nat):
 Pr[fun z=>z.flagged=true | play (SaltAccount.step E) (active E t aux plan Q) SaltAccount.start]≤
 expectedValue (play (SaltAccount.step E) (active E t aux plan Q) SaltAccount.start) (fun z=>Journal.saltFee z.result.2.machine.qs):=
 (SaltAccount.session_bill E _).trans (expectedValue_mono_of_support (fun o ho=>active_credit E t aux plan Q o ho))
#print axioms active_origin
#print axioms active_prediction
end
end ShrincsGolfCandidate.Caps2833.Security.HmsgBill
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.HmsgTape
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest Logical PublicPlant Blind Issued ResidualCoins
open F5_2871.SecPlanting F5_2871.SecFinalTransfer F5_2871.SecPlantedTransfer
open CacheWalk AdaptiveBalance
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

/-- Every allocated message, after any further consistent cache extension,
can select only its original successful donor. A failed row stays failed. -/
def Donors (P:Advance.Answer→Prop)(s:SaltAccount.State):Prop:=
  ∀m x,s.seeds m=some x→∀(c:ResidualCache),Keeps s.cache c→∀a v j,
    (install m x c a v).1=some j→∃y,c (wire m x j)=some y ∧ P y

theorem Donors.start (P:Advance.Answer→Prop):Donors P SaltAccount.start:=by
  intro m x eq;cases eq

theorem Donors.keep {P:Advance.Answer→Prop}{s s':SaltAccount.State}(valid:Donors P s)
    (seeds:s'.seeds=s.seeds)(cache:Keeps s.cache s'.cache):Donors P s':=by
  intro m x hm c stable;exact valid m x (seeds ▸ hm) c (cache.trans stable)

private theorem Donors.fresh_cell {P:Advance.Answer→Prop} (s:SaltAccount.State)(m:Message)(x:Advance.Answer)
    (a:Advance.Answers)(v:Good)(pv:P v.val)(clear:¬prior s.cache m x a v) (j:Nat)(win:(install m x s.cache a v).1=some j):
    ∃y,(install m x s.cache a v).2 (wire m x j)=some y ∧ P y:=by
  have empty:s.cache (wire m x j)=none:=by
    cases old:s.cache (wire m x j) with
    | none=>rfl
    | some y=>exact False.elim (clear ⟨j,win,by simp [old]⟩)
  exact ⟨v.val,billed_winner m x s.cache a v j win empty,pv⟩

theorem Donors.fresh {P:Advance.Answer→Prop}{s:SaltAccount.State}(valid:Donors P s)(m:Message)(x:Advance.Answer)
    (a:Advance.Answers)(v:Good)(pv:P v.val):
    let o:=SaltAccount.after s m true ((x,a),v)
    o.flagged=false→Donors P o.state ∧ ∀j,o.result.2=some j→∃y,o.state.cache (wire m o.result.1 j)=some y ∧ P y:=by
  dsimp only
  intro good
  have clear:¬prior s.cache m x a v:=by simpa only [SaltAccount.after,Bool.true_and,decide_eq_false_iff_not] using good
  have now:=Donors.fresh_cell s m x a v pv clear
  refine ⟨?_,now⟩
  intro n seed hs c stable b u j win
  change Function.update s.seeds m (some x) n=some seed at hs
  by_cases same:n=m
  · subst n
    rw [Function.update_self] at hs
    obtain rfl:=Option.some.inj hs
    have replay:=later m x s.cache c a b v u stable
    obtain ⟨y,read,validY⟩:=now j (replay.symm.trans win)
    exact ⟨y,stable _ _ read,validY⟩
  · rw [Function.update_of_ne same] at hs
    exact valid n seed hs c ((keeps_before m x s.cache a v).trans stable) b u j win

theorem Donors.repeatRow {P:Advance.Answer→Prop}{s:SaltAccount.State}(valid:Donors P s)(m:Message)(x:Advance.Answer)
    (seen:s.seeds m=some x)(a:Advance.Answers)(v:Good):
    let o:=SaltAccount.after s m false ((x,a),v)
    Donors P o.state ∧ ∀j,o.result.2=some j→∃y,o.state.cache (wire m o.result.1 j)=some y ∧ P y:=by
  dsimp only
  have keep:=keeps_before m x s.cache a v
  refine ⟨valid.keep (s':=SaltAccount.signed s m x a v) ?_ keep,?_⟩
  · funext n
    by_cases same:n=m
    · subst n;simpa only [SaltAccount.signed,Function.update_self] using seen.symm
    · simp [SaltAccount.signed,Function.update_of_ne same]
  · intro j win
    obtain ⟨y,hit,hp⟩:=valid m x seen s.cache (fun _ _ h=>h) a v j win
    exact ⟨y,keep _ _ hit,hp⟩

#print axioms Donors.fresh
#print axioms Donors.repeatRow
end
end ShrincsGolfCandidate.Caps2833.Security.HmsgTape
end

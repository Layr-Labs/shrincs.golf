import ShrincsGolfCandidate.Caps2833.Security.LazySeed
import ShrincsGolfCandidate.Caps2833.Security.JournalCharges
import ShrincsGolfCandidate.Caps2833.Security.PledgedWinner

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.HmsgBill
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest Logical PublicPlant Blind Issued ResidualCoins
open F5_2871.SecPlanting F5_2871.SecFinalTransfer F5_2871.SecTransfer ProbeOrder
open CacheWalk AdaptiveBalance SaltAccount
open scoped ENNReal Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

/-- Only a previously unseen in-domain message hash creates a salt deposit. -/
def fresh (E:Finset Query)(s:State)(q:Query):Bool:=decide (q∈E) && (s.cache q).isNone && form q
abbrev fee (b:Bool):ENNReal:=if b then Advance.charge else 0
theorem raw_fee (E:Finset Query)(s:State)(q:Query)(o:Transition Advance.Answer State)
 (ho:o∈support (SaltAccount.step E (.inl q) s)):o.fee=fee (fresh E s q):=by
 by_cases inc:q∈E
 · cases h:s.cache q with
   | some v=>simp [SaltAccount.step,inc,h] at ho;subst o;simp [fresh,inc,h,fee]
   | none=>simp only [SaltAccount.step,if_pos inc,h,support_map] at ho
           obtain ⟨v,_,rfl⟩:=ho;simp [readRaw,fresh,inc,h,fee]
 · simp [SaltAccount.step,inc] at ho;subst o;simp [fresh,inc,fee]

theorem row_fee (E:Finset Query)(s:State)(m:Message)(o:Transition (Advance.Answer×Option Nat) State)
 (ho:o∈support (SaltAccount.step E (.inr m) s)):o.fee=0:=by
 cases h:s.seeds m <;>simp only [SaltAccount.step,h,support_map] at ho <;>obtain ⟨v,_,rfl⟩:=ho <;>rfl

theorem form_eq (q:Query):form q=(Fence.tag q==3):=rfl

theorem public_bound (E:Finset Query)(s:State)(q:Query)(o:Transition Advance.Answer State)
 (ho:o∈support (SaltAccount.step E (.inl q) s)):o.fee≤Journal.saltFee ([q].filter (·∈E)):=by
 rw [raw_fee E s q o ho]
 simp only [fresh,form_eq]
 by_cases inc:q∈E <;>cases x:s.cache q <;>cases y:(Fence.tag q==3) <;>
  simp [inc,x,y,fee,Journal.saltFee,Journal.hmsg]

theorem repeated (E:Finset Query)(s:State)(q:Query)(v:Advance.Answer)(seen:s.cache q=some v):
 SaltAccount.step E (.inl q) s=pure ⟨v,s,false,0⟩:=by
 by_cases inc:q∈E <;>simp [SaltAccount.step,inc,seen]

open private install_winner from ShrincsGolfCandidate.Caps2833.Security.PledgedWinner in
theorem row_winner (E:Finset Query)(s:State)(m:Message)(o:Transition (Advance.Answer×Option Nat) State)
 (ho:o∈support (SaltAccount.step E (.inr m) s))(j:Nat)(win:o.result.2=some j):
 ∃v,o.state.cache (wire m o.result.1 j)=some v:=by
 cases h:s.seeds m <;>simp only [SaltAccount.step,h,support_map] at ho <;>obtain ⟨⟨⟨x,a⟩,good⟩,_,rfl⟩:=ho <;>
  exact ⟨_,install_winner m x s.cache (installed (rowMemo m x s.cache) a good) j win⟩

/-- The extra raw read in `pickRead` recovers the winner that the private-row SaltAccount.step
has just installed. It pays zero on first and repeated requests for the message. -/
theorem reread (E:Finset Query)(s:State)(m:Message)(o:Transition (Advance.Answer×Option Nat) State)
 (ho:o∈support (SaltAccount.step E (.inr m) s))(j:Nat)(win:o.result.2=some j):
 ∃v,SaltAccount.step E (.inl (wire m o.result.1 j)) o.state=pure ⟨v,o.state,false,0⟩:=by
 obtain ⟨v,hv⟩:=row_winner E s m o ho j win
 exact ⟨v,repeated E o.state _ v hv⟩

theorem whole_trace {A:Type} [DecidableEq Vertex] (E:Finset Query) (all:structuredQueries⊆E)
 (t:Table Vertex)(g:Raw E)(p:OracleComp Effects A)(Q:Nat)
 (clear:(Hazard.eval g (Hazard.whole E t p Q)).2.2=false):
 (Hazard.eval g (Hazard.whole E t p Q)).1.1.2 =
 (((trace t (fullHash E t (projected E g)) p).take Q).filter (·∈E)).reverse:=by
 let s:Cache Vertex:=⟨Fence.installed t,fun _=>none⟩
 let u:=Hazard.eval g (Hazard.whole E t p Q)
 have cor:s.Correct t (canonical t decodePublic (fun q=>(asHash E g q).1)):=⟨Fence.sound t,fun _ _ hn=>by contradiction⟩
 have got:u∈support ((simulateQ (fixedMonitor t (asHash E g)) (Journal.program E p Q)).run (fun _=>none,false)):=by
    rw [Hazard.whole_eq,mem_support_pure_iff]
 simp only [Journal.program,simulateQ_bind,StateT.run_bind,Fence.fixed,pure_bind] at got
 have val:u.1.1=run t (canonical t decodePublic (fun q=>(asHash E g q).1)) (Journal.record E (limited p Q) []):=
    (tracked_clean t (asHash E g) Fence.single Fence.kind _ s cor _ got clear).1
 rw [first_hash,hash_every E all,Journal.recorded,List.append_nil,limited_trace] at val
 exact congrArg Prod.snd val

theorem bill_reverse (xs:List Query):Journal.saltFee xs.reverse=Journal.saltFee xs:=by
 simp [Journal.saltFee,Journal.hmsg,List.filter_reverse]
theorem bill_append (xs ys:List Query):Journal.saltFee (xs++ys)=Journal.saltFee xs+Journal.saltFee ys:=by
 simp [Journal.saltFee,Journal.hmsg,List.filter_append,add_mul]
theorem hmsg_whole {A:Type} [DecidableEq Vertex](E:Finset Query)(all:structuredQueries⊆E)(t:Table Vertex)(g:Raw E)
 (p:OracleComp Effects A)(Q:Nat)(clear:(Hazard.eval g (Hazard.whole E t p Q)).2.2=false):
 Journal.saltFee (Hazard.eval g (Hazard.whole E t p Q)).1.1.2=
 Journal.saltFee (((trace t (fullHash E t (projected E g)) p).take Q).filter (·∈E)):=by
 rw [whole_trace E all t g p Q clear,bill_reverse]
#print axioms raw_fee
#print axioms reread
#print axioms hmsg_whole
end
end ShrincsGolfCandidate.Caps2833.Security.HmsgBill

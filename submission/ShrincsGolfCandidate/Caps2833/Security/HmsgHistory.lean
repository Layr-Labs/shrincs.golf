import ShrincsGolfCandidate.Caps2833.Security.HmsgComposition
import ShrincsGolfCandidate.Caps2833.Security.HmsgReplay

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.HmsgTape
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest Logical PublicPlant Blind Issued ResidualCoins
open F5_2871.SecPlanting F5_2871.SecFinalTransfer F5_2871.SecPlantedTransfer
open CacheWalk AdaptiveBalance JournalSalt
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def SignedAt (es:List Event)(q:Query):Prop:=∃m x n i y,Event.row m x n (some (i,y))∈es ∧ wire m x i=q
private theorem extend_signed {es q}(e:Event)(h:SignedAt es q):SignedAt (e::es) q:=by
 obtain ⟨m,x,n,i,y,mem,addr⟩:=h
 exact ⟨m,x,n,i,y,List.mem_cons_of_mem _ mem,addr⟩

structure History (D P:Advance.Answer→Prop)(s:SaltAccount.State)(es:List Event):Prop where
 donors:Donors D s
 source:∀q y,s.cache q=some y→Advance.hmsgAccept y=true→P y ∨ SignedAt es q
 publicSeen:∀q y,Event.publicRead q y∈es→s.cache q=some y
 signedValues:∀m x n i y,Event.row m x n (some (i,y))∈es→D y

theorem History.start (D P:Advance.Answer→Prop):History D P SaltAccount.start []:=
 by
  refine ⟨Donors.start _,?_,?_,?_⟩
  · intro _ _ h;cases h
  · intro _ _ h;cases h
  · intro _ _ _ _ _ h;cases h

theorem History.publicRead {D P s es}(valid:History D P s es)(q:Query)(y:Advance.Answer)
 (known:s.cache q=some y):History D P s (.publicRead q y::es):=by
 refine ⟨valid.donors,fun a b h k=>(valid.source a b h k).imp id (extend_signed _),?_,?_⟩
 · intro a b mem;rcases List.mem_cons.mp mem with eq|old
   · cases eq;exact known
   · exact valid.publicSeen _ _ old
 · intro m x n i b mem;rcases List.mem_cons.mp mem with eq|old
   · cases eq
   · exact valid.signedValues _ _ _ _ _ old

theorem History.fresh {D P s es}(valid:History D P s es)(q:Query)(y:Advance.Answer)(before:s.cache q=none)
 (cell:P y):History D P (SaltAccount.raw s q y) (.publicRead q y::es):=by
 have keep:Keeps s.cache (SaltAccount.raw s q y).cache:=by
   intro a b h;by_cases eq:a=q
   · subst a;rw [before] at h;contradiction
   · exact (QueryCache.cacheQuery_of_ne s.cache y eq).trans h
 have extended:History D P (SaltAccount.raw s q y) es:=by
   refine ⟨valid.donors.keep rfl keep,?_,fun a b mem=>keep _ _ (valid.publicSeen a b mem),valid.signedValues⟩
   intro a b h yes
   by_cases eq:a=q
   · subst a;obtain rfl:=Option.some.inj ((QueryCache.cacheQuery_self s.cache q y).symm.trans h);exact Or.inl cell
   · exact valid.source _ _ ((QueryCache.cacheQuery_of_ne s.cache y eq).symm.trans h) yes
 exact extended.publicRead q y (QueryCache.cacheQuery_self ..)

attribute [local irreducible] rowMemo installed installRow rowStep
private theorem rowKeep (s:SaltAccount.State)(m:Message)(d:Roll):Keeps s.cache (rowStep s m d).state.cache:=by
 cases seen:s.seeds m with
 | none=>
   simp only [rowStep,seen]
   exact keeps_before m (BitVec.ofFin d.1) s.cache d.2.1 d.2.2
 | some x=>
   simp only [rowStep,seen]
   exact keeps_before m x s.cache d.2.1 d.2.2

private theorem rowSource (s:SaltAccount.State)(m:Message)(d:Roll)(q:Query)(y:Advance.Answer)
 (got:(rowStep s m d).state.cache q=some y)(ok:Advance.hmsgAccept y=true):
 s.cache q=some y ∨ ∃j,(rowStep s m d).result.2=some j ∧ wire m (rowStep s m d).result.1 j=q:=by
 cases seen:s.seeds m with
 | none=>
   simp only [rowStep,seen] at got ⊢
   exact (HmsgBill.accepted_install m (BitVec.ofFin d.1) s.cache d.2.1 d.2.2 q y got ok).imp id
     (fun ⟨i,st,addr,_⟩=>⟨i,st,addr⟩)
 | some x=>
   simp only [rowStep,seen] at got ⊢
   exact (HmsgBill.accepted_install m x s.cache d.2.1 d.2.2 q y got ok).imp id
     (fun ⟨i,st,addr,_⟩=>⟨i,st,addr⟩)

theorem History.row {D P s es}(valid:History D P s es)(m:Message)(d:Roll)(paid:Nat)(w:Option (Nat×Advance.Answer))
 (donor:D d.2.2.val)(ok:(rowStep s m d).flagged=false)
 (index:w.map Prod.fst=(rowStep s m d).result.2)
 (value:∀i y,w=some (i,y)→(rowStep s m d).state.cache (wire m (rowStep s m d).result.1 i)=some y):
 History D P (rowStep s m d).state (.row m (rowStep s m d).result.1 paid w::es):=by
 obtain ⟨stable,actual⟩:=valid.donors.row m d donor ok
 refine ⟨stable,?_,?_,?_⟩
 · intro q y hit yes
   rcases rowSource s m d q y hit yes with prior|⟨j,win,addr⟩
   · exact (valid.source q y prior yes).imp id (extend_signed _)
   · right
     cases w with
     | none=>rw [←index] at win;contradiction
     | some v=>
       obtain ⟨i,z⟩:=v
       obtain rfl:=Option.some.inj (index.trans win)
       exact ⟨m,_,paid,i,z,List.mem_cons_self,addr⟩
 · intro q y seen
   rcases List.mem_cons.mp seen with diff|old
   · cases diff
   · exact rowKeep s m d _ _ (valid.publicSeen _ _ old)
 · intro msg x n i y mem
   rcases List.mem_cons.mp mem with this|old
   · cases this
     obtain ⟨v,c,src⟩:=actual i index.symm
     obtain rfl:=Option.some.inj (c.symm.trans (value i y rfl))
     exact src
   · exact valid.signedValues _ _ _ _ _ old

#print axioms History.row
end
end ShrincsGolfCandidate.Caps2833.Security.HmsgTape

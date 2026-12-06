import ShrincsGolfCandidate.Caps2833.Security.HmsgComposition
import ShrincsGolfCandidate.Caps2833.Security.HmsgComposition
import ShrincsGolfCandidate.Caps2833.Security.HmsgReplay

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.HmsgCounts
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest Logical PublicPlant Blind Issued ResidualCoins
open CacheWalk AdaptiveBalance HmsgTape HmsgPath JournalSalt
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

abbrev Run {A:Type}(E:Finset Query)(p:OracleComp AtomicSpec A)(s:SaltAccount.State):=
  Path (HmsgTape.play E p s)

theorem pure_run {A:Type}(E:Finset Query)(s:SaltAccount.State)(a:A){xs ys o}:
  Run E (pure a) s xs ys o↔xs=[] ∧ ys=[] ∧ o=⟨a,s,false,0⟩:=Iff.rfl

theorem play_bind_path {A B:Type}(E:Finset Query)(p:OracleComp AtomicSpec A)(k:A→OracleComp AtomicSpec B)(s:SaltAccount.State)
    {xs ys out}(run:Run E (p >>= k) s xs ys out):
    ∃ (v:Trace A SaltAccount.State) (w:Trace B SaltAccount.State),∃ as bs cs ds,
      xs=as++cs ∧ ys=bs++ds ∧ Run E p s as bs v ∧ Run E (k v.result) v.state cs ds w ∧ out=HmsgTape.append v w:=by
  unfold Run at run
  rw [HmsgTape.play_bind] at run
  obtain ⟨v,as,bs,cs,ds,X,Y,start,tail⟩:=bind_path _ _ run
  obtain ⟨w,W,outcome⟩:=map_path _ _ tail
  exact ⟨v,w,as,bs,cs,ds,X,Y,start,W,outcome⟩

theorem play_step_path {A:Type}(E:Finset Query)(q:AtomicSpec.Domain)(k:AtomicSpec.Range q→OracleComp AtomicSpec A)(s:SaltAccount.State)
    {xs ys out}(run:Run E (AtomicSpec.query q >>=k) s xs ys out):
    ∃ (v:Transition (AtomicSpec.Range q) SaltAccount.State) (w:Trace A SaltAccount.State),∃ as bs cs ds,
      xs=as++cs ∧ ys=bs++ds ∧ Path (HmsgTape.one E q s) as bs v ∧ Run E (k v.result) v.state cs ds w ∧ out=join v w:=by
  change Path (HmsgTape.one E q s >>=fun o=>join o <$> HmsgTape.play E (k o.result) o.state) xs ys out at run
  obtain ⟨v,as,bs,cs,ds,X,Y,start,tail⟩:=bind_path _ _ run
  obtain ⟨w,W,outcome⟩:=map_path _ _ tail
  exact ⟨v,w,as,bs,cs,ds,X,Y,start,W,outcome⟩

theorem row_path (E:Finset Query)(m:Message)(s:SaltAccount.State){xs ys o}
    (run:Path (HmsgTape.one E (.inr m) s) xs ys o):
    ∃d,xs=[d] ∧ ys=[] ∧ o=rowStep s m d:=by
  change HmsgPath.Path (rowStep s m <$> (Sources.query (.inl ()):OracleComp Sources Roll)) xs ys o at run
  rw [map_eq_bind_pure_comp] at run
  obtain ⟨d,tail,rfl,h⟩:=HmsgPath.left.mp run
  obtain ⟨rfl,rfl,rfl⟩:=pure_path.mp h
  exact ⟨d,rfl,rfl,rfl⟩

theorem raw_path (E:Finset Query)(r:Query)(s:SaltAccount.State){xs ys o}
    (run:Path (HmsgTape.one E (.inl r) s) xs ys o):
    xs=[] ∧ ((ys=[] ∧ o=⟨(s.cache r).getD 0,s,false,0⟩) ∨
      (∃y, r∈E ∧ s.cache r=none ∧ ys=[y] ∧ o=SaltAccount.readRaw s r y)):=by
  by_cases inc:r∈E
  · cases cached:s.cache r with
    | none=>
      simp only [HmsgTape.one,if_pos inc,cached,map_eq_bind_pure_comp] at run
      obtain ⟨v,tail,rfl,h⟩:=HmsgPath.right.mp run
      obtain ⟨rfl,rfl,rfl⟩:=pure_path.mp h
      exact ⟨rfl,Or.inr ⟨v,inc,rfl,rfl,rfl⟩⟩
    | some v=>
      simp only [HmsgTape.one,if_pos inc,cached] at run
      obtain ⟨rfl,rfl,rfl⟩:=pure_path.mp run
      exact ⟨rfl,Or.inl ⟨rfl,by simp [cached]⟩⟩
  · simp only [HmsgTape.one,if_neg inc] at run
    obtain ⟨rfl,rfl,rfl⟩:=pure_path.mp run
    exact ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩

open private install_winner from ShrincsGolfCandidate.Caps2833.Security.PledgedWinner in
theorem winner_cached (s:SaltAccount.State)(m:Message)(d:Roll)(j:Nat)(win:(rowStep s m d).result.2=some j):
    ∃v,(rowStep s m d).state.cache (wire m (rowStep s m d).result.1 j)=some v:=by
  cases eq:s.seeds m with
  | none=>
    have same:rowStep s m d=SaltAccount.after s m true ((BitVec.ofFin d.1,d.2.1),d.2.2):=by simp [rowStep,eq]
    rw [same] at win ⊢
    exact ⟨_,install_winner m (BitVec.ofFin d.1) s.cache _ _ win⟩
  | some x=>
    have same:rowStep s m d=SaltAccount.after s m false ((x,d.2.1),d.2.2):=by simp [rowStep,eq]
    rw [same] at win ⊢
    exact ⟨_,install_winner m x s.cache _ _ win⟩

theorem winner_path (E:Finset Query)(s:SaltAccount.State)(m:Message)(d:Roll)(j:Nat)(win:(rowStep s m d).result.2=some j)
    {xs ys read}(run:Path (HmsgTape.one E (.inl (wire m (rowStep s m d).result.1 j)) (rowStep s m d).state) xs ys read):
    xs=[] ∧ ys=[] ∧ ∃v,(rowStep s m d).state.cache (wire m (rowStep s m d).result.1 j)=some v ∧ read=⟨v,(rowStep s m d).state,false,0⟩:=by
  obtain ⟨v,seen⟩:=winner_cached s m d j win
  obtain ⟨X,P⟩:=raw_path _ _ _ run
  rcases P with ⟨Y,R⟩|⟨_,_,fail,_⟩
  · exact ⟨X,Y,v,seen,by simpa only [seen,Option.getD_some] using R⟩
  · rw [seen] at fail;contradiction
#print axioms play_bind_path
#print axioms winner_path
end
end ShrincsGolfCandidate.Caps2833.Security.HmsgCounts

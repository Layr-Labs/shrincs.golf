import ShrincsGolfCandidate.Caps2833.Security.HmsgTapes
import ShrincsGolfCandidate.Caps2833.Security.HmsgActiveOrigin

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.HmsgTape
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest Logical PublicPlant Blind Issued ResidualCoins
open CacheWalk AdaptiveBalance
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def append {A B S:Type}(o:Trace A S)(v:Trace B S):Trace B S:=
  ⟨v.result,v.state,o.flagged || v.flagged,o.fees+v.fees⟩

theorem append_join {X A B S:Type}(o:Transition X S)(v:Trace A S)(w:Trace B S):
    append (join o v) w=join o (append v w):=by
  simp only [append,join,Bool.or_assoc,add_assoc]

theorem play_bind {A B:Type}(E:Finset Query)(p:OracleComp AtomicSpec A)(k:A→OracleComp AtomicSpec B)(s:SaltAccount.State):
  play E (p >>= k) s=(do let v←play E p s;append v <$> play E (k v.result) v.state):=by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x=>
    rw [pure_bind]
    simp only [play,construct_pure,pure_bind]
    have idF:(append (⟨x,s,false,0⟩:Trace A SaltAccount.State):Trace B SaltAccount.State→_)=id:=by
      funext a;simp [append]
    rw [idF,id_map]
  | query_bind q tail ih=>
    rw [bind_assoc]
    simp only [play,construct_query_bind,bind_assoc,bind_map_left,Function.comp_def]
    apply bind_congr;intro o
    change (join o <$> play E (tail o.result >>= k) o.state)=
      (play E (tail o.result) o.state >>= fun v=>append (join o v) <$> play E (k v.result) v.state)
    rw [ih o.result o.state]
    rw [map_bind]
    apply bind_congr;intro v
    rw [Functor.map_map]
    have eq:join o ∘ append v = (append (join o v):Trace B SaltAccount.State→_):=by
      funext w;exact (append_join o v w).symm
    exact congrArg (fun f=>f <$> play E (k v.result) v.state) eq

theorem Donors.row {P:Advance.Answer→Prop}{s:SaltAccount.State}(valid:Donors P s)(m:Message)(d:Roll)(pv:P d.2.2.val):
    let o:=rowStep s m d
    o.flagged=false→Donors P o.state ∧ ∀j,o.result.2=some j→∃y,o.state.cache (wire m o.result.1 j)=some y ∧ P y:=by
  dsimp only
  cases hs:s.seeds m with
  | none=>
    have same:rowStep s m d=SaltAccount.after s m true ((BitVec.ofFin d.1,d.2.1),d.2.2):=by simp [rowStep,hs]
    rw [same]
    exact valid.fresh m (BitVec.ofFin d.1) d.2.1 d.2.2 pv
  | some x=>
    have same:rowStep s m d=SaltAccount.after s m false ((x,d.2.1),d.2.2):=by simp [rowStep,hs]
    rw [same]
    intro _
    exact valid.repeatRow m x hs d.2.1 d.2.2
#print axioms play_bind
#print axioms Donors.row
end
end ShrincsGolfCandidate.Caps2833.Security.HmsgTape
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.HmsgPath
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
variable {X Y A B:Type}
def Path (p:OracleComp (TwoTapes.S X Y) A) : List X → List Y → A → Prop :=
 OracleComp.construct (fun a l r b=>l=[] ∧ r=[] ∧ b=a) (fun q _ tail l r b=>match q with
 | .inl ()=>∃ v rest,l=v::rest ∧ tail v rest r b
 | .inr ()=>∃ v rest,r=v::rest ∧ tail v l rest b) p
@[simp] theorem pure_path {a b:A}{xs:List X}{ys:List Y} :
 Path (pure a) xs ys b ↔ xs=[] ∧ ys=[] ∧ b=a:=Iff.rfl
theorem left {t:X→OracleComp (TwoTapes.S X Y) A}{xs ys b} :
 Path (((TwoTapes.S X Y).query (.inl ()) : OracleComp (TwoTapes.S X Y) X) >>= t) xs ys b ↔ ∃v rest,xs=v::rest ∧ Path (t v) rest ys b:=Iff.rfl
theorem right {t:Y→OracleComp (TwoTapes.S X Y) A}{xs ys b} :
 Path (((TwoTapes.S X Y).query (.inr ()) : OracleComp (TwoTapes.S X Y) Y) >>= t) xs ys b ↔ ∃v rest,ys=v::rest ∧ Path (t v) xs rest b:=Iff.rfl

theorem bind_path (p:OracleComp (TwoTapes.S X Y) A)(k:A→OracleComp (TwoTapes.S X Y) B)
 {xs ys b} (run: Path (p >>= k) xs ys b):
 ∃ a lx ly rx ry,xs=lx++rx ∧ ys=ly++ry ∧ Path p lx ly a ∧ Path (k a) rx ry b:=by
 induction p using OracleComp.inductionOn generalizing xs ys with
 | pure a=>
   rw [pure_bind] at run
   exact ⟨a,[],[],xs,ys,rfl,rfl,⟨rfl,rfl,rfl⟩,run⟩
 | query_bind q t ih=>
   rw [bind_assoc] at run
   rcases q with (⟨⟩|⟨⟩)
   · obtain ⟨v,rest,rfl,run'⟩:=left.mp run
     obtain ⟨a,l,r,l',r',rfl,rfl,h,h'⟩:=ih v run'
     exact ⟨a,v::l,r,l',r',rfl,rfl,left.mpr ⟨v,l,rfl,h⟩,h'⟩
   · obtain ⟨v,rest,rfl,run'⟩:=right.mp run
     obtain ⟨a,l,r,l',r',rfl,rfl,h,h'⟩:=ih v run'
     exact ⟨a,l,v::r,l',r',rfl,rfl,right.mpr ⟨v,r,rfl,h⟩,h'⟩

theorem map_path (p:OracleComp (TwoTapes.S X Y) A)(f:A→B){xs ys b}(run:Path (f <$> p) xs ys b):
 ∃ a, Path p xs ys a ∧ b=f a:=by
 rw [map_eq_bind_pure_comp] at run
 obtain ⟨a,l,r,l',r',rfl,rfl,h,h'⟩:=bind_path _ _ run
 obtain ⟨rfl,rfl,e⟩:=pure_path.mp h'
 exact ⟨a,by simpa using h,e⟩

end
end ShrincsGolfCandidate.Caps2833.Security.HmsgPath
end

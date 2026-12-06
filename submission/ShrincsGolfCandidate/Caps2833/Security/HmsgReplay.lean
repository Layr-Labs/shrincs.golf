import ShrincsGolfCandidate.Caps2833.Security.HmsgComposition
import ShrincsGolfCandidate.Caps2833.Security.HmsgActiveOrigin
import ShrincsGolfCandidate.Caps2833.Security.PaidNumeric

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.HmsgPath
open OracleComp OracleSpec TwoTapes
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

/-- A completed finite replay follows a legal query path using only values of its two input tapes. -/
theorem path_of_replay {X Y A : Type} (p : OracleComp (S X Y) A) {n m : Nat}
    (xs : Fin n → X) (ys : Fin m → Y) {a : A} (ok : replay p n m xs ys=some a) :
    ∃ l r, Path p l r a ∧ (∀ x∈l, ∃ i : Fin n, xs i=x) ∧ (∀ y∈r, ∃ j : Fin m, ys j=y) := by
  induction p using OracleComp.inductionOn generalizing n m with
  | pure v =>
    exact ⟨[],[],pure_path.mpr ⟨rfl,rfl,(Option.some.inj ok).symm⟩,by simp,by simp⟩
  | query_bind q tail ih =>
    rcases q with (⟨⟩|⟨⟩)
    · cases n with
      | zero => cases ok
      | succ n =>
        obtain ⟨l,r,walk,lx,ry⟩:=ih (xs 0) (fun i:Fin n=>xs i.succ) ys ok
        refine ⟨xs 0::l,r,left.mpr ⟨xs 0,l,rfl,walk⟩,?_,ry⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl|sub
        · exact ⟨0,rfl⟩
        · obtain ⟨i,hi⟩:=lx x sub;exact ⟨i.succ,hi⟩
    · cases m with
      | zero => cases ok
      | succ m =>
        obtain ⟨l,r,walk,lx,ry⟩:=ih (ys 0) xs (fun i:Fin m=>ys i.succ) ok
        refine ⟨l,ys 0::r,right.mpr ⟨ys 0,r,rfl,walk⟩,lx,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl|sub
        · exact ⟨0,rfl⟩
        · obtain ⟨i,hi⟩:=ry y sub;exact ⟨i.succ,hi⟩

#print axioms path_of_replay
end
end ShrincsGolfCandidate.Caps2833.Security.HmsgPath
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.HmsgRisk
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist CacheWalk PacketHybrid CoinFamily
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
variable {X Y A:Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [SampleableType X] [SampleableType Y]

def paid (P:A→Prop)(out:Option A):ℚ:=if ∃a,out=some a ∧ P a then 1 else 0

def Within (p:OracleComp (TwoTapes.S X Y) A)(P:A→Prop)(n m:Nat):Prop:=
 ∀ xs ys a, HmsgPath.Path p xs ys a → P a → xs.length≤n ∧ ys.length≤m

theorem support_path (p:OracleComp (TwoTapes.S X Y) A){a:A}(yes:a∈support (drawBoth p)):
    ∃xs ys,HmsgPath.Path p xs ys a:=by
  induction p using OracleComp.inductionOn with
  | pure x=>
    change a∈support (pure x:ProbComp A) at yes
    rw [mem_support_pure_iff] at yes
    exact ⟨[],[],rfl,rfl,yes⟩
  | query_bind q tail ih=>
    rcases q with (⟨⟩|⟨⟩) <;>simp only [drawBoth,construct_query_bind,mem_support_bind_iff] at yes
    · obtain ⟨v,_,hit⟩:=yes
      obtain ⟨xs,ys,ok⟩:=ih v hit
      exact ⟨v::xs,ys,HmsgPath.left.mpr ⟨v,xs,rfl,ok⟩⟩
    · obtain ⟨v,_,hit⟩:=yes
      obtain ⟨xs,ys,ok⟩:=ih v hit
      exact ⟨xs,v::ys,HmsgPath.right.mpr ⟨v,ys,rfl,ok⟩⟩

private theorem positive (p:OracleComp (TwoTapes.S X Y) A)(P:A→Prop)(n m:Nat):
    0≤TwoTapes.risk (paid P) p n m:=by
  rw [←TwoTapes.law]
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg;intro xs _
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg;intro ys _
  unfold paid;split <;>decide

theorem capped (p:OracleComp (TwoTapes.S X Y) A)(P:A→Prop)(n m:Nat)(cap:Within p P n m):
    Pr[P|drawBoth p]=liftRate (TwoTapes.risk (paid P) p n m):=by
  induction p using OracleComp.inductionOn generalizing n m with
  | pure a=>
    change Pr[P|(pure a:ProbComp A)]=liftRate (paid P (some a))
    by_cases ok:P a <;>simp [probEvent_pure,paid,ok,liftRate]
  | query_bind q f ih=>
    rcases q with (⟨⟩|⟨⟩)
    · cases n with
      | zero=>
        have no:Pr[P|drawBoth (((TwoTapes.S X Y).query (.inl ()):OracleComp (TwoTapes.S X Y) X) >>=f)]=0:=by
          rw [probEvent_eq_zero_iff]
          intro a drawn hit
          obtain ⟨xs,ys,path⟩:=support_path _ drawn
          obtain ⟨x,rem,eq,_⟩:=HmsgPath.left.mp path
          have limit:xs.length≤0:=(cap xs ys a path hit).1
          simp [eq] at limit
        rw [no];simp [TwoTapes.risk,paid,liftRate]
      | succ n=>
        have after (x:X):Within (f x) P n m:=by
          intro xs ys a hist hit
          have lim:=cap (x::xs) ys a (HmsgPath.left.mpr ⟨x,xs,rfl,hist⟩) hit
          exact ⟨Nat.le_of_succ_le_succ lim.1,lim.2⟩
        simp only [drawBoth,TwoTapes.risk,construct_query_bind,probEvent_bind_eq_expectedValue]
        have move: (fun x:X=>Pr[P|drawBoth (f x)])=fun x=>liftRate (TwoTapes.risk (paid P) (f x) n m):=funext fun x=>ih x n m (after x)
        change expectedValue ($ᵗ X) (fun x=>Pr[P|drawBoth (f x)])=liftRate (mean (fun x=>TwoTapes.risk (paid P) (f x) n m))
        rw [move];exact uniform _ (fun x=>positive (f x) P n m)
    · cases m with
      | zero=>
        have no:Pr[P|drawBoth (((TwoTapes.S X Y).query (.inr ()):OracleComp (TwoTapes.S X Y) Y) >>=f)]=0:=by
          rw [probEvent_eq_zero_iff]
          intro a drawn hit
          obtain ⟨xs,ys,path⟩:=support_path _ drawn
          obtain ⟨y,rem,eq,_⟩:=HmsgPath.right.mp path
          have limit:ys.length≤0:=(cap xs ys a path hit).2
          simp [eq] at limit
        rw [no];simp [TwoTapes.risk,paid,liftRate]
      | succ m=>
        have after (y:Y):Within (f y) P n m:=by
          intro xs ys a hist hit
          have lim:=cap xs (y::ys) a (HmsgPath.right.mpr ⟨y,ys,rfl,hist⟩) hit
          exact ⟨lim.1,Nat.le_of_succ_le_succ lim.2⟩
        simp only [drawBoth,TwoTapes.risk,construct_query_bind,probEvent_bind_eq_expectedValue]
        have move: (fun y:Y=>Pr[P|drawBoth (f y)])=fun y=>liftRate (TwoTapes.risk (paid P) (f y) n m):=funext fun y=>ih y n m (after y)
        change expectedValue ($ᵗ Y) (fun y=>Pr[P|drawBoth (f y)])=liftRate (mean (fun y=>TwoTapes.risk (paid P) (f y) n m))
        rw [move];exact uniform _ (fun y=>positive (f y) P n m)

/-- The successful physical executions are all represented by two finite
independent uniform tapes. Paths ending outside P may exceed either cap. -/
theorem law (p:OracleComp (TwoTapes.S X Y) A)(P:A→Prop)(n m:Nat)(cap:Within p P n m):
 Pr[P|drawBoth p]=liftRate (mean (fun xs:Fin n→X=>mean (fun ys:Fin m→Y=>
    if ∃a,TwoTapes.replay p n m xs ys=some a ∧ P a then (1:ℚ) else 0))):=
 (capped p P n m cap).trans (congrArg liftRate (TwoTapes.law p (paid P) n m).symm)
#print axioms support_path
#print axioms law
end
end ShrincsGolfCandidate.Caps2833.Security.HmsgRisk
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.HmsgTape
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest Logical PublicPlant Blind Issued ResidualCoins
open CacheWalk AdaptiveBalance JournalSalt F5Caps2833.Occupancy
set_option autoImplicit false
noncomputable section

def rowReceipt : Event→Option Receipt
 | .row _ _ _ (some (_,y))=>(Forest.decode y).map ForestReceipt.receipt
 | _=>none
def receipts (es:List Event):List Receipt:=es.filterMap rowReceipt
def isRow : Event→Bool
 | .row ..=>true
 | .publicRead ..=>false
abbrev rowCount (es:List Event):Nat:=(es.filter isRow).length

/-- Observable winning branch after the monitor, prior-cache, digest and
hypertree events have been paid. Events are listed most recent first. -/
def Target (es:List Event):Prop:=
 rowCount es≤F5_2871.OccNumeric.life ∧ ∃ q y,Event.publicRead q y∈es ∧
 (∀m x n i v, Event.row m x n (some (i,v))∈es→wire m x i≠q) ∧
 Tape.selected (bgsCoveredList (receipts es)) y

def wins (out:Trace (Option Bool×Log) SaltAccount.State):Prop:=
 out.result.1=some true ∧ out.flagged=false ∧ Target out.result.2.events

theorem included {es:List Event}{m:Message}{x v:BitVec 256}{n i:Nat}{d:Decoded}
 (row:Event.row m x n (some (i,v))∈es)(yes:Forest.decode v=some d): ForestReceipt.receipt d∈receipts es:=
 List.mem_filterMap.mpr ⟨_,row,by simp [rowReceipt,yes]⟩
#print axioms included
end
end ShrincsGolfCandidate.Caps2833.Security.HmsgTape
end

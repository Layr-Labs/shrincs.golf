import ShrincsGolfCandidate.Caps2833.Security.HmsgHistory
import ShrincsGolfCandidate.Caps2833.Security.HmsgCounts

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.HmsgTape
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest Logical PublicPlant Blind Issued ResidualCoins
open CacheWalk AdaptiveBalance JournalSalt HmsgCounts HmsgPath
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def Allowed (D P:Advance.Answer→Prop)(xs:List Roll)(ys:List Advance.Answer):Prop:=
 (∀x∈xs,D x.2.2.val) ∧ (∀y∈ys,P y)
theorem Allowed.first {D P a b c e}(h:Allowed D P (a++b) (c++e)):Allowed D P a c:=
 ⟨fun x inA=>h.1 x (List.mem_append_left _ inA),fun x inC=>h.2 x (List.mem_append_left _ inC)⟩
theorem Allowed.last {D P a b c e}(h:Allowed D P (a++b) (c++e)):Allowed D P b e:=
 ⟨fun x inB=>h.1 x (List.mem_append_right _ inB),fun x inE=>h.2 x (List.mem_append_right _ inE)⟩

private theorem read_history {D P s es}(valid:History D P s es)(E:Finset Query)(q:Query)(inside:q∈E)
 {xs ys out}(path:Path (HmsgTape.one E (.inl q) s) xs ys out)(all:Allowed D P xs ys):
 History D P out.state (.publicRead q out.result::es):=by
 cases seen:s.cache q with
 | some v=>
   simp only [HmsgTape.one,if_pos inside,seen] at path
   obtain ⟨rfl,rfl,rfl⟩:=pure_path.mp path
   exact valid.publicRead q v seen
 | none=>
   simp only [HmsgTape.one,if_pos inside,seen,map_eq_bind_pure_comp] at path
   obtain ⟨y,tail,rfl,h⟩:=HmsgPath.right.mp path
   obtain ⟨rfl,rfl,rfl⟩:=pure_path.mp h
   exact valid.fresh q y seen (all.2 y List.mem_cons_self)

theorem one_public [DecidableEq Vertex]{D P}(E:Finset Query)(t:Table Vertex)(aux:Aux E)(r:Query)(l:Log)(s:SaltAccount.State)
 (base:History D P s l.events){xs ys out}(run:Run E (JournalSalt.one E t aux (.inl (.inl r)) l) s xs ys out)
 (all:Allowed D P xs ys)(done:out.result.1.isSome):History D P out.state out.result.2.events:=by
 unfold JournalSalt.one at run
 cases fuel:l.machine.fuel with
 | zero=>rw [fuel] at run;obtain ⟨_,_,rfl⟩:=(HmsgCounts.pure_run ..).mp run;contradiction
 | succ k=>
   rw [fuel] at run
   by_cases inc:r∈E
   · simp only [dif_pos inc] at run
     obtain ⟨v,w,as,bs,cs,ds,rfl,rfl,p,z,rfl⟩:=play_step_path _ _ _ _ run
     obtain ⟨_,_,rfl⟩:=(HmsgCounts.pure_run ..).mp z
     exact read_history base E r inc p all.first
   · simp only [dif_neg inc] at run
     obtain ⟨_,_,rfl⟩:=(HmsgCounts.pure_run ..).mp run;exact base

theorem one_row [DecidableEq Vertex]{D P}(E:Finset Query)(t:Table Vertex)(aux:Aux E)(m:Message)(l:Log)(s:SaltAccount.State)
 (base:History D P s l.events){xs ys out}(run:Run E (JournalSalt.one E t aux (.inr m) l) s xs ys out)
 (all:Allowed D P xs ys)(clear:out.flagged=false)(done:out.result.1.isSome):History D P out.state out.result.2.events:=by
 unfold JournalSalt.one at run
 obtain ⟨v,w,as,bs,cs,ds,rfl,rfl,p,z,rfl⟩:=play_step_path _ _ _ _ run
 obtain ⟨d,rfl,rfl,rfl⟩:=row_path E m s p
 have donor:D d.2.2.val:=all.first.1 d List.mem_cons_self
 have clean:(rowStep s m d).flagged=false:=(Bool.or_eq_false_iff.mp clear).1
 change Run E (rowResult m (rowStep s m d).result.1 l (rowStep s m d).result.2) (rowStep s m d).state cs ds w at z
 unfold rowResult at z
 split at z
 · obtain ⟨_,_,rfl⟩:=(HmsgCounts.pure_run ..).mp z;contradiction
 · cases win:(rowStep s m d).result.2 with
   | none=>
     rw [win] at z
     obtain ⟨_,_,rfl⟩:=(HmsgCounts.pure_run ..).mp z
     exact base.row m d _ none donor clean win.symm (by intro i y h;cases h)
   | some i=>
     rw [win] at z
     obtain ⟨read,rest,ls,lr,rs,rr,_,_,one,term,rfl⟩:=play_step_path _ _ _ _ z
     obtain ⟨_,_,a,seen,rfl⟩:=winner_path E s m d i win one
     obtain ⟨_,_,rfl⟩:=(HmsgCounts.pure_run ..).mp term
     exact base.row m d _ (some (i,a)) donor clean win.symm (by intro j b eq;cases eq;exact seen)

theorem history_one [DecidableEq Vertex]{D P}(E:Finset Query)(t:Table Vertex)(aux:Aux E)(q:Script.Domain)(l:Log)(s:SaltAccount.State)
 (base:History D P s l.events){xs ys out}(run:Run E (JournalSalt.one E t aux q l) s xs ys out)
 (all:Allowed D P xs ys)(clear:out.flagged=false)(done:out.result.1.isSome):History D P out.state out.result.2.events:=by
 rcases q with (r|m)
 · rcases r with (r|v)
   · exact one_public E t aux r l s base run all done
   · obtain ⟨_,_,rfl⟩:=(HmsgCounts.pure_run ..).mp run;exact base
 · exact one_row E t aux m l s base run all clear done
#print axioms history_one
end
end ShrincsGolfCandidate.Caps2833.Security.HmsgTape
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.HmsgTape
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest Logical PublicPlant Blind Issued ResidualCoins
open CacheWalk AdaptiveBalance JournalSalt HmsgCounts HmsgPath
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

theorem history_atomic [DecidableEq Vertex]{D P A}(E:Finset Query)(t:Table Vertex)(aux:Aux E)
 (p:OracleComp Script A)(l:Log)(s:SaltAccount.State)(base:History D P s l.events)
 {xs ys out}(run:Run E (atomic E t aux p l) s xs ys out)
 (all:Allowed D P xs ys)(clear:out.flagged=false)(done:out.result.1.isSome):History D P out.state out.result.2.events:=by
 induction p using OracleComp.inductionOn generalizing l s xs ys out with
 | pure x=>obtain ⟨_,_,rfl⟩:=(HmsgCounts.pure_run ..).mp run;exact base
 | query_bind q tail ih=>
   simp only [atomic,construct_query_bind] at run
   obtain ⟨v,w,a,b,c,e,rfl,rfl,left,right,rfl⟩:=play_bind_path _ _ _ _ run
   obtain ⟨good,ok⟩:=Bool.or_eq_false_iff.mp clear
   cases ret:v.result.1 with
   | none=>rw [ret] at right;obtain ⟨_,_,rfl⟩:=(HmsgCounts.pure_run ..).mp right;contradiction
   | some y=>
     rw [ret] at right
     change History D P w.state w.result.2.events
     exact ih y v.result.2 v.state (history_one E t aux q l s base left all.first good (by simp [ret])) right all.last ok done

theorem history_active [DecidableEq Vertex]{D P}(E:Finset Query)(t:Table Vertex)(aux:Aux E)(plan:SharedCoins.Plan)(Q:Nat)
 {xs ys out}(run:Run E (active E t aux plan Q) SaltAccount.start xs ys out)
 (all:Allowed D P xs ys)(win:wins out):History D P out.state out.result.2.events:=
 history_atomic E t aux (game plan) (startLog t Q) SaltAccount.start (History.start _ _) run all win.2.1 (by simp [win.1])
#print axioms history_active
end
end ShrincsGolfCandidate.Caps2833.Security.HmsgTape
end

section

namespace ShrincsGolfCandidate.Caps2833.Security.HmsgTape
open ShrincsGolf Forest CacheWalk JournalSalt F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

private theorem actual_pool {N Q : Nat} (rs : Fin N → Roll) (ys : Fin Q → Advance.Answer)
    {s : SaltAccount.State} {es : List Event}
    (hist : History (fun y => ∃ j, ((rs j).2.2 : Good).val = y) (fun y => ∃ j, ys j = y) s es) :
    receipts es ⊆ Tape.pool N (fun i => (rs i).2.2) := by
  intro rec member
  obtain ⟨entry,inside,extracted⟩ := List.mem_filterMap.mp member
  cases entry with
  | publicRead q y => cases extracted
  | row m x n result =>
    cases result with
    | none => cases extracted
    | some sample =>
      obtain ⟨i,y⟩ := sample
      obtain ⟨j,src⟩ := hist.signedValues m x n i y inside
      change (decode y).map ForestReceipt.receipt = some rec at extracted
      cases good : decode y with
      | none => simp [good] at extracted
      | some d =>
        simp only [good,Option.map_some,Option.some.injEq] at extracted
        apply List.mem_ofFn.mpr
        refine ⟨j,?_⟩
        have dec : decode (rs j).2.2.val = some d := src ▸ good
        simpa [Tape.rawReceipt,dec] using extracted

/-- Every clean target comes from a public draw, with its signers in the independent donor tape. -/
theorem selected_of_history {N Q : Nat} (rs : Fin N → Roll) (ys : Fin Q → Advance.Answer)
    {s : SaltAccount.State} {es : List Event}
    (hist : History (fun y => ∃ j, ((rs j).2.2 : Good).val = y) (fun y => ∃ j, ys j = y) s es)
    (target : Target es) :
    ∃ j : Fin Q, Tape.selected (bgsCoveredList (Tape.pool N (fun i => (rs i).2.2))) (ys j) := by
  obtain ⟨_,q,y,publicRead,unused,d,decoded,covered⟩ := target
  have accepted : Advance.hmsgAccept y = true := by simp [Advance.hmsgAccept,decoded]
  rcases hist.source q y (hist.publicSeen q y publicRead) accepted with ⟨j,chosen⟩ | issued
  · refine ⟨j,d,chosen ▸ decoded,?_⟩
    exact bgsCoveredList_mono (actual_pool rs ys hist) _ covered
  · obtain ⟨m,x,n,i,z,mem,addr⟩ := issued
    exact (unused m x n i z mem addr).elim

#print axioms selected_of_history
end
end ShrincsGolfCandidate.Caps2833.Security.HmsgTape
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.HmsgCounts
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest Logical PublicPlant Blind Issued ResidualCoins
open CacheWalk AdaptiveBalance HmsgTape HmsgPath JournalSalt
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

structure Usage (s l:Log)(xs:List Roll)(ys:List Advance.Answer):Prop where
  rows:rowCount s.events+xs.length=rowCount l.events
  raw:l.machine.fuel+ys.length≤s.machine.fuel

theorem Usage.refl (s:Log):Usage s s [] []:=⟨Nat.add_zero _,le_of_eq (Nat.add_zero _)⟩
theorem Usage.trans {s a b:Log}{xs xs' ys ys'}(sa:Usage s a xs ys)(ab:Usage a b xs' ys'):
    Usage s b (xs++xs') (ys++ys'):=by
  obtain ⟨eq,le⟩:=sa;obtain ⟨eq',le'⟩:=ab
  constructor <;>simp only [List.length_append] <;>omega

theorem row_state (l:Log)(m:Message)(x:Advance.Answer)(stop:Option Nat)(winner:Option (Nat×Advance.Answer))(d:Roll):
    Usage l (rowState l m x stop winner) [d] []:=by
  constructor
  · simp [rowState,HmsgTape.rowCount,List.filter_cons,HmsgTape.isRow]
  · simp [rowState]

theorem row_usage (E:Finset Query)(m:Message)(s:SaltAccount.State)(l:Log)(d:Roll)
    {xs ys out}(run:Run E (rowResult m (rowStep s m d).result.1 l (rowStep s m d).result.2)
       (rowStep s m d).state xs ys out):
    Usage l out.result.2 (d::xs) ys:=by
  unfold rowResult at run
  split at run
  · obtain ⟨rfl,rfl,rfl⟩:=(pure_run ..).mp run
    exact row_state .. 
  · cases h:(rowStep s m d).result.2 with
    | none=>
      rw [h] at run;obtain ⟨rfl,rfl,rfl⟩:=(pure_run ..).mp run
      exact row_state ..
    | some j=>
      rw [h] at run
      obtain ⟨read,z,as,bs,cs,ds,rfl,rfl,get,ret,rfl⟩:=play_step_path _ _ _ _ run
      obtain ⟨rfl,rfl,v,_,rfl⟩:=winner_path _ _ _ _ _ h get
      obtain ⟨rfl,rfl,rfl⟩:=(pure_run ..).mp ret
      exact row_state ..

private theorem site_fuel [DecidableEq Vertex](t:Table Vertex)(q:Query)(s:JournalSalt.State)(v:Sample):
    (JournalSalt.site t q s v).2.fuel=s.fuel:=by cases h:s.cache.memo q <;>simp [JournalSalt.site,h]

theorem one_usage [DecidableEq Vertex](E:Finset Query)(t:Table Vertex)(u:Aux E)(q:Script.Domain)(l:Log)(s:SaltAccount.State)
    {xs ys out}(run:Run E (JournalSalt.one E t u q l) s xs ys out):
    Usage l out.result.2 xs ys:=by
  cases q with
  | inr m=>
    obtain ⟨first,z,as,bs,cs,ds,rfl,rfl,head,tail,rfl⟩:=play_step_path _ _ _ _ run
    obtain ⟨d,rfl,rfl,rfl⟩:=row_path E m s head
    apply row_usage E m s l d (xs:=cs) (ys:=ds) (out:=z)
    cases h:(rowStep s m d).result with
    | mk x i=>rw [h] at tail;exact tail
  | inl req=>
    cases req with
    | inr d=>
      obtain ⟨rfl,rfl,rfl⟩:=(pure_run ..).mp run
      exact ⟨Nat.add_zero _,le_of_eq (Nat.add_zero _)⟩
    | inl r=>
      unfold JournalSalt.one at run
      cases f:l.machine.fuel with
      | zero=>
        rw [f] at run;obtain ⟨rfl,rfl,rfl⟩:=(pure_run ..).mp run
        exact Usage.refl _
      | succ k=>
        rw [f] at run
        by_cases inc:r∈E
        · simp only [dif_pos inc] at run
          obtain ⟨first,z,as,bs,cs,ds,rfl,rfl,head,tail,rfl⟩:=play_step_path _ _ _ _ run
          obtain ⟨rfl,rfl,rfl⟩:=(pure_run ..).mp tail
          obtain ⟨rfl,used⟩:=raw_path _ _ _ head
          have bound:bs.length≤1:=by rcases used with ⟨rfl,_⟩|⟨_,_,_,rfl,_⟩ <;>simp
          constructor
          · simp [join,rawPublic,HmsgTape.rowCount,List.filter_cons,HmsgTape.isRow]
          · simp only [join,rawPublic,site_fuel,List.append_nil];omega
        · simp only [dif_neg inc] at run
          obtain ⟨rfl,rfl,rfl⟩:=(pure_run ..).mp run
          exact ⟨Nat.add_zero _,by change k+0≤l.machine.fuel;omega⟩

theorem atomic_usage [DecidableEq Vertex]{A:Type}(E:Finset Query)(t:Table Vertex)(u:Aux E)(p:OracleComp Script A)(l:Log)
    (s:SaltAccount.State){xs ys out}(run:Run E (atomic E t u p l) s xs ys out):
    Usage l out.result.2 xs ys:=by
  induction p using OracleComp.inductionOn generalizing l s xs ys out with
  | pure a=>
    obtain ⟨rfl,rfl,rfl⟩:=(pure_run ..).mp run
    exact Usage.refl _
  | query_bind q tail ih=>
    simp only [atomic,construct_query_bind] at run
    obtain ⟨v,z,as,bs,cs,ds,rfl,rfl,start,finish,rfl⟩:=play_bind_path _ _ _ _ run
    have left:=one_usage E t u q l s start
    have right:Usage v.result.2 z.result.2 cs ds:=by
      cases h:v.result.1 with
      | none=>
        rw [h] at finish;obtain ⟨rfl,rfl,rfl⟩:=(pure_run ..).mp finish
        exact Usage.refl _
      | some x=>rw [h] at finish;exact ih x v.result.2 v.state finish
    exact left.trans right

theorem active_counts [DecidableEq Vertex](E:Finset Query)(t:Table Vertex)(u:Aux E)(plan:SharedCoins.Plan)(Q:Nat)
    {xs ys out}(run:Run E (active E t u plan Q) SaltAccount.start xs ys out)(hit:HmsgTape.wins out):
    xs.length≤F5_2871.OccNumeric.life ∧ ys.length≤Q:=by
  have H:=atomic_usage E t u (game plan) (startLog t Q) SaltAccount.start run
  have hx:xs.length=rowCount out.result.2.events:=by simpa [startLog,HmsgTape.rowCount] using H.rows
  exact ⟨hx ▸ hit.2.2.1,by have B:=H.raw;change out.result.2.machine.fuel+ys.length≤Q at B;omega⟩
#print axioms active_counts
end
end ShrincsGolfCandidate.Caps2833.Security.HmsgCounts
end

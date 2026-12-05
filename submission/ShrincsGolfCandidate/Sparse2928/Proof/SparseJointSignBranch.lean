import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointComparison
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointSignCreditTags
namespace ShrincsGolfCandidate.Sparse2928.JointCoupling
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3 V3.Requests V3.BlindCore V3.SparseBlindGame JointSecurity JointIdeal
open V3.SecPlanting (Words)
open scoped ENNReal
set_option maxHeartbeats 380000
set_option maxRecDepth 9500
attribute [local irreducible] PublicSign.sign
variable {E : Finset Query}

/-- Signing-read continuation after the tape has returned one hidden row. -/
noncomputable def afterRead {α : Type} (t:Tables E)(s:Running)(m:Message)
    (k:Option Wire.Signature→OracleComp Play α)(row:SparseAdvance.Row)(d:SparseAdvance.State)(flag:Bool) :=
  JointForward.run t.lo t.normal (do
    let (o,c) ← signingReads (reply s.hist s.shadow.seen row) s.credit
    match o with
    | none => pure (none,{s with credit:=c})
    | some (sig,hist,seen) => play t.hi (k sig) ⟨{s.shadow with seen:=seen},hist,c,⟨m,sig⟩::s.log⟩)
    ((s.shadow.seen,false),d,flag)

theorem afterRead_bad {α :Type}(t:Tables E)(s:Running)(m:Message)
    (k:Option Wire.Signature→OracleComp Play α)(row:SparseAdvance.Row)(d:SparseAdvance.State)
    (event:Outcome α→Prop)(hb:Includes t event):
    Pr[event|afterRead t s m k row d true]=1:=by
  apply probEvent_eq_one_iff.mpr
  refine ⟨by simp,?_⟩
  intro z hz
  have mark:=(Sticky.supported _ _ _ _ _ hz).2.2
  exact hb z (Or.inr (Or.inr (mark rfl)))

noncomputable def rowFinish (t:Tables E)(h:Hash)(s:Running)(m:Message)(row:SparseAdvance.Row):Running:=
  let hs:=newHistories h t.key s.hist (rowResult row)
  let recd:=stored t.lo (asPast hs.1) hs.2
  ⟨{s.shadow with seen:=recd},hs,SignCredit.charge (SignCredit.charged h t.key (rowResult row)) s.credit,
   ⟨m,evalWithAnswerFn h (PublicSign.sign t.key m)⟩::s.log⟩

theorem row_paid (t:Tables E)(memo:QueryCache HashSpec)(d:SparseAdvance.State)(s:Running)
    (inv:JointOpening.DigestMemo t.key memo d)(coh:SparseAdvance.Coherent d)
    (m:Message)(row:SparseAdvance.Row)(entry:d.signed m=some row)
    (valid:Sound t.lo s.shadow.seen)(sync:Synchronized (asPast s.hist.1) s.hist.2 s.shadow.seen)
    (w:Words E)(c:Credit)(lim:(SignCredit.charged (t.complete memo w) t.key (rowResult row)).length≤c.left):
    let h:=t.complete memo w
    let hs:=newHistories h t.key s.hist (rowResult row)
    let seen:=stored t.lo (asPast hs.1) hs.2
    project t.lo t.normal (signingReads (reply s.hist s.shadow.seen row) c) (s.shadow.seen,false)=
      pure ((some (evalWithAnswerFn h (PublicSign.sign t.key m),hs,seen),
       SignCredit.charge (SignCredit.charged h t.key (rowResult row)) c),seen,false):=
  (SignCredit.installed t.key t.lower t.upper t.normal E memo w d coh inv m row entry
    s.hist s.shadow.seen valid sync false).2 c lim

theorem afterRead_good {α :Type}(t:Tables E)(memo:QueryCache HashSpec)(d:SparseAdvance.State)(s:Running)
    (inv:JointOpening.DigestMemo t.key memo d)(coh:SparseAdvance.Coherent d)
    (m:Message)(row:SparseAdvance.Row)(entry:d.signed m=some row)
    (valid:Sound t.lo s.shadow.seen)(sync:Synchronized (asPast s.hist.1) s.hist.2 s.shadow.seen)
    (w:Words E)(k:Option Wire.Signature→OracleComp Play α)
    (lim:(SignCredit.charged (t.complete memo w) t.key (rowResult row)).length≤s.credit.left):
    afterRead t s m k row d false=exec t (k (evalWithAnswerFn (t.complete memo w) (PublicSign.sign t.key m)))
      (rowFinish t (t.complete memo w) s m row) d:=by
  have got:=row_paid t memo d s inv coh m row entry valid sync w s.credit lim
  unfold afterRead
  rw [JointForward.run_bind]
  unfold JointForward.run
  rw [got,simulateQ_pure,StateT.run_pure,pure_bind]
  rfl

theorem charged_length_fixed (t:Tables E)(memo:QueryCache HashSpec)(d:SparseAdvance.State)(s:Running)
    (inv:JointOpening.DigestMemo t.key memo d)(coh:SparseAdvance.Coherent d)
    (m:Message)(row:SparseAdvance.Row)(entry:d.signed m=some row)
    (valid:Sound t.lo s.shadow.seen)(sync:Synchronized (asPast s.hist.1) s.hist.2 s.shadow.seen)
    (w v:Words E):
    (SignCredit.charged (t.complete memo w) t.key (rowResult row)).length =
    (SignCredit.charged (t.complete memo v) t.key (rowResult row)).length:=by
  let a:=(SignCredit.charged (t.complete memo w) t.key (rowResult row)).length
  let b:=(SignCredit.charged (t.complete memo v) t.key (rowResult row)).length
  let c:Credit:=⟨a+b,[]⟩
  have l:a≤c.left:=Nat.le_add_right _ _
  have r:b≤c.left:=Nat.le_add_left _ _
  have left:=row_paid t memo d s inv coh m row entry valid sync w c l
  have right:=row_paid t memo d s inv coh m row entry valid sync v c r
  let f : ((Option Signed × Credit) × Monitor)→Nat:=fun z=>z.1.2.left
  have eq:=congrArg (fun p=>f <$> p) (left.symm.trans right)
  simp only [map_pure] at eq
  have inj {x y:Nat} (e:(pure x:OracleComp SparseAdvance.TapeSpec Nat)=pure y):x=y:=by
    have mem:x∈support (pure y:OracleComp SparseAdvance.TapeSpec Nat):=by rw [←e];simp
    simpa only [mem_support_pure_iff] using mem
  have delta:=inj eq
  change a+b-a=a+b-b at delta
  change a=b
  omega

private theorem drive_repeat (d:SparseAdvance.State)(m:Message)(row:SparseAdvance.Row)
    (found:d.signed m=some row):
    (JointForward.drive (.inr m)).run (d,false)=pure (row,d,false):=by
  have mark : @decide (JointCost.advanceMark d (.inr m) row) (Classical.propDecidable _)=false :=
    @decide_eq_false _ (Classical.propDecidable _) (fun h=>by have e:=h.1;rw [found] at e;cases e)
  simp only [JointForward.drive,StateT.run,SparseAdvance.programmed,SparseAdvance.signFrom,found,map_pure,pure_bind,mark,Bool.false_or]

noncomputable def freshFlag (d:SparseAdvance.State)(m:Message)(row:SparseAdvance.Row):Bool:=
  @decide (JointCost.advanceMark d (.inr m) row) (Classical.propDecidable _)

private theorem drive_fresh (d:SparseAdvance.State)(m:Message)(free:d.signed m=none):
    (JointForward.drive (.inr m)).run (d,false)=
      (fun raw=>(SparseAdvance.effective d m raw,SparseAdvance.install d m (SparseAdvance.effective d m raw),
        freshFlag d m (SparseAdvance.effective d m raw))) <$> SparseAdvance.draw:=by
  simp only [JointForward.drive,StateT.run,SparseAdvance.programmed,SparseAdvance.signFrom,free,
    bind_map_left,Functor.map_map,Bool.false_or,←map_eq_pure_bind]
  rfl

theorem play_move {α:Type}(t:Tables E)(q:Play.Domain)(k:Play.Range q→OracleComp Play α)(s:Running):
    play t.hi (Play.query q >>= k) s=move t.hi q s >>= fun z=>match z.1 with
    | none=>pure (none,z.2)
    | some y=>play t.hi (k y) z.2:=by
  rw [play,construct_query_bind]
  apply bind_congr
  rintro ⟨v,s⟩;cases v <;>rfl

theorem exec_sign_row {α : Type}(t:Tables E)(s:Running)(m:Message)
    (k:Option Wire.Signature→OracleComp Play α)(d:SparseAdvance.State)(room:¬LIFETIME≤s.log.length):
    exec t (Play.query (.inr m) >>= k) s d=
      (JointForward.drive (.inr m)).run (d,false) >>= fun z=>afterRead t s m k z.1 z.2.1 z.2.2:=by
  rw [exec,play_move t (.inr m) k s]
  simp only [move,room,if_false,JointForward.run_bind,JointForward.tape_query,
    bind_assoc,pure_bind,startAt,afterRead]
  apply bind_congr
  rintro ⟨r,d,flag⟩
  apply bind_congr
  rintro ⟨⟨⟨o,c⟩,mon⟩,drv⟩
  cases o with
  | none=>simp only [JointForward.run_pure,pure_bind]
  | some o=>rcases o with ⟨sig,hist,seen⟩;simp only [JointForward.run_pure,pure_bind]

theorem exec_sign_repeat {α : Type}(t:Tables E)(s:Running)(m:Message)
    (k:Option Wire.Signature→OracleComp Play α)(d:SparseAdvance.State)(room:¬LIFETIME≤s.log.length)
    (row:SparseAdvance.Row)(found:d.signed m=some row):
    exec t (Play.query (.inr m) >>= k) s d=afterRead t s m k row d false:=by
  rw [exec_sign_row t s m k d room,drive_repeat d m row found,pure_bind]

theorem exec_sign_fresh {α : Type}(t:Tables E)(s:Running)(m:Message)
    (k:Option Wire.Signature→OracleComp Play α)(d:SparseAdvance.State)(room:¬LIFETIME≤s.log.length)
    (free:d.signed m=none):
    exec t (Play.query (.inr m) >>= k) s d=SparseAdvance.draw >>= fun raw=>
      afterRead t s m k (SparseAdvance.effective d m raw) (SparseAdvance.install d m (SparseAdvance.effective d m raw))
        (freshFlag d m (SparseAdvance.effective d m raw)) :=by
  rw [exec_sign_row t s m k d room,drive_fresh d m free,bind_map_left]
end ShrincsGolfCandidate.Sparse2928.JointCoupling
#print axioms ShrincsGolfCandidate.Sparse2928.JointCoupling.charged_length_fixed
#print axioms ShrincsGolfCandidate.Sparse2928.JointCoupling.exec_sign_fresh

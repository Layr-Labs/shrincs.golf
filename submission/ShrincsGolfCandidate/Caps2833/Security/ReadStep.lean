import ShrincsGolfCandidate.Caps2833.Security.SaltCache
import ShrincsGolfCandidate.Caps2833.Security.Ledger
import ShrincsGolfCandidate.Caps2833.Security.LabelWeights
import ShrincsGolfCandidate.Caps2833.Security.ForestCalls
import ShrincsGolfCandidate.Caps2833.Security.ReadInputs
import ShrincsGolfCandidate.Caps2833.Security.SaltKey
import ShrincsGolfCandidate.Caps2833.Forest.PublicFilter

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.Blind
open ShrincsGolf OracleComp
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

abbrev Decode (D:Type) := Query→Option (Frame D)

def canonical {D:Type} (t:Table D) (dec:Decode D) (res:Hash) (q:Query) : BitVec 256 := by
  classical
  exact match dec q with
  | none=>res q
  | some f=>if f.Matches t then (t f.site).1 else res q

def PairHidden {D:Type} (seen:Record D) (f:Frame D) : Prop :=
 ∃a∈f.inputs,∃b∈f.inputs,a.1≠b.1 ∧ seen a.1=none ∧ seen b.1=none

def attempt {D:Type} (usePair:Bool) (seen:Record D) (f:Frame D) (site:D) (claim:Label) : Test D := by
  classical
  exact if usePair then if w:PairHidden seen f then
   let a:=w.choose
   let b:=w.choose_spec.2.choose
   .pair a.1 b.1 w.choose_spec.2.choose_spec.2.1 a.2 b.2 else .single site claim else .single site claim

theorem attempt_succeeds {D:Type} (t:Table D) (usePair:Bool) (seen:Record D) (f:Frame D) (site:D) (claim:Label)
 (g:inspect seen f.inputs=.guess site claim) (truth:f.Matches t) : (attempt usePair seen f site claim).Hit seen t := by
 classical
 have state:=inspect_guess g
 have one:(Test.single site claim).Hit seen t:=⟨state.1,truth _ state.2⟩
 unfold attempt
 split
 · split
   · rename_i h
     exact ⟨h.choose_spec.2.choose_spec.2.2.1,h.choose_spec.2.choose_spec.2.2.2,
       truth _ h.choose_spec.1,truth _ h.choose_spec.2.choose_spec.1⟩
   · exact one
 · exact one

/-- The locally observable action. A hidden input may only be tested; the program
never branches on the result of that silent test. -/
inductive Action (D:Type) where
 | free
 | take (site:D)
 | mismatch (site:D)
 | check (output:D) (trial:Test D)

def action {D:Type} (paired:Query→Bool) (dec:Decode D) (q:Query) (seen:Record D) : Action D :=
 match dec q with
 | none=>.free
 | some f=>match inspect seen f.inputs with
   | .known=>.take f.site
   | .different=>.mismatch f.site
   | .guess d x=>.check f.site (attempt (paired q) seen f d x)

def Action.out {D:Type} (t:Table D) (res:Hash) (q:Query) : Action D→BitVec 256
 | .take d=>(t d).1
 | _=>res q

def Action.silent {D:Type} (t:Table D) (seen:Record D) : Action D→Prop
 | .check _ v=>v.Hit seen t
 | _=>False

theorem action_agrees {D:Type} (paired:Query→Bool) (t:Table D) (dec:Decode D) (res:Hash) (q:Query) (seen:Record D)
 (sound:Sound t seen) (clean:¬(action paired dec q seen).silent t seen) :
 (action paired dec q seen).out t res q=canonical t dec res q := by
 classical
 cases hf:dec q with
 | none=>simp only [action,canonical,hf,Action.out]
 | some f=>
   cases hi:inspect seen f.inputs with
   | known=>have matched:f.Matches t:=fun p hp=>(inspect_known sound hi p hp).2
            simp only [action,canonical,hf,hi,matched,if_true,Action.out]
   | different=>have bad:=inspect_different sound hi
                simp only [action,canonical,hf,hi,bad,if_false,Action.out,Frame.Matches]
   | guess d x=>
      have bad:¬f.Matches t:=fun yes=>clean (by simpa only [action,hf,hi,Action.silent] using attempt_succeeds t (paired q) seen f d x hi yes)
      simp only [action,canonical,hf,hi,bad,if_false,Action.out]

#print axioms action_agrees
end
end ShrincsGolfCandidate.Caps2833.Security.Blind
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Blind
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

abbrev Residual := Query→Sample

/-- The extra seed component of a tested residual is independent padding.
Only its first component ever serves as a physical SHA reply. -/
def fixedMonitor {D:Type} [DecidableEq D] (g:Table D) (res:Residual) :
  QueryImpl (Blind D) (StateT (Record D×Bool) ProbComp)
 | .inl (.inl (.inr q))=>fun state=>pure ((res q).1,state)
 | .inl q=>records g q
 | .inr (q,target)=>fun (st,bad)=>pure (res q,st,bad || decide ((resolveTarget g target).Hit (res q)))

def reveal {D:Type} (d:D) : OracleComp (Blind D) Sample := (Blind D).query (.inl (.inr (.inl d)))
def plain {D:Type} (q:Query) : OracleComp (Blind D) (BitVec 256) :=(Blind D).query (.inl (.inl (.inr q)))

def execute {D:Type} (q:Query) (form:Form) : Action D→OracleComp (Blind D) (BitVec 256)
 | .free=>plain q
 | .take d=>Prod.fst <$> reveal d
 | .mismatch d=>Prod.fst <$> test q (.inl (d,form))
 | .check d x=>do probe x;Prod.fst <$> test q (.inl (d,form))

def Action.record {D:Type} [DecidableEq D] (t:Table D) (seen:Record D) : Action D→Record D
 | .take d=>Function.update seen d (some (t d))
 | _=>seen

def Action.outputHit {D:Type} (t:Table D) (form:Form) (y:Sample) : Action D→Prop
 | .mismatch d=>(form.label (t d)).Hit y
 | .check d _=>(form.label (t d)).Hit y
 | _=>False

def Action.silentBit {D:Type} (t:Table D) (st:Record D) : Action D→Bool
 | .check _ v=>decide (v.Hit st t)
 | _=>false

def Action.outputBit {D:Type} (t:Table D) (form:Form) (y:Sample) : Action D→Bool
 | .mismatch d=>decide ((form.label (t d)).Hit y)
 | .check d _=>decide ((form.label (t d)).Hit y)
 | _=>false

theorem Action.silentBit_iff {D:Type} (a:Action D) (t:Table D) (st:Record D) :
 a.silentBit t st=true ↔ a.silent t st := by cases a <;>simp [silentBit,silent]

theorem Action.outputBit_iff {D:Type} (a:Action D) (t:Table D) (form:Form) (y:Sample) :
 a.outputBit t form y=true ↔ a.outputHit t form y := by cases a <;>simp [outputBit,outputHit]

/-- The blind instruction sequence records the same disclosed sites and tests
both the guessed inputs and the unseen residual output when required. -/
theorem execute_fixed {D:Type} [DecidableEq D] (q:Query) (t:Table D) (res:Residual) (st:Record D) (b:Bool) (form:Form) (a:Action D) :
  (simulateQ (fixedMonitor t res) (execute q form a)).run (st,b) =
    pure (a.out t (fun q=>(res q).1) q,a.record t st,(b || a.silentBit t st) || a.outputBit t form (res q)) := by
  cases a <;>simp only [execute,plain,reveal,test,probe,map_eq_bind_pure_comp,simulateQ_bind,simulateQ_spec_query,simulateQ_pure,fixedMonitor,records,Action.out,Action.record,Action.silentBit,Action.outputBit,resolveTarget,Bool.or_false,Function.comp_def,StateT.run_bind,StateT.run_pure,StateT.run,pure_bind] <;>rfl

#print axioms execute_fixed
end
end ShrincsGolfCandidate.Caps2833.Security.Blind
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Blind
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

abbrev Memory:=Query→Option (BitVec 256)
structure Cache (D:Type) where
  seen:Record D
  memo:Memory

def Cache.Correct {D:Type} (s:Cache D) (t:Table D) (hash:Hash):Prop :=
  Sound t s.seen ∧ ∀q v,s.memo q=some v→v=hash q

def Action.commit {D:Type} [DecidableEq D] (q:Query) (form:Form) (seen:Record D) : Action D→OracleComp (Blind D) (BitVec 256×Record D)
 | .take d=>do let v←reveal d; pure (v.1,Function.update seen d (some v))
 | .free=>do let u←execute q form .free; pure (u,seen)
 | .mismatch d=>do let u←execute q form (.mismatch d);pure (u,seen)
 | .check d x=>do let u←execute q form (.check d x);pure (u,seen)

theorem commit_fixed {D:Type} [DecidableEq D] (q:Query) (t:Table D) (res:Residual) (st:Record D) (b:Bool) (form:Form) (a:Action D) :
  (simulateQ (fixedMonitor t res) (a.commit q form st)).run (st,b)=
    pure ((a.out t (fun q=>(res q).1) q,a.record t st),a.record t st,(b || a.silentBit t st) || a.outputBit t form (res q)) := by
  cases a <;>simp only [Action.commit,simulateQ_bind,StateT.run_bind,simulateQ_pure,StateT.run_pure,execute_fixed,
     reveal,simulateQ_spec_query,fixedMonitor,records,Action.record,Action.silentBit,Action.outputBit,
     Action.out,Bool.or_false,StateT.run,pure_bind] <;>rfl

/-- Only the first encounter with a physical raw request queries random residuals
or tests a hidden value. Subsequent reads use the original reply verbatim. -/
def cached {D:Type} [DecidableEq D] (paired:Query→Bool) (dec:Decode D) (kind:Query→Form) (q:Query) (s:Cache D) :
  OracleComp (Blind D) (BitVec 256×Cache D) := by
  classical
  exact match s.memo q with
   | some v=>pure (v,s)
   | none=>do let (v,seen)←(action paired dec q s.seen).commit q (kind q) s.seen
              pure (v,⟨seen,Function.update s.memo q (some v)⟩)

theorem action_sound {D:Type} [DecidableEq D] (t:Table D) (st:Record D) (ok:Sound t st) (a:Action D) :
  Sound t (a.record t st) := by
  cases a with
  | free|mismatch _|check _ _=>exact ok
  | take d=>
    intro k v
    by_cases e:k=d
    · subst k;simp only [Action.record,Function.update_self,Option.some.injEq];exact Eq.symm
    · simpa only [Action.record,Function.update_of_ne e] using ok k v

/-- The measured blind transition either flags a bad event or answers the actual
planted SHA query and preserves every earlier answer, even as the visible set grows. -/
theorem cached_clean {D:Type} [DecidableEq D] (t:Table D) (res:Residual) (paired:Query→Bool) (dec:Decode D) (kind:Query→Form)
  (q:Query) (s:Cache D) (ok:s.Correct t (canonical t dec (fun q=>(res q).1))) :
  ∃ (y:BitVec 256) (s':Cache D) (flag:Bool),
     (simulateQ (fixedMonitor t res) (cached paired dec kind q s)).run (s.seen,false)=pure ((y,s'),s'.seen,flag) ∧
     (flag=false→y=canonical t dec (fun q=>(res q).1) q ∧ s'.Correct t (canonical t dec (fun q=>(res q).1))) := by
  classical
  cases prev:s.memo q with
  | some v=>
    refine ⟨v,s,false,?_,fun _=>⟨ok.2 q v prev,ok⟩⟩
    simp [cached,prev,simulateQ_pure,StateT.run_pure]
  | none=>
    let a:=action paired dec q s.seen
    let y:=a.out t (fun q=>(res q).1) q
    let next:Cache D:=⟨a.record t s.seen,Function.update s.memo q (some y)⟩
    refine ⟨y,next,(a.silentBit t s.seen || a.outputBit t (kind q) (res q)),?_,?_⟩
    · simp only [cached,prev,simulateQ_bind,StateT.run_bind,simulateQ_pure,StateT.run_pure,commit_fixed,pure_bind,Bool.false_or,y,a,next]
    · intro clean
      have silent:¬a.silent t s.seen := fun e=>by simp only [(a.silentBit_iff t s.seen).mpr e,Bool.true_or,Bool.true_eq_false] at clean
      have same:y=canonical t dec (fun q=>(res q).1) q:=action_agrees paired t dec _ q _ ok.1 silent
      refine ⟨same,action_sound t s.seen ok.1 a,?_⟩
      intro k v h
      by_cases e:k=q
      · subst k;simp only [next,Function.update_self,Option.some.injEq] at h;exact h ▸ same
      · simp only [next,Function.update_of_ne e] at h;exact ok.2 k v h

#print axioms commit_fixed
#print axioms cached_clean
end
end ShrincsGolfCandidate.Caps2833.Security.Blind
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Blind
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

def Action.weight {D:Type} (form:Form) : Action D→Nat
 | .free | .take _ => 0
 | .mismatch _ =>form.weight
 | .check _ v=>v.weight+form.weight

private theorem bill_test {D:Type} (g:Table D) (q:Query) (target:Target D):
 billed g (test q target)=(fun y=>(y,target.weight)) <$> ($ᵗ Sample) := by
   conv_lhs=>rw [←bind_pure (test q target)]
   unfold test
   change (($ᵗ Sample) >>= fun u=>(fun a:Sample×Nat=>(a.1,a.2+target.weight)) <$> billed g (pure u))=_
   simp only [billed_pure,map_pure,Nat.zero_add,←map_eq_pure_bind]

private theorem bill_probe {D:Type} (g:Table D) (v:Test D):
 billed g (probe v)=pure ((),v.weight) := by
   conv_lhs=>rw [←bind_pure (probe v)]
   change ((fun a:Unit×Nat=>(a.1,a.2+v.weight)) <$> billed g (pure ()))=_
   simp only [billed_pure,map_pure,Nat.zero_add]

private theorem bill_plain {D:Type} (g:Table D) (q:Query):
 billed g (plain q)=(fun y=>(y,0)) <$> ($ᵗ BitVec 256) := by
   conv_lhs=>rw [←bind_pure (plain q)]
   change (($ᵗ BitVec 256) >>= fun y=>billed g (pure y))=_
   simp only [billed_pure,←map_eq_pure_bind]

private theorem bill_reveal {D:Type} (g:Table D) (d:D):
 billed g (reveal d)=pure (g d,0) := by
   conv_lhs=>rw [←bind_pure (reveal d)]
   change billed g (pure (g d))=_
   rfl

private theorem commit_billed {D:Type} [DecidableEq D] (g:Table D) (q:Query) (form:Form) (s:Record D)
 (a:Action D) (z:(BitVec 256×Record D)×Nat) (out:z∈support (billed g (a.commit q form s))) :
 z.2=a.weight form := by
   cases a with
   | take d=>
     simp only [Action.commit,billed_bind,bill_reveal,pure_bind,billed_pure,map_pure,Nat.zero_add,mem_support_pure_iff] at out
     subst z;rfl
   | free=>
     simp only [Action.commit,execute,billed_bind,bill_plain,bind_map_left,billed_pure,map_pure,Nat.zero_add,mem_support_bind_iff,mem_support_pure_iff] at out
     obtain ⟨_,_,rfl⟩:=out;rfl
   | mismatch d=>
     simp only [Action.commit,execute,billed_bind,billed_map,bill_test,Functor.map_map,bind_map_left,
        billed_pure,map_pure,Nat.zero_add,Function.comp_def,mem_support_bind_iff,mem_support_pure_iff] at out
     obtain ⟨_,_,rfl⟩:=out;rfl
   | check d v=>
     simp only [Action.commit,execute,billed_bind,billed_map,bill_probe,bill_test,pure_bind,Functor.map_map,bind_map_left,
       billed_pure,map_pure,Nat.zero_add,Function.comp_def,mem_support_bind_iff,mem_support_pure_iff] at out
     obtain ⟨_,_,rfl⟩:=out;exact Nat.add_comm ..

/-- The probability proof's exact integer invoice agrees pointwise with the
actual silent tests and output tests emitted by a cached SHA instruction. A
repeated SHA address has a zero invoice. -/
theorem billed_cached {D:Type} [DecidableEq D] (g:Table D) (paired:Query→Bool) (dec:Decode D)
  (kind:Query→Form) (q:Query) (s:Cache D) (z:(BitVec 256×Cache D)×Nat)
  (run:z∈support (billed g (cached paired dec kind q s))) :
  z.2=if (s.memo q).isSome then 0 else (action paired dec q s.seen).weight (kind q) := by
   cases old:s.memo q with
   | some a=>
     simp only [cached,old,billed_pure,mem_support_pure_iff] at run;subst z;rfl
   | none=>
     simp only [cached,old,billed_bind,billed_pure,map_pure,Nat.zero_add,mem_support_bind_iff,mem_support_pure_iff] at run
     obtain ⟨u,good,rfl⟩:=run
     exact commit_billed g q (kind q) s.seen _ u good

def PairsPriced {D:Type} (paired:Query→Bool) (dec:Decode D) (kind:Query→Form) (q:Query) (seen:Record D) : Prop :=
  ∀d v,action paired dec q seen=.check d v→v.weight+(kind q).weight≤merkleWeight+pairWeight

theorem charged_single {D:Type} (paired:Query→Bool) (dec:Decode D) (kind:Query→Form) (q:Query) (seen:Record D)
  (valid:PairsPriced paired dec kind q seen) :
 (action paired dec q seen).weight (kind q)≤merkleWeight+pairWeight := by
    cases act:action paired dec q seen with
    | free | take _=>exact Nat.zero_le _
    | mismatch d=>
      have bound: (kind q).weight≤merkleWeight:=by
        have eq:=(kind q).label_weight (0,0)
        exact eq ▸ ((kind q).label (0,0)).weight_le_merkle
      exact bound.trans (Nat.le_add_right ..)
    | check d v=>exact valid d v act

#print axioms billed_cached
#print axioms charged_single
end
end ShrincsGolfCandidate.Caps2833.Security.Blind
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Blind
open ShrincsGolf
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

def Extends {D:Type} (x y:Record D):Prop:=∀i z,x i=some z→y i=some z

theorem Action.extends {D:Type} [DecidableEq D] (a:Action D) (t:Table D) (x:Record D) (s:Sound t x) : Extends x (a.record t x) := by
   intro i z h
   cases a with
   | take d=>
     by_cases eq:i=d
     · subst i;have same:=s d z h;simp [Action.record,same]
     · simpa only [Action.record,Function.update_of_ne eq] using h
   | free|mismatch _|check _ _=>exact h

theorem visible_extends {D:Type} {x y:Record D} (more:Extends x y) {p:D×Label} (known:Visible x p):Visible y p := by
   obtain ⟨z,ok,eq⟩:=known;exact ⟨z,more _ _ ok,eq⟩

/-- A clean matching SHA call discloses its target, and all its claimed inputs
were already visible at the instant of the call. -/
theorem matching_action {D:Type} [DecidableEq D] (t:Table D) (paired:Query→Bool) (dec:Decode D)
  (q:Query) (s:Record D) (sound:Sound t s) (f:Frame D) (fd:dec q=some f) (matches_:f.Matches t)
  (clean:¬(action paired dec q s).silent t s) :
  action paired dec q s=.take f.site ∧ ∀p∈f.inputs,Visible s p := by
   cases seen:inspect s f.inputs with
   | known=>exact ⟨by simp [action,fd,seen],fun p hp=>(inspect_known sound seen p hp).1⟩
   | different=>exact False.elim ((inspect_different sound seen) matches_)
   | guess d x=>exact False.elim (clean (by simpa only [action,fd,seen,Action.silent] using attempt_succeeds t (paired q) s f d x seen matches_))

/-- If a differently encoded valid frame is evaluated, a matching projected
output is a recorded bad event, including when its alleged seed was never disclosed. -/
theorem different_action {D:Type} (t:Table D) (paired:Query→Bool) (dec:Decode D)
  (q:Query) (s:Record D) (sound:Sound t s) (f:Frame D) (fd:dec q=some f) (wrong:¬f.Matches t)
  (form:Form) (y:Sample) (clean:¬(action paired dec q s).outputHit t form y) :
  ¬(form.label (t f.site)).Hit y := by
   cases seen:inspect s f.inputs with
   | known=>exact False.elim (wrong fun p hp=>(inspect_known sound seen p hp).2)
   | different=>simpa only [action,fd,seen,Action.outputHit] using clean
   | guess d x=>simpa only [action,fd,seen,Action.outputHit] using clean

/-- An old evaluation continues to authenticate exactly the same addressed inputs
and output as the disclosure set grows, even if its query is replayed later. -/
def Origins {D:Type} (t:Table D) (dec:Decode D) (kind:Query→Form) (res:Residual) (s:Cache D):Prop :=
 ∀q v,s.memo q=some v→∀f,dec q=some f→
   (f.Matches t→s.seen f.site=some (t f.site) ∧ ∀p∈f.inputs,Visible s.seen p) ∧
   (¬f.Matches t→¬((kind q).label (t f.site)).Hit (res q))

theorem origins_insert {D:Type} [DecidableEq D] (t:Table D) (paired:Query→Bool) (dec:Decode D)
 (q:Query) (s:Cache D) (kind:Query→Form) (res:Residual) (v:BitVec 256)
 (old:Origins t dec kind res s) (sound:Sound t s.seen)
 (cIn:¬(action paired dec q s.seen).silent t s.seen)
 (cOut:¬(action paired dec q s.seen).outputHit t (kind q) (res q)) :
 Origins t dec kind res ⟨(action paired dec q s.seen).record t s.seen,Function.update s.memo q (some v)⟩ := by
    let a:=action paired dec q s.seen
    have more:=a.extends t s.seen sound
    intro k w present f fd
    by_cases same:k=q
    · subst k
      constructor
      · intro mat
        obtain ⟨taken,known⟩:=matching_action t paired dec q s.seen sound f fd mat cIn
        constructor
        · simp only [taken,Action.record,Function.update_self]
        · exact fun p hp=>visible_extends more (known p hp)
      · exact fun mismatch=>different_action t paired dec q s.seen sound f fd mismatch _ _ cOut
    · simp only [Function.update_of_ne same] at present
      obtain ⟨present',different⟩:=old k w present f fd
      exact ⟨fun mat=>⟨more _ _ (present' mat).1,fun p hp=>visible_extends more ((present' mat).2 p hp)⟩,different⟩

#print axioms matching_action
#print axioms origins_insert
end
end ShrincsGolfCandidate.Caps2833.Security.Blind
end

section

namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant
open ShrincsGolf Logical PacketWords Blind
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

/-- The source of a single physically encoded public input word, including its
exact projection and independent seed address. -/
inductive Arg where
 | zero
 | seed (i:SeedCoord)
 | step (a:Address)
 | tree (a:Address)

def Arg.read (t:Table Vertex) : Arg→Nat
 | .zero=>0
 | .seed i=>(t (.inl i)).2.val
 | .step a=>project 113 (publicAt t a)
 | .tree a=>project 112 (publicAt t a)

abbrev Items := List (Vertex×Label)

def Arg.claim : Arg→Nat→Option Items
 | .zero,v=>if v=0 then some [] else none
 | .seed i,v=>if hv:v<ChainSize then some [(.inl i,.seed ⟨v,hv⟩)] else none
 | .step a,v=>some [(.inr a,.chain v)]
 | .tree a,v=>some [(.inr a,.merkle v)]

def Matches (t:Table Vertex) (xs:Items) : Prop:=∀p∈xs,p.2.Matches (t p.1)

private theorem match_one (t:Table Vertex) (d:Vertex) (x:Label) : Matches t [(d,x)] ↔ x.Matches (t d) := by
  constructor
  · intro h;exact h _ (List.mem_singleton_self _)
  · intro h p hp;have eq:=List.mem_singleton.mp hp;subst p;exact h

theorem claim_iff (t:Table Vertex) (a:Arg) (v:Nat) :
  (∃xs,a.claim v=some xs ∧ Matches t xs) ↔ a.read t=v := by
  cases a with
  | zero=>by_cases e:v=0 <;> simp [Arg.claim,Arg.read,Matches,e,eq_comm]
  | seed i=>
    by_cases h:v<ChainSize
    · simp [Arg.claim,Arg.read,h,Matches,Label.Matches,Fin.ext_iff]
    · have range: (t (.inl i)).2.val≠v:=fun e=>h (e ▸ (t (.inl i)).2.isLt)
      simp [Arg.claim,Arg.read,h,range]
  | step a=>simp only [Arg.claim,Option.some.injEq,exists_eq_left',match_one];rfl
  | tree a=>simp only [Arg.claim,Option.some.injEq,exists_eq_left',match_one];rfl

def startArg (l tree lf c:Nat) : Arg := by
  classical
  let r:=region l tree lf
  let loc:=startLocation r l lf c
  let qs:=fun k j=>privateQuery k 45 l tree (loc.first+j)
  exact if e:∃p,Reaches p loc qs then .seed (coordinate loc qs e) else .zero

theorem start_read (t:Table Vertex) (l tree lf c:Nat) : (startArg l tree lf c).read t=
   labelStart (familyAt t) (region l tree lf) l tree lf c := by
  classical
  unfold startArg labelStart
  dsimp only
  split
  · rename_i e;exact (seed_at t _ _ e).symm
  · rename_i e;unfold fetch;rw [dif_neg e];rfl

def stepArg (out:Address) (l tree lf c:Nat) : Nat→Arg
 | 0=>startArg l tree lf c
 | j+1=>let a:=chainSite l lf tree c j; if rank a<rank out then .step a else .zero

def childArg (out a:Address) : Arg := if rank a<rank out then .tree a else .zero

theorem step_read (t:Table Vertex) (out:Address) (l tree lf c j:Nat) :
  (stepArg out l tree lf c j).read t=before (labelStart (familyAt t)) (earlier (publicAt t) out) l tree lf c j := by
  cases j with
  | zero=>exact start_read t l tree lf c
  | succ j=>by_cases h:rank (chainSite l lf tree c j)<rank out <;>
      simp only [stepArg,before,earlier,h,if_true,if_false,Arg.read,project] <;>rfl

theorem child_read (t:Table Vertex) (out a:Address) :
  (childArg out a).read t=project 112 (earlier (publicAt t) out a) := by
  by_cases h:rank a<rank out <;>simp only [childArg,earlier,h,if_true,if_false,Arg.read,project] <;>rfl

#print axioms claim_iff
#print axioms step_read
#print axioms child_read
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant
open ShrincsGolf Logical PacketWords Blind F5Caps2833.PublicOracle ForestRecipe
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

def guardWord (d:Forest.Decoded) (r:Fin 12) (g j:Nat) : Arg := by
  classical
  let loc:Logical.Location:=⟨0,512,j⟩
  let q:=guardQ d r g
  exact if e:∃p,Reaches p loc q then .seed (coordinate loc q e) else .zero

theorem guard_word (t:Table Vertex) (d:Forest.Decoded) (r:Fin 12) (g j:Nat) :
  (guardWord d r g j).read t=PacketWords.guardNode (familyAt t) d r g j := by
  classical
  unfold guardWord PacketWords.guardNode
  dsimp only
  split
  · rename_i e;exact (seed_at t _ _ e).symm
  · rename_i e;unfold fetch;rw [dif_neg e];rfl

def guardArgs (d:Forest.Decoded) (r:Fin 12) : Array Arg :=
   if !Forest.guarded r.val then #[] else
   (List.range (if r.val=5 then 8 else 4)).foldl (fun tape g=>
        (List.range 512).foldl (fun acc j=>acc.push (guardWord d r g j)) tape) #[]

private theorem liftFold {A B I:Type} (f:A→B) (aa:A→I→A) (bb:B→I→B)
  (eq:∀a i,f (aa a i)=bb (f a) i) (is:List I) (a:A) :
  f (is.foldl aa a)=is.foldl bb (f a) := by
  induction is generalizing a with
  | nil=>rfl
  | cons i is ih=>simp only [List.foldl_cons,ih,eq]

theorem guard_args (t:Table Vertex) (d:Forest.Decoded) (r:Fin 12) :
  (guardArgs d r).map (Arg.read t)=guards (familyAt t) d r := by
  let rows:Nat:=if r.val=5 then 8 else 4
  let a:=fun (s:Array Arg) g=>(List.range 512).foldl (fun acc j=>acc.push (guardWord d r g j)) s
  let b:=fun (s:Array Nat) g=>(List.range 512).foldl (fun acc j=>acc.push (PacketWords.guardNode (familyAt t) d r g j)) s
  have eq (s:Array Arg) (g:Nat) : (a s g).map (Arg.read t)=b (s.map (Arg.read t)) g := by
    unfold a b
    apply liftFold (fun a:Array Arg=>a.map (Arg.read t));intro a j
    simp only [Array.map_push,guard_word]
  have empty: (#[]:Array Arg).map (Arg.read t)=#[]:=by simp
  unfold guardArgs guards
  split
  · exact empty
  · simpa only [empty] using liftFold (fun a:Array Arg=>a.map (Arg.read t)) a b eq (List.range rows) #[]

def forestArg (out:Address) : ForestRecipe.Input→Arg
 | .zero=>.zero
 | .guard p r i=>((guardArgs (Forest.canonical p) r)[i]?).getD .zero
 | .oracle m a=>if rank a<rank out then (if m then .tree a else .step a) else .zero

theorem forest_arg_read (t:Table Vertex) (out:Address) (x:ForestRecipe.Input) :
  (forestArg out x).read t=x.read (guards (familyAt t)) (earlier (publicAt t) out) := by
  cases x with
  | zero=>rfl
  | guard p r i=>
    rw [ForestRecipe.Input.read,←guard_args]
    simp only [forestArg,Array.getElem?_map]
    cases (guardArgs (Forest.canonical p) r)[i]? <;>rfl
  | oracle m a=>
    by_cases h:rank a<rank out <;>cases m <;>simp only [forestArg,earlier,ForestRecipe.Input.read,h,if_true,if_false] <;>rfl

def ForestRecipe.Input.narrow : ForestRecipe.Input→Bool
 | .zero=>true
 | .oracle m _=>m
 | .guard ..=>false

theorem forest_arg_small (t:Table Vertex) (out:Address) (x:ForestRecipe.Input) (top:Bool)
 (safe:top=true→x.narrow=true) :
  (forestArg out x).read t < (if top then 2^128 else 2^129) := by
  cases top with
  | false=>
    have lim:(forestArg out x).read t<ChainSize:=by
      cases (forestArg out x) with
      | zero=>exact (by decide : 0<ChainSize)
      | seed i=>exact (t (.inl i)).2.isLt
      | step a=>exact project_lt 113 _
      | tree a=>exact (project_lt 112 _).trans_le (by decide : MerkleSize≤ChainSize)
    exact lim.trans_le (by decide : ChainSize≤2^129)
  | true=>
    have nx:=safe rfl
    cases x with
    | zero=>exact (by decide : 0<2^128)
    | guard p r i=>contradiction
    | oracle m a=>
      change m=true at nx;subst m
      by_cases h:rank a<rank out
      · simpa only [forestArg,if_true,h,Arg.read] using
          (project_lt 112 (publicAt t a)).trans_le (by decide : MerkleSize≤2^128)
      · simp only [forestArg,if_neg h,Arg.read];decide

#print axioms guard_args
#print axioms forest_arg_read
#print axioms forest_arg_small
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant
end

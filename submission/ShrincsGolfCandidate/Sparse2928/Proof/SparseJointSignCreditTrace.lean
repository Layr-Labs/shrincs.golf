import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointProjection
namespace ShrincsGolfCandidate.Sparse2928.SignCredit
open ShrincsGolf OracleComp OracleSpec V3 V3.Requests V3.SparseBlindGame V3.BlindCore JointSecurity
set_option maxHeartbeats 450000
set_option maxRecDepth 9500

/-- A real signing run can issue only ordinary hash reads or disclosures. -/
inductive Reads {D:Type} (g:Table D)(h:Hash) : {α:Type}→OracleComp (Blind D) α→α→List Query→Prop
  | done {α:Type}(x:α):Reads g h (pure x) x []
  | sha {α:Type}(q:Query)(k:BitVec 256→OracleComp (Blind D) α){x qs}:
      Reads g h (k (h q)) x qs→Reads g h (raw q >>= k) x (q::qs)
  | reveal {α:Type}(d:D)(k:BitVec 129→OracleComp (Blind D) α){x qs}:
      Reads g h (k (g d)) x qs→Reads g h (disclose d >>= k) x qs

theorem Reads.bind {D α β:Type}{g:Table D}{h:Hash}{p:OracleComp (Blind D) α}{x:α}{a:List Query}
    (hp:Reads g h p x a)(f:α→OracleComp (Blind D) β){y:β}{b:List Query}(hf:Reads g h (f x) y b):
    Reads g h (p >>= f) y (a++b):=by
  induction hp with
  | done _=>simpa only [pure_bind,List.nil_append] using hf
  | sha q k s ih=>rw [bind_assoc];exact .sha q _ (ih hf)
  | reveal d k s ih=>rw [bind_assoc];exact .reveal d _ (ih hf)

theorem Reads.right {L D α:Type}(left:Table L)(right:Table D)(h:Hash){p:OracleComp (Blind D) α}{x:α}{qs:List Query}
    (hp:Reads right h p x qs):
    Reads (Sum.elim left right) h (simulateQ (rightQueries (L:=L)) p) x qs:=by
  induction hp with
  | done _=>rw [simulateQ_pure];constructor
  | sha q k s ih=>rw [simulateQ_bind];change Reads _ _ (raw q >>= _) _ _;exact .sha q _ ih
  | reveal d k s ih=>rw [simulateQ_bind];change Reads _ _ (disclose (Sum.inr (α:=L) d) >>= _) _ _;exact .reveal _ _ ih

theorem reveals {D:Type} [DecidableEq D] (g:Table D)(h:Hash)(ds:List D)(r:Record D):
    Reads g h (discloseAll ds r) (filled g r ds) []:=by
  induction ds generalizing r with
  | nil=>exact .done _
  | cons d ds ih=>exact .reveal d _ (ih _)

theorem fixed {D α:Type} [DecidableEq D] {g:Table D}{h:Hash}{p:OracleComp (Blind D) α}{x:α}{qs:List Query}
    (path:Reads g h p x qs)(st:Record D×Bool):∃ t,(simulateQ (fixedMonitor g h) p).run st=pure (x,t):=by
  induction path generalizing st with
  | done x=>exact ⟨st,rfl⟩
  | sha q k path ih=>obtain ⟨t,go⟩:=ih st;exact ⟨t,by simp only [raw,simulateQ_bind,simulateQ_spec_query,StateT.run_bind,fixedMonitor];exact go⟩
  | reveal d k path ih=>rcases st with ⟨r,bad⟩;obtain ⟨t,go⟩:=ih (Function.update r d (some (g d)),bad);exact ⟨t,by simp only [disclose,simulateQ_bind,simulateQ_spec_query,StateT.run_bind,fixedMonitor,records];exact go⟩

theorem fixed_value {D α:Type} [DecidableEq D] {g:Table D}{h:Hash}{p:OracleComp (Blind D) α}{x y:α}{qs:List Query}{s t:Record D×Bool}
    (path:Reads g h p x qs)(eq:(simulateQ (fixedMonitor g h) p).run s=pure (y,t)):x=y:=by
  obtain ⟨t',actual⟩:=fixed path s
  have yes:(x,t')∈support (pure (y,t):ProbComp _):=by rw [←eq,actual];simp
  have equalPair:(x,t')=(y,t):=by simpa using yes
  exact congrArg Prod.fst equalPair

def charge (qs:List Query)(c:Credit):Credit:=⟨c.left-qs.length,qs.reverse++c.calls⟩
theorem charge_nil(c:Credit):charge [] c=c:=by cases c;rfl
theorem charge_cons(q:Query)(qs:List Query)(c:Credit):charge (q::qs) c=charge qs (spend q c):=by
  unfold charge spend;simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
  congr 1;omega

theorem replay {α:Type}{g:Table Site}{h:Hash}{p:OracleComp (Blind Site) α}{x:α}{qs:List Query}
    (path:Reads g h p x qs)(c:Credit)(limit:qs.length≤c.left)(st:Monitor):
    ∃ last:Monitor,(simulateQ (fixedMonitor g h) p).run st=pure (x,last) ∧
      project g h (signingReads p c) st=pure ((some x,charge qs c),last):=by
  induction path generalizing c st with
  | done x=>exact ⟨st,rfl,by rw [charge_nil];rfl⟩
  | sha q k path ih=>
    rename_i x qs
    have good:c.left≠0:=by simp only [List.length_cons] at limit;omega
    have small:qs.length≤(spend q c).left:=by simp only [List.length_cons] at limit;change _≤c.left-1;omega
    obtain ⟨last,old,paid⟩:=ih (spend q c) small st
    refine ⟨last,?_,?_⟩
    · simp only [raw,simulateQ_bind,simulateQ_spec_query,StateT.run_bind,fixedMonitor,pure_bind];exact old
    · unfold raw signingReads
      rw [construct_query_bind];simp only [underlying,good,if_false]
      unfold project;rw [run_simulateQ_query_bind]
      change (pure (h q,st) >>= _) = _
      rw [pure_bind,charge_cons];exact paid
  | reveal d k path ih=>
    rcases st with ⟨r,bad⟩
    let next:Monitor:=(Function.update r d (some (g d)),bad)
    obtain ⟨last,old,paid⟩:=ih c limit next
    refine ⟨last,?_,?_⟩
    · simp only [disclose,simulateQ_bind,simulateQ_spec_query,StateT.run_bind,fixedMonitor,records,pure_bind];exact old
    · unfold disclose signingReads
      rw [construct_query_bind];simp only [underlying]
      unfold project;rw [run_simulateQ_query_bind]
      change (pure (g d,next) >>= _) = _
      rw [pure_bind];exact paid

end ShrincsGolfCandidate.Sparse2928.SignCredit
#print axioms ShrincsGolfCandidate.Sparse2928.SignCredit.replay

import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointProjection
namespace ShrincsGolfCandidate.Sparse2928.JointIdeal
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3 V3.Requests V3.Spec JointSecurity PublicSign PublicVerify
open V3.SecTransfer (calls)
open scoped ENNReal
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
set_option exponentiation.threshold 520
attribute [local irreducible] PublicSign.sign PublicVerify.verify PublicKeygen.keygen
abbrev GameSpec := World + SigningSpec Images.sizes
abbrev GameLog := SigningLog Images.sizes
abbrev V3Adversary := Adversary Images.sizes

noncomputable def idealAnswer (h : Hash) (sk : SecretKey) :
    (q : GameSpec.Domain) → ProbComp (GameSpec.Range q)
  | .inl (.inl n) => query (spec := unifSpec) n
  | .inl (.inr q) => pure (h q)
  | .inr m => pure (JointSecurity.entries h .sign (sk, m)).1

noncomputable def idealCost (h : Hash) (sk : SecretKey) : GameSpec.Domain → Nat
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr m => (JointSecurity.entries h .sign (sk, m)).2

def addLog (q : GameSpec.Domain) (x : GameSpec.Range q) (log : GameLog) : GameLog :=
  match q with
  | .inl _ => log
  | .inr m => ⟨m, x⟩ :: log

def addTrace (q : GameSpec.Domain) (trace : List Query) : List Query :=
  match q with
  | .inl (.inr q) => q :: trace
  | _ => trace

noncomputable def idealRun {α : Type} (h : Hash) (sk : SecretKey) (p : OracleComp GameSpec α) :
    Nat → GameLog → List Query → ProbComp (α × Nat × GameLog × List Query) :=
  OracleComp.construct (fun x u log trace => pure (x, u, log, trace))
    (fun q _ tail u log trace => do
      let x ← idealAnswer h sk q
      tail x (u + idealCost h sk q) (addLog q x log) (addTrace q trace)) p

def queryTrace {α : Type} (h : Hash) (p : OracleComp HashSpec α) : List Query :=
  OracleComp.construct (fun _ => []) (fun q _ k => q :: k (h q)) p

abbrev liftHash {α : Type} (p : OracleComp HashSpec α) : OracleComp GameSpec α :=
  liftM (liftM p : OracleComp World α)

theorem idealRun_hash {α : Type} (h : Hash) (sk : SecretKey) (p : OracleComp HashSpec α)
    (u : Nat) (log : GameLog) (trace : List Query) :
    idealRun h sk (liftHash p) u log trace =
      pure (evalWithAnswerFn h p, u + hashCalls h p, log, (queryTrace h p).reverse ++ trace) := by
  induction p using OracleComp.inductionOn generalizing u trace with
  | pure a =>
    simp only [idealRun, construct_pure, evalWithAnswerFn_pure, hashCalls_pure,
      queryTrace, Nat.add_zero, List.reverse_nil, List.nil_append]
    rfl
  | query_bind q k ih =>
    unfold liftHash
    rw [liftM_bind, liftM_bind]
    change idealRun h sk ((liftM (GameSpec.query (.inl (.inr q))) : OracleComp GameSpec _) >>=
      fun x => liftHash (k x)) u log trace = _
    simp only [idealRun, construct_query_bind, idealAnswer, pure_bind, idealCost, addLog, addTrace]
    change idealRun h sk (liftHash (k (h q))) (u + 1) log (q :: trace) = _
    rw [ih, evalWithAnswerFn_bind]
    have calls : hashCalls h ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= k) =
        1 + hashCalls h (k (h q)) := rfl
    have traceStep : queryTrace h ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= k) =
        q :: queryTrace h (k (h q)) := rfl
    rw [calls, traceStep, List.reverse_cons, List.append_assoc, List.singleton_append, Nat.add_assoc]
    have answer : evalWithAnswerFn h (liftM (HashSpec.query q) : OracleComp HashSpec _) = h q :=
      rfl
    rw [answer]

open private specHandlers logging_run from ShrincsGolfCandidate.V3.SecTransfer

theorem idealRun_projection {α : Type} (h : Hash) (sk : SecretKey) (p : OracleComp GameSpec α)
    (u : Nat) (log : GameLog) (trace : List Query) :
    (fun z => ((z.1, z.2.2.1.reverse), z.2.1)) <$> idealRun h sk p u log trace =
      (fun z => ((z.1.1, log.reverse ++ z.1.2), z.2)) <$>
        ((simulateQ (specHandlers h (JointSecurity.entries h) sk) p).run).run u := by
  induction p using OracleComp.inductionOn generalizing u log trace with
  | pure x =>
    simp [idealRun, WriterT.run_pure]
  | query_bind q k ih =>
    rw [idealRun, construct_query_bind, map_bind]
    simp only [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind, StateT.run_bind, map_bind]
    have effect :
        ((specHandlers h (JointSecurity.entries h) sk q).run).run u =
          (fun x => ((x, (addLog q x []).reverse), u + idealCost h sk q)) <$> idealAnswer h sk q := by
      rcases q with (⟨coin | q⟩ | msg)
      · change (fun z : GameSpec.Range (.inl (.inl coin)) × Nat => ((z.1, []), z.2)) <$>
          (SecTransfer.fixedRun h (World.query (.inl coin))).run u = _
        rw [show (liftM (World.query (.inl coin)) : OracleComp World _) =
            ((liftM (World.query (.inl coin)) : OracleComp World _) >>= pure) by simp]
        rw [SecTransfer.fixedRun_query]
        simp only [SecTransfer.fixedRun_pure, StateT.run_pure, ← map_eq_pure_bind, Functor.map_map]
        rfl
      · change (fun z : BitVec 256 × Nat => ((z.1, []), z.2)) <$>
          (SecTransfer.fixedRun h (World.query (.inr q))).run u = _
        rw [show (liftM (World.query (.inr q)) : OracleComp World _) =
            ((liftM (World.query (.inr q)) : OracleComp World _) >>= pure) by simp]
        rw [SecTransfer.fixedRun_query]
        simp only [SecTransfer.fixedRun_pure, StateT.run_pure]
        rfl
      · change (((QueryImpl.withLogging (spec := SigningSpec Images.sizes)
          (fun m => SecTransfer.entry (JointSecurity.entries h) .sign (sk, m)) msg).run)).run u = _
        erw [logging_run, StateT.run_map, SecTransfer.entry_run, map_pure]
    rw [effect, bind_map_left]
    apply bind_congr
    intro x
    change (fun z => ((z.1, z.2.2.1.reverse), z.2.1)) <$> idealRun h sk (k x) _ _ _ = _
    rw [ih]
    simp only [StateT.run_map, Functor.map_map]
    have append : (addLog q x log).reverse = log.reverse ++ (addLog q x []).reverse := by
      cases q with
      | inl q => simp [addLog]
      | inr m => simp [addLog]
    simp only [append, List.append_assoc]

def Won (out : Option (Forgery Images.sizes) × Bool) (log : GameLog) : Prop :=
  ∃ f, out.1 = some f ∧ out.2 = true ∧ ¬ log.Contains f.message f.signature

theorem idealRun_bind {α β : Type} (h : Hash) (sk : SecretKey) (p : OracleComp GameSpec α)
    (k : α → OracleComp GameSpec β) (u : Nat) (log : GameLog) (trace : List Query) :
    idealRun h sk (p >>= k) u log trace =
      idealRun h sk p u log trace >>= fun x => idealRun h sk (k x.1) x.2.1 x.2.2.1 x.2.2.2 := by
  induction p using OracleComp.inductionOn generalizing u log trace with
  | pure x => simp [idealRun]
  | query_bind q k' ih =>
    simp only [idealRun, bind_assoc, construct_query_bind]
    exact bind_congr fun x => ih x _ _ _

theorem idealRun_monotone {α : Type} (h : Hash) (sk : SecretKey) (p : OracleComp GameSpec α)
    (u : Nat) (log : GameLog) (trace : List Query) (out : α × Nat × GameLog × List Query)
    (run : out ∈ support (idealRun h sk p u log trace)) :
    u ≤ out.2.1 ∧ log.length ≤ out.2.2.1.length := by
  induction p using OracleComp.inductionOn generalizing u log trace with
  | pure x =>
    simp only [idealRun, construct_pure, mem_support_pure_iff] at run
    subst out
    exact ⟨le_rfl, le_rfl⟩
  | query_bind q k ih =>
    simp only [idealRun, construct_query_bind, mem_support_bind_iff] at run
    obtain ⟨x, _, tail⟩ := run
    obtain ⟨hu, hl⟩ := ih x _ _ _ tail
    exact ⟨(Nat.le_add_right _ _).trans hu, Nat.le_trans (by cases q <;> simp [addLog]) hl⟩

theorem idealRun_trace_cost {α : Type} (h : Hash) (sk : SecretKey) (p : OracleComp GameSpec α)
    (u : Nat) (log : GameLog) (trace : List Query) (out : α × Nat × GameLog × List Query)
    (run : out ∈ support (idealRun h sk p u log trace)) :
    out.2.2.2.length + u ≤ out.2.1 + trace.length := by
  induction p using OracleComp.inductionOn generalizing u log trace with
  | pure x =>
    simp only [idealRun, construct_pure, mem_support_pure_iff] at run
    subst out
    exact Nat.add_comm _ _ |>.le
  | query_bind q k ih =>
    simp only [idealRun, construct_query_bind, mem_support_bind_iff] at run
    obtain ⟨x, _, tail⟩ := run
    have cost := ih x _ _ _ tail
    have step : (addTrace q trace).length ≤ trace.length + idealCost h sk q := by
      rcases q with (coin | hash) | sign <;> simp [addTrace, idealCost]
    omega

def CutWin {α : Type} (P : α → GameLog → Prop) (Q : Nat)
    (out : α × Nat × GameLog × List Query) : Prop :=
  out.2.1 ≤ Q ∧ out.2.2.1.WithinLifetime ∧ P out.1 out.2.2.1

abbrev GameOutput := Option (Forgery Images.sizes) × Bool

noncomputable def score (z : GameOutput × Nat × GameLog × List Query) : Bool × Nat := by
  classical
  exact (decide z.2.2.1.WithinLifetime && decide (Won z.1 z.2.2.1), z.2.1)

theorem score_event (Q : Nat) (z : GameOutput × Nat × GameLog × List Query) :
    ((score z).1 = true ∧ (score z).2 ≤ Q) ↔ CutWin Won Q z := by
  simp only [score, CutWin, Bool.and_eq_true_iff, decide_eq_true_eq]
  tauto

def winningScore (r : Bool × Nat) : Bool × Nat :=
  if r.1 then r else (false, 0)


theorem score_valid (f : Forgery Images.sizes) (v : Option Unit) (u : Nat) (log : GameLog)
    (trace : List Query) :
    (decide (SigningLog.WithinLifetime (sizes:=Images.sizes) log.reverse) &&
       (v.isSome && decide (¬SigningLog.Contains (sizes:=Images.sizes) log.reverse f.message f.signature)),u) =
      score ((some f,v.isSome),u,log,trace) := by
  cases v <;> simp [score,Won,Option.isSome,SigningLog.WithinLifetime,SigningLog.Contains]

noncomputable def verifyScore (h : Hash) (pk : PublicKey) (x : Option (Forgery Images.sizes)) (u : Nat)
    (log : GameLog) : ProbComp (Bool × Nat) := match x with
  | none=>pure (false,0)
  | some f=>let p:=verify f.message pk f.signature
            pure (winningScore (decide log.WithinLifetime && ((run h p).isSome && decide (¬log.Contains f.message f.signature)),
                u+calls h p))

end ShrincsGolfCandidate.Sparse2928.JointIdeal
#print axioms ShrincsGolfCandidate.Sparse2928.JointIdeal.score_valid

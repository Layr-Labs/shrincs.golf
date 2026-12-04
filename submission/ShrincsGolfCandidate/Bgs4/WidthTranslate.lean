import ShrincsGolfCandidate.Bgs4.WidthSecurity

namespace ShrincsGolfCandidate.Bgs4.WidthTranslate
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Security Security.FiniteTable Security.BlindGame
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
abbrev Short := Bytes 2989
abbrev Long := Bytes S_BYTES
abbrev ShortM := OracleComp (World + SigningSpec ⟨2989⟩)
abbrev LongM := OracleComp (World + SigningSpec bgs4Sizes)
abbrev Compress := Message → Long → OracleComp HashSpec (Option Short)
abbrev Expand := Message → Short → OracleComp HashSpec (Option Long)

def post (C : Compress) (m : Message) : Option Long → OracleComp HashSpec (Option Short)
  | none => pure none
  | some w => C m w

def pushHash {α β} (p : OracleComp HashSpec α) (k : α → LongM β) : LongM β :=
  OracleComp.construct k (fun q _ rec => (liftM ((World + SigningSpec bgs4Sizes).query (.inl (.inr q))) : LongM _) >>= rec) p

def push {α β} (C : Compress) (p : ShortM α) (k : α → LongM β) : LongM β :=
  OracleComp.construct k (fun q _ rec =>
    match q with
    | .inl w => (liftM ((World + SigningSpec bgs4Sizes).query (.inl w)) : LongM _) >>= rec
    | .inr m => (liftM ((World + SigningSpec bgs4Sizes).query (.inr m)) : LongM _) >>= fun raw =>
        pushHash (post C m raw) rec) p

def finish (D : Expand) : Option (Forgery ⟨2989⟩) → LongM (Option (Forgery bgs4Sizes))
  | none => pure none
  | some f => pushHash (D f.message f.signature) (fun o => pure (o.map fun w => ⟨f.message,w⟩))

def translated (C : Compress) (D : Expand) (adv : Adversary ⟨2989⟩) : Adversary bgs4Sizes :=
  fun pk => push C (adv pk) (finish D)

def mapLog (C : Compress) (h : Hash) (l : SigningLog bgs4Sizes) : SigningLog ⟨2989⟩ :=
  l.map fun e => ⟨e.1,evalWithAnswerFn h (post C e.1 e.2)⟩

@[simp] theorem mapLog_length (C : Compress) (h : Hash) (l : SigningLog bgs4Sizes) :
    (mapLog C h l).length = l.length := by simp [mapLog]

theorem mapLog_step (C : Compress) (h : Hash) (l : SigningLog bgs4Sizes) (m : Message) (w : Option Long) :
    mapLog C h (l ++ [⟨m,w⟩]) = mapLog C h l ++ [⟨m, evalWithAnswerFn h (post C m w)⟩] := by
  simp [mapLog]

theorem mapLog_contains (C : Compress) (h : Hash) (l : SigningLog bgs4Sizes) {m w s}
    (hw : l.Contains m w) (hc : evalWithAnswerFn h (C m w) = some s) :
    (mapLog C h l).Contains m s := by
  rcases hw with ⟨⟨m',a⟩,hm,hm',ha⟩
  change m'=m at hm'
  subst m'
  change a=some w at ha
  subst a
  refine ⟨⟨m,some s⟩,?_,rfl,rfl⟩
  apply List.mem_map.mpr
  exact ⟨⟨m,some w⟩,hm,by dsimp only [post];rw [hc]⟩

open private interactTrimmed_query from ShrincsGolfCandidate.Bgs4.WidthReal
theorem trimmed_hash {α β} (P : Programs bgs4Sizes) (h : Hash) (sk : SecretKey)
    (p : OracleComp HashSpec α) (k : α → LongM β) (rem sr : Nat) (log : SigningLog bgs4Sizes)
    (hb : calls h p ≤ rem) :
    simulateQ (fixed h) (interactTrimmed P sk (pushHash p k) rem sr log) =
    simulateQ (fixed h) (interactTrimmed P sk (k (evalWithAnswerFn h p)) (rem-calls h p) sr log) := by
  induction p using OracleComp.inductionOn generalizing rem with
  | pure x => simp only [pushHash, OracleComp.construct_pure, evalWithAnswerFn_pure,calls_pure,Nat.sub_zero]
  | query_bind q cont ih =>
    change simulateQ (fixed h) (interactTrimmed P sk
      ((liftM ((World + SigningSpec bgs4Sizes).query (.inl (.inr q))) : LongM _) >>= fun a => pushHash (cont a) k) rem sr log) = _
    rw [interactTrimmed_query]
    change 1+calls h (cont (h q)) ≤ rem at hb
    simp only [if_neg (by omega : rem≠0),simulateQ_bind,simulateQ_spec_query,fixed,pure_bind]
    change simulateQ (fixed h) (interactTrimmed P sk (pushHash (cont (h q)) k) (rem-1) sr log) =
        simulateQ (fixed h) (interactTrimmed P sk (k (evalWithAnswerFn h (cont (h q)))) (rem-(1+calls h (cont (h q)))) sr log)
    rw [ih _ _ (by omega)]
    congr 2
    omega

structure Laws (P : Programs ⟨2989⟩) (C : Compress) (D : Expand) : Prop where
  key : ∀ h sk, evalWithAnswerFn h (P .keygen sk) = evalWithAnswerFn h (WidthFull.projectedProgram .keygen sk)
  keyCredit : ∀ h sk, 5000 ≤ calls h (P .keygen sk)
  sign : ∀ h sk m, evalWithAnswerFn h (P .sign (sk,m)) =
      evalWithAnswerFn h (post C m (evalWithAnswerFn h (WidthFull.projectedProgram .sign (sk,m))))
  signCredit : ∀ h sk m, 1 + calls h (post C m (evalWithAnswerFn h (WidthFull.projectedProgram .sign (sk,m)))) ≤ calls h (P .sign (sk,m))
  expandCost : ∀ h m s, calls h (D m s) ≤ 2441
  longCost : ∀ h m pk w, calls h (WidthFull.projectedProgram .verify (m,pk,w)) ≤ 2441
  sound : ∀ h m pk s, evalWithAnswerFn h (P .verify (m,pk,s)) = some () →
    ∃ w, evalWithAnswerFn h (D m s) = some w ∧ evalWithAnswerFn h (C m w) = some s ∧
      evalWithAnswerFn h (WidthFull.projectedProgram .verify (m,pk,w)) = some ()

end ShrincsGolfCandidate.Bgs4.WidthTranslate

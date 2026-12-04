import ShrincsGolfCandidate.V3.Compact2942.Table
import ShrincsGolfCandidate.V3.Spec

namespace ShrincsGolfCandidate.V3.Compact2942.Projection
open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.V3
open ShrincsGolfCandidate.V3.Compact2942.Table
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

variable {L S : Sizes}
abbrev Sig (sz : Sizes) := Bytes sz.signature
abbrev Quotient (L S : Sizes) := Sig L → Option (Sig S)
abbrev ExpandRoot (S L : Sizes) := Message → Sig S → OracleComp HashSpec (Option (Sig L × Requests.Node))
abbrev Expand (S L : Sizes) := Message → Sig S → OracleComp HashSpec (Option (Sig L))
abbrev AdvC (sz : Sizes) := OracleComp (World + SigningSpec sz)

def projected2942 (long : Programs L) (pack : Quotient L S) (expRoot : ExpandRoot S L) : Programs S
  | .keygen, sk => long .keygen sk
  | .sign, x => (fun v => v.bind pack) <$> long .sign x
  | .verify, (m, pk, short) => do
    let some (_, root) ← expRoot m short | return none
    return if root = Spec.unpackNode16 pk then some () else none

def translate {α : Type} (pack : Quotient L S) (a : AdvC S α) : AdvC L α :=
  OracleComp.construct (fun x => pure x) (fun q _ k => match q with
    | .inl w => (liftM ((World + SigningSpec L).query (.inl w)) : AdvC L _) >>= k
    | .inr m => (liftM ((World + SigningSpec L).query (.inr m)) : AdvC L _) >>= fun y => k (y.bind pack)) a

def handlers {sz : Sizes} (p : Programs sz) (sk : SecretKey) :=
  QueryImpl.ofLift World (WriterT (SigningLog sz) (OracleComp World)) + signingOracle p sk

def projectLog (pack : Quotient L S) (log : SigningLog L) : SigningLog S :=
  log.map fun e => ⟨e.1, e.2.bind pack⟩

@[simp] theorem projectLog_append (pack : Quotient L S) (x y : SigningLog L) :
    projectLog pack (x ++ y) = projectLog pack x ++ projectLog pack y := List.map_append ..

@[simp] theorem projectLog_length (pack : Quotient L S) (log : SigningLog L) :
    (projectLog pack log).length = log.length := by simp [projectLog]

theorem projectLog_contains (pack : Quotient L S) (log : SigningLog L)
    (m : Message) (l : Sig L) (s : Sig S) (rightInv : pack l = some s) (hl : log.Contains m l) :
    (projectLog pack log).Contains m s := by
  obtain ⟨e, he, hm, hv⟩ := hl
  exact ⟨⟨e.1, e.2.bind pack⟩, List.mem_map_of_mem he, hm, by rw [hv]; exact rightInv⟩

def interaction {sz : Sizes} {α : Type} (p : Programs sz) (sk : SecretKey)
    (a : AdvC sz α) : OracleComp World (α × SigningLog sz) :=
  (simulateQ (handlers p sk) a).run

theorem interaction_pure {sz : Sizes} {α : Type} (p : Programs sz) (sk : SecretKey) (x : α) :
    interaction p sk (pure x) = pure (x, []) := rfl

theorem interaction_world {sz : Sizes} {α : Type} (p : Programs sz) (sk : SecretKey)
    (w : World.Domain) (k : World.Range w → AdvC sz α) :
    interaction p sk ((liftM ((World + SigningSpec sz).query (.inl w)) : AdvC sz _) >>= k) =
    (liftM (World.query w) : OracleComp World _) >>= fun v => interaction p sk (k v) := by
  simp only [interaction, simulateQ_bind, simulateQ_spec_query, WriterT.run_bind, handlers,
    QueryImpl.add_apply_inl, QueryImpl.ofLift_apply]
  change (((fun x => (x, [])) <$> (liftM (World.query w) : OracleComp World _)) >>= _) = _
  simp only [map_eq_pure_bind, bind_assoc, pure_bind, List.nil_append, Prod.eta, bind_pure]

theorem interaction_sign {sz : Sizes} {α : Type} (p : Programs sz) (sk : SecretKey)
    (m : Message) (k : Option (Sig sz) → AdvC sz α) :
    interaction p sk ((liftM ((World + SigningSpec sz).query (.inr m)) : AdvC sz _) >>= k) =
      (liftM (p .sign (sk, m)) : OracleComp World _) >>= fun v =>
        (fun z => (z.1, ⟨m, v⟩ :: z.2)) <$> interaction p sk (k v) := by
  simp only [interaction, simulateQ_bind, simulateQ_spec_query, WriterT.run_bind, handlers,
    QueryImpl.add_apply_inr]
  rw [signingOracle_run p sk m, bind_assoc]
  apply bind_congr; intro v; rfl

theorem interaction_translate {α : Type} (p : Programs L) (pack : Quotient L S) (expRoot : ExpandRoot S L)
    (sk : SecretKey) (a : AdvC S α) :
    interaction (projected2942 p pack expRoot) sk a =
      (fun z => (z.1, projectLog pack z.2)) <$> interaction p sk (translate pack a) := by
  induction a using OracleComp.inductionOn with
  | pure x => simp [translate, interaction_pure, projectLog]
  | query_bind q k ih =>
    cases q with
    | inl w =>
      change interaction _ _ ((liftM ((World + SigningSpec S).query (.inl w)) : AdvC S _) >>= k) =
        _ <$> interaction _ _ ((liftM ((World + SigningSpec L).query (.inl w)) : AdvC L _) >>= _)
      rw [interaction_world, interaction_world, map_bind]
      exact bind_congr ih
    | inr m =>
      change interaction _ _ ((liftM ((World + SigningSpec S).query (.inr m)) : AdvC S _) >>= k) =
        _ <$> interaction _ _ ((liftM ((World + SigningSpec L).query (.inr m)) : AdvC L _) >>= _)
      rw [interaction_sign, interaction_sign, map_bind]
      simp only [projected2942, liftM_map, bind_map_left]
      apply bind_congr; intro y
      rw [ih, Functor.map_map, Functor.map_map]
      rfl

@[simp] theorem eval_sign (p : Programs L) (pack : Quotient L S) (expRoot : ExpandRoot S L)
    (h : Hash) (input : Input S .sign) :
    evalWithAnswerFn h (projected2942 p pack expRoot .sign input) =
      (evalWithAnswerFn h (p .sign input)).bind pack := by
  rw [projected2942, evalWithAnswerFn_map]

@[simp] theorem calls_sign (p : Programs L) (pack : Quotient L S) (expRoot : ExpandRoot S L)
    (h : Hash) (input : Input S .sign) :
    calls h (projected2942 p pack expRoot .sign input) = calls h (p .sign input) :=
  calls_map h _ _

def forward {α : Type} (oa : OracleComp HashSpec α) : AdvC L α :=
  OracleComp.construct (fun a => pure a)
    (fun q _ k => (liftM ((World + SigningSpec L).query (.inl (.inr q))) : AdvC L _) >>= k) oa

def decodeFinal (ex : Expand S L) : Option (Forgery S) → OracleComp HashSpec (Option (Forgery L))
  | none => pure none
  | some f => (fun w => w.map (fun z => ⟨f.message, z⟩)) <$> ex f.message f.signature

def reduceAdv (pack : Quotient L S) (ex : Expand S L) (adv : Adversary S) : Adversary L :=
  fun pk => translate pack (adv pk) >>= fun f => forward (decodeFinal ex f)

theorem interaction_forward {α : Type} (p : Programs L) (sk : SecretKey) (oa : OracleComp HashSpec α) :
    interaction p sk (forward oa) =
      (fun v => (v, [])) <$> (liftM oa : OracleComp World α) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [forward, OracleComp.construct_pure, interaction_pure, liftM_pure]
  | query_bind q k ih =>
    simp only [forward, OracleComp.construct_query_bind]
    change interaction p sk ((liftM ((World + SigningSpec L).query (.inl (.inr q))) : AdvC L _) >>=
      fun a => forward (k a)) = _
    rw [interaction_world, liftM_bind, map_bind]
    apply bind_congr; exact ih

theorem interaction_append {α β : Type} {sz : Sizes} (p : Programs sz) (sk : SecretKey)
    (x : AdvC sz α) (k : α → AdvC sz β) :
    interaction p sk (x >>= k) = (interaction p sk x >>= fun a =>
      (fun b => (b.1, a.2 ++ b.2)) <$> interaction p sk (k a.1)) := by
  unfold interaction; rw [simulateQ_bind, WriterT.run_bind]

abbrev Context (L S : Sizes) := Option (PublicKey × Option (Forgery S) × SigningLog L)

def sharedPhase (p : Programs L) (pack : Quotient L S) (adv : Adversary S) : OracleComp World (Context L S) := do
  let sk ← liftM ($ᵗ SecretKey : ProbComp SecretKey)
  let some pk ← liftM (p .keygen sk) | return none
  let x ← interaction p sk (translate pack (adv pk))
  return some (pk, x)

def shortEnd (p : Programs L) (pack : Quotient L S) (expRoot : ExpandRoot S L) :
    Context L S → OracleComp HashSpec Bool
  | some (pk, some f, log) => do
    let ok ← checkForgery (projected2942 p pack expRoot) pk (projectLog pack log) f
    return decide (projectLog pack log).WithinLifetime && ok
  | _ => pure false

def longEnd (p : Programs L) (ex : Expand S L) : Context L S → OracleComp HashSpec Bool
  | some (pk, f, log) => do
    let some g ← decodeFinal ex f | return false
    let ok ← checkForgery p pk log g
    return decide log.WithinLifetime && ok
  | none => pure false

theorem short_game (p : Programs L) (pack : Quotient L S) (expRoot : ExpandRoot S L) (adv : Adversary S) :
    game (projected2942 p pack expRoot) adv =
      sharedPhase p pack adv >>= fun z => liftM (shortEnd p pack expRoot z) := by
  unfold game sharedPhase
  rw [bind_assoc]; apply bind_congr; intro sk
  rw [bind_assoc]
  change ((liftM (p .keygen sk) : OracleComp World _) >>= _) = _
  apply bind_congr; rintro (_ | pk)
  · rfl
  · change (interaction (projected2942 p pack expRoot) sk (adv pk) >>= _) = _
    rw [interaction_translate, bind_map_left, bind_assoc]
    apply bind_congr; rintro ⟨(_ | f), log⟩ <;> simp [shortEnd, liftM_pure]

theorem long_game (p : Programs L) (pack : Quotient L S) (ex : Expand S L) (adv : Adversary S) :
    game p (reduceAdv pack ex adv) = sharedPhase p pack adv >>= fun z => liftM (longEnd p ex z) := by
  unfold game sharedPhase
  rw [bind_assoc]; apply bind_congr; intro sk
  rw [bind_assoc]
  change ((liftM (p .keygen sk) : OracleComp World _) >>= _) = _
  apply bind_congr; rintro (_ | pk)
  · rfl
  · change PublicKey at pk
    change (interaction p sk ((translate pack (adv pk)) >>= fun f => forward (decodeFinal ex f)) >>= _) = _
    rw [interaction_append, bind_assoc]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; rintro ⟨f, log⟩
    rw [interaction_forward, Functor.map_map, bind_map_left]
    simp only [pure_bind, longEnd, liftM_bind]
    apply bind_congr; rintro (_ | g)
    · rfl
    · simp only [List.append_nil, liftM_bind, liftM_pure]

abbrev winAt (Q : Nat) (r : Bool × Nat) : Prop := r.1 = true ∧ r.2 ≤ Q

theorem final_transfer_slack (p : Programs L) (pack : Quotient L S) (expRoot : ExpandRoot S L)
    (slack : Nat)
    (inv : ∀ h m s w r3, evalWithAnswerFn h (expRoot m s) = some (w, r3) → pack w = some s)
    (sound : ∀ h m pk s w r3, evalWithAnswerFn h (expRoot m s) = some (w, r3) →
      r3 = Spec.unpackNode16 pk → (evalWithAnswerFn h (p .verify (m, pk, w))).isSome = true)
    (vcap : ∀ h m pk w, calls h (p .verify (m, pk, w)) ≤ slack)
    (h : Hash) (ctx : Context L S)
    (ok : evalWithAnswerFn h (shortEnd p pack expRoot ctx) = true) :
    evalWithAnswerFn h (longEnd p (fun m s => Option.map Prod.fst <$> expRoot m s) ctx) = true ∧
      calls h (longEnd p (fun m s => Option.map Prod.fst <$> expRoot m s) ctx) ≤
        calls h (shortEnd p pack expRoot ctx) + slack := by
  classical
  rcases ctx with _ | ⟨pk, (_ | f), log⟩
  · simp [shortEnd, evalWithAnswerFn_pure] at ok
  · simp [shortEnd, evalWithAnswerFn_pure] at ok
  cases he : evalWithAnswerFn h (expRoot f.message f.signature) with
  | none =>
    simp [shortEnd, checkForgery, projected2942, evalWithAnswerFn_bind, evalWithAnswerFn_pure, he] at ok
  | some pair =>
    rcases pair with ⟨w, r3⟩
    have win : (projectLog pack log).WithinLifetime ∧ r3 = Spec.unpackNode16 pk ∧
        ¬ (projectLog pack log).Contains f.message f.signature := by
      simp only [shortEnd, checkForgery, projected2942, evalWithAnswerFn_bind, evalWithAnswerFn_pure, he] at ok
      by_cases hr : r3 = Spec.unpackNode16 pk
      · simp [hr] at ok; exact ⟨by simpa [SigningLog.WithinLifetime] using ok.1, hr, by simpa [SigningLog.Contains] using ok.2⟩
      · simp [hr] at ok
    have life : log.WithinLifetime := by simpa [SigningLog.WithinLifetime] using win.1
    have fresh : ¬ log.Contains f.message w :=
      fun hv => win.2.2 (projectLog_contains pack log _ _ _ (inv h _ _ _ _ he) hv)
    have hokL := sound h f.message pk f.signature w r3 he win.2.1
    have hvc := vcap h f.message pk w
    constructor
    · simp only [longEnd, decodeFinal, checkForgery, evalWithAnswerFn_bind, evalWithAnswerFn_map,
        evalWithAnswerFn_pure, he, Option.map_some, hokL, life, decide_true, Bool.true_and]
      simpa [SigningLog.Contains] using fresh
    · simp only [longEnd, shortEnd, decodeFinal, checkForgery, projected2942, calls_bind, calls_map,
        evalWithAnswerFn_bind, evalWithAnswerFn_map, evalWithAnswerFn_pure, calls_pure, he,
        Option.map_some, Nat.add_zero]
      omega

theorem adaptive_transfer_slack (p : Programs L) (pack : Quotient L S) (expRoot : ExpandRoot S L)
    (slack : Nat)
    (inv : ∀ h m s w r3, evalWithAnswerFn h (expRoot m s) = some (w, r3) → pack w = some s)
    (sound : ∀ h m pk s w r3, evalWithAnswerFn h (expRoot m s) = some (w, r3) →
      r3 = Spec.unpackNode16 pk → (evalWithAnswerFn h (p .verify (m, pk, w))).isSome = true)
    (vcap : ∀ h m pk w, calls h (p .verify (m, pk, w)) ≤ slack)
    (adv : Adversary S) (Q : Nat) :
    Pr[winAt Q | experiment (projected2942 p pack expRoot) adv] ≤
    Pr[winAt (Q + slack) | experiment p (reduceAdv pack (fun m s => Option.map Prod.fst <$> expRoot m s) adv)] := by
  apply counted_event_le
  intro h
  change Pr[winAt Q | runFixed h (game (projected2942 p pack expRoot) adv) 0] ≤
    Pr[winAt (Q + slack) | runFixed h (game p (reduceAdv pack (fun m s => Option.map Prod.fst <$> expRoot m s) adv)) 0]
  rw [short_game, long_game, runFixed_bind, runFixed_bind]
  simp only [probEvent_bind_eq_tsum]
  apply ENNReal.tsum_le_tsum
  rintro ⟨ctx, u⟩
  apply mul_le_mul' le_rfl
  simp only [runFixed_liftM, probEvent_pure]
  by_cases hs : winAt Q (evalWithAnswerFn h (shortEnd p pack expRoot ctx), u + calls h (shortEnd p pack expRoot ctx))
  · obtain ⟨ok, cost⟩ := final_transfer_slack p pack expRoot slack inv sound vcap h ctx hs.1
    have ht : winAt (Q + slack) (evalWithAnswerFn h (longEnd p (fun m s => Option.map Prod.fst <$> expRoot m s) ctx),
        u + calls h (longEnd p (fun m s => Option.map Prod.fst <$> expRoot m s) ctx)) :=
      ⟨ok, by have := hs.2; omega⟩
    rw [if_pos hs, if_pos ht]
  · rw [if_neg hs]; exact bot_le

private theorem runFixed_support_ge {α : Type} (h : Hash) (p : OracleComp World α) (u : Nat)
    {r : α × Nat} (hr : r ∈ support (runFixed h p u)) : u ≤ r.2 := by
  induction p using OracleComp.inductionOn generalizing u with
  | pure a =>
    simp only [runFixed_pure, support_pure, Set.mem_singleton_iff] at hr
    rw [hr]; 
  | query_bind q k ih =>
    rw [runFixed_query, mem_support_bind_iff] at hr
    obtain ⟨v, _, hv⟩ := hr
    exact (Nat.le_add_right u (hashCost q)).trans (ih v (u + hashCost q) hv)

theorem small_budget_zero {sz : Sizes} (p : Programs sz) (minKg : Nat)
    (hkg : ∀ h sk, minKg ≤ calls h (p .keygen sk)) (adv : Adversary sz) (Q : Nat) (hlt : Q < minKg) :
    Pr[winAt Q | experiment p adv] = 0 := by
  apply le_antisymm _ (bot_le)
  apply counted_event_bound
  intro h
  change Pr[winAt Q | runFixed h (game p adv) 0] ≤ 0
  rw [nonpos_iff_eq_zero]
  apply probEvent_eq_zero
  intro r hr hwin
  unfold game at hr
  rw [runFixed_bind, mem_support_bind_iff] at hr
  obtain ⟨⟨sk, u1⟩, _, hr1⟩ := hr
  rw [runFixed_bind, runFixed_liftM, pure_bind] at hr1
  cases hk : evalWithAnswerFn h (p .keygen sk) with
  | none =>
    rw [hk] at hr1
    simp only [runFixed_pure, support_pure, Set.mem_singleton_iff] at hr1
    rw [hr1] at hwin; cases hwin.1
  | some pk =>
    rw [hk] at hr1
    have hge := runFixed_support_ge h _ (u1 + calls h (p .keygen sk)) hr1
    have hmin := hkg h sk
    have hle := hwin.2
    omega

theorem secure_slack (p : Programs L) (pack : Quotient L S) (expRoot : ExpandRoot S L)
    (slack minKg : Nat)
    (inv : ∀ h m s w r3, evalWithAnswerFn h (expRoot m s) = some (w, r3) → pack w = some s)
    (sound : ∀ h m pk s w r3, evalWithAnswerFn h (expRoot m s) = some (w, r3) →
      r3 = Spec.unpackNode16 pk → (evalWithAnswerFn h (p .verify (m, pk, w))).isSome = true)
    (vcap : ∀ h m pk w, calls h (p .verify (m, pk, w)) ≤ slack)
    (hkg : ∀ h sk, minKg ≤ calls h (p .keygen sk))
    (base : ∀ (a : Adversary L) (Q : Nat), minKg ≤ Q →
      Pr[winAt (Q + slack) | experiment p a] ≤ (Q : ENNReal) / 2 ^ SECURITY_BITS) :
    IdealSecure (projected2942 p pack expRoot) := by
  intro adv Q _hQ
  by_cases hbig : minKg ≤ Q
  · exact (adaptive_transfer_slack p pack expRoot slack inv sound vcap adv Q).trans
      (base (reduceAdv pack (fun m s => Option.map Prod.fst <$> expRoot m s) adv) Q hbig)
  · have hzero := small_budget_zero (projected2942 p pack expRoot) minKg hkg adv Q (by omega)
    rw [hzero]; exact bot_le

end ShrincsGolfCandidate.V3.Compact2942.Projection

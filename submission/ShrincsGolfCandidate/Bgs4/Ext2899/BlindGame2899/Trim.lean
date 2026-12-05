import ShrincsGolfCandidate.Bgs4.Security.FiniteTable
import ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.Frame

/-!
# `S = 2,899 B` blind game, §3: budget trimming (`BlindGame2899/Trim.lean`)

EXT-13 port of Wave D's `BlindGame.lean` §3 (`game idealProgram adv` → `gameTrimmed Q adv`, with
`n := min Q LIFETIME`). Scheme-generic: it uses only `Programs`, `SigningLog`, the cost-cut semantics and
`calls_signIdeal_pos`. The text is Wave D's, unchanged; it compiles as is on EXT-6's 2,899 B core.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000


/-- Run `adv` with explicit hash/sign budget `rem` and lifetime signing cap `srem`,
    keeping every `programs .sign` call uncut (parametrized over `programs` so Lean's
    kernel never unfolds `keygenIdeal`/`signIdeal`/`verifyIdeal`). -/
def interactTrimmed {α : Type} (programs : Programs bgs4Sizes) (sk : SecretKey) :
    OracleComp (World + SigningSpec bgs4Sizes) α → Nat → Nat → SigningLog bgs4Sizes →
    OracleComp World (Option (α × SigningLog bgs4Sizes × Nat)) :=
  OracleComp.construct
    (fun a rem _ log => pure (some (a, log, rem)))
    (fun q _ recur rem srem log =>
      match q with
      | .inl (.inl coin) =>
          (liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x =>
            recur x rem srem log
      | .inl (.inr hq) =>
          if rem = 0 then pure none
          else (liftM (World.query (.inr hq)) : OracleComp World _) >>= fun ans =>
            recur ans (rem - 1) srem log
      | .inr msg =>
          if rem = 0 ∨ srem = 0 then pure none
          else liftM (programs .sign (sk, msg)) >>= fun ans =>
            recur ans (rem - 1) (srem - 1) (log ++ [⟨msg, ans⟩]))

/-- Verification truncated to remaining budget `rem` (1 unit per hash call). -/
def verifyTrimmed (programs : Programs bgs4Sizes) (pk : PublicKey) (log : SigningLog bgs4Sizes)
    (forgery : Forgery bgs4Sizes) (rem : Nat) : OracleComp HashSpec Bool := do
  let res ← cut (fun _ => 1) (programs .verify (forgery.message, pk, forgery.signature)) rem
  match res with
  | some (some ()) => return decide (¬ log.Contains forgery.message forgery.signature)
  | _ => return false

def gameTrimmedWithSk (programs : Programs bgs4Sizes) (Q : Nat) (adv : Adversary bgs4Sizes)
    (sk : SecretKey) : OracleComp World Bool := do
  let some pk ← liftM (programs .keygen sk) | return false
  let res ← interactTrimmed programs sk (adv pk) Q (min Q LIFETIME) []
  match res with
  | none => return false
  | some (none, _, _) => return false
  | some (some forgery, log, remAfter) =>
      liftM (verifyTrimmed programs pk log forgery remAfter)

def gameTrimmed (programs : Programs bgs4Sizes) (Q : Nat) (adv : Adversary bgs4Sizes) :
    OracleComp World Bool := do
  let sk ← liftM ($ᵗ SecretKey : ProbComp SecretKey)
  gameTrimmedWithSk programs Q adv sk

theorem eval_cut_hash_of_le {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    ∀ rem, calls h p ≤ rem →
      evalWithAnswerFn h (cut (fun _ => 1) p rem) = some (evalWithAnswerFn h p) := by
  induction p using OracleComp.inductionOn with
  | pure a => intro rem _; rfl
  | query_bind q k ih =>
    intro rem hle
    rw [cut_query]
    have hcalls : calls h ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= k) =
        1 + calls h (k (h q)) := rfl
    rw [hcalls] at hle
    rw [if_pos (by omega : 1 ≤ rem)]
    change evalWithAnswerFn h (cut (fun _ => 1) (k (h q)) (rem - 1)) =
      some (evalWithAnswerFn h (k (h q)))
    exact ih (h q) (rem - 1) (by omega)

theorem eval_cut_hash_of_gt {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    ∀ rem, rem < calls h p →
      evalWithAnswerFn h (cut (fun _ => 1) p rem) = none := by
  induction p using OracleComp.inductionOn with
  | pure a => intro rem hlt; simp [calls] at hlt
  | query_bind q k ih =>
    intro rem hlt
    rw [cut_query]
    have hcalls : calls h ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= k) =
        1 + calls h (k (h q)) := rfl
    rw [hcalls] at hlt
    by_cases h1 : 1 ≤ rem
    · rw [if_pos h1]
      change evalWithAnswerFn h (cut (fun _ => 1) (k (h q)) (rem - 1)) = none
      exact ih (h q) (rem - 1) (by omega)
    · rw [if_neg h1]; rfl

private theorem signIdeal_eq_bind (sk : SecretKey) (msg : Message) :
    ∃ (k : (Nat → Nat → Node) → BitVec 256 → OracleComp HashSpec (Option (Bytes S_BYTES))),
      idealProgram .sign (sk, msg) = precomputeT3M (skSeedOf sk) >>= fun t3 =>
        hQuery (wirePrfMsg (skPrfOf sk) msg) >>= fun rAns => k t3 rAns :=
  ⟨_, rfl⟩

theorem calls_signIdeal_pos (h : Hash) (sk : SecretKey) (msg : Message) :
    1 ≤ calls h (idealProgram .sign (sk, msg)) := by
  obtain ⟨k, hk⟩ := signIdeal_eq_bind sk msg
  rw [hk, calls_bind, calls_bind, calls_hQuery]
  omega

private theorem runFixed_mono_cost {α : Type} (h : Hash) (p : OracleComp World α)
    (u : Nat) {r : α × Nat} (hr : r ∈ support (runFixed h p u)) : u ≤ r.2 := by
  induction p using OracleComp.inductionOn generalizing u with
  | pure a =>
    simp only [runFixed_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr; exact le_rfl
  | query_bind q k ih =>
    rw [runFixed_query, mem_support_bind_iff] at hr
    rcases hr with ⟨v, _, hv⟩
    exact le_trans (Nat.le_add_right u (hashCost q)) (ih v (u + hashCost q) hv)

private theorem simulateQ_fixed_liftM {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    simulateQ (fixed h) (liftM p : OracleComp World α) = pure (evalWithAnswerFn h p) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    rw [liftM_bind]
    change simulateQ (fixed h) ((liftM (World.query (.inr q)) : OracleComp World _) >>= _) = _
    rw [simulateQ_bind, simulateQ_spec_query]
    change pure (h q) >>= (fun v => simulateQ (fixed h) (liftM (k v))) = _
    rw [pure_bind, ih]
    rfl

private theorem interactTrimmed_pure {α : Type} (programs : Programs bgs4Sizes) (sk : SecretKey)
    (a : α) (rem srem : Nat) (log : SigningLog bgs4Sizes) :
    interactTrimmed programs sk (pure a) rem srem log = pure (some (a, log, rem)) := rfl

private theorem interactTrimmed_query {α : Type} (programs : Programs bgs4Sizes) (sk : SecretKey)
    (q : (World + SigningSpec bgs4Sizes).Domain)
    (k : (World + SigningSpec bgs4Sizes).Range q → OracleComp (World + SigningSpec bgs4Sizes) α)
    (rem srem : Nat) (log : SigningLog bgs4Sizes) :
    interactTrimmed programs sk
        ((liftM ((World + SigningSpec bgs4Sizes).query q) :
            OracleComp (World + SigningSpec bgs4Sizes) ((World + SigningSpec bgs4Sizes).Range q)) >>= k)
        rem srem log =
      match q with
      | .inl (.inl coin) =>
          (liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x =>
            interactTrimmed programs sk (k x) rem srem log
      | .inl (.inr hq) =>
          if rem = 0 then pure none
          else (liftM (World.query (.inr hq)) : OracleComp World _) >>= fun ans =>
            interactTrimmed programs sk (k ans) (rem - 1) srem log
      | .inr msg =>
          if rem = 0 ∨ srem = 0 then pure none
          else liftM (programs .sign (sk, msg)) >>= fun ans =>
            interactTrimmed programs sk (k ans) (rem - 1) (srem - 1) (log ++ [⟨msg, ans⟩]) := by
  cases q with
  | inl wq => cases wq <;> rfl
  | inr msg => rfl

private theorem runFixed_map {α β : Type} (h : Hash) (f : α → β) (p : OracleComp World α) (u : Nat) :
    runFixed h (f <$> p) u = (fun r => (f r.1, r.2)) <$> runFixed h p u := by
  rw [map_eq_pure_bind, runFixed_bind, map_eq_pure_bind]
  exact bind_congr fun r => by simp only [runFixed_pure]

private theorem fixed_interact_le_trimmed {α : Type} (programs : Programs bgs4Sizes)
    (hsignPos : ∀ h sk msg, 1 ≤ calls h (programs .sign (sk, msg)))
    (h : Hash) (sk : SecretKey) (Q : Nat)
    (a : OracleComp (World + SigningSpec bgs4Sizes) α) :
    ∀ (u rem srem : Nat) (log0 : SigningLog bgs4Sizes)
      (km : (α × SigningLog bgs4Sizes) × Nat → ProbComp Bool)
      (kt : Option (α × SigningLog bgs4Sizes × Nat) → ProbComp Bool),
      Q ≤ u + rem →
      log0.length ≤ u →
      min Q LIFETIME ≤ log0.length + srem →
      (∀ (x : α) (logSuf : SigningLog bgs4Sizes) (uf : Nat),
        uf ≤ Q → (log0 ++ logSuf).length ≤ LIFETIME →
        Pr[= true | km ((x, log0 ++ logSuf), uf)] = 0 ∨
        (∀ remf, Q ≤ uf + remf →
          Pr[= true | km ((x, log0 ++ logSuf), uf)] ≤ Pr[= true | kt (some (x, log0 ++ logSuf, remf))])) →
      (∀ (x : α) (logSuf : SigningLog bgs4Sizes) (uf : Nat),
        (Q < uf ∨ LIFETIME < (log0 ++ logSuf).length) →
        Pr[= true | km ((x, log0 ++ logSuf), uf)] = 0) →
      Pr[= true | runFixed h ((simulateQ (QueryImpl.ofLift World
          (WriterT (SigningLog bgs4Sizes) (OracleComp World)) +
          signingOracle programs sk) a).run) u >>= fun r =>
          km ((r.1.1, log0 ++ r.1.2), r.2)] ≤
      Pr[= true | simulateQ (fixed h) (interactTrimmed programs sk a rem srem log0) >>= kt] := by
  induction a using OracleComp.inductionOn with
  | pure x =>
    intro u rem srem log0 km kt hQ _ _ hcont hzero
    rw [interactTrimmed_pure]
    simp only [simulateQ_pure, WriterT.run_pure, runFixed_pure, pure_bind]
    have hempty : (∅ : SigningLog bgs4Sizes) = [] := rfl
    rw [hempty, List.append_nil]
    by_cases hcond : u ≤ Q ∧ log0.length ≤ LIFETIME
    · rcases hcont x [] u hcond.1 (by simpa using hcond.2) with h0 | hle
      · rw [List.append_nil] at h0; rw [h0]; exact zero_le
      · simpa only [List.append_nil] using hle rem hQ
    · have hbad : Q < u ∨ LIFETIME < (log0 ++ []).length := by simp; omega
      have h0 := hzero x [] u hbad
      rw [List.append_nil] at h0
      rw [h0]; exact zero_le
  | query_bind q k ih =>
    intro u rem srem log0 km kt hQ hlogU hsrem hcont hzero
    rw [interactTrimmed_query]
    simp only [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind]
    cases q with
    | inl wq =>
      have hof : ((QueryImpl.ofLift World (WriterT (SigningLog bgs4Sizes) (OracleComp World)) +
          signingOracle programs sk) (.inl wq)).run =
          ((liftM (World.query wq) : OracleComp World _) >>= fun x => pure (x, ([] : SigningLog bgs4Sizes))) := by
        change (liftM (liftM (World.query wq) : OracleComp World _) :
            WriterT (SigningLog bgs4Sizes) (OracleComp World) _).run = _
        rw [WriterT.run_liftM, map_eq_pure_bind]
        rfl
      rw [hof, bind_assoc]
      simp only [pure_bind]
      have hnil : ∀ (s : α × SigningLog bgs4Sizes),
          (([] : SigningLog bgs4Sizes) ++ s.2) = s.2 := fun _ => List.nil_append _
      simp only [hnil]
      cases wq with
      | inl coin =>
        dsimp only
        rw [runFixed_query, simulateQ_bind, simulateQ_spec_query, bind_assoc, bind_assoc]
        simp only [fixed, hashCost, Nat.add_zero]
        rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
        apply ENNReal.tsum_le_tsum; intro x
        apply mul_le_mul' le_rfl
        have hmap : (fun p : α × SigningLog bgs4Sizes => (p.1, p.2)) = id := rfl
        rw [hmap, id_map]
        exact ih x u rem srem log0 km kt hQ hlogU hsrem hcont hzero
      | inr hq =>
        dsimp only
        rw [runFixed_query, bind_assoc]
        simp only [fixed, hashCost, pure_bind]
        have hmap : (fun p : α × SigningLog bgs4Sizes => (p.1, p.2)) = id := rfl
        rw [hmap, id_map]
        by_cases hrem0 : rem = 0
        · rw [if_pos hrem0]
          have hlhs : Pr[= true | runFixed h ((simulateQ (QueryImpl.ofLift World
              (WriterT (SigningLog bgs4Sizes) (OracleComp World)) +
              signingOracle programs sk) (k (h hq))).run) (u + 1) >>= fun r =>
              km ((r.1.1, log0 ++ r.1.2), r.2)] = 0 := by
            rw [probOutput_bind_eq_tsum]
            refine ENNReal.tsum_eq_zero.mpr fun r => ?_
            by_cases hr : r ∈ support (runFixed h ((simulateQ (QueryImpl.ofLift World
                (WriterT (SigningLog bgs4Sizes) (OracleComp World)) +
                signingOracle programs sk) (k (h hq))).run) (u + 1))
            · have hge := runFixed_mono_cost h _ (u + 1) hr
              rw [hzero r.1.1 r.1.2 r.2 (Or.inl (by omega)), mul_zero]
            · rw [(probOutput_eq_zero_iff _ _).mpr hr, zero_mul]
          rw [hlhs]; exact zero_le
        · rw [if_neg hrem0, simulateQ_bind, simulateQ_spec_query]
          change _ ≤ Pr[= true | (pure (h hq) >>= fun ans =>
            simulateQ (fixed h) (interactTrimmed programs sk (k ans) (rem - 1) srem log0)) >>= kt]
          rw [pure_bind]
          exact ih (h hq) (u + 1) (rem - 1) srem log0 km kt (by omega) (by omega) hsrem hcont hzero
    | inr msg =>
      dsimp only
      have hsg : ((QueryImpl.ofLift World (WriterT (SigningLog bgs4Sizes) (OracleComp World)) +
          signingOracle programs sk) (.inr msg)).run =
          (liftM (programs .sign (sk, msg)) >>= fun ans => pure (ans, [⟨msg, ans⟩])) :=
        signingOracle_run programs sk msg
      rw [hsg, bind_assoc]
      simp only [pure_bind]
      rw [runFixed_bind, runFixed_liftM, bind_assoc, pure_bind, runFixed_map, bind_map_left]
      set ans := evalWithAnswerFn h (programs .sign (sk, msg))
      set cs := calls h (programs .sign (sk, msg))
      have hcs : 1 ≤ cs := hsignPos h sk msg
      by_cases hstop : rem = 0 ∨ srem = 0
      · rw [if_pos hstop]
        have hlhs : Pr[= true | runFixed h ((simulateQ (QueryImpl.ofLift World
            (WriterT (SigningLog bgs4Sizes) (OracleComp World)) +
            signingOracle programs sk) (k ans)).run) (u + cs) >>= fun r =>
            km ((r.1.1, log0 ++ ([⟨msg, ans⟩] ++ r.1.2)), r.2)] = 0 := by
          rw [probOutput_bind_eq_tsum]
          refine ENNReal.tsum_eq_zero.mpr fun r => ?_
          by_cases hr : r ∈ support (runFixed h ((simulateQ (QueryImpl.ofLift World
              (WriterT (SigningLog bgs4Sizes) (OracleComp World)) +
              signingOracle programs sk) (k ans)).run) (u + cs))
          · have hge := runFixed_mono_cost h _ (u + cs) hr
            have hbad : Q < r.2 ∨ LIFETIME < (log0 ++ (([⟨msg, ans⟩] : SigningLog bgs4Sizes) ++ r.1.2)).length := by
              rcases hstop with rfl | rfl
              · left; omega
              · simp only [List.length_append, List.length_cons, List.length_nil]
                by_cases hQL : Q ≤ LIFETIME
                · left; have : Q ≤ log0.length := by omega
                  omega
                · right; have : LIFETIME ≤ log0.length := by omega
                  omega
            rw [hzero r.1.1 (([⟨msg, ans⟩] : SigningLog bgs4Sizes) ++ r.1.2) r.2 hbad, mul_zero]
          · rw [(probOutput_eq_zero_iff _ _).mpr hr, zero_mul]
        simpa only [Function.comp_apply] using hlhs.trans_le zero_le
      · rw [if_neg hstop, simulateQ_bind, simulateQ_fixed_liftM, bind_assoc, pure_bind]
        have hremPos : 1 ≤ rem := by omega
        have hsremPos : 1 ≤ srem := by omega
        have hih := ih ans (u + cs) (rem - 1) (srem - 1) (log0 ++ [⟨msg, ans⟩]) km kt
          (by omega) (by simp; omega) (by simp; omega)
          (fun x logSuf uf huf hlen => by
            simpa only [List.append_assoc] using hcont x ([⟨msg, ans⟩] ++ logSuf) uf huf (by simpa only [List.append_assoc] using hlen))
          (fun x logSuf uf hbad => by
            simpa only [List.append_assoc] using hzero x ([⟨msg, ans⟩] ++ logSuf) uf (by simpa only [List.append_assoc] using hbad))
        simpa only [Function.comp_apply, List.append_assoc] using hih

private theorem fixed_real_le_trimmed (programs : Programs bgs4Sizes)
    (hsignPos : ∀ h sk msg, 1 ≤ calls h (programs .sign (sk, msg)))
    (h : Hash) (adv : Adversary bgs4Sizes) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | runFixed h (game programs adv) 0] ≤
      Pr[= true | simulateQ (fixed h) (gameTrimmed programs Q adv)] := by
  have hproj (m : ProbComp (Bool × Nat)) :
      Pr[fun r => r.1 = true ∧ r.2 ≤ Q | m] =
        Pr[= true | m >>= fun r => pure (r.1 && decide (r.2 ≤ Q))] := by
    rw [probOutput_bind_eq_tsum, probEvent_eq_tsum_ite]
    apply tsum_congr; intro ⟨b, u⟩
    by_cases hb : b = true ∧ u ≤ Q <;> simp [hb]
  rw [hproj]
  unfold game gameTrimmed gameTrimmedWithSk
  simp only [runFixed_bind, simulateQ_bind, bind_assoc]
  have hsk1 : runFixed h (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey) 0 =
      ($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => pure (sk, 0) := by
    have hcomp : ∀ (p : ProbComp SecretKey),
        runFixed h (liftM p : OracleComp World SecretKey) 0 = p >>= fun sk => pure (sk, 0) := by
      intro p
      induction p using OracleComp.inductionOn with
      | pure a => simp [runFixed_pure]
      | query_bind q k ih =>
        rw [liftM_bind]
        change runFixed h ((liftM (World.query (.inl q)) : OracleComp World _) >>= _) 0 = _
        rw [runFixed_query, bind_assoc]
        change (query (spec := unifSpec) q >>= fun v => runFixed h (liftM (k v)) 0) = _
        exact bind_congr fun v => ih v
    exact hcomp _
  have hsk2 : simulateQ (fixed h) (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey) =
      ($ᵗ SecretKey : ProbComp SecretKey) := by
    have hcomp : ∀ (p : ProbComp SecretKey),
        simulateQ (fixed h) (liftM p : OracleComp World SecretKey) = p := by
      intro p
      induction p using OracleComp.inductionOn with
      | pure a => simp
      | query_bind q k ih =>
        rw [liftM_bind]
        change simulateQ (fixed h) ((liftM (World.query (.inl q)) : OracleComp World _) >>= _) = _
        rw [simulateQ_bind, simulateQ_spec_query]
        change query (spec := unifSpec) q >>= (fun v => simulateQ (fixed h) (liftM (k v))) = _
        exact bind_congr fun v => ih v
    exact hcomp _
  rw [hsk1, hsk2, bind_assoc]
  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  apply ENNReal.tsum_le_tsum; intro sk
  apply mul_le_mul' le_rfl
  simp only [pure_bind, runFixed_liftM, simulateQ_fixed_liftM, Nat.zero_add]
  generalize hkgVal : (evalWithAnswerFn h (programs .keygen sk) : Option PublicKey) = kgOpt
  cases kgOpt with
  | none => simp [runFixed_pure]
  | some pk =>
    dsimp only
    rw [runFixed_bind, simulateQ_bind, bind_assoc]
    set u0 := calls h (programs .keygen sk)
    let km : (Option (Forgery bgs4Sizes) × SigningLog bgs4Sizes) × Nat → ProbComp Bool :=
      fun r =>
        match r.1.1 with
        | none => pure false
        | some forgery =>
            let chk := evalWithAnswerFn h (checkForgery programs pk r.1.2 forgery)
            let cv := calls h (checkForgery programs pk r.1.2 forgery)
            pure ((decide r.1.2.WithinLifetime && chk) && decide (r.2 + cv ≤ Q))
    let kt : Option (Option (Forgery bgs4Sizes) × SigningLog bgs4Sizes × Nat) → ProbComp Bool :=
      fun res =>
        match res with
        | none => pure false
        | some (none, _, _) => pure false
        | some (some forgery, log, remAfter) =>
            pure (evalWithAnswerFn h (verifyTrimmed programs pk log forgery remAfter))
    have hmid :
        Pr[= true | runFixed h ((simulateQ (QueryImpl.ofLift World
            (WriterT (SigningLog bgs4Sizes) (OracleComp World)) +
            signingOracle programs sk) (adv pk)).run) u0 >>= fun r =>
            km ((r.1.1, [] ++ r.1.2), r.2)] ≤
        Pr[= true | simulateQ (fixed h) (interactTrimmed programs sk (adv pk) Q (min Q LIFETIME) []) >>= kt] := by
      apply fixed_interact_le_trimmed programs hsignPos h sk Q (adv pk) u0 Q (min Q LIFETIME) [] km kt
        (by omega) (by simp) (by simp)
      · intro fin logSuf uf huf hlen
        cases fin with
        | none => left; simp [km]
        | some forgery =>
          right; intro remf hQrem
          simp only [km, kt, List.nil_append, probOutput_pure]
          have hcv : calls h (checkForgery programs pk logSuf forgery) =
              calls h (programs .verify (forgery.message, pk, forgery.signature)) := by
            simp [checkForgery]
          have hchk : evalWithAnswerFn h (checkForgery programs pk logSuf forgery) =
              ((evalWithAnswerFn h (programs .verify (forgery.message, pk, forgery.signature))).isSome &&
                decide (¬ logSuf.Contains forgery.message forgery.signature)) := by
            simp [checkForgery]
          rw [hcv, hchk]
          by_cases hbud : uf + calls h (programs .verify (forgery.message, pk, forgery.signature)) ≤ Q
          · have hleRem : calls h (programs .verify (forgery.message, pk, forgery.signature)) ≤ remf := by omega
            have hcut := eval_cut_hash_of_le h (programs .verify (forgery.message, pk, forgery.signature)) remf hleRem
            unfold verifyTrimmed
            rw [evalWithAnswerFn_bind, hcut]
            cases evalWithAnswerFn h (programs .verify (forgery.message, pk, forgery.signature)) with
            | none => simp
            | some u =>
              cases u
              by_cases hmem : logSuf.Contains forgery.message forgery.signature
              · simp [hbud, hmem]
              · simp [hbud, hmem]; split_ifs <;> simp
          · simp [hbud]
      · intro fin logSuf uf hbad
        cases fin with
        | none => simp [km]
        | some forgery =>
          simp only [km, List.nil_append]
          rcases hbad with hQlt | hLlt
          · have : ¬ (uf + calls h (checkForgery programs pk logSuf forgery) ≤ Q) := by omega
            simp [this]
          · have : ¬ logSuf.WithinLifetime := by unfold SigningLog.WithinLifetime; simp at hLlt; omega
            simp [this]
    refine le_trans (le_of_eq (congrArg (fun m => Pr[= true | m]) ?_))
      (le_trans hmid (le_of_eq (congrArg (fun m => Pr[= true | m]) ?_)))
    · unfold interact
      apply bind_congr; intro ⟨⟨fin, log⟩, uf⟩
      cases fin with
      | none => simp [km, runFixed_pure]
      | some forgery =>
        simp only [km, List.nil_append, runFixed_bind, runFixed_liftM, runFixed_pure, pure_bind]
    · apply bind_congr; intro res
      cases res with
      | none => simp [kt]
      | some p =>
        rcases p with ⟨fin, log, remAfter⟩
        cases fin with
        | none => simp [kt]
        | some forgery => simp [kt, simulateQ_fixed_liftM]

/-- Budget trimming theorem: the counted real experiment winning within `Q` queries is bounded
    by the trimmed world game `gameTrimmed idealProgram Q adv`. -/
theorem real_le_trimmed (adv : Adversary bgs4Sizes) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
      Pr[= true | (simulateQ shared (gameTrimmed idealProgram Q adv)).run' ∅] := by
  unfold experiment
  rw [← shared_count_eq_counted (game idealProgram adv) ∅]
  have hEv : Pr[= true | (simulateQ shared (gameTrimmed idealProgram Q adv)).run' ∅] =
      Pr[fun b => b = true | (simulateQ shared (gameTrimmed idealProgram Q adv)).run' ∅] :=
    (probEvent_eq_eq_probOutput _ true).symm
  rw [hEv]
  exact shared_event_le (count (game idealProgram adv) 0) (gameTrimmed idealProgram Q adv)
    (fun r => r.1 = true ∧ r.2 ≤ Q) (fun b => b = true)
    (fun h => by
      rw [probEvent_eq_eq_probOutput]
      exact fixed_real_le_trimmed idealProgram calls_signIdeal_pos h adv Q)

end ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899

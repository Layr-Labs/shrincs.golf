import ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.Trim
import ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.NoForgery

/-!
# EXT-15B · `BlindSim2899Sign.lean`: the sign-program interface of §5a–§5c

§5a–§5c never use the sign program's code. They use only the three facts of `SignIface sgn`, about a sign program
`sgn` relative to the frozen v1 program `signPlain`:

* `val_sound` — if `sgn` returns `some sig`, the plain program returns the same `some sig` (a capped loop may
  return `none` where the plain one succeeds; that is allowed);
* `trace_sub` — `sgn`'s query trace is a sublist of the plain trace (`queriedOn`, EXT-13's `NoForgery.lean`);
* `calls_pos` — `sgn` makes at least one hash call (the `PRF_msg` query), as §3's trimming needs.

The full equality `evalWithAnswerFn_signIdeal_eq_plain` is used **only** in this file, to prove `val_sound` for the
memoized signer.

**Scheme seam.** This lane's `Scheme.lean` is EXT-6's (`fae8303d232f…`): its `signIdeal` *is* the plain program.
EXT-11's memoized `signIdeal` is reproduced in §2 below as `Memo.signIdealMemo`, with EXT-11's definitions and
proofs copied verbatim (`Scheme.lean` `ce0d6a071ead…`, lines 577–656 and 3216–3608; only the namespace and the two
program names differ). Under EXT-11's `Scheme.lean` the one line to change is `signPlain := signIdealPlain`, and
`Memo.signIdealMemo` is then `Scheme.signIdeal` (both are the same program text).

Contents:
1. `SignProg`, `signPlain`, `progWith`, `SignIface`, `signIface_plain`, `progWith_signPlain`.
2. EXT-11's memoized signer (verbatim) and `signIface_memo`.
3. §3 for any `progWith sgn`: `real_le_trimmed_with` (EXT-13's `Trim.lean` argument, which is program-generic;
   its private lemmas are re-stated here).
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-! ### 1. The plain program and the interface -/

/-- A sign program of the 2,899 B scheme. -/
abbrev SignProg : Type := SecretKey × Message → OracleComp HashSpec (Option (Bytes S_BYTES))

/-- The frozen v1 sign program (`CONTRACT_2899.md`, un-memoized `signTryLoop`).
    **Seam:** `signIdeal` on this lane's Scheme (`fae8303d232f`); `signIdealPlain` on EXT-11's (`ce0d6a071ead`). -/
abbrev signPlain : SignProg := signIdealPlain

/-- The ideal programs with sign program `sgn` (keygen and verify are the scheme's). -/
def progWith (sgn : SignProg) : Programs bgs4Sizes
  | .keygen, sk => keygenIdeal sk
  | .sign, input => sgn input
  | .verify, input => verifyIdeal input

theorem progWith_signIdeal : progWith signIdeal = idealProgram := by
  funext p input; cases p <;> rfl

@[simp] theorem progWith_sign (sgn : SignProg) (x : SecretKey × Message) : progWith sgn .sign x = sgn x := rfl
@[simp] theorem progWith_keygen (sgn : SignProg) (sk : SecretKey) : progWith sgn .keygen sk = keygenIdeal sk := rfl
@[simp] theorem progWith_verify (sgn : SignProg) (x : Message × PublicKey × Bytes S_BYTES) :
    progWith sgn .verify x = verifyIdeal x := rfl

/-- **The sign-program interface of §5a–§5c** (spec correction 2). -/
structure SignIface (sgn : SignProg) : Prop where
  /-- (a) a successful run returns the plain program's signature. -/
  val_sound : ∀ (h : Hash) (x : SecretKey × Message) (sig : Bytes S_BYTES),
    evalWithAnswerFn h (sgn x) = some sig → evalWithAnswerFn h (signPlain x) = some sig
  /-- (b) the query trace is a sublist of the plain trace. -/
  trace_sub : ∀ (h : Hash) (x : SecretKey × Message), (queriedOn h (sgn x)).Sublist (queriedOn h (signPlain x))
  /-- (c) at least one hash call (`calls_signIdeal_pos`). -/
  calls_pos : ∀ (h : Hash) (x : SecretKey × Message), 1 ≤ calls h (sgn x)

/-- The plain program meets the interface. -/
theorem signIface_plain : SignIface signPlain where
  val_sound _ _ _ hs := hs
  trace_sub _ _ := List.Sublist.refl _
  calls_pos h x := by
    rcases x with ⟨sk, msg⟩
    have hk : ∃ k, signPlain (sk, msg) = hQuery (wirePrfMsg (skPrfOf sk) msg) >>= k := ⟨_, rfl⟩
    obtain ⟨k, hk⟩ := hk
    rw [hk, calls_bind, calls_hQuery]
    exact Nat.le_add_right 1 _

/-- `queriedOn` of a bind (the trace of `oa`, then the trace of the continuation at `oa`'s value). -/
theorem queriedOn_bind (h : Hash) {α β : Type} (oa : OracleComp HashSpec α) (f : α → OracleComp HashSpec β) :
    queriedOn h (oa >>= f) = queriedOn h oa ++ queriedOn h (f (evalWithAnswerFn h oa)) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [queriedOn]
  | query_bind q k ih =>
    change q :: queriedOn h (k (h q) >>= f) =
      (q :: queriedOn h (k (h q))) ++ queriedOn h (f (evalWithAnswerFn h (k (h q))))
    rw [ih (h q)]; rfl

/-! ### 2. `Scheme.signIdeal` (EXT-11 memo + SIGN-CAP `K = 14`) meets `SignIface` -/

namespace Memo

abbrev signIdealMemo : SignProg := signIdeal

/-- EXT-11's `queryTrace` is EXT-13's `queriedOn` (the same `OracleComp.construct`). -/
theorem queryTrace_eq_queriedOn (h : Hash) {α : Type} (oa : OracleComp HashSpec α) :
    queryTrace h oa = queriedOn h oa := rfl

attribute [local irreducible] topTableM signTryLoopMemo signTryLoop in
/-- (b) for `Scheme.signIdeal`: its trace is a sublist of the plain signer's. -/
theorem queriedOn_signIdealMemo_sublist (h : Hash) (x : SecretKey × Message) :
    (queriedOn h (signIdealMemo x)).Sublist (queriedOn h (signPlain x)) := by
  rcases x with ⟨sk, msg⟩
  rw [← queryTrace_eq_queriedOn, ← queryTrace_eq_queriedOn]
  unfold signIdealMemo signPlain signIdeal signIdealPlain
  rw [queryTrace_query_bind, queryTrace_query_bind]
  refine List.Sublist.cons_cons _ ?_
  apply queryTrace_bind_sublist
  have htbl := topTable_canon h (skSeedOf sk)
  generalize evalWithAnswerFn h (topTableM (skSeedOf sk)) = tbl at htbl ⊢
  try dsimp only
  rw [queryTrace_bind, queryTrace_bind]
  have hm := memoSound_empty h (skSeedOf sk)
  have hsub := queryTrace_signTryLoopMemo_sublist h (skSeedOf sk) _ htbl
    (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) msg M_FTS 0 MemoPR.empty 0 hm
  rcases evalWithAnswerFn_signTryLoopMemo_eq h (skSeedOf sk) _ htbl (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) msg
      M_FTS 0 MemoPR.empty 0 hm with h0 | heq
  · rw [h0]
    exact List.Sublist.append hsub (List.nil_sublist _)
  · rw [heq]
    exact List.Sublist.append hsub (List.Sublist.refl _)

/-- (c) for `Scheme.signIdeal`. -/
theorem calls_signIdealMemo_pos (h : Hash) (x : SecretKey × Message) : 1 ≤ calls h (signIdealMemo x) := by
  rcases x with ⟨sk, msg⟩
  have hk : ∃ k, signIdealMemo (sk, msg) = hQuery (wirePrfMsg (skPrfOf sk) msg) >>= k := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ := hk
  rw [hk, calls_bind, calls_hQuery]
  exact Nat.le_add_right 1 _

/-- **`Scheme.signIdeal` (EXT-11 memo + SIGN-CAP `K = 14`) meets `SignIface`.** -/
theorem signIface_memo : SignIface signIdealMemo where
  val_sound h x sig hs := evalWithAnswerFn_signIdeal_some h x sig hs
  trace_sub := queriedOn_signIdealMemo_sublist
  calls_pos := calls_signIdealMemo_pos

end Memo

/-! ### 3. §3 for `progWith sgn` (EXT-13's `Trim.lean` argument; its private lemmas re-stated verbatim) -/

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

/-- **§3 for any sign program meeting the interface.** Only `calls_pos` is used. -/
theorem real_le_trimmed_with (sgn : SignProg) (hI : SignIface sgn) (adv : Adversary bgs4Sizes) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment (progWith sgn) adv] ≤
      Pr[= true | (simulateQ shared (gameTrimmed (progWith sgn) Q adv)).run' ∅] := by
  unfold experiment
  rw [← shared_count_eq_counted (game (progWith sgn) adv) ∅]
  have hEv : Pr[= true | (simulateQ shared (gameTrimmed (progWith sgn) Q adv)).run' ∅] =
      Pr[fun b => b = true | (simulateQ shared (gameTrimmed (progWith sgn) Q adv)).run' ∅] :=
    (probEvent_eq_eq_probOutput _ true).symm
  rw [hEv]
  exact shared_event_le (count (game (progWith sgn) adv) 0) (gameTrimmed (progWith sgn) Q adv)
    (fun r => r.1 = true ∧ r.2 ≤ Q) (fun b => b = true)
    (fun h => by
      rw [probEvent_eq_eq_probOutput]
      exact fixed_real_le_trimmed (progWith sgn) (fun h sk msg => hI.calls_pos h (sk, msg)) h adv Q)

end ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899

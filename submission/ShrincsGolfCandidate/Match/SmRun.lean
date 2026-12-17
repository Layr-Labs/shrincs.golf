import ShrincsGolfCandidate.Match.SmAdditive

namespace ShrincsGolfCandidate.J8.Shared

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2769.Security (cE)
open J3 (checkFlag)
open scoped ENNReal
open Classical
noncomputable section

open S2795.Transfer (shared)
open Bgs4.Ext2899.R97 (ind probEvent_eq_ev_ind)

/-- The accounting is uniform in the rule used to answer disclosed calls. -/
abbrev Opening := Plant → CtrTab → List GoodDigest → Words → Query → Option (BitVec 256)

noncomputable def callWith (ans : Opening) (w : Plant) (raw : CtrTab) (st : DetSt) (q : Query) : OracleComp World (BitVec 256 × DetSt) :=
  match ans w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q with
  | some a => pure (a, st)
  | none => (liftM (World.query (.inr q)) : OracleComp World (BitVec 256)) >>= fun y => pure (y, st.record (wordsOf w.vals w.sr raw) q y)

/-- The run of a forger with `rem` calls and `srem` signatures left. -/
noncomputable def runWith (ans : Opening) (w : Plant) (pm : MsgTab) (raw : CtrTab) {α : Type} : OracleComp (World + SigningSpec Sizes69) α →
    Nat → Nat → DetSt → OracleComp World (DetOut α) :=
  OracleComp.construct (fun a rem srem st => pure (some (a, rem, srem), st)) fun q _ next rem srem st =>
    match q, next with
    | .inl (.inl coin), next => (liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x => next x rem srem st
    | .inl (.inr q), next => match rem with
      | 0 => pure (none, st)
      | rem + 1 => callWith ans w raw st q >>= fun p => next p.1 rem srem p.2
    | .inr m, next => match rem, srem with
      | rem + 1, srem + 1 => detSign w pm raw st m >>= fun p => next p.1 rem srem p.2
      | _, _ => pure (none, st)

noncomputable def gameWith (ans : Opening) (w : Plant) (pm : MsgTab) (raw : CtrTab) (Q : Nat) (adv : Adversary Sizes69) : OracleComp World DetSt :=
  Prod.snd <$> runWith ans w pm raw (withVerify adv w.pk) Q S2795.LIFETIME ⟨[], [], []⟩

noncomputable def expWith (ans : Opening) (Q : Nat) (adv : Adversary Sizes69) : ProbComp (Plant × CtrTab × DetSt) := do
  let w ← $ᵗ Plant
  let pm ← $ᵗ MsgTab
  let raw ← $ᵗ CtrTab
  let st ← (simulateQ shared (gameWith ans w pm raw Q adv)).run' ∅
  return (w, raw, st)

section
variable (ans : Opening) (w : Plant) (pm : MsgTab) (raw : CtrTab) {α β : Type} (rem srem : Nat) (st : DetSt)

theorem detRun_pure (a : α) : runWith ans w pm raw (pure a) rem srem st = pure (some (a, rem, srem), st) := rfl
theorem detRun_coin (c : unifSpec.Domain) (k : unifSpec.Range c → OracleComp (World + SigningSpec Sizes69) α) :
    runWith ans w pm raw ((liftM ((World + SigningSpec Sizes69).query (.inl (.inl c))) : OracleComp (World + SigningSpec Sizes69) _) >>= k) rem srem st =
      (liftM (World.query (.inl c)) : OracleComp World _) >>= fun x => runWith ans w pm raw (k x) rem srem st := rfl
theorem detRun_hash_zero (q : Query) (k : BitVec 256 → OracleComp (World + SigningSpec Sizes69) α) :
    runWith ans w pm raw ((liftM ((World + SigningSpec Sizes69).query (.inl (.inr q))) : OracleComp (World + SigningSpec Sizes69) _) >>= k) 0 srem st =
      pure (none, st) := rfl
theorem detRun_hash (q : Query) (k : BitVec 256 → OracleComp (World + SigningSpec Sizes69) α) :
    runWith ans w pm raw ((liftM ((World + SigningSpec Sizes69).query (.inl (.inr q))) : OracleComp (World + SigningSpec Sizes69) _) >>= k) (rem + 1) srem st =
      callWith ans w raw st q >>= fun p => runWith ans w pm raw (k p.1) rem srem p.2 := rfl
theorem detRun_sign (m : Message) (k : Option Sig → OracleComp (World + SigningSpec Sizes69) α) :
    runWith ans w pm raw ((liftM ((World + SigningSpec Sizes69).query (.inr m)) : OracleComp (World + SigningSpec Sizes69) _) >>= k) (rem + 1) (srem + 1) st =
      detSign w pm raw st m >>= fun p => runWith ans w pm raw (k p.1) rem srem p.2 := rfl
theorem detRun_sign_stop (m : Message) (k : Option Sig → OracleComp (World + SigningSpec Sizes69) α) (h : rem = 0 ∨ srem = 0) :
    runWith ans w pm raw ((liftM ((World + SigningSpec Sizes69).query (.inr m)) : OracleComp (World + SigningSpec Sizes69) _) >>= k) rem srem st =
      pure (none, st) := by
  rcases h with rfl | rfl
  · rfl
  · cases rem <;> rfl
end

theorem addSig_mem (st : DetSt) (x y : Signed) : y ∈ (st.addSig x).sigs ↔ y = x ∨ y ∈ st.sigs := by
  unfold DetSt.addSig
  split_ifs with h
  · exact ⟨.inr, fun a => a.elim (fun e => e ▸ h) id⟩
  · exact List.mem_cons

theorem signDone_checks (w : Plant) (raw : CtrTab) (st : DetSt) (m : Message)
    (o : Option (MRVal × GoodDigest)) : (signDone w raw st m o).2.checks = st.checks := by
  rcases o with _|⟨r,g⟩
  · rfl
  · exact addSig_checks _ _

structure Inv (W : CWords) (st : DetSt) (c : QueryCache HashSpec) : Prop where
  alive : ∀ x ∈ st.sigs, AliveAt W x.2.2.pos
  seen : ∀ q, (c q).isSome → (hMsgFrameM q).isSome ∨ ∃ ch ∈ st.checks, ch.2.2.1 = q
  /-- A query is recorded once. -/
  nodup : (st.checks.map fun ch => ch.2.2.1).Nodup

variable {raw : CtrTab} {W : CWords} {st : DetSt} {c : QueryCache HashSpec}

theorem Inv.sd (h : Inv W st c) : ∀ g ∈ st.sd, AliveAt W g.pos := fun g hg => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg
  exact h.alive x hx

/-- A call that needs no new record. -/
theorem Inv.ro (h : Inv W st c) {q : Query} (hq : (hMsgFrameM q).isSome ∨ ∃ ch ∈ st.checks, ch.2.2.1 = q) {y : BitVec 256 × QueryCache HashSpec}
    (hy : y ∈ support ((HashSpec.randomOracle q).run c)) : Inv W st y.2 := by
  refine ⟨h.alive, fun q' hq' => ?_, h.nodup⟩
  rcases S2795.Budgets.mem_support_ro q c y hy with ⟨-, e⟩ | ⟨-, e⟩
  · rw [e] at hq'; exact h.seen q' hq'
  · by_cases hqq : q' = q
    · rw [hqq]; exact hq
    · rw [e, QueryCache.cacheQuery_of_ne _ _ hqq] at hq'; exact h.seen q' hq'

/-- The search of the signer asks only the message hash, and finds digests on living routes. -/
theorem find_inv (t3 : Nat → Nat) (r0 : MRVal) (m : Message) : ∀ (fuel i : Nat) (c : QueryCache HashSpec), Inv W st c →
    ∀ x ∈ support ((simulateQ shared (findM t3 W r0 m fuel i)).run c), Inv W st x.2 ∧ ∀ y, x.1 = some y → AliveAt W y.2.pos
  | 0, i, c, h, x, hx => by
    unfold findM at hx
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx; exact ⟨h, fun _ e => by cases e⟩
  | fuel + 1, i, c, h, x, hx => by
    unfold findM at hx
    rw [simulateQ_bind, StateT.run_bind, run_hash, mem_support_bind_iff] at hx
    obtain ⟨y, hy, hx⟩ := hx
    have h' := h.ro (.inl (by rw [hMsgFrameM_wireHMsg]; rfl)) hy
    split at hx
    · exact find_inv t3 r0 m fuel (i + 1) y.2 h' x hx
    · split_ifs at hx with ha
      · rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
        subst hx; exact ⟨h', fun _ e => by cases e; exact ha⟩
      · exact find_inv t3 r0 m fuel (i + 1) y.2 h' x hx


theorem inv_fresh {W : CWords} {st : DetSt} {c : QueryCache HashSpec}
    (hi : Inv W st c) {q : Query} (hd : hMsgFrameM q = none) (hm : checkMemo st q = none) :
    c q = none ∧ ∀ y, Inv W (st.record W q y) (c.cacheQuery q y) := by
  constructor
  · by_contra hn
    rcases hi.seen q (Option.isSome_iff_ne_none.mpr hn) with h | h
    · rw [hd] at h; cases h
    · exact checkMemo_none hm h
  · intro y
    rw [record_fresh st W hd hm]
    refine ⟨hi.alive,fun t ht => ?_,List.nodup_cons.mpr ⟨?_,hi.nodup⟩⟩
    · by_cases e : t = q
      · exact .inr ⟨_,List.mem_cons_self,e.symm⟩
      · rw [QueryCache.cacheQuery_of_ne _ _ e] at ht
        exact (hi.seen t ht).imp_right fun ⟨a,ha,ea⟩ => ⟨a,List.mem_cons_of_mem _ ha,ea⟩
    · intro h
      obtain ⟨a,ha,e⟩ := List.mem_map.mp h
      exact checkMemo_none hm ⟨a,ha,e⟩

theorem inv_sign (w : Plant) (raw : CtrTab) {st : DetSt} {c : QueryCache HashSpec}
    (hi : Inv (wordsOf w.vals w.sr raw) st c) (m : Message) (o : Option (MRVal × GoodDigest))
    (ha : ∀ y, o = some y → AliveAt (wordsOf w.vals w.sr raw) y.2.pos) :
    Inv (wordsOf w.vals w.sr raw) (signDone w raw st m o).2 c := by
  rcases o with _ | ⟨r,g⟩
  · exact hi
  · refine ⟨fun x hx => ?_,by rw [signDone_checks]; exact hi.seen,
      by rw [signDone_checks]; exact hi.nodup⟩
    rcases (addSig_mem st (m,r,g) x).mp hx with rfl | hx
    · exact ha _ rfl
    · exact hi.alive x hx

private theorem average {α : Type} (mx : ProbComp α) {f g : α → ℝ≥0∞} {a b : ℝ≥0∞}
    (h : ∀ x ∈ support mx, f x + a ≤ b + g x) :
    expectedValue mx f + a ≤ b + expectedValue mx g :=
  (ev_avg (p := fun _ => b) mx h).trans (add_le_add (ev_fix mx b).le le_rfl)

variable (ans : Opening)

theorem run_paid (w : Plant) (pm : MsgTab) (raw : CtrTab) {α : Type}
    (p : OracleComp (World + SigningSpec Sizes69) α) :
    ∀ n s st c, Inv (wordsOf w.vals w.sr raw) st c → Valid st.sd st.checks →
      Paid w raw st.checks c (runWith ans w pm raw p n s st) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro n s st c hi hv
    exact stop w raw st hv c _
  | query_bind q k ih =>
    intro n s st c hi hv
    rcases q with (a | q) | m
    · rw [detRun_coin]
      rw [Paid,sh_bind,sh_bind,sh_coin a,sh_coin a]
      exact average _ fun y _ => ih y n s st c hi hv
    · cases n with
      | zero => rw [detRun_hash_zero]; exact stop w raw st hv c _
      | succ n =>
        rw [detRun_hash, callWith]
        cases ho : ans w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q with
        | some a => simp only [pure_bind]; exact ih a n s st c hi hv
        | none =>
          simp only [bind_assoc,pure_bind]
          let W := wordsOf w.vals w.sr raw
          by_cases hq : (hMsgFrameM q).isSome ∨ ∃ ch ∈ st.checks, ch.2.2.1 = q
          · simp only [Paid,sh_bind,sh_hash]
            refine average _ fun y hy => ?_
            have hi' := hi.ro hq hy
            have he : (st.record W q y.1).sigs = st.sigs ∧ (st.record W q y.1).checks = st.checks := by
              unfold DetSt.record
              cases hd : hMsgFrameM q with
              | none => dsimp only; rw [if_pos (hq.resolve_left (by simp [hd]))]; exact ⟨rfl,rfl⟩
              | some p => obtain ⟨r,m⟩ := p; exact ⟨rfl,rfl⟩
            have ih' := ih y.1 n s (st.record W q y.1) y.2
              ⟨by rw [he.1]; exact hi'.alive,by rw [he.2]; exact hi'.seen,by rw [he.2]; exact hi'.nodup⟩
              (hv.record _ q _)
            rw [he.2] at ih'
            exact ih'
          · have hd : hMsgFrameM q = none := by
              by_contra hn; exact hq (.inl (Option.isSome_iff_ne_none.mpr hn))
            have hm : checkMemo st q = none := by
              cases e : checkMemo st q with
              | none => rfl
              | some z =>
                obtain ⟨a,ha,eq,-⟩ := checkMemo_some e
                exact (hq (.inr ⟨a,ha,eq⟩)).elim
            obtain ⟨hc,hi'⟩ := inv_fresh hi hd hm
            exact fresh w raw st hv c q hd hm hc _ fun y =>
              ih y n s _ _ (hi' y) (hv.record W q y)
    · by_cases hz : n = 0 ∨ s = 0
      · rw [detRun_sign_stop ans _ _ _ _ _ _ _ _ hz]; exact stop w raw st hv c _
      push Not at hz
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.1
      obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.2
      rw [detRun_sign,detSign]
      simp only [bind_assoc,pure_bind,Paid,sh_bind]
      unfold sh
      refine average _ fun x hx => ?_
      obtain ⟨hi',ha⟩ := find_inv (l3CarryOf w.vals w.sr) (rOfAnsM (pm m)) m M_FTS 0 c hi x hx
      have ih' := ih (signDone w raw st m x.1).1 n s _ x.2
        (inv_sign w raw hi' m x.1 ha) (hv.sign w raw m x.1)
      rw [signDone_checks] at ih'
      exact ih'

theorem additive_mean (adv : Adversary Sizes69) (Q : ℕ) :
    expectedValue (expWith ans Q adv) (fun x => result x.1 x.2.1 x.2.2.checks) ≤
      expectedValue (expWith ans Q adv) (fun x => spent x.2.2.checks) := by
  unfold expWith
  simp only [expectedValue_bind,expectedValue_pure]
  refine expectedValue_mono _ fun w => expectedValue_mono _ fun pm =>
    expectedValue_mono _ fun raw => ?_
  have h := run_paid ans w pm raw (withVerify adv w.pk) Q S2795.LIFETIME ⟨[],[],[]⟩ ∅
    ⟨fun _ h => (List.not_mem_nil h).elim,fun _ h => by simp at h,List.nodup_nil⟩ (valid_nil _)
  simp only [Paid,weight_nil,spent,List.map_nil,List.sum_nil,guessSumR1,add_zero] at h
  rw [add_comm 1] at h
  unfold gameWith
  simp only [simulateQ_map,StateT.run'_eq,StateT.run_map,expectedValue_map]
  exact ENNReal.le_of_add_le_add_right ENNReal.one_ne_top h

theorem recorded_le (w : Plant) (raw : CtrTab) (st : DetSt) (q : Query) (y : BitVec 256) :
    (st.record (wordsOf w.vals w.sr raw) q y).checks.length ≤ st.checks.length + 1 := by
  unfold DetSt.record
  split
  · exact Nat.le_succ _
  · split
    · exact Nat.le_succ _
    · exact le_rfl

/-- Only external hash requests can add one check. Even a failed
signature attempt consumes budget without enlarging this list. -/
theorem run_length (w : Plant) (pm : MsgTab) (raw : CtrTab) {α : Type}
    (p : OracleComp (World + SigningSpec Sizes69) α) :
    ∀ n s st c, sh (runWith ans w pm raw p n s st) c (fun x => x.1.2.checks.length) ≤
      ((st.checks.length + n : Nat) : ℝ≥0∞) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro n s st c
    rw [detRun_pure,sh_pure]; exact Nat.cast_le.mpr (Nat.le_add_right _ _)
  | query_bind q k ih =>
    intro n s st c
    rcases q with (a | q) | m
    · rw [detRun_coin,sh_bind,sh_coin]
      exact (expectedValue_mono _ fun y => ih y n s st c).trans (ev_fix _ _).le
    · cases n with
      | zero => rw [detRun_hash_zero,sh_pure]; exact le_rfl
      | succ n =>
        rw [detRun_hash,callWith]
        cases ans w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q with
        | some a =>
          rw [pure_bind]
          exact (ih a n s st c).trans (Nat.cast_le.mpr (Nat.le_succ _))
        | none =>
          simp only [bind_assoc,pure_bind,sh_bind,sh_hash]
          refine (expectedValue_mono _ ?_).trans (ev_fix _ _).le
          intro y
          refine (ih y.1 n s _ y.2).trans (Nat.cast_le.mpr ?_)
          have := recorded_le w raw st q y.1
          omega
    · by_cases hz : n = 0 ∨ s = 0
      · rw [detRun_sign_stop ans _ _ _ _ _ _ _ _ hz,sh_pure]
        exact Nat.cast_le.mpr (Nat.le_add_right _ _)
      push Not at hz
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.1
      obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.2
      rw [detRun_sign,detSign]
      simp only [bind_assoc,pure_bind,sh_bind]
      unfold sh
      refine (expectedValue_mono _ ?_).trans (ev_fix _ _).le
      intro x
      refine (ih _ n s _ x.2).trans (Nat.cast_le.mpr ?_)
      rw [signDone_checks]
      exact Nat.le_succ _

theorem exp_length (adv : Adversary Sizes69) (Q : ℕ) :
    expectedValue (expWith ans Q adv) (fun x => (x.2.2.checks.length : ℝ≥0∞)) ≤ Q := by
  unfold expWith
  simp only [expectedValue_bind,expectedValue_pure]
  refine (expectedValue_mono _ ?_).trans (ev_fix _ _).le
  intro w
  refine (expectedValue_mono _ ?_).trans (ev_fix _ _).le
  intro pm
  refine (expectedValue_mono _ ?_).trans (ev_fix _ _).le
  intro raw
  unfold gameWith
  simp only [simulateQ_map,StateT.run'_eq,StateT.run_map,expectedValue_map]
  have h := run_length ans w pm raw (withVerify adv w.pk) Q S2795.LIFETIME ⟨[],[],[]⟩ ∅
  rw [List.length_nil, Nat.zero_add] at h
  exact h

theorem spent_half_le (xs : List Check) :
    spent xs + (xs.map fun ch => J4.halfBadCharge ch.1).sum ≤
      (xs.map fun ch => cE + cE * surcharge ch.1).sum := by
  induction xs with
  | nil => simp [spent]
  | cons c xs ih =>
    simp only [spent,List.map_cons,List.sum_cons]
    rw [add_add_add_comm]
    exact add_le_add (add_le_add le_rfl (J4.halfBadCharge_le_surcharge c.1)) ih

/-- Combine the additive account with any posterior guess bound. Extra costs,
including global events, are paid once outside the per-record sum. -/
theorem strikes_le (adv : Adversary Sizes69) (Q : ℕ) (extra : ℝ≥0∞)
    (posterior : Pr[fun x => guessChecks x.1 x.2.2.checks ∧ ¬ billed x.1 x.2.1 x.2.2.checks | expWith ans Q adv] ≤
      expectedValue (expWith ans Q adv) (fun x => guessSumR1 x.1 x.2.2.checks) +
      expectedValue (expWith ans Q adv) (fun x =>
        (x.2.2.checks.map fun ch => J4.halfBadCharge ch.1).sum) + extra) :
    Pr[fun x => (Struck x.1 x.2.1 x.2.2 ∨ RootHit x.1 x.2.2.checks) ∨
      Red.SynHit x.1 x.2.2.checks | expWith ans Q adv] ≤
      expectedValue (expWith ans Q adv) (fun x =>
        (x.2.2.checks.map fun ch => cE + cE * surcharge ch.1).sum) + extra := by
  have h0 : Pr[fun x => (Struck x.1 x.2.1 x.2.2 ∨ RootHit x.1 x.2.2.checks) ∨
      Red.SynHit x.1 x.2.2.checks | expWith ans Q adv] ≤
      Pr[fun x => billed x.1 x.2.1 x.2.2.checks | expWith ans Q adv] +
      Pr[fun x => guessChecks x.1 x.2.2.checks ∧ ¬ billed x.1 x.2.1 x.2.2.checks | expWith ans Q adv] :=
    (probEvent_mono fun x _ h => by
      by_cases hb : billed x.1 x.2.1 x.2.2.checks
      · exact .inl hb
      exact .inr ⟨((extracted x.1 x.2.1 x.2.2).mp h).resolve_left hb,hb⟩).trans (probEvent_or_le _ _ _)
  refine h0.trans ((add_le_add le_rfl posterior).trans ?_)
  rw [← add_assoc]
  refine add_le_add ?_ le_rfl
  rw [probEvent_eq_ev_ind,← add_assoc,← expectedValue_add]
  refine (add_le_add (additive_mean ans adv Q) le_rfl).trans ?_
  rw [← expectedValue_add]
  exact expectedValue_mono _ fun x => spent_half_le x.2.2.checks

end
end ShrincsGolfCandidate.J8.Shared

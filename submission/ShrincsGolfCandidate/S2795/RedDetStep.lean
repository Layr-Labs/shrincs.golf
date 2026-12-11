import ShrincsGolfCandidate.S2795.RedDetRun

/-!
# Real game against detached game, for fixed secrets and hash (`RedDetStep.lean`)

`DetInv` links the detached state to the real hash and the real log. `call_step`, `sign_step`: one call and one signature. `interact_le`: a whole
forger. `verify_step`: the verifier at the end.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2795.Budgets (Sizes95 idealProgram)
open scoped ENNReal

attribute [local irreducible] signIdeal

/-- Detached state `st` against the real hash `h`, the hash `base` outside the planted places, and the real log. -/
structure DetInv (h base : Hash) (w : Plant) (raw : CtrTab) (log : Log) (st : DetSt) : Prop where
  sigs : ∀ x ∈ st.sigs, (AliveAt (wordsOf raw) x.2.2.pos ∧ decodeHMsgTarget (l3CarryOf w.vals) (h (wireHMsg x.2.1 x.1)) = some x.2.2) ∧
    log.Contains x.1 (sigOf w.vals (wordsOf raw) x.2.1 x.2.2)
  checks : ∀ ch ∈ st.checks, ch.2.2.2 = base ch.2.2.1 ∧ ch.2.2.2 = h ch.2.2.1 ∧ (∀ g ∈ ch.1, g ∈ st.sd) ∧ ch.2.1 = signedWords (wordsOf raw).words ch.1

/-- What the detached game knows about a call that was made. -/
def Known (h : Hash) (w : Plant) (raw : CtrTab) (st : DetSt) (q : Query) : Prop :=
  OpenCall w.vals (wordsOf raw) st.sd (st.sw raw) q ∨ (∃ r m, q = wireHMsg r m ∧ (r, m, h q) ∈ st.msgs) ∨ hMsgFrame q = none ∧ ∃ ch ∈ st.checks, ch.2.2.1 = q

/-- `st'` is `st` with more calls written down. -/
structure More (st st' : DetSt) : Prop where
  sigs : st'.sigs = st.sigs
  msgs : ∀ e ∈ st.msgs, e ∈ st'.msgs
  checks : ∀ ch ∈ st.checks, ch ∈ st'.checks

theorem More.refl (st : DetSt) : More st st := ⟨rfl, fun _ h => h, fun _ h => h⟩
theorem More.trans {a b c : DetSt} (h : More a b) (h' : More b c) : More a c :=
  ⟨h'.sigs.trans h.sigs, fun e he => h'.msgs e (h.msgs e he), fun e he => h'.checks e (h.checks e he)⟩
theorem CheckBad.more {w : Plant} {raw : CtrTab} {st st' : DetSt} (hc : ∀ ch ∈ st.checks, ch ∈ st'.checks) (h : CheckBad w raw st) : CheckBad w raw st' :=
  h.imp fun ch a => ⟨hc ch a.1, a.2⟩
theorem Known.more {h : Hash} {w : Plant} {raw : CtrTab} {st st' : DetSt} {q : Query} (hm : More st st') (a : Known h w raw st q) : Known h w raw st' q := by
  unfold Known DetSt.sw DetSt.sd at *
  rw [hm.sigs]
  exact a.imp id fun a => a.imp (fun ⟨r, m, e, a⟩ => ⟨r, m, e, hm.msgs _ a⟩) fun ⟨n, ch, a, b⟩ => ⟨n, ch, hm.checks ch a, b⟩

section
variable {w : Plant} {pa : PrfTab} {pm : MsgTab} {raw : CtrTab} (hpa : pa ∈ support (prfGiven w)) {base : Hash}
include hpa

/-- **One call.** -/
theorem call_step {log : Log} {st : DetSt} (hi : DetInv (planted w.key (w.tab pa pm raw) base) base w raw log st) (q : Query) :
    More st (callV w raw base st q).2 ∧ (CheckBad w raw (callV w raw base st q).2 ∨
      (callV w raw base st q).1 = planted w.key (w.tab pa pm raw) base q ∧
      DetInv (planted w.key (w.tab pa pm raw) base) base w raw log (callV w raw base st q).2 ∧
      Known (planted w.key (w.tab pa pm raw) base) w raw (callV w raw base st q).2 q) := by
  unfold callV
  rcases ho : openAns w.vals raw st.sd (st.sw raw) q with _ | a
  swap
  · obtain ⟨h1, h2⟩ := open_ans (pm := pm) hpa base _ _ ho
    refine ⟨.refl st, .inr ⟨h1.symm, hi, .inl (h2 fun f x hx => ?_)⟩⟩
    obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 (signedWords_some hx).1
    exact ⟨y, hy⟩
  dsimp only
  rcases hm : hMsgFrame q with _ | ⟨r, m⟩
  swap
  · have e : st.record raw q (base q) = { st with msgs := (r, m, base q) :: st.msgs } := by unfold DetSt.record; rw [hm]
    obtain rfl := wireHMsg_of_hMsgFrame hm
    rw [e]
    exact ⟨⟨rfl, fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩, .inr ⟨(planted_hMsg _ _ _ _ _).symm, ⟨hi.sigs, hi.checks⟩,
      .inr (.inl ⟨r, m, rfl, by rw [planted_hMsg]; exact List.mem_cons_self⟩)⟩⟩
  by_cases hc : ∃ ch ∈ st.checks, ch.2.2.1 = q
  · have e : st.record raw q (base q) = st := by unfold DetSt.record; rw [hm]; exact if_pos hc
    rw [e]
    refine ⟨.refl st, .inr ⟨?_, hi, .inr (.inr ⟨hm, hc⟩)⟩⟩
    obtain ⟨ch, h1, rfl⟩ := hc
    exact (hi.checks ch h1).1.symm.trans (hi.checks ch h1).2.1
  have e : st.record raw q (base q) = { st with checks := (st.sd, st.sw raw, q, base q) :: st.checks } := by unfold DetSt.record; rw [hm]; exact if_neg hc
  rw [e]
  refine ⟨⟨rfl, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩, ?_⟩
  rcases closed_ans (pm := pm) hpa base _ _ ho (wordsOf raw).words with h1 | h1
  · refine .inr ⟨h1.symm, ⟨hi.sigs, fun ch hch => ?_⟩, .inr (.inr ⟨hm, _, List.mem_cons_self, rfl⟩)⟩
    rcases List.mem_cons.1 hch with rfl | hch
    exacts [⟨rfl, h1.symm, fun _ h => h, rfl⟩, hi.checks ch hch]
  · exact .inl ⟨_, List.mem_cons_self, h1 _⟩

omit hpa in
theorem DetInv.log_mono {h : Hash} {log log' : Log} {st : DetSt} (hi : DetInv h base w raw log st) (hl : ∀ e ∈ log, e ∈ log') :
    DetInv h base w raw log' st := ⟨fun x hx => ⟨(hi.sigs x hx).1, (hi.sigs x hx).2.imp fun e a => ⟨hl e a.1, a.2⟩⟩, hi.checks⟩

/-- **One signature**: the detached signer sends what the real one sends. -/
theorem sign_step {log : Log} {st : DetSt} (hi : DetInv (planted w.key (w.tab pa pm raw) base) base w raw log st) (m : Message)
    (hs : (evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signIdeal w.key m)).isSome) :
    ∃ st', simulateQ (fixed base) (detSign w pm raw st m) = pure (evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signIdeal w.key m), st') ∧
      DetInv (planted w.key (w.tab pa pm raw) base) base w raw (log ++ [⟨m, evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signIdeal w.key m)⟩]) st' := by
  obtain ⟨sig, hsig⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨j, -, h2, ⟨g, x, hd, hx, e⟩, hbad⟩ := (eval_signIdeal (siteAgrees_tab hpa base) w.key m (starts_tab hpa base)).ofSome sig hsig
  have hsalt : saltOf (planted w.key (w.tab pa pm raw) base) w.key m = rOfAns (pm m) := saltOf_planted _ _ _ m
  rw [hsalt] at hd hbad e
  have hD : ∀ k, trialDigest (planted w.key (w.tab pa pm raw) base) w.vals (rOfAns (pm m)) m k =
      decodeHMsgTarget (l3CarryOf w.vals) (base (wireHMsg (rAt (rOfAns (pm m)) k) m)) := fun k => by unfold trialDigest; rw [planted_hMsg]
  rw [routeWords_iff, leafWord_tab hpa base] at hx
  have ha : AliveAt (wordsOf raw) g.pos := fun l => by rw [hx l]; rfl
  have hsg : sig = sigOf w.vals (wordsOf raw) (rAt (rOfAns (pm m)) j) g := by
    rw [e]; unfold sigOf; congr 2; funext l; rw [hx l]; rfl
  have hf := sim_find_first base ((hD j).symm.trans hd) ha M_FTS 0 (Nat.zero_le _) h2 fun k _ hk g' hg' ha' => by
    have hn := hbad k (Nat.zero_le _) hk g' ((hD k).trans hg')
    have : routeWords (planted w.key (w.tab pa pm raw) base) w.vals g'.pos = some fun l => (wordsOf raw (wotsLeafAt l g'.pos)).get (ha' l) := by
      rw [routeWords_iff, leafWord_tab hpa base]; exact fun l => (Option.some_get _).symm
    rw [hn] at this; cases this
  rw [hsig]
  refine ⟨st.addSig (m, rAt (rOfAns (pm m)) j, g), ?_, ?_⟩
  · unfold detSign
    rw [simulateQ_bind, hf, pure_bind, simulateQ_pure, hsg]; rfl
  have hi' := hi.log_mono (log' := log ++ [⟨m, some sig⟩]) fun e he => List.mem_append_left _ he
  unfold DetSt.addSig
  split_ifs with hmem
  · exact hi'
  refine ⟨fun x hx => ?_, fun ch hch => ?_⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · refine ⟨⟨ha, ?_⟩, ⟨m, some sig⟩, List.mem_append_right _ (List.mem_singleton.2 rfl), rfl, congrArg some hsg⟩
      exact hd
    · exact hi'.sigs x hx
  · obtain ⟨c1, c2, c3, c4⟩ := hi.checks ch hch
    exact ⟨c1, c2, fun g hg => List.mem_cons_of_mem _ (c3 g hg), c4⟩

omit hpa in
theorem calls_sign_pos (h : Hash) (sk : SecretKey) (m : Message) : 1 ≤ calls h (signIdeal sk m) := by
  have hs : signIdeal sk m = htTreeM (skSeedOf sk) (3 : Fin 4).val (⟨0, by decide⟩ : TreeN (3 : Fin 4).val).val none [] >>= fun t =>
    hQuery (wirePrfMsg (skPrfOf sk) m) >>= fun a => signLoopM (skSeedOf sk) m t.1 (rOfAns a) M_FTS 0 0 [] [] := by unfold signIdeal; rfl
  rw [hs, calls_bind, calls_bind, calls_hQuery]; omega

omit hpa in
/-- After a bad check the detached game is won. -/
theorem bad_one {α : Type} {kD : DetOut α → ProbComp DetSt} {E : DetSt → Prop} (hbad : ∀ o st, CheckBad w raw st → Pr[E | kD (o, st)] = 1)
    (p : OracleComp (World + SigningSpec Sizes95) α) (rem srem : Nat) {st : DetSt} (hb : CheckBad w raw st) :
    Pr[E | simulateQ (fixed base) (detRun w pm raw p rem srem st) >>= kD] = 1 := by
  rw [probEvent_eq_one_iff]
  refine ⟨by simp, fun y hy => ?_⟩
  rw [mem_support_bind_iff] at hy
  obtain ⟨⟨o, st'⟩, hx, hy⟩ := hy
  exact (probEvent_eq_one_iff.1 (hbad o st' (hb.more (det_stays w pm raw base p rem srem st _ hx)))).2 y hy

/-- **A whole forger.** `K` is the rest of the real game, `kD` the rest of the detached game, `E` the detached win. -/
theorem interact_le {α : Type} {Q : Nat} {K : (α × Log) × Nat → ProbComp Bool} {kD : DetOut α → ProbComp DetSt} {E : DetSt → Prop}
    (hall : ∀ m, (evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signIdeal w.key m)).isSome)
    (hK : ∀ x, Q < x.2 ∨ LIFETIME < x.1.2.length → Pr[= true | K x] = 0) (hbad : ∀ o st, CheckBad w raw st → Pr[E | kD (o, st)] = 1)
    (hend : ∀ a log u rem srem st, DetInv (planted w.key (w.tab pa pm raw) base) base w raw log st → Q ≤ u + rem →
      Pr[= true | K ((a, log), u)] ≤ Pr[E | kD (some (a, rem, srem), st)]) (p : OracleComp (World + SigningSpec Sizes95) α) :
    ∀ log u rem srem st, DetInv (planted w.key (w.tab pa pm raw) base) base w raw log st → Q ≤ u + rem → LIFETIME ≤ log.length + srem →
      Pr[= true | realK (planted w.key (w.tab pa pm raw) base) w.key K p log u] ≤ Pr[E | simulateQ (fixed base) (detRun w pm raw p rem srem st) >>= kD] := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro log u rem srem st hi hu hs
    rw [realK_pure, detRun_pure, simulateQ_pure, pure_bind]
    exact hend a log u rem srem st hi hu
  | query_bind q k ih =>
    intro log u rem srem st hi hu hs
    rcases q with (c | q) | m
    · rw [realK_coin, detRun_coin, sim_coin, bind_assoc, probOutput_bind_eq_tsum, probEvent_bind_eq_tsum]
      exact ENNReal.tsum_le_tsum fun x => mul_le_mul' le_rfl (ih x log u rem srem st hi hu hs)
    · rw [realK_hash]
      rcases rem with _ | rem
      · rw [realK_zero _ _ _ _ _ hK (.inl (by omega))]; exact bot_le
      rw [detRun_hash, simulateQ_bind, sim_call, pure_bind]
      obtain ⟨-, hb | ⟨h1, h2, -⟩⟩ := call_step hpa hi q
      · rw [bad_one hbad _ _ _ hb]; exact probOutput_le_one
      · rw [h1]; exact ih _ log (u + 1) rem srem _ h2 (by omega) hs
    · rw [realK_sign]
      have hc := calls_sign_pos (planted w.key (w.tab pa pm raw) base) w.key m
      by_cases h0 : rem = 0 ∨ srem = 0
      · rw [realK_zero _ _ _ _ _ hK]
        · exact bot_le
        · rw [List.length_append, List.length_singleton]; omega
      obtain ⟨rem, rfl⟩ : ∃ n, rem = n + 1 := ⟨rem - 1, by omega⟩
      obtain ⟨srem, rfl⟩ : ∃ n, srem = n + 1 := ⟨srem - 1, by omega⟩
      obtain ⟨st', e, hi'⟩ := sign_step hpa hi m (hall m)
      rw [detRun_sign, simulateQ_bind, e, pure_bind]
      refine ih _ _ _ rem srem st' hi' (by omega) ?_
      rw [List.length_append, List.length_singleton]; omega

omit hpa in
theorem callV_more (st : DetSt) (q : Query) : More st (callV w raw base st q).2 := by
  unfold callV
  rcases openAns w.vals raw st.sd (st.sw raw) q with _ | a
  swap
  · exact .refl st
  refine ⟨?_, fun e he => ?_, record_checks raw st q _⟩ <;> dsimp only <;> unfold DetSt.record <;> rcases hMsgFrame q with _ | ⟨r, m⟩ <;> dsimp only
  · split_ifs <;> rfl
  · split_ifs <;> exact he
  · exact List.mem_cons_of_mem _ he

omit hpa in
theorem forger_hash {α : Type} (q : Query) (k : BitVec 256 → OracleComp HashSpec α) (rem srem : Nat) (st : DetSt) :
    simulateQ (fixed base) (detRun w pm raw (asForger ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= k) >>= fun _ => pure ()) (rem + 1) srem st) =
      simulateQ (fixed base) (detRun w pm raw (asForger (k (callV w raw base st q).1) >>= fun _ => pure ()) rem srem (callV w raw base st q).2) := by
  change simulateQ (fixed base) (detCall w raw st q >>= fun p => detRun w pm raw (asForger (k p.1) >>= fun _ => pure ()) rem srem p.2) = _
  rw [simulateQ_bind, sim_call, pure_bind]

omit hpa in
/-- A hash program has no coins: one result, with more calls written down. -/
theorem forger_more {α : Type} (V : OracleComp HashSpec α) : ∀ (rem srem : Nat) (st : DetSt), ∃ o st',
    simulateQ (fixed base) (detRun w pm raw (asForger V >>= fun _ => pure ()) rem srem st) = pure (o, st') ∧ More st st' := by
  induction V using OracleComp.inductionOn with
  | pure a => exact fun rem srem st => ⟨_, st, simulateQ_pure _ _, .refl st⟩
  | query_bind q k ih =>
    intro rem srem st
    rcases rem with _ | rem
    · exact ⟨none, st, simulateQ_pure _ _, .refl st⟩
    · rw [forger_hash]
      obtain ⟨o, st', e, hm⟩ := ih (callV w raw base st q).1 rem srem (callV w raw base st q).2
      exact ⟨o, st', e, (callV_more st q).trans hm⟩

/-- **The verifier**, within its budget. -/
theorem verify_step {α : Type} (V : OracleComp HashSpec α) : ∀ {log : Log} {st : DetSt} {rem : Nat} (srem : Nat),
    DetInv (planted w.key (w.tab pa pm raw) base) base w raw log st → calls (planted w.key (w.tab pa pm raw) base) V ≤ rem →
    ∃ o st', simulateQ (fixed base) (detRun w pm raw (asForger V >>= fun _ => pure ()) rem srem st) = pure (o, st') ∧ More st st' ∧
      (CheckBad w raw st' ∨ DetInv (planted w.key (w.tab pa pm raw) base) base w raw log st' ∧
        ∀ q ∈ asked (planted w.key (w.tab pa pm raw) base) V, Known (planted w.key (w.tab pa pm raw) base) w raw st' q) := by
  induction V using OracleComp.inductionOn with
  | pure a =>
    intro log st rem srem hi _
    exact ⟨_, st, simulateQ_pure _ _, .refl st, .inr ⟨hi, fun q hq => (nomatch hq)⟩⟩
  | query_bind q k ih =>
    intro log st rem srem hi hc
    change 1 + calls _ (k (planted w.key (w.tab pa pm raw) base q)) ≤ rem at hc
    obtain ⟨rem, rfl⟩ : ∃ n, rem = n + 1 := ⟨rem - 1, by omega⟩
    rw [forger_hash]
    obtain ⟨hm, hb | ⟨h1, h2, h3⟩⟩ := call_step hpa hi q
    · obtain ⟨o, st', e', hm'⟩ := forger_more (w := w) (pm := pm) (raw := raw) (base := base) (k (callV w raw base st q).1) rem srem (callV w raw base st q).2
      exact ⟨o, st', e', hm.trans hm', .inl (hb.more hm'.checks)⟩
    · rw [h1]
      obtain ⟨o, st', e', hm', hr⟩ := ih (planted w.key (w.tab pa pm raw) base q) (rem := rem) srem h2 (by omega)
      refine ⟨o, st', e', hm.trans hm', hr.imp id fun hr => ⟨hr.1, fun q' hq' => ?_⟩⟩
      rcases List.mem_cons.1 (show q' ∈ q :: asked _ (k (planted w.key (w.tab pa pm raw) base q)) from hq') with rfl | hq'
      exacts [h3.more hm', hr.2 q' hq']
end

end ShrincsGolfCandidate.S2795.Red

import ShrincsGolfCandidate.Match.SaltCore
import ShrincsGolfCandidate.Match.RedBillDet7
import ShrincsGolfCandidate.Match.RedPkJRun
import ShrincsGolfCandidate.S2795.RedDetRun

/-!
# Real game against detached game, for fixed secrets and hash (`PkJStep.lean`)

`S2795/RedDetRun.lean` and `RedDetStep.lean` at 2,769.
-/

namespace ShrincsGolfCandidate.S2769.Red.PkJ

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769.SaltCore
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red ShrincsGolfCandidate.S2769.Red.PkG
open ShrincsGolfCandidate.S2795.Wire (wireHMsg wireHMsg_inj)
open ShrincsGolfCandidate.S2795.Red (sim_hash sim_coin asked)
open ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM)
open scoped ENNReal

section
variable (w : Plant) (pm : MsgTab) (raw : CtrTab) (base : Hash)

/-- Answer and state after one call. -/
noncomputable def callV (st : DetSt) (q : Query) : BitVec 256 × DetSt :=
  match openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q with
  | some a => (a, st)
  | none => (base q, st.record (wordsOf w.sr raw) q (base q))

theorem sim_call (st : DetSt) (q : Query) : simulateQ (fixed base) (detCall w raw st q) = pure (callV w raw base st q) := by
  unfold detCall callV
  rcases openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q with _ | a
  · exact (sim_hash base q _).trans (simulateQ_pure _ _)
  · exact simulateQ_pure _ _

theorem sim_find (t3 : Nat → Nat) (W : CWords) (r0 : MRVal) (m : Message) : ∀ fuel i, ∃ o, simulateQ (fixed base) (findM t3 W r0 m fuel i) = pure o
  | 0, _ => ⟨none, simulateQ_pure _ _⟩
  | fuel + 1, i => by
    unfold findM
    rw [sim_hash]
    rcases decodeHMsgTarget t3 (base (wireHMsg (widen (rAtM r0 i)) m)) with _ | g
    · exact sim_find t3 W r0 m fuel (i + 1)
    · dsimp only
      split_ifs
      · exact ⟨_, simulateQ_pure _ _⟩
      · exact sim_find t3 W r0 m fuel (i + 1)

/-- The search returns the first good trial. -/
theorem sim_find_first {t3 : Nat → Nat} {W : CWords} {r0 : MRVal} {m : Message} {g : GoodDigest} {j : Nat}
    (hg : decodeHMsgTarget t3 (base (wireHMsg (widen (rAtM r0 j)) m)) = some g) (ha : AliveAt W g.pos) : ∀ fuel i, i ≤ j → j < i + fuel →
    (∀ k, i ≤ k → k < j → ∀ g, decodeHMsgTarget t3 (base (wireHMsg (widen (rAtM r0 k)) m)) = some g → ¬ AliveAt W g.pos) →
    simulateQ (fixed base) (findM t3 W r0 m fuel i) = pure (some (rAtM r0 j, g))
  | 0, i, h1, h2, _ => by omega
  | fuel + 1, i, h1, h2, h3 => by
    unfold findM
    rw [sim_hash]
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · rw [hg]; dsimp only; rw [if_pos ha]; exact simulateQ_pure _ _
    · have ih := sim_find_first hg ha fuel (i + 1) h1 (by omega) fun k a b => h3 k (by omega) b
      rcases hd : decodeHMsgTarget t3 (base (wireHMsg (widen (rAtM r0 i)) m)) with _ | g'
      · exact ih
      · dsimp only; rw [if_neg (h3 i le_rfl h1 g' hd)]; exact ih

theorem sim_sign (st : DetSt) (m : Message) : ∃ o, simulateQ (fixed base) (detSign w pm raw st m) = pure (signDone w raw st m o) := by
  obtain ⟨o, e⟩ := sim_find base (l3CarryOf w.sr) (wordsOf w.sr raw) (rOfAnsM (pm m)) m M_FTS 0
  refine ⟨o, ?_⟩
  unfold detSign
  rw [simulateQ_bind, e, pure_bind, simulateQ_pure]

/-! ### A bad check stays -/

theorem record_checks (W : CWords) (st : DetSt) (q : Query) (y : BitVec 256) : ∀ ch ∈ st.checks, ch ∈ (st.record W q y).checks := by
  intro ch hc
  unfold DetSt.record
  rcases hMsgFrameM q with _ | ⟨r, m⟩
  · dsimp only; split_ifs
    exacts [hc, List.mem_cons_of_mem _ hc]
  · exact hc

theorem callV_checks (st : DetSt) (q : Query) : ∀ ch ∈ st.checks, ch ∈ (callV w raw base st q).2.checks := by
  intro ch hc
  unfold callV
  rcases openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q with _ | a
  exacts [record_checks _ st q _ ch hc, hc]

theorem signDone_checks (st : DetSt) (m : Message) (o : Option (MRVal × GoodDigest)) : (signDone w raw st m o).2.checks = st.checks := by
  rcases o with _ | ⟨r, g⟩
  exacts [rfl, addSig_checks st _]

theorem det_stays {α : Type} (p : OracleComp (World + SigningSpec Sizes69) α) : ∀ rem srem st, ∀ x ∈ support (simulateQ (fixed base) (detRun w pm raw p rem srem st)),
    ∀ ch ∈ st.checks, ch ∈ x.2.checks := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro rem srem st x hx ch hc
    rw [detRun_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx
    rw [hx]; exact hc
  | query_bind q k ih =>
    intro rem srem st x hx ch hc
    rcases q with (c | q) | m
    · rw [detRun_coin, sim_coin, mem_support_bind_iff] at hx
      obtain ⟨y, -, hx⟩ := hx
      exact ih y _ _ _ x hx ch hc
    · rcases rem with _ | rem
      · rw [detRun_hash_zero, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx
        rw [hx]; exact hc
      · rw [detRun_hash, simulateQ_bind, sim_call, pure_bind] at hx
        exact ih _ _ _ _ x hx ch (callV_checks w raw base st q ch hc)
    · by_cases h0 : rem = 0 ∨ srem = 0
      · rw [detRun_sign_stop _ _ _ _ _ _ _ _ h0, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx
        rw [hx]; exact hc
      · obtain ⟨rem, rfl⟩ : ∃ n, rem = n + 1 := ⟨rem - 1, by omega⟩
        obtain ⟨srem, rfl⟩ : ∃ n, srem = n + 1 := ⟨srem - 1, by omega⟩
        obtain ⟨o, e⟩ := sim_sign w pm raw base st m
        rw [detRun_sign, simulateQ_bind, e, pure_bind] at hx
        exact ih _ _ _ _ x hx ch (by rw [signDone_checks]; exact hc)

theorem detRun_bind {α β : Type} (p : OracleComp (World + SigningSpec Sizes69) α) (f : α → OracleComp (World + SigningSpec Sizes69) β) : ∀ rem srem st,
    detRun w pm raw (p >>= f) rem srem st = detRun w pm raw p rem srem st >>= fun o => match o with
      | (none, st) => pure (none, st)
      | (some (a, rem, srem), st) => detRun w pm raw (f a) rem srem st := by
  induction p using OracleComp.inductionOn with
  | pure a => intro rem srem st; rw [pure_bind, detRun_pure, pure_bind]
  | query_bind q k ih =>
    intro rem srem st
    rw [bind_assoc]
    rcases q with (c | q) | m
    · rw [detRun_coin, detRun_coin, bind_assoc]; exact bind_congr fun x => ih x _ _ _
    · rcases rem with _ | rem
      · rw [detRun_hash_zero, detRun_hash_zero, pure_bind]
      · rw [detRun_hash, detRun_hash, bind_assoc]; exact bind_congr fun x => ih x.1 _ _ _
    · by_cases h0 : rem = 0 ∨ srem = 0
      · rw [detRun_sign_stop _ _ _ _ _ _ _ _ h0, detRun_sign_stop _ _ _ _ _ _ _ _ h0, pure_bind]
      · obtain ⟨rem, rfl⟩ : ∃ n, rem = n + 1 := ⟨rem - 1, by omega⟩
        obtain ⟨srem, rfl⟩ : ∃ n, srem = n + 1 := ⟨srem - 1, by omega⟩
        rw [detRun_sign, detRun_sign, bind_assoc]; exact bind_congr fun x => ih x.1 _ _ _
end

/-! ### Real steps under a fixed hash -/

abbrev Log : Type := SigningLog Sizes69
noncomputable abbrev handlers (sk : SecretKey) := QueryImpl.ofLift World (WriterT Log (OracleComp World)) + signingOracle (sizes := Sizes69) idealProgram sk

/-- The real run of `p` after the requests `log` and `u` calls, and then `K`. -/
noncomputable def realK (h : Hash) (sk : SecretKey) {α : Type} (K : (α × Log) × Nat → ProbComp Bool) (p : OracleComp (World + SigningSpec Sizes69) α)
    (log : Log) (u : Nat) : ProbComp Bool := runFixed h (simulateQ (handlers sk) p).run u >>= fun r => K ((r.1.1, log ++ r.1.2), r.2)

section
variable (h : Hash) (sk : SecretKey) {α : Type} (K : (α × Log) × Nat → ProbComp Bool) (log : Log) (u : Nat)

theorem realK_pure (a : α) : realK h sk K (pure a) log u = K ((a, log), u) := by
  unfold realK
  rw [simulateQ_pure, WriterT.run_pure, runFixed_pure, pure_bind]
  change K ((a, log ++ []), u) = _
  rw [List.append_nil]

theorem realK_step (q : (World + SigningSpec Sizes69).Domain) (k : (World + SigningSpec Sizes69).Range q → OracleComp (World + SigningSpec Sizes69) α) :
    realK h sk K ((liftM ((World + SigningSpec Sizes69).query q) : OracleComp (World + SigningSpec Sizes69) _) >>= k) log u =
      runFixed h (handlers sk q).run u >>= fun r => realK h sk K (k r.1.1) (log ++ r.1.2) r.2 := by
  unfold realK
  rw [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind, runFixed_bind, bind_assoc]
  refine bind_congr fun r => ?_
  obtain ⟨⟨a, l⟩, n⟩ := r
  change runFixed h ((fun x : α × Log => (x.1, l ++ x.2)) <$> (simulateQ (handlers sk) (k a)).run) n >>= _ = _
  rw [map_eq_bind_pure_comp, runFixed_bind, bind_assoc]
  refine bind_congr fun s => ?_
  refine (pure_bind _ _).trans ?_
  change K ((s.1.1, log ++ (l ++ s.1.2)), s.2) = K ((s.1.1, log ++ l ++ s.1.2), s.2)
  rw [List.append_assoc]

theorem realK_world (q : World.Domain) (k : World.Range q → OracleComp (World + SigningSpec Sizes69) α) :
    realK h sk K ((liftM ((World + SigningSpec Sizes69).query (.inl q)) : OracleComp (World + SigningSpec Sizes69) _) >>= k) log u =
      fixed h q >>= fun x => realK h sk K (k x) log (u + hashCost q) := by
  rw [realK_step]
  change runFixed h ((liftM (World.query q) : OracleComp World _) >>= fun x => pure (x, ([] : Log))) u >>= _ = _
  rw [runFixed_query, bind_assoc]
  refine bind_congr fun x => (pure_bind _ _).trans ?_
  change realK h sk K (k x) (log ++ []) _ = _
  rw [List.append_nil]

theorem realK_coin (c : unifSpec.Domain) (k : unifSpec.Range c → OracleComp (World + SigningSpec Sizes69) α) :
    realK h sk K ((liftM ((World + SigningSpec Sizes69).query (.inl (.inl c))) : OracleComp (World + SigningSpec Sizes69) _) >>= k) log u =
      (query (spec := unifSpec) c : ProbComp _) >>= fun x => realK h sk K (k x) log u := by
  exact realK_world h sk K log u (.inl c) k

theorem realK_hash (q : Query) (k : BitVec 256 → OracleComp (World + SigningSpec Sizes69) α) :
    realK h sk K ((liftM ((World + SigningSpec Sizes69).query (.inl (.inr q))) : OracleComp (World + SigningSpec Sizes69) _) >>= k) log u =
      realK h sk K (k (h q)) log (u + 1) := by
  exact (realK_world h sk K log u (.inr q) k).trans (pure_bind _ _)

theorem realK_sign (m : Message) (k : Option Sig → OracleComp (World + SigningSpec Sizes69) α) :
    realK h sk K ((liftM ((World + SigningSpec Sizes69).query (.inr m)) : OracleComp (World + SigningSpec Sizes69) _) >>= k) log u =
      realK h sk K (k (evalWithAnswerFn h (signIdeal sk m))) (log ++ [⟨m, evalWithAnswerFn h (signIdeal sk m)⟩]) (u + calls h (signIdeal sk m)) := by
  rw [realK_step]
  change runFixed h (signingOracle (sizes := Sizes69) idealProgram sk m).run u >>= _ = _
  rw [signingOracle_run, runFixed_bind, bind_assoc]
  change runFixed h (liftM (signIdeal sk m)) u >>= _ = _
  rw [runFixed_liftM]
  generalize evalWithAnswerFn h (signIdeal sk m) = a
  generalize u + calls h (signIdeal sk m) = n
  exact (pure_bind _ _).trans (pure_bind _ _)

theorem realK_zero {Q : Nat} (hK : ∀ x, Q < x.2 ∨ LIFETIME < x.1.2.length → Pr[= true | K x] = 0) (hu : Q < u ∨ LIFETIME < log.length)
    (p : OracleComp (World + SigningSpec Sizes69) α) : Pr[= true | realK h sk K p log u] = 0 := by
  unfold realK
  rw [probOutput_bind_eq_tsum]
  refine ENNReal.tsum_eq_zero.2 fun r => ?_
  by_cases hr : r ∈ support (runFixed h (simulateQ (handlers sk) p).run u)
  · rw [hK ((r.1.1, log ++ r.1.2), r.2) (hu.imp (fun a => lt_of_lt_of_le a (runFixed_mono_cost h _ u (r := r) hr)) fun a => by
      change LIFETIME < (log ++ r.1.2).length
      rw [List.length_append]; omega), mul_zero]
  · rw [probOutput_eq_zero_of_not_mem_support hr, zero_mul]
end

attribute [local irreducible] signIdeal

/-- Detached state `st` against the real hash `h`, the hash `base` outside the planted places, and the real log. -/
structure DetInv (h base : Hash) (w : Plant) (raw : CtrTab) (log : Log) (st : DetSt) : Prop where
  sigs : ∀ x ∈ st.sigs, (AliveAt (wordsOf w.sr raw) x.2.2.pos ∧ decodeHMsgTarget (l3CarryOf w.sr) (h (wireHMsg (widen x.2.1) x.1)) = some x.2.2) ∧
    log.Contains x.1 (sigOf w (wordsOf w.sr raw) x.2.1 x.2.2)
  checks : ∀ ch ∈ st.checks, ch.2.2.2 = base ch.2.2.1 ∧ ch.2.2.2 = h ch.2.2.1 ∧ (∀ g ∈ ch.1, g ∈ st.sd) ∧ ch.2.1 = signedWords (wordsOf w.sr raw).words ch.1

/-- What the detached game knows about a call that was made. -/
def Known (h : Hash) (w : Plant) (raw : CtrTab) (st : DetSt) (q : Query) : Prop :=
  (openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q).isSome ∨ (∃ r m, q = wireHMsg (widen r) m ∧ (r, m, h q) ∈ st.msgs) ∨ hMsgFrameM q = none ∧ ∃ ch ∈ st.checks, ch.2.2.1 = q

/-- On the wrong pair both known calls are checks, with answers fixed by the invariant. -/
theorem DetInv.synHit {h base : Hash} {w : Plant} {raw : CtrTab} {log : Log} {st : DetSt}
    (hi : DetInv h base w raw log st) (s a b : Site) (hs : s.sources = some (a, b))
    (tp : Node × Node) (hne : [tp.1, tp.2] ≠ (parents s).map (labelNode w.vals))
    (hk : ∀ q ∈ mergeQueries s tp, Known h w raw st q)
    (he : mergeEval h s tp = labelNode w.vals (.inr s)) : SynHit w st.checks := by
  refine struck_syn w st.checks h s a b hs tp (syn_checked w raw st h s a b hs tp hne ?_) he
  intro q hq
  rcases hk q hq with ho | ⟨r, m, eq, _⟩ | ⟨_, ch, hm, eq⟩
  · exact .inl ho
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hq
    exact (UBind.not_hMsg (q := siteQuery u [tp.1, tp.2]) (by rw [UBind.tag_site]; decide)
      (by rw [eq, hMsgFrameM_wireHMsg]; rfl)).elim
  · exact .inr ⟨ch, hm, eq, by rw [(hi.checks ch hm).2.1, eq]⟩

theorem DetInv.consistent {h base : Hash} {w : Plant} {raw : CtrTab} {log : Log} {st : DetSt} (hi : DetInv h base w raw log st) :
    SignedConsistent st.sd (st.sw (wordsOf w.sr raw)) := consistent_signed fun g hg => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg
  exact (hi.sigs x hx).1.1

/-- `st'` is `st` with more calls written down. -/
structure More (st st' : DetSt) : Prop where
  sigs : st'.sigs = st.sigs
  msgs : ∀ e ∈ st.msgs, e ∈ st'.msgs
  checks : ∀ ch ∈ st.checks, ch ∈ st'.checks

theorem More.refl (st : DetSt) : More st st := ⟨rfl, fun _ h => h, fun _ h => h⟩
theorem More.trans {a b c : DetSt} (h : More a b) (h' : More b c) : More a c :=
  ⟨h'.sigs.trans h.sigs, fun e he => h'.msgs e (h.msgs e he), fun e he => h'.checks e (h.checks e he)⟩
theorem _root_.ShrincsGolfCandidate.S2769.Red.Struck.more {w : Plant} {raw : CtrTab} {st st' : DetSt} (hc : ∀ ch ∈ st.checks, ch ∈ st'.checks) (h : Struck w raw st) : Struck w raw st' :=
  h.imp (fun ⟨ch, a, b⟩ => ⟨ch, hc ch a, b⟩) (RepHit.mono hc)
theorem Known.more {h : Hash} {w : Plant} {raw : CtrTab} {st st' : DetSt} {q : Query} (hm : More st st') (a : Known h w raw st q) : Known h w raw st' q := by
  unfold Known DetSt.sw DetSt.sd at *
  rw [hm.sigs]
  exact a.imp id fun a => a.imp (fun ⟨r, m, e, a⟩ => ⟨r, m, e, hm.msgs _ a⟩) fun ⟨n, ch, a, b⟩ => ⟨n, ch, hm.checks ch a, b⟩

section
variable {w : Plant} {pa : PrfTab} {pm : MsgTab} {raw : CtrTab} (hpa : pa ∈ support (prfGiven w)) {base : Hash}
include hpa

/-- **One call.** -/
theorem call_step {log : Log} {st : DetSt} (hi : DetInv (planted w.key (w.tab pa pm raw) base) base w raw log st) (q : Query) :
    More st (callV w raw base st q).2 ∧ (Struck w raw (callV w raw base st q).2 ∨
      (callV w raw base st q).1 = planted w.key (w.tab pa pm raw) base q ∧
      DetInv (planted w.key (w.tab pa pm raw) base) base w raw log (callV w raw base st q).2 ∧
      Known (planted w.key (w.tab pa pm raw) base) w raw (callV w raw base st q).2 q) := by
  unfold callV
  rcases ho : openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q with _ | a
  swap
  · exact ⟨.refl st, .inr ⟨(PkG.open_ans hpa pm raw base ho).symm, hi, .inl (by change (openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q).isSome; rw [ho]; rfl)⟩⟩
  dsimp only
  rcases hm : hMsgFrameM q with _ | ⟨r, m⟩
  swap
  · have e : st.record (wordsOf w.sr raw) q (base q) = { st with msgs := (r, m, base q) :: st.msgs } := by unfold DetSt.record; rw [hm]
    obtain rfl := wireHMsg_of_hMsgFrameM hm
    rw [e]
    exact ⟨⟨rfl, fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩, .inr ⟨(planted_hMsg _ _ _ _ _).symm, ⟨hi.sigs, hi.checks⟩,
      .inr (.inl ⟨r, m, rfl, by rw [planted_hMsg]; exact List.mem_cons_self⟩)⟩⟩
  by_cases hc : ∃ ch ∈ st.checks, ch.2.2.1 = q
  · have e : st.record (wordsOf w.sr raw) q (base q) = st := by unfold DetSt.record; rw [hm]; exact if_pos hc
    rw [e]
    refine ⟨.refl st, .inr ⟨?_, hi, .inr (.inr ⟨hm, hc⟩)⟩⟩
    obtain ⟨ch, h1, rfl⟩ := hc
    exact (hi.checks ch h1).1.symm.trans (hi.checks ch h1).2.1
  have e : st.record (wordsOf w.sr raw) q (base q) = { st with checks := (st.sd, st.sw (wordsOf w.sr raw), q, base q) :: st.checks } := by unfold DetSt.record; rw [hm]; exact if_neg hc
  rw [e]
  refine ⟨⟨rfl, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩, ?_⟩
  rcases PkG.closed_ans hpa pm raw base hi.consistent ho (wordsOf w.sr raw).words with h1 | h1
  · refine .inr ⟨h1.symm, ⟨hi.sigs, fun ch hch => ?_⟩, .inr (.inr ⟨hm, _, List.mem_cons_self, rfl⟩)⟩
    rcases List.mem_cons.1 hch with rfl | hch
    exacts [⟨rfl, h1.symm, fun _ h => h, rfl⟩, hi.checks ch hch]
  · exact .inl (.inl ⟨_, List.mem_cons_self, h1 _⟩)

omit hpa in
theorem DetInv.log_mono {h : Hash} {log log' : Log} {st : DetSt} (hi : DetInv h base w raw log st) (hl : ∀ e ∈ log, e ∈ log') :
    DetInv h base w raw log' st := ⟨fun x hx => ⟨(hi.sigs x hx).1, (hi.sigs x hx).2.imp fun e a => ⟨hl e a.1, a.2⟩⟩, hi.checks⟩

/-- **One signature**: the detached signer sends what the real one sends. -/
theorem sign_step (hT : TreesOk w.sr) {log : Log} {st : DetSt} (hi : DetInv (planted w.key (w.tab pa pm raw) base) base w raw log st) (m : Message)
    (hs : (evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signIdeal w.key m)).isSome) :
    ∃ st', simulateQ (fixed base) (detSign w pm raw st m) = pure (evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signIdeal w.key m), st') ∧
      DetInv (planted w.key (w.tab pa pm raw) base) base w raw (log ++ [⟨m, evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signIdeal w.key m)⟩]) st' := by
  obtain ⟨sig, hsig⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨j, g, h2, hd, ha, hsg, hbad⟩ := eval_sign_planted hpa pm raw base hT hsig
  have hf := sim_find_first base hd ha M_FTS 0 (Nat.zero_le _) (by omega) fun k _ hk g' hg' => hbad k hk g' hg'
  rw [hsig]
  refine ⟨st.addSig (m, rAtM (rOfAnsM (pm m)) j, g), ?_, ?_⟩
  · unfold detSign
    rw [simulateQ_bind, hf, pure_bind, simulateQ_pure, hsg]; rfl
  have hi' := hi.log_mono (log' := log ++ [⟨m, some sig⟩]) fun e he => List.mem_append_left _ he
  unfold DetSt.addSig
  split_ifs with hmem
  · exact hi'
  refine ⟨fun x hx => ?_, fun ch hch => ?_⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · refine ⟨⟨ha, ?_⟩, ⟨m, some sig⟩, List.mem_append_right _ (List.mem_singleton.2 rfl), rfl, congrArg some hsg⟩
      dsimp only
      rw [planted_hMsg]; exact hd
    · exact hi'.sigs x hx
  · obtain ⟨c1, c2, c3, c4⟩ := hi.checks ch hch
    exact ⟨c1, c2, fun g hg => List.mem_cons_of_mem _ (c3 g hg), c4⟩

omit hpa in
/-- Signing starts with the PRF calls of the top tree. -/
theorem calls_sign_pos (h : Hash) (sk : SecretKey) (m : Message) : 1 ≤ calls h (signIdeal sk m) := by
  have hg : nGrps 3 = 34 + 1 := by decide
  have hs : ∃ q, ∃ k : BitVec 256 → OracleComp HashSpec (Option Sig), signIdeal sk m = hQuery q >>= k := by
    unfold signIdeal signWithFuel Sparse.treeM Sparse.leavesM
    rw [hg]
    unfold seqM coefsM
    rw [show grpCalls 3 0 = 12 + 1 from by decide]
    unfold seqM
    simp only [bind_assoc]
    exact ⟨_, _, rfl⟩
  obtain ⟨q, k, e⟩ := hs
  rw [e, calls_bind, calls_hQuery]; omega

omit hpa in
/-- After a bad check the detached game is won. -/
theorem bad_one {α : Type} {kD : DetOut α → ProbComp DetSt} {E : DetSt → Prop} (hbad : ∀ o st, Struck w raw st → Pr[E | kD (o, st)] = 1)
    (p : OracleComp (World + SigningSpec Sizes69) α) (rem srem : Nat) {st : DetSt} (hb : Struck w raw st) :
    Pr[E | simulateQ (fixed base) (detRun w pm raw p rem srem st) >>= kD] = 1 := by
  rw [probEvent_eq_one_iff]
  refine ⟨by simp, fun y hy => ?_⟩
  rw [mem_support_bind_iff] at hy
  obtain ⟨⟨o, st'⟩, hx, hy⟩ := hy
  exact (probEvent_eq_one_iff.1 (hbad o st' (hb.more (det_stays w pm raw base p rem srem st _ hx)))).2 y hy

/-- **A whole forger.** `K` is the rest of the real game, `kD` the rest of the detached game, `E` the detached win. -/
theorem interact_le {α : Type} {Q : Nat} {K : (α × Log) × Nat → ProbComp Bool} {kD : DetOut α → ProbComp DetSt} {E : DetSt → Prop}
    (hT : TreesOk w.sr) (hall : ∀ m, (evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signIdeal w.key m)).isSome)
    (hK : ∀ x, Q < x.2 ∨ LIFETIME < x.1.2.length → Pr[= true | K x] = 0) (hbad : ∀ o st, Struck w raw st → Pr[E | kD (o, st)] = 1)
    (hend : ∀ a log u rem srem st, DetInv (planted w.key (w.tab pa pm raw) base) base w raw log st → Q ≤ u + rem →
      Pr[= true | K ((a, log), u)] ≤ Pr[E | kD (some (a, rem, srem), st)]) (p : OracleComp (World + SigningSpec Sizes69) α) :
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
      obtain ⟨st', e, hi'⟩ := sign_step hpa hT hi m (hall m)
      rw [detRun_sign, simulateQ_bind, e, pure_bind]
      refine ih _ _ _ rem srem st' hi' (by omega) ?_
      rw [List.length_append, List.length_singleton]; omega

omit hpa in
theorem callV_more (st : DetSt) (q : Query) : More st (callV w raw base st q).2 := by
  unfold callV
  rcases openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q with _ | a
  swap
  · exact .refl st
  refine ⟨?_, fun e he => ?_, record_checks _ st q _⟩ <;> dsimp only <;> unfold DetSt.record <;> rcases hMsgFrameM q with _ | ⟨r, m⟩ <;> dsimp only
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
      (Struck w raw st' ∨ DetInv (planted w.key (w.tab pa pm raw) base) base w raw log st' ∧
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

end ShrincsGolfCandidate.S2769.Red.PkJ

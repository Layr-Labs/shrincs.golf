import ShrincsGolfCandidate.S2795.RedDetCall

/-!
# The real run is dominated by the detached run (`RedDetRun.lean`)

Everything here is for one fixed hash function `base` outside the planted places; only the forger's coins are random. Real game and detached
game agree step by step until a check is bad (`interact_le`); a bad check stays (`det_stays`).
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2795.Budgets (Sizes95 idealProgram)
open scoped ENNReal

/-! ### Detached steps under a fixed hash -/

section
variable (w : Plant) (pm : MsgTab) (raw : CtrTab) (base : Hash)

theorem sim_hash {β : Type} (q : Query) (k : BitVec 256 → OracleComp World β) :
    simulateQ (fixed base) ((liftM (World.query (.inr q)) : OracleComp World (BitVec 256)) >>= k) = simulateQ (fixed base) (k (base q)) := by
  rw [simulateQ_bind, simulateQ_spec_query]; exact pure_bind _ _

theorem sim_coin {β : Type} (c : unifSpec.Domain) (k : unifSpec.Range c → OracleComp World β) :
    simulateQ (fixed base) ((liftM (World.query (.inl c)) : OracleComp World _) >>= k) =
      (query (spec := unifSpec) c : ProbComp _) >>= fun x => simulateQ (fixed base) (k x) := by
  rw [simulateQ_bind, simulateQ_spec_query]; rfl

/-- Answer and state after one call. -/
noncomputable def callV (st : DetSt) (q : Query) : BitVec 256 × DetSt :=
  match openAns w.vals raw st.sd (st.sw raw) q with
  | some a => (a, st)
  | none => (base q, st.record raw q (base q))

theorem sim_call (st : DetSt) (q : Query) : simulateQ (fixed base) (detCall w raw st q) = pure (callV w raw base st q) := by
  unfold detCall callV
  rcases openAns w.vals raw st.sd (st.sw raw) q with _ | a
  · exact (sim_hash base q _).trans (simulateQ_pure _ _)
  · exact simulateQ_pure _ _

theorem sim_find (t3 : Nat → Nat) (W : CWords) (r0 : RVal) (m : Message) : ∀ fuel i, ∃ o, simulateQ (fixed base) (findM t3 W r0 m fuel i) = pure o
  | 0, _ => ⟨none, simulateQ_pure _ _⟩
  | fuel + 1, i => by
    unfold findM
    rw [sim_hash]
    rcases decodeHMsgTarget t3 (base (wireHMsg (rAt r0 i) m)) with _ | g
    · exact sim_find t3 W r0 m fuel (i + 1)
    · dsimp only
      split_ifs
      · exact ⟨_, simulateQ_pure _ _⟩
      · exact sim_find t3 W r0 m fuel (i + 1)

/-- The search returns the first good trial. -/
theorem sim_find_first {t3 : Nat → Nat} {W : CWords} {r0 : RVal} {m : Message} {g : GoodDigest} {j : Nat}
    (hg : decodeHMsgTarget t3 (base (wireHMsg (rAt r0 j) m)) = some g) (ha : AliveAt W g.pos) : ∀ fuel i, i ≤ j → j < i + fuel →
    (∀ k, i ≤ k → k < j → ∀ g, decodeHMsgTarget t3 (base (wireHMsg (rAt r0 k) m)) = some g → ¬ AliveAt W g.pos) →
    simulateQ (fixed base) (findM t3 W r0 m fuel i) = pure (some (rAt r0 j, g))
  | 0, i, h1, h2, _ => by omega
  | fuel + 1, i, h1, h2, h3 => by
    unfold findM
    rw [sim_hash]
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · rw [hg]; dsimp only; rw [if_pos ha]; exact simulateQ_pure _ _
    · have ih := sim_find_first hg ha fuel (i + 1) h1 (by omega) fun k a b => h3 k (by omega) b
      rcases hd : decodeHMsgTarget t3 (base (wireHMsg (rAt r0 i) m)) with _ | g'
      · exact ih
      · dsimp only; rw [if_neg (h3 i le_rfl h1 g' hd)]; exact ih

theorem sim_sign (st : DetSt) (m : Message) : ∃ o, simulateQ (fixed base) (detSign w pm raw st m) = pure (signDone w raw st m o) := by
  obtain ⟨o, e⟩ := sim_find base (l3CarryOf w.vals) (wordsOf raw) (rOfAns (pm m)) m M_FTS 0
  refine ⟨o, ?_⟩
  unfold detSign
  rw [simulateQ_bind, e, pure_bind, simulateQ_pure]

/-! ### A bad check stays -/

theorem record_checks (st : DetSt) (q : Query) (y : BitVec 256) : ∀ ch ∈ st.checks, ch ∈ (st.record raw q y).checks := by
  intro ch hc
  unfold DetSt.record
  rcases hMsgFrame q with _ | ⟨r, m⟩
  · dsimp only; split_ifs
    exacts [hc, List.mem_cons_of_mem _ hc]
  · exact hc

theorem callV_checks (st : DetSt) (q : Query) : ∀ ch ∈ st.checks, ch ∈ (callV w raw base st q).2.checks := by
  intro ch hc
  unfold callV
  rcases openAns w.vals raw st.sd (st.sw raw) q with _ | a
  exacts [record_checks raw st q _ ch hc, hc]

theorem addSig_checks (st : DetSt) (x : Signed) : (st.addSig x).checks = st.checks := by unfold DetSt.addSig; split_ifs <;> rfl
theorem signDone_checks (st : DetSt) (m : Message) (o : Option (RVal × GoodDigest)) : (signDone w raw st m o).2.checks = st.checks := by
  rcases o with _ | ⟨r, g⟩
  exacts [rfl, addSig_checks st _]

theorem det_stays {α : Type} (p : OracleComp (World + SigningSpec Sizes95) α) : ∀ rem srem st, ∀ x ∈ support (simulateQ (fixed base) (detRun w pm raw p rem srem st)),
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

theorem detRun_bind {α β : Type} (p : OracleComp (World + SigningSpec Sizes95) α) (f : α → OracleComp (World + SigningSpec Sizes95) β) : ∀ rem srem st,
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

abbrev Log : Type := SigningLog Sizes95
noncomputable abbrev handlers (sk : SecretKey) := QueryImpl.ofLift World (WriterT Log (OracleComp World)) + signingOracle (sizes := Sizes95) idealProgram sk

/-- The real run of `p` after the requests `log` and `u` calls, and then `K`. -/
noncomputable def realK (h : Hash) (sk : SecretKey) {α : Type} (K : (α × Log) × Nat → ProbComp Bool) (p : OracleComp (World + SigningSpec Sizes95) α)
    (log : Log) (u : Nat) : ProbComp Bool := runFixed h (simulateQ (handlers sk) p).run u >>= fun r => K ((r.1.1, log ++ r.1.2), r.2)

section
variable (h : Hash) (sk : SecretKey) {α : Type} (K : (α × Log) × Nat → ProbComp Bool) (log : Log) (u : Nat)

theorem realK_pure (a : α) : realK h sk K (pure a) log u = K ((a, log), u) := by
  unfold realK
  rw [simulateQ_pure, WriterT.run_pure, runFixed_pure, pure_bind]
  change K ((a, log ++ []), u) = _
  rw [List.append_nil]

theorem realK_step (q : (World + SigningSpec Sizes95).Domain) (k : (World + SigningSpec Sizes95).Range q → OracleComp (World + SigningSpec Sizes95) α) :
    realK h sk K ((liftM ((World + SigningSpec Sizes95).query q) : OracleComp (World + SigningSpec Sizes95) _) >>= k) log u =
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

theorem realK_world (q : World.Domain) (k : World.Range q → OracleComp (World + SigningSpec Sizes95) α) :
    realK h sk K ((liftM ((World + SigningSpec Sizes95).query (.inl q)) : OracleComp (World + SigningSpec Sizes95) _) >>= k) log u =
      fixed h q >>= fun x => realK h sk K (k x) log (u + hashCost q) := by
  rw [realK_step]
  change runFixed h ((liftM (World.query q) : OracleComp World _) >>= fun x => pure (x, ([] : Log))) u >>= _ = _
  rw [runFixed_query, bind_assoc]
  refine bind_congr fun x => (pure_bind _ _).trans ?_
  change realK h sk K (k x) (log ++ []) _ = _
  rw [List.append_nil]

theorem realK_coin (c : unifSpec.Domain) (k : unifSpec.Range c → OracleComp (World + SigningSpec Sizes95) α) :
    realK h sk K ((liftM ((World + SigningSpec Sizes95).query (.inl (.inl c))) : OracleComp (World + SigningSpec Sizes95) _) >>= k) log u =
      (query (spec := unifSpec) c : ProbComp _) >>= fun x => realK h sk K (k x) log u := by
  exact realK_world h sk K log u (.inl c) k

theorem realK_hash (q : Query) (k : BitVec 256 → OracleComp (World + SigningSpec Sizes95) α) :
    realK h sk K ((liftM ((World + SigningSpec Sizes95).query (.inl (.inr q))) : OracleComp (World + SigningSpec Sizes95) _) >>= k) log u =
      realK h sk K (k (h q)) log (u + 1) := by
  exact (realK_world h sk K log u (.inr q) k).trans (pure_bind _ _)

theorem realK_sign (m : Message) (k : Option Sig → OracleComp (World + SigningSpec Sizes95) α) :
    realK h sk K ((liftM ((World + SigningSpec Sizes95).query (.inr m)) : OracleComp (World + SigningSpec Sizes95) _) >>= k) log u =
      realK h sk K (k (evalWithAnswerFn h (signIdeal sk m))) (log ++ [⟨m, evalWithAnswerFn h (signIdeal sk m)⟩]) (u + calls h (signIdeal sk m)) := by
  rw [realK_step]
  change runFixed h (signingOracle (sizes := Sizes95) idealProgram sk m).run u >>= _ = _
  rw [signingOracle_run, runFixed_bind, bind_assoc]
  change runFixed h (liftM (signIdeal sk m)) u >>= _ = _
  rw [runFixed_liftM]
  generalize evalWithAnswerFn h (signIdeal sk m) = a
  generalize u + calls h (signIdeal sk m) = n
  exact (pure_bind _ _).trans (pure_bind _ _)

theorem realK_zero {Q : Nat} (hK : ∀ x, Q < x.2 ∨ LIFETIME < x.1.2.length → Pr[= true | K x] = 0) (hu : Q < u ∨ LIFETIME < log.length)
    (p : OracleComp (World + SigningSpec Sizes95) α) : Pr[= true | realK h sk K p log u] = 0 := by
  unfold realK
  rw [probOutput_bind_eq_tsum]
  refine ENNReal.tsum_eq_zero.2 fun r => ?_
  by_cases hr : r ∈ support (runFixed h (simulateQ (handlers sk) p).run u)
  · rw [hK ((r.1.1, log ++ r.1.2), r.2) (hu.imp (fun a => lt_of_lt_of_le a (runFixed_mono_cost h _ u (r := r) hr)) fun a => by
      change LIFETIME < (log ++ r.1.2).length
      rw [List.length_append]; omega), mul_zero]
  · rw [probOutput_eq_zero_of_not_mem_support hr, zero_mul]
end

end ShrincsGolfCandidate.S2795.Red

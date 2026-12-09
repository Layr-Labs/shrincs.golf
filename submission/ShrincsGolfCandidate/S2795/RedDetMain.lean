import ShrincsGolfCandidate.S2795.RedDetStep
import ShrincsGolfCandidate.S2795.RedDetWin

/-!
# Lemma 10: from the real game to the detached game (`RedDetMain.lean`)

`game_le`: for fixed secrets and a fixed hash outside the planted places, and if the signer signs every message, the real forger wins at most as
often as the detached one. `real_le_det`: the average. Losses: the factor `BIAS`, and the chance `ε` that one random oracle leaves some message
without a signature (lemma 9, `SignerCap`).
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2795.Budgets (Sizes95 idealProgram signsAll eval_signsAll extend tableDraw)
open scoped ENNReal

attribute [local irreducible] signIdeal keygenIdeal verifyIdeal

/-! ### Fixed secrets, fixed hash -/

/-- The real game after the forger. -/
def gameEnd (pk : PublicKey) (x : Option (Forgery Sizes95) × Log) : OracleComp World Bool :=
  match x.1 with
  | none => pure false
  | some f => liftM (checkForgery (sizes := Sizes95) idealProgram pk x.2 f) >>= fun b => pure (decide x.2.WithinLifetime && b)

def within (Q : Nat) (r : Bool × Nat) : ProbComp Bool := pure (decide (r.1 = true ∧ r.2 ≤ Q))

theorem within_prob (Q : Nat) (m : ProbComp (Bool × Nat)) : Pr[= true | m >>= within Q] = Pr[fun r => r.1 = true ∧ r.2 ≤ Q | m] := by
  rw [probOutput_bind_eq_tsum, probEvent_eq_tsum_ite]
  refine tsum_congr fun x => ?_
  by_cases hx : x.1 = true ∧ x.2 ≤ Q <;> simp [within, hx]

/-- What the real game does after the forger, in closed form. -/
theorem end_eq (h : Hash) (pk : PublicKey) (Q : Nat) (f : Forgery Sizes95) (log : Log) (u : Nat) :
    runFixed h (gameEnd pk (some f, log)) u >>= within Q = pure (decide ((log.length ≤ LIFETIME ∧ evalWithAnswerFn h (verifyIdeal pk f.message f.signature) = true ∧
      ¬ log.Contains f.message f.signature) ∧ u + calls h (verifyIdeal pk f.message f.signature) ≤ Q)) := by
  have e1 : evalWithAnswerFn h (checkForgery (sizes := Sizes95) idealProgram pk log f) =
      (evalWithAnswerFn h (verifyIdeal pk f.message f.signature) && decide (¬ log.Contains f.message f.signature)) := by
    change evalWithAnswerFn h (((fun ok => if ok then some () else none) <$> verifyIdeal pk f.message f.signature : OracleComp HashSpec (Option Unit)) >>=
      fun o : Option Unit => pure (o.isSome && decide (¬ log.Contains f.message f.signature))) = _
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_map, evalWithAnswerFn_pure]
    cases evalWithAnswerFn h (verifyIdeal pk f.message f.signature) <;> rfl
  have e2 : calls h (checkForgery (sizes := Sizes95) idealProgram pk log f) = calls h (verifyIdeal pk f.message f.signature) := by
    change calls h (((fun ok => if ok then some () else none) <$> verifyIdeal pk f.message f.signature : OracleComp HashSpec (Option Unit)) >>=
      fun o : Option Unit => pure (o.isSome && decide (¬ log.Contains f.message f.signature))) = _
    rw [calls_bind, calls_map]; rfl
  unfold gameEnd
  dsimp only
  rw [runFixed_bind, runFixed_liftM, e1, e2]
  generalize evalWithAnswerFn h (verifyIdeal pk f.message f.signature) = b
  generalize u + calls h (verifyIdeal pk f.message f.signature) = n
  refine (congrArg (· >>= within Q) (pure_bind _ _)).trans ((pure_bind _ _).trans ?_)
  unfold within
  congr 1
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rfl

section
variable {w : Plant} {pa : PrfTab} {pm : MsgTab} {raw : CtrTab} (hpa : pa ∈ support (prfGiven w)) {base : Hash}
include hpa

/-- The detached game after the forger. -/
noncomputable def detEnd (w : Plant) (pm : MsgTab) (raw : CtrTab) (base : Hash) (pk : PublicKey) : DetOut (Option (Forgery Sizes95)) → ProbComp DetSt
  | (none, st) => pure st
  | (some (f, rem, srem), st) => Prod.snd <$> simulateQ (fixed base) (detRun w pm raw (verifyAfter pk f) rem srem st)

omit hpa in
theorem detGame_eq (Q : Nat) (adv : Adversary Sizes95) : simulateQ (fixed base) (detGame w pm raw Q adv) =
    simulateQ (fixed base) (detRun w pm raw (adv (pkRootOf (w.av topRootSite))) Q LIFETIME ⟨[], [], []⟩) >>= detEnd w pm raw base (pkRootOf (w.av topRootSite)) := by
  unfold detGame withVerify
  rw [detRun_bind, simulateQ_map, simulateQ_bind, map_bind]
  refine bind_congr fun o => ?_
  rcases o with ⟨_ | ⟨f, rem, srem⟩, st⟩
  · change Prod.snd <$> simulateQ (fixed base) (pure _) = _
    rw [simulateQ_pure, map_pure]; rfl
  · rfl

omit hpa in
theorem detEnd_bad (pk : PublicKey) (o : Option (Option (Forgery Sizes95) × Nat × Nat)) (st : DetSt) (hb : CheckBad w raw st) :
    Pr[DetWin w raw | detEnd w pm raw base pk (o, st)] = 1 := by
  rw [probEvent_eq_one_iff]
  refine ⟨by simp, fun y hy => .inl (.inl ?_)⟩
  rcases o with _ | ⟨f, rem, srem⟩
  · change y ∈ support (pure st) at hy
    rw [support_pure, Set.mem_singleton_iff] at hy; rw [hy]; exact hb
  · change y ∈ support (Prod.snd <$> _) at hy
    rw [support_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hb.more (det_stays w pm raw base _ _ _ _ x hx)

/-- **The verifier accepts something new**: then the detached game is won. -/
theorem end_le (Q : Nat) (a : Option (Forgery Sizes95)) (log : Log) (u rem srem : Nat) (st : DetSt)
    (hi : DetInv (planted w.key (w.tab pa pm raw) base) base w raw log st) (hu : Q ≤ u + rem) :
    Pr[= true | runFixed (planted w.key (w.tab pa pm raw) base) (gameEnd (pkRootOf (w.av topRootSite)) (a, log)) u >>= within Q] ≤
      Pr[DetWin w raw | detEnd w pm raw base (pkRootOf (w.av topRootSite)) (some (a, rem, srem), st)] := by
  rcases a with _ | f
  · change Pr[= true | pure (false, u) >>= within Q] ≤ _
    simp [within]
  rw [end_eq]
  by_cases hw : (log.length ≤ LIFETIME ∧ evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (verifyIdeal (pkRootOf (w.av topRootSite)) f.message f.signature) = true ∧
      ¬ log.Contains f.message f.signature) ∧ u + calls (planted w.key (w.tab pa pm raw) base) (verifyIdeal (pkRootOf (w.av topRootSite)) f.message f.signature) ≤ Q
  swap
  · rw [decide_eq_false hw]; simp
  obtain ⟨⟨-, hver, hnew⟩, hc⟩ := hw
  refine probOutput_le_one.trans (le_of_eq (Eq.symm ?_))
  obtain ⟨o, st', e, hm, hr⟩ := verify_step (α := Bool) hpa (verifyIdeal (pkRootOf (w.av topRootSite)) f.message f.signature) srem hi (rem := rem) (by omega)
  have e2 : detEnd w pm raw base (pkRootOf (w.av topRootSite)) (some (some f, rem, srem), st) = pure st' := by
    change Prod.snd <$> simulateQ (fixed base) (detRun w pm raw (asForger _ >>= fun _ => pure ()) rem srem st) = _
    rw [e, map_pure]
  have hwin : DetWin w raw st' := by
    rcases hr with hb | ⟨hi', hk⟩
    · exact .inl (.inl hb)
    have hW := leafWord_tab (pm := pm) (raw := raw) hpa base
    have x := extractFact (planted w.key (w.tab pa pm raw) base) w st'.sigs st'.checks f.message f.signature
    dsimp only at x
    rw [hW] at x
    rcases x (fun x hx => (hi'.sigs x hx).1) (fun ch hch => (hi'.checks ch hch).2) hver
      (fun x hx e => hnew (by rw [← (Prod.mk.inj e).1, ← (Prod.mk.inj e).2]; exact (hi'.sigs x hx).2))
      (fun q hq => (hk q hq).imp id fun a => a.imp (fun ⟨r, m, e, _⟩ => by rw [e]; exact queryTag_wireHMsg _ _) fun a => a.2) with h1 | h1 | ⟨r, g, hq, hd, hcov, hal, hn⟩
    · exact .inl (.inl h1)
    · exact .inl (.inr h1)
    · refine .inr ⟨(r, f.message, planted w.key (w.tab pa pm raw) base (wireHMsg r f.message)), ?_, g, hd, hal, hcov, hn⟩
      rcases hk _ hq with a | ⟨r', m', e, a⟩ | ⟨a, -⟩
      · exfalso
        generalize hz : wireHMsg r f.message = z at a
        have ht := (congrArg queryTag hz).symm.trans (queryTag_wireHMsg _ _)
        cases a with
        | site s _ => rw [canonicalQuery, queryTag_siteQuery] at ht; exact absurd ht (by decide)
        | rep s i _ _ => rw [queryTag_siteRepQuery] at ht; exact absurd ht (by decide)
        | wots f c x _ _ _ => rw [tag_wots] at ht; exact absurd ht (by decide)
      · obtain ⟨rfl, rfl⟩ := wireHMsg_inj e; exact a
      · rw [hMsgFrame_wireHMsg] at a; cases a
  rw [e2]; simp [hwin]

/-- **Fixed secrets, fixed hash.** -/
theorem game_le (Q : Nat) (adv : Adversary Sizes95) (hall : ∀ m, (evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signIdeal w.key m)).isSome) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | simulateQ (fixed (planted w.key (w.tab pa pm raw) base)) (count (gameSk (sizes := Sizes95) idealProgram adv w.key) 0)] ≤
      Pr[DetWin w raw | simulateQ (fixed base) (detGame w pm raw Q adv)] := by
  have hpk : evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (idealProgram .keygen w.key) = some (pkRootOf (w.av topRootSite)) := by
    change evalWithAnswerFn _ (some <$> keygenIdeal w.key) = _
    rw [evalWithAnswerFn_map, eval_keygen_planted]; rfl
  have e : runFixed (planted w.key (w.tab pa pm raw) base) (gameSk (sizes := Sizes95) idealProgram adv w.key) 0 >>= within Q =
      realK (planted w.key (w.tab pa pm raw) base) w.key (fun x => runFixed (planted w.key (w.tab pa pm raw) base) (gameEnd (pkRootOf (w.av topRootSite)) x.1) x.2 >>= within Q)
        (adv (pkRootOf (w.av topRootSite))) [] (0 + calls (planted w.key (w.tab pa pm raw) base) (idealProgram .keygen w.key)) := by
    unfold gameSk realK
    rw [runFixed_bind, runFixed_liftM, hpk, pure_bind]
    dsimp only
    rw [runFixed_bind, bind_assoc]
    refine bind_congr fun r => ?_
    obtain ⟨⟨_ | f, log⟩, n⟩ := r <;> rfl
  rw [← within_prob]
  change Pr[= true | runFixed _ _ 0 >>= within Q] ≤ _
  rw [e, detGame_eq]
  refine interact_le hpa hall (fun x hx => ?_) (detEnd_bad _) (fun a log u rem srem st hi hu => end_le hpa Q a log u rem srem st hi hu) _ _ _ _ _ _
    ⟨fun x hx => (nomatch hx), fun x hx => (nomatch hx)⟩ (by omega) (by simp)
  obtain ⟨⟨_ | f, log⟩, u⟩ := x
  · change Pr[= true | pure (false, u) >>= within Q] = 0
    simp [within]
  · rw [end_eq, decide_eq_false]
    · simp
    · dsimp only at hx; omega
end

/-! ### The average -/

theorem exists_cover {ι : Type} [Finite ι] (f : ι → Finset Query) : ∃ D, ∀ i, f i ⊆ D := by
  classical
  have := Fintype.ofFinite ι
  exact ⟨Finset.univ.biUnion f, fun i => Finset.subset_biUnion_of_mem f (Finset.mem_univ i)⟩

/-- The real game, and then: does every message get a signature? -/
noncomputable def gameAll (adv : Adversary Sizes95) (sk : SecretKey) : OracleComp World ((Bool × Nat) × Bool) :=
  count (gameSk (sizes := Sizes95) idealProgram adv sk) 0 >>= fun r => liftM (signsAll sk) >>= fun b => pure (r, b)

theorem sim_liftM {α : Type} (h : Hash) (p : OracleComp HashSpec α) : simulateQ (fixed h) (liftM p : OracleComp World α) = pure (evalWithAnswerFn h p) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    rw [liftM_bind]
    exact (sim_hash h q _).trans (ih (h q))

theorem sim_gameAll (h : Hash) (adv : Adversary Sizes95) (sk : SecretKey) : simulateQ (fixed h) (gameAll adv sk) =
    (fun r => (r, evalWithAnswerFn h (signsAll sk))) <$> simulateQ (fixed h) (count (gameSk (sizes := Sizes95) idealProgram adv sk) 0) := by
  unfold gameAll
  rw [simulateQ_bind, map_eq_bind_pure_comp]
  refine bind_congr fun r => ?_
  rw [simulateQ_bind, sim_liftM, pure_bind, simulateQ_pure]; rfl

/-- Lemma 9 inside the game. -/
theorem cap_in_game {ε : ℝ≥0∞} (hε : SignerCap ε) (adv : Adversary Sizes95) :
    Pr[fun x => x.2 = false | (simulateQ shared (liftM ($ᵗ SecretKey : ProbComp SecretKey) >>= gameAll adv)).run' ∅] ≤ ε := by
  classical
  have : Finite SecretKey := finite_bitVec256
  obtain ⟨D1, h1⟩ := exists_cover fun sk => footprint (gameAll adv sk)
  obtain ⟨D2, h2⟩ := exists_cover fun sk => Budgets.footprint (signsAll sk)
  rw [← probEvent_evalSPMF, shared_eager _ (D1 ∪ D2) (footprint_lift_subset _ _ fun sk => (h1 sk).trans Finset.subset_union_left), probEvent_evalSPMF]
  simp only [simulateQ_fixed_lift, probEvent_bind_eq_expectedValue]
  rw [Gen.ev_swap]
  refine le_trans (expectedValue_mono _ (h := fun _ => ε) fun sk => ?_) (le_of_eq (expectedValue_const (probFailure_uniformSample _) _))
  refine le_trans (le_of_eq ?_) (hε sk)
  rw [← probEvent_eq_eq_probOutput, Budgets.probEvent_eager (signsAll sk) _ (D1 ∪ D2) ((h2 sk).trans Finset.subset_union_right), probEvent_eq_tsum_ite, expectedValue_def]
  refine tsum_congr fun g => ?_
  rw [sim_gameAll, probEvent_map]
  by_cases hb : evalWithAnswerFn (extend (D1 ∪ D2) ∅ g) (signsAll sk) = false
  · rw [if_pos hb]
    refine Eq.trans (congrArg _ (probEvent_eq_one_iff.2 ⟨by simp, fun _ _ => hb⟩)) (mul_one _)
  · rw [if_neg hb]
    exact Eq.trans (congrArg _ (probEvent_eq_zero_iff.2 fun _ _ => hb)) (mul_zero _)

/-- The detached game never uses the secret key. -/
theorem detGame_key (w : Plant) (k : SecretKey) (pm : MsgTab) (raw : CtrTab) (Q : Nat) (adv : Adversary Sizes95) :
    detGame { w with key := k } pm raw Q adv = detGame w pm raw Q adv := rfl

/-- **Lemma 10.** -/
theorem real_le_det {ε : ℝ≥0∞} (hε : SignerCap ε) : RealLeDet ε := by
  classical
  intro adv Q
  have : Finite SecretKey := finite_bitVec256
  obtain ⟨D1, h1⟩ := exists_cover fun sk => footprint (gameAll adv sk)
  obtain ⟨D2, h2⟩ := exists_cover fun x : Plant × MsgTab × CtrTab => footprint (detGame x.1 x.2.1 x.2.2 Q adv)
  have e : experiment (sizes := Sizes95) idealProgram adv =
      (simulateQ shared (liftM ($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => count (gameSk (sizes := Sizes95) idealProgram adv sk) 0)).run' ∅ := by
    rw [← count_lift]; exact (shared_count_eq_counted (game (sizes := Sizes95) idealProgram adv) ∅).symm
  have s1 : Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment (sizes := Sizes95) idealProgram adv] ≤
      Pr[fun x => x.1.1 = true ∧ x.1.2 ≤ Q | (simulateQ shared (liftM ($ᵗ SecretKey : ProbComp SecretKey) >>= gameAll adv)).run' ∅] := by
    rw [e]
    refine shared_event_le _ _ _ _ fun h => ?_
    simp only [simulateQ_fixed_lift, probEvent_bind_eq_expectedValue]
    refine expectedValue_mono _ fun sk => le_of_eq ?_
    rw [sim_gameAll, probEvent_map]; rfl
  have s2 := (probEvent_mono fun x _ hx => (by
      rcases hb : x.2 with _ | _
      exacts [.inr rfl, .inl ⟨hx, rfl⟩] : ((x.1.1 = true ∧ x.1.2 ≤ Q) ∧ x.2 = true) ∨ x.2 = false)).trans
    (probEvent_or_le ((simulateQ shared (liftM ($ᵗ SecretKey : ProbComp SecretKey) >>= gameAll adv)).run' ∅) (fun x => (x.1.1 = true ∧ x.1.2 ≤ Q) ∧ x.2 = true) fun x => x.2 = false)
  refine (s1.trans s2).trans (add_le_add ?_ (cap_in_game hε adv))
  refine (real_le_planted (gameAll adv) (D1 ∪ D2) (fun sk => (h1 sk).trans Finset.subset_union_left) _).trans (mul_le_mul' le_rfl ?_)
  have hd : ∀ w pm raw, Pr[DetWin w raw | (simulateQ shared (detGame w pm raw Q adv)).run' ∅] =
      expectedValue (tableDraw (D1 ∪ D2)) fun g => Pr[DetWin w raw | simulateQ (fixed (extend (D1 ∪ D2) ∅ g)) (detGame w pm raw Q adv)] := fun w pm raw => by
    rw [← probEvent_evalSPMF, shared_eager _ (D1 ∪ D2) ((h2 (w, pm, raw)).trans Finset.subset_union_right), probEvent_evalSPMF, probEvent_bind_eq_expectedValue]
  have hx : Pr[fun x => DetWin x.1 x.2.1 x.2.2 | detExp Q adv] = expectedValue ($ᵗ Plant) fun w => expectedValue ($ᵗ MsgTab) fun pm =>
      expectedValue ($ᵗ CtrTab) fun raw => Pr[DetWin w raw | (simulateQ shared (detGame w pm raw Q adv)).run' ∅] := by
    unfold detExp
    simp only [probEvent_bind_eq_expectedValue]
    congr 1; funext w; congr 1; funext pm; congr 1; funext raw
    rw [probEvent_eq_tsum_ite, expectedValue_def]
    refine tsum_congr fun st => ?_
    by_cases hs : DetWin w raw st <;> simp [hs]
  rw [hx]
  simp only [probEvent_bind_eq_expectedValue]
  refine expectedValue_mono _ fun w => ?_
  refine le_trans (expectedValue_mono_of_support fun pa hpa => ?_) (le_of_eq (expectedValue_const (mx := prfGiven w) (Gen.probFailure_unif _ _) _))
  refine expectedValue_mono _ fun pm => expectedValue_mono _ fun raw => ?_
  rw [hd]
  refine expectedValue_mono _ fun g => ?_
  rw [sim_gameAll, probEvent_map]
  by_cases hb : evalWithAnswerFn (planted w.key (w.tab pa pm raw) (extend (D1 ∪ D2) ∅ g)) (signsAll w.key) = true
  · refine le_trans (probEvent_mono fun r _ hr => hr.1) (game_le hpa Q adv ((eval_signsAll _ _).1 hb))
  · refine le_trans (le_of_eq (probEvent_eq_zero_iff.2 fun r _ hr => hb hr.2)) bot_le

end ShrincsGolfCandidate.S2795.Red

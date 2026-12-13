import ShrincsGolfCandidate.Match.SaltCore
import ShrincsGolfCandidate.Match.RedBillDet7
import ShrincsGolfCandidate.Match.RedPkJStep
import ShrincsGolfCandidate.S2795.RedDetMain

/-!
# From the real game to the detached game (`PkJMain.lean`)

G1 (`real_le_det`) of `BillDet.lean`: `S2795/RedDetMain.lean` at 2,769. `RealLePlanted` is P4 for any game, as `S2795.Red.real_le_planted`: the game
here also asks whether every message gets a signature, so `experiment_le_planted` is not enough.
-/

namespace ShrincsGolfCandidate.S2769.Red.PkJ

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769.SaltCore
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red ShrincsGolfCandidate.S2769.Red.PkG
open ShrincsGolfCandidate.S2769.Security (ofQ)
open ShrincsGolfCandidate.S2795.Wire (wireHMsg wireHMsg_inj)
open ShrincsGolfCandidate.S2795.Red (asked BIAS gameSk count_lift simulateQ_fixed_lift footprint_lift_subset finite_bitVec256 within within_prob exists_cover sim_liftM)
open ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2795.Budgets (extend tableDraw)
open scoped ENNReal

attribute [local irreducible] signIdeal keygenIdeal verifyIdeal

def Won (w : Plant) (raw : CtrTab) (st : DetSt) : Prop := (Struck w raw st ∨ J8.RootHit w st.checks) ∨ HWin w raw st

def WonWithSyn (w : Plant) (raw : CtrTab) (st : DetSt) : Prop :=
  Won w raw st ∨ SynHit w st.checks

noncomputable def verifyAfter (pk : PublicKey) : Option (Forgery Sizes69) → OracleComp (World + SigningSpec Sizes69) Unit
  | none => pure ()
  | some f => asForger (verifyIdeal pk f.message f.signature) >>= fun _ => pure ()

theorem eval_signsAll (h : Hash) (sk : SecretKey) :
    evalWithAnswerFn h (signsAll sk) = true ↔ ∀ msg : Message, (evalWithAnswerFn h (signIdeal sk msg)).isSome = true := by
  have key : ∀ ms : List Message,
      evalWithAnswerFn h (ms.foldrM (fun msg ok => (fun s => s.isSome && ok) <$> signIdeal sk msg) true) = true ↔
        ∀ msg ∈ ms, (evalWithAnswerFn h (signIdeal sk msg)).isSome = true := by
    intro ms
    induction ms with
    | nil => simp
    | cons m ms ih => rw [List.foldrM_cons, evalWithAnswerFn_bind, evalWithAnswerFn_map, Bool.and_eq_true, ih, List.forall_mem_cons]
  unfold signsAll; rw [key]; simp

/-! ### Fixed secrets, fixed hash -/

/-- The real game after the forger. -/
def gameEnd (pk : PublicKey) (x : Option (Forgery Sizes69) × Log) : OracleComp World Bool :=
  match x.1 with
  | none => pure false
  | some f => liftM (checkForgery (sizes := Sizes69) Red.idealProgram pk x.2 f) >>= fun b => pure (decide x.2.WithinLifetime && b)

/-- What the real game does after the forger, in closed form. -/
theorem end_eq (h : Hash) (pk : PublicKey) (Q : Nat) (f : Forgery Sizes69) (log : Log) (u : Nat) :
    runFixed h (gameEnd pk (some f, log)) u >>= within Q = pure (decide ((log.length ≤ LIFETIME ∧ evalWithAnswerFn h (verifyIdeal pk f.message f.signature) = true ∧
      ¬ log.Contains f.message f.signature) ∧ u + calls h (verifyIdeal pk f.message f.signature) ≤ Q)) := by
  have e1 : evalWithAnswerFn h (checkForgery (sizes := Sizes69) Red.idealProgram pk log f) =
      (evalWithAnswerFn h (verifyIdeal pk f.message f.signature) && decide (¬ log.Contains f.message f.signature)) := by
    change evalWithAnswerFn h (((fun ok => if ok then some () else none) <$> verifyIdeal pk f.message f.signature : OracleComp HashSpec (Option Unit)) >>=
      fun o : Option Unit => pure (o.isSome && decide (¬ log.Contains f.message f.signature))) = _
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_map, evalWithAnswerFn_pure]
    cases evalWithAnswerFn h (verifyIdeal pk f.message f.signature) <;> rfl
  have e2 : calls h (checkForgery (sizes := Sizes69) Red.idealProgram pk log f) = calls h (verifyIdeal pk f.message f.signature) := by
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

/-- Calls of the message hash are never open. -/
theorem openAns_hMsg {w : Plant} {raw : CtrTab} {sd : List GoodDigest} {sw : Words} {q : Query} {a : MRVal × Message} (h : hMsgFrameM q = some a) :
    openAns w raw sd sw q = none := by
  have ht := queryTag_of_hMsgFrameM h
  have n1 : frame q = none := Option.eq_none_iff_forall_ne_some.2 fun a ha => by
    rw [← (S2795.Red.decodeBy_spec ha).2, tag_site] at ht; exact absurd ht (by decide)
  have n2 : nodeFrame q = none := Option.eq_none_iff_forall_ne_some.2 fun a ha => by
    rw [← (S2795.Red.decodeBy_spec ha).2, tag_node] at ht; exact absurd ht (by decide)
  have n3 : rootFrame q = none := Option.eq_none_iff_forall_ne_some.2 fun a ha => by
    rw [← (S2795.Red.decodeBy_spec ha).2, tag_root] at ht; exact absurd ht (by decide)
  have n4 : wotsFrame q = none := Option.eq_none_iff_forall_ne_some.2 fun a ha => by
    rw [← (S2795.Red.decodeBy_spec ha).2, tag_wots] at ht; exact absurd ht (by decide)
  have n5 : leafFrame q = none := Option.eq_none_iff_forall_ne_some.2 fun a ha => by
    rw [PkACD.leafFrame_spec ha, PkACD.queryTag_wireLeaf2] at ht; exact absurd ht (by decide)
  have n6 : rootRepFrame q = none := Option.eq_none_iff_forall_ne_some.2 fun a ha => by
    obtain ⟨-, rfl⟩ := S2795.Red.decodeBy_spec ha
    rw [rootRepQuery, S2795.Wire.queryTag_wireHRep] at ht
    exact absurd ht (by decide)
  simp only [openAns, n1, n2, n3, n4, n5, n6]

section
variable {w : Plant} {pa : PrfTab} {pm : MsgTab} {raw : CtrTab} (hpa : pa ∈ support (prfGiven w)) {base : Hash}
include hpa

/-- The detached game after the forger. -/
noncomputable def detEnd (w : Plant) (pm : MsgTab) (raw : CtrTab) (base : Hash) (pk : PublicKey) : DetOut (Option (Forgery Sizes69)) → ProbComp DetSt
  | (none, st) => pure st
  | (some (f, rem, srem), st) => Prod.snd <$> simulateQ (fixed base) (detRun w pm raw (verifyAfter pk f) rem srem st)

omit hpa in
theorem detGame_eq (Q : Nat) (adv : Adversary Sizes69) : simulateQ (fixed base) (detGame w pm raw Q adv) =
    simulateQ (fixed base) (detRun w pm raw (adv w.pk) Q LIFETIME ⟨[], [], []⟩) >>= detEnd w pm raw base w.pk := by
  unfold detGame withVerify
  rw [detRun_bind, simulateQ_map, simulateQ_bind, map_bind]
  refine bind_congr fun o => ?_
  rcases o with ⟨_ | ⟨f, rem, srem⟩, st⟩
  · change Prod.snd <$> simulateQ (fixed base) (pure _) = _
    rw [simulateQ_pure, map_pure]; rfl
  · rfl

omit hpa in
theorem detEnd_bad (pk : PublicKey) (o : Option (Option (Forgery Sizes69) × Nat × Nat)) (st : DetSt) (hb : Struck w raw st) :
    Pr[WonWithSyn w raw | detEnd w pm raw base pk (o, st)] = 1 := by
  rw [probEvent_eq_one_iff]
  refine ⟨by simp, fun y hy => .inl (.inl (.inl ?_))⟩
  rcases o with _ | ⟨f, rem, srem⟩
  · change y ∈ support (pure st) at hy
    rw [support_pure, Set.mem_singleton_iff] at hy; rw [hy]; exact hb
  · change y ∈ support (Prod.snd <$> _) at hy
    rw [support_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hb.more (det_stays w pm raw base _ _ _ _ x hx)

/-- **The verifier accepts something new**: then the detached game is won. -/
theorem end_le (hT : TreesOk w.sr) (Q : Nat) (a : Option (Forgery Sizes69)) (log : Log) (u rem srem : Nat) (st : DetSt)
    (hi : DetInv (planted w.key (w.tab pa pm raw) base) base w raw log st) (hu : Q ≤ u + rem) :
    Pr[= true | runFixed (planted w.key (w.tab pa pm raw) base) (gameEnd w.pk (a, log)) u >>= within Q] ≤
      Pr[WonWithSyn w raw | detEnd w pm raw base w.pk (some (a, rem, srem), st)] := by
  rcases a with _ | f
  · change Pr[= true | pure (false, u) >>= within Q] ≤ _
    simp [within]
  rw [end_eq]
  by_cases hw : (log.length ≤ LIFETIME ∧ evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (verifyIdeal w.pk f.message f.signature) = true ∧
      ¬ log.Contains f.message f.signature) ∧ u + calls (planted w.key (w.tab pa pm raw) base) (verifyIdeal w.pk f.message f.signature) ≤ Q
  swap
  · rw [decide_eq_false hw]; simp
  obtain ⟨⟨-, hver, hnew⟩, hc⟩ := hw
  refine probOutput_le_one.trans (le_of_eq (Eq.symm ?_))
  obtain ⟨o, st', e, hm, hr⟩ := verify_step (α := Bool) hpa (verifyIdeal w.pk f.message f.signature) srem hi (rem := rem) (by omega)
  have e2 : detEnd w pm raw base w.pk (some (some f, rem, srem), st) = pure st' := by
    change Prod.snd <$> simulateQ (fixed base) (detRun w pm raw (asForger _ >>= fun _ => pure ()) rem srem st) = _
    rw [e, map_pure]
  have hwin : WonWithSyn w raw st' := by
    rcases hr with hb | ⟨hi', hk⟩
    · exact .inl (.inl (.inl hb))
    rcases extract hpa pm base hT st'.sigs st'.checks f.message f.signature (fun x hx => (hi'.sigs x hx).1) (fun ch hch => (hi'.checks ch hch).2) hver
      (fun x hx e => hnew (by rw [← (Prod.mk.inj e).1, ← (Prod.mk.inj e).2]; exact (hi'.sigs x hx).2))
      (fun q hq => (hk q hq).imp id fun a => a.imp (fun ⟨r, m, e, _⟩ => by rw [e, hMsgFrameM_wireHMsg]; rfl) fun a => a.2) with h1 | ⟨r, g, hq, hd, hcov, hal, hn⟩
    · exact h1.imp_left Or.inl
    · refine .inl (.inr ⟨(r, f.message, planted w.key (w.tab pa pm raw) base (wireHMsg (widen r) f.message)), ?_, g, hd, hal, hcov, hn⟩)
      rcases hk _ hq with a | ⟨r', m', e, a⟩ | ⟨a, -⟩
      · rw [openAns_hMsg (hMsgFrameM_wireHMsg _ _)] at a; cases a
      · obtain ⟨e1, rfl⟩ := wireHMsg_inj e; obtain rfl := widen_inj e1; exact a
      · rw [hMsgFrameM_wireHMsg] at a; cases a
  rw [e2]; simp [hwin]

/-- **Fixed secrets, fixed hash.** -/
theorem game_le (hT : TreesOk w.sr) (Q : Nat) (adv : Adversary Sizes69) (hall : ∀ m, (evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signIdeal w.key m)).isSome) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | simulateQ (fixed (planted w.key (w.tab pa pm raw) base)) (count (gameSk (sizes := Sizes69) Red.idealProgram adv w.key) 0)] ≤
      Pr[WonWithSyn w raw | simulateQ (fixed base) (detGame w pm raw Q adv)] := by
  have hpk : evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (Red.idealProgram .keygen w.key) = some w.pk := by
    change evalWithAnswerFn _ (some <$> keygenIdeal w.key) = _
    rw [evalWithAnswerFn_map, Red.eval_keygen_planted]; rfl
  have e : runFixed (planted w.key (w.tab pa pm raw) base) (gameSk (sizes := Sizes69) Red.idealProgram adv w.key) 0 >>= within Q =
      realK (planted w.key (w.tab pa pm raw) base) w.key (fun x => runFixed (planted w.key (w.tab pa pm raw) base) (gameEnd w.pk x.1) x.2 >>= within Q)
        (adv w.pk) [] (0 + calls (planted w.key (w.tab pa pm raw) base) (Red.idealProgram .keygen w.key)) := by
    unfold gameSk realK
    rw [runFixed_bind, runFixed_liftM, hpk, pure_bind]
    dsimp only
    rw [runFixed_bind, bind_assoc]
    refine bind_congr fun r => ?_
    obtain ⟨⟨_ | f, log⟩, n⟩ := r <;> rfl
  rw [← within_prob]
  change Pr[= true | runFixed _ _ 0 >>= within Q] ≤ _
  rw [e, detGame_eq]
  refine interact_le hpa hT hall (fun x hx => ?_) (detEnd_bad _) (fun a log u rem srem st hi hu => end_le hpa hT Q a log u rem srem st hi hu) _ _ _ _ _ _
    ⟨fun x hx => (nomatch hx), fun x hx => (nomatch hx)⟩ (by omega) (by simp)
  obtain ⟨⟨_ | f, log⟩, u⟩ := x
  · change Pr[= true | pure (false, u) >>= within Q] = 0
    simp [within]
  · rw [end_eq, decide_eq_false]
    · simp
    · dsimp only at hx; omega
end

/-! ### The average -/

/-- The real game, and then: does every message get a signature? -/
noncomputable def gameAll (adv : Adversary Sizes69) (sk : SecretKey) : OracleComp World ((Bool × Nat) × Bool) :=
  count (gameSk (sizes := Sizes69) Red.idealProgram adv sk) 0 >>= fun r => liftM (signsAll sk) >>= fun b => pure (r, b)

theorem sim_gameAll (h : Hash) (adv : Adversary Sizes69) (sk : SecretKey) : simulateQ (fixed h) (gameAll adv sk) =
    (fun r => (r, evalWithAnswerFn h (signsAll sk))) <$> simulateQ (fixed h) (count (gameSk (sizes := Sizes69) Red.idealProgram adv sk) 0) := by
  unfold gameAll
  rw [simulateQ_bind, map_eq_bind_pure_comp]
  refine bind_congr fun r => ?_
  rw [simulateQ_bind, sim_liftM, pure_bind, simulateQ_pure]; rfl

/-- Lemma 9 inside the game. -/
theorem cap_in_game (adv : Adversary Sizes69) :
    Pr[fun x => x.2 = false | (simulateQ shared (liftM ($ᵗ SecretKey : ProbComp SecretKey) >>= gameAll adv)).run' ∅] ≤ ofQ (1 / 2 ^ 128) := by
  classical
  have : Finite SecretKey := finite_bitVec256
  obtain ⟨D1, h1⟩ := exists_cover fun sk => footprint (gameAll adv sk)
  obtain ⟨D2, h2⟩ := exists_cover fun sk => S2795.Budgets.footprint (signsAll sk)
  rw [← probEvent_evalSPMF, shared_eager _ (D1 ∪ D2) (footprint_lift_subset _ _ fun sk => (h1 sk).trans Finset.subset_union_left), probEvent_evalSPMF]
  simp only [simulateQ_fixed_lift, probEvent_bind_eq_expectedValue]
  rw [S2795.Red.Gen.ev_swap]
  refine le_trans (expectedValue_mono _ (h := fun _ => ofQ (1 / 2 ^ 128)) fun sk => ?_) (le_of_eq (expectedValue_const (probFailure_uniformSample _) _))
  refine le_trans (le_of_eq ?_) (signerCap sk)
  rw [← probEvent_eq_eq_probOutput, S2795.Budgets.probEvent_eager (signsAll sk) _ (D1 ∪ D2) ((h2 sk).trans Finset.subset_union_right), probEvent_eq_tsum_ite, expectedValue_def]
  refine tsum_congr fun g => ?_
  rw [sim_gameAll, probEvent_map]
  by_cases hb : evalWithAnswerFn (extend (D1 ∪ D2) ∅ g) (signsAll sk) = false
  · rw [if_pos hb]
    refine Eq.trans (congrArg _ (probEvent_eq_one_iff.2 ⟨by simp, fun _ _ => hb⟩)) (mul_one _)
  · rw [if_neg hb]
    exact Eq.trans (congrArg _ (probEvent_eq_zero_iff.2 fun _ _ => hb)) (mul_zero _)

/-- **P4 for any game**: `S2795.Red.real_le_planted` at 2,769. -/
def RealLePlanted : Prop := ∀ {α : Type} (p : SecretKey → OracleComp World α) (D : Finset Query) (_ : ∀ sk, footprint (p sk) ⊆ D) (E : α → Prop),
    Pr[E | (simulateQ shared (liftM ($ᵗ SecretKey : ProbComp SecretKey) >>= p)).run' ∅] ≤
      BIAS * Pr[E | do
        let w ← $ᵗ Plant
        let pa ← prfGiven w
        let pm ← $ᵗ MsgTab
        let raw ← $ᵗ CtrTab
        let g ← tableDraw D
        simulateQ (fixed (planted w.key (w.tab pa pm raw) (extend D ∅ g))) (p w.key)]

/-- G1. **The real game against the detached game.** -/
theorem real_le_det_of (hP : RealLePlanted) (adv : Adversary Sizes69) (Q : Nat) : Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment Red.idealProgram adv] ≤
    BIAS * (Pr[fun x => ((Struck x.1 x.2.1 x.2.2 ∨ J8.RootHit x.1 x.2.2.checks) ∨ SynHit x.1 x.2.2.checks) ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] + ofQ (33 / 10 / 2 ^ 130)) + ofQ (1 / 2 ^ 128) := by
  classical
  have : Finite SecretKey := finite_bitVec256
  obtain ⟨D1, h1⟩ := exists_cover fun sk => footprint (gameAll adv sk)
  obtain ⟨D2, h2⟩ := exists_cover fun x : Plant × MsgTab × CtrTab => footprint (detGame x.1 x.2.1 x.2.2 Q adv)
  have e : experiment (sizes := Sizes69) Red.idealProgram adv =
      (simulateQ shared (liftM ($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => count (gameSk (sizes := Sizes69) Red.idealProgram adv sk) 0)).run' ∅ := by
    rw [← count_lift]; exact (shared_count_eq_counted (game (sizes := Sizes69) Red.idealProgram adv) ∅).symm
  have s1 : Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment (sizes := Sizes69) Red.idealProgram adv] ≤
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
  refine (s1.trans s2).trans (add_le_add ?_ (cap_in_game adv))
  refine (hP (gameAll adv) (D1 ∪ D2) (fun sk => (h1 sk).trans Finset.subset_union_left) _).trans (mul_le_mul' le_rfl ?_)
  have hd : ∀ w pm raw, Pr[WonWithSyn w raw | (simulateQ shared (detGame w pm raw Q adv)).run' ∅] =
      expectedValue (tableDraw (D1 ∪ D2)) fun g => Pr[WonWithSyn w raw | simulateQ (fixed (extend (D1 ∪ D2) ∅ g)) (detGame w pm raw Q adv)] := fun w pm raw => by
    rw [← probEvent_evalSPMF, shared_eager _ (D1 ∪ D2) ((h2 (w, pm, raw)).trans Finset.subset_union_right), probEvent_evalSPMF, probEvent_bind_eq_expectedValue]
  have hx : Pr[fun x => ((Struck x.1 x.2.1 x.2.2 ∨ J8.RootHit x.1 x.2.2.checks) ∨ SynHit x.1 x.2.2.checks) ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] = expectedValue ($ᵗ Plant) fun w => expectedValue ($ᵗ MsgTab) fun pm =>
      expectedValue ($ᵗ CtrTab) fun raw => Pr[WonWithSyn w raw | (simulateQ shared (detGame w pm raw Q adv)).run' ∅] := by
    unfold detExp
    simp only [probEvent_bind_eq_expectedValue]
    congr 1; funext w; congr 1; funext pm; congr 1; funext raw
    rw [probEvent_eq_tsum_ite, expectedValue_def]
    refine tsum_congr fun st => ?_
    have e : (((Struck w raw st ∨ J8.RootHit w st.checks) ∨ SynHit w st.checks) ∨ HWin w raw st) =
        WonWithSyn w raw st := by
      unfold WonWithSyn Won
      apply propext
      tauto
    by_cases hs : WonWithSyn w raw st <;> simp [e, hs]
  have hf : expectedValue ($ᵗ Plant) (fun w => if TreesOk w.sr then 0 else 1) ≤ ofQ (33 / 10 / 2 ^ 130) := by
    refine le_trans (le_of_eq ?_) trees_fail
    rw [prob_eq_ev]; congr 1; funext w; split_ifs <;> rfl
  rw [hx]
  refine le_trans ?_ (add_le_add le_rfl hf)
  rw [← expectedValue_add]
  simp only [probEvent_bind_eq_expectedValue]
  refine expectedValue_mono _ fun w => ?_
  by_cases hT : TreesOk w.sr
  swap
  · rw [if_neg hT]
    refine le_trans ?_ le_add_self
    simp only [← probEvent_bind_eq_expectedValue]
    exact probEvent_le_one
  rw [if_pos hT, add_zero]
  refine le_trans (expectedValue_mono_of_support fun pa hpa => ?_) (le_of_eq (expectedValue_const (mx := prfGiven w) (by simp) _))
  refine expectedValue_mono _ fun pm => expectedValue_mono _ fun raw => ?_
  rw [hd]
  refine expectedValue_mono _ fun g => ?_
  rw [sim_gameAll, probEvent_map]
  by_cases hb : evalWithAnswerFn (planted w.key (w.tab pa pm raw) (extend (D1 ∪ D2) ∅ g)) (signsAll w.key) = true
  · refine le_trans (probEvent_mono fun r _ hr => hr.1) (game_le hpa hT Q adv ((eval_signsAll _ _).1 hb))
  · refine le_trans (le_of_eq (probEvent_eq_zero_iff.2 fun r _ hr => hb hr.2)) bot_le

end ShrincsGolfCandidate.S2769.Red.PkJ

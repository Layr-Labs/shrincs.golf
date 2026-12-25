-- Modified 2026-12-18 by Kasimir for the paired digest law and encoded program.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.RedBillDet6
import ShrincsGolfCandidate.Match.RedBillDet7
import ShrincsGolfCandidate.Match.RedPkD2
import ShrincsGolfCandidate.S2795.RedDetMain
import ShrincsGolfCandidate.Match.RedPkJKey
import ShrincsGolfCandidate.Match.J6Floor
import ShrincsGolfCandidate.Match.RedPlantTree2
import ShrincsGolfCandidate.Match.SaltCore
import ShrincsGolfCandidate.Match.RedPkJRun
import ShrincsGolfCandidate.S2795.RedDetRun
import ShrincsGolfCandidate.Match.UnsentBind
set_option debug.skipKernelTC true

/-! Average the fixed-table game comparison after testing the signer
on all messages. Pay for a failed signer outside the planting bias. -/
namespace ShrincsGolfCandidate.S2769.Red
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Security (ofQ)
open ShrincsGolfCandidate.S2795.Red (BIAS gameSk count_lift simulateQ_fixed_lift footprint_lift_subset finite_bitVec256 exists_cover sim_liftM)
open ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2795.Budgets (extend tableDraw)
open scoped ENNReal

attribute [local irreducible] PairedVerify.NewRow.signEncoded keygenIdeal PairedVerify.verifyIdeal

namespace Average

def wins (w : Plant) (raw : CtrTab) (st : DetSt) := J6.strike (w,raw,st)

theorem eval_signsAll (h : Hash) (sk : SecretKey) :
    evalWithAnswerFn h (signsAll sk) = true ↔ ∀ msg : Message, (evalWithAnswerFn h (PairedVerify.NewRow.signEncoded encodeSig sk msg)).isSome = true := by
  have key : ∀ ms : List Message,
      evalWithAnswerFn h (ms.foldrM (fun msg ok => (fun s => s.isSome && ok) <$> PairedVerify.NewRow.signEncoded encodeSig sk msg) true) = true ↔
        ∀ msg ∈ ms, (evalWithAnswerFn h (PairedVerify.NewRow.signEncoded encodeSig sk msg)).isSome = true := by
    intro ms
    induction ms with
    | nil => simp
    | cons m ms ih => rw [List.foldrM_cons, evalWithAnswerFn_bind, evalWithAnswerFn_map, Bool.and_eq_true, ih, List.forall_mem_cons]
  unfold signsAll; rw [key]; simp

/-- Add the signer test after the real game. -/
noncomputable def gameAll (adv : Adversary Sizes69) (sk : SecretKey) : OracleComp World ((Bool × Nat) × Bool) :=
  count (gameSk (sizes := Sizes69) Red.pairedProgram adv sk) 0 >>= fun r => liftM (signsAll sk) >>= fun b => pure (r, b)

theorem sim_gameAll (h : Hash) (adv : Adversary Sizes69) (sk : SecretKey) : simulateQ (fixed h) (gameAll adv sk) =
    (fun r => (r, evalWithAnswerFn h (signsAll sk))) <$> simulateQ (fixed h) (count (gameSk (sizes := Sizes69) Red.pairedProgram adv sk) 0) := by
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

def RealLePlanted : Prop := ∀ {α : Type} (p : SecretKey → OracleComp World α) (D : Finset Query) (_ : ∀ sk, footprint (p sk) ⊆ D) (E : α → Prop),
    Pr[E | (simulateQ shared (liftM ($ᵗ SecretKey : ProbComp SecretKey) >>= p)).run' ∅] ≤
      BIAS * Pr[E | do
        let w ← $ᵗ Plant
        let pa ← prfGiven w
        let pm ← $ᵗ MsgTab
        let raw ← $ᵗ CtrTab
        let g ← tableDraw D
        simulateQ (fixed (planted w.key (w.tab pa pm raw) (extend D ∅ g))) (p w.key)]

theorem real_le_planted : RealLePlanted := fun p D hD E => by
  have := PkACD.finite_prfTab
  rw [PkACD.shared_planted plan p D hD E]
  simp only [probEvent_bind_eq_expectedValue]
  exact PkACD.tab_le_plant prfPlant_surj fun sk t => expectedValue (tableDraw D) fun g => Pr[E | simulateQ (fixed (planted sk t (extend D ∅ g))) (p sk)]

end Average

/-! Average a comparison in which the detached hash is refreshed at
unused HT leaf nonces. The win event is averaged over the *joint*
plant and table draws before paying for tree and signer failure. -/
open Average
def RefreshedGame (refresh : Plant → Hash → Hash) : Prop :=
  ∀ (w : Plant) (pa : PrfTab) (pm : MsgTab) (raw : CtrTab) (base : Hash),
    pa ∈ support (prfGiven w) → TreesOk w.vals w.sr → ∀ (Q : Nat) (adv : Adversary Sizes69),
    (∀ m, (evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (PairedVerify.NewRow.signEncoded encodeSig w.key m)).isSome) →
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | simulateQ (fixed (planted w.key (w.tab pa pm raw) base))
      (count (gameSk (sizes := Sizes69) Red.pairedProgram adv w.key) 0)] ≤
      Pr[wins w raw | simulateQ (fixed (refresh w base)) (detGame w pm raw Q adv)]

def RefreshLaw (refresh : Plant → Hash → Hash) : Prop :=
  ∀ (D : Finset Query) (pm : MsgTab) (raw : CtrTab) (Q : Nat) (adv : Adversary Sizes69),
    (∀ w, footprint (detGame w pm raw Q adv) ⊆ D) →
    (expectedValue ($ᵗ Plant) fun w => expectedValue (tableDraw D) fun g =>
      Pr[wins w raw | simulateQ (fixed (refresh w (extend D ∅ g))) (detGame w pm raw Q adv)]) =
    (expectedValue ($ᵗ Plant) fun w => expectedValue (tableDraw D) fun g =>
      Pr[wins w raw | simulateQ (fixed (extend D ∅ g)) (detGame w pm raw Q adv)])


section
variable (refresh : Plant → Hash → Hash)
    (law : RefreshLaw refresh) (compare : RefreshedGame refresh)
open S2795.Red.Gen (ev_swap)

include law in
theorem det_refresh_average (D : Finset Query) (Q : Nat) (adv : Adversary Sizes69)
    (hd : ∀ w pm raw, footprint (detGame w pm raw Q adv) ⊆ D) :
    Pr[J6.strike | detExp Q adv] =
      expectedValue ($ᵗ Plant) fun w => expectedValue ($ᵗ MsgTab) fun pm =>
        expectedValue ($ᵗ CtrTab) fun raw => expectedValue (tableDraw D) fun g =>
          Pr[wins w raw | simulateQ (fixed (refresh w (extend D ∅ g))) (detGame w pm raw Q adv)] := by
  classical
  have hx : Pr[J6.strike | detExp Q adv] = expectedValue ($ᵗ Plant) fun w => expectedValue ($ᵗ MsgTab) fun pm =>
      expectedValue ($ᵗ CtrTab) fun raw => Pr[wins w raw | (simulateQ shared (detGame w pm raw Q adv)).run' ∅] := by
    unfold detExp
    simp only [probEvent_bind_eq_expectedValue]
    congr 1; funext w; congr 1; funext pm; congr 1; funext raw
    rw [probEvent_eq_tsum_ite, expectedValue_def]
    refine tsum_congr fun st => ?_
    by_cases hs : J6.strike (w,raw,st) <;> simp [wins,hs]

  rw [hx,ev_swap ($ᵗ Plant) ($ᵗ MsgTab),ev_swap ($ᵗ Plant) ($ᵗ MsgTab)]
  congr 1
  funext pm
  rw [ev_swap ($ᵗ Plant) ($ᵗ CtrTab),ev_swap ($ᵗ Plant) ($ᵗ CtrTab)]
  congr 1
  funext raw
  rw [law D pm raw Q adv (fun w => hd w pm raw)]
  congr 1
  funext w
  rw [← probEvent_evalSPMF,shared_eager _ D (hd w pm raw),probEvent_evalSPMF,
    probEvent_bind_eq_expectedValue]

include law compare in
theorem reduction_of_refresh : J6.RealBound openAns := by
  intro adv Q
  classical
  have : Finite SecretKey := finite_bitVec256
  obtain ⟨D1, h1⟩ := exists_cover fun sk => footprint (gameAll adv sk)
  obtain ⟨D2, h2⟩ := exists_cover fun x : Plant × MsgTab × CtrTab => footprint (detGame x.1 x.2.1 x.2.2 Q adv)
  have e : experiment (sizes := Sizes69) Red.pairedProgram adv =
      (simulateQ shared (liftM ($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => count (gameSk (sizes := Sizes69) Red.pairedProgram adv sk) 0)).run' ∅ := by
    rw [← count_lift]; exact (shared_count_eq_counted (game (sizes := Sizes69) Red.pairedProgram adv) ∅).symm
  have s1 : Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment (sizes := Sizes69) Red.pairedProgram adv] ≤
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
  refine (real_le_planted (gameAll adv) (D1 ∪ D2) (fun sk => (h1 sk).trans Finset.subset_union_left) _).trans (mul_le_mul' le_rfl ?_)
  have hx := det_refresh_average refresh law (D1 ∪ D2) Q adv
    (fun w pm raw => (h2 (w,pm,raw)).trans Finset.subset_union_right)
  have hf : expectedValue ($ᵗ Plant) (fun w => if TreesOk w.vals w.sr then 0 else 1) ≤ ofQ (33 / 10 / 2 ^ 130) := by
    refine le_trans (le_of_eq ?_) trees_fail
    rw [J8.R1.prob_eq_ev]; congr 1; funext w; split_ifs <;> rfl
  change _ ≤ Pr[J6.strike | detExp Q adv] + ofQ (33 / 10 / 2^130)
  rw [hx]
  refine le_trans ?_ (add_le_add le_rfl hf)
  rw [← expectedValue_add]
  simp only [probEvent_bind_eq_expectedValue]
  refine expectedValue_mono _ fun w => ?_
  by_cases hT : TreesOk w.vals w.sr
  swap
  · rw [if_neg hT]
    refine le_trans ?_ le_add_self
    simp only [← probEvent_bind_eq_expectedValue]
    exact probEvent_le_one
  rw [if_pos hT, add_zero]
  refine le_trans (expectedValue_mono_of_support fun pa hpa => ?_) (le_of_eq (expectedValue_const (mx := prfGiven w) (by simp) _))
  refine expectedValue_mono _ fun pm => expectedValue_mono _ fun raw => ?_
  refine expectedValue_mono _ fun g => ?_
  rw [sim_gameAll, probEvent_map]
  by_cases hb : evalWithAnswerFn (planted w.key (w.tab pa pm raw) (extend (D1 ∪ D2) ∅ g)) (signsAll w.key) = true
  · refine le_trans (probEvent_mono fun r _ hr => hr.1) (compare w pa pm raw _ hpa hT Q adv ((eval_signsAll _ _).1 hb))
  · refine le_trans (le_of_eq (probEvent_eq_zero_iff.2 fun r _ hr => hb hr.2)) bot_le

end
end ShrincsGolfCandidate.S2769.Red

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
open S2795.Security.Proj (fixed_hash)
open scoped ENNReal

/-- The decoder of the key `w`, `raw`. -/
noncomputable abbrev dK (w : Plant) (raw : CtrTab) : BitVec 256 → Option S2769.PairedVerify.Item := decKey (l3CarryOf w.vals w.sr) (wordsOf w.vals w.sr raw)

theorem first_at (D : Nat → Option S2769.PairedVerify.Item) {n i j : Nat} {g : S2769.PairedVerify.Item}
    (h : firstV D n i = some (j,g)) : D j = some g := by
  induction n generalizing i with
  | zero => cases h
  | succ n ih =>
    rw [firstV] at h
    cases he : D i with
    | none => rw [he] at h; exact ih h
    | some d => rw [he] at h; cases h; exact he


section
variable (w : Plant) (pm : MsgTab) (raw : CtrTab) (base : Hash)

/-- Answer and state after one call. -/
noncomputable def callV (st : DetSt) (q : Query) : BitVec 256 × DetSt :=
  match openAns w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q with
  | some a => (a, st)
  | none => (base q, st.record (wordsOf w.vals w.sr raw) q (base q))

theorem sim_call (st : DetSt) (q : Query) : simulateQ (fixed base) (detCall w raw st q) = pure (callV w raw base st q) := by
  unfold detCall callV
  rcases openAns w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q with _ | a
  · exact (sim_hash base q _).trans (simulateQ_pure _ _)
  · exact simulateQ_pure _ _

/-- `detSign` on the hash `H`. -/
noncomputable def signV (H : Hash) (st : DetSt) (m : Message) : Option Sig × DetSt :=
  signDone w raw st m ((firstV (fun i => dK w raw (H (wireHMsg (widen (saltAt (saltSeed (pm m)) i)) m))) M_FTS 0).map fun y => (saltAt (saltSeed (pm m)) y.1, y.2))

section
variable (H : Hash)
theorem fixed_findM (t3 : Nat → Nat) (W : CWords) (r0 : SaltSeed) (m : Message) : ∀ n i, simulateQ (fixed H) (findM t3 W r0 m n i) =
    pure ((firstV (fun i => decKey t3 W (H (wireHMsg (widen (saltAt r0 i)) m))) n i).map fun y => (saltAt r0 y.1, y.2))
  | 0, _ => rfl
  | n + 1, i => by
    classical
    rw [findM, fixed_hash, firstV]
    have ih := fixed_findM t3 W r0 m n (i + 1)
    cases hd : PairedVerify.target t3 (H (wireHMsg (widen (saltAt r0 i)) m)) with
    | none =>
      have e : decKey t3 W (H (wireHMsg (widen (saltAt r0 i)) m)) = none := by unfold decKey; rw [hd]; rfl
      rw [e]; exact ih
    | some g =>
      by_cases ha : AliveAt W g.pos
      · have e : decKey t3 W (H (wireHMsg (widen (saltAt r0 i)) m)) = some g := decKey_iff.2 ⟨hd, ha⟩
        rw [e]; dsimp only; rw [if_pos ha]; rfl
      · have e : decKey t3 W (H (wireHMsg (widen (saltAt r0 i)) m)) = none := by
          rw [Option.eq_none_iff_forall_ne_some]; intro g' h'
          obtain ⟨h1, h2⟩ := decKey_iff.1 h'
          rw [hd] at h1; exact ha (Option.some.inj h1 ▸ h2)
        rw [e]; dsimp only; rw [if_neg ha]; exact ih

theorem fixed_detSign (st : DetSt) (m : Message) : simulateQ (fixed H) (detSign w pm raw st m) = pure (signV w pm raw H st m) := by
  unfold detSign signV
  rw [simulateQ_bind, fixed_findM, pure_bind, simulateQ_pure]

end

theorem sim_sign (st : DetSt) (m : Message) : ∃ o, simulateQ (fixed base) (detSign w pm raw st m) = pure (signDone w raw st m o) :=
  ⟨_,fixed_detSign w pm raw base st m⟩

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
  rcases openAns w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q with _ | a
  exacts [record_checks _ st q _ ch hc, hc]

theorem signDone_checks (st : DetSt) (m : Message) (o : Option (MRVal × S2769.PairedVerify.Item)) : (signDone w raw st m o).2.checks = st.checks := by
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
noncomputable abbrev handlers (sk : SecretKey) := QueryImpl.ofLift World (WriterT Log (OracleComp World)) + signingOracle (sizes := Sizes69) pairedProgram sk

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
      realK h sk K (k (evalWithAnswerFn h (PairedVerify.NewRow.signEncoded encodeSig sk m))) (log ++ [⟨m, evalWithAnswerFn h (PairedVerify.NewRow.signEncoded encodeSig sk m)⟩]) (u + calls h (PairedVerify.NewRow.signEncoded encodeSig sk m)) := by
  rw [realK_step]
  change runFixed h (signingOracle (sizes := Sizes69) pairedProgram sk m).run u >>= _ = _
  rw [signingOracle_run, runFixed_bind, bind_assoc]
  change runFixed h (liftM (PairedVerify.NewRow.signEncoded encodeSig sk m)) u >>= _ = _
  rw [runFixed_liftM]
  generalize evalWithAnswerFn h (PairedVerify.NewRow.signEncoded encodeSig sk m) = a
  generalize u + calls h (PairedVerify.NewRow.signEncoded encodeSig sk m) = n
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

attribute [local irreducible] PairedVerify.NewRow.signEncoded

/-- Detached state `st` against the real hash `h`, the hash `base` outside the planted places, and the real log. -/
structure DetInv (h base : Hash) (w : Plant) (raw : CtrTab) (log : Log) (st : DetSt) : Prop where
  sigs : ∀ x ∈ st.sigs, (AliveAt (wordsOf w.vals w.sr raw) x.2.2.pos ∧ PairedVerify.target (l3CarryOf w.vals w.sr) (h (wireHMsg (widen x.2.1) x.1)) = some x.2.2) ∧
    log.Contains x.1 (sigOf w (wordsOf w.vals w.sr raw) x.2.1 x.2.2)
  checks : ∀ ch ∈ st.checks, ch.2.2.2 = base ch.2.2.1 ∧ ch.2.2.2 = h ch.2.2.1 ∧ (∀ g ∈ ch.1, g ∈ st.sd) ∧ ch.2.1 = signedWords (wordsOf w.vals w.sr raw).words ch.1

/-- What the detached game knows about a call that was made. -/
def Known (h : Hash) (w : Plant) (raw : CtrTab) (st : DetSt) (q : Query) : Prop :=
  (openAns w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q).isSome ∨ (∃ r m, q = wireHMsg (widen r) m ∧ (r, m, h q) ∈ st.msgs) ∨ hMsgFrameM q = none ∧ ∃ ch ∈ st.checks, ch.2.2.1 = q

theorem DetInv.consistent {h base : Hash} {w : Plant} {raw : CtrTab} {log : Log} {st : DetSt} (hi : DetInv h base w raw log st) :
    SignedConsistent st.sd (st.sw (wordsOf w.vals w.sr raw)) := consistent_signed fun g hg => by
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
  by obtain ⟨ch,a,b⟩ := h; exact ⟨ch,hc ch a,b⟩
theorem Known.more {h : Hash} {w : Plant} {raw : CtrTab} {st st' : DetSt} {q : Query} (hm : More st st') (a : Known h w raw st q) : Known h w raw st' q := by
  unfold Known DetSt.sw DetSt.sd at *
  rw [hm.sigs]
  exact a.imp id fun a => a.imp (fun ⟨r, m, e, a⟩ => ⟨r, m, e, hm.msgs _ a⟩) fun ⟨n, ch, a, b⟩ => ⟨n, ch, hm.checks ch a, b⟩

section
variable {w : Plant} {pa : PrfTab} {pm : MsgTab} {raw : CtrTab} (hpa : pa ∈ support (prfGiven w)) {base : Hash}
include hpa

/-- **One call.** -/
theorem call_step {log : Log} {st : DetSt} (hi : DetInv (planted w.key (w.tab pa pm raw) base) (refresh w base) w raw log st) (q : Query) :
    More st (callV w raw (refresh w base) st q).2 ∧ (Struck w raw (callV w raw (refresh w base) st q).2 ∨
      (callV w raw (refresh w base) st q).1 = planted w.key (w.tab pa pm raw) base q ∧
      DetInv (planted w.key (w.tab pa pm raw) base) (refresh w base) w raw log (callV w raw (refresh w base) st q).2 ∧
      Known (planted w.key (w.tab pa pm raw) base) w raw (callV w raw (refresh w base) st q).2 q) := by
  unfold callV
  rcases ho : openAns w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q with _ | a
  swap
  · exact ⟨.refl st, .inr ⟨(PkG.open_ans hpa pm raw base ho).symm, hi, .inl (by change (openAns w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q).isSome; rw [ho]; rfl)⟩⟩
  dsimp only
  rcases hm : hMsgFrameM q with _ | ⟨r, m⟩
  swap
  · have e : st.record (wordsOf w.vals w.sr raw) q (refresh w base q) = { st with msgs := (r, m, refresh w base q) :: st.msgs } := by unfold DetSt.record; rw [hm]
    obtain rfl := wireHMsg_of_hMsgFrameM hm
    rw [e]
    exact ⟨⟨rfl, fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩, .inr ⟨(PkG.refresh_msg w base r m).trans (PlantU.hMsg _ _ _ _ _).symm, ⟨hi.sigs, hi.checks⟩,
      .inr (.inl ⟨r, m, rfl, by rw [PlantU.hMsg,PkG.refresh_msg]; exact List.mem_cons_self⟩)⟩⟩
  by_cases hc : ∃ ch ∈ st.checks, ch.2.2.1 = q
  · have e : st.record (wordsOf w.vals w.sr raw) q (refresh w base q) = st := by unfold DetSt.record; rw [hm]; exact if_pos hc
    rw [e]
    refine ⟨.refl st, .inr ⟨?_, hi, .inr (.inr ⟨hm, hc⟩)⟩⟩
    obtain ⟨ch, h1, rfl⟩ := hc
    exact (hi.checks ch h1).1.symm.trans (hi.checks ch h1).2.1
  have e : st.record (wordsOf w.vals w.sr raw) q (refresh w base q) = { st with checks := (st.sd, st.sw (wordsOf w.vals w.sr raw), q, refresh w base q) :: st.checks } := by unfold DetSt.record; rw [hm]; exact if_neg hc
  rw [e]
  refine ⟨⟨rfl, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩, ?_⟩
  rcases PkG.closed_ans hpa pm raw base hi.consistent ho (wordsOf w.vals w.sr raw).words with h1 | h1
  · refine .inr ⟨h1.symm, ⟨hi.sigs, fun ch hch => ?_⟩, .inr (.inr ⟨hm, _, List.mem_cons_self, rfl⟩)⟩
    rcases List.mem_cons.1 hch with rfl | hch
    exacts [⟨rfl, h1.symm, fun _ h => h, rfl⟩, hi.checks ch hch]
  · exact .inl ⟨_, List.mem_cons_self, h1 _⟩

omit hpa in
theorem DetInv.log_mono {h : Hash} {log log' : Log} {st : DetSt} (hi : DetInv h base w raw log st) (hl : ∀ e ∈ log, e ∈ log') :
    DetInv h base w raw log' st := ⟨fun x hx => ⟨(hi.sigs x hx).1, (hi.sigs x hx).2.imp fun e a => ⟨hl e a.1, a.2⟩⟩, hi.checks⟩

/-- **One signature**: the detached signer sends what the real one sends. -/
theorem sign_step (hT : TreesOk w.vals w.sr) {log : Log} {st : DetSt} (hi : DetInv (planted w.key (w.tab pa pm raw) base) (refresh w base) w raw log st) (m : Message)
    (hs : (evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (PairedVerify.NewRow.signEncoded encodeSig w.key m)).isSome) :
    ∃ st', simulateQ (fixed (refresh w base)) (detSign w pm raw st m) = pure (evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (PairedVerify.NewRow.signEncoded encodeSig w.key m), st') ∧
      DetInv (planted w.key (w.tab pa pm raw) base) (refresh w base) w raw (log ++ [⟨m, evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (PairedVerify.NewRow.signEncoded encodeSig w.key m)⟩]) st' := by
  obtain ⟨sig, hsig⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨j,g,first,hsig'⟩ := first_success w pa pm raw base hpa hT m sig hsig
  rw [← SignU.saltAt_line] at hsig'
  have he (i : Nat) :
      refresh w base (wireHMsg (widen (saltAt (saltSeed (pm m)) i)) m) =
        base (wireHMsg (S54.widen (S54.lineG (S54.seedOf (pm m)) i)) m) := by
    rw [PkG.refresh_msg,SignU.widen_saltAt]
  obtain ⟨hd,ha⟩ := decKey_iff.mp (first_at _ first)
  rw [hsig]
  refine ⟨st.addSig (m, saltAt (saltSeed (pm m)) j, g), ?_, ?_⟩
  · rw [fixed_detSign,signV]
    simp only [he,dK,first,Option.map_some,signDone,hsig']
  have hi' := hi.log_mono (log' := log ++ [⟨m, some sig⟩]) fun e he => List.mem_append_left _ he
  unfold DetSt.addSig
  split_ifs with hmem
  · exact hi'
  refine ⟨fun x hx => ?_, fun ch hch => ?_⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · refine ⟨⟨ha, ?_⟩, ⟨m, some sig⟩, List.mem_append_right _ (List.mem_singleton.2 rfl), rfl, congrArg some hsig'⟩
      dsimp only
      rw [PlantU.hMsg,SignU.widen_saltAt]; exact hd
    · exact hi'.sigs x hx
  · obtain ⟨c1, c2, c3, c4⟩ := hi.checks ch hch
    exact ⟨c1, c2, fun g hg => List.mem_cons_of_mem _ (c3 g hg), c4⟩

omit hpa in
/-- Signing starts with the PRF calls of the top tree. -/
theorem calls_sign_pos (h : Hash) (sk : SecretKey) (m : Message) : 1 ≤ calls h (PairedVerify.NewRow.signEncoded encodeSig sk m) := by
  exact le_trans (by decide : 1 ≤ Security.Q_KEYGEN) (J6.calls_idealProgram_sign_ge h sk m)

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
    (hT : TreesOk w.vals w.sr) (hall : ∀ m, (evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (PairedVerify.NewRow.signEncoded encodeSig w.key m)).isSome)
    (hK : ∀ x, Q < x.2 ∨ LIFETIME < x.1.2.length → Pr[= true | K x] = 0) (hbad : ∀ o st, Struck w raw st → Pr[E | kD (o, st)] = 1)
    (hend : ∀ a log u rem srem st, DetInv (planted w.key (w.tab pa pm raw) base) (refresh w base) w raw log st → Q ≤ u + rem →
      Pr[= true | K ((a, log), u)] ≤ Pr[E | kD (some (a, rem, srem), st)]) (p : OracleComp (World + SigningSpec Sizes69) α) :
    ∀ log u rem srem st, DetInv (planted w.key (w.tab pa pm raw) base) (refresh w base) w raw log st → Q ≤ u + rem → LIFETIME ≤ log.length + srem →
      Pr[= true | realK (planted w.key (w.tab pa pm raw) base) w.key K p log u] ≤ Pr[E | simulateQ (fixed (refresh w base)) (detRun w pm raw p rem srem st) >>= kD] := by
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
  rcases openAns w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q with _ | a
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
    DetInv (planted w.key (w.tab pa pm raw) base) (refresh w base) w raw log st → calls (planted w.key (w.tab pa pm raw) base) V ≤ rem →
    ∃ o st', simulateQ (fixed (refresh w base)) (detRun w pm raw (asForger V >>= fun _ => pure ()) rem srem st) = pure (o, st') ∧ More st st' ∧
      (Struck w raw st' ∨ DetInv (planted w.key (w.tab pa pm raw) base) (refresh w base) w raw log st' ∧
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
    · obtain ⟨o, st', e', hm'⟩ := forger_more (w := w) (pm := pm) (raw := raw) (base := refresh w base) (k (callV w raw (refresh w base) st q).1) rem srem (callV w raw (refresh w base) st q).2
      exact ⟨o, st', e', hm.trans hm', .inl (hb.more hm'.checks)⟩
    · rw [h1]
      obtain ⟨o, st', e', hm', hr⟩ := ih (planted w.key (w.tab pa pm raw) base q) (rem := rem) srem h2 (by omega)
      refine ⟨o, st', e', hm.trans hm', hr.imp id fun hr => ⟨hr.1, fun q' hq' => ?_⟩⟩
      rcases List.mem_cons.1 (show q' ∈ q :: asked _ (k (planted w.key (w.tab pa pm raw) base q)) from hq') with rfl | hq'
      exacts [h3.more hm', hr.2 q' hq']
end

end ShrincsGolfCandidate.S2769.Red.PkJ

/-! Fixed-game comparison with refreshed folded leaves. The extraction
law is used only after the real verifier accepts a fresh forgery. -/

namespace ShrincsGolfCandidate.S2769.Red.PkJ

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769.SaltCore
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red ShrincsGolfCandidate.S2769.Red.PkG
open ShrincsGolfCandidate.S2795.Wire (wireHMsg wireHMsg_inj)
open ShrincsGolfCandidate.S2795.Red (asked BIAS gameSk count_lift simulateQ_fixed_lift footprint_lift_subset finite_bitVec256 within within_prob exists_cover sim_liftM)
open ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2795.Budgets (extend tableDraw)
open scoped ENNReal

attribute [local irreducible] PairedVerify.NewRow.signEncoded keygenIdeal PairedVerify.verifyIdeal

noncomputable def verifyAfter (pk : PublicKey) : Option (Forgery Sizes69) → OracleComp (World + SigningSpec Sizes69) Unit
  | none => pure ()
  | some f => asForger (PairedVerify.verifyIdeal pk f.message f.signature) >>= fun _ => pure ()

/-! ### Fixed secrets, fixed hash -/

/-- The real game after the forger. -/
def gameEnd (pk : PublicKey) (x : Option (Forgery Sizes69) × Log) : OracleComp World Bool :=
  match x.1 with
  | none => pure false
  | some f => liftM (checkForgery (sizes := Sizes69) Red.pairedProgram pk x.2 f) >>= fun b => pure (decide x.2.WithinLifetime && b)

/-- State the final boolean test for an arbitrary verifier to avoid
reducing the concrete decoder during kernel checking. -/
private def checked (p : OracleComp HashSpec Bool) (b : Bool) : OracleComp HashSpec Bool :=
  ((fun ok => if ok then some () else none) <$> p : OracleComp HashSpec (Option Unit)) >>=
    fun o => pure (o.isSome && b)

private theorem checked_end (h : Hash) (Q u : Nat) (p : OracleComp HashSpec Bool)
    (a b : Bool) :
    runFixed h ((liftM (checked p b) : OracleComp World Bool) >>= fun r => pure (a && r)) u >>= within Q =
      pure (decide ((a = true ∧ evalWithAnswerFn h p = true ∧ b = true) ∧ u + calls h p ≤ Q)) := by
  have e1 : evalWithAnswerFn h (checked p b) = (evalWithAnswerFn h p && b) := by
    unfold checked
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_map, evalWithAnswerFn_pure]
    cases evalWithAnswerFn h p <;> rfl
  have e2 : calls h (checked p b) = calls h p := by
    unfold checked
    rw [calls_bind, calls_map]; rfl
  rw [runFixed_bind, runFixed_liftM, e1, e2]
  generalize evalWithAnswerFn h p = ok
  generalize u + calls h p = n
  refine (congrArg (· >>= within Q) (pure_bind _ _)).trans ((pure_bind _ _).trans ?_)
  unfold within
  congr 1
  simp only [Bool.and_eq_true]

/-- What the real game does after the forger, in closed form. -/
theorem end_eq (h : Hash) (pk : PublicKey) (Q : Nat) (f : Forgery Sizes69) (log : Log) (u : Nat) :
    runFixed h (gameEnd pk (some f, log)) u >>= within Q = pure (decide ((log.length ≤ LIFETIME ∧ evalWithAnswerFn h (PairedVerify.verifyIdeal pk f.message f.signature) = true ∧
      ¬ log.Contains f.message f.signature) ∧ u + calls h (PairedVerify.verifyIdeal pk f.message f.signature) ≤ Q)) := by
  have hh := checked_end h Q u (PairedVerify.verifyIdeal pk f.message f.signature)
    (decide log.WithinLifetime) (decide (¬ log.Contains f.message f.signature))
  simp only [decide_eq_true_eq] at hh
  exact hh

/-- Calls of the message hash are never open. -/
theorem openAns_hMsg {w : Plant} {raw : CtrTab} {sd : List S2769.PairedVerify.Item} {sw : Words} {q : Query} {a : MRVal × Message} (h : hMsgFrameM q = some a) :
    openAns w raw sd sw q = none := by
  have ht := queryTag_of_hMsgFrameM h
  obtain ⟨n1,n2,n3⟩ := PkG.no_circuit (show S2795.Wire.queryTag q ≠ S2795.TAG_CIRCUIT by rw [ht]; decide)
  have n4 : wotsFrame q = none := Option.eq_none_iff_forall_ne_some.2 fun a ha => by
    rw [← (S2795.Red.decodeBy_spec ha).2, tag_wots] at ht; exact absurd ht (by decide)
  have n5 : guardFrame q = none := Option.eq_none_iff_forall_ne_some.2 fun g hg => by
    rw [← (S2795.Red.decodeBy_spec hg).2,g.physical,PkACD.queryTag_siteQuery] at ht
    exact absurd ht (by decide)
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
    Pr[Average.wins w raw | detEnd w pm raw base pk (o, st)] = 1 := by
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
theorem end_le (hT : TreesOk w.vals w.sr) (Q : Nat) (a : Option (Forgery Sizes69)) (log : Log) (u rem srem : Nat) (st : DetSt)
    (hi : DetInv (planted w.key (w.tab pa pm raw) base) (refresh w base) w raw log st) (hu : Q ≤ u + rem) :
    Pr[= true | runFixed (planted w.key (w.tab pa pm raw) base) (gameEnd w.pk (a, log)) u >>= within Q] ≤
      Pr[Average.wins w raw | detEnd w pm raw (refresh w base) w.pk (some (a, rem, srem), st)] := by
  rcases a with _ | f
  · change Pr[= true | pure (false, u) >>= within Q] ≤ _
    simp [within]
  rw [end_eq]
  by_cases hw : (log.length ≤ LIFETIME ∧ evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (PairedVerify.verifyIdeal w.pk f.message f.signature) = true ∧
      ¬ log.Contains f.message f.signature) ∧ u + calls (planted w.key (w.tab pa pm raw) base) (PairedVerify.verifyIdeal w.pk f.message f.signature) ≤ Q
  swap
  · rw [decide_eq_false hw]; simp
  obtain ⟨⟨-, hver, hnew⟩, hc⟩ := hw
  refine probOutput_le_one.trans (le_of_eq (Eq.symm ?_))
  obtain ⟨o, st', e, hm, hr⟩ := verify_step (α := Bool) hpa (PairedVerify.verifyIdeal w.pk f.message f.signature) srem hi (rem := rem) (by omega)
  have e2 : detEnd w pm raw (refresh w base) w.pk (some (some f, rem, srem), st) = pure st' := by
    change Prod.snd <$> simulateQ (fixed (refresh w base)) (detRun w pm raw (asForger _ >>= fun _ => pure ()) rem srem st) = _
    rw [e, map_pure]
  have hwin : Average.wins w raw st' := by
    rcases hr with hb | ⟨hi', hk⟩
    · exact .inl (.inl (.inl hb))
    rcases extract UBind.binding hpa pm base hT st'.sigs st'.checks f.message f.signature (fun x hx => (hi'.sigs x hx).1) (fun ch hch => (hi'.checks ch hch).2) hver
      (fun x hx e => hnew (by rw [← (Prod.mk.inj e).1, ← (Prod.mk.inj e).2]; exact (hi'.sigs x hx).2))
      (fun q hq => (hk q hq).imp id fun a => a.imp (fun ⟨r, m, e, _⟩ => by rw [e, hMsgFrameM_wireHMsg]; rfl) fun a => a.2) with h1 | ⟨r, g, hcan, hq, hd, hcov, hal, hn⟩
    · exact .inl h1
    · refine .inr ⟨(r, f.message, planted w.key (w.tab pa pm raw) base (wireHMsg (widen r) f.message)), ?_, hcan, g, hd, hal, hcov, hn⟩
      rcases hk _ hq with a | ⟨r', m', e, a⟩ | ⟨a, -⟩
      · rw [openAns_hMsg (hMsgFrameM_wireHMsg _ _)] at a; cases a
      · obtain ⟨e1, rfl⟩ := wireHMsg_inj e; obtain rfl := widen_inj e1; exact a
      · rw [hMsgFrameM_wireHMsg] at a; cases a
  rw [e2]; simp [hwin]

/-- **Fixed secrets, fixed hash.** -/
theorem compare (hT : TreesOk w.vals w.sr) (Q : Nat) (adv : Adversary Sizes69) (hall : ∀ m, (evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (PairedVerify.NewRow.signEncoded encodeSig w.key m)).isSome) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | simulateQ (fixed (planted w.key (w.tab pa pm raw) base)) (count (gameSk (sizes := Sizes69) Red.pairedProgram adv w.key) 0)] ≤
      Pr[Average.wins w raw | simulateQ (fixed (refresh w base)) (detGame w pm raw Q adv)] := by
  have hpk : evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (Red.pairedProgram .keygen w.key) = some w.pk := by
    change evalWithAnswerFn _ (some <$> keygenIdeal w.key) = _
    rw [evalWithAnswerFn_map, Red.eval_keygen_planted,Plant.tab_vals hpa]; rfl
  have e : runFixed (planted w.key (w.tab pa pm raw) base) (gameSk (sizes := Sizes69) Red.pairedProgram adv w.key) 0 >>= within Q =
      realK (planted w.key (w.tab pa pm raw) base) w.key (fun x => runFixed (planted w.key (w.tab pa pm raw) base) (gameEnd w.pk x.1) x.2 >>= within Q)
        (adv w.pk) [] (0 + calls (planted w.key (w.tab pa pm raw) base) (Red.pairedProgram .keygen w.key)) := by
    unfold gameSk realK
    rw [runFixed_bind, runFixed_liftM, hpk, pure_bind]
    dsimp only
    rw [runFixed_bind, bind_assoc]
    refine bind_congr fun r => ?_
    obtain ⟨⟨_ | f, log⟩, n⟩ := r <;> rfl
  rw [← within_prob]
  change Pr[= true | runFixed _ _ 0 >>= within Q] ≤ _
  rw [e, detGame_eq]
  let H := planted w.key (w.tab pa pm raw) base
  let K := fun x : (Option (Forgery Sizes69) × Log) × Nat =>
    runFixed H (gameEnd w.pk x.1) x.2 >>= within Q
  refine interact_le (Q := Q) (K := K) (kD := detEnd w pm raw (refresh w base) w.pk) (E := Average.wins w raw)
    hpa hT hall (fun x hx => ?_) (detEnd_bad w.pk) (end_le hpa hT Q)
    (adv w.pk) [] (0 + calls H (Red.pairedProgram .keygen w.key)) Q LIFETIME ⟨[],[],[]⟩
    ⟨fun _ hx => (nomatch hx), fun _ hx => (nomatch hx)⟩ (Nat.le_add_left _ _) le_rfl
  dsimp only [K,H]
  obtain ⟨⟨_ | f, log⟩, u⟩ := x
  · change Pr[= true | pure (false, u) >>= within Q] = 0
    simp [within]
  · rw [end_eq, decide_eq_false]
    · simp
    · dsimp only at hx; omega
end

/-- The signer and verifier use the planted oracle. The detached game
receives the unused canonical leaf answers from the same plant. -/
theorem game_le : RefreshedGame refresh :=
  fun _ _ _ _ _ hpa => compare hpa

end ShrincsGolfCandidate.S2769.Red.PkJ

namespace ShrincsGolfCandidate.S2769.Red.PkJ.Exchange
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769 S2769.Red S2769.Scheme S2769.SaltCore
open S2795.Budgets (OnlyQueries extend tableDraw)
open S2795.Wire
open S2795.Scheme (evalWithAnswerFn_hQuery)
open S2795.Red (simulateQ_fixed_congr)
open S2769.BudU (tkl adr_circ)
open S2795.Transfer
open scoped ENNReal
noncomputable section
open Classical

section
/-- For a fixed finite set of addresses, exchange the answers outside
the search tape with the corresponding cells in the detached table. -/
def replace (w : Plant) (g : Leak.LeafDraw) : Plant :=
  { w with av := fun s => if Examined w s then w.av s else g s }

variable (w : Plant) (g : Leak.LeafDraw)
local notation "b" => replace w g

theorem vals : (b).vals = Leak.refresh w.vals (b).av := by
  have he : (Leak.refresh w.vals (b).av).av = (b).av := by
    funext s
    cases s <;> first | exact (if_pos trivial).symm | rfl
  change _ = CircuitVals.mk _ _ (Leak.refresh w.vals (b).av).av
  rw [he]; rfl

theorem on_tape {α : Type} {P : Query → Prop} {a c : Memo.Fixed} (f : Nat → Memo.Raw)
    (p : OracleComp HashSpec α) (ks : List Query) (hp : OnlyQueries P p)
    (eq : ∀ q ∈ (Memo.run a f p ks).tape, P q → c q = a q) :
    Memo.run c f p ks = Memo.run a f p ks := by
  induction p using OracleComp.inductionOn generalizing ks with
  | pure => rfl
  | query_bind q k ih =>
    change P q ∧ ∀ x, OnlyQueries P (k x) at hp
    erw [Memo.query] at eq
    erw [Memo.query,Memo.query]
    dsimp only at eq ⊢
    have e := eq q List.mem_cons_self hp.1
    have h1 : Memo.answer c f ks q = Memo.answer a f ks q := by rw [Memo.answer,Memo.answer,e]
    have h2 : Memo.insert c ks q = Memo.insert a ks q := by rw [Memo.insert,Memo.insert,e]
    rw [h1,h2,ih _ _ (hp.2 _) (fun r hr => eq _ (List.mem_cons_of_mem _ hr))]

theorem run (t : STree) : treeRun (b).vals ((b).sr t) t = treeRun w.vals (w.sr t) t := by
  rw [vals,treeRun,treeRun,refresh_prog]
  refine on_tape _ _ _ (Unsent4.program w.vals t) ?_
  intro q hq ht
  rw [Leak.slot_eq,PkF.slot_raw]
  cases hs : Leak.slot w.vals q with
  | none => rfl
  | some s =>
    obtain ⟨l,tr,lf,n,rfl⟩ := Red.slot_leaf hs
    obtain rfl := slot_tree ht hs
    have hm : Examined w (.htLeaf l tr lf n) := by
      rw [Examined,Leak.slot_key hs]
      exact hq
    exact congrArg some (if_pos hm)

theorem examined (s : Site) : Examined (b) s = Examined w s := by
  cases s <;> simp only [Examined]
  rw [run,canonicalQuery,canonicalQuery,vals,Leak.refresh_parents]

theorem pair (t : STree) : pairA (b).vals ((b).sr t) t = pairA w.vals (w.sr t) t :=
  congrArg Memo.Run.out (run w g t)

theorem calls (t : STree) : callsOf (b).vals ((b).sr t) t = callsOf w.vals (w.sr t) t :=
  congrArg Memo.Run.keys (run w g t)

theorem readAt (t q) : (b).readAt t q = w.readAt t q := by
  rw [Plant.readAt,Plant.readAt,calls]
  rfl

theorem words (raw) : wordsOf (b).vals (b).sr raw = wordsOf w.vals w.sr raw := by
  funext f
  simp only [wordsOf,PkG.word_read,topA,pair,readAt]

theorem top : pairOf (b).vals ((b).sr topTree) topTree = pairOf w.vals (w.sr topTree) topTree := by
  rw [← pairA_none up_top,← pairA_none up_top,pair]

theorem root : rootPair (b).vals (b).sr = rootPair w.vals w.sr := by
  simp only [rootPair,topPair,top]

theorem carry : l3CarryOf (b).vals (b).sr = l3CarryOf w.vals w.sr := by
  unfold l3CarryOf; rw [top]

theorem selected (t k i) : (b).selected t k i = w.selected t k i := by
  simp only [Plant.selected,chosenA,pair]

theorem input (t k i) : (b).input t k i = w.input t k i := by
  rw [Plant.input,Plant.input,selected,vals]
  refine congrArg _ (PkE.SameSearch.made_congr _ _ _ _ _ ?_)
  intro u e
  obtain ⟨p,rfl,hi,_,rfl⟩ := PkE.inputs_cases e
  rfl

theorem off_leaf (p : PosN) (q : Query) (hq : tkl q % 4096 ≠ 256) :
    (b).searchHash (.fts p) q = w.searchHash (.fts p) q := by
  have hn : ∀ v, fixedLeaf v q = none := by
    intro v
    unfold fixedLeaf
    split
    · rename_i l tr lf n xs hf
      have hh := (adr_circ 1 (by decide) 1 l.val tr.val lf.val 0 n.val xs).1
      rw [← (S2795.Red.decodeBy_spec hf).2] at hq
      dsimp only [siteQuery,Fold.wireFoldLeaf] at hq
      rw [hh] at hq
      omega
    · rfl
  rw [Plant.searchHash,Plant.searchHash,calls,Memo.oracle,Memo.oracle,Memo.answer,Memo.answer,hn,hn]
  rfl

theorem start (p : PosN) (k i) : (b).start (.fts p) k i = w.start (.fts p) k i := by
  rw [Plant.start,Plant.start,input]
  refine congrArg (fun f => Option.map f _) ?_
  funext x
  obtain ⟨n,a,y⟩ := x
  dsimp only
  apply congrArg chainNodeOf
  apply off_leaf
  have hh := (PkACD.node_inside ⟨.fts p,k,i,n,a,y⟩).1
  change ((tkl ((STree.fts p).ask k i n a y) = _ ∧ _ ∨ _ ∧ _) ∨ _) at hh
  simp only [NodeCall.q] at hh
  omega

theorem chain (p : PosN) (o d i : Nat) : ∀ n k x,
    evalWithAnswerFn ((b).searchHash (.fts p)) (ftsChainM p.val 0 o d i k n x) =
    evalWithAnswerFn (w.searchHash (.fts p)) (ftsChainM p.val 0 o d i k n x)
  | 0,_,_ => by rw [ftsChainM,evalWithAnswerFn_pure,evalWithAnswerFn_pure]
  | n+1,k,x => by
    have hh : tkl (wireBgsGuard p.val 0 o d i k x) = 768 :=
      (adr_circ 1 (by decide) _ _ _ _ _ _ _).1.trans (by rfl)
    rw [ftsChainM,evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,
      evalWithAnswerFn_hQuery,off_leaf w g _ _ (by rw [hh];decide),chain p o d i n]

theorem guard (p o d i st) : (b).guardAt p o d i st = w.guardAt p o d i st := by
  simp only [Plant.guardAt,start,chain]

theorem early (ds ws c) : EarlyNode ds ws c (b) = EarlyNode ds ws c w := by
  have e : (b).input = w.input := funext fun _ => funext fun _ => funext fun _ => input w g _ _ _
  unfold EarlyNode
  rw [calls,e]

theorem hit (c : NodeCall) (y) : HitNode c y (b) = HitNode c y w := by
  obtain ⟨t,k,i,n,a,z⟩ := c
  cases t <;> simp only [HitNode,start,selected]

theorem merge (p r o i) :
    labelNode (Leak.refresh w.vals (b).av) (.inr (.bgsMerge p r o i)) =
    labelNode w.vals (.inr (.bgsMerge p r o i)) := by
  simp only [labelNode,siteValue,Site.sources]
  split_ifs <;> rfl

theorem edge (p r o d i st hs) :
    labelNode (b).vals (edgeLabel p r o d i st hs) =
    labelNode w.vals (edgeLabel p r o d i st hs) := by
  rw [vals]
  cases st with
  | zero => erw [edgeLabel.eq_def]; split_ifs <;> first | rfl | exact merge w g _ _ _ _
  | succ => rfl

theorem parent (s : Site) (u : Label) (hu : u ∈ parents s) :
    labelNode (b).vals u = labelNode w.vals u := by
  rw [vals]
  cases s with
  | bgsGuard _ _ _ st =>
    obtain rfl := List.mem_singleton.mp hu
    obtain ⟨_ | n,_⟩ := st <;> rfl
  | bgsMerge | bgsNode =>
    rcases List.mem_cons.mp hu with rfl | h
    · rfl
    · obtain rfl := List.mem_singleton.mp h; rfl
  | bgsEdge =>
    obtain rfl := List.mem_singleton.mp hu
    rw [← vals,edge]
  | htF =>
    rcases List.mem_cons.mp hu with rfl | h
    · exact Leak.refresh_chain ..
    split at h
    · cases h
    rw [foldEnds] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact Leak.refresh_chain ..
    split at h
    · cases h
    · obtain rfl := List.mem_singleton.mp h
      exact Leak.refresh_chain ..
  | htLeaf =>
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
    exact Leak.refresh_chain ..

theorem hidden (ds ws s xs) : HiddenMatch (b).vals ds ws s xs = HiddenMatch w.vals ds ws s xs := by
  unfold HiddenMatch
  apply propext
  refine and_congr Iff.rfl ?_
  exact ⟨fun h i u he hn => by rw [← parent w g s u (List.mem_of_getElem? he)]; exact h i u he hn,
    fun h i u he hn => by rw [parent w g s u (List.mem_of_getElem? he)]; exact h i u he hn⟩

theorem output (s : Site) (y) : s.output y (b) = s.output y w := by
  cases s with
  | htLeaf => simp only [Site.output,selected]
  | bgsMerge => simp only [Site.output]; rw [vals,merge]
  | _ => simp only [Site.output]; rw [vals]; rfl

theorem bad (T ds ws q y) : queryBad T ds ws q y (b) = queryBad T ds ws q y w := by
  have he (f) : parentCarry (b).vals (b).sr f = parentCarry w.vals w.sr f := by
    simp only [parentCarry,pair]
  have hg (a : GuardRead) : a.bad ds y (b) = a.bad ds y w := by simp only [GuardRead.bad,guard]
  unfold queryBad
  rcases frame q with _ | ⟨s,xs⟩
  swap
  · exact congrArg₂ Or (hidden w g _ _ _ _) (output w g _ _)
  cases nodeFrame q with
  | some c => exact congrArg₂ Or (early w g _ _ _) (hit w g _ _)
  | none =>
    rcases rootFrame q with _ | _
    swap; · rfl
    rcases prfAny q with _ | ⟨_,_⟩
    swap; · rfl
    rcases S2795.Red.prfMsgFrame q with _ | ⟨_,_⟩
    swap; · rfl
    rcases wotsFrame q with _ | ⟨f,c,x,z⟩ <;> simp only [EarlyMsg,calls,he,hg]

theorem synthetic (cs) : SynHit (b) cs = SynHit w cs := by
  have he (s a z : Site) (hs : s.sources = some (a,z)) :
      labelNode (b).vals (.inr s) = labelNode w.vals (.inr s) := by
    rw [vals]
    cases s <;> try cases hs
    exact merge w g _ _ _ _
  apply propext
  constructor <;> rintro ⟨s,a,z,tp,hs,h⟩ <;> refine ⟨s,a,z,tp,hs,?_⟩
  · rwa [he s a z hs] at h
  · rwa [he s a z hs]

theorem wins (raw) : Average.wins (b) raw = Average.wins w raw := by
  funext st
  simp only [Average.wins,J6.strike,Struck,Check.bad,HWin,words,bad,carry,synthetic]
  rfl

theorem edgeOut_eq (x r d) : edgeOut (b) x r d = edgeOut w x r d := by
  unfold edgeOut staticEdge
  split_ifs <;> simp only [guard,edge]

theorem guardVal_eq (p o i st) : guardVal (b).vals p o i st = guardVal w.vals p o i st := by
  rw [vals]
  unfold guardVal
  split <;> cases st <;> rfl

theorem fts (x) : ftsOut (b) x = ftsOut w x := by
  have he : edgeOut (b) x = edgeOut w x := funext fun _ => funext fun _ => edgeOut_eq w g x _ _
  simp only [ftsOut,selected,guardVal_eq,input,he]

theorem layer (f x) : layerOut (b) f x = layerOut w f x := by
  simp only [layerOut,pair]
  rw [vals]
  simp only [Leak.refresh_chain]

theorem sig (W r x) : sigOf (b) W r x = sigOf w W r x := by
  simp only [sigOf,fts,layer]

theorem sign (pm raw st m) : detSign (b) pm raw st m = detSign w pm raw st m := by
  have he : signDone (b) raw st m = signDone w raw st m := by
    funext x
    rcases x with _ | ⟨r,x⟩
    · rfl
    · rw [signDone,signDone,words,sig]
  rw [detSign,detSign,words,carry,he]

theorem labels (s) :
    (parents s).map (labelNode (b).vals) = (parents s).map (labelNode w.vals) :=
  List.map_congr_left (parent w g s)

theorem canon (s) : canonicalQuery (b).vals s = canonicalQuery w.vals s := by
  rw [canonicalQuery,canonicalQuery,labels]

theorem unused_eq (q) : unused (b) q = unused w q := by
  rcases he : frame q with _ | ⟨s,xs⟩
  · simp only [unused,he]
  · simp only [unused,he]
    rw [labels,examined]

theorem answers (raw sd sw q) : openAns (b) raw sd sw q = openAns w raw sd sw q := by
  rcases he : frame q with _ | ⟨s,xs⟩
  swap
  · simp only [openAns,he]
    rw [labels,examined]
    split
    · rename_i h
      exact congrArg some (if_pos h.2.2)
    · rfl
  have hh (f) : parentCarry (b).vals (b).sr f = parentCarry w.vals w.sr f := by
    simp only [parentCarry,pair]
  have hg (a : GuardRead) : a.hidden sd (b) = a.hidden sd w := by simp only [GuardRead.hidden,guard]
  have hor (t v) : openRead (b) t q v = openRead w t q v := by rw [openRead,openRead,readAt]
  simp only [openAns,he,root,hh,hor,early,hg]
  rfl

theorem call (raw st q) : detCall (b) raw st q = detCall w raw st q := by
  rw [detCall,detCall,words,answers]

theorem detached (pm raw) {α : Type} (p : OracleComp (World + SigningSpec Sizes69) α) :
    ∀ rem srem st, detRun (b) pm raw p rem srem st =
      detRun w pm raw p rem srem st := by
  induction p using OracleComp.inductionOn with
  | pure => intros; rw [detRun_pure,detRun_pure]
  | query_bind q k ih =>
    intro rem srem st
    rcases q with (c | q) | m
    · rw [detRun_coin,detRun_coin]
      exact bind_congr fun x => ih x _ _ _
    · cases rem with
      | zero => rw [detRun_hash_zero,detRun_hash_zero]
      | succ rem =>
        rw [detRun_hash,detRun_hash,call]
        exact bind_congr fun x => ih _ _ _ _
    · cases rem with
      | zero => simp only [detRun_sign_stop _ _ _ _ _ _ _ _ (.inl rfl)]
      | succ rem =>
        cases srem with
        | zero => simp only [detRun_sign_stop _ _ _ _ _ _ _ _ (.inr rfl)]
        | succ srem =>
          rw [detRun_sign,detRun_sign,sign]
          exact bind_congr fun x => ih _ _ _ _

theorem game (pm raw Q adv) :
    detGame (b) pm raw Q adv = detGame w pm raw Q adv := by
  have he : (b).pk = w.pk := by rw [Plant.pk,Plant.pk,root]; rfl
  rw [detGame,detGame,he,detached]

end

section
abbrev Cell (D : Finset Query) := D → BitVec 256

variable {D : Finset Query}

def pull (w : Plant) (z : Cell D) (s : Site) : BitVec 256 :=
  if h : canonicalQuery w.vals s ∈ D then z ⟨_,h⟩ else w.av s

def put (w : Plant) (z : Cell D) : Cell D := fun q =>
  refresh w (extend D ∅ z) q.val

theorem put_at (w : Plant) (z : Cell D) (q : D) :
    put w z q = ((unused w q.val).map w.av).getD (z q) := by
  simp [put,refresh,extend,q.property]

theorem back_plant (w : Plant) (z : Cell D) :
    let a := replace w (pull w z)
    replace a (pull a (put w z)) = w := by
  intro a
  have he : (replace a (pull a (put w z))).av = w.av := by
    funext s
    change (if Examined a s then a.av s else pull a (put w z) s) = w.av s
    rw [examined]
    by_cases h : Examined w s
    · rw [if_pos h]
      exact if_pos h
    rw [if_neg h,pull]
    have hc : canonicalQuery a.vals s = canonicalQuery w.vals s := canon ..
    split
    · rename_i hD
      rw [put_at]
      dsimp only
      rw [show unused w (canonicalQuery a.vals s) = some s by rw [hc,PkG.unused_eq w s h]]
      rfl
    · rename_i hD
      rw [hc] at hD
      change (if Examined w s then w.av s else pull w z s) = _
      rw [if_neg h,pull,dif_neg hD]
  change Plant.mk w.key w.draws w.co (replace a (pull a (put w z))).av w.sr w.rt = w
  rw [he]

theorem back_cells (w : Plant) (z : Cell D) :
    put (replace w (pull w z)) (put w z) = z := by
  funext q
  rw [put_at,unused_eq,put_at]
  cases hu : unused w q.val with
  | none => rfl
  | some s =>
    obtain ⟨he,hm,_⟩ := PkG.unused_spec hu
    change (if Examined w s then w.av s else pull w z s) = z q
    rw [if_neg hm,pull,dif_pos (he.symm ▸ q.property)]
    exact congrArg z (Subtype.ext he)

def swap (D : Finset Query) : (Plant × Cell D) ≃ (Plant × Cell D) :=
  Function.Involutive.toPerm
    (fun p => (replace p.1 (pull p.1 p.2),put p.1 p.2))
    (fun p => Prod.ext (back_plant p.1 p.2) (back_cells p.1 p.2))

theorem swap_average (D : Finset Query) (F : Plant → Cell D → ℝ≥0∞) :
    (expectedValue ($ᵗ Plant) fun w => expectedValue (tableDraw D) fun z =>
      F (replace w (pull w z)) (put w z)) =
    (expectedValue ($ᵗ Plant) fun w => expectedValue (tableDraw D) (F w)) := by
  let _ : SampleableType (Cell D) := S2795.Budgets.tableSampler D
  let _ : SampleableType (Plant × Cell D) := S2795.Red.finSampler _
  have he := S2795.Red.Gen.ev_equiv (swap D) (fun x => F x.1 x.2)
  rw [S2795.Red.Gen.ev_prod,S2795.Red.Gen.ev_prod] at he
  exact he

/-- Only cells in D are exchanged. Agreement on the footprint suffices
even when the unused canonical addresses extend far beyond D. -/
theorem law (D : Finset Query) (pm : MsgTab) (raw : CtrTab) (Q : Nat) (adv : Adversary Sizes69)
    (hd : ∀ w, footprint (detGame w pm raw Q adv) ⊆ D) :
    (expectedValue ($ᵗ Plant) fun w => expectedValue (tableDraw D) fun z =>
      Pr[Average.wins w raw | simulateQ (fixed (refresh w (extend D ∅ z)))
        (detGame w pm raw Q adv)]) =
    (expectedValue ($ᵗ Plant) fun w => expectedValue (tableDraw D) fun z =>
      Pr[Average.wins w raw | simulateQ (fixed (extend D ∅ z))
        (detGame w pm raw Q adv)]) := by
  refine Eq.trans ?_ (swap_average D fun w z =>
    Pr[Average.wins w raw | simulateQ (fixed (extend D ∅ z)) (detGame w pm raw Q adv)])
  congr 1
  funext w
  congr 1
  funext z
  rw [wins,game]
  refine congrArg (fun p => Pr[Average.wins w raw | p]) (simulateQ_fixed_congr _ fun q hq => ?_)
  have hm := hd w hq
  have he : extend D ∅ (put w z) q = put w z ⟨_,hm⟩ := by simp [extend,hm]
  rw [he]
  rfl

end

end
end ShrincsGolfCandidate.S2769.Red.PkJ.Exchange

namespace ShrincsGolfCandidate.S2769.Red.PkJ

theorem refresh_law : RefreshLaw refresh := Exchange.law

theorem reduction : J6.RealBound openAns :=
  reduction_of_refresh refresh refresh_law game_le

end ShrincsGolfCandidate.S2769.Red.PkJ

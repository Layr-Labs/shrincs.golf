import ShrincsGolfCandidate.Match.RedBillDet6
import ShrincsGolfCandidate.Match.RedBillDet7
import ShrincsGolfCandidate.Match.RedPkD2
import ShrincsGolfCandidate.S2795.RedDetMain

/-! Average the fixed-table game comparison after testing the signer
on all messages. Pay for a failed signer outside the planting bias. -/
namespace ShrincsGolfCandidate.S2769.Red
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Security (ofQ)
open ShrincsGolfCandidate.S2795.Red (BIAS gameSk count_lift simulateQ_fixed_lift footprint_lift_subset finite_bitVec256 exists_cover sim_liftM)
open ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2795.Budgets (extend tableDraw)
open scoped ENNReal

attribute [local irreducible] signIdeal keygenIdeal verifyIdeal

namespace Average

def wins (w : Plant) (raw : CtrTab) (st : DetSt) := J8.strike (w,raw,st)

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

/-- Add the signer test after the real game. -/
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

open Average

def GameBound : Prop :=
  ∀ (w : Plant) (pa : PrfTab) (pm : MsgTab) (raw : CtrTab) (base : Hash),
    pa ∈ support (prfGiven w) → TreesOk w.vals w.sr → ∀ (Q : Nat) (adv : Adversary Sizes69),
    (∀ m, (evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signIdeal w.key m)).isSome) →
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | simulateQ (fixed (planted w.key (w.tab pa pm raw) base))
      (count (gameSk (sizes := Sizes69) Red.idealProgram adv w.key) 0)] ≤
      Pr[wins w raw | simulateQ (fixed base) (detGame w pm raw Q adv)]

section
variable (game_le : GameBound)
include game_le

theorem real_le_det (adv : Adversary Sizes69) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
      BIAS * (Pr[J8.strike | detExp Q adv] + ofQ (33 / 10 / 2^130)) + ofQ (1 / 2^128) := by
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
  refine (real_le_planted (gameAll adv) (D1 ∪ D2) (fun sk => (h1 sk).trans Finset.subset_union_left) _).trans (mul_le_mul' le_rfl ?_)
  have hd : ∀ w pm raw, Pr[wins w raw | (simulateQ shared (detGame w pm raw Q adv)).run' ∅] =
      expectedValue (tableDraw (D1 ∪ D2)) fun g => Pr[wins w raw | simulateQ (fixed (extend (D1 ∪ D2) ∅ g)) (detGame w pm raw Q adv)] := fun w pm raw => by
    rw [← probEvent_evalSPMF, shared_eager _ (D1 ∪ D2) ((h2 (w, pm, raw)).trans Finset.subset_union_right), probEvent_evalSPMF, probEvent_bind_eq_expectedValue]
  have hx : Pr[J8.strike | detExp Q adv] = expectedValue ($ᵗ Plant) fun w => expectedValue ($ᵗ MsgTab) fun pm =>
      expectedValue ($ᵗ CtrTab) fun raw => Pr[wins w raw | (simulateQ shared (detGame w pm raw Q adv)).run' ∅] := by
    unfold detExp
    simp only [probEvent_bind_eq_expectedValue]
    congr 1; funext w; congr 1; funext pm; congr 1; funext raw
    rw [probEvent_eq_tsum_ite, expectedValue_def]
    refine tsum_congr fun st => ?_
    by_cases hs : J8.strike (w,raw,st) <;> simp [wins,hs]
  have hf : expectedValue ($ᵗ Plant) (fun w => if TreesOk w.vals w.sr then 0 else 1) ≤ ofQ (33 / 10 / 2 ^ 130) := by
    refine le_trans (le_of_eq ?_) trees_fail
    rw [J8.R1.prob_eq_ev]; congr 1; funext w; split_ifs <;> rfl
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
  rw [hd]
  refine expectedValue_mono _ fun g => ?_
  rw [sim_gameAll, probEvent_map]
  by_cases hb : evalWithAnswerFn (planted w.key (w.tab pa pm raw) (extend (D1 ∪ D2) ∅ g)) (signsAll w.key) = true
  · refine le_trans (probEvent_mono fun r _ hr => hr.1) (game_le w pa pm raw _ hpa hT Q adv ((eval_signsAll _ _).1 hb))
  · refine le_trans (le_of_eq (probEvent_eq_zero_iff.2 fun r _ hr => hb hr.2)) bot_le

theorem reduction : J6.RealBound openAns := real_le_det game_le

end
end ShrincsGolfCandidate.S2769.Red

/-! Average a comparison in which the detached hash is refreshed at
unused HT leaf nonces. The win event is averaged over the *joint*
plant and table draws before paying for tree and signer failure. -/
namespace ShrincsGolfCandidate.S2769.Red
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Security (ofQ)
open ShrincsGolfCandidate.S2795.Red (BIAS gameSk count_lift simulateQ_fixed_lift footprint_lift_subset finite_bitVec256 exists_cover sim_liftM)
open ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2795.Budgets (extend tableDraw)
open scoped ENNReal

attribute [local irreducible] signIdeal keygenIdeal verifyIdeal

open Average
def RefreshedGame (refresh : Plant → Hash → Hash) : Prop :=
  ∀ (w : Plant) (pa : PrfTab) (pm : MsgTab) (raw : CtrTab) (base : Hash),
    pa ∈ support (prfGiven w) → TreesOk w.vals w.sr → ∀ (Q : Nat) (adv : Adversary Sizes69),
    (∀ m, (evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signIdeal w.key m)).isSome) →
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | simulateQ (fixed (planted w.key (w.tab pa pm raw) base))
      (count (gameSk (sizes := Sizes69) Red.idealProgram adv w.key) 0)] ≤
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
    Pr[J8.strike | detExp Q adv] =
      expectedValue ($ᵗ Plant) fun w => expectedValue ($ᵗ MsgTab) fun pm =>
        expectedValue ($ᵗ CtrTab) fun raw => expectedValue (tableDraw D) fun g =>
          Pr[wins w raw | simulateQ (fixed (refresh w (extend D ∅ g))) (detGame w pm raw Q adv)] := by
  classical
  have hx : Pr[J8.strike | detExp Q adv] = expectedValue ($ᵗ Plant) fun w => expectedValue ($ᵗ MsgTab) fun pm =>
      expectedValue ($ᵗ CtrTab) fun raw => Pr[wins w raw | (simulateQ shared (detGame w pm raw Q adv)).run' ∅] := by
    unfold detExp
    simp only [probEvent_bind_eq_expectedValue]
    congr 1; funext w; congr 1; funext pm; congr 1; funext raw
    rw [probEvent_eq_tsum_ite, expectedValue_def]
    refine tsum_congr fun st => ?_
    by_cases hs : J8.strike (w,raw,st) <;> simp [wins,hs]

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
  refine (real_le_planted (gameAll adv) (D1 ∪ D2) (fun sk => (h1 sk).trans Finset.subset_union_left) _).trans (mul_le_mul' le_rfl ?_)
  have hx := det_refresh_average refresh law (D1 ∪ D2) Q adv
    (fun w pm raw => (h2 (w,pm,raw)).trans Finset.subset_union_right)
  have hf : expectedValue ($ᵗ Plant) (fun w => if TreesOk w.vals w.sr then 0 else 1) ≤ ofQ (33 / 10 / 2 ^ 130) := by
    refine le_trans (le_of_eq ?_) trees_fail
    rw [J8.R1.prob_eq_ev]; congr 1; funext w; split_ifs <;> rfl
  change _ ≤ Pr[J8.strike | detExp Q adv] + ofQ (33 / 10 / 2^130)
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

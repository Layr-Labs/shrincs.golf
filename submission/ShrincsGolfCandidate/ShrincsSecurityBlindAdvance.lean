import ShrincsGolfCandidate.ShrincsSecurityBlindAdvanceStep
import ShrincsGolfCandidate.ShrincsSecurityBlindRisk
/-! The advance-query flag is at most the expected sum of advance allowances
on the actual selective-disclosure transcript, averaged over the signing tape. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindAdvance
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsSecurityBlindTape (exec call stamp put)
open ShrincsSecurityBlindAdvanceStep (Invariant risk paid next pending hit support_call keeps loss credit)
open ShrincsSecurityBlindExposure (State initial)
open ShrincsSecurityCircuitLabels (Half)
open ShrincsSecurityExposure (Exposed ExposedProgram)
open ShrincsSecurityDigestLedger (Ledger)
open ShrincsSecurityDomainRates (advanceRate)
open ShrincsSecurityLifetimeTape (sample Row)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
set_option linter.constructorNameAsVariable false

noncomputable def sum {α : Type} (g hi : Half) (key : SecretKey) (charge : Exposed.Domain → Ledger → ENNReal) (p : ExposedProgram α) (s : State) (l : Ledger) : ENNReal :=
  OracleComp.construct (fun _ _ _ => 0) (fun q _ rec s l => charge q l + expectedValue (call g hi key q s) (fun x => rec x.1 x.2 (next q l))) p s l

def flagged {α : Type} (z : α × State) : Prop := z.2.shadow.flagged=true
noncomputable def fee {α : Type} (z : α × State) : ENNReal := (z.2.probes.map advanceRate).sum

private theorem unite {α : Type} (g hi : Half) (key : SecretKey) (p : ExposedProgram α) (s : State) (l : Ledger) (h : Invariant s l) (notBad : s.shadow.flagged=false) :
    Pr[flagged | exec g hi key p s] ≤ sum g hi key risk p s l := by
  classical
  induction p using OracleComp.inductionOn generalizing l s with
  | pure v => simp [flagged,exec,stamp,put,notBad,sum,construct_pure]
  | query_bind q k ih =>
    rw [ShrincsSecurityBlindTape.exec_query,probEvent_bind_eq_expectedValue]; simp only [sum,construct_query_bind]
    refine le_trans ?_ (add_le_add (loss g hi key q s l h) le_rfl)
    rw [←expectedValue_ite_one,←expectedValue_add]; apply expectedValue_mono_of_support
    intro z hz; obtain ⟨hn,hflag⟩ := keeps hi key q s l h z (support_call g hi key q s hz)
    cases hh : hit s q z.1 with
    | true => simp only [if_true]; exact probEvent_le_one.trans le_self_add
    | false => simp only [Bool.false_eq_true,if_false,zero_add]; exact ih z.1 _ _ hn (by simpa only [hh,notBad,Bool.or_false] using hflag)

private theorem amortize {α : Type} (g hi : Half) (key : SecretKey) (p : ExposedProgram α) (s : State) (l : Ledger) :
    sum g hi key risk p s l ≤ sum g hi key (fun q _ => paid q) p s l + pending l := by
  induction p using OracleComp.inductionOn generalizing s l with
  | pure v => simp [sum,construct_pure]
  | query_bind q k ih =>
    simp only [sum,construct_query_bind]
    refine (add_le_add le_rfl (expectedValue_mono (call g hi key q s) (fun z => ih z.1 z.2 (next q l)))).trans ?_
    rw [expectedValue_add,expectedValue_const probFailure_eq_zero]
    exact (add_left_comm _ _ _).le.trans ((add_le_add le_rfl (credit q l)).trans_eq (by ac_rfl))

private theorem accounted {α : Type} (g hi : Half) (key : SecretKey) (p : ExposedProgram α) (s : State) (l : Ledger) :
    expectedValue (exec g hi key p s) fee = sum g hi key (fun q _ => paid q) p s l + (s.probes.map advanceRate).sum := by
  induction p using OracleComp.inductionOn generalizing s l with
  | pure v => simp [sum,construct_pure,exec,stamp,put,fee]
  | query_bind q k ih =>
    rw [ShrincsSecurityBlindTape.exec_query,expectedValue_bind]; simp only [sum,construct_query_bind]
    have he (z : Exposed.Range q × State) (hz : z∈support (call g hi key q s)) : (z.2.probes.map advanceRate).sum=paid q+(s.probes.map advanceRate).sum := by
      rw [(ShrincsSecurityBlindPublicBudget.trace hi key).step q s z (support_call g hi key q s hz)]
      unfold paid ShrincsSecurityExposureBudget.extend; cases ShrincsSecurityExposureBudget.probe q <;> simp
    have e := expectedValue_congr_of_support (mx:=call g hi key q s) (fun z hz => (ih z.1 z.2 (next q l)).trans (congrArg _ (he z hz)))
    rw [e,expectedValue_add,expectedValue_const probFailure_eq_zero]; ac_rfl

theorem online {α : Type} (g hi : Half) (key : SecretKey) (p : ExposedProgram α) :
    Pr[flagged | exec g hi key p (initial [])] ≤ expectedValue (exec g hi key p (initial [])) fee := by
  rw [accounted g hi key p (initial []) []]; rw [show (initial []).probes=[] from rfl]; simp only [List.map_nil,List.sum_nil,add_zero]
  apply (unite g hi key p (initial []) [] ⟨rfl,ShrincsSecurityDigestLedger.empty_covers⟩ rfl).trans
  simpa only [pending,List.length_nil,Nat.cast_zero,zero_mul,add_zero] using amortize g hi key p (initial []) []

private theorem tape {α : Type} (g hi : Half) (key : SecretKey) (p : ExposedProgram α) (n : Nat) :
    let run := fun t => simulateQ (ShrincsSecurityBlindBilling.answer g) ((simulateQ (ShrincsSecurityBlindExposure.handle hi key) p).run (initial t))
    Pr[flagged | sample n >>= run] ≤ expectedValue (sample n >>= run) fee := by
  classical
  dsimp only
  let xx := fun t => simulateQ (ShrincsSecurityBlindBilling.answer g) ((simulateQ (ShrincsSecurityBlindExposure.handle hi key) p).run (initial t))
  have h := evalSPMF_ext_iff.mp (ShrincsSecurityBlindTape.presample g hi key p (initial []) n)
  have hv : (sample n >>= fun t => exec g hi key p (put (initial []) t)) = stamp [] <$> (sample n >>= xx) := by rw [map_bind]; rfl
  rw [hv] at h
  have e : Pr[flagged | stamp [] <$> (sample n >>= xx)] = Pr[flagged | exec g hi key p (put (initial []) [])] := by
    rw [probEvent_eq_tsum_ite,probEvent_eq_tsum_ite]; apply tsum_congr; intro x; rw [h]
  have cost := expectedValue_congr h fee
  rw [probEvent_map] at e; rw [expectedValue_map] at cost
  exact e.le.trans ((online g hi key p).trans cost.symm.le)

private theorem swap {A B X : Type} (p : ProbComp A) (q : ProbComp B) (k : A → B → ProbComp X) (e : X→Prop) (cost : X→ENNReal)
    (h : ∀ b,Pr[e | p >>= fun a => k a b] ≤ expectedValue (p >>= fun a => k a b) cost) :
    Pr[e | p >>= fun a => q >>= fun b => k a b] ≤ expectedValue (p >>= fun a => q >>= fun b => k a b) cost := by
  rw [probEvent_bind_bind_swap,probEvent_bind_eq_expectedValue]
  rw [expectedValue_congr (evalSPMF_ext_iff.mp (evalSPMF_bind_bind_swap p q k)) cost,expectedValue_bind]
  exact expectedValue_mono _ h

theorem law (a : Adversary ShrincsPrivateGame.sizes) (Q n : Nat) :
    Pr[flagged | sample n >>= ShrincsSecurityBlindRisk.law a Q] ≤ expectedValue (sample n >>= ShrincsSecurityBlindRisk.law a Q) fee := by
  unfold ShrincsSecurityBlindRisk.law ShrincsSecurityBlindRisk.visible
  apply swap; intro key; apply swap; intro hi; apply swap; intro g
  exact tape g hi key (ShrincsQueryCutoff.cut ShrincsSecurityBlindExposure.charge (ShrincsSecurityExposure.game a) Q) n

end ShrincsGolfCandidate.ShrincsSecurityBlindAdvance
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindAdvance.law

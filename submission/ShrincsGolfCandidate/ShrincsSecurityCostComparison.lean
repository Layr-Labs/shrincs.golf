import ShrincsGolfCandidate.ShrincsSecurityFixedCosts

/-! Compare two adaptive world programs by coupling fixed hash answers and every free coin. -/
namespace ShrincsGolfCandidate.ShrincsSecurityCostComparison
open ShrincsGolf OracleSpec OracleComp
open ShrincsSecurityFixedCosts (run calls pure_run query_run bind_run lift_run)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Any winning continuation with more budget consumed is dominated by the corresponding continuation with less consumed. -/
def Dominates {α : Type} (h : Hash) (machine ideal : OracleComp World α) : Prop :=
  ∀ (u v : Nat), v ≤ u → ∀ (km ki : α × Nat → ProbComp Bool),
    (∀ (x : α) (i j : Nat), j ≤ i → Pr[= true | km (x,i)] ≤ Pr[= true | ki (x,j)]) →
    Pr[= true | run h machine u >>= km] ≤ Pr[= true | run h ideal v >>= ki]

theorem pure_dom {α : Type} (h : Hash) (x : α) : Dominates h (pure x) (pure x) := by
  intro u v huv km ki hcont
  simpa only [pure_run,pure_bind] using hcont x u v huv

theorem bind_dom {α β : Type} (h : Hash) {p q : OracleComp World α} {f g : α → OracleComp World β}
    (head : Dominates h p q) (tail : ∀ x, Dominates h (f x) (g x)) : Dominates h (p >>= f) (q >>= g) := by
  intro u v huv km ki hcont
  simp only [bind_run,bind_assoc]
  apply head u v huv
  intro x i j hji
  exact tail x i j hji km ki hcont

theorem refl_dom {α : Type} (h : Hash) (p : OracleComp World α) : Dominates h p p := by
  induction p using OracleComp.inductionOn with
  | pure x => exact pure_dom h x
  | query_bind q k ih =>
    intro u v huv km ki hcont
    simp only [query_run,bind_assoc,probOutput_bind_eq_tsum]
    apply ENNReal.tsum_le_tsum
    intro a
    apply mul_le_mul' le_rfl
    simpa only [probOutput_bind_eq_tsum] using ih a (u+hashCost q) (v+hashCost q) (Nat.add_le_add_right huv _) km ki hcont

theorem map_dom {α β : Type} (h : Hash) (f : α → β) {p q : OracleComp World α} (le : Dominates h p q) :
    Dominates h (f <$> p) (f <$> q) := by
  simp only [map_eq_pure_bind]
  exact bind_dom h le (fun x => pure_dom h (f x))

theorem raw_dom {α : Type} (h : Hash) (p q : OracleComp HashSpec α)
    (output : evalWithAnswerFn h p = evalWithAnswerFn h q) (cost : calls h q ≤ calls h p) :
    Dominates h (liftM p) (liftM q) := by
  intro u v huv km ki hcont
  simp only [lift_run,pure_bind,output]
  exact hcont _ _ _ (Nat.add_le_add huv cost)

theorem budget {α : Type} (h : Hash) (p q : OracleComp World α) (le : Dominates h p q) (win : α → Prop) (Q : Nat) :
    Pr[fun r => win r.1 ∧ r.2 ≤ Q | run h p 0] ≤ Pr[fun r => win r.1 ∧ r.2 ≤ Q | run h q 0] := by
  classical
  let done : α × Nat → ProbComp Bool := fun r => pure (decide (win r.1 ∧ r.2 ≤ Q))
  have contin (x : α) (i j : Nat) (hji : j ≤ i) : Pr[= true | done (x,i)] ≤ Pr[= true | done (x,j)] := by
    by_cases hx : win x ∧ i ≤ Q
    · have hx' : win x ∧ j ≤ Q := ⟨hx.1,hji.trans hx.2⟩
      simp [done,hx,hx']
    · simp [done,hx]
  have hr := le 0 0 le_rfl done done contin
  have proj (r : ProbComp (α × Nat)) : Pr[= true | r >>= done] = Pr[fun z => win z.1 ∧ z.2 ≤ Q | r] := by
    rw [probOutput_bind_eq_tsum,probEvent_eq_tsum_ite]
    apply tsum_congr
    intro x
    by_cases hx : win x.1 ∧ x.2 ≤ Q <;> simp [done,hx]
  simpa only [proj] using hr

end ShrincsGolfCandidate.ShrincsSecurityCostComparison
#print axioms ShrincsGolfCandidate.ShrincsSecurityCostComparison.budget

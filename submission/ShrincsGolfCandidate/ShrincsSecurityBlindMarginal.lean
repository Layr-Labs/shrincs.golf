import ShrincsGolfCandidate.ShrincsSecurityBlindBilling
/-! The silent flag and the billing counter induce exactly the same law on visible results and transcripts. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindMarginal
open ShrincsGolf OracleSpec OracleComp ShrincsSecurityBlindRates
open ShrincsSecurityHiddenInputs (Record Table)
open ShrincsSecurityBlindBilling (meter answer units)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private def next {D : Type} [DecidableEq D] (g : Table D) :
    (q : (Blind D).Domain) → Record D × Bool → (Blind D).Range q → Record D × Bool
  | .inl (.inl _),s,_ => s
  | .inl (.inr (.inl d)),(s,b),_ => (Function.update s d (some (g d)),b)
  | .inl (.inr (.inr (d,x))),(s,b),_ => (s,b || ((s d).isNone && decide (g d = x)))
  | .inr (_,u),(s,b),y => (s,b || decide (y.extractLsb' 0 128 = g u))

private theorem one {D : Type} [DecidableEq D] (g : Table D) (q : (Blind D).Domain) (s : Record D × Bool) :
    (monitor g q).run s = (fun y => (y,next g q s y)) <$> answer g q := by
  obtain ⟨s,b⟩ := s
  cases q with
  | inr pair => cases pair; rfl
  | inl q =>
    cases q with
    | inl a => rfl
    | inr a =>
      cases a with
      | inl d => simp only [monitor,ShrincsSecurityHiddenInputs.records,answer,map_pure,next,StateT.run]
      | inr pair => cases pair; simp only [monitor,ShrincsSecurityHiddenInputs.records,answer,map_pure,next,StateT.run]

theorem monitor_value {D α : Type} [DecidableEq D] (g : Table D) (p : OracleComp (Blind D) α) (s : Record D × Bool) :
    Prod.fst <$> (simulateQ (monitor g) p).run s = simulateQ (answer g) p := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind q k ih =>
    rw [run_simulateQ_query_bind,simulateQ_query_bind,one,bind_map_left,map_bind]
    apply bind_congr; intro y; exact ih y _

theorem meter_value {D α : Type} (g : Table D) (p : OracleComp (Blind D) α) (n : Nat) :
    Prod.fst <$> (simulateQ (meter g) p).run n = simulateQ (answer g) p := by
  induction p using OracleComp.inductionOn generalizing n with
  | pure a => simp
  | query_bind q k ih =>
    rw [run_simulateQ_query_bind,simulateQ_query_bind]
    simp only [meter,StateT.run,bind_map_left,map_bind]
    apply bind_congr; intro y; exact ih y _

theorem billed_value {D α : Type} (g : Table D) (p : OracleComp (Blind D) α) :
    Prod.fst <$> billed g p = simulateQ (answer g) p := by
  have he := meter_value g p 0
  rw [ShrincsSecurityBlindBilling.counted] at he
  simpa only [Functor.map_map,Function.comp_def] using he

end ShrincsGolfCandidate.ShrincsSecurityBlindMarginal
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindMarginal.monitor_value
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindMarginal.billed_value

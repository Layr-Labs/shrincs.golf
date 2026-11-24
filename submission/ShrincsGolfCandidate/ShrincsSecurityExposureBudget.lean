import ShrincsGolfCandidate.ShrincsSecurityExposureRelax
import ShrincsGolfCandidate.ShrincsSecurityBlindMarginal
/-! Track the binding allowance and number of visible raw queries on each individual execution of the relaxed game. -/
namespace ShrincsGolfCandidate.ShrincsSecurityExposureBudget
open ShrincsGolf OracleComp OracleSpec ShrincsSecurityExposure
open ShrincsSecurityBlindHandler (Program)
open ShrincsSecurityBlindBilling (units Bound meter allowance)
open ShrincsSecurityCircuitLabels (Half)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

def probe : Exposed.Domain → Option Query
  | .inl (.inl (.inr (.inl q))) => some q
  | _ => none

def charge : Exposed.Domain → Nat
  | .inl q => ShrincsSecurityDigestBudget.charge q
  | .inr d => ShrincsSecurityExposureRelax.chargeDisclosure d

def extend (q : Exposed.Domain) (qs : List Query) : List Query := (probe q).elim qs (fun r => r::qs)
def fee (q : Exposed.Domain) : Nat := (probe q).elim 0 allowance
def total (qs : List Query) : Nat := (qs.map allowance).sum

theorem fee_extend (q : Exposed.Domain) (qs : List Query) : total (extend q qs) = fee q + total qs := by
  unfold extend fee; cases probe q <;> simp [total]

private theorem length_extend (q : Exposed.Domain) (qs : List Query) :
    (extend q qs).length ≤ qs.length + charge q := by
  cases q with
  | inr d => simp [extend,probe]
  | inl w =>
    cases w with
    | inr p => simp [extend,probe]
    | inl w =>
      cases w with
      | inl n => simp [extend,probe]
      | inr a => cases a <;> simp [extend,probe,charge,ShrincsSecurityDigestBudget.charge,
          ShrincsSecurityDigestBudget.splitCharge,ShrincsPrivateGuessing.charge]

variable {σ : Type} (h : QueryImpl Exposed (StateT σ Program)) (probes : σ → List Query)

structure Trace : Prop where
  step : ∀ q s z, z ∈ support ((h q).run s) → probes z.2 = extend q (probes s)

structure Fees : Prop where
  step : ∀ q s, Bound ((h q).run s) (fee q)

theorem length {α : Type} (ht : Trace h probes) (p : ExposedProgram α) (b : Nat) (s : σ) :
    ∀ z ∈ support ((simulateQ h (ShrincsQueryCutoff.cut charge p b)).run s), (probes z.2).length ≤ (probes s).length + b := by
  induction p using OracleComp.inductionOn generalizing b s with
  | pure a => simp
  | query_bind q k ih =>
    rw [ShrincsQueryCutoff.cut_query]
    by_cases hb : charge q ≤ b
    · rw [if_pos hb,run_simulateQ_query_bind]
      intro z hz
      rw [mem_support_bind_iff] at hz
      obtain ⟨v,hv,hz⟩ := hz
      have he := ih v.1 (b-charge q) v.2 z hz
      rw [ht.step q s v hv] at he
      have := length_extend q (probes s)
      omega
    · simp [hb]

theorem reserved (ht : Trace h probes) (a : Adversary ShrincsPrivateGame.sizes) (b : Nat) (hb : 0 < b)
    (s : σ) (hs : probes s = []) :
    ∀ z ∈ support ((simulateQ h (ShrincsQueryCutoff.cut charge (game a) b)).run s), (probes z.2).length < b := by
  change ∀ z ∈ support ((simulateQ h (ShrincsQueryCutoff.cut charge
    ((liftM (Exposed.query (.inr .keygen)) : ExposedProgram _) >>= rest a) b)).run s), _
  have fits : charge (.inr .keygen) ≤ b := hb
  rw [ShrincsQueryCutoff.cut_query,if_pos fits,run_simulateQ_query_bind]
  intro z hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨v,hv,hz⟩ := hz
  have he := length h probes ht (rest a v.1) (b-1) v.2 z hz
  rw [ht.step _ s v hv,hs] at he
  change (probes z.2).length ≤ 0 + (b-1) at he
  simp only [List.length_nil,Nat.zero_add] at he; omega

theorem projected {α : Type} (g : Half) (p : Program α) (n : Nat) (z : α × Nat)
    (hz : z ∈ support ((simulateQ (meter g) p).run n)) : z.1 ∈ support p := by
  apply support_simulateQ_run'_subset (meter g) p n
  rw [StateT.run'_eq,support_map]; exact ⟨z,hz,rfl⟩

theorem charged {α : Type} (ht : Trace h probes) (hc : Fees h) (g : Half) (p : ExposedProgram α) (n : Nat) (s : σ) :
    ∀ z ∈ support ((simulateQ (meter g) ((simulateQ h p).run s)).run n),
      z.2 + total (probes s) ≤ n + total (probes z.1.2) := by
  induction p using OracleComp.inductionOn generalizing n s with
  | pure a => simp
  | query_bind q k ih =>
    rw [run_simulateQ_query_bind,simulateQ_bind,StateT.run_bind]
    intro z hz
    rw [mem_support_bind_iff] at hz
    obtain ⟨v,hv,hz⟩ := hz
    have ht' := ht.step q s v.1 (projected g _ n v hv)
    have hn := ShrincsSecurityBlindBilling.spent g _ (fee q) n (hc.step q s) v hv
    have he := ih v.1.1 v.2 v.1.2 z hz
    rw [ht',fee_extend] at he
    omega

end ShrincsGolfCandidate.ShrincsSecurityExposureBudget
#print axioms ShrincsGolfCandidate.ShrincsSecurityExposureBudget.charged
#print axioms ShrincsGolfCandidate.ShrincsSecurityExposureBudget.reserved

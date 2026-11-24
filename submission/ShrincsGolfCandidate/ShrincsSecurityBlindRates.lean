import ShrincsGolfCandidate.ShrincsSecurityHiddenInputs
import VCVio.EvalDist.Expectation

/-! Hidden input guesses charged on the same adaptive execution that makes them. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindRates
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsSecurityHiddenInputs
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
variable {D : Type} [Fintype D] [DecidableEq D] [SampleableType (Table D)]

noncomputable abbrev risk : ENNReal := ((2 : ENNReal)^128)⁻¹

abbrev Blind (D : Type) := Interaction D + ((Query × D) →ₒ BitVec 256)

/-- At a fresh residual public query, test the random answer against the site's
planted low half. The observer receives all answer bits, and the flag is silent. -/
def monitor (g : Table D) : QueryImpl (Blind D) (StateT (Record D × Bool) ProbComp)
  | .inl q => records g q
  | .inr (_,d) => fun (st,bad) => (fun y : BitVec 256 => (y,st,bad || decide (y.extractLsb' 0 128 = g d))) <$> ($ᵗ BitVec 256)

/-- Count the silent guess probes on exactly the execution used for the returned value. -/
def billed {α : Type} (g : Table D) (p : OracleComp (Blind D) α) : ProbComp (α × Nat) :=
  OracleComp.construct (fun a => pure (a,0)) (fun q _ tail =>
    match q with
    | .inl (.inl q) => observe q >>= tail
    | .inl (.inr (.inl d)) => tail (g d)
    | .inl (.inr (.inr _)) => (fun z => (z.1,z.2+1)) <$> tail ()
    | .inr _ => do
        let y ← $ᵗ BitVec 256
        (fun z => (z.1,z.2+1)) <$> tail y) p

noncomputable def invoice {α : Type} (out : α × Nat) : ENNReal := (out.2 : ENNReal) * risk

private theorem same_mean {α : Type} {p q : ProbComp α} (e : 𝒮[p] = 𝒮[q]) (f : α → ENNReal) :
    expectedValue p f = expectedValue q f := expectedValue_congr (evalSPMF_ext_iff.mp e) f

private theorem fresh_step {α : Type} (target : BitVec 128) (k : BitVec 256 → Bool → ProbComp α) (ev : α → Prop) :
    Pr[ev | (($ᵗ BitVec 256) >>= fun y => k y (decide (y.extractLsb' 0 128 = target)))] ≤
      risk + Pr[ev | (($ᵗ BitVec 256) >>= fun y => k y false)] := by
  classical
  rw [risk, ← ShrincsRawSecurity.uniform_low_answer target, probEvent_bind_eq_tsum,probEvent_bind_eq_tsum,
    probEvent_eq_tsum_ite,←ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro y
  by_cases hit : y.extractLsb' 0 128 = target
  · simp only [hit,if_true,decide_true]
    exact (mul_le_of_le_one_right zero_le probEvent_le_one).trans le_self_add
  · simp only [hit,if_false,decide_false,zero_add]; exact le_rfl

/-- Bound the probability of any successful hidden guess by the expected number
of hidden-input probes and fresh public output tests on this blind run. Reveals and repetitions may depend on previous answers. -/
theorem charged {α : Type} (p : OracleComp (Blind D) α) (st : Record D) :
    Pr[fun z => z.2.2 = true | (($ᵗ Table D) >>= fun g => (simulateQ (monitor (table st g)) p).run (st,false))] ≤
      expectedValue (($ᵗ Table D) >>= fun g => billed (table st g) p) invoice := by
  classical
  induction p using OracleComp.inductionOn generalizing st with
  | pure a =>
    change _ ≤ expectedValue (($ᵗ Table D) >>= fun _ => pure (a,0)) invoice
    simp
  | query_bind q k ih =>
    simp only [simulateQ_query_bind, StateT.run_bind]
    cases q with
    | inl op =>
      cases op with
      | inl q =>
        change Pr[(fun z : α × Record D × Bool => z.2.2 = true) | (($ᵗ Table D) >>= fun g =>
          ((fun y => (y,st,false)) <$> observe q) >>= fun s => (simulateQ (monitor (table st g)) (k s.1)).run s.2)] ≤
          expectedValue (($ᵗ Table D) >>= fun g => observe q >>= fun y => billed (table st g) (k y)) invoice
        simp only [bind_map_left]
        rw [probEvent_bind_bind_swap, probEvent_bind_eq_expectedValue,
          same_mean (evalSPMF_bind_bind_swap _ _ _) invoice, expectedValue_bind]
        exact expectedValue_mono _ fun y => ih y st
      | inr q =>
        cases q with
        | inl d =>
          change Pr[(fun z : α × Record D × Bool => z.2.2 = true) | (($ᵗ Table D) >>= fun g =>
            pure (table st g d,Function.update st d (some (table st g d)),false) >>=
              fun s => (simulateQ (monitor (table st g)) (k s.1)).run s.2)] ≤
            expectedValue (($ᵗ Table D) >>= fun g => billed (table st g) (k (table st g d))) invoice
          simp only [pure_bind]
          cases hd : st d with
          | some v =>
            have hv (g : Table D) : table st g d = v := by simp [table, hd]
            have hu : Function.update st d (some v) = st := by funext e; by_cases he : e=d <;> simp [he,hd,Function.update_of_ne]
            simp only [hv,hu]
            exact ih v st
          | none =>
            let K := fun g : Table D => (simulateQ (monitor (table st g)) (k (table st g d))).run
              (Function.update st d (some (table st g d)),false)
            let L := fun g : Table D => billed (table st g) (k (table st g d))
            change Pr[(fun z => z.2.2 = true) | (($ᵗ Table D) >>= K)] ≤ expectedValue (($ᵗ Table D) >>= L) invoice
            rw [probEvent_def, ← resample d K, ← probEvent_def, ← same_mean (resample d L) invoice,
              probEvent_bind_eq_expectedValue, expectedValue_bind]
            apply expectedValue_mono
            intro v
            have hv (g : Table D) : table st (Function.update g d v) d = v := by simp [table,hd]
            simp only [K,L,hv,seen_update _ _ _ _ hd]
            exact ih v (Function.update st d (some v))
        | inr guess =>
          obtain ⟨d,x⟩ := guess
          let miss (g : Table D) := (simulateQ (monitor (table st g)) (k ())).run (st,false)
          change Pr[(fun z : α × Record D × Bool => z.2.2 = true) | (($ᵗ Table D) >>= fun g =>
            pure ((),st,false || ((st d).isNone && decide (table st g d = x))) >>=
              fun s => (simulateQ (monitor (table st g)) (k s.1)).run s.2)] ≤
            expectedValue (($ᵗ Table D) >>= fun g => (fun z : α × Nat => (z.1,z.2+1)) <$> billed (table st g) (k ())) invoice
          simp only [pure_bind,Bool.false_or]
          rw [← map_bind,expectedValue_map]
          have hplus (z : α × Nat) : invoice (z.1,z.2+1) = risk + invoice z := by simp [invoice,add_mul,add_comm]
          simp only [hplus,expectedValue_add,expectedValue_const probFailure_eq_zero]
          cases hd : st d with
          | some v =>
            simp only [Option.isNone_some,Bool.false_and]
            exact (ih () st).trans le_add_self
          | none =>
            simp only [Option.isNone_none,Bool.true_and,table,hd,Option.getD_none]
            calc
              _ ≤ Pr[fun g : Table D => g d = x | ($ᵗ Table D)] +
                  Pr[(fun z => z.2.2 = true) | (($ᵗ Table D) >>= miss)] := by
                rw [probEvent_bind_eq_tsum,probEvent_bind_eq_tsum,probEvent_eq_tsum_ite,←ENNReal.tsum_add]
                apply ENNReal.tsum_le_tsum
                intro g
                by_cases hit : g d = x
                · simp only [hit,if_true,decide_true]
                  exact (mul_le_of_le_one_right zero_le probEvent_le_one).trans le_self_add
                · simp only [hit,if_false,decide_false,zero_add,miss]
                  exact le_rfl
              _ ≤ _ := add_le_add (coordinate d x).le (ih () st)
    | inr test =>
      obtain ⟨request,d⟩ := test
      let rest (g : Table D) (y : BitVec 256) (b : Bool) := (simulateQ (monitor (table st g)) (k y)).run (st,b)
      let ev := fun z : α × Record D × Bool => z.2.2 = true
      change Pr[ev | (($ᵗ Table D) >>= fun g =>
        ((fun y : BitVec 256 => (y,st,false || decide (y.extractLsb' 0 128 = table st g d))) <$> ($ᵗ BitVec 256)) >>=
          fun s => (simulateQ (monitor (table st g)) (k s.1)).run s.2)] ≤
        expectedValue (($ᵗ Table D) >>= fun g => ($ᵗ BitVec 256) >>= fun y =>
          (fun z : α × Nat => (z.1,z.2+1)) <$> billed (table st g) (k y)) invoice
      simp only [bind_map_left,Bool.false_or]
      rw [probEvent_bind_eq_expectedValue, same_mean (evalSPMF_bind_bind_swap _ _ _) invoice,expectedValue_bind]
      calc
        _ ≤ expectedValue ($ᵗ Table D) (fun g => risk + Pr[ev | (($ᵗ BitVec 256) >>= fun y => rest g y false)]) := by
          apply expectedValue_mono
          intro g
          exact fresh_step (table st g d) (rest g) ev
        _ = risk + expectedValue ($ᵗ BitVec 256) (fun y => Pr[ev | (($ᵗ Table D) >>= fun g => rest g y false)]) := by
          rw [expectedValue_add,expectedValue_const probFailure_eq_zero,←probEvent_bind_eq_expectedValue,
            probEvent_bind_bind_swap,probEvent_bind_eq_expectedValue]
        _ ≤ risk + expectedValue ($ᵗ BitVec 256) (fun y => expectedValue (($ᵗ Table D) >>= fun g => billed (table st g) (k y)) invoice) :=
          add_le_add le_rfl (expectedValue_mono _ (fun y => ih y st))
        _ = _ := by
          have hplus (z : α × Nat) : invoice (z.1,z.2+1) = risk + invoice z := by simp [invoice,add_mul,add_comm]
          conv_rhs => arg 2; ext y; rw [←map_bind,expectedValue_map]; simp only [hplus,expectedValue_add,expectedValue_const probFailure_eq_zero]
          rw [expectedValue_add,expectedValue_const probFailure_eq_zero]

theorem from_empty {α : Type} (p : OracleComp (Blind D) α) :
    Pr[fun z => z.2.2 = true | (($ᵗ Table D) >>= fun g => (simulateQ (monitor g) p).run (fun _ => none,false))] ≤
      expectedValue (($ᵗ Table D) >>= fun g => billed g p) invoice := charged p (fun _ => none)

end ShrincsGolfCandidate.ShrincsSecurityBlindRates
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindRates.charged

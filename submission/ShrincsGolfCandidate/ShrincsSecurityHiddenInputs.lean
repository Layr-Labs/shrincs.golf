import ShrincsGolfCandidate.ShrincsSecurityCandidateTargets

/-! Adaptive choices of which addressed secrets to reveal, with all raw
input guesses charged once and public responses permitted at every step. -/
namespace ShrincsGolfCandidate.ShrincsSecurityHiddenInputs
open ShrincsGolf OracleComp OracleSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

variable (D : Type)
abbrev Interaction := World + ((D →ₒ BitVec 128) + ((D × BitVec 128) →ₒ Unit))
abbrev Table := D → BitVec 128
abbrev Record := D → Option (BitVec 128)
variable {D} [Fintype D] [DecidableEq D] [SampleableType (Table D)]

def cost : (Interaction D).Domain → Nat
  | .inl q => hashCost q
  | .inr (.inl _) => 0
  | .inr (.inr _) => 1

def observe : (q : World.Domain) → ProbComp (World.Range q)
  | .inl n => query (spec := unifSpec) n
  | .inr _ => ($ᵗ BitVec 256)

def records (table : Table D) : QueryImpl (Interaction D) (StateT (Record D × Bool) ProbComp)
  | .inl q => fun (st,bad) => (fun y => (y,st,bad)) <$> observe q
  | .inr (.inl d) => fun (st,bad) => pure (table d,Function.update st d (some (table d)),bad)
  | .inr (.inr (d,x)) => fun (st,bad) =>
      pure ((),st,bad || ((st d).isNone && decide (table d = x)))

/-- In a speculative table, the seen entries are fixed; still-hidden
coordinates are atomically resampled without informing the program. -/
def table (seen : D → Option (BitVec 128)) (raw : Table D) : Table D := fun d => (seen d).getD (raw d)

theorem resample {α : Type} (d : D) (k : Table D → ProbComp α) :
    𝒮[do let v ← $ᵗ BitVec 128; let g ← $ᵗ Table D; k (Function.update g d v)] =
      𝒮[($ᵗ Table D) >>= k] := by
  have h := evalSPMF_uniformSample_bind_update (R := BitVec 128) d
  have he := congrArg (fun m => m >>= fun t => 𝒮[k t]) h
  simpa only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using he

omit [Fintype D] [SampleableType (Table D)] in
theorem seen_update (seen : D → Option (BitVec 128)) (g : Table D) (d : D) (v : BitVec 128)
    (fresh : seen d = none) : table seen (Function.update g d v) = table (Function.update seen d (some v)) g := by
  funext e
  by_cases h : e = d
  · subst e; simp [table,fresh]
  · simp [table, Function.update_of_ne h]

theorem coordinate (d : D) (x : BitVec 128) :
    Pr[fun g : Table D => g d = x | ($ᵗ Table D)] = ((2 : ENNReal)^128)⁻¹ := by
  have he := resample d (fun g : Table D => pure (g d))
  simp only [Function.update_self] at he
  have h := congrArg (fun dist => dist x) he
  simp only [← probOutput_def] at h
  rw [← probOutput_map]
  change Pr[= x | (fun g : Table D => g d) <$> ($ᵗ Table D)] = _
  rw [map_eq_bind_pure_comp]
  change Pr[= x | ($ᵗ Table D) >>= fun g => pure (g d)] = _
  rw [←h,probOutput_bind_bind_swap]
  simp only [bind_pure,probOutput_bind_const,probFailure_eq_zero,tsub_zero,one_mul,probOutput_uniformSample]
  norm_num

/-- Adaptive selective disclosure. Every guess can name an arbitrary still-
hidden address, and future disclosure is unrestricted. The only information
required of the intervening raw answers is independence from unseen labels. -/
theorem guessing {α : Type} (p : OracleComp (Interaction D) α) (b : Nat) (st : Record D)
    (bound : IsQueryBound p b (fun q m => cost q ≤ m) (fun q m => m - cost q)) :
    Pr[fun z => z.2.2 = true | (($ᵗ Table D) >>= fun g =>
      (simulateQ (records (table st g)) p).run (st,false))] ≤
      (b : ENNReal) * ((2 : ENNReal)^128)⁻¹ := by
  classical
  induction p using OracleComp.inductionOn generalizing b st with
  | pure x => simp
  | query_bind q k ih =>
    change cost q ≤ b ∧ ∀ x, IsQueryBound (k x) (b-cost q) _ _ at bound
    simp only [simulateQ_query_bind, StateT.run_bind]
    cases q with
    | inl q =>
      change Pr[(fun z : α × Record D × Bool => z.2.2 = true) | (($ᵗ Table D) >>= fun g =>
        ((fun y => (y,st,false)) <$> observe q) >>= fun s => (simulateQ (records (table st g)) (k s.1)).run s.2)] ≤ _
      simp only [bind_map_left]
      rw [probEvent_bind_bind_swap]
      apply probEvent_bind_le_of_forall_le
      intro y _
      exact (ih y _ st (bound.2 y)).trans (mul_le_mul' (by exact_mod_cast Nat.sub_le b (cost (.inl q : (Interaction D).Domain))) le_rfl)
    | inr q =>
      cases q with
      | inl d =>
        change Pr[(fun z : α × Record D × Bool => z.2.2 = true) | (($ᵗ Table D) >>= fun g =>
          pure (table st g d,Function.update st d (some (table st g d)),false) >>=
            fun s => (simulateQ (records (table st g)) (k s.1)).run s.2)] ≤ _
        simp only [pure_bind]
        cases hd : st d with
        | some v =>
          have hv (g : Table D) : table st g d = v := by simp [table, hd]
          have hu : Function.update st d (some v) = st := by funext e; by_cases he : e=d <;> simp [he,hd,Function.update_of_ne]
          simp only [hv,hu]
          exact ih v b st (by simpa [cost] using bound.2 v)
        | none =>
          let K := fun g : Table D => (simulateQ (records (table st g)) (k (table st g d))).run
            (Function.update st d (some (table st g d)),false)
          change Pr[(fun z => z.2.2 = true) | (($ᵗ Table D) >>= K)] ≤ _
          rw [probEvent_def, ← resample d K, ← probEvent_def]
          apply probEvent_bind_le_of_forall_le
          intro v _
          have hv (g : Table D) : table st (Function.update g d v) d = v := by simp [table,hd]
          simp only [K,hv,seen_update _ _ _ _ hd]
          exact ih v b (Function.update st d (some v)) (by simpa [cost] using bound.2 v)
      | inr guess =>
        obtain ⟨d,x⟩ := guess
        change Pr[(fun z : α × Record D × Bool => z.2.2 = true) | (($ᵗ Table D) >>= fun g =>
          pure ((),st,false || ((st d).isNone && decide (table st g d = x))) >>=
            fun s => (simulateQ (records (table st g)) (k s.1)).run s.2)] ≤ _
        simp only [pure_bind,Bool.false_or]
        let miss (g : Table D) := (simulateQ (records (table st g)) (k ())).run (st,false)
        have rest := ih () (b-1) st (bound.2 ())
        cases hd : st d with
        | some v =>
          simp only [Option.isNone_some,Bool.false_and]
          exact rest.trans (mul_le_mul' (by exact_mod_cast Nat.sub_le b 1) le_rfl)
        | none =>
          have h := coordinate d x
          simp only [hd,Option.isNone_none,Bool.true_and, table, Option.getD_none]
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
            _ ≤ ((2 : ENNReal)^128)⁻¹ + (b-1 : Nat) * ((2 : ENNReal)^128)⁻¹ := add_le_add h.le rest
            _ = _ := by
              have hb : 1 ≤ b := bound.1
              rw [← one_add_mul, ← Nat.cast_one (R := ENNReal), ← Nat.cast_add, Nat.add_sub_of_le hb]

/-- Without any structural premise on the adversary, the cutoff uses the
actual total allowance, including every later raw response and equality test. -/
theorem from_empty {α : Type} (p : OracleComp (Interaction D) α) (Q : Nat) :
    Pr[fun z => z.2.2 = true | (($ᵗ Table D) >>= fun g =>
      (simulateQ (records g) (ShrincsQueryCutoff.cut cost p Q)).run (fun _ => none,false))] ≤
      (Q : ENNReal) * ((2 : ENNReal)^128)⁻¹ := by
  have e (g : Table D) : table (fun _ => none) g = g := rfl
  simpa only [e] using guessing (ShrincsQueryCutoff.cut cost p Q) Q
    (fun _ => none : Record D) (ShrincsQueryCutoff.cut_bound cost p Q)

end ShrincsGolfCandidate.ShrincsSecurityHiddenInputs
#print axioms ShrincsGolfCandidate.ShrincsSecurityHiddenInputs.guessing
#print axioms ShrincsGolfCandidate.ShrincsSecurityHiddenInputs.from_empty

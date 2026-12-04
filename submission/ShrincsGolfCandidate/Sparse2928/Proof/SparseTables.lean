import ShrincsGolfCandidate.V3.Spec
import ShrincsGolfCandidate.V3.NumericBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Sparse2928
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist BigOperators
open ShrincsGolfCandidate.V3 Requests Spec
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option exponentiation.threshold 3000

abbrev BoundedQuery := (n : Fin 6) × Bytes (64 * (n.val + 1))
abbrev FinHash := BoundedQuery → BitVec 256

@[instance_reducible] noncomputable def tableSampler : SampleableType FinHash := by
  classical
  exact inferInstance

noncomputable def drawTable : ProbComp FinHash := @uniformSample _ tableSampler

def bounded (q : Query) (hq : q.1 < 6) : BoundedQuery :=
  ⟨⟨q.1, hq⟩, q.2⟩

def extend (c : QueryCache HashSpec) (f : FinHash) : Hash :=
  fun q => (c q).getD (if hq : q.1 < 6 then f (bounded q hq) else 0)

theorem expectation_bind {α β : Type} (p : ProbComp α) (k : α → ProbComp β)
    (value : β → ENNReal) :
    expectedValue (p >>= k) value = expectedValue p (fun a => expectedValue (k a) value) := by
  simp only [expectedValue_def, probOutput_bind_eq_tsum, ← ENNReal.tsum_mul_right,
    ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

theorem expectation_pure {α : Type} (x : α) (value : α → ENNReal) :
    expectedValue (pure x : ProbComp α) value = value x := by
  let _ : DecidableEq α := Classical.decEq α
  simp [expectedValue_def, probOutput_pure, ite_mul]

theorem event_eq_of_law {α : Type} {p q : ProbComp α} (e : 𝒮[p] = 𝒮[q])
    (event : α → Prop) : Pr[event | p] = Pr[event | q] := by
  simp only [probEvent_def, e]

theorem card_bits (n : Nat) : Fintype.card (BitVec n) = 2 ^ n := by
  let e : BitVec n ≃ Fin (2 ^ n) := ⟨BitVec.toFin, BitVec.ofFin, by intro x; rfl, by intro x; rfl⟩
  rw [Fintype.card_congr e, Fintype.card_fin]

theorem cast_div_pow (a b k : Nat) :
    ((a : ENNReal) / (b : ENNReal)) ^ k = (↑(a ^ k) : ENNReal) / ↑(b ^ k) := by
  simp only [div_eq_mul_inv, mul_pow, ENNReal.inv_pow, Nat.cast_pow]

theorem fraction_le (a b c d : Nat) (hb : b ≠ 0) (hd : d ≠ 0)
    (h : a * d ≤ c * b) : (a : ENNReal) / b ≤ (c : ENNReal) / d := by
  have hb' : (b : ENNReal) ≠ 0 := by exact_mod_cast hb
  have hd' : (d : ENNReal) ≠ 0 := by exact_mod_cast hd
  rw [ENNReal.div_le_iff hb' (by simp), ← ENNReal.mul_div_right_comm,
    ENNReal.le_div_iff_mul_le (.inl hd') (.inl (by simp))]
  exact_mod_cast h


theorem expectation_eq_of_law {α : Type} {p q : ProbComp α}
    (e : 𝒮[p] = 𝒮[q]) (value : α → ENNReal) :
    expectedValue p value = expectedValue q value := by
  simp only [expectedValue_def, probOutput_def, e]

/-- Independently sampled components have the law of a uniform pair. -/
theorem uniform_pair {A B : Type} [SampleableType A] [SampleableType B]
    [SampleableType (A × B)] :
    𝒮[(do let a ← $ᵗ A; let b ← $ᵗ B; pure (a, b))] = 𝒮[$ᵗ (A × B)] := by
  classical
  let : Fintype A := Fintype.ofFinite A
  let : Fintype B := Fintype.ofFinite B
  let : DecidableEq A := Classical.decEq A
  let : DecidableEq B := Classical.decEq B
  let : DecidableEq (A × B) := instDecidableEqProd
  apply evalSPMF_ext
  intro ⟨a, b⟩
  have inner (x : A) :
      Pr[= (a, b) | ($ᵗ B) >>= fun y => pure (x, y)] =
        if a = x then Pr[= b | ($ᵗ B)] else 0 := by
    rw [probOutput_bind_eq_tsum]
    simp only [probOutput_pure, Prod.mk.injEq]
    split_ifs with h
    · simp [h, mul_ite]
    · simp [h]
  rw [probOutput_bind_eq_tsum]
  simp only [inner, mul_ite, mul_zero, eq_comm (a := a), tsum_ite_eq, probOutput_uniformSample,
    Fintype.card_prod, Nat.cast_mul]
  exact (ENNReal.mul_inv (Or.inr (by finiteness)) (Or.inl (by finiteness))).symm

theorem uniform_pair_equiv {A B C : Type} [Finite A] [Finite B]
    [SampleableType A] [SampleableType B] [SampleableType (A × B)] [SampleableType C]
    (e : A × B ≃ C) :
    𝒮[(do let a ← $ᵗ A; let b ← $ᵗ B; pure (e (a, b)))] = 𝒮[$ᵗ C] := by
  have h := congrArg (fun m => e <$> m) (uniform_pair (A := A) (B := B))
  rw [← evalSPMF_map, ← evalSPMF_map] at h
  exact (by simpa only [map_bind, map_pure] using h :
    𝒮[(do let a ← $ᵗ A; let b ← $ᵗ B; pure (e (a, b)))] =
      𝒮[e <$> ($ᵗ (A × B))]).trans
    (evalSPMF_map_bijective_uniform_cross _ e e.bijective)

def asQuery (q : BoundedQuery) : Query := ⟨q.1.val, q.2⟩

noncomputable def merge (p : Query → Prop) (f g : FinHash) : FinHash :=
  fun q => if @decide (p (asQuery q)) (Classical.propDecidable _) then f q else g q

theorem merge_law (p : Query → Prop) :
    𝒮[(do let f ← drawTable; let g ← drawTable; pure (merge p f g))] = 𝒮[drawTable] := by
  classical
  let e : (FinHash × FinHash) ≃ (Bool × BoundedQuery → BitVec 256) :=
    ⟨fun fg bq => if bq.1 then fg.1 bq.2 else fg.2 bq.2,
      fun t => (fun q => t (true, q), fun q => t (false, q)),
      by intro fg; rfl, by intro t; funext ⟨b, q⟩; cases b <;> rfl⟩
  let coord : BoundedQuery → Bool × BoundedQuery :=
    fun q => (@decide (p (asQuery q)) (Classical.propDecidable _), q)
  have hc : Function.Injective coord := fun _ _ he => congrArg Prod.snd he
  let : SampleableType FinHash := tableSampler
  have hp := uniform_pair_equiv e
  have hm := congrArg (fun dist => (fun t => t ∘ coord) <$> dist) hp
  unfold drawTable
  calc
    _ = 𝒮[do let t ← $ᵗ (Bool × BoundedQuery → BitVec 256); pure (t ∘ coord)] := by
      rw [← evalSPMF_map, ← evalSPMF_map] at hm
      simp only [map_bind, map_pure] at hm
      rw [map_eq_bind_pure_comp] at hm
      exact hm
    _ = _ := evalSPMF_uniformSample_map_comp_injective hc

theorem expectation_merge (p : Query → Prop) (v : FinHash → ENNReal) :
    expectedValue drawTable v =
      expectedValue drawTable (fun f => expectedValue drawTable (fun g => v (merge p f g))) := by
  rw [← expectation_eq_of_law (merge_law p) v, expectation_bind]
  apply congrArg (expectedValue drawTable)
  funext f
  simp only [expectation_bind, expectation_pure]

theorem event_merge (p : Query → Prop) (event : FinHash → Prop) (ε : ENNReal)
    (bound : ∀ f, Pr[fun g => event (merge p f g) | drawTable] ≤ ε) :
    Pr[event | drawTable] ≤ ε := by
  rw [← event_eq_of_law (merge_law p) event]
  apply probEvent_bind_le_of_forall_le
  intro f _
  change Pr[event | drawTable >>= pure ∘ merge p f] ≤ ε
  rw [← map_eq_bind_pure_comp, probEvent_map]
  exact bound f

theorem answer_merge (p : Query → Prop) (f g : FinHash) (q : Query) :
    extend ∅ (merge p f g) q =
      if @decide (p q) (Classical.propDecidable _) then extend ∅ f q else extend ∅ g q := by
  by_cases hq : q.1 < 6
  · simp [extend, hq, merge, asQuery, bounded]
  · simp [extend, hq]


end Sparse2928

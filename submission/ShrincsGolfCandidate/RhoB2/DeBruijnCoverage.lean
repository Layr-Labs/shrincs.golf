import ShrincsGolfCandidate.Bgs4.Params
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccLocal
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.TransitionAverage

/-! Exact coverage of one or more targets in the V5 owner graph. -/

namespace ShrincsGolfCandidate.RhoB2.DeBruijn

open ShrincsGolfCandidate.Bgs4.Ext2899.D180
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.TransitionAverage
open scoped BigOperators

abbrev LeafRank := Fin 32 × Fin BGS_NK

/-- Uniform probability mass on a finite sample space. -/
noncomputable def uniformMass (α : Type*) [Fintype α] (_ : α) : ℚ := (Fintype.card α : ℚ)⁻¹

/-- One step of the body owner recurrence. -/
def child (owner : Nat) (sample : LeafRank) : Nat := OwnerTransition.next owner sample.1

/-- All six local requirements at each target have a prior in the same owner. -/
def coversLayer {q k : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits)
    (priorOwner : Fin q → Nat) (targetOwner : Fin k → Nat)
    (prior : Fin q → LeafRank) (target : Fin k → LeafRank) : Prop :=
  ∀ t : Fin k, ∀ i : Fin 6, ∃ a : Fin q, priorOwner a = targetOwner t ∧
    BgsLocal.priorCoversReq ((target t).1, digits (target t).2) ((prior a).1, digits (prior a).2) i

instance {q k : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits)
    (priorOwner : Fin q → Nat) (targetOwner : Fin k → Nat)
    (prior : Fin q → LeafRank) (target : Fin k → LeafRank) :
    Decidable (coversLayer digits priorOwner targetOwner prior target) := by
  unfold coversLayer
  infer_instance

/-- The leaf requirement of a covered target supplies a prior at the same successor. -/
theorem coversLayer_has_next {q k : ℕ} {digits : Fin BGS_NK → Codebook.BgsDigits}
    {priorOwner : Fin q → Nat} {targetOwner : Fin k → Nat}
    {prior : Fin q → LeafRank} {target : Fin k → LeafRank}
    (h : coversLayer digits priorOwner targetOwner prior target) (t : Fin k) :
    ∃ a : Fin q, child (priorOwner a) (prior a) = child (targetOwner t) (target t) := by
  obtain ⟨a, howner, hreq⟩ := h t ⟨5, by decide⟩
  have hleaf : (prior a).1 = (target t).1 := by
    exact (show (prior a).1 = (target t).1 ∧ _ from hreq).1
  exact ⟨a, by simp only [child, howner, hleaf]⟩

/-- Layer-by-layer evaluation with fixed current owners and fresh uniform leaf-rank entries. -/
noncomputable def run {q k : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits) :
    ℕ → (Fin q → Nat) → (Fin k → Nat) → ℚ
  | 0, _, _ => 1
  | r + 1, priorOwner, targetOwner =>
    productMean (fun _ : Fin k => uniformMass LeafRank) fun target =>
      productMean (fun _ : Fin q => uniformMass LeafRank) fun prior =>
        if coversLayer digits priorOwner targetOwner prior target then
          run digits r (fun a => child (priorOwner a) (prior a)) (fun t => child (targetOwner t) (target t))
        else 0

/-- A trace lists the fresh leaf-rank entries starting at the first remaining layer. -/
def coversTrace {q k : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits) :
    (r : ℕ) → (Fin q → Nat) → (Fin k → Nat) →
      (Fin r → Fin q → LeafRank) → (Fin r → Fin k → LeafRank) → Prop
  | 0, _, _, _, _ => True
  | r + 1, priorOwner, targetOwner, priors, targets =>
    coversLayer digits priorOwner targetOwner (priors 0) (targets 0) ∧
      coversTrace digits r (fun a => child (priorOwner a) (priors 0 a))
        (fun t => child (targetOwner t) (targets 0 t)) (fun j => priors j.succ) (fun j => targets j.succ)

instance {q k : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits) (r : ℕ)
    (priorOwner : Fin q → Nat) (targetOwner : Fin k → Nat)
    (priors : Fin r → Fin q → LeafRank) (targets : Fin r → Fin k → LeafRank) :
    Decidable (coversTrace digits r priorOwner targetOwner priors targets) := by
  induction r generalizing priorOwner targetOwner with
  | zero => change Decidable True; infer_instance
  | succ r ih =>
    unfold coversTrace
    have := ih (fun a => child (priorOwner a) (priors 0 a))
      (fun t => child (targetOwner t) (targets 0 t)) (fun j => priors j.succ) (fun j => targets j.succ)
    infer_instance

/-- Current owner obtained after following the first `s` entries of a trace. -/
def ownerAt {r : ℕ} (owner : Nat) (trace : Fin r → LeafRank) : ℕ → Nat
  | 0 => owner
  | s + 1 => OwnerTransition.next (ownerAt owner trace s) (if h : s < r then (trace ⟨s,h⟩).1 else 0)

theorem ownerAt_tail {r : ℕ} (owner : Nat) (trace : Fin (r + 1) → LeafRank) :
    ∀ s, ownerAt (child owner (trace 0)) (fun j : Fin r => trace j.succ) s = ownerAt owner trace (s + 1) := by
  intro s
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [ownerAt, ownerAt, ih]
    by_cases h : s < r
    · simp [h, show s + 1 < r + 1 by omega]
    · simp [h, show ¬ s + 1 < r + 1 by omega]

/-- The exact trace predicate covers the same owner and leaf requirements
    as the simultaneous condition over all layers. -/
theorem coversTrace_iff {q k : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits) (r : ℕ)
    (priorOwner : Fin q → Nat) (targetOwner : Fin k → Nat)
    (priors : Fin r → Fin q → LeafRank) (targets : Fin r → Fin k → LeafRank) :
    coversTrace digits r priorOwner targetOwner priors targets ↔
      ∀ s : Fin r, coversLayer digits
        (fun a => ownerAt (priorOwner a) (fun j => priors j a) s.val)
        (fun t => ownerAt (targetOwner t) (fun j => targets j t) s.val)
        (priors s) (targets s) := by
  induction r generalizing priorOwner targetOwner with
  | zero => simp [coversTrace]
  | succ r ih =>
    rw [coversTrace, ih, Fin.forall_fin_succ]
    refine and_congr Iff.rfl (forall_congr' fun i => ?_)
    have hp := funext fun a => ownerAt_tail (priorOwner a) (fun j => priors j a) i.val
    have ht := funext fun t => ownerAt_tail (targetOwner t) (fun j => targets j t) i.val
    rw [hp, ht]
    rfl

theorem uniformMass_vec {α : Type*} [Fintype α] (n : ℕ) (f : (Fin n → α) → ℚ) :
    productMean (fun _ : Fin n => uniformMass α) f =
      ∑ x : Fin n → α, uniformMass (Fin n → α) x * f x := by
  simp only [productMean, uniformMass, Fintype.card_fun, Fintype.card_fin, Finset.prod_const,
    Finset.card_univ, Nat.cast_pow, inv_pow]

/-- Uniform mean over all traces of a vector of priors or targets. -/
noncomputable def traceMean (q r : ℕ) (f : (Fin r → Fin q → LeafRank) → ℚ) : ℚ :=
  productMean (fun _ : Fin r => uniformMass (Fin q → LeafRank)) f

theorem traceMean_succ (q r : ℕ) (f : (Fin (r + 1) → Fin q → LeafRank) → ℚ) :
    traceMean q (r + 1) f =
      productMean (fun _ : Fin q => uniformMass LeafRank)
        (fun x => traceMean q r (fun xs => f (Fin.cons x xs))) := by
  unfold traceMean
  rw [productMean_succ, uniformMass_vec]

theorem run_eq_traceMean {q k : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits) (r : ℕ)
    (priorOwner : Fin q → Nat) (targetOwner : Fin k → Nat) :
    run digits r priorOwner targetOwner =
      traceMean k r (fun targets => traceMean q r (fun priors =>
        if coversTrace digits r priorOwner targetOwner priors targets then 1 else 0)) := by
  induction r generalizing priorOwner targetOwner with
  | zero => simp [run, traceMean, productMean_zero, coversTrace]
  | succ r ih =>
    rw [run, traceMean_succ]
    congr 1
    funext target
    simp_rw [traceMean_succ q r]
    let M (t : Fin r → Fin k → LeafRank) (p : Fin q → LeafRank) :=
      traceMean q r (fun ps =>
        if coversTrace digits (r + 1) priorOwner targetOwner (Fin.cons p ps) (Fin.cons target t)
          then 1 else 0)
    change _ = traceMean k r (fun t => productMean (fun _ : Fin q => uniformMass LeafRank) (M t))
    have hcomm : traceMean k r (fun t => productMean (fun _ : Fin q => uniformMass LeafRank) (M t)) =
        productMean (fun _ : Fin q => uniformMass LeafRank) (fun p => traceMean k r (fun t => M t p)) :=
      productMean_comm _ _ M
    rw [hcomm]
    congr 1
    funext prior
    simp only [M, coversTrace, Fin.cons_zero, Fin.cons_succ]
    split_ifs with hc
    · simpa only [hc, true_and] using ih
        (fun a => child (priorOwner a) (prior a)) (fun t => child (targetOwner t) (target t))
    · simp [hc, traceMean, productMean]

/-- The accepted digest body in the exact experiment. -/
abbrev Body := Fin Bgs4.BGS_O × (Fin Bgs4.BGS_R → Fin Bgs4.BGS_T) × (Fin Bgs4.BGS_R → Fin BGS_NK)

def bodyLayers {q : ℕ} (b : Fin q → Body) (s : Fin 9) (a : Fin q) : LeafRank :=
  ((b a).2.1 s, (b a).2.2 s)

private def bodyEq (q : ℕ) :
    ((Fin q → Fin 16) × (Fin 9 → Fin q → LeafRank)) ≃ (Fin q → Body) where
  toFun := fun p a => (p.1 a, fun s => (p.2 s a).1, fun s => (p.2 s a).2)
  invFun := fun bs => (fun a => (bs a).1, bodyLayers bs)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem bodyMean_eq (q : ℕ) (f : (Fin q → Body) → ℚ) :
    productMean (fun _ : Fin q => uniformMass (Fin 16)) (fun owners =>
      traceMean q 9 (fun layers => f (bodyEq q (owners, layers)))) =
    productMean (fun _ : Fin q => uniformMass Body) f := by
  unfold traceMean
  simp_rw [uniformMass_vec, Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (bodyEq q)
  intro p
  have hcard := Fintype.card_congr (bodyEq q)
  rw [Fintype.card_prod] at hcard
  simp only [uniformMass, ← hcard, Nat.cast_mul, mul_inv]
  ring

def coversBodies {q k : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits)
    (priors : Fin q → Body) (targets : Fin k → Body) : Prop :=
  coversTrace digits 9 (fun a => (priors a).1.val) (fun t => (targets t).1.val)
    (bodyLayers priors) (bodyLayers targets)

instance {q k : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits)
    (priors : Fin q → Body) (targets : Fin k → Body) : Decidable (coversBodies digits priors targets) := by
  unfold coversBodies
  infer_instance

/-- Average the exact layer recurrence over the uniform initial owners of
    the priors and targets. -/
noncomputable def initialRun (q k : ℕ) (digits : Fin BGS_NK → Codebook.BgsDigits) : ℚ :=
  productMean (fun _ : Fin k => uniformMass (Fin 16)) fun targets =>
    productMean (fun _ : Fin q => uniformMass (Fin 16)) fun priors =>
      run digits 9 (fun a => (priors a).val) (fun t => (targets t).val)

theorem initialRun_eq_bodyMean (q k : ℕ) (digits : Fin BGS_NK → Codebook.BgsDigits) :
    initialRun q k digits =
      productMean (fun _ : Fin k => uniformMass Body) (fun targets =>
        productMean (fun _ : Fin q => uniformMass Body) (fun priors =>
          if coversBodies digits priors targets then 1 else 0)) := by
  unfold initialRun
  simp_rw [run_eq_traceMean]
  rw [← bodyMean_eq]
  congr 1
  funext tOwner
  let F (tLayers : Fin 9 → Fin k → LeafRank) (pOwner : Fin q → Fin 16) :=
    traceMean q 9 (fun pLayers => if coversTrace digits 9
      (fun a => (pOwner a).val) (fun t => (tOwner t).val) pLayers tLayers then 1 else 0)
  have hcomm : productMean (fun _ : Fin q => uniformMass (Fin 16)) (fun p => traceMean k 9 (fun t => F t p)) =
      traceMean k 9 (fun t => productMean (fun _ : Fin q => uniformMass (Fin 16)) (F t)) :=
    productMean_comm _ _ _
  change _ = traceMean k 9 _
  rw [show (productMean (fun _ : Fin q => uniformMass (Fin 16)) (fun p => traceMean k 9 (fun t => F t p))) =
      traceMean k 9 (fun t => productMean (fun _ : Fin q => uniformMass (Fin 16)) (F t)) from hcomm]
  apply congrArg (traceMean k 9)
  funext tLayers
  rw [← bodyMean_eq]
  apply congrArg (productMean (fun _ : Fin q => uniformMass (Fin 16)))
  funext pOwner
  apply congrArg (traceMean q 9)
  funext pLayers
  have he : coversTrace digits 9 (fun a => (pOwner a).val) (fun t => (tOwner t).val) pLayers tLayers ↔
      coversBodies digits (bodyEq q (pOwner,pLayers)) (bodyEq k (tOwner,tLayers)) := Iff.rfl
  simp only [F, he]

end ShrincsGolfCandidate.RhoB2.DeBruijn

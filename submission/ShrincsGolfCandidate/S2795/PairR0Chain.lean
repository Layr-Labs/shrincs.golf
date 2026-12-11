import ShrincsGolfCandidate.S2795.PairR0Fin
import ShrincsGolfCandidate.S2795.PairR1D
/-!
# One load of the pair certificate, all rounds (`R0Chain.lean`)

`pairSum` is the sum that the security proof needs (`pairSum_paths`): mean over the signatures and over the target path `t` of
`∑ t' ≠ t, cov t * cov t'`. A path is the first owner and the leaves of rounds 0 to `k + 1` (`k = 12` middle rounds); the last round is averaged in `cL`.
-/
namespace P512S
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm)
open Finset Function
variable {I : Type} [Fintype I] [DecidableEq I] {n g go : ℕ}

/-! ### Rounds as sums over paths -/
section
variable {O O' A W S Ω : Type} [Fintype A] [Fintype W] [Fintype S] [Fintype Ω] [DecidableEq A] [DecidableEq S]
/-- All later rounds at once: tape `h`, path `s` of `t`, path `s'` of `t'`. `C p t s h` is the coverage of the path `s` that starts at owner `t`. -/
noncomputable def pairF (C : (I → O) → O → S → Ω → ℚ) (p : I → O) (t t' : O) : ℚ := umean Ω fun h => umean S fun s => ∑ s', C p t s h * C p t' s' h
/-- The part with `s' ≠ s`. -/
noncomputable def ownF (C : (I → O) → O → S → Ω → ℚ) (p : I → O) (t : O) : ℚ := umean Ω fun h => umean S fun s => ∑ s', if s' = s then 0 else C p t s h * C p t s' h
/-- One more round in front. -/
def ext (f : (I → O) → O → A → (I → A) → (I → W) → ℚ) (ν : O → A → O') (C : (I → O') → O' → S → Ω → ℚ) (p : I → O) (t : O) (s : A × S) (h : (I → A) × (I → W) × Ω) : ℚ :=
  f p t s.1 h.1 h.2.1 * C (fun i => ν (p i) (h.1 i)) (ν t s.1) s.2 h.2.2

theorem swapAll (G : A → A → S → S → Ω → ℚ) : umean A (fun l => ∑ m, umean Ω fun h => umean S fun s => ∑ s', G l m s s' h) =
    umean Ω fun h => umean (A × S) fun z => ∑ z' : A × S, G z.1 z'.1 z.2 z'.2 h := by
  simp only [umean_prod, Fintype.sum_prod_type]
  rw [umean_comm]
  refine umean_congr fun l => ?_
  rw [← umean_sum]
  refine umean_congr fun h => ?_
  rw [← umean_sum]
theorem pairF_ext (f : (I → O) → O → A → (I → A) → (I → W) → ℚ) (ν : O → A → O') (C : (I → O') → O' → S → Ω → ℚ) (p : I → O) (t t' : O) : pairF (ext f ν C) p t t' =
    umean (I → A) fun r => umean (I → W) fun v => umean A fun l => ∑ m, f p t l r v * f p t' m r v * pairF C (fun i => ν (p i) (r i)) (ν t l) (ν t' m) := by
  unfold pairF ext
  rw [umean_prod]
  refine umean_congr fun r => ?_
  rw [umean_prod]
  refine umean_congr fun v => ?_
  simp only [← umean_mul_left, mul_sum]
  rw [swapAll]
  exact umean_congr fun h => umean_congr fun z => sum_congr rfl fun z' _ => by ring
theorem ownF_ext (f : (I → O) → O → A → (I → A) → (I → W) → ℚ) (ν : O → A → O') (C : (I → O') → O' → S → Ω → ℚ) (p : I → O) (t : O) : ownF (ext f ν C) p t =
    umean (I → A) fun r => umean (I → W) fun v => umean A fun l => ∑ m, f p t l r v * f p t m r v *
      if m = l then ownF C (fun i => ν (p i) (r i)) (ν t l) else pairF C (fun i => ν (p i) (r i)) (ν t l) (ν t m) := by
  have e : ∀ (r : I → A) l m, (if m = l then ownF C (fun i => ν (p i) (r i)) (ν t l) else pairF C (fun i => ν (p i) (r i)) (ν t l) (ν t m)) =
      umean Ω fun h => umean S fun s => ∑ s', if (m, s') = (l, s) then 0 else C (fun i => ν (p i) (r i)) (ν t l) s h * C (fun i => ν (p i) (r i)) (ν t m) s' h := fun r l m => by
    by_cases h : m = l
    · subst h; simp only [if_true, ownF, Prod.mk.injEq, true_and]
    · simp only [h, if_false, pairF, Prod.mk.injEq, false_and]
  unfold ownF
  rw [umean_prod]
  refine umean_congr fun r => ?_
  rw [umean_prod]
  refine umean_congr fun v => ?_
  have e' := e r
  unfold ownF at e'
  simp only [e', ← umean_mul_left, mul_sum]
  rw [swapAll]
  refine umean_congr fun h => umean_congr fun z => sum_congr rfl fun z' _ => ?_
  show (if z' = z then 0 else _) = _ * if z' = z then 0 else _
  split_ifs
  · ring
  · unfold ext; ring
end

/-! ### The few-time layer: 12 middle rounds between round 1 and the last round -/
variable {Λ : Type} [Fintype Λ]
/-- Tapes and paths of `k` middle rounds; `Λ` is the tape of the last round. -/
abbrev TpM (I Λ : Type) : ℕ → Type
  | 0 => Λ
  | k + 1 => (I → Leaf) × (I → Wd) × TpM I Λ k
abbrev PtM : ℕ → Type
  | 0 => Unit
  | k + 1 => Leaf × PtM k
instance instTpM : (k : ℕ) → Fintype (TpM I Λ k)
  | 0 => inferInstanceAs (Fintype Λ)
  | k + 1 => letI := instTpM k; inferInstanceAs (Fintype ((I → Leaf) × (I → Wd) × TpM I Λ k))
instance instPtM : (k : ℕ) → Fintype (PtM k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => letI := instPtM k; inferInstanceAs (Fintype (Leaf × PtM k))
instance instPtD : (k : ℕ) → DecidableEq (PtM k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 => letI := instPtD k; inferInstanceAs (DecidableEq (Leaf × PtM k))
/-- Coverage of a path through `k` middle rounds and the last round (`cL p t h`: covered share of the last round for owner `t`). -/
noncomputable def cM (cL : (I → Owner) → Owner → Λ → ℚ) : (k : ℕ) → (I → Owner) → Owner → PtM k → TpM I Λ k → ℚ
  | 0 => fun p t _ h => cL p t h
  | k + 1 => ext frc shift (cM cL k)

/-- Values by rounds, backwards from the last round. -/
noncomputable def midV (cL : (I → Owner) → Owner → Λ → ℚ) : ℕ → (I → Owner) → Owner → Owner → ℚ
  | 0 => fun p t t' => umean Λ fun h => cL p t h * cL p t' h
  | k + 1 => pairRound (midV cL k)
/-- Part with another later path. The body is `ownRound` of `pairm/MDef.lean`. -/
noncomputable def midX (cL : (I → Owner) → Owner → Λ → ℚ) : ℕ → (I → Owner) → Owner → ℚ
  | 0 => fun _ _ => 0
  | k + 1 => fun p t => umean (I → Leaf) fun r => umean (I → Wd) fun v => umean Leaf fun l => ∑ m : Leaf, frc p t l r v * frc p t m r v *
      if m = l then midX cL k (fun i => shift (p i) (r i)) (shift t l) else midV cL k (fun i => shift (p i) (r i)) (shift t l) (shift t m)

theorem midV_eq (cL : (I → Owner) → Owner → Λ → ℚ) : ∀ k, midV cL k = pairF (cM cL k)
  | 0 => by funext p t t'; simp [midV, pairF, cM, umean_const]
  | k + 1 => by
    funext p t t'
    refine Eq.trans ?_ (pairF_ext frc shift (cM cL k) p t t').symm
    rw [midV, midV_eq cL k]; rfl
theorem midX_eq (cL : (I → Owner) → Owner → Λ → ℚ) : ∀ k, midX cL k = ownF (cM cL k)
  | 0 => by funext p t; simp [midX, ownF, umean]
  | k + 1 => by
    funext p t
    refine Eq.trans ?_ (ownF_ext frc shift (cM cL k) p t).symm
    rw [midX, midX_eq cL k, midV_eq cL k]

/-- Round 1 with the part of `t'` that differs from `t`. -/
noncomputable def ownRound1 (Φ : (I → Owner) → Owner → Owner → ℚ) (Ψ : (I → Owner) → Owner → ℚ) (p : I → Own1 n) (t : Own1 n) : ℚ :=
  pairRound1 (fun P s s' => if s = s' then Ψ P s else Φ P s s') p t t
/-- **The pair sum of one load**: `k` middle rounds. -/
noncomputable def pairSum (n g k : ℕ) (cL : (I → Owner) → Owner → Λ → ℚ) : ℚ :=
  pairRound0 (n := n) g (pairRound1 (midV cL k)) (ownRound1 (midV cL k) (midX cL k))

/-- First owner and leaves; signatures of all rounds; coverage of a path. -/
abbrev Pth0 (n g k : ℕ) := Own0 n g × L16 × L16 × PtM k
noncomputable def cov0 {k : ℕ} (cL : (I → Owner) → Owner → Λ → ℚ) (p : I → Own0 n g) (r : I → L16) (v : I → Wd0) (h : (I → L16) × (I → Wd1) × TpM I Λ k) (t : Pth0 n g k) : ℚ :=
  frc0 p t.1 t.2.1 r v * ext frc1 nx1 (cM cL k) (fun i => nx0 (p i) (r i)) (nx0 t.1 t.2.1) t.2.2 h

/-- `pairSum` is the mean over signatures and target path `t` of the sum over all other paths `t'`. -/
theorem pairSum_paths (k : ℕ) (cL : (I → Owner) → Owner → Λ → ℚ) : pairSum n g k cL =
    umean (I → Own0 n g) fun p => umean (I → L16) fun r => umean (I → Wd0) fun v => umean ((I → L16) × (I → Wd1) × TpM I Λ k) fun h =>
      umean (Pth0 n g k) fun t => ∑ t', if t' = t then 0 else cov0 cL p r v h t * cov0 cL p r v h t' := by
  have eV : pairRound1 (n := n) (midV cL k) = pairF (ext frc1 nx1 (cM cL k)) := by
    funext p t t'; rw [pairF_ext, midV_eq]; rfl
  have eX : ownRound1 (n := n) (midV cL k) (midX cL k) = ownF (ext frc1 nx1 (cM cL k)) := by
    funext p t; rw [ownF_ext, midV_eq, midX_eq]
    unfold ownRound1 pairRound1
    refine umean_congr fun r => umean_congr fun v => umean_congr fun l => sum_congr rfl fun m _ => ?_
    have : nx1 t l = nx1 t m ↔ m = l := by rw [nx_eq]; simp [eq_comm]
    simp only [this]
  unfold pairSum pairRound0
  rw [eV, eX]
  refine umean_congr fun p => umean_congr fun r => umean_congr fun v => ?_
  have sw := swapAll (A := Own0 n g × L16) (S := L16 × PtM k) (Ω := (I → L16) × (I → Wd1) × TpM I Λ k) fun z z' s s' h =>
    if (z', s') = (z, s) then 0 else frc0 p z.1 z.2 r v * ext frc1 nx1 (cM cL k) (fun i => nx0 (p i) (r i)) (nx0 z.1 z.2) s h *
      (frc0 p z'.1 z'.2 r v * ext frc1 nx1 (cM cL k) (fun i => nx0 (p i) (r i)) (nx0 z'.1 z'.2) s' h)
  refine Eq.trans ?_ (sw.trans (umean_congr fun h => ?_))
  · refine Eq.trans ?_ (umean_prod _).symm
    refine umean_congr fun t => umean_congr fun l => ?_
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    refine sum_congr rfl fun t' _ => sum_congr rfl fun m _ => ?_
    by_cases e : t' = t ∧ m = l
    · obtain ⟨rfl, rfl⟩ := e
      simp only [and_self, if_true, ownF, Prod.mk.injEq, true_and, ← umean_mul_left, mul_sum]
      refine umean_congr fun h => umean_congr fun s => sum_congr rfl fun s' _ => ?_
      split_ifs <;> ring
    · rw [if_neg e]
      simp only [pairF, Prod.mk.injEq, e, false_and, if_false, ← umean_mul_left, mul_sum]
      exact umean_congr fun h => umean_congr fun s => sum_congr rfl fun s' _ => by ring
  · rw [← umean_equiv (Equiv.prodAssoc (Own0 n g) L16 (L16 × PtM k))]
    refine umean_congr fun z => ?_
    rw [← Equiv.sum_comp (Equiv.prodAssoc (Own0 n g) L16 (L16 × PtM k))]
    refine sum_congr rfl fun z' _ => ?_
    simp only [(Equiv.prodAssoc (Own0 n g) L16 (L16 × PtM k)).injective.eq_iff]
    rfl
end P512S

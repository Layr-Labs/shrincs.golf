-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.RedProjGame
import ShrincsGolfCandidate.S2795.RedProjHalf
import ShrincsGolfCandidate.S2795.RedFail

namespace ShrincsGolfCandidate.S2795.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm Adv Core emptyCore ind ind_of ind_of_not probEvent_eq_ev_ind)
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Eager ShrincsGolfCandidate.S2795.Red
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2795.Budgets (Sizes95 idealProgram extend tableDraw)
open ShrincsGolfCandidate.S2795.Cost (detGameO detBadH r97Cost detGame_eq_detGameO)
open scoped ENNReal

set_option exponentiation.threshold 1000

namespace Proj

structure PEnv where
  w : Plant
  raw : CtrTab
  g : Hash
  fib : FibTab
  tp : Tape

noncomputable def PEnv.P (e : PEnv) : Prm Salt GoodDigest := decPrm (dK e.w e.raw)
noncomputable def PEnv.A (adv : Adversary Sizes95) (e : PEnv) : Adv Salt Message GoodDigest := player e.w e.raw e.g e.fib e.tp (prog adv e.w) 0 ⟨[], [], []⟩

noncomputable def penv (D : Finset Query) (adv : Adversary Sizes95) : ProbComp PEnv := do
  let w ← $ᵗ Plant
  let raw ← $ᵗ CtrTab
  let g ← tableDraw D
  let fib ← SF (dK w raw)
  let tp ← TS (cb (prog adv w))
  return ⟨w, raw, extend D ∅ g, fib, tp⟩

theorem exists_union {X : Type} [Finite X] (f : X → Finset Query) : ∃ D : Finset Query, ∀ x, f x ⊆ D := by
  classical
  let _ : Fintype X := Fintype.ofFinite _
  exact ⟨Finset.univ.biUnion f, fun x => Finset.subset_biUnion_of_mem f (Finset.mem_univ x)⟩

theorem proj {Q : ℕ} {adv : Adversary Sizes95} {D : Finset Query} (hD : ∀ w pm raw, footprint (detGame w pm raw Q adv) ⊆ D)
    (F : Plant → CtrTab → DetSt → ℝ≥0∞) (F' : Core Salt Message GoodDigest × ℕ → ℝ≥0∞) (hF' : ∀ c b n, F' ({ c with otherBad := b }, n) = F' (c, n))
    (hF : ∀ w pm raw T st c n, J w pm raw T st c → st.checks.length ≤ n → F w raw st ≤ F' (c, n)) :
    expectedValue (detExp Q adv) (fun x => F x.1 x.2.1 x.2.2) ≤ expectedValue (penv D adv) fun e => expectedValue (detGameO e.P (e.A adv) Q LIFETIME) F' := by
  unfold detExp penv
  simp only [expectedValue_bind, expectedValue_pure]
  refine expectedValue_mono _ fun w => ?_
  rw [Gen.ev_swap]
  refine expectedValue_mono _ fun raw => ?_
  simp only [fun pm => det_law w pm raw Q adv D (hD w pm raw)]
  rw [Gen.ev_swap]
  refine expectedValue_mono _ fun g => ?_
  rw [Gen.ev_swap]
  refine ev_le_support _ fun fib hfib => ?_
  simp only [PEnv.P, PEnv.A, game_law _ _ _ _ F' hF']
  simp only [Gen.ev_swap (ST (dK w raw)) (TS _)]
  rw [Gen.ev_swap]
  refine expectedValue_mono _ fun tp => expectedValue_mono _ fun pm => ev_le_support _ fun T hT => ?_
  have h1 := mergeH_hMsg (extend D ∅ g) fib T
  obtain ⟨j, hn⟩ := lock (pm := pm) (g := extend D ∅ g) tp (fun r m => by rw [h1]; exact dec_fib _ hfib hT r m) h1 (fun q hq => mergeH_other _ _ _ hq)
    (prog adv w) 0 Q LIFETIME ⟨[], [], []⟩ emptyCore J.empty
  exact hF _ _ _ _ _ _ _ j (hn.trans_eq (Nat.zero_add _))

end Proj

end ShrincsGolfCandidate.S2795.Security

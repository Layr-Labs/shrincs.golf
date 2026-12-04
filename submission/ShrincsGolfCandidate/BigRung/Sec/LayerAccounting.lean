/-
GAME-T stream: the bound of `Sec/LayerDigest` at GAME-F's rate `Accounting.odigRate` (the ODIG row (B3) of
`BlindFacts.charged`, `Sec/Accounting`).

`LayerDigest.layerRate` and `Accounting.odigRate` are the same function (`layerRate_eq_odigRate`, by `rfl`); this
file only restates `LayerDigest.layer_charged` with GAME-F's name, so that `Sec/LayerDigest` does not depend on
the assembly modules.
-/
import ShrincsGolfCandidate.BigRung.Sec.LayerDigest
import ShrincsGolfCandidate.BigRung.Sec.Accounting

namespace ShrincsGolfCandidate.BigRung.Sec.LayerAccounting

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung
open ShrincsGolfCandidate.BigRung.Sec.LayerDigest

set_option backward.isDefEq.respectTransparency false

/-- The rate of the layer-digest component is GAME-F's `odigRate`. -/
theorem layerRate_eq_odigRate : layerRate = Accounting.odigRate := rfl

/-- **The ODIG row of `BlindFacts.charged`.** For every handler `hb` of the rest of the game, every program
over `Base + LayerSpec` and every state `s` of the rest: the flag `hit` of the layer-digest component (a fresh
answer to a probe with the 128 pinned bits of the accepted answer of the honest search it was tested against)
is raised with probability at most the expected sum of `Accounting.odigRate` over the probes the component
logged. -/
theorem layer_charged_odigRate {ι : Type} {Base : OracleSpec ι} {S : Type} (n : ℕ)
    (hb : QueryImpl Base (StateT S ProbComp)) {α : Type} (p : OracleComp (Base + LayerSpec) α) (s : S) :
    Pr[fun z => z.2.2.hit = true |
        (simulateQ (hb.parallelStateT (layer n)) p).run (s, LState.init)] ≤
      expectedValue ((simulateQ (hb.parallelStateT (layer n)) p).run (s, LState.init))
        (fun z => (z.2.2.probes.map Accounting.odigRate).sum) :=
  layer_charged n hb p s

/-- A probe of ODIG class is charged `2^-128`; an MDIG input is charged nothing by this component. -/
example (i : Fin Spec.LAYERS) (q : BitVec 40) (c : BitVec 64) (M : BitVec 128) :
    Accounting.odigRate (Spec.odigQuery i q c M) = ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
  unfold Accounting.odigRate
  rw [if_pos (Spec.classOf_odig i q c M)]

example (c : BitVec 56) (R : BitVec 128) (m : Message) : layerRate (Spec.mdigQuery c R m) = 0 := by
  unfold layerRate
  rw [if_neg (by rw [Spec.classOf_mdig]; decide)]

end ShrincsGolfCandidate.BigRung.Sec.LayerAccounting

#print axioms ShrincsGolfCandidate.BigRung.Sec.LayerAccounting.layerRate_eq_odigRate
#print axioms ShrincsGolfCandidate.BigRung.Sec.LayerAccounting.layer_charged_odigRate

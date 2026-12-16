-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.RedPkC2
import ShrincsGolfCandidate.S2795.RedOverLaw

/-! The first-read table supplies the dependency and injectivity laws
for the overlay plan. -/

namespace ShrincsGolfCandidate.S2769.Red.PkLink

open ShrincsGolf ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Red

theorem keyLoc_dep (sk : SecretKey) (t t' : HTab) (k : HKey) (h : ∀ j, keyRk j < keyRk k → t j = t' j) : keyLoc sk t k = keyLoc sk t' k :=
  Memo.keyLoc_dep h sk
theorem keyEnc_dep (t t' : HTab) (k : HKey) (h : ∀ j, keyRk j < keyRk k → t j = t' j) : keyEnc t k = keyEnc t' k :=
  Memo.keyEnc_dep t t' k h

theorem keyLoc_inj (sk : SecretKey) (t : HTab) (k k' : HKey) (q : Query) (h : keyLoc sk t k = some q) (h' : keyLoc sk t k' = some q) : k = k' :=
  PkACD.keyLoc_inj sk t k k' q h h'

end ShrincsGolfCandidate.S2769.Red.PkLink

/-! # `PlantOver.lean`, part 3 (`RedPlantOver3.lean`) -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

open ShrincsGolfCandidate.S2795 (joinAns)

open ShrincsGolfCandidate.S2795.Wire (wireBgsPrf wirePrfHt wirePrfMsg)

open ShrincsGolfCandidate.S2795.Red (searchV ReadsFrom CtrN ctrN finSampler finite_bitVec256 finite_bitVec128 BIAS decodeBy gameSk)

open ShrincsGolfCandidate.S2795.Transfer

open ShrincsGolfCandidate.S2795.Budgets (extend tableDraw)

open scoped ENNReal

/-- P1. A place depends on smaller keys only. -/
theorem keyLoc_dep (sk : SecretKey) (t t' : HTab) (k : HKey) (h : ∀ j, keyRk j < keyRk k → t j = t' j) : keyLoc sk t k = keyLoc sk t' k :=
  @ShrincsGolfCandidate.S2769.Red.PkLink.keyLoc_dep sk t t' k h

theorem keyEnc_dep (t t' : HTab) (k : HKey) (h : ∀ j, keyRk j < keyRk k → t j = t' j) : keyEnc t k = keyEnc t' k :=
  @ShrincsGolfCandidate.S2769.Red.PkLink.keyEnc_dep t t' k h

/-- P1. Two keys never share a place. -/
theorem keyLoc_inj (sk : SecretKey) (t : HTab) (k k' : HKey) (q : Query) (h : keyLoc sk t k = some q) (h' : keyLoc sk t k' = some q) : k = k' :=
  @ShrincsGolfCandidate.S2769.Red.PkLink.keyLoc_inj sk t k k' q h h'

noncomputable def plan (sk : SecretKey) : S2795.Red.Gen.Plan HKey Query (BitVec 256) where
  rk := keyRk
  loc := keyLoc sk
  enc := keyEnc
  loc_dep := keyLoc_dep sk
  enc_dep := keyEnc_dep
  inj := keyLoc_inj sk

/-- **`base` with the honest answers `t` planted.** -/
noncomputable def planted (sk : SecretKey) (t : HTab) (base : Hash) : Hash := (plan sk).plant t base

end ShrincsGolfCandidate.S2769.Red

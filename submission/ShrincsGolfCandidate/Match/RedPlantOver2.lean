import ShrincsGolfCandidate.Match.RedPlantTree2
import ShrincsGolfCandidate.Match.RedPkD2
import ShrincsGolfCandidate.S2795.RedOverLaw

/-! # `PlantOver.lean`, part 2 (`RedPlantOver2.lean`) -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

open ShrincsGolfCandidate.S2795 (joinAns)

open ShrincsGolfCandidate.S2795.Wire (wireBgsPrf wirePrfHt wirePrfMsg)

open ShrincsGolfCandidate.S2795.Red (searchV ReadsFrom CtrN ctrN finSampler finite_bitVec256 finite_bitVec128 BIAS decodeBy gameSk)

open ShrincsGolfCandidate.S2795.Transfer

open ShrincsGolfCandidate.S2795.Budgets (extend tableDraw)

open scoped ENNReal

/-- Counter answers, and the message answers inside a search, are planted for the carry of their leaf. -/
noncomputable def keyEnc (t : HTab) : HKey → BitVec 256 ≃ BitVec 256
  | .srch x i => match x.up, (callsOf t.vals (t.sr x) x)[i.val]? with
    | some w, some q => Unsent4.encU t.vals w q
    | _, _ => Equiv.refl _
  | .wots w _ => shiftAns w.l (auth0CarryOf t.vals w)
  | _ => Equiv.refl _

/-- P3. Everything is finite. -/
theorem finite_hTab : Finite HTab :=
  @ShrincsGolfCandidate.S2769.Red.PkACD.finite_hTab

theorem finite_plant : Finite Plant :=
  @ShrincsGolfCandidate.S2769.Red.PkACD.finite_plant

theorem finite_prfTab : Finite PrfTab :=
  @ShrincsGolfCandidate.S2769.Red.PkACD.finite_prfTab

theorem finite_ctrTab : Finite CtrTab :=
  @ShrincsGolfCandidate.S2769.Red.PkACD.finite_ctrTab

instance : Finite Plant := finite_plant

noncomputable instance : SampleableType HTab := have := finite_hTab; finSampler _

noncomputable instance : SampleableType Plant := finSampler _

noncomputable instance : SampleableType CtrTab := have := finite_ctrTab; finSampler _

/-- P3. Every choice of starts comes from some PRF answers. -/
theorem prfPlant_surj : Function.Surjective prfPlant :=
  @ShrincsGolfCandidate.S2769.Red.PkACD.prfPlant_surj

/-- PRF answers that fit the secrets `w`, uniformly. -/
noncomputable def prfGiven (w : Plant) : ProbComp PrfTab := have := finite_prfTab; S2795.Red.Gen.fib prfPlant_surj (w.gs, w.co)

end ShrincsGolfCandidate.S2769.Red

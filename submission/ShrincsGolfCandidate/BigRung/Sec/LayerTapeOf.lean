import ShrincsGolfCandidate.BigRung.Sec.LayerStatements

namespace ShrincsGolfCandidate.BigRung.Sec.LayerTape

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist TapeDigest TapeSplit LayerDigest LayerPlain LayerStatements
open PrivateCoupling (SplitWorld Cache)

set_option backward.isDefEq.respectTransparency false

private theorem flag_layerInput (sk : SecretKey) {input : PrivateEncoding.Input} (hl : layerInput input = true) :
    PrivateCoupling.flag sk (.inr input) = false := by
  rcases input with query | privateInput
  · have hq : Spec.classOf query = some .odig := by simpa [layerInput] using hl
    refine PrivateEncoding.guessesKey_eq_false_of_keyRate ?_ sk
    unfold PrivateEncoding.keyRate
    rw [hq]
    rfl
  · rfl

theorem monitoredLeTapeLayer_of (hearly : EarlySearchInvisible) (_hpublic : SplitSearchPublic)
    (hinit : Merge3Init) (hmiddle : LayerPlainMiddle) (hsplit : LayerSplitRun) : MonitoredLeTapeLayer := by
  intro nD nL hn sk α P hP event rows
  let upd (query : SplitWorld.Domain) (flag : Bool) := flag || PrivateCoupling.flag sk query
  have hd : ∀ i, digestInput i = true → ∀ flag, upd (.inr i) flag = flag :=
    fun i hi flag => by simp [upd, flag_digestInput sk hi]
  have hl : ∀ i, layerInput i = true → ∀ flag, upd (.inr i) flag = flag :=
    fun i hi flag => by simp [upd, flag_layerInput sk hi]
  have early := congrArg (fun law : SPMF (α × Bool) => Pr[fun z => event z.1 ∨ z.2 = true | law])
    (hearly Bool sk upd hl nD nL α P false)
  simp only [probEvent_evalSPMF, probEvent_map, Function.comp_def] at early
  have splitRun := hsplit Bool sk upd hd hl nD nL α P hP ∅ false ∅ RState.init
  rw [show merge3 (∅, RState.init, ∅) = ∅ from hinit] at splitRun
  rw [monitored_eq_recorded]
  refine early.trans_le ?_
  rw [← splitRun, probEvent_map]
  refine (TapePresample.real_le_tape hn ((recorded sk upd).parallelStateT (plain nL)) P ((∅, false), ∅)
    (fun z : α × (Cache × Bool) × QueryCache HashSpec => event z.1 ∨ z.2.1.2 = true) rows).trans_eq ?_
  refine congrArg (expectedValue (sample rows)) (funext fun tape => ?_)
  rw [← hmiddle _ _ SplitWorld DigestSpec (Cache × Bool) DState nL (recorded sk upd) (digest nD) α P
    (∅, false) (init tape), probEvent_map]
  rfl

end ShrincsGolfCandidate.BigRung.Sec.LayerTape

#print axioms ShrincsGolfCandidate.BigRung.Sec.LayerTape.monitoredLeTapeLayer_of

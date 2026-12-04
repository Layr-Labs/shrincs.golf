/- The field permutation follows the public V3 SecFinishBase sampling symmetry. -/
import ShrincsGolfCandidate.Sparse2928.Proof.SparseFreshProbability
namespace ShrincsGolfCandidate.Sparse2928.SampleTape
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3.SparseAdvance
open scoped ENNReal
attribute [local instance] Classical.decEq Classical.propDecidable sampleFields
set_option maxHeartbeats 250000
set_option maxRecDepth 7000

private noncomputable def fiberEquiv (a b : Fields) :
    {x : BitVec 256 // decode x=some a} ≃ {x : BitVec 256 // decode x=some b} :=
  (fiber a).trans (fiber b).symm

noncomputable def swapAnswers (a b : Fields) (ne : a ≠ b) : BitVec 256 ≃ BitVec 256 := by
  classical
  let e := fiberEquiv a b
  let f (x : BitVec 256) : BitVec 256 :=
    if ha : decode x = some a then (e ⟨x, ha⟩).val
    else if hb : decode x = some b then (e.symm ⟨x, hb⟩).val
    else x
  have inv : Function.Involutive f := by
    intro x
    by_cases ha : decode x = some a
    · let y := e ⟨x, ha⟩
      have hn : ¬ (decode y.val = some a) := by
        intro h
        exact ne (Option.some.inj (h.symm.trans y.property))
      change f (f x) = x
      simp only [f, dif_pos ha]
      change f y.val = x
      simp only [f, dif_neg hn, dif_pos y.property]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨x, ha⟩)
    · by_cases hb : decode x = some b
      · let y := e.symm ⟨x, hb⟩
        change f (f x) = x
        simp only [f, dif_neg ha, dif_pos hb]
        change f y.val = x
        simp only [f, dif_pos y.property]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hb⟩)
      · simp only [f, dif_neg ha, dif_neg hb]
  exact ⟨f, f, inv, inv⟩


theorem swap_decode (a b : Fields) (ne : a≠b) (x : BitVec 256) :
    decode (swapAnswers a b ne x)=(decode x).map (Equiv.swap a b) := by
  unfold swapAnswers
  dsimp only [Equiv.coe_fn_mk]
  split
  next yes=>rw [(fiberEquiv a b ⟨x,yes⟩).property,yes,Option.map_some,Equiv.swap_apply_left]
  next no=>
    split
    next yes=>rw [((fiberEquiv a b).symm ⟨x,yes⟩).property,yes,Option.map_some,Equiv.swap_apply_right]
    next other=>
      cases e:decode x with
      | none=>rfl
      | some y=>
        have na:y≠a:=fun h=>no (e.trans (congrArg some h))
        have nb:y≠b:=fun h=>other (e.trans (congrArg some h))
        simp only [Option.map_some,Equiv.swap_apply_of_ne_of_ne na nb]

noncomputable def acceptedField (r : Row) : Option Fields :=
  (stop r).bind fun c=>decode (r.2 (Fin.ofNat _ c))

noncomputable def completedField (r : Row) (fallback : Fields) : Fields :=
  (acceptedField r).getD fallback

theorem swap_completedField (a b : Fields) (ne : a≠b) (r : Row) (fallback : Fields) :
    completedField (V3.SecFinish.transformRow (swapAnswers a b ne) r) (Equiv.swap a b fallback)=
      Equiv.swap a b (completedField r fallback) := by
  have same : stop (V3.SecFinish.transformRow (swapAnswers a b ne) r)=stop r := by
    unfold stop
    congr 1
    funext c
    change (decode (swapAnswers a b ne (r.2 (Fin.ofNat _ c)))).isSome=_
    rw [swap_decode,Option.isSome_map]
  unfold completedField acceptedField
  rw [same]
  cases stop r with
  | none=>rfl
  | some c=>
    change (decode (swapAnswers a b ne (r.2 (Fin.ofNat _ c)))).getD _=_
    rw [swap_decode]
    cases e:decode (r.2 (Fin.ofNat _ c)) <;> simp only [Option.map_none, Option.map_some,
      Option.getD_none,Option.getD_some,Option.bind_some,e]

theorem completedField_uniform :
    𝒮[(fun p : Row × Fields => completedField p.1 p.2) <$> ($ᵗ (Row × Fields))] =
      𝒮[$ᵗ Fields] := by
  classical
  let sample := (fun p : Row × Fields => completedField p.1 p.2) <$> ($ᵗ (Row × Fields))
  have constant (a b : Fields) : Pr[= a | sample] = Pr[= b | sample] := by
    by_cases same : a = b
    · rw [same]
    let e := Equiv.prodCongr (V3.SecFinish.transformRow (swapAnswers a b same)) (Equiv.swap a b)
    have uniform : 𝒮[e <$> ($ᵗ (Row × Fields))] = 𝒮[$ᵗ (Row × Fields)] :=
      evalSPMF_map_bijective_uniform_cross _ e e.bijective
    rw [show Pr[= a | sample] = Pr[= a | (fun p : Row × Fields => completedField p.1 p.2) <$>
        (e <$> ($ᵗ (Row × Fields)))] by
      simp only [sample, probOutput_def, evalSPMF_map, uniform]]
    unfold sample
    rw [probOutput_map, probOutput_map, probEvent_map]
    apply probEvent_ext
    rintro ⟨r, d⟩ _
    change completedField (V3.SecFinish.transformRow (swapAnswers a b same) r) (Equiv.swap a b d) = a ↔
      completedField r d = b
    rw [swap_completedField]
    constructor
    · intro h
      exact (Equiv.swap a b).injective (h.trans (Equiv.swap_apply_right a b).symm)
    · intro h
      exact (congrArg (Equiv.swap a b) h).trans (Equiv.swap_apply_right a b)
  apply evalSPMF_ext
  intro a
  change Pr[= a | sample] = _
  have sum : ∑' x : Fields, Pr[= x | sample] = 1 := by simp
  simp_rw [constant _ a] at sum
  rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at sum
  rw [probOutput_uniformSample]
  have hn : (Fintype.card Fields : ENNReal) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    let : Nonempty Fields := ⟨a⟩
    exact Fintype.card_ne_zero
  have ht : (Fintype.card Fields : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc
    Pr[= a | sample] = (Fintype.card Fields : ENNReal)⁻¹ *
        ((Fintype.card Fields : ENNReal) * Pr[= a | sample]) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hn ht, one_mul]
    _ = _ := by rw [sum, mul_one]


end ShrincsGolfCandidate.Sparse2928.SampleTape
#print axioms ShrincsGolfCandidate.Sparse2928.SampleTape.completedField_uniform

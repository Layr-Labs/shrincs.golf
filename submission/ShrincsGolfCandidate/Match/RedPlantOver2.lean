-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.RedBillLaw1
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

open Classical in
/-- Only offers for the parent leaf use its carry permutation. -/
noncomputable def encOffer (carry : Nat) (w : WotsLeaf) (q : Query) :
    BitVec 256 ≃ BitVec 256 :=
  if ∃ a b, q = msgQ w a b then shiftAns w.l carry else Equiv.refl _

noncomputable def keyEnc (t : HTab) : HKey → BitVec 256 ≃ BitVec 256
  | .srch x i => match x.up, (callsOf t.vals (t.sr x) x)[i.val]? with
    | some w, some q => encOffer (parentCarry t.vals t.sr w) w q
    | _, _ => Equiv.refl _
  | _ => Equiv.refl _

theorem parentCarry_lt (v : CircuitVals) (sr : SrchTab) (w : WotsLeaf) :
    parentCarry v sr w < htCarryT w.l.val :=
  Nat.mod_lt _ (by unfold htCarryT; split <;> decide)

theorem encOffer_decode (v : CircuitVals) (sr : SrchTab) (w : WotsLeaf) (a b : Node)
    (y : BitVec 256) :
    decodeHWotsTarget w.l.val (parentCarry v sr w)
      (encOffer (parentCarry v sr w) w (msgQ w a b) y) = decodeHWotsTarget w.l.val 0 y := by
  rw [encOffer, if_pos (show ∃ x z, msgQ w a b = msgQ w x z from ⟨a,b,rfl⟩)]
  exact decode_shiftAns _ (parentCarry_lt _ _ _) _

theorem Memo.keyEnc_dep (t t' : HTab) (k : HKey)
    (h : ∀ j, keyRk j < keyRk k → t j = t' j) : keyEnc t k = keyEnc t' k := by
  cases k with
  | srch x i =>
    have e : t.vals = t'.vals := Memo.vals_dep fun j hj => h j (by
      change _ < 5000 + x.stage * TIMES + i.val
      omega)
    have he : (callsOf t.vals (t.sr x) x)[i.val]? = (callsOf t'.vals (t'.sr x) x)[i.val]? :=
      Memo.keyLoc_dep h 0
    simp only [keyEnc, he]
    cases hu : x.up with
    | none => rfl
    | some w =>
      have hw : w.sub = x := by
        unfold STree.up at hu
        split at hu
        · rename_i hex
          cases hu
          exact hex.choose_spec
        · cases hu
      have ep : t.sr (.ht w.l w.tree) = t'.sr (.ht w.l w.tree) :=
        funext fun j => h _ (by rw [← hw]; exact parent_before w j i)
      have ec : parentCarry t.vals t.sr w = parentCarry t'.vals t'.sr w := by
        simp only [parentCarry, ep, e]
      cases (callsOf t'.vals (t'.sr x) x)[i.val]? with
      | none => rfl
      | some q => exact congrArg (fun c => encOffer c w q) ec
  | _ => rfl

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

/-- The sampler is onto the space of raw D draws and HT coefficients. -/
theorem prfPlant_surj : Function.Surjective PkACD.startTabOf := PkACD.startTabOf_surj

noncomputable def prfGiven (w : Plant) : ProbComp PrfTab :=
  have := finite_prfTab
  S2795.Red.Gen.fib prfPlant_surj (w.draws, w.co)

theorem prfGiven_draws {w : Plant} {pa : PrfTab} (h : pa ∈ support (prfGiven w)) :
    PkACD.startTabOf pa = (w.draws, w.co) :=
  have := finite_prfTab
  S2795.Red.Gen.fib_spec prfPlant_surj h

theorem prfGiven_spec {w : Plant} {pa : PrfTab} (h : pa ∈ support (prfGiven w)) :
    prfPlant pa = (w.gs, w.co) :=
  by
    have e : (fun p j => pa (.guard p j)) = w.draws := congrArg Prod.fst (prfGiven_draws h)
    have e' : (prfPlant pa).2 = w.co := congrArg Prod.snd (prfGiven_draws h)
    apply Prod.ext
    · change guardStart (fun p j => pa (.guard p j)) = guardStart w.draws
      rw [e]
    · exact e'

theorem tab_vals_of_given {w : Plant} {pa : PrfTab} (h : pa ∈ support (prfGiven w))
    (pm : MsgTab) (raw : CtrTab) : (w.tab pa pm raw).vals = w.vals :=
  by
    change valsOf (prfPlant pa) w.av = valsOf (w.gs,w.co) w.av
    rw [prfGiven_spec h]

end ShrincsGolfCandidate.S2769.Red

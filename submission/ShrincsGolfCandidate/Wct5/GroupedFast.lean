import ShrincsGolfCandidate.Wct5.GroupedScheme

namespace ShrincsGolfCandidate.Wct5.GroupedFast

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open Wire Codebook Scheme GroupedWire GroupedScheme

/-- Public verifier's hypertree loop. The exact winning counter is discarded. -/
def verifyHtFast (nodes : Fin TOTAL_NODES → Node) (starts : Fin D_LAYERS → BitVec 24) :
    Nat → Nat → Node → OracleComp HashSpec (Option Node)
  | 0, _, cur => pure (some cur)
  | rem+1, pos, cur => do
    let l := D_LAYERS-(rem+1)
    let hl := htHeight l
    let tree := pos/2^hl
    let leaf := pos%2^hl
    let start := (starts ⟨l,by dsimp only [l]; unfold D_LAYERS; omega⟩).toNat
    let found ← searchLoop (fun c => wireHWots l tree leaf c cur) decodeWots 8 start
    match found with
    | none => pure none
    | some (_, digits) =>
      let vf := fun ci => if h : ci < HT_L then (digits ⟨ci,h⟩).val else 0
      let base := htSigBase l
      let next ← verifyTreeM false l tree leaf hl vf
        (sliceNodes nodes base HT_L) (sliceNodes nodes (base+HT_L) hl)
      verifyHtFast nodes starts rem tree next

def verifyFast (input : Message × PublicKey × Short) : OracleComp HashSpec (Option Unit) := do
  let (msg,pk,s) := input
  match decodeSig (baseWire s) with
  | none => pure none
  | some p =>
    let found ← searchLoop (fun c => wireHMsg c p.r msg) decodeHMsg 8 p.ctrFts.toNat
    match found with
    | none => pure none
    | some (_,posBv,coords) =>
      let roots ← verifyWctLoop posBv.toNat coords p.nodes WCT_K []
      let fr ← hQuery (wireForestRoot posBv.toNat roots)
      match ← verifyHtFast p.nodes p.ctrsHt D_LAYERS posBv.toNat (ansNode fr) with
      | none => pure none
      | some top => if nodeLo top = pk then pure (some ()) else pure none

/-- Identical oracle programs after projecting out the six recovered offsets. -/
theorem ht_project (nodes : Fin TOTAL_NODES → Node) (starts : Fin D_LAYERS → BitVec 24) :
    ∀ rem pos cur, (Option.map Prod.fst <$> collectHt nodes starts rem pos cur) =
      verifyHtFast nodes starts rem pos cur := by
  intro rem
  induction rem with
  | zero => intro pos cur; simp [collectHt,verifyHtFast]
  | succ rem ih =>
    intro pos cur
    simp only [collectHt,verifyHtFast,map_bind]
    congr 1
    funext found
    cases found with
    | none => simp
    | some pair =>
      obtain ⟨c,d⟩ := pair
      dsimp only
      rw [map_bind]
      congr 1
      funext next
      rw [map_bind]
      refine Eq.trans ?_ (ih _ _)
      rw [map_eq_pure_bind]
      congr 1
      funext r
      cases r <;> simp

end ShrincsGolfCandidate.Wct5.GroupedFast

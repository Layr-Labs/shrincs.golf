import ShrincsGolfCandidate.Bgs4.WidthBudget.Law
import ShrincsGolfCandidate.Bgs4.WidthBudget.Moment
import ShrincsGolfCandidate.Bgs4.WidthLift

namespace ShrincsGolfCandidate.Bgs4.WidthBudget
open ShrincsGolf OracleComp OracleSpec Wire Codebook Scheme Budgets
open WidthProjected (run run_bind run_query_bind run_search_mdig run_search_wots run_onlyQueries)
open scoped ENNReal
open private htLayerBlocks htLayerBlocks_eq zSign from ShrincsGolfCandidate.Bgs4.Budgets

abbrev Store := List Node × List (BitVec 24)

def rawPlan : Plan Store (Bytes S_BYTES) where
  decode := WidthBook.decode
  forest := fun sk gd => do
    let (root,fts) ← run (bgsSignFtsM sk gd)
    pure (root, fts, [])
  tree := fun sk l tr lf digits =>
    run (treehashM sk l tr (some lf) (some (htVf digits)) (htHeight l) 0)
  add := fun a _ ctr _ chains auth => (a.1++chains++auth, a.2++[BitVec.ofNat 24 ctr])
  finish := fun r ctr _ a =>
    some (encodeSig ⟨r, fun k => a.1.getD k.val 0,BitVec.ofNat 26 ctr,fun k => a.2.getD k.val 0⟩)

theorem rawCost : CostLaws rawPlan where
  loss := loss
  valid := fun l a v h => ((WidthBook.some_iff l a v).mp h).2.1
  forestCost H sk gd := by
    simp only [rawPlan,compBlocks_bind,compBlocks_pure,Nat.add_zero,WidthAction.blocks_run]
    exact (compBlocks_bgsSignFtsM _ _ _).le
  forestTags sk gd := by
    apply onlyQueries_bind (run_onlyQueries (onlyQueries_bgsSignFtsM sk gd))
    intro x
    exact onlyQueries_pure _ _
  treeCost H sk l tr lf digits hl hv := by
    simp only [rawPlan,WidthAction.blocks_run]
    rw [compBlocks_treehashM _ _ _ _ _ _ (htVf_validSaveV hv)]
    exact (htLayerBlocks_eq hl).le
  treeTags sk l tr lf digits := run_onlyQueries (onlyQueries_treehashM _ _ _ _ _ _ _)

theorem rawLayers (sk : BitVec 128) (rem : Nat) : ∀ pos cur nodes cs,
    run (Scheme.signHtLoop sk rem pos cur nodes cs) =
      signLayers rawPlan sk rem pos cur (nodes,cs.reverse) := by
  induction rem with
  | zero => intros; rfl
  | succ rem ih =>
    intro pos cur nodes cs
    let l : Fin D_LAYERS := ⟨D_LAYERS-(rem+1),by unfold D_LAYERS; omega⟩
    unfold Scheme.signHtLoop signLayers
    rw [run_bind,run_search_wots l]
    apply bind_congr
    intro found
    cases found with
    | none => rfl
    | some result =>
      obtain ⟨ctr,digits⟩ := result
      simp only [run_bind]
      apply bind_congr
      rintro ⟨root,auth,chains⟩
      simpa only [rawPlan,List.reverse_cons] using (ih _ root (nodes++chains++auth) (BitVec.ofNat 24 ctr::cs))

theorem projected_sign_eq (sk : SecretKey) (msg : Message) :
    WidthProjected.sign (sk,msg) = sign rawPlan (sk,msg) := by
  unfold WidthProjected.sign Scheme.signIdeal sign
  rw [run_query_bind]
  apply bind_congr
  intro raw
  rw [WidthAction.reply_other WidthProjected.wots (by rw [queryTag_wirePrfMsg]; decide)
    (by rw [queryTag_wirePrfMsg]; decide)]
  simp only [run_bind,run_search_mdig]
  apply bind_congr
  intro opt
  cases opt with
  | none => rfl
  | some fg =>
    obtain ⟨ctr,gd⟩ := fg
    simp only [run_bind,rawPlan,bind_assoc,pure_bind]
    apply bind_congr
    rintro ⟨root,nodes⟩
    rw [rawLayers]
    apply bind_congr
    rintro (_|⟨_,_⟩) <;> rfl

/-- The exact transformed #167 signer meets the official exponential-moment bound. -/
theorem projected_moment (sk : SecretKey) (msg : Message) :
    V zSign (WidthProjected.sign (sk,msg)) ∅ ≤ (2:ENNReal)^COMPRESSION_TAIL_PARAMETER := by
  rw [projected_sign_eq]
  exact sign_moment rawPlan rawCost _ _

end ShrincsGolfCandidate.Bgs4.WidthBudget

#print axioms ShrincsGolfCandidate.Bgs4.WidthBudget.projected_moment

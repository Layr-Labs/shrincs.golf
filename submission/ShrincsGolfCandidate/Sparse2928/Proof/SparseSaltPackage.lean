/- Completeness and compression budgets on the transmitted 2,926-byte signatures: the public
   variant of the sparse cache package. Honest signatures are normalized, so widening a compacted
   signature gives the signed internal wire back. -/
import ShrincsGolfCandidate.Sparse2928.Proof.SparseCachePackage
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSaltHonest
namespace ShrincsGolfCandidate.Sparse2928.PublicSign.SaltPackage
open ShrincsGolfCandidate.Sparse2928.PublicSign
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist PublicVerify
open _root_.Sparse2928
open scoped ENNReal
set_option maxHeartbeats 600000

/-- The submission on the transmitted 2,926-byte signatures. -/
def entry (layout : Layout) (image : Program→Riscv.Image) : Submission := ⟨⟨2926⟩,layout,image⟩

/-- The three computational output refinements and two numeric compression refinements
needed to transport the public scheme into the competition's single-oracle experiment, on the
transmitted wire: signing compacts the internal signature and verification widens its input. -/
structure EntryRefinement (layout : Layout) (image : Program→Riscv.Image) : Prop where
  queries : ∀ p (i : Input (entry layout image).sizes p),CacheBounds.Fixed ((entry layout image).run p i)
  key : ∀ h sk,(run h ((entry layout image).run .keygen sk)).output=some (run h (PublicKeygen.keygen sk))
  signed : ∀ h sk m,(run h ((entry layout image).run .sign (sk,m))).output=(run h (sign sk m)).map Wire.compact
  verified : ∀ h m pk (w : Wire.Public),
    (run h ((entry layout image).run .verify (m,pk,w))).output=run h (verify m pk (Wire.widen w))
  keyBlocks : ∀ h sk,(run h ((entry layout image).run .keygen sk)).compressions≤365311
  signBlocks : ∀ h sk m,(run h ((entry layout image).run .sign (sk,m))).compressions≤
    SignCost.cost (KeygenCost.weight true) h (sign sk m)

attribute [local irreducible] PublicKeygen.keygen sign verify

theorem honest_result (layout : Layout) (image : Program→Riscv.Image) (ref : EntryRefinement layout image)
    (h : Hash) (sk : SecretKey) (m : Message) :
    let result:= evalWithAnswerFn h ((entry layout image).honest sk m)
    result.success=(run h (sign sk m)).isSome ∧ result.compressions .keygen≤365311 ∧
      result.compressions .sign≤SignCost.cost (KeygenCost.weight true) h (sign sk m) := by
  have kg := ref.key h sk
  have sg := ref.signed h sk m
  have kb := ref.keyBlocks h sk
  have sb := ref.signBlocks h sk m
  unfold run at kg sg kb sb
  simp only [Submission.honest,evalWithAnswerFn_bind,kg,sg,evalWithAnswerFn_pure]
  cases e : evalWithAnswerFn h (sign sk m) with
  | none =>
    have E : run h (sign sk m)=none:=e
    rw [E,Option.map_none]
    exact ⟨rfl,by simpa using kb,by simpa using sb⟩
  | some w =>
    have E : run h (sign sk m)=some w:=e
    have wide : Wire.widen (Wire.compact w)=w:=Wire.widen_compact (normalized_of_sign h sk m w E)
    have vr := (ref.verified h m (run h (PublicKeygen.keygen sk)) (Wire.compact w)).trans
      (by rw [wide];exact sign_verified h sk m w E)
    unfold run at vr
    simp only [Option.map_some,evalWithAnswerFn_bind,evalWithAnswerFn_pure,vr,E,Option.isSome_some]
    exact ⟨rfl,by simpa using kb,by simpa using sb⟩

theorem entry_completeness (layout : Layout) (image : Program→Riscv.Image) (ref : EntryRefinement layout image) :
    (entry layout image).Completeness := by
  intro sk
  let sub:=entry layout image
  let check : FinHash→Bool := fun f=>evalWithAnswerFn (_root_.Sparse2928.extend ∅ f) (sub.everyMessageSucceeds sk)
  have law : 𝒮[withRandomOracle (sub.everyMessageSucceeds sk)] = 𝒮[check <$> drawTable] := by
    rw [withRandomOracle,map_eq_bind_pure_comp]
    exact CacheBounds.eager _ ∅ (CacheBounds.fixed_under (CacheBounds.every_message_bounded sub ref.queries sk) ∅)
  change 1-FAILURE ≤ Pr[= true | withRandomOracle (sub.everyMessageSucceeds sk)]
  rw [←probEvent_eq_eq_probOutput,event_eq_of_law law,probEvent_map]
  apply probEvent_one_sub_le_of_compl_le Package.drawTable_no_failure
  refine (probEvent_mono (q:=fun f=>signingFailure roots (_root_.Sparse2928.extend ∅ f) sk) ?_).trans (any_signing_failure roots sk)
  intro f _ failure
  by_contra good
  exact failure (Package.all_messages_success sub sk _ fun m=>
    (honest_result layout image ref _ sk m).1.trans (guaranteed _ sk m good))

theorem entry_compressions (layout : Layout) (image : Program→Riscv.Image) (ref : EntryRefinement layout image) :
    (entry layout image).CompressionBudgets := by
  intro sk prog budget applicable
  rw [expectation_bind]
  apply expectedValue_le_of_le
  intro m
  rw [CacheBounds.compact_expectation _ ref.queries]
  cases prog <;> simp only [Program.budget,Option.some.injEq,reduceCtorEq] at applicable
  · subst budget
    apply expectedValue_le_of_le
    intro f
    exact Package.moment_of_bound _ _ (by decide) ((honest_result layout image ref _ sk m).2.1.trans (by decide))
  · subst budget
    refine (expectedValue_mono drawTable ?_).trans (signing_moment sk m)
    intro f
    apply ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact_mod_cast (honest_result layout image ref (_root_.Sparse2928.extend ∅ f) sk m).2.2

end ShrincsGolfCandidate.Sparse2928.PublicSign.SaltPackage
#print axioms ShrincsGolfCandidate.Sparse2928.PublicSign.SaltPackage.entry_completeness
#print axioms ShrincsGolfCandidate.Sparse2928.PublicSign.SaltPackage.entry_compressions

import ShrincsGolfCandidate.Sparse2928.Proof.SparseCacheBounds
namespace Sparse2928.CacheBounds
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist BigOperators
open ShrincsGolfCandidate.V3 Spec
open scoped ENNReal
set_option maxHeartbeats 650000
set_option maxRecDepth 12000
private theorem honest_bounded (sub : Submission) (hbnd : ∀ p (i : Input sub.sizes p), Fixed (sub.run p i)) (sk : SecretKey) (msg : Message) :
    Fixed (sub.honest sk msg) := by
  unfold Submission.honest
  apply fixed_bind (hbnd .keygen sk)
  intro kg
  split
  · apply fixed_bind (hbnd .sign (sk, msg))
    intro sg
    split
    · apply fixed_bind (hbnd .verify _)
      intro vr
      exact fixed_pure _
    · exact fixed_pure _
  · exact fixed_pure _

theorem every_message_bounded (sub : Submission) (hbnd : ∀ p (i : Input sub.sizes p), Fixed (sub.run p i)) (sk : SecretKey) :
    Fixed (sub.everyMessageSucceeds sk) := by
  have loop (messages : List Message) (ok : Bool) :
      Fixed (forIn messages ok fun msg yes => do
        let result ← sub.honest sk msg
        pure (ForInStep.yield (yes && result.success))) := by
    induction messages generalizing ok with
    | nil => exact fixed_pure _
    | cons msg messages ih =>
      rw [List.forIn_cons]
      simp only [bind_assoc, pure_bind]
      exact fixed_bind (honest_bounded sub hbnd sk msg) (fun _ => ih _)
  simpa only [Submission.everyMessageSucceeds, bind_pure] using loop Finset.univ.toList true

theorem compact_expectation (sub : Submission) (hbnd : ∀ p (i : Input sub.sizes p), Fixed (sub.run p i)) (sk : SecretKey) (msg : Message)
    (value : HonestResult → ENNReal) :
    expectedValue (withRandomOracle (sub.honest sk msg)) value =
      expectedValue drawTable (fun f => value (evalWithAnswerFn (extend ∅ f) (sub.honest sk msg))) := by
  rw [withRandomOracle, expectation_eq_of_law (eager _ ∅ (fixed_under (honest_bounded sub hbnd sk msg) ∅)),
    expectation_bind]
  simp only [expectation_pure]

end Sparse2928.CacheBounds
namespace ShrincsGolfCandidate.Sparse2928.PublicSign.CachePackage
open ShrincsGolfCandidate.Sparse2928.PublicSign
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist PublicVerify
open _root_.Sparse2928
open scoped ENNReal
set_option maxHeartbeats 600000

/-- The three computational output refinements and two numeric compression refinements
needed to transport the public scheme into the competition's single-oracle experiment. -/
structure EntryRefinement (layout : Layout) (image : Program→Riscv.Image) : Prop where
  queries : ∀ p (i : Input (entry layout image).sizes p),CacheBounds.Fixed ((entry layout image).run p i)
  key : ∀ h sk,(run h ((entry layout image).run .keygen sk)).output=some (run h (PublicKeygen.keygen sk))
  signed : ∀ h sk m,(run h ((entry layout image).run .sign (sk,m))).output=run h (sign sk m)
  verified : ∀ h m pk w,(run h ((entry layout image).run .verify (m,pk,w))).output=run h (verify m pk w)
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
    rw [E]
    exact ⟨rfl,by simpa using kb,by simpa using sb⟩
  | some w =>
    have E : run h (sign sk m)=some w:=e
    have vr := (ref.verified h m (run h (PublicKeygen.keygen sk)) w).trans (sign_verified h sk m w E)
    unfold run at vr
    simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure,vr,E,Option.isSome_some]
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

end ShrincsGolfCandidate.Sparse2928.PublicSign.CachePackage
#print axioms ShrincsGolfCandidate.Sparse2928.PublicSign.CachePackage.entry_completeness
#print axioms ShrincsGolfCandidate.Sparse2928.PublicSign.CachePackage.entry_compressions

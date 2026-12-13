import ShrincsGolfCandidate.Match.RedBillDet7
import ShrincsGolfCandidate.Match.RedPkJRun
import ShrincsGolfCandidate.S2795.RedFail

/-!
# The law of the failed leaves (`RedPkJFail.lean`)

On uniform secrets and a uniform counter table, leaves fail at most as often as independent leaves with probability `pLeaf`. Layer 0 reads the counter table, layers 1 to 3
the search in the tree below. The product law is `CapU.Places.fail_law`.
-/

set_option exponentiation.threshold 1000

namespace ShrincsGolfCandidate.S2769.Red.PkJ

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2769.Security (FailLaw alive leafOf pLeaf ofQ)
open ShrincsGolfCandidate.S2795.BudF (pr pr_mono pr_equiv pr_prod sum_div_card_le)
open ShrincsGolfCandidate.S2795.Red (CtrN ctrN finite_bitVec256)
open ShrincsGolfCandidate.S2769.Red.PkACD (finite_sTree SiteTab StartTab MidTab finite_siteTab finite_startTab finite_midTab)
open ShrincsGolfCandidate.S2769.CapU (key key_inj pF Low Free joinS joinS_self joinS_free joinS_low Hi Qm placesOf wordsH pr_part)
open scoped BigOperators ENNReal

attribute [local instance 10] Classical.propDecidable

theorem finite_wotsLeaf : Finite WotsLeaf := CapU.finite_wotsLeaf

theorem key_at (l : Fin 4) (p : HTPos) : key (wotsLeafAt l p) = leafOf l p := CapU.key_at l p

/-- Leaves without a word, with the addresses of `Security.leafOf`. -/
def failsOf (W : CWords) : Set (Fin 4 × Nat) := {x | ∃ w, key w = x ∧ W w = none}

theorem mem_failsOf {W : CWords} {w : WotsLeaf} : key w ∈ failsOf W ↔ W w = none :=
  ⟨fun ⟨_, e, f⟩ => key_inj e ▸ f, fun f => ⟨_, rfl, f⟩⟩

/-- **A position is alive if its four leaves find a word.** -/
theorem mem_alive {W : CWords} {p : HTPos} : p ∈ alive (failsOf W) ↔ AliveAt W p := by
  unfold alive AliveAt
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  refine forall_congr' fun l => ?_
  rw [show leafOf l p = key (wotsLeafAt l p) from (key_at l p).symm, mem_failsOf, ← Option.ne_none_iff_isSome]

/-! ### Independence -/

/-- The secrets without the streams below the leaves of layers 1 to 3. -/
abbrev RestP : Type := SecretKey × StartTab × SiteTab × (Free → TimeN → BitVec 256) × RootTab × MidTab

/-- Secrets, counter table and unused digest answers: the rest, and the table that the leaves read. -/
noncomputable def splitHi : (Plant × CtrTab) × (Qm → BitVec 256) ≃ RestP × (Hi Qm → BitVec 256) where
  toFun x := ((x.1.1.key, (x.1.1.gs, x.1.1.co), x.1.1.av, fun y => x.1.1.sr y.1, x.1.1.rt, x.1.1.mid), Sum.elim (fun y => x.1.1.sr y.1.1 y.2) (Sum.elim (fun y => x.1.2 y.1 y.2) x.2))
  invFun x := ((⟨x.1.1, x.1.2.1.1, x.1.2.1.2, x.1.2.2.1, joinS x.1.2.2.2.1 fun y i => x.2 (.inl (y, i)), x.1.2.2.2.2.1, x.1.2.2.2.2.2⟩, fun w c => x.2 (.inr (.inl (w, c)))), fun d => x.2 (.inr (.inr d)))
  left_inv x := by
    obtain ⟨⟨⟨k, gs, co, av, sr, rt, md⟩, raw⟩, g⟩ := x
    exact congrArg (fun s => ((Plant.mk k gs co av s rt md, raw), g)) (joinS_self sr)
  right_inv x := Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun y => joinS_free x.1.2.2.2.1 (fun y i => x.2 (.inl (y, i))) y.2) rfl)))) (by
    funext k
    rcases k with ⟨y, i⟩ | k | k
    · exact congrFun (joinS_low x.1.2.2.2.1 (fun y i => x.2 (.inl (y, i))) y.2) i
    · rfl
    · rfl)

theorem words_split (x : (Plant × CtrTab) × (Qm → BitVec 256)) : wordsH Qm (splitHi x).1.2.2.2.1 (splitHi x).2 = wordsOf x.1.1.sr x.1.2 :=
  congrArg (fun s => wordsOf s x.1.2) (joinS_self x.1.1.sr)

theorem words_fail [Fintype (Plant × CtrTab)] (F : Finset WotsLeaf) : pr (fun x : Plant × CtrTab => ∀ w ∈ F, wordsOf x.1.sr x.2 w = none) ≤ ∏ w ∈ F, pF w.l.val := by
  have := finite_siteTab; have := finite_startTab; have := finite_sTree; have := finite_bitVec256; have := finite_wotsLeaf; have := finite_midTab
  have := PkACD.finite_rootTab
  have : Finite SecretKey := finite_bitVec256
  have : Nonempty CoefTab := ⟨fun _ _ => ⟨0, pF_pos⟩⟩
  let _ : Fintype WotsLeaf := Fintype.ofFinite _
  let _ : Fintype Low := Fintype.ofFinite _
  let _ : Fintype RestP := Fintype.ofFinite _
  let R : RestP × (Hi Qm → BitVec 256) → Prop := fun y => ∀ w ∈ F, wordsH Qm y.1.2.2.2.1 y.2 w = none
  rw [← pr_part (Equiv.refl ((Plant × CtrTab) × (Qm → BitVec 256))) fun x : Plant × CtrTab => ∀ w ∈ F, wordsOf x.1.sr x.2 w = none]
  refine (pr_mono (Q := fun x => R (splitHi x)) fun x hx w hw => (congrFun (words_split x) w).trans (hx w hw)).trans ((pr_equiv splitHi R).le.trans ?_)
  rw [pr_prod]
  exact sum_div_card_le _ _ fun a => (placesOf Qm (Finset.Subset.refl _) a.2.2.2.1 fun _ => 0).fail_law F

theorem prob_pair {A B : Type} [SampleableType A] [SampleableType B] [Fintype A] [Fintype B] [Nonempty B] (P : A × B → Prop) :
    Pr[P | ($ᵗ A : ProbComp A) >>= fun a => ($ᵗ B : ProbComp B) >>= fun b => pure (a, b)] = pr P := by
  rw [pr_prod, probEvent_bind_eq_tsum, tsum_fintype, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [probOutput_uniformSample, mul_comm]
  congr 1
  rw [← CapU.pr_unif (A := B)]
  rw [bind_pure_comp, probEvent_map]; rfl

/-- **Lemma 13.** Leaves fail independently, with the probability of the sheet. -/
theorem failLaw_raw : FailLaw (($ᵗ Plant : ProbComp Plant) >>= fun w => ($ᵗ CtrTab : ProbComp CtrTab) >>= fun raw => pure (w, raw)) fun x => failsOf (wordsOf x.1.sr x.2) := fun F => by
  have := finite_plant; have := finite_ctrTab; have := finite_wotsLeaf
  let _ : Fintype Plant := Fintype.ofFinite _
  let _ : Fintype CtrTab := Fintype.ofFinite _
  let _ : Fintype WotsLeaf := Fintype.ofFinite _
  by_cases hF : ∀ x ∈ F, ∃ w, key w = x
  · have e : F = (Finset.univ.filter fun w => key w ∈ F).image key := by
      ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hx => by obtain ⟨w, rfl⟩ := hF x hx; exact ⟨w, hx, rfl⟩, fun ⟨w, hw, e⟩ => e ▸ hw⟩
    rw [prob_pair]
    refine le_trans (pr_mono (Q := fun x : Plant × CtrTab => ∀ w ∈ Finset.univ.filter fun w => key w ∈ F, wordsOf x.1.sr x.2 w = none) fun x hg w hw => mem_failsOf.1 (hg (key w) (Finset.mem_filter.1 hw).2)) ((words_fail (Finset.univ.filter fun w => key w ∈ F)).trans (le_of_eq ?_))
    conv_rhs => rw [e]
    rw [Finset.prod_image fun x _ y _ h => key_inj h]
    exact Finset.prod_congr rfl fun w _ => congrArg ENNReal.ofReal (S2769.Tail.pR_eq w.l.val).symm
  · refine le_trans (le_of_eq (probEvent_eq_zero fun raw _ hg => hF fun x hx => ?_)) bot_le
    obtain ⟨w, e, -⟩ := hg x hx; exact ⟨w, e⟩

/-- Later draws that keep the failed leaves. -/
theorem FailLaw.next {α Env : Type} {σ : ProbComp α} {τ : α → ProbComp Env} {f : α → Set (Fin 4 × Nat)} {fails : Env → Set (Fin 4 × Nat)}
    (h : FailLaw σ f) (hf : ∀ a, ∀ e ∈ support (τ a), fails e = f a) : FailLaw (σ >>= τ) fails := fun F =>
  (probEvent_bind_le_probEvent fun a _ hn => probEvent_eq_zero fun e he hg => hn fun x hx => hf a e he ▸ hg x hx).trans (h F)

end ShrincsGolfCandidate.S2769.Red.PkJ

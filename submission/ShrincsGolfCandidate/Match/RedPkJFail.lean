-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.RedBillDet7
import ShrincsGolfCandidate.Match.RedPkJRun
import ShrincsGolfCandidate.S2795.RedFail

import ShrincsGolfCandidate.Match.UnsentBill2
import ShrincsGolfCandidate.Match.RedPkB1

/-! The joint failure law for the projected environment. Exchange one
leaf's fixed answers and first-read stream at a time. Every other
search keeps its complete run, including failed attempts. -/

namespace ShrincsGolfCandidate.S2769.Red.PkJ

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2769.CapU.RowTail (leaf)
open ShrincsGolfCandidate.S2795.Security (ofQ)
open ShrincsGolfCandidate.S2795.BudF (pr pr_mono pr_equiv pr_prod sum_div_card_le)
open ShrincsGolfCandidate.S2795.Red (CtrN ctrN finite_bitVec256)
open ShrincsGolfCandidate.S2769.CapU (key key_inj pF pr_part)
open scoped BigOperators ENNReal

attribute [local instance 10] Classical.propDecidable

noncomputable def rowAlive (fails : Set (Fin 4 × Nat)) : Finset HTPos :=
  Finset.univ.filter fun p => ∀ l, leaf l p ∉ fails

def RowFailLaw {Env : Type} (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat)) : Prop :=
  ∀ F : Finset (Fin 4 × Nat), Pr[fun e => ∀ x ∈ F, x ∈ fails e | σ] ≤
    ∏ x ∈ F, ofQ (Match2769.pL x.1.val)

theorem finite_wotsLeaf : Finite WotsLeaf := CapU.finite_wotsLeaf

theorem key_at (l : Fin 4) (p : HTPos) : key (wotsLeafAt l p) = leaf l p := CapU.key_at l p

/-- Leaves without a word, with the addresses of `CapU.RowTail.leaf`. -/
def failsOf (W : CWords) : Set (Fin 4 × Nat) := {x | ∃ w, key w = x ∧ W w = none}

theorem mem_failsOf {W : CWords} {w : WotsLeaf} : key w ∈ failsOf W ↔ W w = none :=
  ⟨fun ⟨_, e, f⟩ => key_inj e ▸ f, fun f => ⟨_, rfl, f⟩⟩

/-- **A position is alive if its four leaves find a word.** -/
theorem mem_alive {W : CWords} {p : HTPos} : p ∈ rowAlive (failsOf W) ↔ AliveAt W p := by
  unfold rowAlive AliveAt
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  refine forall_congr' fun l => ?_
  rw [show leaf l p = key (wotsLeafAt l p) from (key_at l p).symm, mem_failsOf, ← Option.ne_none_iff_isSome]


def Miss (w : Plant) (f : WotsLeaf) : Prop := pairA w.vals (w.sr f.sub) f.sub = none

theorem miss_iff (w : Plant) (raw : CtrTab) (f : WotsLeaf) :
    wordsOf w.vals w.sr raw f = none ↔ Miss w f := by
  have e := SignU.word_some w raw f
  unfold Miss
  simp only [SignU.selected] at e
  cases hw : wordsOf w.vals w.sr raw f <;> cases hp : pairA w.vals (w.sr f.sub) f.sub <;> simp_all

theorem miss_other (w : Plant) (f g : WotsLeaf) (h : g ≠ f) (x : PkF.HT.Draw) :
    Miss (PkF.HT.put f.sub w x) g ↔ Miss w g := by
  unfold Miss pairA
  rw [PkF.HT.remote_run w x (fun e => h (sub_injA e))]

section
variable [Fintype Site]

theorem miss_price (w : Plant) (f : WotsLeaf) :
    pr (fun x : PkF.HT.Draw => Miss (PkF.HT.put f.sub w x) f) ≤ pF f.l.val := by
  have he (x : PkF.HT.Draw) : Miss (PkF.HT.put f.sub w x) f =
      (pairU (skipOK f.l.val) (Leak.refresh w.vals x.1) (stream x.2) f = none) := by
    rw [Miss,← pairA_some (sub_up f),pairA,pairA,PkF.HT.local_run]
  simp_rw [he]
  rw [pr_prod]
  have h := Leak.unsent_le_all w.vals f (CapU.listLaws w.vals f)
  rw [probEvent_bind_eq_expectedValue,S2795.Red.Gen.ev_uniform,mul_comm,← div_eq_mul_inv] at h
  refine le_trans (le_of_eq ?_) h
  refine congrArg (· / _) (Finset.sum_congr rfl fun b _ => ?_)
  rw [← CapU.pr_unif]
  let g := fun a : PkF.Strm => pairU (skipOK f.l.val) (Leak.refresh w.vals b) (stream a) f
  have hm := probEvent_map ($ᵗ PkF.Strm) g (fun x => x = none)
  rw [map_eq_bind_pure_comp] at hm
  exact hm.symm

variable [Fintype Plant]
theorem miss_insert (f : WotsLeaf) (F : Finset WotsLeaf) (hf : f ∉ F) :
    pr (fun w : Plant => ∀ g ∈ insert f F, Miss w g) ≤
      pF f.l.val * pr (fun w : Plant => ∀ g ∈ F, Miss w g) := by
  let P := fun w : Plant => ∀ g ∈ F, Miss w g
  let B := fun w : Plant => ∀ g ∈ insert f F, Miss w g
  have h (w : Plant) : pr (fun x : PkF.HT.Draw => B (PkF.HT.put f.sub w x)) ≤
      if P w then pF f.l.val else 0 := by
    split
    · exact (pr_mono fun x hx => hx f (Finset.mem_insert_self ..)).trans (miss_price w f)
    · rename_i hn
      refine le_trans (b := pr (fun _ : PkF.HT.Draw => False)) (pr_mono ?_) S2795.BudF.pr_false.le
      exact fun x hx => hn fun g hg => (miss_other w f g (by rintro rfl; contradiction) x).mp
        (hx g (Finset.mem_insert_of_mem hg))
  rw [← pr_part (PkF.HT.swap f.sub) B,pr_prod]
  refine le_trans (ENNReal.div_le_div_right (Finset.sum_le_sum fun w _ => h w) _) ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  change _ ≤ _ * pr P
  rw [pr,mul_div_assoc]
  apply le_of_eq; congr 4; ext a; simp only [Finset.mem_filter]

theorem miss_all (F : Finset WotsLeaf) :
    pr (fun w : Plant => ∀ g ∈ F, Miss w g) ≤ ∏ g ∈ F, pF g.l.val := by
  induction F using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; apply S2795.BudF.pr_le_one
  | @insert f F hf ih =>
    rw [Finset.prod_insert hf]
    exact (miss_insert f F hf).trans (mul_le_mul_right ih _)

theorem words_fail [Fintype CtrTab] (F : Finset WotsLeaf) :
    pr (fun x : Plant × CtrTab => ∀ g ∈ F, wordsOf x.1.vals x.1.sr x.2 g = none) ≤
      ∏ g ∈ F, pF g.l.val := by
  simp_rw [miss_iff]
  exact (pr_part (Equiv.refl (Plant × CtrTab)) (fun w => ∀ g ∈ F, Miss w g)).trans_le (miss_all F)
end

theorem prob_pair {A B : Type} [SampleableType A] [SampleableType B] [Fintype A] [Fintype B] [Nonempty B] (P : A × B → Prop) :
    Pr[P | ($ᵗ A : ProbComp A) >>= fun a => ($ᵗ B : ProbComp B) >>= fun b => pure (a, b)] = pr P := by
  rw [pr_prod, probEvent_bind_eq_tsum, tsum_fintype, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [probOutput_uniformSample, mul_comm]
  congr 1
  rw [← CapU.pr_unif (A := B)]
  rw [bind_pure_comp, probEvent_map]; rfl

/-- **Lemma 13.** Leaves fail independently, with the probability of the sheet. -/
theorem failLaw_raw : RowFailLaw (($ᵗ Plant : ProbComp Plant) >>= fun w => ($ᵗ CtrTab : ProbComp CtrTab) >>= fun raw => pure (w, raw)) fun x => failsOf (wordsOf x.1.vals x.1.sr x.2) := fun F => by
  have := finite_plant; have := finite_ctrTab; have := finite_wotsLeaf
  let _ : Fintype Site := @Fintype.ofFinite _ PkACD.finite_site
  let _ : Fintype Plant := Fintype.ofFinite _
  let _ : Fintype CtrTab := Fintype.ofFinite _
  let _ : Fintype WotsLeaf := Fintype.ofFinite _
  by_cases hF : ∀ x ∈ F, ∃ w, key w = x
  · have e : F = (Finset.univ.filter fun w => key w ∈ F).image key := by
      ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hx => by obtain ⟨w, rfl⟩ := hF x hx; exact ⟨w, hx, rfl⟩, fun ⟨w, hw, e⟩ => e ▸ hw⟩
    rw [prob_pair]
    refine le_trans (pr_mono (Q := fun x : Plant × CtrTab => ∀ w ∈ Finset.univ.filter fun w => key w ∈ F, wordsOf x.1.vals x.1.sr x.2 w = none) fun x hg w hw => mem_failsOf.1 (hg (key w) (Finset.mem_filter.1 hw).2)) ((words_fail (Finset.univ.filter fun w => key w ∈ F)).trans (le_of_eq ?_))
    conv_rhs => rw [e]
    rw [Finset.prod_image fun x _ y _ h => key_inj h]
    exact Finset.prod_congr rfl fun w _ => CapU.pF_eq w.l.val
  · refine le_trans (le_of_eq (probEvent_eq_zero fun raw _ hg => hF fun x hx => ?_)) bot_le
    obtain ⟨w, e, -⟩ := hg x hx; exact ⟨w, e⟩

/-- Later draws that keep the failed leaves. -/
theorem FailLaw.next {α Env : Type} {σ : ProbComp α} {τ : α → ProbComp Env} {f : α → Set (Fin 4 × Nat)} {fails : Env → Set (Fin 4 × Nat)}
    (h : RowFailLaw σ f) (hf : ∀ a, ∀ e ∈ support (τ a), fails e = f a) : RowFailLaw (σ >>= τ) fails := fun F =>
  (probEvent_bind_le_probEvent fun a _ hn => probEvent_eq_zero fun e he hg => hn fun x hx => hf a e he ▸ hg x hx).trans (h F)

end ShrincsGolfCandidate.S2769.Red.PkJ

import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairCoalesceV5
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairObservationAverageV5

/-! Transport a continuation bound to the posterior at the next layer. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180

open Occ TransitionAverage
open ShrincsGolfCandidate.RhoB2.DeBruijn

noncomputable def pairLawRun {q : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits) (r : ℕ)
    {target : Fin 2 → Owner} {p : ℚ} (law : PairOwnerLaw q target p) : ℚ :=
  productMean law.mass (fun owners => run digits r (fun a => (owners a).val) (fun i => (target i).val))

def tagsMatch (target : Fin 2 → Owner) : Prop :=
  OwnerTransition.tag (target 0).val = OwnerTransition.tag (target 1).val

instance (target : Fin 2 → Owner) : Decidable (tagsMatch target) :=
  inferInstanceAs (Decidable (_ = _))

theorem next_tagsMatch (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank) :
    tagsMatch (fun i => nextOwner (target i) (fresh i).1) ↔ leafTag (fresh 0).1 = leafTag (fresh 1).1 := by
  have h (x : Owner) (l : Fin 32) : OwnerTransition.tag (nextOwner x l).val = (leafTag l).val := by
    simp only [nextOwner, OwnerTransition.next, OwnerTransition.tag, leafTag, Fin.val_mk]
    omega
  simp only [tagsMatch, h, Fin.val_inj]

def ownerContinuationValue (g : ℕ → ℚ) (A B : ℕ → ℕ → ℕ → ℚ)
    (target : Fin 2 → Owner) (a b k : ℕ) : ℚ :=
  if target 0 = target 1 then g a else if tagsMatch target then A a b k else B a b k

set_option maxRecDepth 8192 in
/-- The observed continuation satisfies the induction hypothesis after
    merging equal successors or retaining the two distinct successor sets. -/
theorem posterior_pair_bound {q r : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits)
    {target : Fin 2 → Owner} {p : ℚ} (law : PairOwnerLaw q target p)
    (g : ℕ → ℚ) (A B : ℕ → ℕ → ℕ → ℚ)
    (hRun : ∀ (next : Fin 2 → Owner) (post : PairOwnerLaw q next (8 / 31)),
      (next 0 = next 1 → post.hot = ∅) → post.hot.card ≤ 10 →
      pairLawRun digits r post ≤ ownerContinuationValue g A B next (post.active 0).card (post.active 1).card post.hot.card)
    (owners : Fin q → Owner) (ho : ∀ a, 0 < law.mass a (owners a)) (fresh : Fin 2 → LeafRank)
    (seen : Fin q → PairObservation)
    (hs : ∀ a, 0 < observationMass (uniformMass LeafRank) (revealPair (pairKeep law) owners target fresh a) (seen a))
    (hc : revealedCovers digits (pairKeep law) owners target fresh seen) :
    pairLawRun digits r (revealedPairLaw (pairKeep law) owners target fresh seen hs) ≤
      observedPairValue g (if leafTag (fresh 0).1 = leafTag (fresh 1).1 then A else B) target fresh
        (pairActive seen 0).card (pairActive seen 1).card (recordedHot (pairKeep law) owners target seen).card := by
  let next (i : Fin 2) := nextOwner (target i) (fresh i).1
  let post := revealedPairLaw (pairKeep law) owners target fresh seen hs
  by_cases hd : next 0 = next 1
  · let shared := revealedCoalescedLaw (pairKeep law) owners target fresh hd seen hs
    let M := (sharedPairOwnerLaw hd shared).weakenColdTag (upper := 8 / 31) (by norm_num)
    have h := hRun next M (fun _ => rfl) (by change (∅ : Finset (Fin q)).card ≤ 10; simp)
    change pairLawRun digits r M ≤ _ at h
    unfold ownerContinuationValue at h
    rw [if_pos hd] at h
    have he : ¬ distinctNext target fresh := fun hn => hn hd
    rw [observedPairValue, if_neg he]
    change (productMean (revealPosterior (pairKeep law) owners target fresh seen) (fun ys =>
      run digits r (fun a => (ys a).val) (fun i => (next i).val))) ≤ g (pairActive seen 0).card at h ⊢
    exact h
  · have hh := pairKeep_hot_card_le law owners ho fresh seen hs hd hc
    have h := hRun next post (fun he => (hd he).elim) hh
    have he : distinctNext target fresh := hd
    have ht := next_tagsMatch target fresh
    rw [observedPairValue, if_pos he]
    simp only [ownerContinuationValue, if_neg hd, post, revealedPairLaw] at h
    by_cases hTag : leafTag (fresh 0).1 = leafTag (fresh 1).1
    · rw [if_pos hTag]
      rw [if_pos (ht.mpr hTag)] at h
      exact h
    · rw [if_neg hTag]
      rw [if_neg (fun h => hTag (ht.mp h))] at h
      exact h

end ShrincsGolfCandidate.Bgs4.Ext2899.D180

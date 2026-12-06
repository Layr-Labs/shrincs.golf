import ShrincsGolfCandidate.Bgs4.Ext2899.D180.LeafRelabelV5
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairConditionV5

/-! Relabeling fresh leaves while preserving the two-target layer observations. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180

open Occ
open ShrincsGolfCandidate.RhoB2.DeBruijn
open scoped BigOperators

theorem leafClass_relabel (block : Fin 8) (k : Fin 4) (target x : Fin 32) :
    leafClass (relabelLeaf block k target) (relabelLeaf block k x) = leafClass target x := by
  have ho := (leafClass_eq_iff target x (leafClass target x)).mp rfl
  apply (leafClass_eq_iff _ _ _).mpr
  cases h : leafClass target x with
  | none =>
    simp only [h, classLeaves, Finset.mem_singleton] at ho
    simpa only [classLeaves, Finset.mem_singleton] using congrArg (relabelLeaf block k) ho
  | some d =>
    simp only [h, classLeaves, OccLocal.mem_splitLeaves_iff] at ho
    simp only [classLeaves, OccLocal.mem_splitLeaves_iff, BgsLocal.divergesAt]
    exact ⟨(sharesPrefix_relabel block k d.val (by omega) x target).mpr ho.1,
      fun hn => ho.2 ((sharesPrefix_relabel block k (d.val + 1) (by omega) x target).mp hn)⟩

def relabelByTag (tag : ℕ) (block : Fin 8) (k : Fin 4) (owner : Owner) (lr : LeafRank) : LeafRank :=
  if OwnerTransition.tag owner.val = tag then (relabelLeaf block k lr.1, lr.2) else lr

theorem relabelByTag_involutive (tag : ℕ) (block : Fin 8) (k : Fin 4) (owner : Owner) (lr : LeafRank) :
    relabelByTag tag block k owner (relabelByTag tag block k owner lr) = lr := by
  by_cases h : OwnerTransition.tag owner.val = tag
  · simp [relabelByTag, h, relabelLeaf_involutive]
  · simp [relabelByTag, h]

def relabelByTagEquiv (tag : ℕ) (block : Fin 8) (k : Fin 4) (owner : Owner) : LeafRank ≃ LeafRank where
  toFun := relabelByTag tag block k owner
  invFun := relabelByTag tag block k owner
  left_inv := relabelByTag_involutive tag block k owner
  right_inv := relabelByTag_involutive tag block k owner

private theorem relabelLeaf_eq_iff (block : Fin 8) (k : Fin 4) (x y : Fin 32) :
    relabelLeaf block k x = relabelLeaf block k y ↔ x = y := by
  constructor
  · intro h
    simpa only [relabelLeaf_involutive] using congrArg (relabelLeaf block k) h
  · exact congrArg _

theorem next_relabel_eq_iff (tag : ℕ) (block : Fin 8) (k : Fin 4)
    (owner target : Owner) (x t : LeafRank) :
    nextOwner owner (relabelByTag tag block k owner x).1 = nextOwner target (relabelByTag tag block k target t).1 ↔
      nextOwner owner x.1 = nextOwner target t.1 := by
  simp only [nextOwner, Fin.ext_iff, OwnerTransition.next_eq_iff]
  apply and_congr_right
  intro h
  by_cases ht : OwnerTransition.tag target.val = tag
  · have ho := h.trans ht
    simpa only [relabelByTag, ho, ht, ↓reduceIte, Fin.ext_iff] using relabelLeaf_eq_iff block k x.1 t.1
  · have ho : OwnerTransition.tag owner.val ≠ tag := fun h' => ht (h.symm.trans h')
    simp only [relabelByTag, ho, ht, ↓reduceIte]

theorem observeAt_relabel {q : ℕ} (owners : Fin q → Owner) (target : Owner) (t : LeafRank)
    (tag : ℕ) (block : Fin 8) (k : Fin 4) (a : Fin q) (x : LeafRank) :
    observeAt owners target (relabelByTag tag block k target t) a (relabelByTag tag block k (owners a) x) =
      observeAt owners target t a x := by
  by_cases h : owners a = target
  · simp only [observeAt, observe, h, decide_true, ↓reduceIte]
    by_cases ht : OwnerTransition.tag target.val = tag <;>
      simp [relabelByTag, ht, leafClass_relabel]
  · simp only [observeAt, observe, h, decide_false, Bool.false_eq_true, if_false]
    have he := next_relabel_eq_iff tag block k (owners a) target x t
    simp only [Fin.ext_iff, nextOwner] at he
    simp only [child, he] <;> rfl

theorem observePair_relabel {q : ℕ} (owners : Fin q → Owner) (target : Fin 2 → Owner)
    (fresh : Fin 2 → LeafRank) (tag : ℕ) (block : Fin 8) (k : Fin 4) (a : Fin q) (x : LeafRank) :
    observePair owners target (fun i => relabelByTag tag block k (target i) (fresh i))
        a (relabelByTag tag block k (owners a) x) =
      observePair owners target fresh a x := by
  simp only [observePair, observeAt_relabel]

private theorem xorTag_count (x y : Fin 4) :
    (Finset.univ.filter (fun k : Fin 4 => xorTag k x = y)).card = 1 := by
  have he (k : Fin 4) : xorTag k x = y ↔ k = xorTag x y := by
    rw [xorTag_comm k]
    exact ⟨fun h => by simpa only [xorTag_involutive] using congrArg (xorTag x) h,
      fun h => by rw [h, xorTag_involutive]⟩
  have hs : Finset.univ.filter (fun k : Fin 4 => xorTag k x = y) = {xorTag x y} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, he]
  rw [hs, Finset.card_singleton]

/-- Among the four relabelings of the first target's subtree, at most
    one makes the tags equal when the two successor owners are distinct. -/
theorem aligned_relabels_le (left right : Owner) (x y : LeafRank) (block : Fin 8) (hb : leafBlock x.1 = block)
    (hDistinct : nextOwner left x.1 ≠ nextOwner right y.1) :
    (Finset.univ.filter (fun k : Fin 4 =>
      let tag := OwnerTransition.tag left.val
      leafTag (relabelByTag tag block k left x).1 = leafTag (relabelByTag tag block k right y).1)).card ≤ 1 := by
  have hl (k : Fin 4) :
      leafTag (relabelByTag (OwnerTransition.tag left.val) block k left x).1 = xorTag k (leafTag x.1) := by
    simp [relabelByTag, leafTag_relabel_eq, hb]
  by_cases h : OwnerTransition.tag right.val = OwnerTransition.tag left.val ∧ leafBlock y.1 = block
  · have htags : leafTag x.1 ≠ leafTag y.1 := by
      intro he
      apply hDistinct
      have hxy : x.1 = y.1 := by
        rw [← joinLeaf_split x.1, ← joinLeaf_split y.1, hb, h.2, he]
      apply Fin.ext
      exact OwnerTransition.next_eq_iff.mpr ⟨h.1.symm, hxy⟩
    have hr (k : Fin 4) :
        leafTag (relabelByTag (OwnerTransition.tag left.val) block k right y).1 = xorTag k (leafTag y.1) := by
      simp [relabelByTag, leafTag_relabel_eq, h.1, h.2]
    have hs : (Finset.univ.filter (fun k : Fin 4 =>
      leafTag (relabelByTag (OwnerTransition.tag left.val) block k left x).1 =
        leafTag (relabelByTag (OwnerTransition.tag left.val) block k right y).1)) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hl, hr, Finset.notMem_empty, iff_false]
      intro he
      have he' := congrArg (xorTag k) he
      rw [xorTag_involutive, xorTag_involutive] at he'
      exact htags he'
    rw [hs, Finset.card_empty]
    decide
  · have he (k : Fin 4) : leafTag (relabelByTag (OwnerTransition.tag left.val) block k right y).1 = leafTag y.1 := by
      by_cases ht : OwnerTransition.tag right.val = OwnerTransition.tag left.val
      · have hb' : leafBlock y.1 ≠ block := fun h' => h ⟨ht, h'⟩
        simp only [relabelByTag, ht, ↓reduceIte, leafTag_relabel_eq, hb']
      · simp only [relabelByTag, ht, ↓reduceIte]
    have hs : (Finset.univ.filter (fun k : Fin 4 =>
      leafTag (relabelByTag (OwnerTransition.tag left.val) block k left x).1 =
        leafTag (relabelByTag (OwnerTransition.tag left.val) block k right y).1)) =
        Finset.univ.filter (fun k : Fin 4 => xorTag k (leafTag x.1) = leafTag y.1) := by
      ext k
      simp only [he, hl, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hs, xorTag_count]

abbrev PairStage (q : ℕ) := (Fin 2 → LeafRank) × (Fin q → LeafRank)

def relabelStage {q : ℕ} (owners : Fin q → Owner) (target : Fin 2 → Owner)
    (block : Fin 8) (k : Fin 4) : PairStage q ≃ PairStage q :=
  let tag := OwnerTransition.tag (target 0).val
  let transform (z : PairStage q) : PairStage q :=
    (fun i => relabelByTag tag block k (target i) (z.1 i),
     fun a => relabelByTag tag block k (owners a) (z.2 a))
  { toFun := transform
    invFun := transform
    left_inv := fun z => Prod.ext
      (funext fun i => relabelByTag_involutive tag block k (target i) (z.1 i))
      (funext fun a => relabelByTag_involutive tag block k (owners a) (z.2 a))
    right_inv := fun z => Prod.ext
      (funext fun i => relabelByTag_involutive tag block k (target i) (z.1 i))
      (funext fun a => relabelByTag_involutive tag block k (owners a) (z.2 a)) }

private theorem relabelByTag_rank (tag : ℕ) (block : Fin 8) (k : Fin 4) (owner : Owner) (x : LeafRank) :
    (relabelByTag tag block k owner x).2 = x.2 := by
  unfold relabelByTag
  split_ifs <;> rfl

private theorem relabelByTag_block (tag : ℕ) (block : Fin 8) (k : Fin 4) (owner : Owner) (x : LeafRank) :
    leafBlock (relabelByTag tag block k owner x).1 = leafBlock x.1 := by
  unfold relabelByTag
  split_ifs <;> simp

/-- Bound the equal-tag event for observations preserved by relabeling
    the two low bits of the leaves. -/
theorem distinct_successor_tag_mass_le_of_invariant {q : ℕ} (owners : Fin q → Owner) (target : Fin 2 → Owner)
    (block : Fin 8) (seen : PairStage q → (Fin q → PairObservation))
    (hinv : ∀ k z, seen (relabelStage owners target block k z) = seen z)
    (weight : (Fin q → PairObservation) → (Fin 2 → Fin BGS_NK) → ℚ)
    (hweight : ∀ seen ranks, 0 ≤ weight seen ranks) :
    let M (z : PairStage q) :=
      if leafBlock (z.1 0).1 = block ∧ nextOwner (target 0) (z.1 0).1 ≠ nextOwner (target 1) (z.1 1).1 then
        weight (seen z) (fun i => (z.1 i).2) else 0
    (∑ z, if leafTag (z.1 0).1 = leafTag (z.1 1).1 then M z else 0) ≤ (∑ z, M z) / 4 := by
  classical
  let M (z : PairStage q) :=
    if leafBlock (z.1 0).1 = block ∧ nextOwner (target 0) (z.1 0).1 ≠ nextOwner (target 1) (z.1 1).1 then
      weight (seen z) (fun i => (z.1 i).2) else 0
  let relabel := relabelStage owners target block
  let tag := OwnerTransition.tag (target 0).val
  have hm (z : PairStage q) : 0 ≤ M z := by
    unfold M
    split_ifs <;> first | exact hweight _ _ | exact le_rfl
  have hInvariant (k : Fin 4) (z : PairStage q) : M (relabel k z) = M z := by
    have hObs : seen (relabel k z) = seen z := hinv k z
    have hRank : (fun i => ((relabel k z).1 i).2) = fun i => (z.1 i).2 :=
      funext fun i => relabelByTag_rank tag block k (target i) (z.1 i)
    have hBlock : leafBlock ((relabel k z).1 0).1 = leafBlock (z.1 0).1 :=
      relabelByTag_block tag block k (target 0) (z.1 0)
    have hDistinct : nextOwner (target 0) ((relabel k z).1 0).1 ≠ nextOwner (target 1) ((relabel k z).1 1).1 ↔
        nextOwner (target 0) (z.1 0).1 ≠ nextOwner (target 1) (z.1 1).1 :=
      not_congr (next_relabel_eq_iff tag block k (target 0) (target 1) (z.1 0) (z.1 1))
    simp only [M, hBlock, hDistinct, hObs, hRank]
  change (∑ z, if leafTag (z.1 0).1 = leafTag (z.1 1).1 then M z else 0) ≤ (∑ z, M z) / 4
  refine relabeling_event_le M hm relabel hInvariant (fun z => leafTag (z.1 0).1 = leafTag (z.1 1).1) ?_
  intro z hz
  have hp : leafBlock (z.1 0).1 = block ∧ nextOwner (target 0) (z.1 0).1 ≠ nextOwner (target 1) (z.1 1).1 := by
    by_contra hn
    simp only [M, if_neg hn, lt_irrefl] at hz
  exact aligned_relabels_le (target 0) (target 1) (z.1 0) (z.1 1) block hp.1 hp.2

/-- In a distinct successor pair, the equal-tag event has at most a
    quarter of the mass in every fixed observation and target-rank fiber. -/
theorem distinct_successor_tag_mass_le {q : ℕ} (owners : Fin q → Owner) (target : Fin 2 → Owner)
    (block : Fin 8) (weight : (Fin q → PairObservation) → (Fin 2 → Fin BGS_NK) → ℚ)
    (hweight : ∀ seen ranks, 0 ≤ weight seen ranks) :
    let M (z : PairStage q) :=
      if leafBlock (z.1 0).1 = block ∧ nextOwner (target 0) (z.1 0).1 ≠ nextOwner (target 1) (z.1 1).1 then
        weight (fun a => observePair owners target z.1 a (z.2 a)) (fun i => (z.1 i).2) else 0
    (∑ z, if leafTag (z.1 0).1 = leafTag (z.1 1).1 then M z else 0) ≤ (∑ z, M z) / 4 := by
  refine distinct_successor_tag_mass_le_of_invariant owners target block
    (fun z a => observePair owners target z.1 a (z.2 a)) (fun k z => ?_) weight hweight
  exact funext fun a => observePair_relabel owners target z.1 (OwnerTransition.tag (target 0).val) block k a (z.2 a)

end ShrincsGolfCandidate.Bgs4.Ext2899.D180

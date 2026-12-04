import ShrincsGolfCandidate.Wct5.Scheme

namespace ShrincsGolfCandidate.Wct5.GroupedHonest
open ShrincsGolf OracleComp OracleSpec
open Scheme

theorem searchLoop_first {β : Type} (h : Hash) (inputs : Nat → Query)
    (decode : BitVec 256 → Option β) :
    ∀ fuel start ctr v, evalWithAnswerFn h (searchLoop inputs decode fuel start) = some (ctr,v) →
      ∀ i, start ≤ i → i < ctr → decode (h (inputs i)) = none := by
  intro fuel
  induction fuel with
  | zero => intro start ctr v hit; simp [searchLoop] at hit
  | succ fuel ih =>
    intro start ctr v hit i lo hi
    rw [searchLoop,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery] at hit
    cases hd : decode (h (inputs start)) with
    | none =>
      rw [hd] at hit
      by_cases e : start = i
      · subst i; exact hd
      · exact ih (start+1) ctr v hit i (by omega) hi
    | some u =>
      simp [hd,evalWithAnswerFn_pure] at hit
      omega

theorem searchLoop_exists {β : Type} (h : Hash) (inputs : Nat → Query)
    (decode : BitVec 256 → Option β) :
    ∀ fuel start ctr v, start ≤ ctr → ctr < start+fuel → decode (h (inputs ctr)) = some v →
      (∀ i, start ≤ i → i < ctr → decode (h (inputs i)) = none) →
      evalWithAnswerFn h (searchLoop inputs decode fuel start) = some (ctr,v) := by
  intro fuel
  induction fuel with
  | zero => intro start ctr v lo hi; omega
  | succ fuel ih =>
    intro start ctr v lo hi hit first
    rw [searchLoop,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery]
    by_cases e : start = ctr
    · subst ctr; simp [hit,evalWithAnswerFn_pure]
    · rw [first start le_rfl (by omega)]
      exact ih (start+1) ctr v (by omega) (by omega) hit (fun i lo hi => first i (by omega) hi)

theorem searchLoop_replay2 {β : Type} (h : Hash) (inputs : Nat → Query)
    (decode : BitVec 256 → Option β) (fuel ctr : Nat) (v : β)
    (hit : evalWithAnswerFn h (searchLoop inputs decode fuel 0) = some (ctr,v)) :
    evalWithAnswerFn h (searchLoop inputs decode 2 (ctr / 2 * 2)) = some (ctr,v) := by
  apply searchLoop_exists h inputs decode 2 _ _ _ (by omega) (by omega)
  · exact (evalWithAnswerFn_searchLoop_some h inputs decode fuel 0 ctr v hit).2.2
  · exact fun i _ hi => searchLoop_first h inputs decode fuel 0 ctr v hit i (by omega) hi

theorem searchLoop_replay4 {β : Type} (h : Hash) (inputs : Nat → Query)
    (decode : BitVec 256 → Option β) (fuel ctr : Nat) (v : β)
    (hit : evalWithAnswerFn h (searchLoop inputs decode fuel 0) = some (ctr,v)) :
    evalWithAnswerFn h (searchLoop inputs decode 4 (ctr / 4 * 4)) = some (ctr,v) := by
  apply searchLoop_exists h inputs decode 4 _ _ _ (by omega) (by omega)
  · exact (evalWithAnswerFn_searchLoop_some h inputs decode fuel 0 ctr v hit).2.2
  · exact fun i _ hi => searchLoop_first h inputs decode fuel 0 ctr v hit i (by omega) hi

end ShrincsGolfCandidate.Wct5.GroupedHonest

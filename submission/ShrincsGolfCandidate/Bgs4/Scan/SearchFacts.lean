import ShrincsGolfCandidate.Bgs4.Scheme

/-!
# First-success facts about `searchLoop`

`searchLoop inputs decode fuel ctr0` returns the first counter `c ≥ ctr0` whose answer decodes.
Hence every earlier counter fails, and a search started anywhere at or below that counter
(with enough fuel) finds the same counter and value.
-/

namespace ShrincsGolfCandidate.Bgs4.ScanSpec
open ShrincsGolf OracleComp OracleSpec Scheme

/-- Every counter skipped by a successful search fails to decode. -/
theorem searchLoop_skipped_none {β : Type} (h : Hash)
    (inputs : Nat → Query) (decode : BitVec 256 → Option β) :
    ∀ fuel ctr0 c v,
      evalWithAnswerFn h (searchLoop inputs decode fuel ctr0) = some (c, v) →
      ∀ c', ctr0 ≤ c' → c' < c → decode (h (inputs c')) = none := by
  intro fuel
  induction fuel with
  | zero => intro ctr0 c v heq; simp [searchLoop] at heq
  | succ fuel ih =>
    intro ctr0 c v heq c' hlo hhi
    unfold searchLoop at heq
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    cases hd : decode (h (inputs ctr0)) with
    | some v0 =>
      rw [hd] at heq
      simp only [evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at heq
      omega
    | none =>
      rw [hd] at heq
      by_cases hc : c' = ctr0
      · subst hc; exact hd
      · exact ih (ctr0 + 1) c v heq c' (by omega) hhi

/-- A search started at or below the first success, with enough fuel, returns that success. -/
theorem searchLoop_eq_of_first {β : Type} (h : Hash)
    (inputs : Nat → Query) (decode : BitVec 256 → Option β) (c : Nat) (v : β)
    (hc : decode (h (inputs c)) = some v)
    (hfirst : ∀ c', c' < c → decode (h (inputs c')) = none) :
    ∀ fuel ctr0, ctr0 ≤ c → c < ctr0 + fuel →
      evalWithAnswerFn h (searchLoop inputs decode fuel ctr0) = some (c, v) := by
  intro fuel
  induction fuel with
  | zero => intro ctr0 hlo hhi; omega
  | succ fuel ih =>
    intro ctr0 hlo hhi
    unfold searchLoop
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    by_cases heq : ctr0 = c
    · subst heq
      rw [hc]
      rfl
    · rw [hfirst ctr0 (by omega)]
      exact ih (ctr0 + 1) (by omega) (by omega)

/-- Re-running a successful search from counter `0` from any start `c0 ≤ c < c0 + fuel`. -/
theorem searchLoop_rescan {β : Type} (h : Hash)
    (inputs : Nat → Query) (decode : BitVec 256 → Option β) (F c : Nat) (v : β)
    (hs : evalWithAnswerFn h (searchLoop inputs decode F 0) = some (c, v))
    (fuel c0 : Nat) (hlo : c0 ≤ c) (hhi : c < c0 + fuel) :
    evalWithAnswerFn h (searchLoop inputs decode fuel c0) = some (c, v) :=
  searchLoop_eq_of_first h inputs decode c v
    (evalWithAnswerFn_searchLoop_some h inputs decode F 0 c v hs).2.2
    (fun c' hc' => searchLoop_skipped_none h inputs decode F 0 c v hs c' (Nat.zero_le _) hc')
    fuel c0 hlo hhi

end ShrincsGolfCandidate.Bgs4.ScanSpec

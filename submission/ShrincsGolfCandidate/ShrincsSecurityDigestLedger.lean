import ShrincsGolfCandidate.ShrincsSecurityFirstDigest

/-! Count each prior raw call once when its message is first signed. -/
namespace ShrincsGolfCandidate.ShrincsSecurityDigestLedger
open ShrincsGolf OracleComp OracleSpec ShrincsPrivateEncoding ShrincsPrivateCoupling ShrincsSecurityDigestPrior
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

abbrev Ledger := List Query

def Covers (cache : Cache) (ledger : Ledger) : Prop :=
  ∀ (root : ShrincsSha2.Node) (m : Message) (r : BitVec 256),
    cache (.inr (.inr m)) = none → cache (.inl (request root m r)) ≠ none → request root m r ∈ ledger

theorem empty_covers : Covers ∅ [] := by
  intro root m r _ h
  exact (h rfl).elim

def record (input : Input) (ledger : Ledger) : Ledger := match input with
  | .inl q => q :: ledger
  | .inr _ => ledger

noncomputable def settle (root : ShrincsSha2.Node) (m : Message) (ledger : Ledger) : Ledger :=
  ledger.filter fun q => !(@decide (relevant root m q) (Classical.propDecidable _))

theorem balance (root : ShrincsSha2.Node) (m : Message) (ledger : Ledger) :
    (settle root m ledger).length + priorCount root m ledger = ledger.length := by
  classical
  induction ledger with
  | nil => simp [settle, priorCount]
  | cons q qs ih =>
    unfold settle priorCount at *
    by_cases hr : relevant root m q <;> simp [hr] at * <;> omega

theorem put {c : Cache} {l : Ledger} (cover : Covers c l) (input : Input) (v : BitVec 256) :
    Covers (c.cacheQuery input v) (record input l) := by
  intro root m r hm hq
  have hs : (.inr (.inr m) : Input) ≠ input := by
    rintro rfl
    rw [QueryCache.cacheQuery_self] at hm
    contradiction
  rw [QueryCache.cacheQuery_of_ne _ _ hs] at hm
  by_cases he : (.inl (request root m r) : Input) = input
  · subst input
    exact List.mem_cons_self
  · rw [QueryCache.cacheQuery_of_ne _ _ he] at hq
    have hh := cover root m r hm hq
    cases input with
    | inl q => exact List.mem_cons_of_mem q hh
    | inr _ => exact hh

/-- Install the new pair and remove precisely its matching advance guesses.
The remaining ledger covers every still-unsigned message, including when the
root is supplied adaptively. -/
theorem install {c : Cache} {l : Ledger} (cover : Covers c l) (root : ShrincsSha2.Node)
    (m : Message) (r d : BitVec 256) :
    Covers ((c.cacheQuery (.inr (.inr m)) r).cacheQuery (.inl (request root m r)) d) (settle root m l) := by
  classical
  intro pk msg ans hm hq
  have hs : msg ≠ m := by
    intro hh
    subst msg
    simp only [QueryCache.cacheQuery_of_ne _ _ (by simp : (.inr (.inr m) : Input) ≠ .inl (request root m r)),
      QueryCache.cacheQuery_self] at hm
    contradiction
  have hr : ¬relevant root m (request pk msg ans) := disjoint hs _ ⟨ans,rfl⟩
  have he : request pk msg ans ≠ request root m r := fun e => hr ⟨r,e.symm⟩
  have hc := put (put cover (.inr (.inr m)) r) (.inl (request root m r)) d pk msg ans hm hq
  change request pk msg ans ∈ request root m r :: l at hc
  exact List.mem_filter.mpr ⟨(List.mem_cons.mp hc).resolve_left he, by simp [hr]⟩

/-- In the ordinary random oracle, explicitly writing the observed answer
recovers its actual output cache even at a repeated query. -/
theorem oracle_step (c : Cache) (input : Input) :
    (SplitSpec.randomOracle input).run c =
      ((fun v => (v,c.cacheQuery input v)) <$> (SplitSpec.randomOracle input).run' c) := by
  rw [StateT.run'_eq, randomOracle.run_eq]
  cases hc : c input with
  | none => simp
  | some v =>
    have he : c.cacheQuery input v = c := by
      funext t
      by_cases ht : t = input
      · subst t; simpa using hc.symm
      · exact QueryCache.cacheQuery_of_ne _ _ ht
    simp [he]

/-- Both views of the signing boundary install the observed two coordinates.
This identity includes repeated H_msg calls and repeated messages. -/
theorem first_state {α : Type} (root : ShrincsSha2.Node) (m : Message) (c : Cache)
    (k : BitVec 256 → BitVec 256 → Cache → ProbComp α) :
    ShrincsSecurityFirstDigest.first root m c k =
      ShrincsSecurityFirstDigest.first root m c (fun r d _ => k r d
        ((c.cacheQuery (.inr (.inr m)) r).cacheQuery (.inl (request root m r)) d)) := by
  have ideal (input : Input) : ordinary false 0 (.inr input) = SplitSpec.randomOracle input := rfl
  simp only [ShrincsSecurityFirstDigest.first, ideal]
  rw [oracle_step c (.inr (.inr m))]
  simp only [bind_map_left]
  apply bind_congr
  intro r
  rw [oracle_step (c.cacheQuery (.inr (.inr m)) r) (.inl (request root m r))]
  simp only [bind_map_left]

end ShrincsGolfCandidate.ShrincsSecurityDigestLedger
#print axioms ShrincsGolfCandidate.ShrincsSecurityDigestLedger.balance
#print axioms ShrincsGolfCandidate.ShrincsSecurityDigestLedger.install
#print axioms ShrincsGolfCandidate.ShrincsSecurityDigestLedger.first_state

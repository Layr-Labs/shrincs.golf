-- Modified 2026-12-18 by Kasimir. Apply the paired round, carry, leaf and stopped search charges.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.SparseBudget
import ShrincsGolfCandidate.Match.Paired2753
import ShrincsGolfCandidate.Match.CostSearch
set_option debug.skipKernelTC true

/-! # Charging the failure branch
A failed stage pays the hard cap. Earlier successes pay their stopped moments.
Both implementations have the same failure event even if they repeat a guard.
-/
namespace ShrincsGolfCandidate.S2769.BudU

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE)
open scoped ENNReal

/-! ### Two continuations -/

theorem count_le {α : Type} {p : OracleComp HashSpec α} {c : RCache} {C : Nat} (hC : ∀ h : Hash, compBlocks h p ≤ C) {x : (α × Nat) × RCache}
    (hx : x ∈ support (roRun (countBlocks p) c)) : x.1.2 ≤ C := by
  obtain ⟨h, _, hh⟩ := (exists_agreesWithFn_evalWithAnswerFn_eq_iff_mem_support (countBlocks p) c x.1).mpr ⟨x.2, hx⟩
  rw [← hh, evalWithAnswerFn_countBlocks]
  exact hC h

open Classical in
theorem V_two {z : ℝ≥0∞} (hz : 1 ≤ z) {β γ : Type} (p : OracleComp HashSpec (Option β)) (K : Option β → OracleComp HashSpec γ) (c : RCache) {C : Nat} (hC : ∀ h : Hash, compBlocks h p ≤ C)
    {f Bs Bf : ℝ≥0∞} (hf : Pr[fun x => x.1 = none | roRun p c] ≤ f) (hs : ∀ q, ∀ x ∈ support (roRun p c), x.1 = some q → V z (K (some q)) x.2 ≤ Bs)
    (hn : ∀ x ∈ support (roRun p c), x.1 = none → V z (K none) x.2 ≤ Bf) : V z (p >>= K) c ≤ V z p c * Bs + z ^ C * f * Bf := by
  have e1 : expectedValue (roRun (countBlocks p) c) (fun x => if x.1.1 = none then (1 : ℝ≥0∞) else 0) ≤ f := by
    refine le_trans (le_of_eq ?_) hf
    set Q := footprint (countBlocks p) ∪ footprint p
    rw [ev_run (countBlocks p) Q Finset.subset_union_left c fun r => if r.1 = none then 1 else 0]
    simp only [evalWithAnswerFn_countBlocks]
    rw [← ev_run p Q Finset.subset_union_right c fun r => if r = none then 1 else 0, probEvent_eq_tsum_ite]
    unfold expectedValue
    exact tsum_congr fun x => by by_cases hx : x.1 = none <;> simp only [hx, if_true, if_false, mul_one, mul_zero]
  rw [V_bind_eq]
  refine (expectedValue_mono_of_support (h := fun x : (Option β × Nat) × RCache => z ^ x.1.2 * Bs + z ^ C * Bf * if x.1.1 = none then 1 else 0) fun x hx => ?_).trans ?_
  · have hm : (x.1.1, x.2) ∈ support (roRun p c) := mem_support_roRun_of_count _ p c x hx
    have hc : x.1.2 ≤ C := count_le hC hx
    rcases h : x.1.1 with _ | q
    · rw [if_pos rfl, mul_one]
      exact (mul_le_mul' (pow_le_pow_right₀ hz hc) (hn _ hm h)).trans le_add_self
    · exact (mul_le_mul' le_rfl (hs q _ hm h)).trans le_self_add
  · rw [expectedValue_add, expectedValue_mul_const, ev_const_mul]
    refine add_le_add le_rfl ?_
    rw [mul_right_comm (z ^ C) f]
    exact mul_le_mul' le_rfl e1


theorem fresh_at {c : Ctx} {ch : RCache} (h : ∀ k' i n a b, ch (c.ask k' i n a b) = none)
    (t : Tr) (k : Nat) : Fresh c t k ch := fresh_of h t k

def SameFailure (U : WordFn) : Prop :=
  ∀ (h : Hash) (c : Ctx) (A : Judge) (t : Tr) (k : Nat), 0 < t.cap →
    (evalWithAnswerFn h (U c A t k) = none ↔ evalWithAnswerFn h (fullU c A t k) = none)

theorem same_ask : SameFailure (askU fullU) := by
  intro h c A t k _
  rw [askU, evalWithAnswerFn_bind]
  cases evalWithAnswerFn h (fullU c A t k) <;> simp

theorem same_again {U : WordFn} (hu : ProgU U) : SameFailure (againU U) := by
  intro h c A t k ht
  rw [← same_ask h c A t k ht, ← hu.same h c A t k ht, againU, evalWithAnswerFn_bind]
  cases evalWithAnswerFn h (U c A t k) <;> simp

/-- Programs that fail on the same hashes fail with the same chance, from any cache. -/
theorem failure_eq {β β' : Type} {p : OracleComp HashSpec (Option β)} {p' : OracleComp HashSpec (Option β')} (e : ∀ h, evalWithAnswerFn h p = none ↔ evalWithAnswerFn h p' = none) (c : RCache) :
    Pr[fun x => x.1 = none | roRun p c] = Pr[fun x => x.1 = none | roRun p' c] := by
  classical
  have key : ∀ {β : Type} (p : OracleComp HashSpec (Option β)) (Q : Finset Query), footprint p ⊆ Q →
      Pr[fun x => x.1 = none | roRun p c] = expectedValue (tableDraw Q) fun t => if evalWithAnswerFn (extend Q c t) p = none then 1 else 0 := fun p Q hQ => by
    rw [← Signer.ev_run p Q hQ c fun r => if r = none then 1 else 0, probEvent_eq_tsum_ite]
    unfold expectedValue
    exact tsum_congr fun x => by by_cases hx : x.1 = none <;> simp only [hx, if_true, if_false, mul_one, mul_zero]
  rw [key p (footprint p ∪ footprint p') Finset.subset_union_left, key p' (footprint p ∪ footprint p') Finset.subset_union_right]
  simp only [e]


/-- Same failure probability from every initial oracle cache. -/
theorem same_chance {U : WordFn} (hu : SameFailure U) (c : Ctx) (A : Judge)
    (t : Tr) (k : Nat) (ht : 0 < t.cap) (ch : RCache) :
    Pr[fun x => x.1 = none | roRun (U c A t k) ch] =
    Pr[fun x => x.1 = none | roRun (fullU c A t k) ch] :=
  failure_eq (fun h => hu h c A t k ht) ch

/-- The probability statement needed from a fresh search in row i.
This separates the price of failure from the memo simulation proving it. -/
def rowRule : Nat → Nat → Judge
  | 0 => PairedVerify.choose0
  | i+1 => accU (skipOK (i+1)) (i+1)

def RowLaw (i l cr : Nat) (c : Ctx) (t : Tr) (k : Nat) (ch : RCache) : Prop :=
  Pr[fun x => x.1 = none | roRun (fullU c (rowRule l cr) t k) ch] ≤
    qE (Next60.failRate i)

section
variable {U : WordFn} (hu : SameFailure U) {c : Ctx} {ch : RCache} {cr : Nat}
include hu

theorem none_le {l : Nat} (hl : l < 3)
    (hLaw : RowLaw l (l+1) cr c (htShape l) (htHeight l) ch) :
    Pr[fun x => x.1 = none | roRun (U c (accU (skipOK (l+1)) (l+1) cr) (htShape l) (htHeight l)) ch] ≤
      qE (Next60.failRate l) := by
  rw [same_chance hu _ _ _ _ (BudU60.ht_caps l hl).1]
  exact hLaw

theorem none_fts_le {u : Nat} (h4 : 4 ≤ u) (h7 : u < 7)
    (hLaw : RowLaw u 0 cr c (ftsShape u) (u+3) ch) :
    Pr[fun x => x.1 = none | roRun (U c (PairedVerify.choose0 cr) (ftsShape u) (u+3)) ch] ≤
      qE (Next60.failRate u) := by
  have ht : ∀ i < 7, 4 ≤ i → 0 < (ftsShape i).cap := by decide +kernel
  rw [same_chance hu _ _ _ _ (ht u h7 h4)]
  exact hLaw

end

/-- Only the failure term uses the deterministic cap, including the winning reread. -/
theorem V_offer {U : WordFn} (hcap : BudU60.WordCap U) (c : Ctx) (A : Judge)
    (t : Tr) (k : Nat) (ht : 0 < t.cap) (w : Nat → Nat)
    (h1 : Bud.One c) (hw : ∀ h, Weigh h c w) (ch : RCache) {γ : Type}
    (K : Option ((VT × VT) × BitVec 256) → OracleComp HashSpec γ)
    {f Bs Bf : ℝ≥0∞} (hf : Pr[fun x => x.1 = none | roRun (U c A t k) ch] ≤ f)
    (hs : ∀ q, ∀ x ∈ support (roRun (U c A t k) ch), x.1 = some q → V zSign (K (some q)) x.2 ≤ Bs)
    (hn : ∀ x ∈ support (roRun (U c A t k) ch), x.1 = none → V zSign (K none) x.2 ≤ Bf) :
    V zSign (U c A t k >>= K) ch ≤ V zSign (U c A t k) ch * Bs +
      zSign ^ (t.cap + t.lazyHard w k + 1) * f * Bf :=
  V_two one_le_zSign _ K ch (fun h => hcap h c A t k w h1 (hw h) ht) hf hs hn

end ShrincsGolfCandidate.S2769.BudU

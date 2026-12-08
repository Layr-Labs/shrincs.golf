import ShrincsGolfCandidate.S2795.RedProjMain

/-!
# Lemma 11 may pay call by call (`RedProjSum.lean`)

`struckBill_of`: a bill that charges every recorded call `cE`, and the surcharge of the digests signed at that time, gives `StruckBill`.
-/

namespace ShrincsGolfCandidate.S2795.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Red
open ShrincsGolfCandidate.S2795.Budgets (Sizes95)
open scoped ENNReal

namespace Proj

/-- At most `n` recorded calls, each with digests that are still signed. -/
def Kept (n : ℕ) (st : DetSt) : Prop := st.checks.length ≤ n ∧ ∀ ch ∈ st.checks, ∀ y ∈ ch.1, y ∈ st.sd

theorem Kept.call {n : ℕ} {st : DetSt} (h : Kept n st) (w : Plant) (raw : CtrTab) (H : Hash) (q : Query) : Kept (n + 1) (callV w raw H st q).2 := by
  unfold callV
  cases openAns w.vals raw st.sd (st.sw raw) q with
  | some a => exact ⟨h.1.trans (Nat.le_succ _), h.2⟩
  | none =>
    dsimp only; unfold DetSt.record
    cases hMsgFrame q with
    | some a => exact ⟨h.1.trans (Nat.le_succ _), h.2⟩
    | none =>
      dsimp only; split_ifs
      · exact ⟨h.1.trans (Nat.le_succ _), h.2⟩
      · refine ⟨Nat.succ_le_succ h.1, fun ch hc => ?_⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · exact fun y hy => hy
        · exact h.2 ch hc

theorem Kept.sign {n : ℕ} {st : DetSt} (h : Kept n st) (w : Plant) (pm : MsgTab) (raw : CtrTab) (H : Hash) (m : Message) : Kept n (signV w pm raw H st m).2 := by
  refine ⟨by rw [signV_checks]; exact h.1, fun ch hc y hy => ?_⟩
  rw [signV_checks] at hc
  have hy := h.2 ch hc y hy
  unfold signV
  cases (firstV _ M_FTS 0).map _ with
  | none => exact hy
  | some x =>
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy
    exact List.mem_map.2 ⟨s, (addSig_mem _ _ _).2 (.inr hs), rfl⟩

theorem Kept.run (w : Plant) (pm : MsgTab) (raw : CtrTab) (H : Hash) (tp : Tape) {α : Type} (p : OracleComp FSpec α) :
    ∀ (n i rem srem : ℕ) (st : DetSt), Kept n st → Kept (n + rem) (runV w pm raw H tp p i rem srem st) := by
  induction p using OracleComp.inductionOn with
  | pure a => intro n i rem srem st h; exact ⟨h.1.trans (Nat.le_add_right _ _), h.2⟩
  | query_bind q k ih =>
    intro n i rem srem st h
    rcases q with (c | q) | m
    · exact ih _ n (i + 1) rem srem st h
    · cases rem with
      | zero => exact h
      | succ rem => rw [show n + (rem + 1) = n + 1 + rem by omega]; exact ih _ (n + 1) i rem srem _ (h.call w raw H q)
    · cases rem with
      | zero => exact h
      | succ rem =>
        have h' : ∀ {st}, Kept (n + rem) st → Kept (n + (rem + 1)) st := fun a => ⟨a.1.trans (by omega), a.2⟩
        cases srem with
        | zero => exact ⟨h.1.trans (Nat.le_add_right _ _), h.2⟩
        | succ srem => exact h' (ih _ n i rem srem _ (h.sign w pm raw H m))

/-- **Calls are paid when they are made.** -/
theorem struckBill_of (h : ∀ (adv : Adversary Sizes95) (Q : ℕ), Q ≤ 2 ^ 127 → Pr[fun x => Struck x.1 x.2.1 x.2.2 | detExp Q adv] ≤
    expectedValue (detExp Q adv) fun x => (x.2.2.checks.map fun ch => cE + cE * surcharge ch.1).sum) : StruckBill := fun adv Q hQ => by
  refine (h adv Q hQ).trans ?_
  obtain ⟨D, hD⟩ := exists_domain Q adv
  rw [← R97.ev_const_mul, ← R97.ev_const_mul, ← R97.ev_const_mul, ← expectedValue_add]
  unfold detExp
  simp only [expectedValue_bind, expectedValue_pure]
  refine expectedValue_mono _ fun w => expectedValue_mono _ fun pm => expectedValue_mono _ fun raw => ?_
  rw [det_law w pm raw Q adv D (hD w pm raw), det_law w pm raw Q adv D (hD w pm raw)]
  refine expectedValue_mono _ fun g => expectedValue_mono _ fun fib => expectedValue_mono _ fun T => expectedValue_mono _ fun tp => ?_
  obtain ⟨h1, h2⟩ := Kept.run w pm raw (mergeH (Budgets.extend D ∅ g) fib T) tp (prog adv w) 0 0 Q LIFETIME ⟨[], [], []⟩ ⟨Nat.le_refl _, fun _ h => by cases h⟩
  generalize runV w pm raw _ tp (prog adv w) 0 Q LIFETIME ⟨[], [], []⟩ = st at h1 h2 ⊢
  have e := List.sum_le_card_nsmul (st.checks.map fun ch => cE + cE * surcharge ch.1) (cE + cE * surcharge st.sd) fun x hx => by
    obtain ⟨ch, hc, rfl⟩ := List.mem_map.1 hx
    exact add_le_add le_rfl (mul_le_mul' le_rfl (surcharge_mono (h2 ch hc)))
  refine e.trans ?_
  rw [List.length_map, nsmul_eq_mul, mul_add, mul_comm _ cE]
  refine add_le_add le_rfl (mul_le_mul' ?_ le_rfl)
  rw [Nat.zero_add] at h1; exact_mod_cast h1

end Proj

end ShrincsGolfCandidate.S2795.Security

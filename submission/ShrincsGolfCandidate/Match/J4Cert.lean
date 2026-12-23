-- Modified 2026-12-18 by Kasimir for paired history and actual rank decisions.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.J3Bill
import ShrincsGolfCandidate.Match.J8GuessR1
set_option debug.skipKernelTC true

/-! A fixed execution records at most one check per call and retains
the disclosed digests. Both surcharges grow with that history. -/
namespace ShrincsGolfCandidate.J4
open ShrincsGolf OracleComp OracleSpec Bgs4.Ext2899.R97
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2795.Security.Proj (Tape coinOf)
open J3 (FSpec callT)
open J8.Shared (Opening signDone_checks)
open scoped ENNReal

abbrev Params := Prm Salt PairedVerify.Item
abbrev Signer := DetSt → Message → Option Sig × DetSt

noncomputable def runFixed (ans : Opening) (w : Plant) (raw : CtrTab) (H : Hash)
    (signer : Signer) (tp : Tape) {α : Type} : OracleComp FSpec α → ℕ → ℕ → ℕ → DetSt → DetSt :=
  OracleComp.construct (fun _ _ _ _ st => st) fun q _ next i n l st =>
    match q, next with
    | .inl (.inl k), next => next (coinOf tp i k) (i+1) n l st
    | .inl (.inr q), next => match n with
      | 0 => st
      | n+1 => next (callT ans w raw H st q).1 i n l (callT ans w raw H st q).2
    | .inr m, next => match n,l with
      | n+1,l+1 => next (signer st m).1 i n l (signer st m).2
      | _,_ => st

/-- At most `n` recorded calls, each with digests that are still signed. -/
def Kept (n : ℕ) (st : DetSt) : Prop := st.checks.length ≤ n ∧ ∀ ch ∈ st.checks, ∀ y ∈ ch.1, y ∈ st.sd

theorem Kept.call {n : ℕ} {st : DetSt} (h : Kept n st) (ans : Opening) (w : Plant) (raw : CtrTab) (H : Hash) (q : Query) : Kept (n + 1) (callT ans w raw H st q).2 := by
  unfold callT
  cases ans w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q with
  | some a => exact ⟨h.1.trans (Nat.le_succ _), h.2⟩
  | none =>
    dsimp only; unfold DetSt.record
    cases hMsgFrameM q with
    | some a => exact ⟨h.1.trans (Nat.le_succ _), h.2⟩
    | none =>
      dsimp only; split_ifs
      · exact ⟨h.1.trans (Nat.le_succ _), h.2⟩
      · refine ⟨Nat.succ_le_succ h.1, fun ch hc => ?_⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · exact fun y hy => hy
        · exact h.2 ch hc

theorem Kept.sign {n : ℕ} {st : DetSt} (h : Kept n st) (w : Plant) (raw : CtrTab)
    (m : Message) (o : Option (MRVal × PairedVerify.Item)) : Kept n (signDone w raw st m o).2 := by
  refine ⟨by rw [signDone_checks]; exact h.1, fun ch hc y hy => ?_⟩
  rw [signDone_checks] at hc
  have ht := h.2 ch hc y hy
  rcases o with _|⟨r,g⟩
  · exact ht
  · exact J8.Shared.addSig_sd _ _ _ ht

theorem Kept.run (ans : Opening) (w : Plant) (raw : CtrTab) (H : Hash) (signer : Signer)
    (done : ∀ st m, ∃ o, signer st m = signDone w raw st m o) (tp : Tape) {α : Type}
    (p : OracleComp FSpec α) :
    ∀ (n i rem srem : ℕ) (st : DetSt), Kept n st → Kept (n + rem) (runFixed ans w raw H signer tp p i rem srem st) := by
  induction p using OracleComp.inductionOn with
  | pure a => intro n i rem srem st h; exact ⟨h.1.trans (Nat.le_add_right _ _), h.2⟩
  | query_bind q k ih =>
    intro n i rem srem st h
    rcases q with (c | q) | m
    · exact ih _ n (i + 1) rem srem st h
    · cases rem with
      | zero => exact h
      | succ rem => rw [show n + (rem + 1) = n + 1 + rem by omega]; exact ih _ (n + 1) i rem srem _ (h.call ans w raw H q)
    · cases rem with
      | zero => exact h
      | succ rem =>
        have h' : ∀ {st}, Kept (n + rem) st → Kept (n + (rem + 1)) st := fun a => ⟨a.1.trans (by omega), a.2⟩
        cases srem with
        | zero => exact ⟨h.1.trans (Nat.le_add_right _ _), h.2⟩
        | succ srem =>
          have hs : Kept n (signer st m).2 := by
            obtain ⟨o,he⟩ := done st m
            rw [he]; exact h.sign w raw m o
          exact h' (ih _ n i rem srem _ hs)

/-- `S2795.Security.someHalf_mono` and `someRoot_mono` for the weighted code (`CodeW.Paired.Selection`). -/
private theorem halfKnown_mono {U : Nat} {S T : Set CodeW.Paired.Selection} (h : S ⊆ T) {o b : Nat} (H : CodeW.View.halfKnown U S o b) : CodeW.View.halfKnown U T o b := fun x hx => by
  have hs : {c ∈ S | CodeW.View.owner U c 0 ≠ o} ⊆ {c ∈ T | CodeW.View.owner U c 0 ≠ o} := fun _ a => ⟨h a.1, a.2⟩
  exact CodeW.View.knownRev_mono hs _ _ (H x hx)
private theorem someHalf_mono {U : Nat} {S T : Set CodeW.Paired.Selection} (h : S ⊆ T) : CodeW.View.someHalf U S → CodeW.View.someHalf U T :=
  fun ⟨o, ho, b, hb, H⟩ => ⟨o, ho, b, hb, halfKnown_mono h H⟩
private theorem someRoot_mono {U : Nat} {S T : Set CodeW.Paired.Selection} (h : S ⊆ T) : CodeW.View.someRoot U S → CodeW.View.someRoot U T :=
  fun ⟨o, ho, H⟩ => ⟨o, ho, fun b hb => halfKnown_mono h (H b hb)⟩

theorem halfBad_mono {a b : List PairedVerify.Item} (h : ∀ y ∈ a, y ∈ b) : halfEvent a → halfEvent b := fun ⟨p, H⟩ => ⟨p, someHalf_mono (fun _ hc => h _ hc) H⟩
theorem rootBad_mono {a b : List PairedVerify.Item} (h : ∀ y ∈ a, y ∈ b) : rootEvent a → rootEvent b := fun ⟨p, H⟩ => ⟨p, someRoot_mono (fun _ hc => h _ hc) H⟩

theorem surcharge_mono {a b : List PairedVerify.Item} (h : ∀ y ∈ a, y ∈ b) : surcharge a ≤ surcharge b := by
  classical
  unfold surcharge
  refine add_le_add ?_ ?_
  · by_cases h1 : halfEvent a
    · rw [if_pos h1, if_pos (halfBad_mono h h1)]
    · rw [if_neg h1]; exact bot_le
  · by_cases h1 : rootEvent a
    · rw [if_pos h1, if_pos (rootBad_mono h h1)]
    · rw [if_neg h1]; exact bot_le

theorem surcharge_eq (a : List PairedVerify.Item) : surcharge a = 1 / 2 * ind (halfEvent a) + ind (rootEvent a) := by
  classical
  unfold surcharge ind; split_ifs <;> simp

end ShrincsGolfCandidate.J4

import ShrincsGolfCandidate.S2795.RedBillSite
import ShrincsGolfCandidate.S2795.Closing

/-!
# Projection: half-known roots of the signed digests (`RedProjHalf.lean`)

The forger picks which honest digests it computes before they are signed, and then which of them it lets the signer sign. So the signed
digests are no independent draws, but they lie among `LIFETIME` fresh draws and the early ones (`blind game`). With at most `EARLY_CAP`
early ones this is `tape`; more have probability at most `exp (-255)`. That term is not in `keyCost`; it costs at most `2^-366`
(`surcharge_total`), from the `2^-145` of `reduction`.
-/

namespace ShrincsGolfCandidate.S2795.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Cost
open ShrincsGolfCandidate.S2795.Red (surcharge)
open scoped BigOperators ENNReal

set_option exponentiation.threshold 1000
set_option maxRecDepth 8192

theorem halfKnown_mono {U : Nat} {S T : Set Choice} (h : S ⊆ T) {o b : Nat} (H : halfKnown U S o b) : halfKnown U T o b := fun x hx => by
  have hs : {c ∈ S | owner U c 0 ≠ o} ⊆ {c ∈ T | owner U c 0 ≠ o} := fun _ a => ⟨h a.1, a.2⟩
  exact knownRev_mono hs _ _ (H x hx)
theorem someHalf_mono {U : Nat} {S T : Set Choice} (h : S ⊆ T) : someHalf U S → someHalf U T := fun ⟨o, ho, b, hb, H⟩ => ⟨o, ho, b, hb, halfKnown_mono h H⟩
theorem someRoot_mono {U : Nat} {S T : Set Choice} (h : S ⊆ T) : someRoot U S → someRoot U T := fun ⟨o, ho, H⟩ => ⟨o, ho, fun b hb => halfKnown_mono h (H b hb)⟩
theorem halfBad_mono {a b : List GoodDigest} (h : ∀ y ∈ a, y ∈ b) : HalfBad a → HalfBad b := fun ⟨p, H⟩ => ⟨p, someHalf_mono (histAt_mono h p) H⟩
theorem rootBad_mono {a b : List GoodDigest} (h : ∀ y ∈ a, y ∈ b) : RootBad a → RootBad b := fun ⟨p, H⟩ => ⟨p, someRoot_mono (histAt_mono h p) H⟩

theorem surcharge_mono {a b : List GoodDigest} (h : ∀ y ∈ a, y ∈ b) : surcharge a ≤ surcharge b := by
  classical
  unfold surcharge
  refine add_le_add ?_ ?_
  · by_cases h1 : HalfBad a
    · rw [if_pos h1, if_pos (halfBad_mono h h1)]
    · rw [if_neg h1]; exact bot_le
  · by_cases h1 : RootBad a
    · rw [if_pos h1, if_pos (rootBad_mono h h1)]
    · rw [if_neg h1]; exact bot_le

theorem surcharge_eq (a : List GoodDigest) : surcharge a = 1 / 2 * ind (HalfBad a) + 2 * ind (RootBad a) := by
  classical
  unfold surcharge ind; split_ifs <;> simp

theorem ev_le_support {α : Type} (mx : ProbComp α) {f g : α → ℝ≥0∞} (h : ∀ x ∈ support mx, f x ≤ g x) : expectedValue mx f ≤ expectedValue mx g := by
  simp only [expectedValue_def]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ support mx
  · exact mul_le_mul' le_rfl (h x hx)
  · rw [probOutput_eq_zero mx x hx, zero_mul, zero_mul]

/-- **Signed digests against `tape`**, for any event that only grows with the signed digests. -/
theorem signed_le_tape {P : Prm Salt GoodDigest} (B : List GoodDigest → Prop) (hB : ∀ a b, (∀ y ∈ a, y ∈ b) → B a → B b)
    (A : Adv Salt Message GoodDigest) (Q : Nat) :
    Pr[fun c => B c.sd | detGame P A Q LIFETIME] ≤ Pr[B | tape P] + Pr[fun c => EARLY_CAP < c.early.length | detGame P A Q LIFETIME] := by
  have hJ := detGame_eq_blind P A Q LIFETIME EARLY_CAP
  have hPr : ∀ q : Core Salt Message GoodDigest → Prop, Pr[q | detGame P A Q LIFETIME] =
      expectedValue (sampleList P.dist LIFETIME) fun b => expectedValue (sampleList P.dist EARLY_CAP) fun e =>
        expectedValue (run P A Q LIFETIME (initSt b e)) fun s => ind (q s.core) := fun q => by
    rw [probEvent_eq_ev_ind, ev_congr_S hJ]
    simp only [expectedValue_bind, expectedValue_pure]
  rw [hPr, hPr, probEvent_eq_ev_ind, tape, ← ev_cat P LIFETIME EARLY_CAP, ← expectedValue_add]
  refine ev_le_support _ fun b hb => ?_
  rw [← expectedValue_add]
  refine ev_le_support _ fun e he => ?_
  have hbl : b.length = LIFETIME := sampleList_length_of_mem _ _ b hb
  have hel : e.length = EARLY_CAP := sampleList_length_of_mem _ _ e he
  rw [← ev_const (run P A Q LIFETIME (initSt b e)) (ind (B (b ++ e))), ← expectedValue_add]
  refine ev_le_support _ fun s hs => ?_
  by_cases h1 : B s.core.sd
  · by_cases hK : EARLY_CAP < s.core.early.length
    · rw [ind_of hK]; exact (ind_le_one _).trans le_add_self
    · obtain ⟨_, hI⟩ := run_inv P b e A Q LIFETIME (initSt b e) (inv_init b e LIFETIME hbl.ge) s hs
      refine le_trans (le_of_eq ?_) le_self_add
      rw [ind_of h1, ind_of (hB _ _ (fun g hg => ?_) h1)]
      rcases hI.core.hsd g hg with hbp | ⟨k, x, m, hek, _⟩
      · refine List.mem_append_left _ ?_
        rw [← hI.hbase]; exact List.mem_append_left _ (List.mem_reverse.mpr hbp)
      · refine List.mem_append_right _ (List.mem_of_getElem? (hI.hval k x m g hek ?_))
        have hk : k < s.core.early.length := (List.getElem?_eq_some_iff.1 hek).1
        rw [hel]; exact lt_of_lt_of_le hk (Nat.le_of_not_lt hK)
  · rw [ind_of_not h1]; exact bot_le

/-- Too many early digests. -/
theorem early_tail {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : IsKey S P) (A : Adv Salt Message GoodDigest) {Q : Nat} (hQ : Q ≤ 2 ^ 127) :
    Pr[fun c => EARLY_CAP < c.early.length | detGame P A Q LIFETIME] ≤ ofQ (1 / 2 ^ 367) := by
  obtain ⟨hFM, hqt, -, hQq⟩ := detFMHyp_r97 P hP.line hP.r0 A Q LIFETIME hQ
  refine (tail_cap_le_r97 hFM hqt hQq).trans ?_
  unfold ofQ; apply ENNReal.ofReal_le_ofReal; push_cast; exact exp_neg255_le

/-- **Expected surcharge at the end of the digest game.** -/
theorem surcharge_game {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : IsKey S P) (A : Adv Salt Message GoodDigest) {Q : Nat} (hQ : Q ≤ 2 ^ 127) :
    expectedValue (detGame P A Q LIFETIME) (fun c => surcharge c.sd) ≤ Pr[HalfBad | tape P] / 2 + 2 * Pr[RootBad | tape P] + ofQ (1 / 2 ^ 365) := by
  simp only [surcharge_eq]
  rw [expectedValue_add, ev_const_mul, ev_const_mul, ← probEvent_eq_ev_ind, ← probEvent_eq_ev_ind]
  have h1 := (signed_le_tape HalfBad (fun _ _ => halfBad_mono) A Q).trans (add_le_add (le_refl (Pr[HalfBad | tape P])) (early_tail hP A hQ))
  have h2 := (signed_le_tape RootBad (fun _ _ => rootBad_mono) A Q).trans (add_le_add (le_refl (Pr[RootBad | tape P])) (early_tail hP A hQ))
  have h3 : 1 / 2 * ofQ (1 / 2 ^ 367) + 2 * ofQ (1 / 2 ^ 367) ≤ ofQ (1 / 2 ^ 365) := by
    have h4 : (1 / 2 : ℝ≥0∞) ≤ 1 := by rw [one_div]; exact ENNReal.inv_le_one.2 (by norm_num)
    have h2q : (2 : ℝ≥0∞) = ofQ 2 := by unfold ofQ; simp
    have h365 : ofQ (1 / 2 ^ 367) + ofQ 2 * ofQ (1 / 2 ^ 367) ≤ ofQ (1 / 2 ^ 365) := by
      rw [← ofQ_mul (by norm_num), ← ofQ_add (by positivity) (by positivity)]
      exact ofQ_mono (by norm_num)
    calc 1 / 2 * ofQ (1 / 2 ^ 367) + 2 * ofQ (1 / 2 ^ 367)
        ≤ ofQ (1 / 2 ^ 367) + ofQ 2 * ofQ (1 / 2 ^ 367) := by rw [← h2q]; exact add_le_add (mul_le_of_le_one_left' h4) le_rfl
      _ ≤ ofQ (1 / 2 ^ 365) := h365
  calc _ ≤ 1 / 2 * (Pr[HalfBad | tape P] + ofQ (1 / 2 ^ 367)) + 2 * (Pr[RootBad | tape P] + ofQ (1 / 2 ^ 367)) := by gcongr
    _ = Pr[HalfBad | tape P] / 2 + 2 * Pr[RootBad | tape P] + (1 / 2 * ofQ (1 / 2 ^ 367) + 2 * ofQ (1 / 2 ^ 367)) := by
      generalize ofQ (1 / 2 ^ 367) = x; simp only [div_eq_mul_inv, one_mul]; ring
    _ ≤ _ := add_le_add le_rfl h3

/-- **Surcharge of `Q` calls**: `Q * halfCost`, and `2^-365` for too many early digests. -/
theorem surcharge_total {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : IsKey S P) (A : Adv Salt Message GoodDigest) {Q : Nat} (hQ : Q ≤ 2 ^ 127) :
    Q * (cE * expectedValue (detGame P A Q LIFETIME) (fun c => surcharge c.sd)) ≤ Q * halfCost P + ofQ (1 / 2 ^ 365) := by
  obtain ⟨-, -, -, -, n5, n6, -⟩ := numbers
  have hc : (Q : ℝ≥0∞) * cE ≤ 1 := by
    have h1 : ofQ 1 = 1 := by unfold ofQ; simp
    rw [← ofQ_nat Q, ← h1]; unfold cE; rw [← ofQ_mul (by positivity)]
    refine ofQ_mono (le_trans ?_ n6)
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hQ) n5
  calc _ ≤ Q * (cE * (Pr[HalfBad | tape P] / 2 + 2 * Pr[RootBad | tape P] + ofQ (1 / 2 ^ 365))) := by gcongr; exact surcharge_game hP A hQ
    _ = Q * halfCost P + Q * cE * ofQ (1 / 2 ^ 365) := by unfold halfCost; ring
    _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left' hc)

end ShrincsGolfCandidate.S2795.Security

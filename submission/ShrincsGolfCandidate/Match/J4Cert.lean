import ShrincsGolfCandidate.Match.J4Bill

/-! Synchronize a fixed execution with the priced digest player. The
relation between their states is supplied by the signer projection. -/
namespace ShrincsGolfCandidate.J4
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97 S2795.Eager S2795.Cost
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2795.Security.Proj (Tape coinOf)
open S2769.Security (covL)
open J3 (CCore FibTab FSpec Agrees agrees_record playerY hashY callT checkFlag record_hMsg)
open J8 (priceR1 guessSumR1)
open J8.Shared (Opening checkMemo checkMemo_none checkMemo_some signDone_checks)
open scoped ENNReal

abbrev DigestTable := Tabs Salt Message GoodDigest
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

/-- Only the digest and signing transitions depend on the signer link.
A fresh table answer does not change the message or signature history. -/
structure Link (ans : Opening) (w : Plant) (raw : CtrTab) (fib : FibTab) (P : Params)
    (z : DigestTable) (g H : Hash) (signer : Signer) (R : DetSt → CCore → Prop) : Prop where
  done : ∀ st m, ∃ o, signer st m = signDone w raw st m o
  init : R ⟨[],[],[]⟩ emptyCore
  win : ∀ {st c}, R st c → HWin w raw st → detBadH covL c
  signed : ∀ {st c}, R st c → ∀ y ∈ st.sd, y ∈ c.sd
  other : ∀ q, hMsgFrameM q = none → H q = g q
  record : ∀ {st c}, R st c → ∀ xs, R { st with checks := xs } c
  closed : ∀ {st c}, R st c → ∀ {q r m}, hMsgFrameM q = some (r,m) →
    ans w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q = none
  digest : ∀ {st c}, R st c → ∀ {q r m}, hMsgFrameM q = some (r,m) →
    let a := ehqLookup z.T (ofR r) m (etouch P m z.r0 z.T c)
    H q = fib ((r,m),a.1) ∧ R { st with msgs := (r,m,H q)::st.msgs } a.2
  sign : ∀ {st c}, R st c → ∀ m,
    let o := esignLookup z.T m (etouch P m z.r0 z.T c)
    signDone w raw st m (o.1.map fun y => (toR y.1,y.2)) = signer st m ∧
    R (signer st m).2 o.2

section
variable {ans : Opening} {w : Plant} {raw : CtrTab} {fib : FibTab} {P : Params}
  {z : DigestTable} {g H : Hash} {signer : Signer} {R : DetSt → CCore → Prop}
  (link : Link ans w raw fib P z g H signer R) (tp : Tape)

include link

theorem checks_priced_R1
    (B : List Check → Prop) {α : Type} (p : OracleComp FSpec α) :
    ∀ i n l st c, Agrees g st → R st c →
      (B (runFixed ans w raw H signer tp p i n l st).checks → B st.checks ∨
        (erunY P z.r0 z.T g
          (playerY ans w raw fib tp (checkFlag w raw B) (priceR1 w) p i st) n l c).2.1 = true) ∧
      guessSumR1 w (runFixed ans w raw H signer tp p i n l st).checks =
        guessSumR1 w st.checks +
          (erunY P z.r0 z.T g
            (playerY ans w raw fib tp (checkFlag w raw B) (priceR1 w) p i st) n l c).2.2 ∧
      R (runFixed ans w raw H signer tp p i n l st)
        (erunY P z.r0 z.T g (playerY ans w raw fib tp (checkFlag w raw B) (priceR1 w) p i st) n l c).1 := by
  classical
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro i n l st c _ j
    cases n <;> exact ⟨Or.inl, (add_zero _).symm,j⟩
  | query_bind q k ih =>
    intro i n l st c agree j
    rcases q with (a | q) | m
    · exact ih (coinOf tp i a) (i + 1) n l st c agree j
    · cases n with
      | zero =>
        rw [erunY_zero]
        exact ⟨Or.inl, (add_zero _).symm,j⟩
      | succ n =>
        let tail := fun y => playerY ans w raw fib tp (checkFlag w raw B) (priceR1 w) (k y) i
        change (B (runFixed _ _ _ _ _ _ (k (callT ans w raw H st q).1) i n l (callT ans w raw H st q).2).checks →
            B st.checks ∨ (erunY _ _ _ g (hashY ans w raw fib (checkFlag w raw B) (priceR1 w) st q tail) (n + 1) l c).2.1 = true) ∧
          guessSumR1 w (runFixed _ _ _ _ _ _ (k (callT ans w raw H st q).1) i n l (callT ans w raw H st q).2).checks =
            guessSumR1 w st.checks +
              (erunY _ _ _ g (hashY ans w raw fib (checkFlag w raw B) (priceR1 w) st q tail) (n + 1) l c).2.2 ∧
          R (runFixed ans w raw H signer tp (k (callT ans w raw H st q).1) i n l (callT ans w raw H st q).2)
            (erunY _ _ _ g (hashY ans w raw fib (checkFlag w raw B) (priceR1 w) st q tail) (n + 1) l c).1
        unfold hashY
        cases hd : hMsgFrameM q with
        | some a =>
          obtain ⟨r, m⟩ := a
          obtain ⟨yEq,hj⟩ := link.digest j hd
          have hcall : callT ans w raw H st q = (H q, { st with msgs := (r, m, H q) :: st.msgs }) := by
            unfold callT; rw [link.closed j hd, record_hMsg _ st hd]
          rw [hcall]
          simp only [erunY, tail, ← yEq, record_hMsg _ st hd]
          exact ih _ i n l { st with msgs := (r, m, H q) :: st.msgs } _ agree hj
        | none =>
          have eq := link.other q hd
          unfold callT
          cases ho : ans w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q with
          | some a =>
            simp only [erunY, tail]
            exact ih a i n l st c agree j
          | none =>
            rw [eq]
            cases hm : checkMemo st q with
            | some y =>
              obtain ⟨ch, hc, hq, hy⟩ := checkMemo_some hm
              have gy : g q = y := hq ▸ hy ▸ agree ch hc
              have old : st.record (wordsOf w.vals w.sr raw) q (g q) = st := by
                unfold DetSt.record; rw [hd]; exact if_pos ⟨ch, hc, hq⟩
              dsimp only
              rw [old, gy]
              simp only [erunY, tail]
              exact ih y i n l st c agree j
            | none =>
              have newList : st.record (wordsOf w.vals w.sr raw) q (g q) =
                  { st with checks := (st.sd, st.sw (wordsOf w.vals w.sr raw), q, g q) :: st.checks } := by
                unfold DetSt.record; rw [hd]; exact if_neg (checkMemo_none hm)
              let st' := st.record (wordsOf w.vals w.sr raw) q (g q)
              have hj : R st' c := by
                rw [show st' = _ from newList]; exact link.record j _
              obtain ⟨ih1, ih2, ih3⟩ := ih (g q) i n l st' c (agrees_record g st agree _ q) hj
              simp only [erunY, tail]
              constructor
              · intro bad
                cases hf : checkFlag w raw B st q (g q) with
                | true => exact .inr (by simp)
                | false =>
                  by_cases prev : B st.checks
                  · exact .inl prev
                  · have nb : ¬ B st'.checks := by simpa [st', newList, checkFlag, prev] using hf
                    exact .inr (by simpa using (ih1 bad).resolve_left nb)
              · refine ⟨?_,ih3⟩
                rw [ih2, show st'.checks = (st.sd, st.sw (wordsOf w.vals w.sr raw), q, g q) :: st.checks by rw [show st' = _ from newList],
                  guessSumR1]
                dsimp only [priceR1]
                ring
    · cases n with
      | zero =>
        rw [erunY_zero]
        exact ⟨Or.inl, (add_zero _).symm,j⟩
      | succ n => cases l with
        | zero => exact ⟨Or.inl, (add_zero _).symm,j⟩
        | succ l =>
          obtain ⟨he, hj⟩ := link.sign j m
          let o := esignLookup z.T m (etouch P m z.r0 z.T c)
          let a := signDone w raw st m (o.1.map fun y => (toR y.1, y.2))
          have he' : a = signer st m := he
          have eq : (signer st m).2.checks = st.checks := by
            rw [← he']; exact signDone_checks _ _ _ _ _
          obtain ⟨ih1, ih2, ih3⟩ := ih (signer st m).1 i n l _ o.2
            (show Agrees g (signer st m).2 by intro ch hc; exact agree _ (eq ▸ hc)) hj
          rw [eq] at ih1 ih2
          change (B (runFixed _ _ _ _ _ _ (k (signer st m).1) i n l (signer st m).2).checks →
              B st.checks ∨ (erunY _ _ _ g (playerY _ _ _ _ _ _ _ (k a.1) i a.2) n l o.2).2.1 = true) ∧
            guessSumR1 w (runFixed _ _ _ _ _ _ (k (signer st m).1) i n l (signer st m).2).checks =
              guessSumR1 w st.checks +
                (erunY _ _ _ g (playerY _ _ _ _ _ _ _ (k a.1) i a.2) n l o.2).2.2 ∧
            R (runFixed ans w raw H signer tp (k (signer st m).1) i n l (signer st m).2)
              (erunY _ _ _ g (playerY _ _ _ _ _ _ _ (k a.1) i a.2) n l o.2).1
          rw [he']
          exact ⟨ih1, ih2, ih3⟩

end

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
    (m : Message) (o : Option (MRVal × GoodDigest)) : Kept n (signDone w raw st m o).2 := by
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

open S2769.Security (cE IsKey halfCost ofQ ofQ_add ofQ_mul ofQ_nat ofQ_mono HalfBad RootBad
  histAt_mono tape numbers)
open Bgs4.Ext2899
open Bgs4.Ext2899.EarlyTail

/-- `S2795.Security.someHalf_mono` and `someRoot_mono` for the weighted code (`CodeW.Choice`). -/
private theorem halfKnown_mono {U : Nat} {S T : Set CodeW.Choice} (h : S ⊆ T) {o b : Nat} (H : CodeW.halfKnown U S o b) : CodeW.halfKnown U T o b := fun x hx => by
  have hs : {c ∈ S | CodeW.owner U c 0 ≠ o} ⊆ {c ∈ T | CodeW.owner U c 0 ≠ o} := fun _ a => ⟨h a.1, a.2⟩
  exact CodeW.knownRev_mono hs _ _ (H x hx)
private theorem someHalf_mono {U : Nat} {S T : Set CodeW.Choice} (h : S ⊆ T) : CodeW.someHalf U S → CodeW.someHalf U T :=
  fun ⟨o, ho, b, hb, H⟩ => ⟨o, ho, b, hb, halfKnown_mono h H⟩
private theorem someRoot_mono {U : Nat} {S T : Set CodeW.Choice} (h : S ⊆ T) : CodeW.someRoot U S → CodeW.someRoot U T :=
  fun ⟨o, ho, H⟩ => ⟨o, ho, fun b hb => halfKnown_mono h (H b hb)⟩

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

theorem surcharge_eq (a : List GoodDigest) : surcharge a = 1 / 2 * ind (HalfBad a) + ind (RootBad a) := by
  classical
  unfold surcharge ind; split_ifs <;> simp

/-- **Signed digests against `tape`**, for any event that only grows with the signed digests. -/
theorem signed_le_tape {P : Prm Salt GoodDigest} (B : List GoodDigest → Prop) (hB : ∀ a b, (∀ y ∈ a, y ∈ b) → B a → B b)
    (A : Adv Salt Message GoodDigest) (Q : Nat) :
    Pr[fun c => B c.sd | R97.detGame P A Q S2795.LIFETIME] ≤ Pr[B | tape P] + Pr[fun c => EARLY_CAPM < c.early.length | R97.detGame P A Q S2795.LIFETIME] := by
  have hJ := detGame_eq_blind P A Q S2795.LIFETIME EARLY_CAPM
  have hPr : ∀ q : Core Salt Message GoodDigest → Prop, Pr[q | R97.detGame P A Q S2795.LIFETIME] =
      expectedValue (sampleList P.dist S2795.LIFETIME) fun b => expectedValue (sampleList P.dist EARLY_CAPM) fun e =>
        expectedValue (run P A Q S2795.LIFETIME (initSt b e)) fun s => ind (q s.core) := fun q => by
    rw [probEvent_eq_ev_ind, ev_congr_S hJ]
    simp only [expectedValue_bind, expectedValue_pure]
  rw [hPr, hPr, probEvent_eq_ev_ind, tape, ← ev_cat P S2795.LIFETIME EARLY_CAPM, ← expectedValue_add]
  refine expectedValue_mono_of_support fun b hb => ?_
  rw [← expectedValue_add]
  refine expectedValue_mono_of_support fun e he => ?_
  have hbl : b.length = S2795.LIFETIME := sampleList_length_of_mem _ _ b hb
  have hel : e.length = EARLY_CAPM := sampleList_length_of_mem _ _ e he
  rw [← ev_const (run P A Q S2795.LIFETIME (initSt b e)) (ind (B (b ++ e))), ← expectedValue_add]
  refine expectedValue_mono_of_support fun s hs => ?_
  by_cases h1 : B s.core.sd
  · by_cases hK : EARLY_CAPM < s.core.early.length
    · rw [ind_of hK]; exact (ind_le_one _).trans le_add_self
    · obtain ⟨_, hI⟩ := run_inv P b e A Q S2795.LIFETIME (initSt b e) (inv_init b e S2795.LIFETIME hbl.ge) s hs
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
    Pr[fun c => EARLY_CAPM < c.early.length | R97.detGame P A Q S2795.LIFETIME] ≤ ofQ (1 / 2 ^ 367) := by
  obtain ⟨hFM, hqt, -, hQq⟩ := ShrincsGolfCandidate.S2769.DetFMSalt.detFMHyp_salt P hP.line hP.r0 A Q S2795.LIFETIME hQ
  refine (ShrincsGolfCandidate.S2769.DetFMSalt.tail_cap_le_salt hFM hqt hQq).trans ?_
  unfold ofQ; apply ENNReal.ofReal_le_ofReal; push_cast; exact exp_neg255_le

/-- **Expected surcharge at the end of the digest game.** -/
theorem surcharge_game {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : IsKey S P) (A : Adv Salt Message GoodDigest) {Q : Nat} (hQ : Q ≤ 2 ^ 127) :
    expectedValue (R97.detGame P A Q S2795.LIFETIME) (fun c => surcharge c.sd) ≤ Pr[HalfBad | tape P] / 2 + Pr[RootBad | tape P] + ofQ (1 / 2 ^ 366) := by
  simp only [surcharge_eq]
  rw [expectedValue_add, ev_const_mul, ← probEvent_eq_ev_ind, ← probEvent_eq_ev_ind]
  have h1 := (signed_le_tape HalfBad (fun _ _ => halfBad_mono) A Q).trans (add_le_add (le_refl (Pr[HalfBad | tape P])) (early_tail hP A hQ))
  have h2 := (signed_le_tape RootBad (fun _ _ => rootBad_mono) A Q).trans (add_le_add (le_refl (Pr[RootBad | tape P])) (early_tail hP A hQ))
  have h3 : (ofQ (1 / 2 ^ 366) : ℝ≥0∞) = ofQ (1 / 2 ^ 367) + ofQ (1 / 2 ^ 367) := by rw [← ofQ_add (by positivity) (by positivity)]; congr 1; decide +kernel
  have h4 : (1 / 2 : ℝ≥0∞) ≤ 1 := by rw [one_div]; exact ENNReal.inv_le_one.2 (by norm_num)
  calc _ ≤ 1 / 2 * (Pr[HalfBad | tape P] + ofQ (1 / 2 ^ 367)) + (Pr[RootBad | tape P] + ofQ (1 / 2 ^ 367)) := by gcongr
    _ = Pr[HalfBad | tape P] / 2 + Pr[RootBad | tape P] + (1 / 2 * ofQ (1 / 2 ^ 367) + ofQ (1 / 2 ^ 367)) := by
      generalize ofQ (1 / 2 ^ 367) = x; simp only [div_eq_mul_inv, one_mul]; ring
    _ ≤ _ := by rw [h3]; exact add_le_add le_rfl (add_le_add (mul_le_of_le_one_left' h4) le_rfl)

/-- **Surcharge of `Q` calls**: `Q * halfCost`, and `2^-366` for too many early digests. -/
theorem surcharge_total {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : IsKey S P) (A : Adv Salt Message GoodDigest) {Q : Nat} (hQ : Q ≤ 2 ^ 127) :
    Q * (cE * expectedValue (R97.detGame P A Q ShrincsGolf.LIFETIME) (fun c => surcharge c.sd)) ≤ Q * halfCost P + ofQ (1 / 2 ^ 366) := by
  obtain ⟨-, -, -, -, n5, n6, -⟩ := numbers
  have hc : (Q : ℝ≥0∞) * cE ≤ 1 := by
    have h1 : ofQ 1 = 1 := by unfold ofQ; simp
    rw [← ofQ_nat Q, ← h1]; unfold cE; rw [← ofQ_mul (by positivity)]
    refine ofQ_mono (le_trans ?_ n6)
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hQ) n5
  calc _ ≤ Q * (cE * (Pr[HalfBad | tape P] / 2 + Pr[RootBad | tape P] + ofQ (1 / 2 ^ 366))) := by gcongr; exact surcharge_game hP A hQ
    _ = Q * halfCost P + Q * cE * ofQ (1 / 2 ^ 366) := by unfold halfCost; ring
    _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left' hc)

end ShrincsGolfCandidate.J4

-- Modified 2026-12-18 by Kasimir for the paired digest law and encoded program.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.S54.Hazard
import ShrincsGolfCandidate.Match.RedPkJBill
import ShrincsGolfCandidate.Match.DetFMSalt
import ShrincsGolfCandidate.Bgs4.Ext2899.EarlyChernoff2899
import ShrincsGolfCandidate.Match.RedPkJProj
import ShrincsGolfCandidate.Match.RedPkJFail
set_option debug.skipKernelTC true

/-! The fixed-table relation and the global early-tail bound for the half surcharge. -/
namespace ShrincsGolfCandidate.S54

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899
open Bgs4.Ext2899.R97 (Adv Core St MState HqPre SgPre emptyCore initSt sampleList popOr signLookup earlyUpd freshUpd advSeen isHonestSig)
open S2795.Eager (IsHon walkCore ehqFresh ehqLookup esignLookup Rel Mono ehqLookup_eq_fresh freshCore ehqFresh_upd const_bind IsSignedAt Grow)
open scoped ENNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

open R97 (ev_const ev_swap ev_congr_S sampleList_pop_law sampleList_length_of_mem ev_const_mul
  ind ind_le_one ind_of ind_of_not probEvent_eq_ev_ind inv_init Ycov)
local notation "covL" => J3.rowCovered
local notation "covL_mono" => J3.rowCovered_mono
local notation "cE" => S2769.Red.PkE.circuitCharge
open J3 (AdvY toAdv Fresh Inside HasTag tagFlag NewTag EarlyException hidden_observed)
open SpikeJ (play ev_play_node ev_play_stop)
open S2795.Cost (detBadH)
open S2769 S2769.Scheme S2769.Red
open S2795.Security.Proj (Tape coinOf)
open J3 (FSpec checkFlag record_hMsg Recorded points Agrees agrees_record callT)
open J8 (priceR1 guessSumR1)
open J8.Shared (Opening checkMemo checkMemo_none checkMemo_some signDone_checks billed)
open S2795.Budgets (extend tableDraw tableSampler)
open J4 (Signer runFixed halfBad_mono rootBad_mono surcharge_eq)
open S2795.Security (ofQ ofQ_add ofQ_mul ofQ_nat ofQ_mono)
open S2769.Red.Disclosure (tape)
open R97 (ev_cat)
abbrev DigestTable := Tabs Salt Message S2769.PairedVerify.Item Seed

/-- Only canonical public points can appear in the covered digest event. -/
abbrev CanonicalWin := HWin

/-- Only the digest and signing transitions depend on the signer link.
A fresh table answer does not change the message or signature history. -/
structure Link (ans : Opening) (w : Plant) (raw : CtrTab) (fib : Fibers) (P : Params S2769.PairedVerify.Item)
    (z : DigestTable) (g H : Hash) (signer : Signer) (R : DetSt → CCore → Prop) : Prop where
  done : ∀ st m, ∃ o, signer st m = signDone w raw st m o
  init : R ⟨[],[],[]⟩ emptyCore
  win : ∀ {st c}, R st c → CanonicalWin w raw st → detBadH covL c
  signed : ∀ {st c}, R st c → ∀ y ∈ st.sd, y ∈ c.sd
  other : ∀ q, SaltCore.hMsgFrameM q = none → H q = g q
  record : ∀ {st c}, R st c → ∀ xs, R { st with checks := xs } c
  closed : ∀ {st c}, R st c → ∀ {q r m}, SaltCore.hMsgFrameM q = some (r,m) →
    ans w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q = none
  spare : ∀ {st c}, R st c → ∀ {q r m}, SaltCore.hMsgFrameM q = some (r,m) →
    ¬ r.toNat < modulus → H q = fib.spare q ∧ R { st with msgs := (r,m,H q)::st.msgs } c
  digest : ∀ {st c}, R st c → ∀ {q r m}, SaltCore.hMsgFrameM q = some (r,m) →
    r.toNat < modulus →
    let a := ehqLookup z.T (unpack r) m (etouch P m z.r0 z.T c)
    H q = fib.dig ((unpack r,m),a.1) ∧ R { st with msgs := (r,m,H q)::st.msgs } a.2
  sign : ∀ {st c}, R st c → ∀ m,
    let o := esignLookup z.T m (etouch P m z.r0 z.T c)
    signDone w raw st m (o.1.map fun y => (pack y.1,y.2)) = signer st m ∧
    R (signer st m).2 o.2

section
variable {ans : Opening} {w : Plant} {raw : CtrTab} {fib : Fibers} {P : Params S2769.PairedVerify.Item}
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
        cases hd : SaltCore.hMsgFrameM q with
        | some a =>
          obtain ⟨r, m⟩ := a
          have hcall : callT ans w raw H st q = (H q, { st with msgs := (r, m, H q) :: st.msgs }) := by
            unfold callT; rw [link.closed j hd, record_hMsg _ st hd]
          rw [hcall]
          by_cases hr : r.toNat < modulus
          swap
          · obtain ⟨yEq,hj⟩ := link.spare j hd hr
            simp only [if_neg hr, erunY, tail, ← yEq, record_hMsg _ st hd]
            exact ih _ i n l { st with msgs := (r, m, H q) :: st.msgs } _ agree hj
          obtain ⟨yEq,hj⟩ := link.digest j hd hr
          simp only [if_pos hr, erunY, tail, ← yEq, record_hMsg _ st hd]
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
          let a := signDone w raw st m (o.1.map fun y => (pack y.1, y.2))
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
/-- **Signed digests against `tape`**, for any event that only grows with the signed digests. -/
theorem signed_le_tape {P : Params S2769.PairedVerify.Item} (B : List S2769.PairedVerify.Item → Prop) (hB : ∀ a b, (∀ y ∈ a, y ∈ b) → B a → B b)
    (A : Adv Salt Message S2769.PairedVerify.Item) (Q : Nat) :
    Pr[fun c => B c.sd | detGame P A Q S2795.LIFETIME] ≤ Pr[B | tape (coverageParams P)] + Pr[fun c => EARLY_CAPM < c.early.length | detGame P A Q S2795.LIFETIME] := by
  have hJ := detGame_eq_blind P A Q S2795.LIFETIME EARLY_CAPM
  have hPr : ∀ q : Core Salt Message S2769.PairedVerify.Item → Prop, Pr[q | detGame P A Q S2795.LIFETIME] =
      expectedValue (sampleList P.dist S2795.LIFETIME) fun b => expectedValue (sampleList P.dist EARLY_CAPM) fun e =>
        expectedValue (run P A Q S2795.LIFETIME (initSt b e)) fun s => ind (q s.core) := fun q => by
    rw [probEvent_eq_ev_ind, ev_congr_S hJ]
    simp only [expectedValue_bind, expectedValue_pure]
  rw [hPr, hPr, probEvent_eq_ev_ind, tape, Match2769.LD, ← ev_cat (coverageParams P) S2795.LIFETIME EARLY_CAPM, show (coverageParams P).dist = P.dist from rfl, ← expectedValue_add]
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
theorem early_tail {S : Finset HTPos} {P : Params S2769.PairedVerify.Item} (hP : IsKey S P) (A : Adv Salt Message S2769.PairedVerify.Item) {Q : Nat} (hQ : Q ≤ 2 ^ 127) :
    Pr[fun c => EARLY_CAPM < c.early.length | detGame P A Q S2795.LIFETIME] ≤ ofQ (1 / 2 ^ 367) := by
  refine (DetFMSalt.stride_tail P hP.line hP.r0 hP.attempts hP.acc_le A Q S2795.LIFETIME hQ).trans ?_
  unfold ofQ
  apply ENNReal.ofReal_le_ofReal
  push_cast
  exact EarlyTail.exp_neg255_le

noncomputable def rowHalfCost (P : J4.Params) : ℝ≥0∞ :=
  cE * (Pr[halfEvent | tape P] / 2 + Pr[rootEvent | tape P])

/-- **Expected surcharge at the end of the digest game.** -/
theorem surcharge_game {S : Finset HTPos} {P : Params S2769.PairedVerify.Item} (hP : IsKey S P) (A : Adv Salt Message S2769.PairedVerify.Item) {Q : Nat} (hQ : Q ≤ 2 ^ 127) :
    expectedValue (detGame P A Q S2795.LIFETIME) (fun c => surcharge c.sd) ≤ Pr[halfEvent | tape (coverageParams P)] / 2 + Pr[rootEvent | tape (coverageParams P)] + ofQ (1 / 2 ^ 366) := by
  simp only [surcharge_eq]
  rw [expectedValue_add, ev_const_mul, ← probEvent_eq_ev_ind, ← probEvent_eq_ev_ind]
  have h1 := (signed_le_tape halfEvent (fun _ _ => halfBad_mono) A Q).trans (add_le_add (le_refl (Pr[halfEvent | tape (coverageParams P)])) (early_tail hP A hQ))
  have h2 := (signed_le_tape rootEvent (fun _ _ => rootBad_mono) A Q).trans (add_le_add (le_refl (Pr[rootEvent | tape (coverageParams P)])) (early_tail hP A hQ))
  have h3 : (ofQ (1 / 2 ^ 366) : ℝ≥0∞) = ofQ (1 / 2 ^ 367) + ofQ (1 / 2 ^ 367) := by rw [← ofQ_add (by positivity) (by positivity)]; congr 1; decide +kernel
  have h4 : (1 / 2 : ℝ≥0∞) ≤ 1 := by rw [one_div]; exact ENNReal.inv_le_one.2 (by norm_num)
  calc _ ≤ 1 / 2 * (Pr[halfEvent | tape (coverageParams P)] + ofQ (1 / 2 ^ 367)) + (Pr[rootEvent | tape (coverageParams P)] + ofQ (1 / 2 ^ 367)) := by gcongr
    _ = Pr[halfEvent | tape (coverageParams P)] / 2 + Pr[rootEvent | tape (coverageParams P)] + (1 / 2 * ofQ (1 / 2 ^ 367) + ofQ (1 / 2 ^ 367)) := by
      generalize ofQ (1 / 2 ^ 367) = x; simp only [div_eq_mul_inv, one_mul]; ring
    _ ≤ _ := by rw [h3]; exact add_le_add le_rfl (add_le_add (mul_le_of_le_one_left' h4) le_rfl)

/-- **Surcharge of `Q` calls**: `Q * rowHalfCost`, and `2^-366` for too many early digests. -/
theorem surcharge_total {S : Finset HTPos} {P : Params S2769.PairedVerify.Item} (hP : IsKey S P) (A : Adv Salt Message S2769.PairedVerify.Item) {Q : Nat} (hQ : Q ≤ 2 ^ 127) :
    Q * (cE * expectedValue (detGame P A Q ShrincsGolf.LIFETIME) (fun c => surcharge c.sd)) ≤ Q * rowHalfCost (coverageParams P) + ofQ (1 / 2 ^ 366) := by
  have n5 : 0 ≤ Match2769.c := by decide +kernel
  have n6 : Match2769.c * 2^127 ≤ 1 := by decide +kernel
  have hc : (Q : ℝ≥0∞) * cE ≤ 1 := by
    have h1 : ofQ 1 = 1 := by unfold ofQ; simp
    change (Q : ℝ≥0∞) * ofQ Match2769.c ≤ 1
    rw [← ofQ_nat Q, ← h1, ← ofQ_mul (by positivity)]
    refine ofQ_mono (le_trans ?_ n6)
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hQ) n5
  calc _ ≤ Q * (cE * (Pr[halfEvent | tape (coverageParams P)] / 2 + Pr[rootEvent | tape (coverageParams P)] + ofQ (1 / 2 ^ 366))) := by gcongr; exact surcharge_game hP A hQ
    _ = Q * rowHalfCost (coverageParams P) + Q * cE * ofQ (1 / 2 ^ 366) := by unfold rowHalfCost; ring
    _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left' hc)

end ShrincsGolfCandidate.S54

/-! Coin tape and independent answer tables for the detached stride experiment. -/
namespace ShrincsGolfCandidate.S54

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899
open Bgs4.Ext2899.R97 (Adv Core St MState HqPre SgPre emptyCore initSt sampleList popOr signLookup earlyUpd freshUpd advSeen isHonestSig)
open S2795.Eager (IsHon walkCore ehqFresh ehqLookup esignLookup Rel Mono ehqLookup_eq_fresh freshCore ehqFresh_upd const_bind IsSignedAt Grow)
open scoped ENNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

open R97 (ev_const ev_swap ev_congr_S sampleList_pop_law sampleList_length_of_mem ev_const_mul
  ind ind_le_one ind_of ind_of_not probEvent_eq_ev_ind inv_init Ycov)
local notation "covL" => J3.rowCovered
local notation "covL_mono" => J3.rowCovered_mono
local notation "cE" => S2769.Red.PkE.circuitCharge
open J3 (AdvY toAdv Fresh Inside HasTag tagFlag NewTag EarlyException hidden_observed)
open SpikeJ (play ev_play_node ev_play_stop)
open S2795.Cost (detBadH)
open S2769 S2769.Scheme S2769.Red
open S2795.Security.Proj (Tape coinOf)
open J3 (FSpec checkFlag record_hMsg Recorded points Agrees agrees_record callT)
open J8 (priceR1 guessSumR1)
open J8.Shared (Opening checkMemo checkMemo_none checkMemo_some signDone_checks billed)
open S2795.Budgets (extend tableDraw tableSampler)
open S2769.Red.PkJ (dK firstV decKey decKey_iff addSig_mem addSig_rest cb cb_coin cb_hash cb_sign prog openAns_hMsg)
open S2795.Wire (wireHMsg)
open S2795.Transfer
open S2795.Red (simulateQ_fixed_congr)
open S2795.Security.Proj (TS TS_absorb coinOf_update coinLaw fixed_hash HashAbsorbs absorbs_unique absorbs_tableDraw swap2)
open Classical

/-- Use the same detached execution as the real-game reduction. -/
noncomputable abbrev strideGame := S2769.Red.detGame
noncomputable abbrev detExp := S2769.Red.detExp
section
variable (w : Plant) (pm : MsgTab) (raw : CtrTab)

/-- `detSign` on the hash `H`. -/
noncomputable def signV (H : Hash) (st : DetSt) (m : Message) : Option Sig × DetSt :=
  signDone w raw st m ((firstV (fun i => dK w raw (H (wireHMsg (widen (lineG (seedOf (pm m)) i)) m))) M_FTS 0).map fun y => (pack (lineG (seedOf (pm m)) y.1), y.2))

noncomputable abbrev runV (H : Hash) (tp : Tape) {α : Type} (p : OracleComp FSpec α) :=
  J4.runFixed openAns w raw H (signV w pm raw H) tp p

theorem signV_eq (H : Hash) : signV w pm raw H = PkJ.signV w pm raw H := by
  funext st m
  unfold signV PkJ.signV
  have he : (fun i => dK w raw (H (wireHMsg (S2769.widen (saltAt (saltSeed (pm m)) i)) m))) =
      (fun i => dK w raw (H (wireHMsg (widen (lineG (seedOf (pm m)) i)) m))) := by
    funext i
    rw [SignU.widen_saltAt]
  rw [he]
  simp only [SignU.saltAt_line, pack]

theorem detRun_tape (H : Hash) (K : ℕ) {α : Type} (p : OracleComp FSpec α) :
    ∀ (i rem srem : ℕ) (st : DetSt), i + cb p ≤ K →
      𝒮[simulateQ (fixed H) (S2769.Red.detRun w pm raw p rem srem st) >>= fun o => pure o.2] =
      𝒮[TS K >>= fun tp => pure (runV w pm raw H tp p i rem srem st)] := by
  unfold runV
  rw [signV_eq]
  exact PkJ.detRun_tape w pm raw H K p
end

/-- Draw ordinary answers independently of the entire message frame.
Within the frame, SH uses its digest fibers only at canonical points. -/
noncomputable def mix (g h : Hash) : Hash := fun q =>
  if (SaltCore.hMsgFrameM q).isSome then h q else g q

noncomputable def combined (dec : BitVec 256 → Option S2769.PairedVerify.Item) (D : Finset Query) : ProbComp Hash :=
  tableDraw D >>= fun g => SH dec D >>= fun h => pure (mix (extend D ∅ g) h)

theorem absorbs_combined (dec : BitVec 256 → Option S2769.PairedVerify.Item) (D : Finset Query) :
    HashAbsorbs D (combined dec D) := by
  intro q hq γ k
  unfold combined
  simp only [bind_assoc, pure_bind]
  by_cases e : (SaltCore.hMsgFrameM q).isSome = true
  · have eq : ∀ (u : BitVec 256) (g h : Hash),
        Function.update (mix g h) q u = mix g (Function.update h q u) := by
      intro u g h; funext x
      by_cases a : x = q
      · subst x; simp [mix,e]
      · simp [mix,Function.update_of_ne a]
    simp only [eq]
    rw [swap2]
    apply evalSPMF_bind_congr'; intro g
    exact absorbs_SH dec D q hq γ fun h => k (mix (extend D ∅ g) h)
  · have eq : ∀ (u : BitVec 256) (g h : Hash),
        Function.update (mix g h) q u = mix (Function.update g q u) h := by
      intro u g h; funext x
      by_cases a : x = q
      · subst x; simp [mix,e]
      · simp [mix,Function.update_of_ne a]
    simp only [eq]
    have a := absorbs_tableDraw D q hq γ fun g => SH dec D >>= fun h => k (mix g h)
    simpa only [bind_assoc,pure_bind] using a

/-- **The detached game on tables.** -/
theorem det_law (w : Plant) (pm : MsgTab) (raw : CtrTab) (Q : ℕ) (adv : Adversary Sizes69) (D : Finset Query) (hD : footprint (strideGame w pm raw Q adv) ⊆ D)
    (F : DetSt → ℝ≥0∞) : expectedValue ((simulateQ shared (strideGame w pm raw Q adv)).run' ∅) F =
      expectedValue (tableDraw D) fun g => expectedValue (tableDraw D) fun spare =>
      expectedValue (SF (dK w raw)) fun fib => expectedValue (ST (dK w raw)) fun T =>
        expectedValue (TS (cb (prog adv w))) fun tp =>
          F (runV w pm raw (mix (extend D ∅ g) (mergeH (extend D ∅ spare) fib T)) tp (prog adv w) 0 Q ShrincsGolf.LIFETIME ⟨[], [], []⟩) := by
  have h1 := shared_eager (strideGame w pm raw Q adv) D hD ∅
  have h2 := absorbs_unique (absorbs_tableDraw D) (absorbs_combined (dK w raw) D) (fun h => simulateQ (fixed h) (strideGame w pm raw Q adv)) fun h h' e =>
    congrArg _ (simulateQ_fixed_congr _ fun q hq => e q (hD hq))
  have h3 : ∀ H, 𝒮[simulateQ (fixed H) (strideGame w pm raw Q adv)] =
      𝒮[TS (cb (prog adv w)) >>= fun tp => pure (runV w pm raw H tp (prog adv w) 0 Q ShrincsGolf.LIFETIME ⟨[], [], []⟩)] := fun H => by
    rw [← detRun_tape w pm raw H _ (prog adv w) 0 Q ShrincsGolf.LIFETIME ⟨[], [], []⟩ (by omega)]
    unfold strideGame S2769.Red.detGame
    rw [simulateQ_map, map_eq_bind_pure_comp]; rfl
  simp only [combined, SH, bind_assoc, pure_bind] at h2
  rw [ev_congr_S (h1.trans h2)]
  simp only [expectedValue_bind, ev_congr_S (h3 _), expectedValue_pure]

end ShrincsGolfCandidate.S54

/-! The eager stride game agrees with the detached signer on supported draws, including repeats, failures and unused frame words. -/
namespace ShrincsGolfCandidate.S54

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899
open Bgs4.Ext2899.R97 (Adv Core St MState HqPre SgPre emptyCore initSt sampleList popOr signLookup earlyUpd freshUpd advSeen isHonestSig)
open S2795.Eager (IsHon walkCore ehqFresh ehqLookup esignLookup Rel Mono ehqLookup_eq_fresh freshCore ehqFresh_upd const_bind IsSignedAt Grow)
open scoped ENNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

open R97 (ev_const ev_swap ev_congr_S sampleList_pop_law sampleList_length_of_mem ev_const_mul
  ind ind_le_one ind_of ind_of_not probEvent_eq_ev_ind inv_init Ycov)
local notation "covL" => J3.rowCovered
local notation "covL_mono" => J3.rowCovered_mono
local notation "cE" => S2769.Red.PkE.circuitCharge
open J3 (AdvY toAdv Fresh Inside HasTag tagFlag NewTag EarlyException hidden_observed)
open SpikeJ (play ev_play_node ev_play_stop)
open S2795.Cost (detBadH)
open S2769 S2769.Scheme S2769.Red
open S2795.Security.Proj (Tape coinOf)
open J3 (FSpec checkFlag record_hMsg Recorded points Agrees agrees_record callT)
open J8 (priceR1 guessSumR1)
open J8.Shared (Opening checkMemo checkMemo_none checkMemo_some signDone_checks billed)
open S2795.Budgets (extend tableDraw tableSampler)
open S2769.Red.PkJ (dK firstV decKey decKey_iff addSig_mem addSig_rest cb cb_coin cb_hash cb_sign prog openAns_hMsg)
open S2795.Wire (wireHMsg)
open S2795.Transfer
open S2795.Red (simulateQ_fixed_congr)
open S2795.Security.Proj (TS TS_absorb coinOf_update coinLaw fixed_hash HashAbsorbs absorbs_unique absorbs_tableDraw swap2)
theorem mix_wire (g h : Hash) (r : Salt) (m : Message) :
    mix g h (wireHMsg (widen r) m) = h (wireHMsg (widen r) m) := by
  rw [← pack_widen]
  simp [mix, SaltCore.hMsgFrameM_wireHMsg]

/-- The two runs agree on what the forger saw and what was signed. -/
structure J (w : Plant) (pm : MsgTab) (raw : CtrTab) (T : DigTab) (st : DetSt) (c : Core Salt Message S2769.PairedVerify.Item) : Prop where
  tinv : TInv (decPrm (dK w raw)) (r0Of pm) T c
  msgs : ∀ r m y, (r, m, y) ∈ st.msgs → r.toNat < modulus → dK w raw y = T (unpack r, m) ∧ ∀ g, T (unpack r, m) = some g → (unpack r, m, g) ∈ advSeen c ∨ IsSignedAt c m (unpack r)
  signed : ∀ m x, IsSignedAt c m x → ∃ g, (m, pack x, g) ∈ st.sigs
  sigs : ∀ x ∈ st.sigs, x.2.2 ∈ c.sd

section
variable {w : Plant} {pm : MsgTab} {raw : CtrTab} {T : DigTab}

theorem J.empty : J w pm raw T ⟨[], [], []⟩ emptyCore where
  tinv := tinv_empty _ _ _
  msgs _ _ _ h := by cases h
  signed m x h := by obtain ⟨g, h | ⟨k, h⟩⟩ := h <;> simp [emptyCore] at h
  sigs _ h := by cases h

/-- **A win of the detached game is one of the digest game.** -/
theorem J.win {st : DetSt} {c : Core Salt Message S2769.PairedVerify.Item} (j : J w pm raw T st c) (h : CanonicalWin w raw st) : detBadH covL c := by
  obtain ⟨⟨r, m, y⟩, he, hr, g, hd, ha, hc, hn⟩ := h
  obtain ⟨h1, h2⟩ := j.msgs r m y he hr
  have hT : T (unpack r, m) = some g := h1.symm.trans (decKey_iff.2 ⟨hd, ha⟩)
  have hs : ¬ IsSignedAt c m (unpack r) := fun a => by
    obtain ⟨g', hg⟩ := j.signed m _ a
    rw [pack_unpack hr] at hg; exact hn _ hg ⟨rfl, rfl⟩
  refine ⟨(unpack r, m, g), (h2 g hT).resolve_right hs, fun ⟨k, a⟩ => hs ⟨g, ?_⟩, covL_mono _ _ g (fun x hx => ?_) hc⟩
  · exact a.symm.imp id fun a => ⟨k, a⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx; exact j.sigs s hs

theorem J.sd {st : DetSt} {c : Core Salt Message S2769.PairedVerify.Item} (j : J w pm raw T st c) : ∀ y ∈ st.sd, y ∈ c.sd := fun x hx => by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx; exact j.sigs s hs

/-- One digest query. -/
theorem J.hash {st : DetSt} {c : Core Salt Message S2769.PairedVerify.Item} (j : J w pm raw T st c) (r : MRVal) (m : Message) (y : BitVec 256) (hy : dK w raw y = T (unpack r, m)) :
    (ehqLookup T (unpack r) m (etouch (decPrm (dK w raw)) m (r0Of pm) T c)).1 = T (unpack r, m) ∧
      J w pm raw T { st with msgs := (r, m, y) :: st.msgs } (ehqLookup T (unpack r) m (etouch (decPrm (dK w raw)) m (r0Of pm) T c)).2 := by
  obtain ⟨t1, t2, t3, t4⟩ := etouch_props (decPrm (dK w raw)) m (r0Of pm) T c j.tinv
  obtain ⟨q1, q2, q3, q4, q5⟩ := ehqLookup_props t1 (unpack r) m t2
  have G := t3.trans q3
  refine ⟨q1, q2, fun r' m' y' h hr' => ?_, fun m' x h => j.signed m' x (t4 m' x (q4 m' x h)), fun x hx => G.sd _ (j.sigs x hx)⟩
  rcases List.mem_cons.1 h with h | h
  · cases h; exact ⟨hy, q5⟩
  · obtain ⟨a, b⟩ := j.msgs r' m' y' h hr'
    exact ⟨a, fun g hg => (b g hg).imp (G.seen _) (G.signed _ _)⟩

/-- One signature: both signers stop at the same salt and digest. -/

theorem J.sign {g h : Hash} {fib : FibTab}
    (hf : fib ∈ support (SF (dK w raw))) (ht : T ∈ support (ST (dK w raw)))
    {st : DetSt} {c : Core Salt Message S2769.PairedVerify.Item}
    (j : J w pm raw T st c) (m : Message) :
    signDone w raw st m ((esignLookup T m (etouch (decPrm (dK w raw)) m (r0Of pm) T c)).1.map fun y => (pack y.1, y.2)) =
        signV w pm raw (mix g (mergeH h fib T)) st m ∧
      J w pm raw T (signV w pm raw (mix g (mergeH h fib T)) st m).2
        (esignLookup T m (etouch (decPrm (dK w raw)) m (r0Of pm) T c)).2 := by
  obtain ⟨t1, t2, t3, t4⟩ := etouch_props (decPrm (dK w raw)) m (r0Of pm) T c j.tinv
  set c1 := etouch (decPrm (dK w raw)) m (r0Of pm) T c
  obtain ⟨q1, q2, q3, q4, q5⟩ := esignLookup_props t1 m t2
  have G := t3.trans q3
  have hh := t1.hon m t2
  rw [show (decPrm (dK w raw)).T = M_FTS from rfl] at hh
  have e2 : signDone w raw st m ((esignLookup T m c1).1.map fun y => (pack y.1, y.2)) =
      signV w pm raw (mix g (mergeH h fib T)) st m := by
    rw [q1, hh, decoded_first (dK w raw) pm m h hf ht, Option.map_map]
    unfold signV
    simp_rw [mix_wire]
    rfl
  refine ⟨e2, e2 ▸ ?_⟩
  cases ho : (esignLookup T m c1).1 with
  | none =>
    refine ⟨q2, fun r' m' y' h hr' => ?_, fun m' x h => ?_, fun x hx => G.sd _ (j.sigs x hx)⟩
    · obtain ⟨a, b⟩ := j.msgs r' m' y' h hr'
      exact ⟨a, fun g hg => (b g hg).imp (G.seen _) (G.signed _ _)⟩
    · rcases q4 m' x h with h | ⟨rfl, h⟩
      · exact j.signed m' x (t4 m' x h)
      · obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (ewalk_some_acc _ _ _ _ _ _ _ x (hh.symm.trans h))
        rw [q1, h, Option.bind_some, hg] at ho; cases ho
  | some y =>
    obtain ⟨x0, g0⟩ := y
    obtain ⟨a1, a2⟩ := q5 x0 g0 ho
    have hon : (c1.mst m).hon = some x0 := by
      rw [q1] at ho
      obtain ⟨x, hx, hy⟩ := Option.bind_eq_some_iff.1 ho
      obtain ⟨g, -, hy⟩ := Option.map_eq_some_iff.1 hy
      rw [hx, (Prod.mk.inj hy).1]
    change J w pm raw T (st.addSig (m, pack x0, g0)) _
    refine ⟨q2, fun r' m' y' h hr' => ?_, fun m' x h => ?_, fun x hx => ?_⟩
    · rw [(addSig_rest _ _).1] at h
      obtain ⟨a, b⟩ := j.msgs r' m' y' h hr'
      exact ⟨a, fun g hg => (b g hg).imp (G.seen _) (G.signed _ _)⟩
    · rcases q4 m' x h with h | ⟨rfl, h⟩
      · obtain ⟨g, hg⟩ := j.signed m' x (t4 m' x h)
        exact ⟨g, (addSig_mem _ _ _).2 (.inr hg)⟩
      · rw [hon] at h; obtain rfl := Option.some.inj h
        exact ⟨g0, (addSig_mem _ _ _).2 (.inl rfl)⟩
    · rcases (addSig_mem _ _ _).1 hx with rfl | hx
      · exact a2
      · exact G.sd _ (j.sigs x hx)


end

theorem real_link (w : Plant) (pm : MsgTab) (raw : CtrTab) {fib : FibTab}
    (hf : fib ∈ support (SF (dK w raw))) (g h : Hash) {T : DigTab}
    (hT : T ∈ support (ST (dK w raw))) (Gd : Salt × Message → S2769.PairedVerify.Item) :
    Link openAns w raw ⟨fib,h⟩ (decPrm (dK w raw)) ⟨r0Of pm,T,Gd⟩ g (mix g (mergeH h fib T))
      (signV w pm raw (mix g (mergeH h fib T))) (J w pm raw T) := by
  refine ⟨fun _ _ => ⟨_,rfl⟩, J.empty, fun j => j.win, fun j => j.sd,
    fun q hq => by simp [mix,hq], ?_, by intro st c j q r m hq; exact openAns_hMsg hq, ?_, ?_,
    fun j m => J.sign hf hT j m⟩
  · intro st c j xs
    exact ⟨j.tinv,j.msgs,j.signed,j.sigs⟩
  · intro st c j q r m hq hr
    have hn : hMsgFrameM q = none := by
      obtain rfl := SaltCore.wireHMsg_of_hMsgFrameM hq
      simp [hMsgFrameM,S2795.Red.hMsgFrame_wireHMsg,narrow,S2769.widen_toNat,hr]
    refine ⟨by simp [mix,hq,mergeH_other _ _ _ hn],j.tinv,?_,j.signed,j.sigs⟩
    intro x n y hy hx
    rcases List.mem_cons.1 hy with hy | hy
    · cases hy; exact (hr hx).elim
    · exact j.msgs _ _ _ hy hx
  · intro st c j q r m hq hr
    have eq : mix g (mergeH h fib T) q = fib ((unpack r,m),T (unpack r,m)) := by
      have hw : q = wireHMsg (widen (unpack r)) m := by
        rw [← pack_widen,pack_unpack hr]; exact SaltCore.wireHMsg_of_hMsgFrameM hq
      rw [hw,mix_wire,mergeH_hMsg]
    obtain ⟨a,b⟩ := j.hash r m (mix g (mergeH h fib T) q) (by rw [eq]; exact dec_fib _ hf hT _ _)
    exact ⟨eq.trans (congrArg (fun o => fib ((unpack r,m),o)) a.symm),b⟩


end ShrincsGolfCandidate.S54

/-! The detached stride experiment projects to the three terms of the window bound. -/
namespace ShrincsGolfCandidate.S54

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899
open Bgs4.Ext2899.R97 (Adv Core St MState HqPre SgPre emptyCore initSt sampleList popOr signLookup earlyUpd freshUpd advSeen isHonestSig)
open S2795.Eager (IsHon walkCore ehqFresh ehqLookup esignLookup Rel Mono ehqLookup_eq_fresh freshCore ehqFresh_upd const_bind IsSignedAt Grow)
open scoped ENNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

open R97 (ev_const ev_swap ev_congr_S sampleList_pop_law sampleList_length_of_mem ev_const_mul
  ind ind_le_one ind_of ind_of_not probEvent_eq_ev_ind inv_init Ycov)
local notation "covL" => J3.rowCovered
local notation "cE" => S2769.Red.PkE.circuitCharge
open J3 (AdvY toAdv Fresh Inside HasTag tagFlag NewTag EarlyException hidden_observed)
open SpikeJ (play ev_play_node ev_play_stop)
open S2795.Cost (detBadH)
open S2769 S2769.Scheme S2769.Red
open S2795.Security.Proj (Tape coinOf)
open J3 (FSpec checkFlag record_hMsg Recorded points Agrees agrees_record callT)
open J8 (priceR1 guessSumR1)
open J8.Shared (Opening checkMemo checkMemo_none checkMemo_some signDone_checks billed)
open S2795.Budgets (extend tableDraw tableSampler)
open S2769.Red.PkJ (dK firstV decKey decKey_iff addSig_mem addSig_rest cb cb_coin cb_hash cb_sign prog openAns_hMsg)
open S2795.Wire (wireHMsg)
open S2795.Transfer
open S2795.Red (simulateQ_fixed_congr)
open S2795.Security.Proj (TS TS_absorb coinOf_update coinLaw fixed_hash HashAbsorbs absorbs_unique absorbs_tableDraw swap2)
open S2795.Security (ofQ)
open PkJ (failsOf mem_alive failLaw_raw)
open J4 (halfBadCharge)
noncomputable section

local notation "L" => ShrincsGolf.LIFETIME

structure Env where
  fails : Set (Fin 4 × Nat)
  car : ℕ → ℕ
  W : S2769.Red.CWords
  car_lt : ∀ lf, car lf < S2769.WIRE_T
  live : ∀ p, p ∈ PkJ.rowAlive fails ↔ S2769.Red.AliveAt W p

def Env.P (e : Env) := decPrm (S2769.Red.PkJ.decKey e.car e.W)

theorem Env.key (e : Env) : IsKey (PkJ.rowAlive e.fails) e.P :=
  isKey_decKey e.car_lt e.live

abbrev Observer := Adv Salt Message S2769.PairedVerify.Item

def earlyMean (Q cap : ℕ) (e : Env) (A : Observer) : ℝ≥0∞ :=
  expectedValue (sampleList e.P.dist ShrincsGolf.LIFETIME) fun b =>
    expectedValue (sampleList e.P.dist cap) fun er =>
      Pr[fun s => J3.EarlyException covL b er s.core | run e.P A Q ShrincsGolf.LIFETIME (initSt b er)]

/-- The auxiliary table is independent of the key and both digest tapes.
The observer may depend on both the key and this table. -/
def projectedCost {α τ : Type} (σ : ProbComp α) (key : α → Env) (tables : ProbComp τ)
    (A : α → τ → Observer) (Q cap : ℕ) : ℝ≥0∞ :=
  (expectedValue σ fun e => J4.tapeMean Q cap (coverageParams (key e).P)) +
  (expectedValue σ fun e => expectedValue tables fun t => earlyMean Q cap (key e) (A e t)) +
  ((expectedValue σ fun e => (Q : ℝ≥0∞) * rowHalfCost (coverageParams (key e).P)) + ofQ (1/2^366))

open S2795.Red (BIAS)

def realCost (x : ℝ≥0∞) : ℝ≥0∞ := BIAS * (x + ofQ (33/10/2^130)) + ofQ (1/2^128)

theorem realCost_mono : Monotone realCost :=
  fun _ _ h => add_le_add (mul_le_mul' le_rfl (add_le_add h le_rfl)) le_rfl

structure Context where
  w : Plant
  raw : CtrTab
  fib : Fibers
  tp : Tape

def Context.key (e : Context) : Env where
  fails := failsOf (wordsOf e.w.vals e.w.sr e.raw)
  car := l3CarryOf e.w.vals e.w.sr
  W := wordsOf e.w.vals e.w.sr e.raw
  car_lt := fun _ => Nat.mod_lt _ (by decide)
  live := fun _ => mem_alive

abbrev Context.P (e : Context) := e.key.P
def Context.tabs (e : Context) := SR (dK e.w e.raw)
def Context.oracle (e : Context) (g : Hash) (z : DigestTable) :=
  mix g (mergeH e.fib.spare e.fib.dig z.T)
def Context.sign (e : Context) (g : Hash) (z : DigestTable) : J4.Signer :=
  fun st m => signDone e.w e.raw st m
    ((firstV (fun i => dK e.w e.raw (e.oracle g z (wireHMsg (widen (lineG (z.r0 m) i)) m))) M_FTS 0).map
      fun y => (pack (lineG (z.r0 m) y.1), y.2))

def Context.finish (e : Context) (ans : Opening) (adv : Adversary Sizes69) (Q : ℕ)
    (g : Hash) (z : DigestTable) :=
  J4.runFixed ans e.w e.raw (e.oracle g z) (e.sign g z) e.tp (withVerify adv e.w.pk)
    0 Q L ⟨[],[],[]⟩

def contexts (adv : Adversary Sizes69) (D : Finset Query) : ProbComp Context := do
  let w ← $ᵗ Plant
  let raw ← $ᵗ CtrTab
  let fib ← SF (dK w raw)
  let tp ← TS (cb (prog adv w))
  let spare ← tableDraw D
  return ⟨w, raw, ⟨fib, extend D ∅ spare⟩, tp⟩

theorem failures (adv : Adversary Sizes69) (D : Finset Query) :
    PkJ.RowFailLaw (contexts adv D) (Env.fails ∘ Context.key) := by
  have hh := PkJ.FailLaw.next (τ := fun x : Plant × CtrTab =>
      SF (dK x.1 x.2) >>= fun fib => TS (cb (prog adv x.1)) >>= fun tp =>
        tableDraw D >>= fun spare => pure (⟨x.1,x.2,⟨fib,extend D ∅ spare⟩,tp⟩ : Context))
    (fails := Env.fails ∘ Context.key) failLaw_raw fun x e he => by
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at he
      obtain ⟨fib, -, tp, -, spare, -, rfl⟩ := he
      rfl
  simp only [bind_assoc, pure_bind] at hh
  exact hh

theorem projection_law (adv : Adversary Sizes69) (Q : Nat) (D : Finset Query)
    (hD : ∀ w pm raw, footprint (strideGame w pm raw Q adv) ⊆ D)
    (F : Plant × CtrTab × DetSt → ℝ≥0∞) :
    expectedValue (detExp Q adv) F =
      expectedValue (contexts adv D) fun e => expectedValue (tableDraw D) fun t =>
        expectedValue e.tabs fun z => F (e.w,e.raw,e.finish openAns adv Q (extend D ∅ t) z) := by
  unfold detExp S2769.Red.detExp contexts
  simp only [expectedValue_bind, expectedValue_pure]
  congr 1
  funext w
  rw [ev_swap]
  congr 1
  funext raw
  simp only [fun pm => det_law w pm raw Q adv D (hD w pm raw), Context.tabs, SR,
    expectedValue_bind, expectedValue_pure]
  have finish : ∀ fib tp spare g pm T Gd,
      (Context.mk w raw ⟨fib,spare⟩ tp).finish openAns adv Q g ⟨r0Of pm,T,Gd⟩ =
        runV w pm raw (mix g (mergeH spare fib T)) tp (prog adv w) 0 Q L ⟨[],[],[]⟩ :=
    fun _ _ _ _ _ _ _ => rfl
  simp only [finish, ev_const]
  simp only [ev_swap (ST (dK w raw)) (TS _), ev_swap (tableDraw D) (SF (dK w raw)),
    ev_swap ($ᵗ MsgTab) (SF (dK w raw)), ev_swap (tableDraw D) (TS _),
    ev_swap ($ᵗ MsgTab) (TS _), ev_swap ($ᵗ MsgTab) (tableDraw D)]
  congr 1; funext fib; congr 1; funext tp
  rw [ev_swap (tableDraw D) (tableDraw D)]

def accounted (x : Plant × CtrTab × DetSt) :=
  ind (billed x.1 x.2.1 x.2.2.checks ∨ CanonicalWin x.1 x.2.1 x.2.2) +
    guessSumR1 x.1 x.2.2.checks + (x.2.2.checks.map fun ch => halfBadCharge ch.1).sum

def priced (ans : Opening) (adv : Adversary Sizes69) (e : Context) :=
  pricedPlayerR1 ans billed adv e.w e.raw e.fib e.tp

def cost (Q : ℕ) (p : CCore × Bool × ℝ≥0∞) := markedCost p + Q * (cE * surcharge p.1.sd)

theorem projected {ans : Opening} (adv : Adversary Sizes69) (Q : ℕ) (e : Context)
    (g : Hash) (z : DigestTable) {R}
    (link : Link ans e.w e.raw e.fib e.P z g (e.oracle g z) (e.sign g z) R) :
    accounted (e.w,e.raw,e.finish ans adv Q g z) ≤
      cost Q (erunY e.P z.r0 z.T g (priced ans adv e) Q L emptyCore) := by
  let st := e.finish ans adv Q g z
  let p := erunY e.P z.r0 z.T g (priced ans adv e) Q L emptyCore
  obtain ⟨hb,hprice,hr⟩ := checks_priced_R1 link e.tp (billed e.w e.raw)
    (withVerify adv e.w.pk) 0 Q L ⟨[],[],[]⟩ emptyCore (fun _ h => nomatch h) link.init
  have hp : guessSumR1 e.w st.checks = p.2.2 := by
    simp only [guessSumR1,zero_add] at hprice; exact hprice
  change ind (billed e.w e.raw st.checks ∨ CanonicalWin e.w e.raw st) + guessSumR1 e.w st.checks +
      (st.checks.map fun ch => halfBadCharge ch.1).sum ≤
    ind (p.2.1 = true ∨ detBadH covL p.1) + p.2.2 + Q * (cE * surcharge p.1.sd)
  refine add_le_add (add_le_add ?_ hp.le) ?_
  · by_cases h : billed e.w e.raw st.checks ∨ CanonicalWin e.w e.raw st
    · have h' : p.2.1 = true ∨ detBadH covL p.1 :=
        h.imp (fun x => (hb x).resolve_left (J8.Shared.billed_nil _ _)) (link.win hr)
      rw [ind_of h']; exact ind_le_one _
    · rw [ind_of_not h]; exact bot_le
  have kept : J4.Kept (0 + Q) st := J4.Kept.run ans e.w e.raw _ _ link.done e.tp
    (withVerify adv e.w.pk) 0 0 Q L _ ⟨le_rfl,fun _ h => nomatch h⟩
  have bound : ∀ ch ∈ st.checks, halfBadCharge ch.1 ≤ cE * surcharge p.1.sd := by
    intro ch hc
    exact (J4.halfBadCharge_le_surcharge ch.1).trans (mul_le_mul' le_rfl
      (J4.surcharge_mono fun d hd => link.signed hr d (kept.2 ch hc d hd)))
  refine (List.sum_le_card_nsmul _ (cE * surcharge p.1.sd) ?_).trans ?_
  swap
  · rw [List.length_map,nsmul_eq_mul]
    exact mul_le_mul' (Nat.cast_le.mpr (by simpa using kept.1)) le_rfl
  · intro x hx
    obtain ⟨ch,hc,rfl⟩ := List.mem_map.mp hx
    exact bound ch hc

theorem cost_mean (ans : Opening) (adv : Adversary Sizes69) (Q : ℕ)
    (hQ : Q ≤ 2^127) (e : Context) (g : Hash) :
    expectedValue (detGameY e.P g (priced ans adv e) Q L) (cost Q) ≤
      expectedValue (detGameY e.P g (priced ans adv e) Q L) markedCost +
        (Q * rowHalfCost (coverageParams e.P) + ofQ (1 / 2^366)) := by
  unfold cost; rw [expectedValue_add,ev_const_mul,ev_const_mul]
  refine add_le_add le_rfl ?_
  have h := surcharge_total e.key.key (J3.toAdv g (priced ans adv e)) hQ
  unfold detGame at h
  rw [← runY_fst e.P g (priced ans adv e) Q L] at h
  simpa only [detGameY,expectedValue_bind,expectedValue_pure] using h


theorem projected_mean {adv : Adversary Sizes69} {Q : ℕ} (hQ : Q ≤ 2^127)
    {D : Finset Query} (hD : ∀ w pm raw, footprint (strideGame w pm raw Q adv) ⊆ D) :
    expectedValue (detExp Q adv) accounted ≤
      expectedValue (contexts adv D) (fun e => expectedValue (tableDraw D) fun t =>
        expectedValue (detGameY e.P (extend D ∅ t) (priced openAns adv e) Q L) markedCost) +
      (expectedValue (contexts adv D) (fun e => Q * rowHalfCost (coverageParams e.P)) + ofQ (1 / 2^366)) := by
  rw [projection_law adv Q D hD,← ev_const (contexts adv D) (ofQ (1 / 2^366)),← expectedValue_add,← expectedValue_add]
  refine expectedValue_mono_of_support fun e he => ?_
  rw [← ev_const (tableDraw D) ((Q : ℝ≥0∞) * rowHalfCost (coverageParams e.P) + ofQ (1 / 2^366)),← expectedValue_add]
  refine expectedValue_mono _ fun t => ?_
  refine le_trans ?_ (cost_mean openAns adv Q hQ e (extend D ∅ t))
  have ha : Absorbs e.P e.tabs := absorbs_SR (dK e.w e.raw)
  rw [game_law_Y e.P ha _ _ _ _ _ (by intros; rfl)]
  refine expectedValue_mono_of_support fun z hz => ?_
  simp only [contexts,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at he
  obtain ⟨w, -, raw, -, fib, hf, tp, -, spare, -, rfl⟩ := he
  simp only [Context.tabs,SR,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
  obtain ⟨pm, -, T, hT, Gd, -, rfl⟩ := hz
  exact projected adv Q _ _ _ (real_link w pm raw hf (extend D ∅ t) (extend D ∅ spare) hT Gd)

def observe (adv : Adversary Sizes69) (D : Finset Query) (e : Context) (t : D → BitVec 256) : Observer :=
  toAdv (extend D ∅ t) (priced openAns adv e)

/-- One key distribution and one observer family suffice simultaneously for all caps. -/
theorem projects (adv : Adversary Sizes69) (Q : ℕ) (hQ : Q ≤ 2^127) :
    ∃ D : Finset Query, ∀ cap : ℕ, expectedValue (detExp Q adv) accounted ≤
      projectedCost (contexts adv D) Context.key (tableDraw D) (observe adv D) Q cap := by
  classical
  have := finite_ctrTab
  have : Finite (BitVec 256) := S2795.Red.finite_bitVec256
  have : Finite Message := S2795.Red.finite_bitVec256
  have : Finite PublicKey := inferInstanceAs (Finite (BitVec 128))
  obtain ⟨d,hd⟩ := S2795.Security.Proj.exists_union fun x : Plant × MsgTab × CtrTab =>
    footprint (strideGame x.1 x.2.1 x.2.2 Q adv)
  obtain ⟨u,hu⟩ := S2795.Security.Proj.exists_union fun pk : PublicKey => points (withVerify adv pk)
  let D := d ∪ u
  refine ⟨D,fun cap => (projected_mean hQ (D := D) (fun w pm raw =>
    (hd (w,pm,raw)).trans Finset.subset_union_left)).trans (add_le_add ?_ le_rfl)⟩
  rw [← expectedValue_add]
  refine expectedValue_mono _ fun e => ?_
  have valid : Fresh ∅ (priced openAns adv e) ∧ Inside D (priced openAns adv e) :=
    playerY_valid openAns e.w e.raw e.fib e.tp _ _ _ 0 _ ∅ D (by simp [Recorded])
      ((hu _).trans Finset.subset_union_right)
  have skip : ∀ s : CState, otherStep e.P s = pure s := by
    intro s
    simp only [otherStep, Context.P, Env.P, decPrm, pure_bind, Bool.or_false]
  exact table_mean openAns adv e.w e.raw e.fib e.tp e.P e.key.key skip D Q cap valid.1 valid.2

end

end ShrincsGolfCandidate.S54

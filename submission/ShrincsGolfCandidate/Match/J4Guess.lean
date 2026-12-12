import ShrincsGolfCandidate.Match.J3Outputs
import ShrincsGolfCandidate.Match.RedPkJRun
import ShrincsGolfCandidate.Match.RedPkJBill

/-!
# Task J4, Item 2: Bounding R3 (guess or repeat) in the posterior space (`J4Guess.lean`)

Splits `query_price` into its exact `Guess`, `Output`, and doubled-leaf repeat (`repCost`)
pieces without double counting:
- `baseGuess w q` (Seen-invariant, at most `nS = 1 / 2^128`) bounds the guess probability
  outside `HalfBad`, including doubled-leaf second calls (`leafFrame`, at most `1 / 2^256`).
- `basePrice w q := baseGuess w q + repCost q` (Seen-invariant, at most
  `repFloor := fr 1 (2^256) + mRep ≤ cE`) pays `repCost q` inside the price and satisfies
  `basePrice w q + outBound w q ≤ cE` and
  `Pr[Guess | rem] + repCost q ≤ basePrice w0 q + halfBadCharge sd`.
- `guessProb_le_nS` proves that `Guess` alone costs at most `nS = 1 / 2^128` per query
  with zero surcharge, and `guessProb_add_repCost_le_repFloor` proves `Guess + repCost ≤ repFloor`
  with zero surcharge.
- `guessOrRepeat_le_pot` + `guess_run_le` mirror `RedPkJRun.run_le` in the posterior `rem`
  space, preserving `repPot` via `Inv.nodup` (memoization/freshness) and `PkE.one_le_repPot`.
- Gives both the uniform bound `guessOrRepeat_le_Q` (`≤ Q / 2^256 + Q * mRep`) for closing
  `J3.real_output_bill`, the split check bound `guessOrRepeat_le_checks_split`, and the sharp
  `basePrice` + `HalfBad` split `guessOrRepeat_le_split` used in the zero-double-counting
  survival bill.
-/

namespace ShrincsGolfCandidate.J4

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769.SaltCore S2769 S2769.Scheme S2769.Red S2769.Fold
open S2769.Security (cE HalfBad)
open S2795.Red (prfMsgFrame decodeBy_spec probEvent_uniform_skSeed_le probEvent_uniform_skPrf_le)
open Bgs4.Security.WaveD.Kernel (fr fr_add fr_le_fr)
open PkG (signed_seen l3CarryOf_seen alive_seen)
open PkJ (swOf mem_rem reveal skipOk_signed consistent_signed signedWords_nil addSig_mem addSig_checks)
open PkJ.RunBill (ev_fix ev_avg ev_same sh sh_pure sh_bind sh_hash sh_coin Inv find_inv find_congr hid seen_of_hid)
open scoped ENNReal

/-! ### Answer-independence of `Guess` and repeat-cost helpers -/

theorem guess_indep_ans (w : Plant) (sd : List GoodDigest) (sw : Words) (q : Query) (y y' : BitVec 256) :
    J3.Guess w (sd, sw, q, y) ↔ J3.Guess w (sd, sw, q, y') := Iff.rfl

theorem leafFrame_of_root {q : Query} (h : (rootFrame q).isSome) : leafFrame q = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ hp => by rw [(PkACD.leafFrame_apart hp).2.2.1] at h; cases h

theorem leafFrame_of_prf {q : Query} (h : (prfAny q).isSome) : leafFrame q = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ hp => by rw [(PkACD.leafFrame_apart hp).2.2.2.2.1] at h; cases h

theorem leafFrame_of_prfMsg {q : Query} (h : (prfMsgFrame q).isSome) : leafFrame q = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ hp => by rw [(PkACD.leafFrame_apart hp).2.2.2.2.2] at h; cases h

theorem leafFrame_of_wots {q : Query} (h : (wotsFrame q).isSome) : leafFrame q = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ hp => by rw [(PkACD.leafFrame_apart hp).2.2.2.1] at h; cases h

theorem repCost_le_mRep (q : Query) : repCost q ≤ mRep := by
  unfold repCost
  cases frame q with
  | some p =>
    rcases p with ⟨s, _⟩
    cases s with
    | htLeaf l _ _ => dsimp only [siteRep]; split_ifs; exacts [le_rfl, bot_le]
    | _ => exact bot_le
  | none =>
    cases leafFrame q with
    | some _ => exact le_rfl
    | none => exact bot_le

/-! ### Numeric inequalities for the guess and output split -/

theorem nS_eq_div : PkE.nS = (1 : ℝ≥0∞) / 2 ^ 128 := by
  unfold PkE.nS fr; simp only [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]

theorem nS_ne_top : PkE.nS ≠ ⊤ := by
  rw [nS_eq_div]; exact ENNReal.div_ne_top ENNReal.one_ne_top (by positivity)

theorem nC_le_nS : PkE.nC ≤ PkE.nS := by
  unfold PkE.nC PkE.nS
  rw [fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

theorem nC_ne_top : PkE.nC ≠ ⊤ := ne_top_of_le_ne_top nS_ne_top nC_le_nS

theorem nP_le_nS : PkE.nP ≤ PkE.nS := by
  unfold PkE.nP PkE.nS
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

theorem nC_sq_le_nS : PkE.nC * PkE.nC ≤ PkE.nS :=
  PkE.nC_sq.trans (fr_le_fr (by norm_num) (by norm_num) (by norm_num))

theorem dead_mG_le_nS : (2 : ℝ≥0∞) ^ 60 * mG ≤ PkE.nS := by
  have hmG : mG = fr ((TIMES * (2 ^ 72 * (2 ^ 64 / HI_A + 1))) * (TIMES * (2 ^ 72 * (2 ^ 64 / HI_A + 1)))) (2 ^ 256 * 2 ^ 256) := by
    unfold mG
    rw [PkF.times_mM]; unfold fr
    rw [← ENNReal.mul_div_mul_comm (.inl (by positivity)) (.inl (by finiteness))]
    simp only [Nat.cast_mul]
  rw [hmG]
  have hmul : (2 : ℝ≥0∞) ^ 60 *
      fr ((TIMES * (2 ^ 72 * (2 ^ 64 / HI_A + 1))) * (TIMES * (2 ^ 72 * (2 ^ 64 / HI_A + 1)))) (2 ^ 256 * 2 ^ 256) =
      fr (2 ^ 60 * ((TIMES * (2 ^ 72 * (2 ^ 64 / HI_A + 1))) * (TIMES * (2 ^ 72 * (2 ^ 64 / HI_A + 1))))) (2 ^ 256 * 2 ^ 256) := by
    unfold fr
    rw [← mul_div_assoc]
    congr 1
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hmul]; unfold PkE.nS
  exact fr_le_fr (by positivity) (by positivity) (by decide +kernel)

theorem two_mG_le_dead : (2 : ℝ≥0∞) * mG ≤ (2 : ℝ≥0∞) ^ 60 * mG :=
  mul_le_mul' (by norm_num) le_rfl

theorem two_mG_le_nS : (2 : ℝ≥0∞) * mG ≤ PkE.nS :=
  two_mG_le_dead.trans dead_mG_le_nS

theorem nS_le_cE : PkE.nS ≤ cE := PkF.root_room

theorem cE_ne_top : cE ≠ ⊤ := by
  unfold cE S2769.Security.ofQ; exact ENNReal.ofReal_ne_top

theorem fr256_eq_div : fr 1 (2 ^ 256) = (1 : ℝ≥0∞) / 2 ^ 256 := by
  unfold fr; simp only [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]

theorem fr256_le_nS : fr 1 (2 ^ 256) ≤ PkE.nS :=
  fr_le_fr (by norm_num) (by norm_num) (by norm_num)

theorem fr256_ne_top : fr 1 (2 ^ 256) ≠ ⊤ :=
  ne_top_of_le_ne_top nS_ne_top fr256_le_nS

theorem nC_sq_le_fr256 : PkE.nC * PkE.nC ≤ fr 1 (2 ^ 256) := by
  have hmul : PkE.nS * PkE.nS = fr 1 (2 ^ 256) := by
    unfold PkE.nS fr
    rw [← ENNReal.mul_div_mul_comm (.inl (by positivity)) (.inl (by finiteness))]
    norm_num
  exact (mul_le_mul' nC_le_nS nC_le_nS).trans hmul.le

theorem nS_le_mRep : PkE.nS ≤ mRep := by
  unfold PkE.nS mRep nRep
  refine (fr_le_fr (by norm_num) (by norm_num) (by norm_num) : fr 1 (2 ^ 128) ≤ fr 1 MERKLE_RADIX).trans ?_
  exact le_self_add.trans le_self_add

/-- Combined linear floor per query when doubled leaves are active: `1 / 2^256 + mRep ≤ cE`. -/
noncomputable def repFloor : ℝ≥0∞ := fr 1 (2 ^ 256) + mRep

theorem repFloor_le_cE : repFloor ≤ cE := PkE.rep_room2

theorem mRep_le_cE : mRep ≤ cE := le_add_self.trans PkE.rep_room2

theorem mRep_ne_top : mRep ≠ ⊤ := ne_top_of_le_ne_top cE_ne_top mRep_le_cE

theorem repFloor_ne_top : repFloor ≠ ⊤ := ne_top_of_le_ne_top cE_ne_top repFloor_le_cE

theorem repCost_ne_top (q : Query) : repCost q ≠ ⊤ :=
  ne_top_of_le_ne_top mRep_ne_top (repCost_le_mRep q)

theorem nS_le_repFloor : PkE.nS ≤ repFloor := nS_le_mRep.trans le_add_self

theorem nC_le_cE_half : PkE.nC ≤ cE / 2 := by
  have e : cE / 2 = fr (2 ^ 59 + 135) (135 * 2 ^ 180) := by
    rw [PkE.cE_eq]; unfold fr
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
      ← ENNReal.mul_inv (.inr (by norm_num)) (.inr (by norm_num))]
    congr 2; norm_num
  rw [e]; unfold PkE.nC
  rw [fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

/-! ### Exact guess / output split per query -/

/-- `HalfBad` guess surcharge on a single check (at most `cE / 2 * ind (HalfBad sd)`). -/
noncomputable def halfBadCharge (sd : List GoodDigest) : ℝ≥0∞ := by
  classical exact if HalfBad sd then PkE.nC else 0

theorem halfBadCharge_ne_top (sd : List GoodDigest) : halfBadCharge sd ≠ ⊤ := by
  classical
  unfold halfBadCharge
  split_ifs; exacts [nC_ne_top, ENNReal.zero_ne_top]

theorem halfBadCharge_le_surcharge (sd : List GoodDigest) : halfBadCharge sd ≤ cE * surcharge sd := by
  classical
  unfold halfBadCharge surcharge
  by_cases h : HalfBad sd
  · rw [if_pos h, if_pos h, mul_add, mul_one_div]
    exact nC_le_cE_half.trans le_self_add
  · rw [if_neg h]; exact bot_le

/-- Combined guess + repeat per-query charge (outside `HalfBad`), invariant under `Seen`.
Pays `repCost q` inside the price so `Pr[Guess | rem] + repCost q ≤ basePrice w0 q + halfBadCharge sd`
and `basePrice w q + outBound w q ≤ cE` with zero double counting. -/
noncomputable def basePrice (w : Plant) (q : Query) : ℝ≥0∞ :=
  baseGuess w q + repCost q

/-- Matching output-only per-query mass bound, so `baseGuess w q + outBound w q ≤ cE`. -/
noncomputable def outBound (w : Plant) (q : Query) : ℝ≥0∞ :=
  match frame q with
  | some (s, _) => PkE.siteOut s
  | none => match nodeFrame q with
    | some c => if c.t.up.isSome ∧ ¬ (pairA (w.sr c.t) c.t).isSome then 0 else mM
    | none => match rootFrame q with
      | some _ => PkE.nS
      | none => match prfAny q, prfMsgFrame q with
        | none, none => match wotsFrame q with
          | some (f, _, _, _) => if ¬ (pairA (w.sr f.sub) f.sub).isSome then 0 else mW
          | none => 0
        | _, _ => 0

theorem baseGuess_seen {sd : List GoodDigest} {sw : Words} {w0 w : Plant} (h : Seen sd sw w0 w) (q : Query) :
    baseGuess w q = baseGuess w0 q := by
  unfold baseGuess
  cases frame q with
  | some _ => rfl
  | none =>
    cases nodeFrame q with
    | some c =>
      dsimp only
      have hfix := PkF.fix_seen (t := c.t) h
      by_cases hu : c.t.up.isSome
      · simp only [hu, true_and, hfix hu]
      · simp [hu]
    | none =>
      cases rootFrame q with
      | some _ => rfl
      | none =>
        cases prfAny q with
        | some _ => rfl
        | none =>
          cases prfMsgFrame q with
          | some _ => rfl
          | none =>
            cases wotsFrame q with
            | some p => dsimp only; rw [h.al p.1]
            | none => rfl

theorem basePrice_seen {sd : List GoodDigest} {sw : Words} {w0 w : Plant} (h : Seen sd sw w0 w) (q : Query) :
    basePrice w q = basePrice w0 q := by
  unfold basePrice; rw [baseGuess_seen h q]

theorem baseGuess_le_nS (w : Plant) (q : Query) : baseGuess w q ≤ PkE.nS := by
  unfold baseGuess
  cases frame q with
  | some p =>
    rcases p with ⟨s, xs⟩
    cases s with
    | bgsGuard _ _ _ st => dsimp only; split_ifs; exacts [le_rfl, nC_le_nS]
    | bgsMerge | bgsEdge | bgsNode => exact nC_le_nS
    | htF _ _ _ _ st => dsimp only; split_ifs; exacts [nP_le_nS, nC_le_nS]
    | htLeaf => exact nC_sq_le_nS
  | none =>
    cases nodeFrame q with
    | some c => dsimp only; split_ifs; exacts [dead_mG_le_nS, two_mG_le_nS]
    | none =>
      cases rootFrame q with
      | some _ => exact bot_le
      | none =>
        cases prfAny q with
        | some _ => exact le_rfl
        | none =>
          cases prfMsgFrame q with
          | some _ => exact le_rfl
          | none =>
            cases wotsFrame q with
            | some p =>
              rcases p with ⟨f, n, a, b⟩
              dsimp only; split_ifs; exacts [two_mG_le_nS, dead_mG_le_nS]
            | none =>
              cases leafFrame q with
              | some _ => exact fr256_le_nS
              | none => exact bot_le

theorem baseGuess_ne_top (w : Plant) (q : Query) : baseGuess w q ≠ ⊤ :=
  ne_top_of_le_ne_top nS_ne_top (baseGuess_le_nS w q)

theorem basePrice_le_repFloor (w : Plant) (q : Query) : basePrice w q ≤ repFloor := by
  unfold basePrice baseGuess repCost repFloor
  cases hf : frame q with
  | some p =>
    rcases p with ⟨s, xs⟩
    cases s with
    | bgsGuard _ _ _ st =>
      dsimp only [siteRep]; rw [add_zero]
      split_ifs; exacts [nS_le_repFloor, nC_le_nS.trans nS_le_repFloor]
    | bgsMerge | bgsEdge | bgsNode =>
      dsimp only [siteRep]; rw [add_zero]; exact nC_le_nS.trans nS_le_repFloor
    | htF _ _ _ _ st =>
      dsimp only [siteRep]; rw [add_zero]
      split_ifs; exacts [nP_le_nS.trans nS_le_repFloor, nC_le_nS.trans nS_le_repFloor]
    | htLeaf l _ _ =>
      dsimp only [siteRep]
      split_ifs
      · exact add_le_add nC_sq_le_fr256 le_rfl
      · rw [add_zero]; exact nC_sq_le_nS.trans nS_le_repFloor
  | none =>
    cases hn : nodeFrame q with
    | some c =>
      have hl : leafFrame q = none := PkACD.leafFrame_of_node (by rw [hn]; rfl)
      dsimp only; rw [hl, add_zero]
      split_ifs; exacts [dead_mG_le_nS.trans nS_le_repFloor, two_mG_le_nS.trans nS_le_repFloor]
    | none =>
      cases hr : rootFrame q with
      | some _ =>
        have hl : leafFrame q = none := leafFrame_of_root (by rw [hr]; rfl)
        dsimp only; rw [hl]; simp
      | none =>
        cases hp : prfAny q with
        | some _ =>
          have hl : leafFrame q = none := leafFrame_of_prf (by rw [hp]; rfl)
          dsimp only; rw [hl, add_zero]; exact nS_le_repFloor
        | none =>
          cases hm : prfMsgFrame q with
          | some _ =>
            have hl : leafFrame q = none := leafFrame_of_prfMsg (by rw [hm]; rfl)
            dsimp only; rw [hl, add_zero]; exact nS_le_repFloor
          | none =>
            cases hw : wotsFrame q with
            | some p =>
              have hl : leafFrame q = none := leafFrame_of_wots (by rw [hw]; rfl)
              rcases p with ⟨f, n, a, b⟩
              dsimp only; rw [hl, add_zero]
              split_ifs; exacts [two_mG_le_nS.trans nS_le_repFloor, dead_mG_le_nS.trans nS_le_repFloor]
            | none =>
              cases hl : leafFrame q with
              | some _ => exact le_rfl
              | none => simp

theorem basePrice_ne_top (w : Plant) (q : Query) : basePrice w q ≠ ⊤ :=
  ne_top_of_le_ne_top repFloor_ne_top (basePrice_le_repFloor w q)

theorem output_le_outBound (w : Plant) (raw : CtrTab) (q : Query) :
    Pr[J3.Output w raw q | ($ᵗ BitVec 256)] ≤ outBound w q := by
  classical
  unfold J3.Output outBound
  cases frame q with
  | some p => rcases p with ⟨s, xs⟩; exact PkE.mass_out s _
  | none =>
    cases nodeFrame q with
    | some c =>
      dsimp only
      by_cases hdead : c.t.up.isSome ∧ ¬ (pairA (w.sr c.t) c.t).isSome
      · rw [if_pos hdead]
        refine le_of_eq (probEvent_eq_zero_iff.2 fun y _ h => ?_)
        obtain ⟨x, hx, _⟩ := h
        obtain ⟨p, hp, -⟩ := Option.bind_eq_some_iff.1 hx
        exact hdead.2 (by rw [hp]; rfl)
      · rw [if_neg hdead]
        exact PkF.hit_le c w
    | none =>
      cases rootFrame q with
      | some _ => simp
      | none =>
        cases prfAny q with
        | some _ => simp
        | none =>
          cases prfMsgFrame q with
          | some _ => simp
          | none =>
            cases wotsFrame q with
            | none => simp
            | some p =>
              obtain ⟨f, n, a, b⟩ := p
              dsimp only
              by_cases hdead : ¬ (pairA (w.sr f.sub) f.sub).isSome
              · rw [if_pos hdead]
                refine le_of_eq (probEvent_eq_zero_iff.2 fun y _ h => ?_)
                obtain ⟨ds, hds, -⟩ := h
                apply hdead
                rw [pairA_some (sub_up f), ← wordU_isSome]
                unfold CWords.words wordsOf at hds
                rw [Option.map_map] at hds
                obtain ⟨_, hu, -⟩ := Option.map_eq_some_iff.1 hds
                rw [hu]; rfl
              · rw [if_neg hdead]
                cases hw : (wordsOf w.sr raw).words f with
                | none => simp
                | some ds =>
                  change Pr[fun y => ∃ ds', some ds = some ds' ∧ decodeHWotsTarget f.l.val (auth0CarryOf w.vals f) y = some ds' | ($ᵗ BitVec 256)] ≤ mW
                  simpa only [Option.some.injEq, exists_eq_left'] using
                    PkF.mass_mW f.l.isLt (auth0CarryOf w.vals f) ds

/-- Joint guess + repeat + output bound per query: `basePrice w q + outBound w q ≤ cE` on every
query, including doubled hypertree leaves (`PkE.rep_room`) and `leafFrame` calls (`PkE.rep_room2`),
using `PkACD.repCost_zero` on all remaining queries. -/
theorem basePrice_add_outBound_le_cE (w : Plant) (q : Query) :
    basePrice w q + outBound w q ≤ cE := by
  unfold basePrice baseGuess outBound
  cases hf : frame q with
  | some p =>
    rcases p with ⟨s, xs⟩
    have hrep : repCost q = siteRep s := by unfold repCost; rw [hf]
    rw [hrep]
    cases s with
    | bgsGuard _ _ _ st =>
      dsimp only [siteRep, PkE.siteOut, PkE.siteMass]
      rw [add_zero]
      split_ifs with h0
      · exact PkE.seed_guard
      · exact PkE.chain_chain
    | bgsMerge | bgsEdge | bgsNode =>
      dsimp only [siteRep, PkE.siteOut, PkE.siteMass]
      rw [add_zero]; exact PkE.chain_chain
    | htF _ _ _ _ st =>
      dsimp only [siteRep, PkE.siteOut, PkE.siteMass]
      rw [add_zero]
      split_ifs with h0
      · exact PkE.start_chain
      · exact PkE.chain_chain
    | htLeaf l _ _ =>
      dsimp only [siteRep, PkE.siteOut]
      split_ifs with hd
      · rw [add_zero]; exact PkE.rep_room
      · rw [add_zero, add_comm]; exact PkE.merkle_room
  | none =>
    cases hn : nodeFrame q with
    | some c =>
      rw [PkACD.repCost_zero hf (PkACD.leafFrame_of_node (by rw [hn]; rfl)), add_zero]
      dsimp only
      split_ifs
      · rw [add_zero]; exact Leak.dead_sq
      · rw [add_comm]; exact Leak.merkle_sq
    | none =>
      cases hr : rootFrame q with
      | some _ =>
        rw [PkACD.repCost_zero hf (leafFrame_of_root (by rw [hr]; rfl)), add_zero, zero_add]
        exact nS_le_cE
      | none =>
        cases hp : prfAny q with
        | some _ =>
          rw [PkACD.repCost_zero hf (leafFrame_of_prf (by rw [hp]; rfl)), add_zero, add_zero]
          exact nS_le_cE
        | none =>
          cases hm : prfMsgFrame q with
          | some _ =>
            rw [PkACD.repCost_zero hf (leafFrame_of_prfMsg (by rw [hm]; rfl)), add_zero, add_zero]
            exact nS_le_cE
          | none =>
            cases hw : wotsFrame q with
            | some p =>
              rw [PkACD.repCost_zero hf (leafFrame_of_wots (by rw [hw]; rfl)), add_zero]
              rcases p with ⟨f, n, a, b⟩
              dsimp only
              split_ifs
              · rw [add_comm]; exact Leak.wots_sq
              · rw [add_zero]; exact Leak.dead_sq
            | none =>
              cases hl : leafFrame q with
              | some _ =>
                have hrep : repCost q = mRep := by unfold repCost; rw [hf]; dsimp only; rw [hl]
                rw [hrep, add_zero]; exact PkE.rep_room2
              | none =>
                rw [PkACD.repCost_zero hf hl]; simp

theorem baseGuess_add_outBound_le_cE (w : Plant) (q : Query) :
    baseGuess w q + outBound w q ≤ cE :=
  (add_le_add le_self_add le_rfl).trans (basePrice_add_outBound_le_cE w q)

/-! ### Posterior guess probability bound -/

theorem guessProb_site_le {sd : List GoodDigest} {sw : Words} {w0 : Plant}
    (hk : SkipOk sw) (s : Site) (xs : List Node) :
    Pr[fun w => HiddenMatch w.vals sd sw s xs | rem sd sw w0] ≤
      match s with
      | .bgsGuard _ _ _ st => if st.val = 0 then PkE.nS else PkE.nC
      | .bgsMerge .. | .bgsEdge .. | .bgsNode .. => PkE.nC
      | .htF _ _ _ _ st => if st.val = 0 then PkE.nP else PkE.nC
      | .htLeaf .. => PkE.nC * PkE.nC := by
  have zero_of_disc (hd : ∀ u ∈ parents s, Disclosed sd sw u) :
      Pr[fun w => HiddenMatch w.vals sd sw s xs | rem sd sw w0] = 0 :=
    probEvent_eq_zero_iff.2 fun w _ h => by obtain ⟨u, hu, hn⟩ := h.1; exact hn (hd u hu)
  have one_parent {b : ℝ≥0∞} (hb : ∀ u ∈ parents s, PkE.labMass u ≤ b) :
      Pr[fun w => HiddenMatch w.vals sd sw s xs | rem sd sw w0] ≤ b := by
    by_cases hd : ∀ u ∈ parents s, Disclosed sd sw u
    · rw [zero_of_disc hd]; exact bot_le
    · push Not at hd
      obtain ⟨u, hu, hn⟩ := hd
      exact (PkE.match_one hk xs hu hn).trans (hb u hu)
  cases s with
  | bgsGuard pos ow x st =>
    refine one_parent fun u hu => ?_
    obtain rfl := List.mem_singleton.1 hu
    obtain ⟨_ | k, hst⟩ := st
    · simp only [↓reduceIte]; exact le_rfl
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      change (if k = 0 then PkE.n1 else PkE.nC) ≤ PkE.nC
      split_ifs; exacts [PkE.n1_le, le_rfl]
  | bgsMerge pos r ow x =>
    refine one_parent fun u hu => ?_
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> exact le_rfl
  | bgsEdge pos r ow d i st =>
    refine one_parent fun u hu => ?_
    obtain rfl := List.mem_singleton.1 hu
    rw [PkE.labMass_edge]
  | bgsNode pos r ow d i hd =>
    refine one_parent fun u hu => ?_
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> exact le_rfl
  | htF l tree lf ci st =>
    by_cases hd : Disclosed sd sw (chainLabel l tree lf ci st.val st.isLt.le)
    · rw [zero_of_disc fun u hu => (PkE.disclosed_iff u).2 (PkE.fold_known ((PkE.discK_chain ..).1 ((PkE.disclosed_iff _).1 hd)) u hu)]
      exact bot_le
    · rcases hx : xs[0]? with _ | g
      · rw [probEvent_eq_zero_iff.2 fun w _ h => by have := h.2 0 _ rfl hd; rw [hx] at this; cases this]
        exact bot_le
      · refine ((probEvent_mono fun w _ h => ?_).trans (PkE.label_hidden hk hd g)).trans ?_
        · have := h.2 0 _ rfl hd; rw [hx] at this; exact (Option.some.inj this).symm
        · obtain ⟨_ | k, hst⟩ := st <;> simp [chainLabel, PkE.labMass, PkE.siteMass]
  | htLeaf l tree lf =>
    by_cases hs : (sw ⟨l, tree, lf⟩).isSome
    · rw [zero_of_disc fun u hu => (PkE.disclosed_iff u).2 (by
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 hu
        exact (PkE.discK_end ..).2 hs)]
      exact bot_le
    · have hA := (foldShape l).1
      have hn : ∀ c, ¬ Disclosed sd sw (endLabel l tree lf c) := fun c h => hs ((PkE.discK_end ..).1 ((PkE.disclosed_iff _).1 h))
      have k0 : (parents (.htLeaf l tree lf))[0]? = some (endLabel l tree lf ⟨foldA l.val + 0, by omega⟩) := rfl
      have k1 : (parents (.htLeaf l tree lf))[1]? = some (endLabel l tree lf ⟨foldA l.val + 1, by omega⟩) := rfl
      rcases hx : xs[0]? with _ | g
      · rw [probEvent_eq_zero_iff.2 fun w _ h => by have := h.2 0 _ k0 (hn _); rw [hx] at this; cases this]; exact bot_le
      rcases hy : xs[1]? with _ | g'
      · rw [probEvent_eq_zero_iff.2 fun w _ h => by have := h.2 1 _ k1 (hn _); rw [hy] at this; cases this]; exact bot_le
      have a := hn ⟨foldA l.val + 0, by omega⟩
      have b := hn ⟨foldA l.val + 1, by omega⟩
      rw [PkE.endLabel_eq] at a b k0 k1
      refine (probEvent_mono fun w _ h => ?_).trans (PkE.sites_hidden_plain sd sw w0 ?_ ?_ (fun e => ?_) a b
        (A := fun z => chainNodeOf z = g) (B := fun z => chainNodeOf z = g')
        (PkE.mass_chain g) (PkE.mass_chain g'))
      · have h1 := h.2 0 _ k0 a; have h2 := h.2 1 _ k1 b
        rw [hx] at h1; rw [hy] at h2
        exact ⟨(Option.some.inj h1).symm, (Option.some.inj h2).symm⟩
      · rfl
      · rfl
      · have := congrArg (fun s : Site => match s with | .htF _ _ _ c _ => c.val | _ => 0) e
        dsimp only at this; omega

/-- Sharp guess-only bound in the posterior `rem sd sw w0`: `baseGuess w0 q` plus
`halfBadCharge sd` (at most `nC` when `HalfBad sd` holds, only needed on `nodeFrame` queries). -/
theorem guessProb_le {sd : List GoodDigest} {sw : Words} {w0 : Plant}
    (hk : SkipOk sw) (hc : SignedConsistent sd sw) (q : Query) :
    Pr[fun w => J3.Guess w (sd, sw, q, 0) | rem sd sw w0] ≤
      baseGuess w0 q + halfBadCharge sd := by
  classical
  unfold J3.Guess baseGuess halfBadCharge
  dsimp only
  cases hf : frame q with
  | some p => rcases p with ⟨s, xs⟩; exact (guessProb_site_le hk s xs).trans le_self_add
  | none =>
    cases hn : nodeFrame q with
    | some c =>
      dsimp only
      have hok : c.Ok := (decodeBy_spec hn).1
      have h2_le : (2 : ℝ≥0∞) * mG ≤ if c.t.up.isSome ∧ ¬ (pairA (w0.sr c.t) c.t).isSome then 2 ^ 60 * mG else 2 * mG := by
        split_ifs; exacts [two_mG_le_dead, le_rfl]
      by_cases ht : Pub sd sw c.t
      swap
      · refine (PkF.early_hidden hc hok ht).trans (le_trans ?_ le_self_add)
        by_cases hdead : c.t.up.isSome ∧ ¬ (pairA (w0.sr c.t) c.t).isSome
        · rw [if_pos hdead]
          have hfac : PkF.fac w0 c.t = 2 ^ 60 := by
            unfold PkF.fac; rw [if_neg (Option.isSome_iff_ne_none.1 hdead.1), if_neg hdead.2]
          rw [hfac]
        · rw [if_neg hdead]
          have hfac : PkF.fac w0 c.t ≤ 2 := by
            unfold PkF.fac
            split_ifs with h1 h2
            exacts [one_le_two, le_rfl, absurd ⟨Option.isSome_iff_ne_none.2 h1, h2⟩ hdead]
          exact mul_le_mul' hfac le_rfl
      by_cases hl : LowOpen sd sw c.t c.k c.i
      · rw [probEvent_eq_zero_iff.2 fun w _ h => h.1 ⟨ht, hl⟩]; exact bot_le
      unfold LowOpen at hl
      push Not at hl
      obtain ⟨u, hu, hl⟩ := hl
      have hin : ∀ w, EarlyNode sd sw c w → labelNode w.vals u.1 = c.a ∧ labelNode w.vals u.2 = c.b := fun w h => by
        rcases PkF.callA_inputs hok h.2 with ⟨u', hu', h⟩ | ⟨hu', -⟩
        · rw [hu] at hu'; obtain rfl := Option.some.inj hu'; exact h
        · rw [hu] at hu'; cases hu'
      by_cases h1 : Disclosed sd sw u.1 ↔ Disclosed sd sw u.2
      · have h2 : ¬ Disclosed sd sw u.1 := fun a => hl a (h1.1 a)
        refine ((probEvent_mono fun w _ h => hin w h).trans (PkF.low_guess hu h2 (fun a => h2 (h1.2 a)) c.a c.b)).trans ?_
        exact ((le_mul_of_one_le_left' one_le_two).trans h2_le).trans le_self_add
      · have hH : HalfBad sd := PkE.low_half hc hu h1
        rw [if_pos hH]
        refine le_trans ?_ le_add_self
        rcases PkE.inputs_cases hu with ⟨l, tree, -, x, y, e, -, rfl⟩ | ⟨pos, -, o, rfl⟩
        · refine absurd ?_ h1
          rw [PkE.disclosed_htLeaf, PkE.disclosed_htLeaf]; unfold PkE.LeafK; rw [e]
        · by_cases h2 : Disclosed sd sw (topEdge pos 0 o 0)
          · exact (probEvent_mono fun w _ h => (hin w h).2).trans (PkE.label_hidden hk (hl h2) c.b)
          · exact (probEvent_mono fun w _ h => (hin w h).1).trans (PkE.label_hidden hk h2 c.a)
    | none =>
      cases rootFrame q with
      | some _ => simp
      | none =>
        cases prfAny q with
        | some p => exact (PkF.key_hidden (probEvent_uniform_skSeed_le p.1)).trans le_self_add
        | none =>
          cases prfMsgFrame q with
          | some p => exact (PkF.key_hidden (probEvent_uniform_skPrf_le p.1)).trans le_self_add
          | none =>
            cases hw : wotsFrame q with
            | some p =>
              obtain ⟨f, n, lt, rt⟩ := p
              obtain ⟨hnw, rfl⟩ := decodeBy_spec hw
              dsimp only
              refine (PkF.msg_hidden hc f hnw (lt, rt)).trans (le_trans ?_ le_self_add)
              have hup : f.sub.up ≠ none := by rw [sub_up f]; simp
              by_cases hdead : ¬ (pairA (w0.sr f.sub) f.sub).isSome
              · rw [if_pos hdead]
                have hfac : PkF.fac w0 f.sub = 2 ^ 60 := by unfold PkF.fac; rw [if_neg hup, if_neg hdead]
                rw [hfac]
              · rw [if_neg hdead]
                have hfac : PkF.fac w0 f.sub ≤ 2 := by
                  unfold PkF.fac; rw [if_neg hup, if_pos (not_not.1 hdead)]
                exact mul_le_mul' hfac le_rfl
            | none =>
              cases hl : leafFrame q with
              | some mx =>
                rcases mx with ⟨m, x⟩
                dsimp only
                refine le_trans ?_ le_self_add
                by_cases ho : InOpen sd sw m.site
                · rw [probEvent_eq_zero_iff.2 fun w _ h => h.1 ho]; exact bot_le
                · exact (probEvent_mono fun w _ h => h.2.symm).trans
                    (PkE.mid_hidden ho (A := fun z => z = x) (S2795.Red.probEvent_uniform_eq256_le x))
              | none => simp

/-- Posterior guess + repeat bound: pays `repCost q` inside `basePrice w0 q`. -/
theorem guessProb_add_repCost_le {sd : List GoodDigest} {sw : Words} {w0 : Plant}
    (hk : SkipOk sw) (hc : SignedConsistent sd sw) (q : Query) :
    Pr[fun w => J3.Guess w (sd, sw, q, 0) | rem sd sw w0] + repCost q ≤
      basePrice w0 q + halfBadCharge sd := by
  unfold basePrice
  calc Pr[fun w => J3.Guess w (sd, sw, q, 0) | rem sd sw w0] + repCost q
      ≤ (baseGuess w0 q + halfBadCharge sd) + repCost q := add_le_add (guessProb_le hk hc q) le_rfl
    _ = (baseGuess w0 q + repCost q) + halfBadCharge sd := by ring

/-- Uniform guess-only bound in the posterior `rem sd sw w0`: at most `nS = 1 / 2^128` per
query, with ZERO surcharge! -/
theorem guessProb_le_nS {sd : List GoodDigest} {sw : Words} {w0 : Plant}
    (hk : SkipOk sw) (hc : SignedConsistent sd sw) (q : Query) :
    Pr[fun w => J3.Guess w (sd, sw, q, 0) | rem sd sw w0] ≤ PkE.nS := by
  classical
  unfold J3.Guess
  dsimp only
  cases hf : frame q with
  | some p =>
    rcases p with ⟨s, xs⟩
    refine (guessProb_site_le hk s xs).trans ?_
    cases s with
    | bgsGuard _ _ _ st => dsimp only; split_ifs; exacts [le_rfl, nC_le_nS]
    | bgsMerge | bgsEdge | bgsNode => exact nC_le_nS
    | htF _ _ _ _ st => dsimp only; split_ifs; exacts [nP_le_nS, nC_le_nS]
    | htLeaf => exact nC_sq_le_nS
  | none =>
    cases hn : nodeFrame q with
    | some c =>
      have hok : c.Ok := (decodeBy_spec hn).1
      by_cases ht : Pub sd sw c.t
      swap
      · refine (PkF.early_hidden hc hok ht).trans ((mul_le_mul' ?_ le_rfl).trans dead_mG_le_nS)
        unfold PkF.fac; split_ifs <;> norm_num
      by_cases hl : LowOpen sd sw c.t c.k c.i
      · rw [probEvent_eq_zero_iff.2 fun w _ h => h.1 ⟨ht, hl⟩]; exact bot_le
      unfold LowOpen at hl; push Not at hl
      obtain ⟨u, hu, hl⟩ := hl
      have hin : ∀ w, EarlyNode sd sw c w → labelNode w.vals u.1 = c.a ∧ labelNode w.vals u.2 = c.b := fun w h => by
        rcases PkF.callA_inputs hok h.2 with ⟨u', hu', h⟩ | ⟨hu', -⟩
        · rw [hu] at hu'; obtain rfl := Option.some.inj hu'; exact h
        · rw [hu] at hu'; cases hu'
      by_cases h1 : Disclosed sd sw u.1 ↔ Disclosed sd sw u.2
      · have h2 : ¬ Disclosed sd sw u.1 := fun a => hl a (h1.1 a)
        exact ((probEvent_mono fun w _ h => hin w h).trans (PkF.low_guess hu h2 (fun a => h2 (h1.2 a)) c.a c.b)).trans
          ((le_mul_of_one_le_left' one_le_two).trans two_mG_le_nS)
      · rcases PkE.inputs_cases hu with ⟨l, tree, -, x, y, e, -, rfl⟩ | ⟨pos, -, o, rfl⟩
        · refine absurd ?_ h1
          rw [PkE.disclosed_htLeaf, PkE.disclosed_htLeaf]; unfold PkE.LeafK; rw [e]
        · by_cases h2 : Disclosed sd sw (topEdge pos 0 o 0)
          · exact ((probEvent_mono fun w _ h => (hin w h).2).trans (PkE.label_hidden hk (hl h2) c.b)).trans nC_le_nS
          · exact ((probEvent_mono fun w _ h => (hin w h).1).trans (PkE.label_hidden hk h2 c.a)).trans nC_le_nS
    | none =>
      cases rootFrame q with
      | some _ => simp
      | none =>
        cases prfAny q with
        | some p => exact PkF.key_hidden (probEvent_uniform_skSeed_le p.1)
        | none =>
          cases prfMsgFrame q with
          | some p => exact PkF.key_hidden (probEvent_uniform_skPrf_le p.1)
          | none =>
            cases hw : wotsFrame q with
            | some p =>
              obtain ⟨f, n, lt, rt⟩ := p
              obtain ⟨hnw, rfl⟩ := decodeBy_spec hw
              refine (PkF.msg_hidden hc f hnw (lt, rt)).trans ((mul_le_mul' ?_ le_rfl).trans dead_mG_le_nS)
              unfold PkF.fac; split_ifs <;> norm_num
            | none =>
              cases hl : leafFrame q with
              | some mx =>
                rcases mx with ⟨m, x⟩
                refine le_trans ?_ fr256_le_nS
                by_cases ho : InOpen sd sw m.site
                · rw [probEvent_eq_zero_iff.2 fun w _ h => h.1 ho]; exact bot_le
                · exact (probEvent_mono fun w _ h => h.2.symm).trans
                    (PkE.mid_hidden ho (A := fun z => z = x) (S2795.Red.probEvent_uniform_eq256_le x))
              | none => simp

/-- Uniform guess + repeat bound in the posterior `rem sd sw w0`: at most `repFloor = 1/2^256 + mRep`
per query, with ZERO surcharge. -/
theorem guessProb_add_repCost_le_repFloor {sd : List GoodDigest} {sw : Words} {w0 : Plant}
    (hk : SkipOk sw) (hc : SignedConsistent sd sw) (q : Query) :
    Pr[fun w => J3.Guess w (sd, sw, q, 0) | rem sd sw w0] + repCost q ≤ repFloor := by
  cases hf : frame q with
  | some p =>
    rcases p with ⟨s, xs⟩
    have hrep : repCost q = siteRep s := by unfold repCost; rw [hf]
    rw [hrep]
    cases s with
    | htLeaf l tree lf =>
      dsimp only [siteRep]
      split_ifs with hd
      · have hg : Pr[fun w => J3.Guess w (sd, sw, q, 0) | rem sd sw w0] ≤ PkE.nC * PkE.nC := by
          unfold J3.Guess; dsimp only; rw [hf]; exact guessProb_site_le hk (.htLeaf l tree lf) xs
        exact add_le_add (hg.trans nC_sq_le_fr256) le_rfl
      · rw [add_zero]; exact (guessProb_le_nS hk hc q).trans nS_le_repFloor
    | bgsGuard | bgsMerge | bgsEdge | bgsNode | htF =>
      dsimp only [siteRep]; rw [add_zero]
      exact (guessProb_le_nS hk hc q).trans nS_le_repFloor
  | none =>
    cases hl : leafFrame q with
    | none =>
      rw [PkACD.repCost_zero hf hl, add_zero]
      exact (guessProb_le_nS hk hc q).trans nS_le_repFloor
    | some mx =>
      rcases mx with ⟨m, x⟩
      obtain ⟨-, n2, n3, n4, n5, n6⟩ := PkACD.leafFrame_apart hl
      have hrep : repCost q = mRep := by unfold repCost; rw [hf]; dsimp only; rw [hl]
      rw [hrep]
      refine add_le_add ?_ le_rfl
      unfold J3.Guess; dsimp only; rw [hf, n2, n3, n5, n6, n4, hl]; dsimp only
      by_cases ho : InOpen sd sw m.site
      · rw [probEvent_eq_zero_iff.2 fun w _ h => h.1 ho]; exact bot_le
      · exact (probEvent_mono fun w _ h => h.2.symm).trans
          (PkE.mid_hidden ho (A := fun z => z = x) (S2795.Red.probEvent_uniform_eq256_le x))

/-! ### Guess-or-repeat potential and posterior run bound -/

/-- Posterior potential for `guessOrRepeat`: sum of posterior guess probabilities plus `repPot`. -/
noncomputable def guessPot (sd : List GoodDigest) (sw : Words) (w0 : Plant) (checks : List Check) : ℝ≥0∞ :=
  (checks.map fun ch => Pr[fun w => J3.Guess w ch | rem sd sw w0]).sum +
    expectedValue (rem sd sw w0) (fun w => repPot w checks)

theorem guessOrRepeat_le_pot (sd : List GoodDigest) (sw : Words) (w0 : Plant) (checks : List Check)
    (hn : (checks.map fun ch => ch.2.2.1).Nodup) :
    Pr[fun w => J3.guessOrRepeat w checks | rem sd sw w0] ≤ guessPot sd sw w0 checks := by
  classical
  refine (probEvent_or_le _ _ _).trans (add_le_add ?_ ?_)
  · clear hn
    induction checks with
    | nil => rw [probEvent_eq_zero_iff.2 fun w _ h => by obtain ⟨_, h, _⟩ := h; cases h]; exact bot_le
    | cons ch l ih =>
      refine le_trans ((probEvent_mono fun w _ h => ?_).trans
        (probEvent_or_le _ (fun w : Plant => J3.Guess w ch) fun w => ∃ ch ∈ l, J3.Guess w ch)) (add_le_add le_rfl ih)
      obtain ⟨c, hc, h⟩ := h
      rcases List.mem_cons.1 hc with rfl | hc
      exacts [.inl h, .inr ⟨c, hc, h⟩]
  · rw [PkE.prob_eq_ev]
    exact expectedValue_mono_of_support fun w _ => by
      split_ifs with h; exacts [PkE.one_le_repPot hn h, bot_le]

theorem guessPot_query (sd : List GoodDigest) (sw : Words) (w0 : Plant) (checks : List Check) (q : Query) :
    expectedValue ($ᵗ BitVec 256) (fun y => guessPot sd sw w0 ((sd, sw, q, y) :: checks)) ≤
      guessPot sd sw w0 checks + (Pr[fun w => J3.Guess w (sd, sw, q, 0) | rem sd sw w0] + repCost q) := by
  unfold guessPot
  simp only [List.map_cons, List.sum_cons]
  have hindep : ∀ y, Pr[fun w => J3.Guess w (sd, sw, q, y) | rem sd sw w0] =
      Pr[fun w => J3.Guess w (sd, sw, q, 0) | rem sd sw w0] := fun _ => rfl
  simp_rw [hindep]
  rw [expectedValue_add, expectedValue_add, expectedValue_const (probFailure_uniformSample _),
    expectedValue_const (probFailure_uniformSample _)]
  refine (add_le_add le_rfl (PkE.rep_call checks q)).trans (le_of_eq ?_)
  ring

theorem reveal_guessPot (raw : CtrTab) {sd sd' : List GoodDigest} (hd : ∀ g ∈ sd, g ∈ sd')
    {w0 : Plant} (h0 : ∀ g ∈ sd', AliveAt (wordsOf w0.sr raw) g.pos) (checks : List Check) :
    expectedValue (rem sd (swOf raw sd w0) w0) (fun w => guessPot sd' (swOf raw sd' w) w checks) =
      guessPot sd (swOf raw sd w0) w0 checks := by
  classical
  have key : ∀ f : Plant → ℝ≥0∞,
      expectedValue (rem sd (swOf raw sd w0) w0) (fun w => expectedValue (rem sd' (swOf raw sd' w) w) f) =
        expectedValue (rem sd (swOf raw sd w0) w0) f :=
    fun f => reveal raw hd h0 (fun _ w => f w) fun _ _ _ _ => rfl
  have hS : expectedValue (rem sd (swOf raw sd w0) w0) (fun w =>
      (checks.map fun ch => Pr[fun w' => J3.Guess w' ch | rem sd' (swOf raw sd' w) w]).sum) =
      (checks.map fun ch => Pr[fun w => J3.Guess w ch | rem sd (swOf raw sd w0) w0]).sum := by
    induction checks with
    | nil => simp [expectedValue_def]
    | cons ch l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [expectedValue_add, ih, PkE.prob_eq_ev (rem sd _ w0)]
      simp only [PkE.prob_eq_ev (rem sd' _ _) (fun w => J3.Guess w ch)]
      rw [reveal raw hd h0 (fun _ w => if J3.Guess w ch then 1 else 0) fun _ _ _ _ => rfl]
  unfold guessPot
  rw [expectedValue_add, hS, key]

section GenericGuessBill

variable (stepCost : Plant → List GoodDigest → Query → ℝ≥0∞)
variable (hSeen : ∀ sd sw w0 w sd' q, Seen sd sw w0 w → stepCost w sd' q = stepCost w0 sd' q)
variable (hStep : ∀ sd sw w0 q, SkipOk sw → SignedConsistent sd sw →
  Pr[fun w => J3.Guess w (sd, sw, q, 0) | rem sd sw w0] + repCost q ≤ stepCost w0 sd q)
variable (hFin : ∀ w sd q, stepCost w sd q ≠ ⊤)

noncomputable def gBill (w : Plant) (l : List Check) : ℝ≥0∞ :=
  (l.map fun ch => stepCost w ch.1 ch.2.2.1).sum

open Classical in
noncomputable def gHit (w : Plant) (st : DetSt) : ℝ≥0∞ :=
  if J3.guessOrRepeat w st.checks then 1 else 0

noncomputable abbrev gPotS (raw : CtrTab) (st : DetSt) (w0 : Plant) : ℝ≥0∞ :=
  guessPot st.sd (swOf raw st.sd w0) w0 st.checks

def GPaid {α : Type} (raw : CtrTab) (st : DetSt) (c : QueryCache HashSpec) (w0 : Plant)
    (D : Plant → OracleComp World (DetOut α)) : Prop :=
  expectedValue (hid raw st w0) (fun w => sh (D w) c fun x => gHit w x.1.2) + gBill stepCost w0 st.checks ≤
    gPotS raw st w0 + expectedValue (hid raw st w0) fun w => sh (D w) c fun x => gBill stepCost w x.1.2.checks

include hSeen in
private theorem gBill_seen {sd : List GoodDigest} {sw : Words} {w0 w : Plant}
    (h : Seen sd sw w0 w) (l : List Check) : gBill stepCost w l = gBill stepCost w0 l := by
  unfold gBill
  congr 1; apply List.map_congr_left; intro ch _
  exact hSeen sd sw w0 w ch.1 ch.2.2.1 h

private theorem gPaid_congr {α : Type} {raw : CtrTab} {st : DetSt} {c : QueryCache HashSpec} {w0 : Plant}
    {D D' : Plant → OracleComp World (DetOut α)} (h : GPaid stepCost raw st c w0 D)
    (e : ∀ w, Seen st.sd (swOf raw st.sd w0) w0 w → D' w = D w) : GPaid stepCost raw st c w0 D' := by
  unfold GPaid at h ⊢
  rw [ev_same (f := fun w => sh (D' w) c fun x => gHit w x.1.2) _ fun w hw => by rw [e w (seen_of_hid hw)],
    ev_same (f := fun w => sh (D' w) c fun x => gBill stepCost w x.1.2.checks) _ fun w hw => by rw [e w (seen_of_hid hw)]]
  exact h

include hSeen in
private theorem gPaid_stop {α : Type} {raw : CtrTab} {st : DetSt} {c : QueryCache HashSpec}
    (w0 : Plant) (hn : (st.checks.map fun ch => ch.2.2.1).Nodup) (o : Option (α × ℕ × ℕ)) :
    GPaid stepCost raw st c w0 fun _ => pure (o, st) := by
  classical
  unfold GPaid; simp only [sh_pure]
  have eBill : expectedValue (hid raw st w0) (fun w => gBill stepCost w st.checks) = gBill stepCost w0 st.checks := by
    rw [ev_same _ fun w hw => gBill_seen stepCost hSeen (seen_of_hid hw) st.checks, ev_fix]
  rw [eBill]
  refine add_le_add ?_ le_rfl
  have := guessOrRepeat_le_pot st.sd (swOf raw st.sd w0) w0 st.checks hn
  rw [PkE.prob_eq_ev] at this
  exact (le_of_eq (congrArg _ (funext fun w => rfl))).trans this

private theorem gPaid_coin {α : Type} {raw : CtrTab} {st : DetSt} {c : QueryCache HashSpec} {w0 : Plant}
    (i : unifSpec.Domain) {D : unifSpec.Range i → Plant → OracleComp World (DetOut α)}
    (h : ∀ x, GPaid stepCost raw st c w0 (D x)) :
    GPaid stepCost raw st c w0 fun w => (liftM (World.query (.inl i)) : OracleComp World (unifSpec.Range i)) >>= fun x => D x w := by
  unfold GPaid at h ⊢
  simp only [sh_bind, sh_coin]
  rw [S2795.Red.Gen.ev_swap, S2795.Red.Gen.ev_swap (hid raw st w0)]
  exact (ev_avg _ fun x _ => h x).trans (add_le_add (ev_fix _ _).le le_rfl)

include hStep hFin in
private theorem gPaid_fresh {α : Type} {raw : CtrTab} {st : DetSt} {c : QueryCache HashSpec} {w0 : Plant}
    (hi : Inv (wordsOf w0.sr raw) st c) {q : Query} (_hn : ∀ ch ∈ st.checks, ch.2.2.1 ≠ q) (hcq : c q = none)
    {D : BitVec 256 → Plant → OracleComp World (DetOut α)}
    (h : ∀ y, GPaid stepCost raw { st with checks := (st.sd, swOf raw st.sd w0, q, y) :: st.checks } (c.cacheQuery q y) w0 (D y)) :
    GPaid stepCost raw st c w0 fun w => (liftM (World.query (.inr q)) : OracleComp World (BitVec 256)) >>= fun y => D y w := by
  have hr : (HashSpec.randomOracle q).run c = ($ᵗ BitVec 256) >>= fun y => pure (y, c.cacheQuery q y) := by
    rw [randomOracle.run_eq, hcq]
  unfold GPaid at h ⊢
  simp only [sh_bind, sh_hash, hr, expectedValue_bind, expectedValue_pure]
  rw [S2795.Red.Gen.ev_swap, S2795.Red.Gen.ev_swap (hid raw st w0)]
  have h2 := (guessPot_query st.sd (swOf raw st.sd w0) w0 st.checks q).trans
    (add_le_add le_rfl (hStep st.sd (swOf raw st.sd w0) w0 q (skipOk_signed w0.sr raw st.sd) hi.consistent))
  have hb : ∀ y, gBill stepCost w0 ((st.sd, swOf raw st.sd w0, q, y) :: st.checks) =
      stepCost w0 st.sd q + gBill stepCost w0 st.checks := fun y => by
    unfold gBill; rw [List.map_cons, List.sum_cons]
  dsimp only at h
  simp only [hb] at h
  have h1 := ev_avg ($ᵗ BitVec 256) fun y _ => h y
  refine (ENNReal.add_le_add_iff_left (hFin w0 st.sd q)).1 ?_
  calc _ = _ := by rw [add_left_comm]
    _ ≤ _ := h1
    _ ≤ _ := add_le_add h2 le_rfl
    _ = _ := by rw [add_comm (guessPot _ _ _ _), add_assoc]

include hSeen hStep hFin in
/-- Posterior run bound for `guessOrRepeat` with any `Seen`-invariant per-query charge `stepCost`. -/
theorem guess_run_le (pm : MsgTab) (raw : CtrTab) {α : Type} (p : OracleComp (World + SigningSpec Sizes69) α) :
    ∀ (n s : ℕ) (st : DetSt) (c : QueryCache HashSpec) (w0 : Plant),
      Inv (wordsOf w0.sr raw) st c → GPaid stepCost raw st c w0 fun w => detRun w pm raw p n s st := by
  induction p using OracleComp.inductionOn with
  | pure a => intro n s st c w0 hi; exact gPaid_stop stepCost hSeen w0 hi.nodup _
  | query_bind q k ih =>
    intro n s st c w0 hi
    have sws : ∀ w, Seen st.sd (swOf raw st.sd w0) w0 w → st.sw (wordsOf w.sr raw) = swOf raw st.sd w0 :=
      fun w hw => signed_seen raw hi.sd hw
    rcases q with (i | q) | m
    · exact gPaid_coin stepCost i fun x => ih x n s st c w0 hi
    · cases n with
      | zero => simp only [PkJ.detRun_hash_zero]; exact gPaid_stop stepCost hSeen w0 hi.nodup _
      | succ n =>
        simp only [PkJ.detRun_hash]
        rcases ho : openAns w0 raw st.sd (swOf raw st.sd w0) q with _ | a
        swap
        · refine gPaid_congr stepCost (ih a n s st c w0 hi) fun w hw => ?_
          unfold detCall; rw [sws w hw, openAns_seen hi.consistent hw, ho]; rfl
        refine gPaid_congr stepCost (D := fun w => (liftM (World.query (.inr q)) : OracleComp World (BitVec 256)) >>= fun y =>
          detRun w pm raw (k y) n s (st.record (wordsOf w0.sr raw) q y)) ?_ fun w hw => by
            have er : ∀ y, st.record (wordsOf w.sr raw) q y = st.record (wordsOf w0.sr raw) q y := fun y => by
              unfold DetSt.record; rw [sws w hw]
            unfold detCall; rw [sws w hw, openAns_seen hi.consistent hw, ho]; simp only [bind_assoc, pure_bind, er]
        by_cases hq : (hMsgFrameM q).isSome ∨ ∃ ch ∈ st.checks, ch.2.2.1 = q
        · have hs : ∀ y, (st.record (wordsOf w0.sr raw) q y).sigs = st.sigs ∧ (st.record (wordsOf w0.sr raw) q y).checks = st.checks := fun y => by
            unfold DetSt.record
            rcases hm : hMsgFrameM q with _ | ⟨r, m⟩
            · dsimp only; rw [if_pos (hq.resolve_left (by rw [hm]; simp))]; exact ⟨rfl, rfl⟩
            · exact ⟨rfl, rfl⟩
          unfold GPaid
          simp only [sh_bind, sh_hash]
          rw [S2795.Red.Gen.ev_swap, S2795.Red.Gen.ev_swap (hid raw st w0)]
          refine (ev_avg (p := fun _ => gPotS raw st w0) _ fun y hy => ?_).trans (add_le_add (ev_fix _ _).le le_rfl)
          have hi' := hi.ro hq hy
          obtain ⟨e1, e2⟩ := hs y.1
          have := ih y.1 n s (st.record (wordsOf w0.sr raw) q y.1) y.2 w0
            ⟨by rw [e1]; exact hi'.alive, by rw [e2]; exact hi'.seen, by rw [e2]; exact hi'.nodup⟩
          unfold GPaid hid gPotS DetSt.sd at this
          rw [e1, e2] at this; exact this
        · push Not at hq
          obtain ⟨hm, hn⟩ := hq
          have hm : hMsgFrameM q = none := by simpa using hm
          refine gPaid_fresh stepCost hStep hFin hi hn ?_ fun y => ?_
          · by_contra hc
            rcases hi.seen q (Option.isSome_iff_ne_none.2 hc) with h | ⟨ch, h, e⟩
            · rw [hm] at h; cases h
            · exact hn ch h e
          · have e : st.record (wordsOf w0.sr raw) q y = { st with checks := (st.sd, swOf raw st.sd w0, q, y) :: st.checks } := by
              unfold DetSt.record; rw [hm]; dsimp only; rw [if_neg]; rintro ⟨ch, h, e⟩; exact hn ch h e
            rw [e]
            refine ih y n s _ _ w0 ⟨hi.alive, fun q' hq' => ?_, ?_⟩
            swap
            · refine List.nodup_cons.2 ⟨fun hm => ?_, hi.nodup⟩
              obtain ⟨ch, h, e⟩ := List.mem_map.1 hm
              exact hn ch h e
            by_cases hqq : q' = q
            · exact .inr ⟨_, List.mem_cons_self, hqq.symm⟩
            · rw [QueryCache.cacheQuery_of_ne _ _ hqq] at hq'
              exact (hi.seen q' hq').imp_right fun ⟨ch, h, e⟩ => ⟨ch, List.mem_cons_of_mem _ h, e⟩
    · by_cases h0 : n = 0 ∨ s = 0
      · simp only [PkJ.detRun_sign_stop _ _ _ _ _ _ _ _ h0]; exact gPaid_stop stepCost hSeen w0 hi.nodup _
      push Not at h0
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.1
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.2
      refine gPaid_congr stepCost (D := fun w => findM (l3CarryOf w0.sr) (wordsOf w0.sr raw) (rOfAnsM (pm m)) m M_FTS 0 >>= fun o =>
          detRun w pm raw (k (signDone w raw st m o).1) n s (signDone w raw st m o).2) ?_ fun w hw => by
            rw [PkJ.detRun_sign]; unfold detSign
            rw [l3CarryOf_seen hw, find_congr _ (alive_seen raw hw)]; simp only [bind_assoc, pure_bind]
      unfold GPaid
      simp only [sh_bind]
      unfold sh
      rw [S2795.Red.Gen.ev_swap, S2795.Red.Gen.ev_swap (hid raw st w0)]
      refine (ev_avg (p := fun _ => gPotS raw st w0) _ fun x hx => ?_).trans (add_le_add (ev_fix _ _).le le_rfl)
      obtain ⟨hi', ha⟩ := find_inv (l3CarryOf w0.sr) (rOfAnsM (pm m)) m M_FTS 0 c hi x hx
      obtain ⟨o, c'⟩ := x
      rcases o with _ | ⟨r, g⟩
      · exact ih none n s st c' w0 hi'
      have ha : AliveAt (wordsOf w0.sr raw) g.pos := ha (r, g) rfl
      dsimp only [signDone]
      have hmem := fun y => addSig_mem st (m, r, g) y
      have hck : (st.addSig (m, r, g)).checks = st.checks := addSig_checks st _
      generalize st.addSig (m, r, g) = st' at hmem hck ⊢
      have hsd : ∀ y ∈ st.sd, y ∈ st'.sd := fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact List.mem_map.2 ⟨x, (hmem x).2 (.inr hx), rfl⟩
      have hg : g ∈ st'.sd := List.mem_map.2 ⟨_, (hmem _).2 (.inl rfl), rfl⟩
      have hi2 : Inv (wordsOf w0.sr raw) st' c' := ⟨fun x hx => by
        rcases (hmem x).1 hx with rfl | hx
        exacts [ha, hi'.alive x hx], by rw [hck]; exact hi'.seen, by rw [hck]; exact hi'.nodup⟩
      have key : ∀ F : Plant → DetSt → ℝ≥0∞, expectedValue (hid raw st w0) (fun w =>
          expectedValue ((simulateQ S2795.Transfer.shared (detRun w pm raw (k (some (sigOf w (wordsOf w.sr raw) r g))) n s st')).run c') fun x => F w x.1.2) =
          expectedValue (hid raw st w0) fun w => expectedValue (hid raw st' w) fun w2 =>
            sh (detRun w2 pm raw (k (some (sigOf w (wordsOf w.sr raw) r g))) n s st') c' fun x => F w2 x.1.2 := fun F =>
        (reveal raw hsd hi2.sd (fun w w2 => sh (detRun w2 pm raw (k (some (sigOf w (wordsOf w.sr raw) r g))) n s st') c' fun x => F w2 x.1.2)
          fun a b hA hab => by rw [sigOf_seen raw hab hg (hA g hg)]).symm
      have k1 := key fun w st => gHit w st
      have k2 := key fun w st => gBill stepCost w st.checks
      have hBill_eq : expectedValue (hid raw st w0) (fun w => gBill stepCost w st'.checks) =
          gBill stepCost w0 st.checks := by
        rw [hck, ev_same _ fun w hw => gBill_seen stepCost hSeen (seen_of_hid hw) st.checks, ev_fix]
      have hstep : expectedValue (hid raw st w0) (fun w =>
            expectedValue (hid raw st' w) (fun w2 => sh (detRun w2 pm raw (k (some (sigOf w (wordsOf w.sr raw) r g))) n s st') c' fun x => gHit w2 x.1.2) +
            gBill stepCost w st'.checks) ≤
          expectedValue (hid raw st w0) (fun w => gPotS raw st' w +
            expectedValue (hid raw st' w) (fun w2 => sh (detRun w2 pm raw (k (some (sigOf w (wordsOf w.sr raw) r g))) n s st') c' fun x => gBill stepCost w2 x.1.2.checks)) :=
        expectedValue_mono_of_support fun w hw => ih (some (sigOf w (wordsOf w.sr raw) r g)) n s st' c' w
          ⟨fun x hx => (alive_seen raw (seen_of_hid hw) _).2 (hi2.alive x hx), hi2.seen, hi2.nodup⟩
      rw [expectedValue_add, expectedValue_add, hBill_eq, ← k1, ← k2] at hstep
      refine hstep.trans (add_le_add (le_of_eq ?_) le_rfl)
      unfold gPotS; rw [hck]
      exact reveal_guessPot raw hsd hi2.sd _

include hSeen hStep hFin in
/-- Averaged over the planted key (`detExp Q adv`), `Pr[guessOrRepeat]` is at most the expected
sum of `stepCost` over all recorded checks. -/
theorem guessOrRepeat_le_bill (adv : Adversary Sizes69) (Q : ℕ) :
    Pr[fun x => J3.guessOrRepeat x.1 x.2.2.checks | detExp Q adv] ≤
      expectedValue (detExp Q adv) (fun x => gBill stepCost x.1 x.2.2.checks) := by
  classical
  rw [← expectedValue_ite_one]
  unfold detExp
  simp only [expectedValue_bind, expectedValue_pure]
  rw [S2795.Red.Gen.ev_swap, S2795.Red.Gen.ev_swap ($ᵗ Plant)]
  refine expectedValue_mono _ fun pm => ?_
  rw [S2795.Red.Gen.ev_swap, S2795.Red.Gen.ev_swap ($ᵗ Plant)]
  refine expectedValue_mono _ fun raw => ?_
  have e : ∀ (w : Plant) (F : DetSt → ℝ≥0∞),
      expectedValue ((simulateQ S2795.Transfer.shared (detGame w pm raw Q adv)).run' ∅) F =
        sh (detRun w pm raw (withVerify adv w.pk) Q S2795.LIFETIME ⟨[], [], []⟩) ∅ fun x => F x.1.2 := fun w F => by
    unfold detGame sh
    rw [simulateQ_map, StateT.run'_eq, StateT.run_map, expectedValue_map, expectedValue_map]
  simp only [e]
  let st0 : DetSt := ⟨[], [], []⟩
  have e0 : ∀ w0, hid raw st0 w0 = rem [] (fun _ => none) w0 := fun w0 => by
    unfold hid swOf; rw [show st0.sd = [] from rfl, signedWords_nil]
  have key : ∀ F : Plant → DetSt → ℝ≥0∞, expectedValue ($ᵗ Plant) (fun w =>
      sh (detRun w pm raw (withVerify adv w.pk) Q S2795.LIFETIME st0) ∅ fun x => F w x.1.2) =
      expectedValue ($ᵗ Plant) fun w0 => expectedValue (hid raw st0 w0) fun w =>
        sh (detRun w pm raw (withVerify adv w0.pk) Q S2795.LIFETIME st0) ∅ fun x => F w x.1.2 := fun F => by
    simp only [e0]
    exact (plant_rem (sd := []) (sw := fun _ => none)
      (fun w0 w => sh (detRun w pm raw (withVerify adv w0.pk) Q S2795.LIFETIME st0) ∅ fun x => F w x.1.2)
      fun a b hab => by rw [hab.pk_eq]).symm
  have k1 := key fun w st => gHit w st
  have k2 := key fun w st => gBill stepCost w st.checks
  refine (k1.le.trans (expectedValue_mono _ fun w0 => ?_)).trans k2.ge
  have h := guess_run_le stepCost hSeen hStep hFin pm raw (withVerify adv w0.pk) Q S2795.LIFETIME st0 ∅ w0
    ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => by simp at h, List.nodup_nil⟩
  unfold GPaid gPotS at h
  rw [show guessPot st0.sd (swOf raw st0.sd w0) w0 st0.checks = 0 by
    show (0 : ℝ≥0∞) + expectedValue _ (fun w => repPot w []) = 0
    simp only [PkE.repPot_nil, PkE.ev_const_rem, add_zero], zero_add] at h
  exact le_self_add.trans h

end GenericGuessBill

/-! ### Concrete R3 bounds (Item 2) -/

/-- **Item 2 (uniform R3 bound, check-count form)**: `Pr[guessOrRepeat | detExp Q adv] ≤ repFloor * E[#checks]`.
Pays `repCost` honestly via `repPot` (`PkE.one_le_repPot`) and requires zero surcharge. -/
theorem guessOrRepeat_le_checks (adv : Adversary Sizes69) (Q : ℕ) :
    Pr[fun x => J3.guessOrRepeat x.1 x.2.2.checks | detExp Q adv] ≤
      repFloor * expectedValue (detExp Q adv) (fun x => (x.2.2.checks.length : ℝ≥0∞)) := by
  have h := guessOrRepeat_le_bill (fun _ _ _ => repFloor)
    (fun _ _ _ _ _ _ _ => rfl)
    (fun sd sw w0 q hk hc => guessProb_add_repCost_le_repFloor hk hc q)
    (fun _ _ _ => repFloor_ne_top) adv Q
  refine h.trans (le_of_eq ?_)
  rw [← Bgs4.Ext2899.R97.ev_const_mul]
  congr 1; funext x
  unfold gBill
  simp [List.sum_replicate, nsmul_eq_mul, mul_comm]

/-- Check-count R3 bound separating the non-doubled guess floor `nS = 1/2^128` from the
exact repeat cost summed over doubled-leaf queries in `checks`. -/
theorem guessOrRepeat_le_checks_split (adv : Adversary Sizes69) (Q : ℕ) :
    Pr[fun x => J3.guessOrRepeat x.1 x.2.2.checks | detExp Q adv] ≤
      PkE.nS * expectedValue (detExp Q adv) (fun x => (x.2.2.checks.length : ℝ≥0∞)) +
      expectedValue (detExp Q adv) (fun x => (x.2.2.checks.map fun ch => repCost ch.2.2.1).sum) := by
  let sc : Plant → List GoodDigest → Query → ℝ≥0∞ := fun _ _ q => PkE.nS + repCost q
  have h := guessOrRepeat_le_bill sc
    (fun _ _ _ _ _ _ _ => rfl)
    (fun sd sw w0 q hk hc => add_le_add (guessProb_le_nS hk hc q) le_rfl)
    (fun _ _ q => ENNReal.add_ne_top.2 ⟨nS_ne_top, repCost_ne_top q⟩) adv Q
  refine h.trans (le_of_eq ?_)
  rw [← Bgs4.Ext2899.R97.ev_const_mul, ← expectedValue_add]
  congr 1; funext x
  unfold gBill
  dsimp only [sc]
  induction x.2.2.checks with
  | nil => simp
  | cons ch l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
    ring

/-- Expected check count in `detExp Q adv` is at most `Q`. -/
theorem checks_length_le_Q (adv : Adversary Sizes69) (Q : ℕ) :
    expectedValue (detExp Q adv) (fun x => (x.2.2.checks.length : ℝ≥0∞)) ≤ (Q : ℝ≥0∞) := by
  obtain ⟨D, hD⟩ := PkJ.exists_domain Q adv
  unfold detExp
  simp only [expectedValue_bind, expectedValue_pure]
  refine SpikeJ.ev_le_const _ fun w => SpikeJ.ev_le_const _ fun pm => SpikeJ.ev_le_const _ fun raw => ?_
  rw [PkJ.det_law w pm raw Q adv D (hD w pm raw)]
  refine SpikeJ.ev_le_const _ fun g => SpikeJ.ev_le_const _ fun fib => SpikeJ.ev_le_const _ fun T => SpikeJ.ev_le_const _ fun tp => ?_
  have hkept := PkJ.Kept.run w pm raw (PkJ.mergeH (S2795.Budgets.extend D ∅ g) fib T) tp
    (PkJ.prog adv w) 0 0 Q ShrincsGolf.LIFETIME ⟨[], [], []⟩ ⟨Nat.le_refl _, fun _ h => by cases h⟩
  have hlen : (PkJ.runV w pm raw (PkJ.mergeH (S2795.Budgets.extend D ∅ g) fib T) tp
      (PkJ.prog adv w) 0 Q ShrincsGolf.LIFETIME ⟨[], [], []⟩).checks.length ≤ Q := by
    simpa using hkept.1
  exact_mod_cast hlen

/-- Expected total repeat cost over recorded checks is at most `Q * mRep`. -/
theorem repCost_sum_le_Q (adv : Adversary Sizes69) (Q : ℕ) :
    expectedValue (detExp Q adv) (fun x => (x.2.2.checks.map fun ch => repCost ch.2.2.1).sum) ≤
      (Q : ℝ≥0∞) * mRep := by
  have h1 : expectedValue (detExp Q adv) (fun x => (x.2.2.checks.map fun ch => repCost ch.2.2.1).sum) ≤
      expectedValue (detExp Q adv) (fun x => (x.2.2.checks.length : ℝ≥0∞)) * mRep := by
    rw [← expectedValue_mul_const]
    refine expectedValue_mono _ fun x => ?_
    have hs := List.sum_le_card_nsmul (x.2.2.checks.map fun ch => repCost ch.2.2.1) mRep fun y hy => by
      obtain ⟨ch, _, rfl⟩ := List.mem_map.1 hy
      exact repCost_le_mRep ch.2.2.1
    simpa only [List.length_map, nsmul_eq_mul] using hs
  exact h1.trans (mul_le_mul' (checks_length_le_Q adv Q) le_rfl)

/-- **Item 2 (explicit uniform R3 bound)**: `Pr[guessOrRepeat | detExp Q adv] ≤ Q / 2^256 + Q * mRep`. -/
theorem guessOrRepeat_le_Q (adv : Adversary Sizes69) (Q : ℕ) :
    Pr[fun x => J3.guessOrRepeat x.1 x.2.2.checks | detExp Q adv] ≤
      (Q : ℝ≥0∞) / 2 ^ 256 + (Q : ℝ≥0∞) * mRep := by
  refine (guessOrRepeat_le_checks adv Q).trans ?_
  calc repFloor * expectedValue (detExp Q adv) (fun x => (x.2.2.checks.length : ℝ≥0∞))
      ≤ repFloor * (Q : ℝ≥0∞) := mul_le_mul' le_rfl (checks_length_le_Q adv Q)
    _ = (Q : ℝ≥0∞) / 2 ^ 256 + (Q : ℝ≥0∞) * mRep := by
        unfold repFloor; rw [add_mul, fr256_eq_div, mul_comm ((1 : ℝ≥0∞) / 2 ^ 256), mul_one_div, mul_comm mRep]

/-- **Item 2 (sharp R3 split for zero-double-counting survival)**: splits `Pr[guessOrRepeat]`
into `Σ basePrice` (paying both `baseGuess` and `repCost` inside `SpikeJ.J` alongside `Output`)
plus the tiny `HalfBad` surcharge. -/
theorem guessOrRepeat_le_split (adv : Adversary Sizes69) (Q : ℕ) :
    Pr[fun x => J3.guessOrRepeat x.1 x.2.2.checks | detExp Q adv] ≤
      expectedValue (detExp Q adv) (fun x => (x.2.2.checks.map fun ch => basePrice x.1 ch.2.2.1).sum) +
      expectedValue (detExp Q adv) (fun x => (x.2.2.checks.map fun ch => halfBadCharge ch.1).sum) := by
  let sc : Plant → List GoodDigest → Query → ℝ≥0∞ := fun w sd q => basePrice w q + halfBadCharge sd
  have h := guessOrRepeat_le_bill sc
    (fun sd sw w0 w _ q hs => by dsimp only [sc]; rw [basePrice_seen hs q])
    (fun sd sw w0 q hk hc => guessProb_add_repCost_le hk hc q)
    (fun w sd q => ENNReal.add_ne_top.2 ⟨basePrice_ne_top w q, halfBadCharge_ne_top sd⟩)
    adv Q
  refine h.trans (le_of_eq ?_)
  rw [← expectedValue_add]
  congr 1; funext x
  unfold gBill
  dsimp only [sc]
  induction x.2.2.checks with
  | nil => simp
  | cons ch l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- Explicit 3-way split separating `baseGuess`, `HalfBad` surcharge, and `repCost`. -/
theorem guessOrRepeat_le_split_rep (adv : Adversary Sizes69) (Q : ℕ) :
    Pr[fun x => J3.guessOrRepeat x.1 x.2.2.checks | detExp Q adv] ≤
      expectedValue (detExp Q adv) (fun x => (x.2.2.checks.map fun ch => baseGuess x.1 ch.2.2.1).sum) +
      expectedValue (detExp Q adv) (fun x => (x.2.2.checks.map fun ch => halfBadCharge ch.1).sum) +
      expectedValue (detExp Q adv) (fun x => (x.2.2.checks.map fun ch => repCost ch.2.2.1).sum) := by
  refine (guessOrRepeat_le_split adv Q).trans (le_of_eq ?_)
  rw [add_right_comm]
  congr 1
  rw [← expectedValue_add]
  congr 1; funext x
  unfold basePrice
  induction x.2.2.checks with
  | nil => simp
  | cons ch l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

end ShrincsGolfCandidate.J4

-- Modified 2026-12-18 by Kasimir for paired history and actual rank decisions.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.J3Outputs
set_option debug.skipKernelTC true

/-! The guess floor and fresh-answer bound for one physical read.
Only the root asymmetry uses the half surcharge. -/

namespace ShrincsGolfCandidate.J4
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
local notation "cE" => PkE.circuitCharge
open S2795.Red (prfMsgFrame)
open Bgs4.Security.WaveD.Kernel (fr fr_add fr_le_fr)
open scoped ENNReal

theorem guess_indep_ans (w : Plant) (sd : List PairedVerify.Item) (sw : Words) (q : Query) (y y' : BitVec 256) :
    J3.Guess w (sd, sw, q, y) ↔ J3.Guess w (sd, sw, q, y') := Iff.rfl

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

/-- `halfEvent` guess surcharge on a single check (at most `cE / 2 * ind (halfEvent sd)`). -/
noncomputable def halfBadCharge (sd : List PairedVerify.Item) : ℝ≥0∞ := by
  classical exact if halfEvent sd then PkE.nC else 0

theorem halfBadCharge_ne_top (sd : List PairedVerify.Item) : halfBadCharge sd ≠ ⊤ := by
  classical
  unfold halfBadCharge
  split_ifs; exacts [nC_ne_top, ENNReal.zero_ne_top]

theorem halfBadCharge_le_surcharge (sd : List PairedVerify.Item) : halfBadCharge sd ≤ cE * surcharge sd := by
  classical
  unfold halfBadCharge surcharge
  by_cases h : halfEvent sd
  · rw [if_pos h, if_pos h, mul_add, mul_one_div]
    exact nC_le_cE_half.trans le_self_add
  · rw [if_neg h]; exact bot_le

theorem nodeGuess_seen {sd : List PairedVerify.Item} {sw : Words} {w0 w : Plant}
    (h : Seen sd sw w0 w) (c : NodeCall) : nodeGuess w c = nodeGuess w0 c := by
  have fix : c.t.up.isSome → (pairA w.vals (w.sr c.t) c.t).isSome =
      (pairA w0.vals (w0.sr c.t) c.t).isSome := by
    intro ht
    obtain ⟨f,hf⟩ := Option.isSome_iff_exists.mp ht
    rw [← up_some hf]; exact h.al f
  unfold nodeGuess
  by_cases hu : c.t.up.isSome
  · simp only [fix hu]
  · simp [hu]

theorem baseGuess_seen {sd : List PairedVerify.Item} {sw : Words} {w0 w : Plant} (h : Seen sd sw w0 w) (q : Query) :
    baseGuess w q = baseGuess w0 q := by
  unfold baseGuess
  cases frame q with
  | some _ => rfl
  | none =>
    cases nodeFrame q with
    | some c => exact nodeGuess_seen h c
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
            | some p => dsimp only [wordGuess]; rw [h.al p.1]
            | none => rfl


noncomputable def siteOut : Site → ℝ≥0∞
  | .bgsGuard _ _ _ st => if st.val = 0 then PkE.n1 else PkE.nC
  | .htLeaf .. => mM
  | _ => PkE.nC

noncomputable def nodeOut (w : Plant) (c : NodeCall) : ℝ≥0∞ :=
  match c.t with
  | .fts _ => if c.k < 3 then PkE.nC else mM
  | .ht .. => if c.t.up.isSome ∧ ¬ (pairA w.vals (w.sr c.t) c.t).isSome then 0 else mM

noncomputable def wordOut (w : Plant) (f : WotsLeaf) : ℝ≥0∞ :=
  if (pairA w.vals (w.sr f.sub) f.sub).isSome then mW else 0

noncomputable def outBound (w : Plant) (q : Query) : ℝ≥0∞ :=
  match frame q with
  | some (s,_) => siteOut s
  | none => match nodeFrame q with
    | some c => nodeOut w c
    | none => match rootFrame q with
      | some _ => 0
      | none => match prfAny q with
        | some _ => 0
        | none => match prfMsgFrame q with
          | some _ => 0
          | none => match wotsFrame q with
            | some (f,_,_,_) => wordOut w f
            | none => PkE.nC

theorem site_output (w : Plant) (s : Site) :
    Pr[fun y => s.output y w | $ᵗ BitVec 256] ≤ siteOut s := by
  cases s with
  | bgsGuard p o x st =>
    simp only [Site.output, siteOut, siteRed]
    split
    · exact J3.Mass.mass_step1 _
    · exact J3.Mass.mass_chain _
  | bgsMerge p r o x =>
    simp only [Site.output, siteOut, siteRed]
    split
    · exact J3.Mass.mergeNodeOf_mass _
    · exact J3.Mass.mass_chain _
  | htLeaf => exact J3.Mass.selected _
  | _ => exact J3.Mass.mass_chain _

theorem node_output (w : Plant) (c : NodeCall) :
    Pr[fun y => HitNode c y w | $ᵗ BitVec 256] ≤ nodeOut w c := by
  unfold HitNode nodeOut
  cases c.t with
  | fts =>
    simp only
    split
    · exact J3.Mass.start _
    · exact J3.Mass.selected _
  | ht =>
    simp only
    split
    · rename_i h
      rw [probEvent_eq_zero_iff.mpr]
      rintro y _ ⟨x,hx,_⟩
      unfold Plant.selected chosenA at hx
      rw [Option.not_isSome_iff_eq_none.mp h.2] at hx
      cases hx
    · exact J3.Mass.selected _

theorem word_output (w : Plant) (raw : CtrTab) (f : WotsLeaf) :
    Pr[fun y => ∃ ds, (wordsOf w.vals w.sr raw).words f = some ds ∧
      decodeU f.l.val (parentCarry w.vals w.sr f) y = some ds | $ᵗ BitVec 256] ≤
      wordOut w f := by
  unfold wordOut
  split
  · cases hw : (wordsOf w.vals w.sr raw).words f with
    | none => simp
    | some ds =>
      simpa only [Option.some.injEq,exists_eq_left'] using
        J3.Mass.mass_mW f.l.isLt (parentCarry w.vals w.sr f) ds
  · rename_i hn
    rw [pairA_some (sub_up f)] at hn
    have he := Option.not_isSome_iff_eq_none.mp hn
    simp [CWords.words,wordsOf,wordU,he]

theorem output_le_outBound (w : Plant) (raw : CtrTab) (q : Query) :
    Pr[J3.Output w raw q | $ᵗ BitVec 256] ≤ outBound w q := by
  unfold J3.Output outBound
  cases frame q with
  | some p => exact site_output w p.1
  | none => cases nodeFrame q with
    | some c => exact node_output w c
    | none => cases rootFrame q with
      | some _ => simp
      | none => cases prfAny q with
        | some _ => simp
        | none => cases prfMsgFrame q with
          | some _ => simp
          | none => cases wotsFrame q with
            | some p => exact word_output w raw p.1
            | none => exact J3.Mass.guard w q

theorem chain_room : PkE.nC + PkE.nC ≤ cE := by
  rw [← two_mul]
  exact le_self_add.trans J8.two_nC_add_mul_le_cE

theorem leaf_room : PkE.nC * PkE.nC + mM ≤ cE := by
  refine (add_le_add nC_sq_le_fr256 le_rfl).trans ?_
  rw [PkE.cE_eq, Leak.mM_eq, fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

theorem seed_room : PkE.nS + PkE.n1 ≤ cE := by
  rw [PkE.cE_eq]; unfold PkE.nS PkE.n1
  repeat rw [fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

theorem start_room : PkE.nP + PkE.nC ≤ cE := by
  rw [PkE.cE_eq]; unfold PkE.nP PkE.nC
  repeat rw [fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

theorem node_room (w : Plant) (c : NodeCall) : nodeGuess w c + nodeOut w c ≤ cE := by
  unfold nodeGuess nodeOut
  cases c.t with
  | fts =>
    simp only
    split
    · exact chain_room
    · rw [zero_add]; exact le_self_add.trans Leak.merkle_sq
  | ht =>
    simp only
    split
    · rw [add_zero]; exact Leak.dead_sq
    · rw [add_comm]; exact Leak.merkle_sq

theorem word_room (w : Plant) (f : WotsLeaf) : wordGuess w f + wordOut w f ≤ cE := by
  unfold wordGuess wordOut
  by_cases hf : (pairA w.vals (w.sr f.sub) f.sub).isSome
  · rw [if_pos hf, if_neg (not_not.mpr hf), add_comm]
    refine (add_le_add le_rfl ?_).trans Leak.wots_sq
    split <;> first | exact le_rfl | exact bot_le
  · rw [if_neg hf, if_pos hf, add_zero]
    split
    · exact bot_le
    · exact Leak.dead_sq

theorem baseGuess_add_outBound_le_cE (w : Plant) (q : Query) :
    baseGuess w q + outBound w q ≤ cE := by
  unfold baseGuess outBound
  cases frame q with
  | some p =>
    obtain ⟨s,xs⟩ := p
    cases s with
    | bgsGuard => simp only [siteOut]; split <;> first | exact seed_room | exact chain_room
    | htF => simp only [siteOut]; split <;> first | exact start_room | exact chain_room
    | htLeaf => exact leaf_room
    | _ => exact chain_room
  | none => cases nodeFrame q with
    | some c => exact node_room w c
    | none => cases rootFrame q with
      | some _ => simp
      | none => cases prfAny q with
        | some _ => simpa only [add_zero] using nS_le_cE
        | none => cases prfMsgFrame q with
          | some _ => simpa only [add_zero] using nS_le_cE
          | none => cases wotsFrame q with
            | some p => exact word_room w p.1
            | none =>
              dsimp only
              split
              · exact chain_room
              · rw [zero_add]; exact nC_le_nS.trans nS_le_cE

end ShrincsGolfCandidate.J4

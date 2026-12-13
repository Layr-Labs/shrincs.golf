import ShrincsGolfCandidate.Match.PkRootWeight
import ShrincsGolfCandidate.Match.J3Bill

namespace ShrincsGolfCandidate.J3

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open PkJ (dK decPrm)
open S2769.Security (covL cE)
open S2795.Red (prfMsgFrame)
open scoped ENNReal

noncomputable def Guess (w : Plant) (ch : Check) : Prop :=
  let q := ch.2.2.1
  match frame q with
  | some (s,xs) => HiddenMatch w.vals ch.1 ch.2.1 s xs
  | none => match nodeFrame q with
    | some c => EarlyNode ch.1 ch.2.1 c w
    | none => match rootFrame q with
      | some _ => False
      | none => match prfAny q with
        | some (k,_) => skSeedOf w.key = k
        | none => match prfMsgFrame q with
          | some (k,_) => skPrfOf w.key = k
          | none => match wotsFrame q with
            | some (f,_,a,b) => EarlyMsg ch.2.1 f q (a,b) w
            | none => match leafFrame q with
              | some (m,x) => ¬ InOpen ch.1 ch.2.1 m.site ∧ x = w.mid m
              | none => False

theorem bad_split (w : Plant) (raw : CtrTab) (ch : Check) :
    ch.bad (wordsOf w.sr raw).words w ↔ Guess w ch ∨ Output w raw ch.2.2.1 ch.2.2.2 := by
  rcases ch with ⟨sd,sw,q,y⟩
  simp only [Check.bad,queryBad,Guess,Output]
  cases frame q with
  | some p => obtain ⟨s,xs⟩ := p; rfl
  | none => cases nodeFrame q with
    | some c => rfl
    | none => cases rootFrame q with
      | some p => simp
      | none => cases prfAny q with
        | some p => rcases p with ⟨k,c⟩; simp
        | none => cases prfMsgFrame q with
          | some p => rcases p with ⟨k,m⟩; simp
          | none => cases wotsFrame q with
            | some p => rcases p with ⟨f,n,a,b⟩; rfl
            | none => cases leafFrame q <;> simp

theorem output_le (w : Plant) (raw : CtrTab) (q : Query) :
    Pr[Output w raw q | ($ᵗ BitVec 256)] ≤ cE := by
  classical
  unfold Output
  cases frame q with
  | some p =>
    rcases p with ⟨s,xs⟩
    exact (PkE.mass_out _ _).trans (le_self_add.trans (PkE.siteOut_room s))
  | none => cases nodeFrame q with
    | some c => exact (PkF.hit_le c w).trans (le_self_add.trans Leak.merkle_sq)
    | none => cases rootFrame q with
      | some p => simp
      | none => cases prfAny q with
        | some p => simp
        | none => cases prfMsgFrame q with
          | some p => simp
          | none => cases wotsFrame q with
            | none => simp
            | some p =>
              obtain ⟨f,n,a,b⟩ := p
              change Pr[fun y => ∃ ds, (wordsOf w.sr raw).words f = some ds ∧ decodeHWotsTarget f.l.val (auth0CarryOf w.vals f) y = some ds | ($ᵗ BitVec 256)] ≤ cE
              cases hw : (wordsOf w.sr raw).words f with
              | none => simp
              | some ds =>
                simpa only [Option.some.injEq,exists_eq_left'] using
                  (PkF.mass_mW f.l.isLt (auth0CarryOf w.vals f) ds).trans (le_self_add.trans Leak.wots_sq)

def guessOrRepeat (w : Plant) (xs : List Check) := (∃ ch ∈ xs, Guess w ch) ∨ RepHit w xs

theorem struck_split (w : Plant) (raw : CtrTab) (st : DetSt) :
    Struck w raw st ↔ outputChecks w raw st.checks ∨ guessOrRepeat w st.checks := by
  simp only [Struck,outputChecks,guessOrRepeat,bad_split]
  grind

theorem output_rate (w : Plant) (raw : CtrTab) : TableRate w raw (outputChecks w raw) cE := by
  classical
  intro st q _ _ _
  refine (probEvent_mono fun y _ hy => ?_).trans (output_le w raw q)
  obtain ⟨hn,ch,hc,hit⟩ := of_decide_eq_true hy
  rcases List.mem_cons.1 hc with rfl | hc
  · exact hit
  · exact (hn ⟨ch,hc,hit⟩).elim

noncomputable def outputHazard : Bound := fun w raw b e => max cE (Ycov (decPrm (dK w raw)) covL (b ++ e))

/-- The Ycov-based bill without any unproved rate hypothesis. The residuals name the events
outside the single-answer and covered-tag hazards. -/
theorem real_output_bill (adv : Adversary Sizes69) (Q N : ℕ) :
    ∃ D : Finset Query, (∀ w pm raw, S2795.Transfer.footprint (detGame w pm raw Q adv) ⊆ D) ∧
      Pr[fun x => Struck x.1 x.2.1 x.2.2 ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] ≤
        (mean adv N fun w raw z => 1 - (1 - outputHazard w raw z.base z.early)^Q) +
        residualMean .tags outputChecks adv Q N D +
        Pr[fun x => guessOrRepeat x.1 x.2.2.checks | detExp Q adv] := by
  obtain ⟨D,hd,bound⟩ := real_tag_bill outputChecks (by simp [outputChecks]) adv Q N outputHazard
    (fun w raw _ _ st q h1 h2 h3 => (output_rate w raw st q h1 h2 h3).trans (le_max_left ..))
    (fun _ _ _ _ => le_max_right ..)
  refine ⟨D,hd,le_trans ?_ (add_le_add bound le_rfl)⟩
  refine le_trans (probEvent_mono fun x _ hx => ?_) (probEvent_or_le _ _ _)
  rcases hx with struck | hidden
  · exact ((struck_split _ _ _).1 struck).imp_left Or.inl
  · exact .inl (.inr hidden)

end ShrincsGolfCandidate.J3

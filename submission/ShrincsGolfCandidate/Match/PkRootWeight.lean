import ShrincsGolfCandidate.Match.PkRoot
import ShrincsGolfCandidate.Match.RedRepDef

/-! The table-call factors are independent of the signer simulation. -/
namespace ShrincsGolfCandidate
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769 S2769.Scheme S2769.Red
open S2795.Red (prfMsgFrame)
open Bgs4.Security.WaveD.Kernel (fr)
open scoped ENNReal

namespace J3
/-- Single-answer output tests in queryBad, in the same decoder order. The two-check
test RepHit is accounted for separately. -/
noncomputable def Output (w : Plant) (raw : CtrTab) (q : Query) (y : BitVec 256) : Prop :=
  match frame q with
  | some (s,_) => s.dbl = false ∧ siteRed s y = labelNode w.vals (.inr s)
  | none => match nodeFrame q with
    | some c => HitNode c y w
    | none => match rootFrame q with
      | some _ => False
      | none => match prfAny q, prfMsgFrame q with
        | none, none => match wotsFrame q with
          | some (f,_,_,_) => ∃ ds, (wordsOf w.sr raw).words f = some ds ∧
              decodeHWotsTarget f.l.val (auth0CarryOf w.vals f) y = some ds
          | none => False
        | _, _ => False

def outputChecks (w : Plant) (raw : CtrTab) (xs : List Check) := ∃ ch ∈ xs, Output w raw ch.2.2.1 ch.2.2.2

end J3

namespace J4
/-- Guess-only per-query charge (outside `HalfBad`), invariant under `Seen`. -/
noncomputable def baseGuess (w : Plant) (q : Query) : ℝ≥0∞ :=
  match frame q with
  | some (s, _) => match s with
    | .bgsGuard _ _ _ st => if st.val = 0 then PkE.nS else PkE.nC
    | .bgsMerge .. | .bgsEdge .. | .bgsNode .. => PkE.nC
    | .htF _ _ _ _ st => if st.val = 0 then PkE.nP else PkE.nC
    | .htLeaf .. => PkE.nC * PkE.nC
  | none => match nodeFrame q with
    | some c => if c.t.up.isSome ∧ ¬ (pairA (w.sr c.t) c.t).isSome then 2 ^ 60 * mG else 2 * mG
    | none => match rootFrame q with
      | some _ => 0
      | none => match prfAny q with
        | some _ => PkE.nS
        | none => match prfMsgFrame q with
          | some _ => PkE.nS
          | none => match wotsFrame q with
            | some (f, _, _, _) => if ¬ (pairA (w.sr f.sub) f.sub).isSome then 2 ^ 60 * mG else 2 * mG
            | none => match leafFrame q with
              | some _ => fr 1 (2 ^ 256)
              | none => 0

end J4

namespace J8
open Classical
open J4 (baseGuess)
/-- Combined fixed-key table-call event: single-query `Output` OR doubled-leaf `RepHit`. -/
def outOrRepChecks (w : Plant) (raw : CtrTab) (checks : List Check) : Prop :=
  J3.outputChecks w raw checks ∨ RepHit w checks

theorem outOrRepChecks_nil (w : Plant) (raw : CtrTab) : ¬ outOrRepChecks w raw [] := by
  simp [outOrRepChecks, J3.outputChecks, RepHit]

/-- Multiplicative credit per unextended doubled-leaf first call: `α = nM = 1/(135·2^120) + 1/2^184`. -/
noncomputable def alphaRep : ℝ≥0∞ := PkE.nM

/-- Multiplicative damping per hitting cached doubled-leaf second call: `β = 1 / 2^60`. -/
noncomputable def betaRep : ℝ≥0∞ := fr 1 (2 ^ 60)

/-- All `(m, y)` recorded from first calls at doubled leaves. -/
noncomputable def firstSetAll (checks : List Check) : Finset (MidN × BitVec 256) :=
  (checks.filterMap repFirstStep).toFinset

/-- All `(m, x)` recorded from second calls at doubled leaves. -/
noncomputable def midDomAll (checks : List Check) : Finset (MidN × BitVec 256) :=
  (checks.filterMap fun ch => leafFrame ch.2.2.1).toFinset

/-- All `(m, x)` with `x ≠ w.mid m` whose recorded second call hits the leaf target of `m`. -/
noncomputable def hitMidAll (w : Plant) (checks : List Check) : Finset (MidN × BitVec 256) :=
  (checks.filterMap fun ch =>
    match leafFrame ch.2.2.1 with
    | some (m, x) =>
        if x ≠ w.mid m ∧ siteRed m.site ch.2.2.2 = labelNode w.vals (.inr m.site) then
          some (m, x)
        else none
    | none => none).toFinset

/-- Unextended distinct first-call answers `(m, y)` (neither `w.mid m` nor yet queried at stage 2). -/
noncomputable def unextAll (w : Plant) (checks : List Check) : Finset (MidN × BitVec 256) :=
  (firstSetAll checks).filter fun p => p.2 ≠ w.mid p.1 ∧ p ∉ midDomAll checks

/-- Raw multiplicative weight `(1 - α)^u * (1 - β)^k`. -/
noncomputable def rawWeight (w : Plant) (checks : List Check) : ℝ≥0∞ :=
  (1 - alphaRep) ^ (unextAll w checks).card * (1 - betaRep) ^ (hitMidAll w checks).card

/-- State weight for `GoodW`: `0` once struck by `outOrRepChecks`, else `rawWeight`. -/
noncomputable def repWeight (w : Plant) (raw : CtrTab) (checks : List Check) : ℝ≥0∞ :=
  if outOrRepChecks w raw checks then 0 else rawWeight w checks

theorem mem_firstSetAll {checks : List Check} {p : MidN × BitVec 256} :
    p ∈ firstSetAll checks ↔ ∃ ch ∈ checks, repFirstStep ch = some p := by
  simp [firstSetAll]

theorem mem_midDomAll {checks : List Check} {p : MidN × BitVec 256} :
    p ∈ midDomAll checks ↔ ∃ ch ∈ checks, leafFrame ch.2.2.1 = some p := by
  simp [midDomAll]

theorem mem_hitMidAll {w : Plant} {checks : List Check} {m : MidN} {x : BitVec 256} :
    (m, x) ∈ hitMidAll w checks ↔
      ∃ ch ∈ checks, leafFrame ch.2.2.1 = some (m, x) ∧
        x ≠ w.mid m ∧ siteRed m.site ch.2.2.2 = labelNode w.vals (.inr m.site) := by
  unfold hitMidAll
  rw [List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨ch, hch, h⟩
    cases hl : leafFrame ch.2.2.1 with
    | none => rw [hl] at h; cases h
    | some p =>
      rcases p with ⟨m', x'⟩
      rw [hl] at h
      dsimp only at h
      split_ifs at h with hp
      cases h
      exact ⟨ch, hch, hl, hp.1, hp.2⟩
  · rintro ⟨ch, hch, hl, hne, hhit⟩
    exact ⟨ch, hch, by rw [hl]; dsimp only; rw [if_pos ⟨hne, hhit⟩]⟩

theorem mem_unextAll {w : Plant} {checks : List Check} {p : MidN × BitVec 256} :
    p ∈ unextAll w checks ↔ p ∈ firstSetAll checks ∧ p.2 ≠ w.mid p.1 ∧ p ∉ midDomAll checks := by
  simp [unextAll]

theorem rawWeight_le_one (w : Plant) (checks : List Check) : rawWeight w checks ≤ 1 := by
  unfold rawWeight
  exact (mul_le_mul' (pow_le_one₀ (by simp) tsub_le_self) (pow_le_one₀ (by simp) tsub_le_self)).trans (by simp)

theorem repWeight_le_one (w : Plant) (raw : CtrTab) (checks : List Check) :
    repWeight w raw checks ≤ 1 := by
  unfold repWeight
  split_ifs
  · exact bot_le
  · exact rawWeight_le_one w checks

theorem repWeight_nil (w : Plant) (raw : CtrTab) : repWeight w raw [] = 1 := by
  unfold repWeight rawWeight unextAll firstSetAll hitMidAll
  rw [if_neg (outOrRepChecks_nil w raw)]
  simp


def outOrRepOrPkChecks (w : Plant) (raw : CtrTab) (xs : List Check) :=
  outOrRepChecks w raw xs ∨ RootHit w xs

noncomputable def repPkWeight (w : Plant) (raw : CtrTab) (xs : List Check) : ℝ≥0∞ :=
  repWeight w raw xs * rootWeight w xs

theorem repPkWeight_le_one (w : Plant) (raw : CtrTab) (xs : List Check) :
    repPkWeight w raw xs ≤ 1 :=
  (mul_le_mul' (repWeight_le_one w raw xs) (rootWeight_le_one w xs)).trans (by simp)

theorem repPkWeight_nil (w : Plant) (raw : CtrTab) : repPkWeight w raw [] = 1 := by
  rw [repPkWeight, repWeight_nil, rootWeight_nil, mul_one]

theorem rootStage_price (w : Plant) (raw : CtrTab) {q : Query} {k : PkChain.ChainQuery}
    (hs : rootStage q = some k) :
    baseGuess w q = 0 ∧ frame q = none ∧ leafFrame q = none ∧ ∀ y, ¬ J3.Output w raw q y := by
  cases hr : rootRepFrame q with
  | some p =>
    obtain ⟨a,b,c,d,e,f,g⟩ := rootRep_apart hr
    simp [baseGuess, J3.Output, a,b,c,d,e,f,g]
  | none =>
    cases ht : rootFrame q with
    | none => simp [rootStage, hr, ht] at hs
    | some p =>
      have a : frame q = none := by
        by_contra hn
        have := (PkACD.frames_apart q).1 (Option.isSome_iff_ne_none.2 hn)
        rw [ht] at this; cases this.2.1
      have b : nodeFrame q = none := by
        by_contra hn
        have := (PkACD.frames_apart q).2.1 (Option.isSome_iff_ne_none.2 hn)
        rw [ht] at this; cases this.1
      have e : leafFrame q = none := Option.eq_none_iff_forall_ne_some.2 fun _ hl => by
        rw [(PkACD.leafFrame_apart hl).2.2.1] at ht; cases ht
      simp [baseGuess, J3.Output, a,b,ht,e]

theorem rootStage_stable (w : Plant) (raw : CtrTab) (xs : List Check) (sd : List GoodDigest)
    (sw : Words) {q : Query} {k : PkChain.ChainQuery} (hs : rootStage q = some k) (y : BitVec 256) :
    outOrRepChecks w raw ((sd, sw, q, y) :: xs) = outOrRepChecks w raw xs ∧
    repWeight w raw ((sd, sw, q, y) :: xs) = repWeight w raw xs := by
  obtain ⟨-,hf,hl,ho⟩ := rootStage_price w raw hs
  have hn : repFirstStep (sd, sw, q, y) = none := by simp [repFirstStep, hf]
  have e : outOrRepChecks w raw ((sd, sw, q, y) :: xs) = outOrRepChecks w raw xs := by
    simp [outOrRepChecks, J3.outputChecks, RepHit, ho, hn, hl]
  refine ⟨e, ?_⟩
  simp only [repWeight, e, rawWeight, unextAll, firstSetAll, midDomAll, hitMidAll,
    List.filterMap_cons, hn, hl]
  rfl

open PkChain in
theorem repPkWeight_step_cons (w : Plant) (raw : CtrTab) (xs : List Check) (sd : List GoodDigest)
    (sw : Words) (q : Query) (hf : ¬ ∃ ch ∈ xs, ch.2.2.1 = q) {h : ℝ≥0∞}
    (hh : h ≠ ⊤) (hc : S2769.Security.cE ≤ PkE.nS + h) (hg : baseGuess w q ≤ PkE.nS)
    (other : ∀ sv ≤ 1, baseGuess w q + sv * (repWeight w raw xs * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if decide (¬ outOrRepChecks w raw xs ∧ outOrRepChecks w raw ((sd,sw,q,y) :: xs))
        then 0 else repWeight w raw ((sd,sw,q,y) :: xs)))
    (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    baseGuess w q + sv * (repPkWeight w raw xs * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if decide (¬ outOrRepOrPkChecks w raw xs ∧ outOrRepOrPkChecks w raw ((sd,sw,q,y) :: xs))
        then 0 else repPkWeight w raw ((sd,sw,q,y) :: xs)) := by
  cases hs : rootStage q with
  | none =>
    have H := prodWeight_step_other (repWeight w raw) (outOrRepChecks w raw) (rootSpec w)
      hg xs (chainStateOf xs) ($ᵗ BitVec 256) (fun y => (sd,sw,q,y) :: xs)
      _ (fun _ => rfl) other sv hsv
    simpa only [repPkWeight, rootWeight, outOrRepOrPkChecks, RootHit, chainStateOf, hs,
      decide_eq_true_eq] using H
  | some k =>
    have he := rootStage_stable w raw xs sd sw hs
    have H := prodWeight_step_pk (repWeight w raw) (outOrRepChecks w raw) (repWeight_le_one w raw)
      (fun l hl => by rw [repWeight, if_pos hl]) (rootSpec w) hh hc xs (chainStateOf xs)
      k (root_fresh hs hf) zero_le_gCap sv hsv
    rw [(rootStage_price w raw hs).1]
    simpa only [repPkWeight, rootWeight, outOrRepOrPkChecks, RootHit, chainStateOf, hs,
      decide_eq_true_eq, fun y => (he y).1, fun y => (he y).2] using H

theorem outOrRepOrPkChecks_nil (w : Plant) (raw : CtrTab) : ¬ outOrRepOrPkChecks w raw [] := by
  simp [outOrRepOrPkChecks, outOrRepChecks_nil, RootHit, PkChain.ChainHit, chainStateOf, PkChain.ChainState.init]

open S2769.SaltCore
open S2795.Red (Within within_bind within_hQuery decodeBy_eq decodeBy_none)
open S2795.Wire (queryTag_wireHRep)
theorem rootHit_of_recorded_chain (w : Plant) (raw : CtrTab) (xs : List Check)
    (sd : List GoodDigest) (sw : Words) (h : Hash) (p : Node × Node)
    (hc : ∀ ch ∈ xs, ch.2.2.2 = h ch.2.2.1)
    (hq : Within h (fun q => (openAns w raw sd sw q).isSome ∨ (hMsgFrameM q).isSome ∨
      ∃ ch ∈ xs, ch.2.2.1 = q) (pkChainM p))
    (hit : evalWithAnswerFn h (pkChainM p) = w.pk) (hne : p ≠ rootPair w.sr) :
    RootHit w xs := by
  have rep (j : Fin 2) (x : BitVec 256)
      (hq' : (openAns w raw sd sw (rootRepQuery j x)).isSome ∨ (hMsgFrameM (rootRepQuery j x)).isSome ∨
        ∃ ch ∈ xs, ch.2.2.1 = rootRepQuery j x) : RootKnown w xs (rootRepQuery j x) := by
    rcases hq' with ho | hm | hm
    · rw [openAns_rootRep] at ho
      split_ifs at ho with he
      · exact .inr (.inl ⟨j, by rw [he]⟩)
      · cases ho
    · obtain ⟨_,e⟩ := Option.isSome_iff_exists.mp hm
      have t := queryTag_of_hMsgFrameM e
      rw [rootRepQuery, queryTag_wireHRep] at t
      exact absurd t (by decide)
    · exact .inr (.inr hm)
  refine rootHit_of_chain w xs h p hc ?_ hit hne
  simp only [pkChainM, within_bind, within_hQuery, S2795.Scheme.evalWithAnswerFn_hQuery] at hq ⊢
  refine ⟨?_, rep 0 _ hq.2.1, rep 1 _ hq.2.2.1, by simp [Within]⟩
  have hr : rootFrame (rootQuery p.1 p.2) = some p :=
    decodeBy_eq (f := fun a : Node × Node => rootQuery a.1 a.2) (a := p)
      (fun _ _ _ _ e => Prod.ext_iff.2 (PkACD.rootQuery_inj e)) trivial
  rcases hq.1 with ho | hm | hm
  · obtain ⟨-,ha,-⟩ := rootStage_price w raw (rootStage_zero p)
    change (openAns w raw sd sw (rootQuery p.1 p.2)).isSome at ho
    simp [openAns, ha, hr, hne, show nodeFrame (rootQuery p.1 p.2) = none by
      exact decodeBy_none fun c hc' e => PkACD.root_ne_node _ _ hc' e] at ho
  · obtain ⟨_,e⟩ := Option.isSome_iff_exists.mp hm
    have t := queryTag_of_hMsgFrameM e
    have tt := PkACD.queryTag_root p.1 p.2
    exact absurd (tt.symm.trans t) (by decide)
  · exact .inr (.inr hm)

end J8
end ShrincsGolfCandidate

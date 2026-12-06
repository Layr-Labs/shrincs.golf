import ShrincsGolfCandidate.Cubic3S.Security.LocalizeCanon

/-!
# Cubic3S Track S1: Honest Evaluation under `AgreesOnCircuit` (`LocalizeHonest.lean`)

`eval_ftsSignM_honest`, `eval_htLayerSignM_honest`, `eval_keygenIdeal_honest`,
`eval_signIdealPlain_honest`, `eval_signIdeal_honest`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Localize

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Wire
open ShrincsGolfCandidate.Cubic3S.Scheme
open ShrincsGolfCandidate.Cubic3S.Security.CoverGT
open ShrincsGolfCandidate.Cubic3S.Security.Circuit
open ShrincsGolfCandidate.Cubic3S.Security.Disclosed
open ShrincsGolfCandidate.Lib.BudgetsInfra
open ShrincsGolfCandidate.Lib.FiniteTable (hQuery)

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-! ### 2. Honest Evaluation under `AgreesOnCircuit` -/

theorem eval_ftsGuardChainM_termLeaf_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin HT_INST) (who : Fin W_FULL) (leaf : Fin 4) :
    ∀ steps start (hbound : start + steps ≤ CAPS_TERM_2),
      evalWithAnswerFn h (ftsGuardChainM pos.val S_TERM 2 who.val leaf.val true start steps
        (labelNode v (ftsTermLeafLabel pos who leaf start (by omega)))) =
      labelNode v (ftsTermLeafLabel pos who leaf (start + steps) hbound) := by
  intro steps
  induction steps with
  | zero => intro start _; simp [ftsGuardChainM]
  | succ steps ih =>
    intro start hbound
    simp only [ftsGuardChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    let stFin : Fin CAPS_TERM_2 := ⟨start, by omega⟩
    have hq : wireFtsGuard pos.val S_TERM 2 who.val leaf.val start
        (labelNode v (ftsTermLeafLabel pos who leaf start (by omega))) =
        canonicalQuery v (.ftsTermLeafGuard pos who leaf stFin) := rfl
    rw [hq, hag.site]
    have hred : ftsGuardRed true start (v.av (.ftsTermLeafGuard pos who leaf stFin)) =
        labelNode v (ftsTermLeafLabel pos who leaf (start + 1) (by omega)) := by
      simp [ftsGuardRed, ftsTermLeafLabel, labelNode, siteRed, stFin]
    rw [hred]
    have := ih (start + 1) (by omega)
    simp only [show start + 1 + steps = start + (steps + 1) by omega] at this
    exact this

theorem eval_ftsGuardChainM_termEdge_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin HT_INST) (who : Fin W_FULL) (j : Fin L_TERM)
    (idx : Fin (2 ^ (j.val + 1))) :
    ∀ steps start (hbound : start + steps ≤ termCap j.val),
      evalWithAnswerFn h (ftsGuardChainM pos.val S_TERM j.val who.val idx.val false start steps
        (labelNode v (ftsTermEdgeLabel pos who j idx start (by omega)))) =
      labelNode v (ftsTermEdgeLabel pos who j idx (start + steps) hbound) := by
  intro steps
  induction steps with
  | zero => intro start _; simp [ftsGuardChainM]
  | succ steps ih =>
    intro start hbound
    simp only [ftsGuardChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    let stFin : Fin (termCap j.val) := ⟨start, by omega⟩
    have hq : wireFtsGuard pos.val S_TERM j.val who.val idx.val start
        (labelNode v (ftsTermEdgeLabel pos who j idx start (by omega))) =
        canonicalQuery v (.ftsTermEdgeGuard pos who j idx stFin) := rfl
    rw [hq, hag.site]
    have hred : ftsGuardRed false start (v.av (.ftsTermEdgeGuard pos who j idx stFin)) =
        labelNode v (ftsTermEdgeLabel pos who j idx (start + 1) (by omega)) := by
      simp [ftsGuardRed, ftsTermEdgeLabel, labelNode, siteRed, stFin]
    rw [hred]
    have := ih (start + 1) (by omega)
    simp only [show start + 1 + steps = start + (steps + 1) by omega] at this
    exact this

theorem eval_ftsGuardChainM_midEdge_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin HT_INST) (s : Fin R_MID)
    (who : Fin (ftsRowWidth s.val)) (j : Fin L_MID) (idx : Fin (2 ^ (j.val + 1))) :
    ∀ steps start (hbound : start + steps ≤ midPhysCap j.val),
      evalWithAnswerFn h (ftsGuardChainM pos.val s.val j.val who.val idx.val false start steps
        (labelNode v (ftsMidEdgeLabel pos s who j idx start (by omega)))) =
      labelNode v (ftsMidEdgeLabel pos s who j idx (start + steps) hbound) := by
  intro steps
  induction steps with
  | zero => intro start _; simp [ftsGuardChainM]
  | succ steps ih =>
    intro start hbound
    simp only [ftsGuardChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    let stFin : Fin (midPhysCap j.val) := ⟨start, by omega⟩
    have hq : wireFtsGuard pos.val s.val j.val who.val idx.val start
        (labelNode v (ftsMidEdgeLabel pos s who j idx start (by omega))) =
        canonicalQuery v (.ftsMidEdgeGuard pos s who j idx stFin) := rfl
    rw [hq, hag.site]
    have hred : ftsGuardRed false start (v.av (.ftsMidEdgeGuard pos s who j idx stFin)) =
        labelNode v (ftsMidEdgeLabel pos s who j idx (start + 1) (by omega)) := by
      simp [ftsGuardRed, ftsMidEdgeLabel, labelNode, siteRed, stFin]
    rw [hred]
    have := ih (start + 1) (by omega)
    simp only [show start + 1 + steps = start + (steps + 1) by omega] at this
    exact this

theorem eval_wotsChainM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (ci : Fin (htL l.val)) :
    ∀ steps start (hbound : start + steps ≤ htMaxStep l.val ci.val),
      evalWithAnswerFn h (wotsChainM l.val tree.val leaf.val ci.val start steps
        (labelNode v (htChainLabel l tree leaf ci start (by omega)))) =
      labelNode v (htChainLabel l tree leaf ci (start + steps) hbound) := by
  intro steps
  induction steps with
  | zero => intro start _; simp [wotsChainM]
  | succ steps ih =>
    intro start hbound
    simp only [wotsChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    let stFin : Fin (htMaxStep l.val ci.val) := ⟨start, by omega⟩
    have hq : wireWotsChain l.val tree.val leaf.val ci.val start
        (labelNode v (htChainLabel l tree leaf ci start (by omega))) =
        canonicalQuery v (.htF l tree leaf ci stFin) := rfl
    rw [hq, hag.site]
    have hred : wotsChainRed start (v.av (.htF l tree leaf ci stFin)) =
        labelNode v (htChainLabel l tree leaf ci (start + 1) (by omega)) := by
      simp [wotsChainRed, htChainLabel, labelNode, siteRed, stFin]
    rw [hred]
    have := ih (start + 1) (by omega)
    simp only [show start + 1 + steps = start + (steps + 1) by omega] at this
    exact this

theorem eval_ftsTermOwnerM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin HT_INST) (who : Fin W_FULL)
    (targetLeaf : Option (Fin 4)) (cw : Cw3) (hcw : termCwValid cw) :
    evalWithAnswerFn h (ftsTermOwnerM skSeed pos.val who.val (targetLeaf.map Fin.val) cw) =
      (labelNode v (.inr (.ftsTermNode pos who ⟨0, by decide⟩ ⟨0, by decide⟩)),
       targetLeaf.map fun tl =>
         (labelNode v (ftsTermLeafLabel pos who tl (CAPS_TERM_2 - cw 2) (Nat.sub_le _ _)),
          labelNode v (ftsTermEdgeLabel pos who ⟨1, by decide⟩
            ⟨siblingIdx tl.val, siblingIdx_lt_pow (by decide) tl.isLt⟩ (CAPS_TERM_1 - cw 1) (Nat.sub_le _ _)),
          labelNode v (ftsTermEdgeLabel pos who ⟨0, by decide⟩
            ⟨siblingIdx (tl.val / 2), siblingIdx_lt_pow (by decide) (by have := tl.isLt; change _ < 2; omega)⟩
            (CAPS_TERM_0 - cw 0) (Nat.sub_le _ _)))) := by
  have hc0 : cw 0 ≤ CAPS_TERM_0 := hcw.1
  have hc1 : cw 1 ≤ CAPS_TERM_1 := hcw.2.1
  have hc2 : cw 2 ≤ CAPS_TERM_2 := hcw.2.2.1
  have hleaf : ∀ (lf : Fin 4) (k : Nat), lf.val = k →
      evalWithAnswerFn h (ftsGuardWithSave pos.val S_TERM 2 who.val k CAPS_TERM_2 true
        (if Option.map Fin.val targetLeaf = some k then some (cw 2) else none)
        (seedNode (v.sv (.fts pos who lf)))) =
      (labelNode v (ftsTermLeafLabel pos who lf CAPS_TERM_2 le_rfl),
       if Option.map Fin.val targetLeaf = some k then
         some (labelNode v (ftsTermLeafLabel pos who lf (CAPS_TERM_2 - cw 2) (Nat.sub_le _ _)))
       else none) := by
    intro lf k hk
    subst hk
    have hsd : seedNode (v.sv (.fts pos who lf)) =
        labelNode v (ftsTermLeafLabel pos who lf 0 (Nat.zero_le _)) := rfl
    by_cases ht : Option.map Fin.val targetLeaf = some lf.val
    · rw [if_pos ht, if_pos ht]
      simp only [ftsGuardWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      have h1 := eval_ftsGuardChainM_termLeaf_honest hag pos who lf (CAPS_TERM_2 - cw 2) 0 (by omega)
      have h2 := eval_ftsGuardChainM_termLeaf_honest hag pos who lf (cw 2) (CAPS_TERM_2 - cw 2) (by omega)
      simp only [Nat.zero_add] at h1
      simp only [Nat.sub_add_cancel hc2] at h2
      rw [hsd, h1, h2]
    · rw [if_neg ht, if_neg ht]
      simp only [ftsGuardWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      have h1 := eval_ftsGuardChainM_termLeaf_honest hag pos who lf CAPS_TERM_2 0 (by omega)
      simp only [Nat.zero_add] at h1
      rw [hsd, h1]
  have hlhash : ∀ (lf : Fin 4) (k : Nat), lf.val = k →
      h (wireFtsLeaf pos.val who.val k (labelNode v (ftsTermLeafLabel pos who lf CAPS_TERM_2 le_rfl))) =
        v.av (.ftsTermLeaf pos who lf) := by
    intro lf k hk
    subst hk
    have : wireFtsLeaf pos.val who.val lf.val (labelNode v (ftsTermLeafLabel pos who lf CAPS_TERM_2 le_rfl)) =
        canonicalQuery v (.ftsTermLeaf pos who lf) := rfl
    rw [this, hag.site]
  have hmerge : ∀ (j : Fin L_TERM) (pidx : Fin (2 ^ j.val)) (jn pn cap : Nat), j.val = jn → pidx.val = pn →
      termCap j.val = cap → ∀ (saveSib : Option (Nat × Nat)), (∀ sib d, saveSib = some (sib, d) → d ≤ cap) →
      ∀ (L R : Node),
      L = labelNode v (ftsTermEdgeLabel pos who j
        ⟨2 * pidx.val, by have := pidx.isLt; rw [pow_succ]; omega⟩ 0 (Nat.zero_le _)) →
      R = labelNode v (ftsTermEdgeLabel pos who j
        ⟨2 * pidx.val + 1, by have := pidx.isLt; rw [pow_succ]; omega⟩ 0 (Nat.zero_le _)) →
      evalWithAnswerFn h (ftsMergePairM pos.val S_TERM jn who.val pn cap false saveSib L R) =
        (labelNode v (.inr (.ftsTermNode pos who j pidx)),
         ((saveSib.bind fun p => if 2 * pn = p.1 then some p.2 else none).map fun d =>
            labelNode v (ftsTermEdgeLabel pos who j
              ⟨2 * pidx.val, by have := pidx.isLt; rw [pow_succ]; omega⟩
              (termCap j.val - d) (Nat.sub_le _ _))).or
         ((saveSib.bind fun p => if 2 * pn + 1 = p.1 then some p.2 else none).map fun d =>
            labelNode v (ftsTermEdgeLabel pos who j
              ⟨2 * pidx.val + 1, by have := pidx.isLt; rw [pow_succ]; omega⟩
              (termCap j.val - d) (Nat.sub_le _ _)))) := by
    intro j pidx jn pn cap hjn hpn hcap saveSib hle L R hL hR
    subst hjn hpn hcap hL hR
    have hcl : 2 * pidx.val < 2 ^ (j.val + 1) := by have := pidx.isLt; rw [pow_succ]; omega
    have hcr : 2 * pidx.val + 1 < 2 ^ (j.val + 1) := by have := pidx.isLt; rw [pow_succ]; omega
    have hedge : ∀ (idx : Fin (2 ^ (j.val + 1))) (n : Nat), idx.val = n → ∀ (sd : Option Nat),
        (∀ d, sd = some d → d ≤ termCap j.val) →
        evalWithAnswerFn h (ftsGuardWithSave pos.val S_TERM j.val who.val n (termCap j.val) false sd
          (labelNode v (ftsTermEdgeLabel pos who j idx 0 (Nat.zero_le _)))) =
        (labelNode v (ftsTermEdgeLabel pos who j idx (termCap j.val) le_rfl),
         sd.map fun d => labelNode v (ftsTermEdgeLabel pos who j idx (termCap j.val - d) (Nat.sub_le _ _))) := by
      intro idx n hn sd hsd
      subst hn
      cases sd with
      | none =>
        simp only [ftsGuardWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Option.map_none]
        have h1 := eval_ftsGuardChainM_termEdge_honest hag pos who j idx (termCap j.val) 0 (by omega)
        simp only [Nat.zero_add] at h1
        rw [h1]
      | some d =>
        have hd := hsd d rfl
        simp only [ftsGuardWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Option.map_some]
        have h1 := eval_ftsGuardChainM_termEdge_honest hag pos who j idx (termCap j.val - d) 0 (by omega)
        have h2 := eval_ftsGuardChainM_termEdge_honest hag pos who j idx d (termCap j.val - d) (by omega)
        simp only [Nat.zero_add] at h1
        simp only [Nat.sub_add_cancel hd] at h2
        rw [h1, h2]
    have hq : wireFtsNode pos.val S_TERM j.val who.val pidx.val
        (labelNode v (ftsTermEdgeLabel pos who j ⟨2 * pidx.val, hcl⟩ (termCap j.val) le_rfl))
        (labelNode v (ftsTermEdgeLabel pos who j ⟨2 * pidx.val + 1, hcr⟩ (termCap j.val) le_rfl)) =
        canonicalQuery v (.ftsTermNode pos who j pidx) := by
      simp only [canonicalQuery, siteQuery, parents, List.map_cons, List.map_nil,
        List.getD_cons_zero, List.getD_cons_succ]
      have hfl : ∀ (m : Nat) (hm : m ≤ termCap j.val) (hpos : 0 < m),
          ftsTermEdgeLabel pos who j ⟨2 * pidx.val, hcl⟩ m hm =
            .inr (.ftsTermEdgeGuard pos who j ⟨2 * pidx.val, hcl⟩ ⟨m - 1, by omega⟩) := by
        intro m _ hpos; cases m with | zero => omega | succ k => rfl
      have hfr : ∀ (m : Nat) (hm : m ≤ termCap j.val) (hpos : 0 < m),
          ftsTermEdgeLabel pos who j ⟨2 * pidx.val + 1, hcr⟩ m hm =
            .inr (.ftsTermEdgeGuard pos who j ⟨2 * pidx.val + 1, hcr⟩ ⟨m - 1, by omega⟩) := by
        intro m _ hpos; cases m with | zero => omega | succ k => rfl
      rw [hfl (termCap j.val) le_rfl (termCap_pos j.val), hfr (termCap j.val) le_rfl (termCap_pos j.val)]
    unfold ftsMergePairM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, Bool.false_eq_true,
      ↓reduceIte]
    rw [hedge ⟨2 * pidx.val, hcl⟩ (2 * pidx.val) rfl, hedge ⟨2 * pidx.val + 1, hcr⟩ (2 * pidx.val + 1) rfl]
    all_goals first
      | (intro d hd
         cases saveSib with
         | none => cases hd
         | some p =>
           dsimp only at hd
           split at hd
           · cases hd; exact hle p.1 p.2 rfl
           · cases hd)
      | (dsimp only
         rw [hq, hag.site]
         cases saveSib with
         | none => rfl
         | some p => obtain ⟨a, b⟩ := p; rfl)
  have hprf0 : h (wireFtsPrf pos.val who.val 0 skSeed) =
      packPrfPair (v.sv (.fts pos who ⟨0, by decide⟩)) (v.sv (.fts pos who ⟨1, by decide⟩)) :=
    hag.prfFts pos who ⟨0, by decide⟩
  have hprf1 : h (wireFtsPrf pos.val who.val 1 skSeed) =
      packPrfPair (v.sv (.fts pos who ⟨2, by decide⟩)) (v.sv (.fts pos who ⟨3, by decide⟩)) :=
    hag.prfFts pos who ⟨1, by decide⟩
  have hle1 : ∀ sib d, ((targetLeaf.map Fin.val).map fun tl => (tl ^^^ 1, cw 1)) = some (sib, d) →
      d ≤ CAPS_TERM_1 := by
    intro sib d hd
    cases targetLeaf with
    | none => cases hd
    | some tl => simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd; rw [← hd.2]; exact hc1
  have hle0 : ∀ sib d, ((targetLeaf.map Fin.val).map fun tl => ((tl / 2) ^^^ 1, cw 0)) = some (sib, d) →
      d ≤ CAPS_TERM_0 := by
    intro sib d hd
    cases targetLeaf with
    | none => cases hd
    | some tl => simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd; rw [← hd.2]; exact hc0
  unfold ftsTermOwnerM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, hprf0, hprf1, packPrfPair_lo, packPrfPair_hi]
  rw [hleaf ⟨0, by decide⟩ 0 rfl, hleaf ⟨1, by decide⟩ 1 rfl, hleaf ⟨2, by decide⟩ 2 rfl,
    hleaf ⟨3, by decide⟩ 3 rfl]
  dsimp only
  rw [hlhash ⟨0, by decide⟩ 0 rfl, hlhash ⟨1, by decide⟩ 1 rfl, hlhash ⟨2, by decide⟩ 2 rfl,
    hlhash ⟨3, by decide⟩ 3 rfl]
  rw [hmerge ⟨1, by decide⟩ ⟨0, by decide⟩ 1 0 CAPS_TERM_1 rfl rfl rfl _ hle1
      (chainNodeOf (v.av (.ftsTermLeaf pos who ⟨0, by decide⟩)))
      (chainNodeOf (v.av (.ftsTermLeaf pos who ⟨1, by decide⟩))) rfl rfl,
    hmerge ⟨1, by decide⟩ ⟨1, by decide⟩ 1 1 CAPS_TERM_1 rfl rfl rfl _ hle1
      (chainNodeOf (v.av (.ftsTermLeaf pos who ⟨2, by decide⟩)))
      (chainNodeOf (v.av (.ftsTermLeaf pos who ⟨3, by decide⟩))) rfl rfl]
  dsimp only
  rw [hmerge ⟨0, by decide⟩ ⟨0, by decide⟩ 0 0 CAPS_TERM_0 rfl rfl rfl _ hle0
      (labelNode v (.inr (.ftsTermNode pos who ⟨1, by decide⟩ ⟨0, by decide⟩)))
      (labelNode v (.inr (.ftsTermNode pos who ⟨1, by decide⟩ ⟨1, by decide⟩))) rfl rfl]
  dsimp only
  have hx0 : (0 : Nat) ^^^ 1 = 1 := by decide
  have hx1 : (1 : Nat) ^^^ 1 = 0 := by decide
  have hx2 : (2 : Nat) ^^^ 1 = 3 := by decide
  have hx3 : (3 : Nat) ^^^ 1 = 2 := by decide
  cases targetLeaf with
  | none => simp [evalWithAnswerFn_pure]
  | some tl =>
    fin_cases tl <;>
      (simp [evalWithAnswerFn_pure, siblingIdx, termCap, hx0, hx1, hx2, hx3] <;> rfl)

theorem eval_ftsTermRowM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (gd : HMsgOut) :
    evalWithAnswerFn h (ftsTermRowM skSeed gd.pos.val (ftsTermOwner gd).val (ftsTermLeaf gd).val (ftsTermCw gd)) =
      ((List.finRange (ftsRowWidth S_TERM)).map fun w =>
          labelNode v (.inr (ftsOwnerRootSite gd.pos S_TERM w.val w.isLt)),
       (canonFtsS1 v gd, (canonFtsTermEdges v gd).getD 0 0, (canonFtsTermEdges v gd).getD 1 0)) := by
  have hcw := decodeTermCw_valid gd.termRank
  have hgo : ∀ (rem : Nat) (hrem : rem ≤ W_FULL) (acc : List Node) (saved : Node × Node × Node),
      evalWithAnswerFn h (ftsTermRowGo skSeed gd.pos.val (ftsTermOwner gd).val (ftsTermLeaf gd).val (ftsTermCw gd) rem acc saved) =
        (acc.reverse ++ (List.range' (W_FULL - rem) rem).map fun w =>
            if hw : w < W_FULL then labelNode v (.inr (.ftsTermNode gd.pos ⟨w, hw⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)) else 0,
         if W_FULL - rem ≤ (ftsTermOwner gd).val then
           (canonFtsS1 v gd, (canonFtsTermEdges v gd).getD 0 0, (canonFtsTermEdges v gd).getD 1 0)
         else saved) := by
    intro rem
    induction rem with
    | zero =>
      intro _ acc saved
      have hlt := (ftsTermOwner gd).isLt
      simp only [ftsTermRowGo, evalWithAnswerFn_pure, List.range'_zero, List.map_nil, List.append_nil,
        Nat.sub_zero, show ¬ W_FULL ≤ (ftsTermOwner gd).val by omega, ↓reduceIte]
    | succ rem ih =>
      intro hrem acc saved
      let w := W_FULL - (rem + 1)
      have hw : w < W_FULL := by dsimp [w]; unfold W_FULL at *; omega
      simp only [ftsTermRowGo, evalWithAnswerFn_bind]
      have hopt : (if w = (ftsTermOwner gd).val then some (ftsTermLeaf gd).val else none) =
          (if w = (ftsTermOwner gd).val then some (ftsTermLeaf gd) else none).map Fin.val := by
        split_ifs <;> rfl
      rw [hopt, eval_ftsTermOwnerM_honest hag gd.pos ⟨w, hw⟩ _ (ftsTermCw gd) hcw]
      rw [ih (by omega)]
      have hrev : (labelNode v (.inr (.ftsTermNode gd.pos ⟨w, hw⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)) :: acc).reverse ++
          (List.range' (W_FULL - rem) rem).map (fun x =>
            if hx : x < W_FULL then labelNode v (.inr (.ftsTermNode gd.pos ⟨x, hx⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)) else 0) =
          acc.reverse ++ (List.range' w (rem + 1)).map (fun x =>
            if hx : x < W_FULL then labelNode v (.inr (.ftsTermNode gd.pos ⟨x, hx⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)) else 0) := by
        rw [List.reverse_cons, List.append_assoc, List.range'_succ, List.map_cons,
          show w + 1 = W_FULL - rem by dsimp [w]; omega, dif_pos hw]
        simp
      refine Prod.ext hrev ?_
      by_cases hweq : w = (ftsTermOwner gd).val
      · have hle' : W_FULL - (rem + 1) ≤ (ftsTermOwner gd).val := by dsimp only [w] at hweq; omega
        simp only [hweq, ↓reduceIte, Option.map_some,
          show ¬ W_FULL - rem ≤ (ftsTermOwner gd).val by dsimp only [w] at hweq; omega]
        first
          | rfl
          | (rw [if_pos hle']; rfl)
      · simp only [hweq, ↓reduceIte, Option.map_none]
        have hiff : (W_FULL - rem ≤ (ftsTermOwner gd).val) ↔ (w ≤ (ftsTermOwner gd).val) := by
          dsimp [w] at hweq ⊢; omega
        by_cases hle : W_FULL - rem ≤ (ftsTermOwner gd).val
        · rw [if_pos hle, if_pos (hiff.mp hle)]
        · rw [if_neg hle, if_neg (mt hiff.mpr hle)]
  unfold ftsTermRowM
  rw [hgo W_FULL le_rfl [] (0, 0, 0)]
  simp only [List.reverse_nil, List.nil_append, Nat.sub_self, Nat.zero_le, ↓reduceIte]
  refine Prod.ext ?_ rfl
  apply List.ext_getElem (by simp [ftsRowWidth, S_TERM, W_FULL])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range', List.getElem_finRange, Nat.zero_add, Nat.one_mul]
  have hi : i < W_FULL := by simpa [ftsRowWidth, S_TERM, W_FULL] using h2
  rw [dif_pos hi]
  simp [ftsOwnerRootSite, S_TERM, R_MID]; rfl

theorem eval_ftsMidOwnerM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin HT_INST) (s : Fin R_MID)
    (who : Fin (ftsRowWidth s.val)) (src : List Node)
    (hsrc : ∀ (c : Fin (ftsRowWidth (s.val + 1))),
      src.getD c.val 0 = labelNode v (.inr (ftsOwnerRootSite pos (s.val + 1) c.val c.isLt)))
    (targetLeaf : Option (Fin 8)) (cw : Cw3) (hcw : midCwValid cw) :
    evalWithAnswerFn h (ftsMidOwnerM pos.val s.val who.val src (targetLeaf.map Fin.val) cw) =
      (labelNode v (.inr (.ftsMidNode pos s who ⟨0, by decide⟩ ⟨0, by decide⟩)),
       targetLeaf.map fun tl =>
         (labelNode v (ftsMidEdgeLabel pos s who ⟨2, by decide⟩
            ⟨siblingIdx tl.val, siblingIdx_lt_pow (by decide) tl.isLt⟩ (PHYS_MID_2 - cw 2) (Nat.sub_le _ _)),
          labelNode v (ftsMidEdgeLabel pos s who ⟨1, by decide⟩
            ⟨siblingIdx (tl.val / 2), siblingIdx_lt_pow (by decide) (by have := tl.isLt; change _ < 4; omega)⟩
            (PHYS_MID_1 - cw 1) (Nat.sub_le _ _)),
          labelNode v (ftsMidEdgeLabel pos s who ⟨0, by decide⟩
            ⟨siblingIdx (tl.val / 4), siblingIdx_lt_pow (by decide) (by have := tl.isLt; change _ < 2; omega)⟩
            (PHYS_MID_0 - cw 0) (Nat.sub_le _ _)))) := by
  have hc0 : cw 0 ≤ PHYS_MID_0 := hcw.1
  have hc1 : cw 1 ≤ PHYS_MID_1 := hcw.2.1
  have hc2 : cw 2 ≤ PHYS_MID_2 := le_trans hcw.2.2.1 (by decide)
  have hmerge : ∀ (j : Fin L_MID) (pidx : Fin (2 ^ j.val)) (jn pn cap : Nat), j.val = jn → pidx.val = pn →
      midPhysCap j.val = cap → ∀ (isRoot : Bool), isRoot = decide (s.val = 0 ∧ j.val = 0) →
      ∀ (saveSib : Option (Nat × Nat)), (∀ sib d, saveSib = some (sib, d) → d ≤ cap) →
      ∀ (L R : Node),
      L = labelNode v (ftsMidEdgeLabel pos s who j
        ⟨2 * pidx.val, by have := pidx.isLt; rw [pow_succ]; omega⟩ 0 (Nat.zero_le _)) →
      R = labelNode v (ftsMidEdgeLabel pos s who j
        ⟨2 * pidx.val + 1, by have := pidx.isLt; rw [pow_succ]; omega⟩ 0 (Nat.zero_le _)) →
      evalWithAnswerFn h (ftsMergePairM pos.val s.val jn who.val pn cap isRoot saveSib L R) =
        (labelNode v (.inr (.ftsMidNode pos s who j pidx)),
         ((saveSib.bind fun p => if 2 * pn = p.1 then some p.2 else none).map fun d =>
            labelNode v (ftsMidEdgeLabel pos s who j
              ⟨2 * pidx.val, by have := pidx.isLt; rw [pow_succ]; omega⟩
              (midPhysCap j.val - d) (Nat.sub_le _ _))).or
         ((saveSib.bind fun p => if 2 * pn + 1 = p.1 then some p.2 else none).map fun d =>
            labelNode v (ftsMidEdgeLabel pos s who j
              ⟨2 * pidx.val + 1, by have := pidx.isLt; rw [pow_succ]; omega⟩
              (midPhysCap j.val - d) (Nat.sub_le _ _)))) := by
    intro j pidx jn pn cap hjn hpn hcap isRoot hroot saveSib hle L R hL hR
    subst hjn hpn hcap hroot hL hR
    have hcl : 2 * pidx.val < 2 ^ (j.val + 1) := by have := pidx.isLt; rw [pow_succ]; omega
    have hcr : 2 * pidx.val + 1 < 2 ^ (j.val + 1) := by have := pidx.isLt; rw [pow_succ]; omega
    have hedge : ∀ (idx : Fin (2 ^ (j.val + 1))) (n : Nat), idx.val = n → ∀ (sd : Option Nat),
        (∀ d, sd = some d → d ≤ midPhysCap j.val) →
        evalWithAnswerFn h (ftsGuardWithSave pos.val s.val j.val who.val n (midPhysCap j.val) false sd
          (labelNode v (ftsMidEdgeLabel pos s who j idx 0 (Nat.zero_le _)))) =
        (labelNode v (ftsMidEdgeLabel pos s who j idx (midPhysCap j.val) le_rfl),
         sd.map fun d => labelNode v (ftsMidEdgeLabel pos s who j idx (midPhysCap j.val - d) (Nat.sub_le _ _))) := by
      intro idx n hn sd hsd
      subst hn
      cases sd with
      | none =>
        simp only [ftsGuardWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Option.map_none]
        have h1 := eval_ftsGuardChainM_midEdge_honest hag pos s who j idx (midPhysCap j.val) 0 (by omega)
        simp only [Nat.zero_add] at h1
        rw [h1]
      | some d =>
        have hd := hsd d rfl
        simp only [ftsGuardWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Option.map_some]
        have h1 := eval_ftsGuardChainM_midEdge_honest hag pos s who j idx (midPhysCap j.val - d) 0 (by omega)
        have h2 := eval_ftsGuardChainM_midEdge_honest hag pos s who j idx d (midPhysCap j.val - d) (by omega)
        simp only [Nat.zero_add] at h1
        simp only [Nat.sub_add_cancel hd] at h2
        rw [h1, h2]
    have hq : wireFtsNode pos.val s.val j.val who.val pidx.val
        (labelNode v (ftsMidEdgeLabel pos s who j ⟨2 * pidx.val, hcl⟩ (midPhysCap j.val) le_rfl))
        (labelNode v (ftsMidEdgeLabel pos s who j ⟨2 * pidx.val + 1, hcr⟩ (midPhysCap j.val) le_rfl)) =
        canonicalQuery v (.ftsMidNode pos s who j pidx) := by
      simp only [canonicalQuery, siteQuery, parents, List.map_cons, List.map_nil,
        List.getD_cons_zero, List.getD_cons_succ]
      have hfl : ∀ (m : Nat) (hm : m ≤ midPhysCap j.val) (hpos : 0 < m),
          ftsMidEdgeLabel pos s who j ⟨2 * pidx.val, hcl⟩ m hm =
            .inr (.ftsMidEdgeGuard pos s who j ⟨2 * pidx.val, hcl⟩ ⟨m - 1, by omega⟩) := by
        intro m _ hpos; cases m with | zero => omega | succ k => rfl
      have hfr : ∀ (m : Nat) (hm : m ≤ midPhysCap j.val) (hpos : 0 < m),
          ftsMidEdgeLabel pos s who j ⟨2 * pidx.val + 1, hcr⟩ m hm =
            .inr (.ftsMidEdgeGuard pos s who j ⟨2 * pidx.val + 1, hcr⟩ ⟨m - 1, by omega⟩) := by
        intro m _ hpos; cases m with | zero => omega | succ k => rfl
      rw [hfl (midPhysCap j.val) le_rfl (midPhysCap_pos j.val), hfr (midPhysCap j.val) le_rfl (midPhysCap_pos j.val)]
    unfold ftsMergePairM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
    rw [hedge ⟨2 * pidx.val, hcl⟩ (2 * pidx.val) rfl, hedge ⟨2 * pidx.val + 1, hcr⟩ (2 * pidx.val + 1) rfl]
    all_goals first
      | (intro d hd
         cases saveSib with
         | none => cases hd
         | some p =>
           dsimp only at hd
           split at hd
           · cases hd; exact hle p.1 p.2 rfl
           · cases hd)
      | (dsimp only
         rw [hq, hag.site]
         refine Prod.ext ?_ ?_
         · by_cases hc : s.val = 0 ∧ j.val = 0
           · simp [labelNode, siteRed, hc]
           · simp [labelNode, siteRed, hc]
         · cases saveSib with
           | none => rfl
           | some p => obtain ⟨a, b⟩ := p; rfl)
  have hcEq : ∀ (k : Fin 8) (n : Nat), k.val = n →
      src.getD ((who.val * 8 + n) % W_FULL) 0 =
        labelNode v (ftsMidEdgeLabel pos s who ⟨2, by decide⟩ k 0 (Nat.zero_le _)) := by
    intro k n hn
    subst hn
    rw [childOwner_eq_mod_full s.isLt who.isLt k.isLt]
    simpa [ftsMidEdgeLabel] using hsrc ⟨childOwner s.val who.val k.val, childOwner_lt _ _ _⟩
  have hle2 : ∀ sib d, ((targetLeaf.map Fin.val).map fun tl => (tl ^^^ 1, cw 2)) = some (sib, d) →
      d ≤ PHYS_MID_2 := by
    intro sib d hd
    cases targetLeaf with
    | none => cases hd
    | some tl => simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd; rw [← hd.2]; exact hc2
  have hle1 : ∀ sib d, ((targetLeaf.map Fin.val).map fun tl => ((tl / 2) ^^^ 1, cw 1)) = some (sib, d) →
      d ≤ PHYS_MID_1 := by
    intro sib d hd
    cases targetLeaf with
    | none => cases hd
    | some tl => simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd; rw [← hd.2]; exact hc1
  have hle0 : ∀ sib d, ((targetLeaf.map Fin.val).map fun tl => ((tl / 4) ^^^ 1, cw 0)) = some (sib, d) →
      d ≤ PHYS_MID_0 := by
    intro sib d hd
    cases targetLeaf with
    | none => cases hd
    | some tl => simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd; rw [← hd.2]; exact hc0
  have hr2 : false = decide (s.val = 0 ∧ (2 : Nat) = 0) := by simp
  have hr1 : false = decide (s.val = 0 ∧ (1 : Nat) = 0) := by simp
  have hr0 : decide (s.val = 0) = decide (s.val = 0 ∧ (0 : Nat) = 0) := by simp
  unfold ftsMidOwnerM
  simp only [evalWithAnswerFn_bind]
  rw [hmerge ⟨2, by decide⟩ ⟨0, by decide⟩ 2 0 PHYS_MID_2 rfl rfl rfl false hr2 _ hle2
      (src.getD ((who.val * 8 + 0) % W_FULL) 0) (src.getD ((who.val * 8 + 1) % W_FULL) 0)
      (hcEq ⟨0, by decide⟩ 0 rfl) (hcEq ⟨1, by decide⟩ 1 rfl),
    hmerge ⟨2, by decide⟩ ⟨1, by decide⟩ 2 1 PHYS_MID_2 rfl rfl rfl false hr2 _ hle2
      (src.getD ((who.val * 8 + 2) % W_FULL) 0) (src.getD ((who.val * 8 + 3) % W_FULL) 0)
      (hcEq ⟨2, by decide⟩ 2 rfl) (hcEq ⟨3, by decide⟩ 3 rfl),
    hmerge ⟨2, by decide⟩ ⟨2, by decide⟩ 2 2 PHYS_MID_2 rfl rfl rfl false hr2 _ hle2
      (src.getD ((who.val * 8 + 4) % W_FULL) 0) (src.getD ((who.val * 8 + 5) % W_FULL) 0)
      (hcEq ⟨4, by decide⟩ 4 rfl) (hcEq ⟨5, by decide⟩ 5 rfl),
    hmerge ⟨2, by decide⟩ ⟨3, by decide⟩ 2 3 PHYS_MID_2 rfl rfl rfl false hr2 _ hle2
      (src.getD ((who.val * 8 + 6) % W_FULL) 0) (src.getD ((who.val * 8 + 7) % W_FULL) 0)
      (hcEq ⟨6, by decide⟩ 6 rfl) (hcEq ⟨7, by decide⟩ 7 rfl)]
  dsimp only
  rw [hmerge ⟨1, by decide⟩ ⟨0, by decide⟩ 1 0 PHYS_MID_1 rfl rfl rfl false hr1 _ hle1
      (labelNode v (.inr (.ftsMidNode pos s who ⟨2, by decide⟩ ⟨0, by decide⟩)))
      (labelNode v (.inr (.ftsMidNode pos s who ⟨2, by decide⟩ ⟨1, by decide⟩))) rfl rfl,
    hmerge ⟨1, by decide⟩ ⟨1, by decide⟩ 1 1 PHYS_MID_1 rfl rfl rfl false hr1 _ hle1
      (labelNode v (.inr (.ftsMidNode pos s who ⟨2, by decide⟩ ⟨2, by decide⟩)))
      (labelNode v (.inr (.ftsMidNode pos s who ⟨2, by decide⟩ ⟨3, by decide⟩))) rfl rfl]
  dsimp only
  rw [hmerge ⟨0, by decide⟩ ⟨0, by decide⟩ 0 0 PHYS_MID_0 rfl rfl rfl (decide (s.val = 0)) hr0 _ hle0
      (labelNode v (.inr (.ftsMidNode pos s who ⟨1, by decide⟩ ⟨0, by decide⟩)))
      (labelNode v (.inr (.ftsMidNode pos s who ⟨1, by decide⟩ ⟨1, by decide⟩))) rfl rfl]
  dsimp only
  have hx0 : (0 : Nat) ^^^ 1 = 1 := by decide
  have hx1 : (1 : Nat) ^^^ 1 = 0 := by decide
  have hx2 : (2 : Nat) ^^^ 1 = 3 := by decide
  have hx3 : (3 : Nat) ^^^ 1 = 2 := by decide
  have hx4 : (4 : Nat) ^^^ 1 = 5 := by decide
  have hx5 : (5 : Nat) ^^^ 1 = 4 := by decide
  have hx6 : (6 : Nat) ^^^ 1 = 7 := by decide
  have hx7 : (7 : Nat) ^^^ 1 = 6 := by decide
  cases targetLeaf with
  | none => simp [evalWithAnswerFn_pure]
  | some tl =>
    fin_cases tl <;>
      (simp [evalWithAnswerFn_pure, siblingIdx, midPhysCap, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7] <;> rfl)

theorem eval_ftsMidRowM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (gd : HMsgOut) (s : Fin R_MID) (src : List Node)
    (hsrc : ∀ (c : Fin (ftsRowWidth (s.val + 1))),
      src.getD c.val 0 = labelNode v (.inr (ftsOwnerRootSite gd.pos (s.val + 1) c.val c.isLt))) :
    evalWithAnswerFn h (ftsMidRowM gd.pos.val s.val (ftsMidOwner gd s).val (ftsMidLeaf gd s).val src (ftsMidCw gd s)) =
      ((List.finRange (ftsRowWidth s.val)).map fun w =>
          labelNode v (.inr (ftsOwnerRootSite gd.pos s.val w.val w.isLt)),
       ((canonFtsMidRow v gd s).getD 0 0, (canonFtsMidRow v gd s).getD 1 0, (canonFtsMidRow v gd s).getD 2 0)) := by
  have hcw := decodeMidCw_valid (gd.midRanks s)
  let W := ftsRowWidth s.val
  have hgo : ∀ (rem : Nat) (hrem : rem ≤ W) (acc : List Node) (saved : Node × Node × Node),
      evalWithAnswerFn h (ftsMidRowGo gd.pos.val s.val W (ftsMidOwner gd s).val (ftsMidLeaf gd s).val src (ftsMidCw gd s) rem acc saved) =
        (acc.reverse ++ (List.range' (W - rem) rem).map fun w =>
            if hw : w < W then labelNode v (.inr (.ftsMidNode gd.pos s ⟨w, hw⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)) else 0,
         if W - rem ≤ (ftsMidOwner gd s).val then
           ((canonFtsMidRow v gd s).getD 0 0, (canonFtsMidRow v gd s).getD 1 0, (canonFtsMidRow v gd s).getD 2 0)
         else saved) := by
    intro rem
    induction rem with
    | zero =>
      intro _ acc saved
      have hlt := (ftsMidOwner gd s).isLt
      simp only [ftsMidRowGo, evalWithAnswerFn_pure, List.range'_zero, List.map_nil, List.append_nil,
        Nat.sub_zero, show ¬ W ≤ (ftsMidOwner gd s).val by dsimp [W]; omega, ↓reduceIte]
    | succ rem ih =>
      intro hrem acc saved
      let w := W - (rem + 1)
      have hw : w < W := by dsimp [w]; omega
      simp only [ftsMidRowGo, evalWithAnswerFn_bind]
      have hopt : (if w = (ftsMidOwner gd s).val then some (ftsMidLeaf gd s).val else none) =
          (if w = (ftsMidOwner gd s).val then some (ftsMidLeaf gd s) else none).map Fin.val := by
        split_ifs <;> rfl
      rw [hopt, eval_ftsMidOwnerM_honest hag gd.pos s ⟨w, hw⟩ src hsrc _ (ftsMidCw gd s) hcw]
      rw [ih (by omega)]
      have hrev : (labelNode v (.inr (.ftsMidNode gd.pos s ⟨w, hw⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)) :: acc).reverse ++
          (List.range' (W - rem) rem).map (fun x =>
            if hx : x < W then labelNode v (.inr (.ftsMidNode gd.pos s ⟨x, hx⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)) else 0) =
          acc.reverse ++ (List.range' w (rem + 1)).map (fun x =>
            if hx : x < W then labelNode v (.inr (.ftsMidNode gd.pos s ⟨x, hx⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)) else 0) := by
        rw [List.reverse_cons, List.append_assoc, List.range'_succ, List.map_cons,
          show w + 1 = W - rem by dsimp [w]; omega, dif_pos hw]
        simp
      refine Prod.ext hrev ?_
      by_cases hweq : w = (ftsMidOwner gd s).val
      · have hle' : W - (rem + 1) ≤ (ftsMidOwner gd s).val := by dsimp only [w] at hweq; omega
        simp only [hweq, ↓reduceIte, Option.map_some,
          show ¬ W - rem ≤ (ftsMidOwner gd s).val by dsimp only [w] at hweq; omega]
        first
          | rfl
          | (rw [if_pos hle']; rfl)
      · simp only [hweq, ↓reduceIte, Option.map_none]
        have hiff : (W - rem ≤ (ftsMidOwner gd s).val) ↔ (w ≤ (ftsMidOwner gd s).val) := by
          dsimp [w] at hweq ⊢; omega
        by_cases hle : W - rem ≤ (ftsMidOwner gd s).val
        · rw [if_pos hle, if_pos (hiff.mp hle)]
        · rw [if_neg hle, if_neg (mt hiff.mpr hle)]
  unfold ftsMidRowM
  rw [hgo W le_rfl [] (0, 0, 0)]
  simp only [List.reverse_nil, List.nil_append, Nat.sub_self, Nat.zero_le, ↓reduceIte]
  refine Prod.ext ?_ rfl
  apply List.ext_getElem (by simp [W])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range', List.getElem_finRange, Nat.zero_add, Nat.one_mul]
  have hi : i < W := by simpa [W] using h2
  rw [dif_pos hi]
  simp [ftsOwnerRootSite, s.isLt]

theorem eval_ftsUpperSignM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (gd : HMsgOut) (lvl0 : List Node)
    (hlvl0 : lvl0 = (List.finRange (ftsRowWidth 0)).map fun w =>
      labelNode v (.inr (ftsOwnerRootSite gd.pos 0 w.val w.isLt))) :
    evalWithAnswerFn h (ftsUpperSignM gd.pos.val (ftsUIdx gd).val lvl0) =
      (forestChildren v gd.pos, canonFtsUpperAuth v gd) := by
  have h0 : ∀ (k : Fin 8), lvl0.getD k.val 0 =
      labelNode v (.inr (ftsUpperSite gd.pos 0 k.val (by decide) (by simpa [U_TOP] using k.isLt))) := by
    intro k; rw [hlvl0]; fin_cases k <;> rfl
  have hu := (ftsUIdx gd).isLt
  have ha : ∀ (i : Fin 4),
      h (wireFtsNode gd.pos.val S_UPPER 0 0 i.val
          (lvl0.getD (2 * i.val) 0) (lvl0.getD (2 * i.val + 1) 0)) =
        v.av (.ftsUpper gd.pos ⟨0, by decide⟩ i) := by
    intro i
    have hq : wireFtsNode gd.pos.val S_UPPER 0 0 i.val
        (lvl0.getD (2 * i.val) 0) (lvl0.getD (2 * i.val + 1) 0) =
        canonicalQuery v (.ftsUpper gd.pos ⟨0, by decide⟩ i) := by
      have h1 := h0 ⟨2 * i.val, by have := i.isLt; omega⟩
      have h2 := h0 ⟨2 * i.val + 1, by have := i.isLt; omega⟩
      dsimp only at h1 h2
      rw [h1, h2]; rfl
    rw [hq, hag.site]
  have hb : ∀ (i : Fin 2),
      h (wireFtsNode gd.pos.val S_UPPER 1 0 i.val
          (merkleNodeOf (v.av (.ftsUpper gd.pos ⟨0, by decide⟩ ⟨2 * i.val, by have := i.isLt; show 2 * i.val < 4; omega⟩)))
          (merkleNodeOf (v.av (.ftsUpper gd.pos ⟨0, by decide⟩ ⟨2 * i.val + 1, by have := i.isLt; show 2 * i.val + 1 < 4; omega⟩)))) =
        v.av (.ftsUpper gd.pos ⟨1, by decide⟩ i) := by
    intro i
    have hq : wireFtsNode gd.pos.val S_UPPER 1 0 i.val
        (merkleNodeOf (v.av (.ftsUpper gd.pos ⟨0, by decide⟩ ⟨2 * i.val, by have := i.isLt; show 2 * i.val < 4; omega⟩)))
        (merkleNodeOf (v.av (.ftsUpper gd.pos ⟨0, by decide⟩ ⟨2 * i.val + 1, by have := i.isLt; show 2 * i.val + 1 < 4; omega⟩))) =
        canonicalQuery v (.ftsUpper gd.pos ⟨1, by decide⟩ i) := rfl
    rw [hq, hag.site]
  unfold ftsUpperSignM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
  have ha0 : h (wireFtsNode gd.pos.val S_UPPER 0 0 0 (lvl0.getD 0 0) (lvl0.getD 1 0)) =
      v.av (.ftsUpper gd.pos ⟨0, by decide⟩ ⟨0, by decide⟩) := ha ⟨0, by decide⟩
  have ha1 : h (wireFtsNode gd.pos.val S_UPPER 0 0 1 (lvl0.getD 2 0) (lvl0.getD 3 0)) =
      v.av (.ftsUpper gd.pos ⟨0, by decide⟩ ⟨1, by decide⟩) := ha ⟨1, by decide⟩
  have ha2 : h (wireFtsNode gd.pos.val S_UPPER 0 0 2 (lvl0.getD 4 0) (lvl0.getD 5 0)) =
      v.av (.ftsUpper gd.pos ⟨0, by decide⟩ ⟨2, by decide⟩) := ha ⟨2, by decide⟩
  have ha3 : h (wireFtsNode gd.pos.val S_UPPER 0 0 3 (lvl0.getD 6 0) (lvl0.getD 7 0)) =
      v.av (.ftsUpper gd.pos ⟨0, by decide⟩ ⟨3, by decide⟩) := ha ⟨3, by decide⟩
  have hb0 : h (wireFtsNode gd.pos.val S_UPPER 1 0 0
      (merkleNodeOf (v.av (.ftsUpper gd.pos ⟨0, by decide⟩ ⟨0, by decide⟩)))
      (merkleNodeOf (v.av (.ftsUpper gd.pos ⟨0, by decide⟩ ⟨1, by decide⟩)))) =
      v.av (.ftsUpper gd.pos ⟨1, by decide⟩ ⟨0, by decide⟩) := hb ⟨0, by decide⟩
  have hb1 : h (wireFtsNode gd.pos.val S_UPPER 1 0 1
      (merkleNodeOf (v.av (.ftsUpper gd.pos ⟨0, by decide⟩ ⟨2, by decide⟩)))
      (merkleNodeOf (v.av (.ftsUpper gd.pos ⟨0, by decide⟩ ⟨3, by decide⟩)))) =
      v.av (.ftsUpper gd.pos ⟨1, by decide⟩ ⟨1, by decide⟩) := hb ⟨1, by decide⟩
  rw [ha0, ha1, ha2, ha3, hb0, hb1]
  refine Prod.ext rfl ?_
  dsimp only
  unfold canonFtsUpperAuth
  have hu8 : (ftsUIdx gd).val < 8 := by unfold O_TOP at hu; exact hu
  have h0' : ∀ (n : Nat) (hn : n < 8), lvl0.getD n 0 = labelNode v (.inr (ftsUpperSite gd.pos 0 n (by decide) hn)) :=
    fun n hn => h0 ⟨n, hn⟩
  have hxor : ∀ n : Nat, n ^^^ 1 = siblingIdx n := fun n => (siblingIdx_eq_xor_one n).symm
  have hcases : (ftsUIdx gd).val = 0 ∨ (ftsUIdx gd).val = 1 ∨ (ftsUIdx gd).val = 2 ∨ (ftsUIdx gd).val = 3 ∨
      (ftsUIdx gd).val = 4 ∨ (ftsUIdx gd).val = 5 ∨ (ftsUIdx gd).val = 6 ∨ (ftsUIdx gd).val = 7 := by omega
  rcases hcases with hu' | hu' | hu' | hu' | hu' | hu' | hu' | hu' <;>
    (simp only [hxor, hu', siblingIdx, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub,
       Nat.zero_ne_one, one_ne_zero, ↓reduceIte,
       h0' 0 (by decide), h0' 1 (by decide), h0' 2 (by decide), h0' 3 (by decide),
       h0' 4 (by decide), h0' 5 (by decide), h0' 6 (by decide), h0' 7 (by decide)]; rfl)

theorem eval_ftsSignM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (gd : HMsgOut) :
    evalWithAnswerFn h (ftsSignM skSeed gd) =
      (forestChildren v gd.pos, canonFtsS1 v gd, canonFtsChains v gd, canonFtsUpperAuth v gd) := by
  have hmid : ∀ (rem : Nat) (hrem : rem ≤ R_MID) (src saved : List Node),
      src = (List.finRange (ftsRowWidth rem)).map (fun c =>
        labelNode v (.inr (ftsOwnerRootSite gd.pos rem c.val c.isLt))) →
      evalWithAnswerFn h (ftsMidRowsGo gd rem src saved) =
        ((List.finRange (ftsRowWidth 0)).map fun w =>
            labelNode v (.inr (ftsOwnerRootSite gd.pos 0 w.val w.isLt)),
         saved ++ ((List.finRange rem).map fun step =>
            canonFtsMidRow v gd ⟨rem - 1 - step.val, by omega⟩).flatten) := by
    intro rem
    induction rem with
    | zero =>
      intro _ src saved hsrc
      simp only [ftsMidRowsGo, evalWithAnswerFn_pure, hsrc, List.finRange_zero, List.map_nil,
        List.flatten_nil, List.append_nil]
    | succ rem ih =>
      intro hrem src saved hsrc
      let sFin : Fin R_MID := ⟨rem, by omega⟩
      have hstep : ftsMidStep gd.path53.toNat rem = ((ftsMidLeaf gd sFin).val, (ftsMidOwner gd sFin).val) :=
        ftsMidStep_eq gd sFin
      have hsrcGet : ∀ (c : Fin (ftsRowWidth (sFin.val + 1))),
          src.getD c.val 0 = labelNode v (.inr (ftsOwnerRootSite gd.pos (sFin.val + 1) c.val c.isLt)) := by
        intro c
        rw [hsrc, List.getD_eq_getElem?_getD, List.getElem?_map, loc_getElem?_finRange (by exact c.isLt)]
        rfl
      have hrow : evalWithAnswerFn h (ftsMidRowM gd.pos.val rem (ftsMidOwner gd sFin).val (ftsMidLeaf gd sFin).val
            src (decodeMidCw (gd.midRanks ⟨rem, by omega⟩))) =
          ((List.finRange (ftsRowWidth rem)).map fun w =>
              labelNode v (.inr (ftsOwnerRootSite gd.pos rem w.val w.isLt)),
           ((canonFtsMidRow v gd sFin).getD 0 0, (canonFtsMidRow v gd sFin).getD 1 0,
            (canonFtsMidRow v gd sFin).getD 2 0)) :=
        eval_ftsMidRowM_honest hag gd sFin src hsrcGet
      simp only [ftsMidRowsGo, evalWithAnswerFn_bind, hstep, show rem < R_MID by omega, ↓reduceDIte]
      rw [hrow]
      dsimp only
      rw [ih (by omega) _ _ rfl]
      refine Prod.ext rfl ?_
      dsimp only
      rw [List.append_assoc]
      congr 1
      have htri : [(canonFtsMidRow v gd sFin).getD 0 0, (canonFtsMidRow v gd sFin).getD 1 0,
          (canonFtsMidRow v gd sFin).getD 2 0] = canonFtsMidRow v gd sFin := rfl
      rw [htri]
      rw [List.finRange_succ, List.map_cons, List.flatten_cons, List.map_map]
      refine congrArg₂ (· ++ ·) ?_ (congrArg List.flatten ?_)
      · congr 1
      · apply List.map_congr_left
        intro step _
        simp only [Function.comp_apply, Fin.val_succ]
        congr 1; exact Fin.ext (by dsimp only; omega)
  unfold ftsSignM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  have htr := eval_ftsTermRowM_honest hag gd
  unfold ftsTermLeaf ftsTermOwner ftsTermCw at htr
  rw [htr]
  dsimp only
  have hm := hmid R_MID le_rfl ((List.finRange (ftsRowWidth S_TERM)).map fun w =>
    labelNode v (.inr (ftsOwnerRootSite gd.pos S_TERM w.val w.isLt))) [] rfl
  rw [hm]
  dsimp only
  have hu := eval_ftsUpperSignM_honest hag gd _ rfl
  unfold ftsUIdx at hu
  rw [hu]
  dsimp only
  simp only [Prod.mk.injEq, true_and, and_true]
  have hte : [(canonFtsTermEdges v gd).getD 0 0, (canonFtsTermEdges v gd).getD 1 0] =
      canonFtsTermEdges v gd := rfl
  rw [hte]
  rfl

private theorem lht_nodeLo_seedNode (x : BitVec 128) : nodeLo (seedNode x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [nodeLo, seedNode, mkNode, BitVec.getLsbD_extractLsb', hi, decide_true, Nat.zero_add,
    Bool.true_and, BitVec.getLsbD_append, ↓reduceIte]

private theorem lht_map_range'_eq_finRange {α : Type*} (n : Nat) (f : Nat → α) :
    (List.range' 0 n).map f = (List.finRange n).map (fun x => f x.val) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range', List.getElem_finRange, Nat.zero_add, Nat.one_mul,
    Fin.cast_mk, Fin.val_mk]

theorem eval_wotsLeafChainsGo_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (targetD : Option (WotsDigits l.val)) (skipTop : Bool) :
    ∀ (rem ci : Nat) (hsum : ci + rem = htL l.val) (cached : BitVec 128) (eps sv : List Node),
      (ci % 2 = 1 → ∀ hci : ci < htL l.val, cached = v.sv (.ht l tree leaf ⟨ci, hci⟩)) →
      evalWithAnswerFn h (wotsLeafChainsGo skSeed l.val tree.val leaf.val targetD skipTop rem ci cached eps sv) =
        (if targetD.isSome && skipTop then eps.reverse
         else eps.reverse ++ (List.range' ci rem).map fun k =>
           if hk : k < htL l.val then
             labelNode v (htChainLabel l tree leaf ⟨k, hk⟩ (htMaxStep l.val k) le_rfl)
           else 0,
         match targetD with
         | none => sv.reverse
         | some d => sv.reverse ++ (List.range' ci rem).map fun k =>
           if hk : k < htL l.val then
             labelNode v (htChainLabel l tree leaf ⟨k, hk⟩ (htMaxStep l.val k - (d ⟨k, hk⟩).val) (Nat.sub_le _ _))
           else 0) := by
  intro rem
  induction rem with
  | zero =>
    intro ci _ cached eps sv _
    simp only [wotsLeafChainsGo, evalWithAnswerFn_pure, List.range'_zero, List.map_nil, List.append_nil]
    cases targetD <;> cases skipTop <;> simp
  | succ rem ih =>
    intro ci hsum cached eps sv hcached
    have hci : ci < htL l.val := by omega
    let ciFin : Fin (htL l.val) := ⟨ci, hci⟩
    have hpair : ci / 2 < (htL l.val + 1) / 2 := by omega
    let sd : Node :=
      if ci % 2 = 0 then seedNode ((h (wireWotsPrf l.val tree.val leaf.val (ci / 2) skSeed)).extractLsb' 0 128)
      else seedNode cached
    let cached' : BitVec 128 :=
      if ci % 2 = 0 then (h (wireWotsPrf l.val tree.val leaf.val (ci / 2) skSeed)).extractLsb' 128 128
      else cached
    have hsd : sd = labelNode v (.inl (.ht l tree leaf ciFin)) := by
      dsimp only [sd]
      by_cases hev : ci % 2 = 0
      · rw [if_pos hev]
        have hlo := hag.prfHtLo l tree leaf ⟨ci / 2, hpair⟩ (by show 2 * (ci / 2) < htL l.val; omega)
        simp only [prfQuery] at hlo
        have h2c : 2 * (ci / 2) = ci := by omega
        have hfin : (⟨2 * (ci / 2), by omega⟩ : Fin (htL l.val)) = ciFin := Fin.ext h2c
        rw [hlo, hfin]; rfl
      · rw [if_neg hev]
        have hodd : ci % 2 = 1 := by omega
        rw [hcached hodd hci]; rfl
    have hnextCached : (ci + 1) % 2 = 1 → ∀ hci1 : ci + 1 < htL l.val,
        cached' = v.sv (.ht l tree leaf ⟨ci + 1, hci1⟩) := by
      intro hodd1 hci1
      have hev : ci % 2 = 0 := by omega
      dsimp only [cached']
      rw [if_pos hev]
      have hhi := hag.prfHtHi l tree leaf ⟨ci / 2, hpair⟩ (by show 2 * (ci / 2) + 1 < htL l.val; omega)
      simp only [prfQuery] at hhi
      have h2c1 : 2 * (ci / 2) + 1 = ci + 1 := by omega
      have hfin1 : (⟨2 * (ci / 2) + 1, by omega⟩ : Fin (htL l.val)) = ⟨ci + 1, hci1⟩ := Fin.ext h2c1
      rw [hhi, hfin1]
    have hstep : evalWithAnswerFn h (wotsLeafChainsGo skSeed l.val tree.val leaf.val targetD skipTop (rem + 1) ci cached eps sv) =
        evalWithAnswerFn h (match targetD with
          | some d => do
              let mid ← wotsChainM l.val tree.val leaf.val ci 0
                (htBase l.val ci - 1 - if h : ci < htL l.val then (d ⟨ci, h⟩).val else 0) sd
              if skipTop then
                wotsLeafChainsGo skSeed l.val tree.val leaf.val targetD skipTop rem (ci + 1) cached' eps (mid :: sv)
              else do
                let top ← wotsChainM l.val tree.val leaf.val ci
                  (htBase l.val ci - 1 - if h : ci < htL l.val then (d ⟨ci, h⟩).val else 0)
                  (if h : ci < htL l.val then (d ⟨ci, h⟩).val else 0) mid
                wotsLeafChainsGo skSeed l.val tree.val leaf.val targetD skipTop rem (ci + 1) cached' (top :: eps) (mid :: sv)
          | none => do
              let top ← wotsChainM l.val tree.val leaf.val ci 0 (htBase l.val ci - 1) sd
              wotsLeafChainsGo skSeed l.val tree.val leaf.val targetD skipTop rem (ci + 1) cached' (top :: eps) sv) := by
      conv_lhs => unfold wotsLeafChainsGo
      by_cases hev : ci % 2 = 0
      · simp only [hev, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, sd, cached']
        cases targetD <;> rfl
      · simp only [hev, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure, sd, cached']
        cases targetD <;> rfl
    rw [hstep, hsd]
    cases targetD with
    | none =>
      simp only [evalWithAnswerFn_bind, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have htop := eval_wotsChainM_honest hag l tree leaf ciFin (htMaxStep l.val ci) 0 (by dsimp [ciFin]; omega)
      simp only [Nat.zero_add] at htop
      change evalWithAnswerFn h (wotsChainM l.val tree.val leaf.val ci 0 (htBase l.val ci - 1)
          (labelNode v (.inl (.ht l tree leaf ciFin)))) =
        labelNode v (htChainLabel l tree leaf ciFin (htMaxStep l.val ci) le_rfl) at htop
      rw [htop]
      rw [ih (ci + 1) (by omega) cached' _ _ hnextCached]
      simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true]
      rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.range'_succ, List.map_cons, dif_pos hci]
    | some d =>
      have hvle : (d ⟨ci, hci⟩).val ≤ htMaxStep l.val ci := by
        have := (d ⟨ci, hci⟩).isLt
        dsimp only at this
        unfold htMaxStep; omega
      have hpre := eval_wotsChainM_honest hag l tree leaf ciFin (htMaxStep l.val ci - (d ⟨ci, hci⟩).val) 0
        (by dsimp [ciFin]; omega)
      simp only [Nat.zero_add] at hpre
      change evalWithAnswerFn h (wotsChainM l.val tree.val leaf.val ci 0 (htBase l.val ci - 1 - (d ⟨ci, hci⟩).val)
          (labelNode v (.inl (.ht l tree leaf ciFin)))) =
        labelNode v (htChainLabel l tree leaf ciFin (htMaxStep l.val ci - (d ⟨ci, hci⟩).val) (Nat.sub_le _ _)) at hpre
      simp only [hci, ↓reduceDIte, evalWithAnswerFn_bind]
      rw [hpre]
      cases skipTop with
      | true =>
        simp only [↓reduceIte]
        rw [ih (ci + 1) (by omega) cached' _ _ hnextCached]
        simp only [Option.isSome_some, Bool.and_true, ↓reduceIte, Prod.mk.injEq, true_and]
        rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.range'_succ, List.map_cons, dif_pos hci]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, evalWithAnswerFn_bind]
        have htop := eval_wotsChainM_honest hag l tree leaf ciFin (d ⟨ci, hci⟩).val
          (htMaxStep l.val ci - (d ⟨ci, hci⟩).val) (by dsimp [ciFin]; omega)
        simp only [Nat.sub_add_cancel hvle] at htop
        change evalWithAnswerFn h (wotsChainM l.val tree.val leaf.val ci (htBase l.val ci - 1 - (d ⟨ci, hci⟩).val)
            (d ⟨ci, hci⟩).val
            (labelNode v (htChainLabel l tree leaf ciFin (htMaxStep l.val ci - (d ⟨ci, hci⟩).val) (Nat.sub_le _ _)))) =
          labelNode v (htChainLabel l tree leaf ciFin (htMaxStep l.val ci) le_rfl) at htop
        rw [htop]
        rw [ih (ci + 1) (by omega) cached' _ _ hnextCached]
        simp only [Option.isSome_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        refine Prod.ext ?_ ?_ <;>
          (dsimp only; rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.range'_succ, List.map_cons, dif_pos hci])

theorem eval_htBuildLeafM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (hpres : leaf.val < htN l.val) (targetD : Option (WotsDigits l.val)) (skipTop : Bool) :
    evalWithAnswerFn h (htBuildLeafM skSeed l.val tree.val leaf.val targetD skipTop) =
      (if targetD.isSome && skipTop then 0 else labelNode v (.inr (.htLeaf l tree leaf)),
       match targetD with
       | none => []
       | some d => canonHtSavedChains v ⟨l, tree, leaf⟩ d) := by
  unfold htBuildLeafM
  simp only [evalWithAnswerFn_bind]
  rw [eval_wotsLeafChainsGo_honest hag l tree leaf targetD skipTop (htL l.val) 0 (by simp) 0 [] [] (by intro hc; omega)]
  have hsv : ∀ (d : WotsDigits l.val),
      ([] : List Node).reverse ++ (List.range' 0 (htL l.val)).map (fun k =>
        if hk : k < htL l.val then
          labelNode v (htChainLabel l tree leaf ⟨k, hk⟩ (htMaxStep l.val k - (d ⟨k, hk⟩).val) (Nat.sub_le _ _))
        else 0) = canonHtSavedChains v ⟨l, tree, leaf⟩ d := by
    intro d
    rw [List.reverse_nil, List.nil_append, lht_map_range'_eq_finRange]
    unfold canonHtSavedChains
    apply List.map_congr_left
    intro ci _
    rw [dif_pos ci.isLt]
  by_cases hskip : targetD.isSome && skipTop
  · rw [if_pos hskip, if_pos hskip, if_pos hskip, evalWithAnswerFn_pure]
    refine Prod.ext rfl ?_
    cases targetD with | none => simp | some d => exact hsv d
  · rw [if_neg hskip, if_neg hskip, if_neg hskip]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
    have heps : ([] : List Node).reverse ++ (List.range' 0 (htL l.val)).map (fun k =>
        if hk : k < htL l.val then
          labelNode v (htChainLabel l tree leaf ⟨k, hk⟩ (htMaxStep l.val k) le_rfl)
        else 0) = (parents (.htLeaf l tree leaf)).map (labelNode v) := by
      rw [List.reverse_nil, List.nil_append, lht_map_range'_eq_finRange]
      simp only [parents, hpres, ↓reduceIte, List.map_map]
      apply List.map_congr_left
      intro ci _
      simp only [dif_pos ci.isLt, Function.comp_apply]
      have hpos := htMaxStep_pos l.val ci.val
      have hlbl : ∀ m (hm : m ≤ htMaxStep l.val ci.val), 0 < m →
          htChainLabel l tree leaf ci m hm = .inr (.htF l tree leaf ci ⟨m - 1, by omega⟩) := by
        intro m _ hp; cases m with | zero => omega | succ k => rfl
      rw [hlbl (htMaxStep l.val ci.val) le_rfl hpos]
    have hq : wireWotsPk l.val tree.val leaf.val
        (([] : List Node).reverse ++ (List.range' 0 (htL l.val)).map (fun k =>
          if hk : k < htL l.val then
            labelNode v (htChainLabel l tree leaf ⟨k, hk⟩ (htMaxStep l.val k) le_rfl)
          else 0)) = canonicalQuery v (.htLeaf l tree leaf) := by
      rw [heps]; simp [canonicalQuery, siteQuery, hpres]
    rw [hq, hag.site]
    refine Prod.ext rfl ?_
    cases targetD with | none => simp | some d => exact hsv d

theorem eval_padLeafM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (leaf : Fin (2 ^ htHeight 3)) (hpad : ¬ leaf.val < htN 3) :
    evalWithAnswerFn h (padLeafM skSeed leaf.val) =
      labelNode v (.inr (.htLeaf ⟨3, by decide⟩ ⟨0, by decide⟩ leaf)) := by
  have hlo := hag.prfHtLo ⟨3, by decide⟩ ⟨0, by decide⟩ leaf ⟨0, by decide⟩ (by decide)
  have hhi := hag.prfHtHi ⟨3, by decide⟩ ⟨0, by decide⟩ leaf ⟨0, by decide⟩ (by decide)
  simp only [prfQuery] at hlo hhi
  unfold padLeafM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, hlo, hhi]
  have hq : wirePadLeaf leaf.val
      (v.sv (.ht ⟨3, by decide⟩ ⟨0, by decide⟩ leaf ⟨0, by decide⟩))
      (v.sv (.ht ⟨3, by decide⟩ ⟨0, by decide⟩ leaf ⟨1, by decide⟩)) =
      canonicalQuery v (.htLeaf ⟨3, by decide⟩ ⟨0, by decide⟩ leaf) := by
    simp only [canonicalQuery, siteQuery, parents, hpad, ↓reduceIte, List.map_cons, List.map_nil,
      List.getD_cons_zero, List.getD_cons_succ, labelNode, lht_nodeLo_seedNode]
  rw [hq, hag.site]; rfl

theorem eval_htSubtreeM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
    (targetLeaf : Option (Fin (2 ^ htHeight l.val)))
    (targetD : Option (WotsDigits l.val))
    (htgtPres : ∀ tl, targetLeaf = some tl → tl.val < htN l.val) :
    ∀ (lvl : Nat) (hlvl : lvl ≤ htHeight l.val) (base : Nat) (hbase : base < 2 ^ (htHeight l.val - lvl)),
      let res := evalWithAnswerFn h (htSubtreeM skSeed l.val tree.val (targetLeaf.map Fin.val) targetD lvl base)
      res.1 = labelNode v (.inr (htTreeSite l tree lvl base hlvl hbase)) ∧
      (lvl > 0 → res.2.1 = v.av (htTreeSite l tree lvl base hlvl hbase)) ∧
      res.2.2.1 = (match targetLeaf with
        | none => []
        | some tl => if tl.val / 2 ^ lvl = base then
            (canonHtAuthPiece v ⟨l, tree, tl⟩).take lvl else []) ∧
      res.2.2.2 = (match targetLeaf, targetD with
        | some tl, some d => if tl.val / 2 ^ lvl = base then canonHtSavedChains v ⟨l, tree, tl⟩ d else []
        | _, _ => []) := by
  intro lvl
  induction lvl with
  | zero =>
    intro hlvl base hbase
    let lf : Fin (2 ^ htHeight l.val) := ⟨base, by simpa using hbase⟩
    unfold htSubtreeM
    by_cases hpad : l.val = 3 ∧ base ≥ htN 3
    · rw [if_pos hpad]
      have hlfNot : ¬ lf.val < htN l.val := by dsimp [lf]; rw [hpad.1]; omega
      have hl3 : l = ⟨3, by decide⟩ := Fin.ext hpad.1
      have htr0 : tree.val = 0 := (extPad_layer_eq_three (l := l) (tree := tree) (leaf := lf) hlfNot).2
      subst hl3
      have htEq : tree = ⟨0, by decide⟩ := Fin.ext htr0
      subst htEq
      have hpl := eval_padLeafM_honest hag lf hlfNot
      dsimp only [lf] at hpl
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, hpl]
      refine ⟨rfl, fun h0 => absurd h0 (by decide), ?_, ?_⟩
      · cases targetLeaf with
        | none => rfl
        | some tl =>
          have hne : tl.val ≠ base := by have := htgtPres tl rfl; dsimp only at this; omega
          simp [hne]
      · cases targetLeaf with
        | none => rfl
        | some tl =>
          have hne : tl.val ≠ base := by have := htgtPres tl rfl; dsimp only at this; omega
          cases targetD <;> simp [hne]
    · rw [if_neg hpad]
      have hpres : lf.val < htN l.val := by
        change base < htN l.val
        have hlt : base < 2 ^ htHeight l.val := by simpa using hbase
        rcases l with ⟨lv, hlv⟩
        dsimp only at hlt hpad ⊢
        have hlCases : lv = 0 ∨ lv = 1 ∨ lv = 2 ∨ lv = 3 := by unfold D_LAYERS at hlv; omega
        rcases hlCases with rfl | rfl | rfl | rfl
        · simpa [htHeight, htN] using hlt
        · simpa [htHeight, htN] using hlt
        · simpa [htHeight, htN] using hlt
        · omega
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      rw [eval_htBuildLeafM_honest hag l tree lf hpres _ false]
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨rfl, fun h0 => absurd h0 (by decide), ?_, ?_⟩
      · cases targetLeaf <;> simp
      · cases targetLeaf with
        | none => simp
        | some tl =>
          cases targetD with
          | none => simp
          | some d =>
            by_cases heq : tl.val = base
            · have htl : tl = lf := Fin.ext heq
              subst htl
              have hbaseEq : lf.val = base := rfl
              simp [hbaseEq]
            · simp [heq, show some tl.val ≠ some base by intro hc; exact heq (Option.some.inj hc)]
  | succ lvl ih =>
    intro hlvl base hbase
    have hpow : 2 ^ (htHeight l.val - lvl) = 2 ^ (htHeight l.val - (lvl + 1)) * 2 := by
      rw [← pow_succ, show htHeight l.val - (lvl + 1) + 1 = htHeight l.val - lvl by omega]
    have h2l : 2 * base < 2 ^ (htHeight l.val - lvl) := by omega
    have h2r : 2 * base + 1 < 2 ^ (htHeight l.val - lvl) := by omega
    have ihL := ih (by omega) (2 * base) h2l
    have ihR := ih (by omega) (2 * base + 1) h2r
    let sH : Site := .htH l tree ⟨lvl, by omega⟩
      ⟨base, by rwa [show htHeight l.val - 1 - lvl = htHeight l.val - (lvl + 1) by omega]⟩
    have hq : wireHtNode l.val tree.val lvl base
        (labelNode v (.inr (htTreeSite l tree lvl (2 * base) (by omega) h2l)))
        (labelNode v (.inr (htTreeSite l tree lvl (2 * base + 1) (by omega) h2r))) =
        canonicalQuery v sH := rfl
    unfold htSubtreeM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    rw [ihL.1, ihR.1, hq, hag.site]
    have htake : ∀ (tl : Fin (2 ^ htHeight l.val)),
        (canonHtAuthPiece v ⟨l, tree, tl⟩).take (lvl + 1) =
          (canonHtAuthPiece v ⟨l, tree, tl⟩).take lvl ++
            [labelNode v (.inr (htTreeSite l tree lvl (siblingIdx (tl.val / 2 ^ lvl)) (by omega) (by
              apply siblingIdx_lt_pow (by omega)
              apply Nat.div_lt_of_lt_mul
              rw [← pow_add, show lvl + (htHeight l.val - lvl) = htHeight l.val by omega]
              exact tl.isLt)))] := by
      intro tl
      have hlen : lvl < (canonHtAuthPiece v ⟨l, tree, tl⟩).length := by
        rw [length_canonHtAuthPiece]; dsimp only; omega
      rw [List.take_succ_eq_append_getElem hlen]
      simp [canonHtAuthPiece]
    cases targetLeaf with
    | none =>
      dsimp only [Option.map_none]
      rw [evalWithAnswerFn_pure]
      refine ⟨rfl, fun _ => rfl, rfl, ?_⟩
      cases targetD <;> rfl
    | some tl =>
      simp only [Option.map_some] at ihL ihR ⊢
      have hdiv2 : tl.val / 2 ^ (lvl + 1) = (tl.val / 2 ^ lvl) / 2 := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul]
      by_cases hL : tl.val / 2 ^ lvl = 2 * base
      · have hP : tl.val / 2 ^ (lvl + 1) = base := by rw [hdiv2, hL]; omega
        have hsib : siblingIdx (tl.val / 2 ^ lvl) = 2 * base + 1 := by rw [hL]; simp [siblingIdx]
        rw [if_pos hL, evalWithAnswerFn_pure]
        refine ⟨rfl, fun _ => rfl, ?_, ?_⟩
        · dsimp only
          rw [if_pos hP, ihL.2.2.1, htake tl, if_pos hL]
          congr 2; congr 2; congr 1
          exact hsib.symm
        · dsimp only
          rw [ihL.2.2.2]
          cases targetD <;> simp [hL, hP]
      · by_cases hR : tl.val / 2 ^ lvl = 2 * base + 1
        · have hP : tl.val / 2 ^ (lvl + 1) = base := by rw [hdiv2, hR]; omega
          have hsib : siblingIdx (tl.val / 2 ^ lvl) = 2 * base := by rw [hR]; simp [siblingIdx]
          rw [if_neg hL, if_pos hR, evalWithAnswerFn_pure]
          refine ⟨rfl, fun _ => rfl, ?_, ?_⟩
          · dsimp only
            rw [if_pos hP, ihR.2.2.1, htake tl, if_pos hR]
            congr 2; congr 2; congr 1
            exact hsib.symm
          · dsimp only
            rw [ihR.2.2.2]
            cases targetD <;> simp [hR, hP]
        · have hP : tl.val / 2 ^ (lvl + 1) ≠ base := by rw [hdiv2]; omega
          rw [if_neg hL, if_neg hR, evalWithAnswerFn_pure]
          refine ⟨rfl, fun _ => rfl, ?_, ?_⟩
          · dsimp only; rw [if_neg hP]
          · dsimp only; cases targetD <;> simp [hP]

private theorem lht_keygenIdeal_aux {h : Hash} {sk : SecretKey} {v : CircuitVals}
    (hag : AgreesOnCircuit h (skSeedOf sk) v) (k : Nat) (hk : k = htHeight 3) (hpos : 0 < k) :
    (evalWithAnswerFn h (htSubtreeM (skSeedOf sk) 3 0 none none k 0)).2.1 =
      v.av (htTreeSite ⟨3, by decide⟩ ⟨0, by decide⟩ k 0 (by change k ≤ htHeight 3; omega) (by rw [hk]; decide)) := by
  have hsub := eval_htSubtreeM_honest hag ⟨3, by decide⟩ ⟨0, by decide⟩ none none (fun _ hc => by cases hc)
    k (by change k ≤ htHeight 3; omega) 0 (by rw [hk]; decide)
  have hraw := hsub.2.1 hpos
  rw [Option.map_none] at hraw
  exact hraw

theorem eval_keygenIdeal_honest {h : Hash} {sk : SecretKey} {v : CircuitVals}
    (hag : AgreesOnCircuit h (skSeedOf sk) v) :
    evalWithAnswerFn h (keygenIdeal sk) = some (pkRootOf (v.av topRootSite)) := by
  unfold keygenIdeal
  rw [evalWithAnswerFn_bind]
  have hraw := lht_keygenIdeal_aux hag (htHeight 3) rfl (by decide)
  generalize hr : evalWithAnswerFn h (htSubtreeM (skSeedOf sk) 3 0 none none (htHeight 3) 0) = r at hraw ⊢
  rcases r with ⟨_, rawRoot, _, _⟩
  dsimp only at hraw
  rw [evalWithAnswerFn_pure, hraw]
  rfl

theorem eval_htTreeTopM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (l : Fin D_LAYERS) (hl3 : l.val < 3) (tree : Fin (2 ^ htTreeBits l.val))
    (leaf : Fin (2 ^ htHeight l.val)) (hpres : leaf.val < htN l.val) (d : WotsDigits l.val) :
    let hTop : Fin (htHeight l.val) := ⟨htHeight l.val - 2, loc_htHeight_sub_two_lt l⟩
    evalWithAnswerFn h (htTreeTopM skSeed l.val tree.val leaf.val d) =
      ((labelNode v (.inr (.htH l tree hTop ⟨0, loc_htTopPair_lt l (by decide)⟩)),
        labelNode v (.inr (.htH l tree hTop ⟨1, loc_htTopPair_lt l (by decide)⟩))),
       canonHtAuthPiece v ⟨l, tree, leaf⟩,
       canonHtSavedChains v ⟨l, tree, leaf⟩ d) := by
  intro hTop
  have hh2 : 2 ≤ htHeight l.val := by fin_cases l <;> decide
  have h1 : htHeight l.val - 1 ≤ htHeight l.val := Nat.sub_le _ _
  have hpow1 : 2 ^ (htHeight l.val - (htHeight l.val - 1)) = 2 := by
    rw [show htHeight l.val - (htHeight l.val - 1) = 1 by omega]; rfl
  have hL := eval_htSubtreeM_honest hag l tree (some leaf) (some d) (by intro tl ht; cases ht; exact hpres)
    (htHeight l.val - 1) h1 0 (by rw [hpow1]; decide)
  have hR := eval_htSubtreeM_honest hag l tree (some leaf) (some d) (by intro tl ht; cases ht; exact hpres)
    (htHeight l.val - 1) h1 1 (by rw [hpow1]; decide)
  simp only [Option.map_some] at hL hR
  have hsite : ∀ (b : Nat) (hb : b < 2 ^ (htHeight l.val - (htHeight l.val - 1))),
      htTreeSite l tree (htHeight l.val - 1) b h1 hb =
        .htH l tree hTop ⟨b, loc_htTopPair_lt l (by rw [← hpow1]; exact hb)⟩ := by
    intro b hb
    fin_cases l <;> rfl
  have hdivLt2 : leaf.val / 2 ^ (htHeight l.val - 1) < 2 := by
    apply Nat.div_lt_of_lt_mul
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    exact leaf.isLt
  have htake : (canonHtAuthPiece v ⟨l, tree, leaf⟩) =
      (canonHtAuthPiece v ⟨l, tree, leaf⟩).take (htHeight l.val - 1) ++
        [labelNode v (.inr (htTreeSite l tree (htHeight l.val - 1) (siblingIdx (leaf.val / 2 ^ (htHeight l.val - 1))) h1 (by
          rw [hpow1]
          exact siblingIdx_lt_pow (k := 1) (by decide) hdivLt2)))] := by
    have hlen : htHeight l.val - 1 < (canonHtAuthPiece v ⟨l, tree, leaf⟩).length := by
      rw [length_canonHtAuthPiece]; dsimp only; omega
    have hlenEq : (canonHtAuthPiece v ⟨l, tree, leaf⟩).length = htHeight l.val :=
      length_canonHtAuthPiece v ⟨l, tree, leaf⟩
    have hfull := List.take_succ_eq_append_getElem hlen
    have hlhs : (canonHtAuthPiece v ⟨l, tree, leaf⟩).take (htHeight l.val - 1 + 1) =
        canonHtAuthPiece v ⟨l, tree, leaf⟩ := by
      rw [show htHeight l.val - 1 + 1 = (canonHtAuthPiece v ⟨l, tree, leaf⟩).length by omega,
        List.take_length]
    rw [hlhs] at hfull
    simpa [canonHtAuthPiece] using hfull
  have hdiv2 : leaf.val / 2 ^ (htHeight l.val - 1) = 0 ∨ leaf.val / 2 ^ (htHeight l.val - 1) = 1 := by
    generalize leaf.val / 2 ^ (htHeight l.val - 1) = q at hdivLt2 ⊢
    omega
  have hfn : ∀ a b (ha : a < 2 ^ (htHeight l.val - (htHeight l.val - 1)))
      (hb : b < 2 ^ (htHeight l.val - (htHeight l.val - 1))),
      a = b → htTreeSite l tree (htHeight l.val - 1) a h1 ha = htTreeSite l tree (htHeight l.val - 1) b h1 hb := by
    rintro _ _ _ _ rfl; rfl
  unfold htTreeTopM
  simp only [evalWithAnswerFn_bind]
  rw [hL.1, hR.1, hL.2.2.1, hL.2.2.2, hR.2.2.1, hR.2.2.2, hsite 0 _, hsite 1 _]
  rcases hdiv2 with hd0 | hd1
  · simp only [hd0, ↓reduceIte, evalWithAnswerFn_pure]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    dsimp only
    conv_rhs => rw [htake]
    congr 1; congr 1; congr 1
    rw [← hsite 1 (by rw [hpow1]; decide)]
    exact congrArg Sum.inr (hfn _ _ _ _ (by rw [hd0]; decide))
  · simp only [hd1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, evalWithAnswerFn_pure]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    dsimp only
    conv_rhs => rw [htake]
    congr 1; congr 1; congr 1
    rw [← hsite 0 (by rw [hpow1]; decide)]
    exact congrArg Sum.inr (hfn _ _ _ _ (by rw [hd1]; decide))

theorem eval_htTreeSkipM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
    (leaf : Fin (2 ^ htHeight l.val)) (hpres : leaf.val < htN l.val) (d : WotsDigits l.val) :
    ∀ (lvl : Nat) (hlvl : lvl ≤ htHeight l.val) (base : Nat)
      (hdiv : leaf.val / 2 ^ lvl = base),
      evalWithAnswerFn h (htTreeSkipM skSeed l.val tree.val leaf.val d lvl base) =
        ((canonHtAuthPiece v ⟨l, tree, leaf⟩).take lvl, canonHtSavedChains v ⟨l, tree, leaf⟩ d) := by
  intro lvl
  induction lvl with
  | zero =>
    intro _ base hdiv
    have hb : base = leaf.val := by simpa using hdiv.symm
    subst hb
    unfold htTreeSkipM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    rw [eval_htBuildLeafM_honest hag l tree leaf hpres (some d) true]
    simp
  | succ lvl ih =>
    intro hlvl base hdiv
    have htake : (canonHtAuthPiece v ⟨l, tree, leaf⟩).take (lvl + 1) =
        (canonHtAuthPiece v ⟨l, tree, leaf⟩).take lvl ++
          [labelNode v (.inr (htTreeSite l tree lvl (siblingIdx (leaf.val / 2 ^ lvl)) (by omega) (by
            apply siblingIdx_lt_pow (by omega)
            apply Nat.div_lt_of_lt_mul
            rw [← pow_add, show lvl + (htHeight l.val - lvl) = htHeight l.val by omega]
            exact leaf.isLt)))] := by
      have hlen : lvl < (canonHtAuthPiece v ⟨l, tree, leaf⟩).length := by
        rw [length_canonHtAuthPiece]; dsimp only; omega
      rw [List.take_succ_eq_append_getElem hlen]
      simp [canonHtAuthPiece]
    have hdiv2 : (leaf.val / 2 ^ lvl) / 2 = base := by
      rw [← hdiv, pow_succ, ← Nat.div_div_eq_div_mul]
    have hbaseLt : base < 2 ^ (htHeight l.val - (lvl + 1)) := by
      rw [← hdiv]
      apply Nat.div_lt_of_lt_mul
      rw [← pow_add, show lvl + 1 + (htHeight l.val - (lvl + 1)) = htHeight l.val by omega]
      exact leaf.isLt
    have hpow : 2 ^ (htHeight l.val - lvl) = 2 ^ (htHeight l.val - (lvl + 1)) * 2 := by
      rw [← pow_succ, show htHeight l.val - (lvl + 1) + 1 = htHeight l.val - lvl by omega]
    unfold htTreeSkipM
    by_cases hL : leaf.val / 2 ^ lvl = 2 * base
    · rw [if_pos hL]
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      rw [ih (by omega) (2 * base) hL]
      have hR := eval_htSubtreeM_honest hag l tree none none (fun _ hc => by cases hc) lvl (by omega) (2 * base + 1) (by omega)
      dsimp only [Option.map_none] at hR
      rw [hR.1, htake]
      refine Prod.ext ?_ rfl
      congr 2; congr 2; congr 1
      have hsib : siblingIdx (leaf.val / 2 ^ lvl) = 2 * base + 1 := by rw [hL]; simp [siblingIdx]
      have hfn : ∀ a b (ha : a < 2 ^ (htHeight l.val - lvl)) (hb : b < 2 ^ (htHeight l.val - lvl)),
          a = b → htTreeSite l tree lvl a (by omega) ha = htTreeSite l tree lvl b (by omega) hb := by
        rintro _ _ _ _ rfl; rfl
      exact congrArg Sum.inr (hfn _ _ _ _ hsib.symm)
    · rw [if_neg hL]
      have hR : leaf.val / 2 ^ lvl = 2 * base + 1 := by omega
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      rw [ih (by omega) (2 * base + 1) hR]
      have hLsub := eval_htSubtreeM_honest hag l tree none none (fun _ hc => by cases hc) lvl (by omega) (2 * base) (by omega)
      dsimp only [Option.map_none] at hLsub
      rw [hLsub.1, htake]
      refine Prod.ext ?_ rfl
      congr 2; congr 2; congr 1
      have hsib : siblingIdx (leaf.val / 2 ^ lvl) = 2 * base := by rw [hR]; simp [siblingIdx]
      have hfn : ∀ a b (ha : a < 2 ^ (htHeight l.val - lvl)) (hb : b < 2 ^ (htHeight l.val - lvl)),
          a = b → htTreeSite l tree lvl a (by omega) ha = htTreeSite l tree lvl b (by omega) hb := by
        rintro _ _ _ _ rfl; rfl
      exact congrArg Sum.inr (hfn _ _ _ _ hsib.symm)

theorem eval_htLayerSignM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin HT_INST) (l : Fin D_LAYERS) (d : WotsDigits l.val) :
    let w := wotsLeafOfPos l pos
    let res := evalWithAnswerFn h (htLayerSignM skSeed l.val w.tree.val w.leaf.val d)
    res.2.1 = canonHtAuthPiece v w ∧
    res.2.2 = canonHtSavedChains v w d ∧
    (∀ hl3 : l.val < 3, res.1 = honestMsgChild v (wotsLeafOfPos ⟨l.val + 1, by unfold D_LAYERS; omega⟩ pos)) := by
  intro w
  have hpres : w.leaf.val < htN l.val := htLeaf_lt_htN_of_lt_htInst l.val l.isLt pos.isLt
  unfold htLayerSignM
  by_cases hl3 : l.val < 3
  · rw [if_pos hl3, eval_htTreeTopM_honest hag l hl3 w.tree w.leaf hpres d]
    refine ⟨rfl, rfl, fun _ => (honestMsgChild_wotsLeafOfPos_succ v pos l.val hl3).symm⟩
  · rw [if_neg hl3]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    have hdiv0 : w.leaf.val / 2 ^ htHeight l.val = 0 := Nat.div_eq_of_lt w.leaf.isLt
    rw [eval_htTreeSkipM_honest hag l w.tree w.leaf hpres d (htHeight l.val) le_rfl 0 hdiv0]
    have hlen : htHeight l.val = (canonHtAuthPiece v w).length := (length_canonHtAuthPiece v w).symm
    change ((canonHtAuthPiece v w).take (htHeight l.val), canonHtSavedChains v w d).1 = _ ∧ _
    rw [hlen, List.take_length]
    exact ⟨rfl, rfl, fun hlt => absurd hlt hl3⟩

private theorem lht_signHtLoopE_step {h : Hash} {skSeed : BitVec 128}
    (rem l remPos : Nat) (hl : D_LAYERS - (rem + 1) = l)
    (cur : Node × Node) (s1s oths auths : List Node) (ctrs : List Nat) :
    evalWithAnswerFn h (signHtLoopE skSeed (rem + 1) remPos cur s1s oths auths ctrs) =
      match evalWithAnswerFn h (searchLoop
          (fun c => wireHWots l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) c cur.1 cur.2)
          (decodeHWots l) (htMaxCtr l) 0) with
      | none => Sum.inl l
      | some (ctrL, d) =>
          let x := evalWithAnswerFn h (htLayerSignM skSeed l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) d)
          let i1 := Scheme.wotsStep1Idx l d
          evalWithAnswerFn h (signHtLoopE skSeed rem (remPos / 2 ^ htHeight l) x.1
            (s1s ++ [x.2.2.getD i1 0]) (oths ++ removeAt i1 x.2.2)
            (auths ++ x.2.1) (ctrL :: ctrs)) := by
  subst hl
  conv_lhs => unfold signHtLoopE
  rw [evalWithAnswerFn_bind]
  cases evalWithAnswerFn h (searchLoop
      (fun c => wireHWots (D_LAYERS - (rem + 1)) (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1)))
        (remPos % 2 ^ htHeight (D_LAYERS - (rem + 1))) c cur.1 cur.2)
      (decodeHWots (D_LAYERS - (rem + 1))) (htMaxCtr (D_LAYERS - (rem + 1))) 0) with
  | none => simp [evalWithAnswerFn_pure]
  | some p => simp [evalWithAnswerFn_bind]

private theorem lht_signHtLoopE_none {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (pos : Fin HT_INST) (l : Fin D_LAYERS) (remPos : Nat)
    (hleaf : remPos % 2 ^ htHeight l.val = (wotsLeafOfPos l pos).leaf.val)
    (htree : remPos / 2 ^ htHeight l.val = (wotsLeafOfPos l pos).tree.val)
    (hnone : honestWotsSearch h v (wotsLeafOfPos l pos) = none)
    (s1s oths auths : List Node) (ctrs : List Nat) :
    evalWithAnswerFn h (signHtLoopE skSeed (4 - l.val) remPos (honestMsgChild v (wotsLeafOfPos l pos)) s1s oths auths ctrs) =
      Sum.inl l.val := by
  have hl4 : l.val < 4 := l.isLt
  rw [show 4 - l.val = (3 - l.val) + 1 by omega]
  rw [lht_signHtLoopE_step (3 - l.val) l.val remPos (by unfold D_LAYERS; omega)]
  rw [hleaf, htree]
  have hs : evalWithAnswerFn h (searchLoop (fun c => wireHWots l.val (wotsLeafOfPos l pos).tree.val
      (wotsLeafOfPos l pos).leaf.val c (honestMsgChild v (wotsLeafOfPos l pos)).1
      (honestMsgChild v (wotsLeafOfPos l pos)).2) (decodeHWots l.val) (htMaxCtr l.val) 0) = none := hnone
  rw [hs]

private theorem lht_signHtLoopE_some_lt3 {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin HT_INST) (l : Fin D_LAYERS) (hl3 : l.val < 3)
    (remPos : Nat)
    (hleaf : remPos % 2 ^ htHeight l.val = (wotsLeafOfPos l pos).leaf.val)
    (htree : remPos / 2 ^ htHeight l.val = (wotsLeafOfPos l pos).tree.val)
    (ctrL : Nat) (d : WotsDigits l.val)
    (hsome : honestWotsSearch h v (wotsLeafOfPos l pos) = some (ctrL, d))
    (s1s oths auths : List Node) (ctrs : List Nat) :
    evalWithAnswerFn h (signHtLoopE skSeed (4 - l.val) remPos (honestMsgChild v (wotsLeafOfPos l pos)) s1s oths auths ctrs) =
      evalWithAnswerFn h (signHtLoopE skSeed (3 - l.val) (wotsLeafOfPos l pos).tree.val
        (honestMsgChild v (wotsLeafOfPos ⟨l.val + 1, by unfold D_LAYERS; omega⟩ pos))
        (s1s ++ [(canonHtSavedChains v (wotsLeafOfPos l pos) d).getD (Scheme.wotsStep1Idx l.val d) 0])
        (oths ++ removeAt (Scheme.wotsStep1Idx l.val d) (canonHtSavedChains v (wotsLeafOfPos l pos) d))
        (auths ++ canonHtAuthPiece v (wotsLeafOfPos l pos)) (ctrL :: ctrs)) := by
  have hl := eval_htLayerSignM_honest hag pos l d
  rw [show 4 - l.val = (3 - l.val) + 1 by omega]
  rw [lht_signHtLoopE_step (3 - l.val) l.val remPos (by unfold D_LAYERS; omega)]
  rw [hleaf, htree]
  have hs : evalWithAnswerFn h (searchLoop (fun c => wireHWots l.val (wotsLeafOfPos l pos).tree.val
      (wotsLeafOfPos l pos).leaf.val c (honestMsgChild v (wotsLeafOfPos l pos)).1
      (honestMsgChild v (wotsLeafOfPos l pos)).2) (decodeHWots l.val) (htMaxCtr l.val) 0) = some (ctrL, d) := hsome
  rw [hs]
  dsimp only
  rw [hl.1, hl.2.1, hl.2.2 hl3]

private theorem lht_signHtLoopE_some_last {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin HT_INST) (remPos : Nat)
    (hleaf : remPos % 2 ^ htHeight 3 = (wotsLeafOfPos ⟨3, by decide⟩ pos).leaf.val)
    (htree : remPos / 2 ^ htHeight 3 = (wotsLeafOfPos ⟨3, by decide⟩ pos).tree.val)
    (ctrL : Nat) (d : WotsDigits 3)
    (hsome : honestWotsSearch h v (wotsLeafOfPos ⟨3, by decide⟩ pos) = some (ctrL, d))
    (s1s oths auths : List Node) (ctrs : List Nat) :
    evalWithAnswerFn h (signHtLoopE skSeed 1 remPos (honestMsgChild v (wotsLeafOfPos ⟨3, by decide⟩ pos)) s1s oths auths ctrs) =
      Sum.inr (s1s ++ [(canonHtSavedChains v (wotsLeafOfPos ⟨3, by decide⟩ pos) d).getD (Scheme.wotsStep1Idx 3 d) 0],
        oths ++ removeAt (Scheme.wotsStep1Idx 3 d) (canonHtSavedChains v (wotsLeafOfPos ⟨3, by decide⟩ pos) d),
        auths ++ canonHtAuthPiece v (wotsLeafOfPos ⟨3, by decide⟩ pos),
        (ctrL :: ctrs).reverse) := by
  have hl := eval_htLayerSignM_honest hag pos ⟨3, by decide⟩ d
  rw [lht_signHtLoopE_step 0 3 remPos rfl]
  rw [hleaf, htree]
  have hs : evalWithAnswerFn h (searchLoop (fun c => wireHWots 3 (wotsLeafOfPos ⟨3, by decide⟩ pos).tree.val
      (wotsLeafOfPos ⟨3, by decide⟩ pos).leaf.val c (honestMsgChild v (wotsLeafOfPos ⟨3, by decide⟩ pos)).1
      (honestMsgChild v (wotsLeafOfPos ⟨3, by decide⟩ pos)).2) (decodeHWots 3) (htMaxCtr 3) 0) = some (ctrL, d) := hsome
  rw [hs]
  dsimp only
  rw [hl.1, hl.2.1]
  simp only [signHtLoopE, evalWithAnswerFn_pure]

theorem eval_signHtLoopE_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin HT_INST) :
    (∀ ctrs cws,
      (∀ l : Fin D_LAYERS, honestWotsSearch h v (wotsLeafOfPos l pos) = some (ctrs l, cws l)) →
      evalWithAnswerFn h (signHtLoopE skSeed D_LAYERS pos.val (forestChildren v pos) [] [] [] []) =
        Sum.inr (canonHtS1s v pos cws, canonHtOths v pos cws, canonHtAuths v pos, List.ofFn ctrs)) ∧
    ((∃ l : Fin D_LAYERS, honestWotsSearch h v (wotsLeafOfPos l pos) = none) →
      ∃ fl, evalWithAnswerFn h (signHtLoopE skSeed D_LAYERS pos.val (forestChildren v pos) [] [] [] []) =
        Sum.inl fl) := by
  have hpos0 : pos.val % 2 ^ htHeight 0 = (wotsLeafOfPos ⟨0, by decide⟩ pos).leaf.val ∧
      pos.val / 2 ^ htHeight 0 = (wotsLeafOfPos ⟨0, by decide⟩ pos).tree.val := by
    simp [wotsLeafOfPos, htLeaf, htTree, htBitOffset]
  have hstepPos : ∀ (l : Nat) (hl : l < 3),
      (wotsLeafOfPos ⟨l, by unfold D_LAYERS; omega⟩ pos).tree.val % 2 ^ htHeight (l + 1) =
        (wotsLeafOfPos ⟨l + 1, by unfold D_LAYERS; omega⟩ pos).leaf.val ∧
      (wotsLeafOfPos ⟨l, by unfold D_LAYERS; omega⟩ pos).tree.val / 2 ^ htHeight (l + 1) =
        (wotsLeafOfPos ⟨l + 1, by unfold D_LAYERS; omega⟩ pos).tree.val := by
    intro l hl
    change htTree l pos.val % 2 ^ htHeight (l + 1) = _ ∧ htTree l pos.val / 2 ^ htHeight (l + 1) = _
    rw [ht_remPos_next l hl]
    exact ⟨rfl, ht_remPos_div (l + 1) pos.val⟩
  have hm0 := honestMsgChild_wotsLeafOfPos_zero v pos
  constructor
  · intro ctrs cws hall
    rw [← hm0]
    refine (lht_signHtLoopE_some_lt3 hag pos ⟨0, by decide⟩ (by decide) pos.val hpos0.1 hpos0.2 _ _ (hall ⟨0, by decide⟩) [] [] [] []).trans ?_
    refine (lht_signHtLoopE_some_lt3 hag pos ⟨1, by decide⟩ (by decide) _ (hstepPos 0 (by decide)).1 (hstepPos 0 (by decide)).2 _ _ (hall ⟨1, by decide⟩) _ _ _ _).trans ?_
    refine (lht_signHtLoopE_some_lt3 hag pos ⟨2, by decide⟩ (by decide) _ (hstepPos 1 (by decide)).1 (hstepPos 1 (by decide)).2 _ _ (hall ⟨2, by decide⟩) _ _ _ _).trans ?_
    refine (lht_signHtLoopE_some_last hag pos _ (hstepPos 2 (by decide)).1 (hstepPos 2 (by decide)).2 _ _ (hall ⟨3, by decide⟩) _ _ _ _).trans ?_
    simp only [Sum.inr.injEq, Prod.mk.injEq, List.nil_append, List.reverse_cons, List.reverse_nil, List.append_assoc]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [canonHtS1s, D_LAYERS, List.finRange_succ]
    · simp [canonHtOths, D_LAYERS, List.finRange_succ]
    · simp [canonHtAuths, D_LAYERS, List.finRange_succ]
    · simp only [List.singleton_append]
      apply List.ext_getElem
      · rw [List.length_ofFn]; rfl
      · intro i h1 h2
        have hi : i < 4 := by simpa using h1
        rw [List.getElem_ofFn]
        match i with
        | 0 | 1 | 2 | 3 => exact congrArg ctrs (Fin.ext rfl)
        | _ + 4 => omega
  · intro hnone
    cases h0 : honestWotsSearch h v (wotsLeafOfPos ⟨0, by decide⟩ pos) with
    | none =>
      refine ⟨0, ?_⟩
      rw [← hm0]
      exact lht_signHtLoopE_none pos ⟨0, by decide⟩ pos.val hpos0.1 hpos0.2 h0 [] [] [] []
    | some p0 =>
      rcases p0 with ⟨c0, d0⟩
      cases h1 : honestWotsSearch h v (wotsLeafOfPos ⟨1, by decide⟩ pos) with
      | none =>
        refine ⟨1, ?_⟩
        rw [← hm0]
        refine (lht_signHtLoopE_some_lt3 hag pos ⟨0, by decide⟩ (by decide) pos.val hpos0.1 hpos0.2 c0 d0 h0 [] [] [] []).trans ?_
        exact lht_signHtLoopE_none pos ⟨1, by decide⟩ _ (hstepPos 0 (by decide)).1 (hstepPos 0 (by decide)).2 h1 _ _ _ _
      | some p1 =>
        rcases p1 with ⟨c1, d1⟩
        cases h2 : honestWotsSearch h v (wotsLeafOfPos ⟨2, by decide⟩ pos) with
        | none =>
          refine ⟨2, ?_⟩
          rw [← hm0]
          refine (lht_signHtLoopE_some_lt3 hag pos ⟨0, by decide⟩ (by decide) pos.val hpos0.1 hpos0.2 c0 d0 h0 [] [] [] []).trans ?_
          refine (lht_signHtLoopE_some_lt3 hag pos ⟨1, by decide⟩ (by decide) _ (hstepPos 0 (by decide)).1 (hstepPos 0 (by decide)).2 c1 d1 h1 _ _ _ _).trans ?_
          exact lht_signHtLoopE_none pos ⟨2, by decide⟩ _ (hstepPos 1 (by decide)).1 (hstepPos 1 (by decide)).2 h2 _ _ _ _
        | some p2 =>
          rcases p2 with ⟨c2, d2⟩
          cases h3 : honestWotsSearch h v (wotsLeafOfPos ⟨3, by decide⟩ pos) with
          | none =>
            refine ⟨3, ?_⟩
            rw [← hm0]
            refine (lht_signHtLoopE_some_lt3 hag pos ⟨0, by decide⟩ (by decide) pos.val hpos0.1 hpos0.2 c0 d0 h0 [] [] [] []).trans ?_
            refine (lht_signHtLoopE_some_lt3 hag pos ⟨1, by decide⟩ (by decide) _ (hstepPos 0 (by decide)).1 (hstepPos 0 (by decide)).2 c1 d1 h1 _ _ _ _).trans ?_
            refine (lht_signHtLoopE_some_lt3 hag pos ⟨2, by decide⟩ (by decide) _ (hstepPos 1 (by decide)).1 (hstepPos 1 (by decide)).2 c2 d2 h2 _ _ _ _).trans ?_
            exact lht_signHtLoopE_none pos ⟨3, by decide⟩ _ (hstepPos 2 (by decide)).1 (hstepPos 2 (by decide)).2 h3 _ _ _ _
          | some p3 =>
            exfalso
            obtain ⟨l, hl⟩ := hnone
            fin_cases l <;> simp_all

theorem eval_signTryLoopPlain_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (r0 : RVal) (msg : Message) :
    ∀ (fuel i : Nat) (res : SignRes),
      evalWithAnswerFn h (signTryLoopPlain skSeed r0 msg fuel i) = some res →
      ∃ (j : Nat) (gd : HMsgOut) (ctrs : Fin D_LAYERS → Nat) (cws : (l : Fin D_LAYERS) → WotsDigits l.val),
        i ≤ j ∧ j < i + fuel ∧
        (∀ k, i ≤ k → k < j → TrialRejected h v r0 msg k) ∧
        decodeHMsg (h (wireHMsg (rAt r0 j) msg)) = some gd ∧
        (∀ l : Fin D_LAYERS, honestWotsSearch h v (wotsLeafOfPos l gd.pos) = some (ctrs l, cws l)) ∧
        packSignRes res = canonicalSig v (rAt r0 j) gd ctrs cws := by
  intro fuel
  induction fuel with
  | zero => intro i res heq; simp [signTryLoopPlain] at heq
  | succ fuel ih =>
    intro i res heq
    unfold signTryLoopPlain at heq
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    cases hdec : decodeHMsg (h (wireHMsg (rAt r0 i) msg)) with
    | none =>
      rw [hdec] at heq
      obtain ⟨j, gd, ctrs, cws, hij, hjlt, hrej, hgd, hsw, hpack⟩ := ih (i + 1) res heq
      refine ⟨j, gd, ctrs, cws, by omega, by omega, ?_, hgd, hsw, hpack⟩
      intro k hik hkj
      by_cases hki : k = i
      · subst hki; simp [TrialRejected, hdec]
      · exact hrej k (by omega) hkj
    | some gd =>
      rw [hdec] at heq
      simp only [evalWithAnswerFn_bind, eval_ftsSignM_honest hag gd] at heq
      by_cases hall : ∀ l : Fin D_LAYERS, (honestWotsSearch h v (wotsLeafOfPos l gd.pos)).isSome
      · let ctrs : Fin D_LAYERS → Nat := fun l => ((honestWotsSearch h v (wotsLeafOfPos l gd.pos)).get (hall l)).1
        let cws : (l : Fin D_LAYERS) → WotsDigits l.val := fun l => ((honestWotsSearch h v (wotsLeafOfPos l gd.pos)).get (hall l)).2
        have hsw : ∀ l : Fin D_LAYERS, honestWotsSearch h v (wotsLeafOfPos l gd.pos) = some (ctrs l, cws l) := by
          intro l
          have hget := Option.some_get (hall l)
          exact hget.symm
        rw [(eval_signHtLoopE_honest hag gd.pos).1 ctrs cws hsw] at heq
        simp only [evalWithAnswerFn_pure, Option.some.injEq] at heq
        subst heq
        exact ⟨i, gd, ctrs, cws, le_rfl, by omega, fun k h1 h2 => by omega, hdec, hsw, rfl⟩
      · push_neg at hall
        obtain ⟨fl, hfl⟩ := hall
        have hflNone : honestWotsSearch h v (wotsLeafOfPos fl gd.pos) = none := by
          cases hm : honestWotsSearch h v (wotsLeafOfPos fl gd.pos)
          · rfl
          · simp [hm] at hfl
        obtain ⟨fl', hloop⟩ := (eval_signHtLoopE_honest hag gd.pos).2 ⟨fl, hflNone⟩
        rw [hloop] at heq
        obtain ⟨j, gd', ctrs, cws, hij, hjlt, hrej, hgd, hsw, hpack⟩ := ih (i + 1) res heq
        refine ⟨j, gd', ctrs, cws, by omega, by omega, ?_, hgd, hsw, hpack⟩
        intro k hik hkj
        by_cases hki : k = i
        · subst hki; simp [TrialRejected, hdec]; exact ⟨fl, hflNone⟩
        · exact hrej k (by omega) hkj

theorem eval_signIdealPlain_honest {h : Hash} {sk : SecretKey} {msg : Message} {v : CircuitVals}
    {sig : Bytes S_BYTES} (hag : AgreesOnCircuit h (skSeedOf sk) v)
    (hsign : evalWithAnswerFn h (signIdealPlain (sk, msg)) = some sig) :
    ∃ (i : Nat) (gd : HMsgOut) (ctrs : Fin D_LAYERS → Nat) (cws : (l : Fin D_LAYERS) → WotsDigits l.val),
      i < M_FTS ∧
      (∀ k < i, TrialRejected h v (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) msg k) ∧
      decodeHMsg (h (wireHMsg (rAt (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) i) msg)) = some gd ∧
      (∀ l : Fin D_LAYERS, honestWotsSearch h v (wotsLeafOfPos l gd.pos) = some (ctrs l, cws l)) ∧
      sig = canonicalSig v (rAt (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) i) gd ctrs cws := by
  unfold signIdealPlain at hsign
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure] at hsign
  cases hf : evalWithAnswerFn h (signTryLoopPlain (skSeedOf sk) (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) msg M_FTS 0) with
  | none => rw [hf] at hsign; simp at hsign
  | some res =>
    rw [hf] at hsign
    simp only [Option.map_some, Option.some.injEq] at hsign
    obtain ⟨i, gd, ctrs, cws, _, hilt, hrej, hgd, hsw, hpack⟩ :=
      eval_signTryLoopPlain_honest hag _ msg M_FTS 0 res hf
    exact ⟨i, gd, ctrs, cws, by omega, fun k hk => hrej k (Nat.zero_le k) hk, hgd, hsw, hsign.symm.trans hpack⟩

theorem eval_signIdeal_honest {h : Hash} {sk : SecretKey} {msg : Message} {v : CircuitVals}
    {sig : Bytes S_BYTES} (hag : AgreesOnCircuit h (skSeedOf sk) v)
    (hsign : evalWithAnswerFn h (signIdeal (sk, msg)) = some sig) :
    ∃ (i : Nat) (gd : HMsgOut) (ctrs : Fin D_LAYERS → Nat) (cws : (l : Fin D_LAYERS) → WotsDigits l.val),
      i < M_FTS ∧
      (∀ k < i, TrialRejected h v (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) msg k) ∧
      decodeHMsg (h (wireHMsg (rAt (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) i) msg)) = some gd ∧
      (∀ l : Fin D_LAYERS, honestWotsSearch h v (wotsLeafOfPos l gd.pos) = some (ctrs l, cws l)) ∧
      sig = canonicalSig v (rAt (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) i) gd ctrs cws :=
  eval_signIdealPlain_honest hag (evalWithAnswerFn_signIdeal_some h (sk, msg) sig hsign)

end ShrincsGolfCandidate.Cubic3S.Security.Localize

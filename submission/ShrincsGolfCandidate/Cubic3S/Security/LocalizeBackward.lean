import ShrincsGolfCandidate.Cubic3S.Security.LocalizeCanon

/-!
# Cubic3S Track S1: Backward Verification & Forgery Localization (`LocalizeBackward.lean`)

`GoodVerificationRun`, `ftsVerifyM_backward`, `verifyLeafM_backward`, `verifyAuthGo_backward`,
`localize_forgery`.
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

/-! ### 3. Backward Verification Invariant & Deterministic Forgery Localization -/

/-- Good verification run on oracle `h` with planted values `v` and disclosure predicate `disclosed`. -/
structure GoodVerificationRun (h : Hash) (v : CircuitVals) (disclosed : Label → Prop)
    (signedWots : SignedWots) (signedDigests : List HMsgOut) : Prop where
  circuitBind : ∀ q s xs, frame q = some (s, xs) → matchesSite v s (h q) →
      xs = (parents s).map (labelNode v) ∧ ∀ u ∈ parents s, disclosed u
  wotsBind : ∀ (w : WotsLeaf) ctr lt rt ctr0 cw0,
      signedWots w = some (ctr0, cw0) →
      ctr < 2 ^ 24 →
      decodeHWots w.l.val (h (wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt)) = some cw0 →
      ctr = ctr0 ∧ (lt, rt) = honestMsgChild v w
  signedWotsValid : ∀ w ctr0 cw0, signedWots w = some (ctr0, cw0) → ValidWots w.l.val cw0
  htDisclosed : ∀ w ci st (hst : st ≤ htMaxStep w.l.val ci.val),
      disclosed (htChainLabel w.l w.tree w.leaf ci st hst) →
      ∃ ctr0 cw0, signedWots w = some (ctr0, cw0) ∧ htMaxStep w.l.val ci.val - (cw0 ci).val ≤ st
  ftsTermLeafDisclosed : ∀ pos who leaf st (hst : st ≤ CAPS_TERM_2),
      disclosed (ftsTermLeafLabel pos who leaf st hst) →
      ∃ p ∈ signedDigests, p.pos = pos ∧ ftsTermOwner p = who ∧ ftsTermLeaf p = leaf ∧
        CAPS_TERM_2 - ftsTermCw p 2 ≤ st
  ftsTermEdgeDisclosed : ∀ pos who j idx st (hst : st ≤ termCap j.val),
      disclosed (ftsTermEdgeLabel pos who j idx st hst) →
      ∃ p ∈ signedDigests, p.pos = pos ∧ ftsTermOwner p = who ∧
        ((ftsTermLeaf p).val / 2 ^ (1 - j.val) = idx.val ∨
         (siblingIdx ((ftsTermLeaf p).val / 2 ^ (1 - j.val)) = idx.val ∧
          termCap j.val - ftsTermCw p ⟨j.val, by have := j.isLt; unfold L_TERM at this; omega⟩ ≤ st))
  ftsMidEdgeDisclosed : ∀ pos s who j idx st (hst : st ≤ midPhysCap j.val),
      disclosed (ftsMidEdgeLabel pos s who j idx st hst) →
      (∀ lf : Fin 8, lf.val / 2 ^ (2 - j.val) = idx.val →
        ownerRootDisclosed signedDigests pos (s.val + 1) (childOwner s.val who.val lf.val)) ∨
      (∃ p ∈ signedDigests, p.pos = pos ∧ ftsMidOwner p s = who ∧
        ((ftsMidLeaf p s).val / 2 ^ (2 - j.val) = idx.val ∨
         (siblingIdx ((ftsMidLeaf p s).val / 2 ^ (2 - j.val)) = idx.val ∧
          midPhysCap j.val - ftsMidCw p s j ≤ st)))

theorem ftsGuardChainM_termLeaf_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {sw : SignedWots} {sd : List HMsgOut} (hrun : GoodVerificationRun h v disclosed sw sd)
    (pos : Fin HT_INST) (who : Fin W_FULL) (leaf : Fin 4) :
    ∀ steps start (hbound : start + steps ≤ CAPS_TERM_2) (x : Node),
      evalWithAnswerFn h (ftsGuardChainM pos.val S_TERM 2 who.val leaf.val true start steps x) =
        labelNode v (ftsTermLeafLabel pos who leaf (start + steps) hbound) →
      disclosed (ftsTermLeafLabel pos who leaf (start + steps) hbound) →
      x = labelNode v (ftsTermLeafLabel pos who leaf start (by omega)) ∧
      disclosed (ftsTermLeafLabel pos who leaf start (by omega)) := by
  intro steps
  induction steps with
  | zero => intro start _ x heq hd; simpa [ftsGuardChainM] using And.intro heq hd
  | succ steps ih =>
    intro start hbound x heq hd
    simp only [ftsGuardChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    have hstep : start + 1 + steps = start + (steps + 1) := by omega
    obtain ⟨hmid, hmidD⟩ := ih (start + 1) (by omega) _ (by simpa [hstep] using heq) (by simpa [hstep] using hd)
    let stFin : Fin CAPS_TERM_2 := ⟨start, by omega⟩
    let s : Site := .ftsTermLeafGuard pos who leaf stFin
    have hfr : frame (wireFtsGuard pos.val S_TERM 2 who.val leaf.val start x) = some (s, [x]) := by
      have hsq : siteQuery s [x] = wireFtsGuard pos.val S_TERM 2 who.val leaf.val start x := rfl
      rw [← hsq]; exact frame_siteQuery s [x] rfl (fun _ _ _ hc => by dsimp only [s] at hc; cases hc)
    have hne : s ≠ topRootSite := by intro hc; dsimp only [s, topRootSite] at hc; cases hc
    have hmatch : matchesSite v s (h (wireFtsGuard pos.val S_TERM 2 who.val leaf.val start x)) := by
      apply matchesSite_of_red hne
      simpa [s, siteRed, ftsGuardRed, ftsTermLeafLabel, labelNode] using hmid
    obtain ⟨hxs, hpd⟩ := hrun.circuitBind _ s [x] hfr hmatch
    simp only [s, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
    exact ⟨hxs, hpd _ List.mem_cons_self⟩

theorem ftsGuardChainM_termEdge_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {sw : SignedWots} {sd : List HMsgOut} (hrun : GoodVerificationRun h v disclosed sw sd)
    (pos : Fin HT_INST) (who : Fin W_FULL) (j : Fin L_TERM) (idx : Fin (2 ^ (j.val + 1))) :
    ∀ steps start (hbound : start + steps ≤ termCap j.val) (x : Node),
      evalWithAnswerFn h (ftsGuardChainM pos.val S_TERM j.val who.val idx.val false start steps x) =
        labelNode v (ftsTermEdgeLabel pos who j idx (start + steps) hbound) →
      disclosed (ftsTermEdgeLabel pos who j idx (start + steps) hbound) →
      x = labelNode v (ftsTermEdgeLabel pos who j idx start (by omega)) ∧
      disclosed (ftsTermEdgeLabel pos who j idx start (by omega)) := by
  intro steps
  induction steps with
  | zero => intro start _ x heq hd; simpa [ftsGuardChainM] using And.intro heq hd
  | succ steps ih =>
    intro start hbound x heq hd
    simp only [ftsGuardChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    have hstep : start + 1 + steps = start + (steps + 1) := by omega
    obtain ⟨hmid, _⟩ := ih (start + 1) (by omega) _ (by simpa [hstep] using heq) (by simpa [hstep] using hd)
    let stFin : Fin (termCap j.val) := ⟨start, by omega⟩
    let s : Site := .ftsTermEdgeGuard pos who j idx stFin
    have hfr : frame (wireFtsGuard pos.val S_TERM j.val who.val idx.val start x) = some (s, [x]) := by
      have hsq : siteQuery s [x] = wireFtsGuard pos.val S_TERM j.val who.val idx.val start x := rfl
      rw [← hsq]; exact frame_siteQuery s [x] rfl (fun _ _ _ hc => by dsimp only [s] at hc; cases hc)
    have hne : s ≠ topRootSite := by intro hc; dsimp only [s, topRootSite] at hc; cases hc
    have hmatch : matchesSite v s (h (wireFtsGuard pos.val S_TERM j.val who.val idx.val start x)) := by
      apply matchesSite_of_red hne
      simpa [s, siteRed, ftsGuardRed, ftsTermEdgeLabel, labelNode] using hmid
    obtain ⟨hxs, hpd⟩ := hrun.circuitBind _ s [x] hfr hmatch
    simp only [s, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
    exact ⟨hxs, hpd _ List.mem_cons_self⟩

theorem ftsGuardChainM_midEdge_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {sw : SignedWots} {sd : List HMsgOut} (hrun : GoodVerificationRun h v disclosed sw sd)
    (pos : Fin HT_INST) (r : Fin R_MID) (who : Fin (ftsRowWidth r.val)) (j : Fin L_MID)
    (idx : Fin (2 ^ (j.val + 1))) :
    ∀ steps start (hbound : start + steps ≤ midPhysCap j.val) (x : Node),
      evalWithAnswerFn h (ftsGuardChainM pos.val r.val j.val who.val idx.val false start steps x) =
        labelNode v (ftsMidEdgeLabel pos r who j idx (start + steps) hbound) →
      disclosed (ftsMidEdgeLabel pos r who j idx (start + steps) hbound) →
      x = labelNode v (ftsMidEdgeLabel pos r who j idx start (by omega)) ∧
      disclosed (ftsMidEdgeLabel pos r who j idx start (by omega)) := by
  intro steps
  induction steps with
  | zero => intro start _ x heq hd; simpa [ftsGuardChainM] using And.intro heq hd
  | succ steps ih =>
    intro start hbound x heq hd
    simp only [ftsGuardChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    have hstep : start + 1 + steps = start + (steps + 1) := by omega
    obtain ⟨hmid, _⟩ := ih (start + 1) (by omega) _ (by simpa [hstep] using heq) (by simpa [hstep] using hd)
    let stFin : Fin (midPhysCap j.val) := ⟨start, by omega⟩
    let s : Site := .ftsMidEdgeGuard pos r who j idx stFin
    have hfr : frame (wireFtsGuard pos.val r.val j.val who.val idx.val start x) = some (s, [x]) := by
      have hsq : siteQuery s [x] = wireFtsGuard pos.val r.val j.val who.val idx.val start x := rfl
      rw [← hsq]; exact frame_siteQuery s [x] rfl (fun _ _ _ hc => by dsimp only [s] at hc; cases hc)
    have hne : s ≠ topRootSite := by intro hc; dsimp only [s, topRootSite] at hc; cases hc
    have hmatch : matchesSite v s (h (wireFtsGuard pos.val r.val j.val who.val idx.val start x)) := by
      apply matchesSite_of_red hne
      simpa [s, siteRed, ftsGuardRed, ftsMidEdgeLabel, labelNode] using hmid
    obtain ⟨hxs, hpd⟩ := hrun.circuitBind _ s [x] hfr hmatch
    simp only [s, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
    exact ⟨hxs, hpd _ List.mem_cons_self⟩

theorem wotsChainM_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {sw : SignedWots} {sd : List HMsgOut} (hrun : GoodVerificationRun h v disclosed sw sd)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (ci : Fin (htL l.val)) :
    ∀ steps start (hbound : start + steps ≤ htMaxStep l.val ci.val) (x : Node),
      evalWithAnswerFn h (wotsChainM l.val tree.val leaf.val ci.val start steps x) =
        labelNode v (htChainLabel l tree leaf ci (start + steps) hbound) →
      disclosed (htChainLabel l tree leaf ci (start + steps) hbound) →
      x = labelNode v (htChainLabel l tree leaf ci start (by omega)) ∧
      disclosed (htChainLabel l tree leaf ci start (by omega)) := by
  intro steps
  induction steps with
  | zero => intro start _ x heq hd; simpa [wotsChainM] using And.intro heq hd
  | succ steps ih =>
    intro start hbound x heq hd
    simp only [wotsChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    have hstep : start + 1 + steps = start + (steps + 1) := by omega
    obtain ⟨hmid, _⟩ := ih (start + 1) (by omega) _ (by simpa [hstep] using heq) (by simpa [hstep] using hd)
    let stFin : Fin (htMaxStep l.val ci.val) := ⟨start, by omega⟩
    let s : Site := .htF l tree leaf ci stFin
    have hfr : frame (wireWotsChain l.val tree.val leaf.val ci.val start x) = some (s, [x]) := by
      have hsq : siteQuery s [x] = wireWotsChain l.val tree.val leaf.val ci.val start x := rfl
      rw [← hsq]; exact frame_siteQuery s [x] rfl (fun _ _ _ hc => by dsimp only [s] at hc; cases hc)
    have hne : s ≠ topRootSite := by intro hc; dsimp only [s, topRootSite] at hc; cases hc
    have hmatch : matchesSite v s (h (wireWotsChain l.val tree.val leaf.val ci.val start x)) := by
      apply matchesSite_of_red hne
      simpa [s, siteRed, wotsChainRed, htChainLabel, labelNode] using hmid
    obtain ⟨hxs, hpd⟩ := hrun.circuitBind _ s [x] hfr hmatch
    simp only [s, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
    exact ⟨hxs, hpd _ List.mem_cons_self⟩

private theorem pair_bind_split {a b c d : Node} {idx : Nat}
    (h : (if idx % 2 = 0 then (a, b) else (b, a)) = (c, d)) :
    a = (if idx % 2 = 0 then c else d) ∧ b = (if idx % 2 = 0 then d else c) := by
  by_cases hev : idx % 2 = 0
  · simp only [hev, ↓reduceIte, Prod.mk.injEq] at h ⊢; exact h
  · simp only [hev, ↓reduceIte, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩

/-- Single seedless mid-row backward step (`r ∈ Fin 16`): recovers child owner root at `r + 1`,
    coverage `ftsMidCovered sd gd r`, and exact canonical chain slots `p.chains[cbase..cbase+2]`. -/
theorem ftsMidRow_verify_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {sw : SignedWots} {sd : List HMsgOut} (hrun : GoodVerificationRun h v disclosed sw sd)
    (gd : HMsgOut) (p : ParsedSig) (r : Fin R_MID) (cur : Node)
    (hstep : evalWithAnswerFn h (do
      let step := 15 - r.val
      let (leaf, who) := ftsMidStep gd.path53.toNat r.val
      let cw := decodeMidCw (gd.midRanks r)
      let cbase := 2 + 3 * step
      let slot (off : Nat) : Node := if hc : cbase + off < CHAIN_SLOTS then p.chains ⟨cbase + off, hc⟩ else 0
      let cur2 ← ftsGuardChainM gd.pos.val r.val 2 who leaf false 0 PHYS_MID_2 cur
      let sib2 ← ftsGuardChainM gd.pos.val r.val 2 who (leaf ^^^ 1) false (PHYS_MID_2 - cw 2) (cw 2) (slot 0)
      let (l2, r2) := if leaf % 2 = 0 then (cur2, sib2) else (sib2, cur2)
      let cur ← pure (chainNodeOf (← hQuery (wireFtsNode gd.pos.val r.val 2 who (leaf / 2) l2 r2)))
      let i1 := leaf / 2
      let cur1 ← ftsGuardChainM gd.pos.val r.val 1 who i1 false 0 PHYS_MID_1 cur
      let sib1 ← ftsGuardChainM gd.pos.val r.val 1 who (i1 ^^^ 1) false (PHYS_MID_1 - cw 1) (cw 1) (slot 1)
      let (l1, r1) := if i1 % 2 = 0 then (cur1, sib1) else (sib1, cur1)
      let cur ← pure (chainNodeOf (← hQuery (wireFtsNode gd.pos.val r.val 1 who (i1 / 2) l1 r1)))
      let i0 := i1 / 2
      let cur0 ← ftsGuardChainM gd.pos.val r.val 0 who i0 false 0 PHYS_MID_0 cur
      let sib0 ← ftsGuardChainM gd.pos.val r.val 0 who (i0 ^^^ 1) false (PHYS_MID_0 - cw 0) (cw 0) (slot 2)
      let (l0, r0) := if i0 % 2 = 0 then (cur0, sib0) else (sib0, cur0)
      let ans0 ← hQuery (wireFtsNode gd.pos.val r.val 0 who 0 l0 r0)
      pure (if r.val = 0 then merkleNodeOf ans0 else chainNodeOf ans0)) =
      labelNode v (.inr (ftsOwnerRootSite gd.pos r.val (ftsMidOwner gd r).val (ftsMidOwner gd r).isLt))) :
    cur = labelNode v (.inr (ftsOwnerRootSite gd.pos (r.val + 1) (ftsOwnerAt gd (r.val + 1)) (ftsOwnerAt_lt gd (r.val + 1)))) ∧
    ftsMidCovered sd gd r ∧
    (∀ (off : Fin 3),
      p.chains ⟨2 + 3 * (15 - r.val) + off.val, by have := r.isLt; have := off.isLt; unfold R_MID CHAIN_SLOTS at *; omega⟩ =
        (canonFtsMidRow v gd r).getD off.val 0) := by
  have hcw := decodeMidCw_valid (gd.midRanks r)
  have hc0 : ftsMidCw gd r 0 ≤ PHYS_MID_0 := hcw.1
  have hc1 : ftsMidCw gd r 1 ≤ PHYS_MID_1 := hcw.2.1
  have hc2 : ftsMidCw gd r 2 ≤ PHYS_MID_2 := le_trans hcw.2.2.1 (by decide)
  let who := ftsMidOwner gd r
  let lf := ftsMidLeaf gd r
  have hst := ftsMidStep_eq gd r
  -- Helper: invert one level j ∈ {0, 1, 2} of the mid-row tree
  have hlevel : ∀ (j : Fin L_MID) (curIdx : Fin (2 ^ (j.val + 1))) (curIn sibIn : Node),
      let pidx : Fin (2 ^ j.val) := ⟨curIdx.val / 2, by have hlt := curIdx.isLt; have hp : 2 ^ (j.val + 1) = 2 ^ j.val * 2 := Nat.pow_succ 2 j.val; omega⟩
      let sibIdx : Fin (2 ^ (j.val + 1)) := ⟨siblingIdx curIdx.val, siblingIdx_lt_pow (by omega) curIdx.isLt⟩
      let curTop := evalWithAnswerFn h (ftsGuardChainM gd.pos.val r.val j.val who.val curIdx.val false 0 (midPhysCap j.val) curIn)
      let sibTop := evalWithAnswerFn h (ftsGuardChainM gd.pos.val r.val j.val who.val (curIdx.val ^^^ 1) false (midPhysCap j.val - ftsMidCw gd r j) (ftsMidCw gd r j) sibIn)
      let (lt, rt) := if curIdx.val % 2 = 0 then (curTop, sibTop) else (sibTop, curTop)
      siteRed (.ftsMidNode gd.pos r who j pidx) (h (wireFtsNode gd.pos.val r.val j.val who.val pidx.val lt rt)) =
        labelNode v (.inr (.ftsMidNode gd.pos r who j pidx)) →
      curIn = labelNode v (ftsMidEdgeLabel gd.pos r who j curIdx 0 (Nat.zero_le _)) ∧
      sibIn = labelNode v (ftsMidEdgeLabel gd.pos r who j sibIdx (midPhysCap j.val - ftsMidCw gd r j) (Nat.sub_le _ _)) ∧
      disclosed (ftsMidEdgeLabel gd.pos r who j sibIdx (midPhysCap j.val - ftsMidCw gd r j) (Nat.sub_le _ _)) := by
    intro j curIdx curIn sibIn pidx sibIdx curTop sibTop hnode
    let mSite : Site := .ftsMidNode gd.pos r who j pidx
    set pr := if curIdx.val % 2 = 0 then (curTop, sibTop) else (sibTop, curTop)
    set lt := pr.1
    set rt := pr.2
    have hfr : frame (wireFtsNode gd.pos.val r.val j.val who.val pidx.val lt rt) = some (mSite, [lt, rt]) := by
      have hsq : siteQuery mSite [lt, rt] = wireFtsNode gd.pos.val r.val j.val who.val pidx.val lt rt := rfl
      rw [← hsq]; exact frame_siteQuery mSite [lt, rt] rfl (fun _ _ _ hc => by dsimp only [mSite] at hc; cases hc)
    have hne : mSite ≠ topRootSite := by intro hc; dsimp only [mSite, topRootSite] at hc; cases hc
    have hmatch := matchesSite_of_red hne hnode
    obtain ⟨hxs, hpd⟩ := hrun.circuitBind _ mSite [lt, rt] hfr hmatch
    simp only [mSite, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
    have h2l : 2 * pidx.val < 2 ^ (j.val + 1) := by have := pidx.isLt; rw [pow_succ]; omega
    have h2r : 2 * pidx.val + 1 < 2 ^ (j.val + 1) := by have := pidx.isLt; rw [pow_succ]; omega
    have hpar0 := hpd _ List.mem_cons_self
    have hpar1 := hpd _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hcur_sib :
        curTop = labelNode v (ftsMidEdgeLabel gd.pos r who j curIdx (midPhysCap j.val) le_rfl) ∧
        disclosed (ftsMidEdgeLabel gd.pos r who j curIdx (midPhysCap j.val) le_rfl) ∧
        sibTop = labelNode v (ftsMidEdgeLabel gd.pos r who j sibIdx (midPhysCap j.val) le_rfl) ∧
        disclosed (ftsMidEdgeLabel gd.pos r who j sibIdx (midPhysCap j.val) le_rfl) := by
      have htopLbl : ∀ (idx : Fin (2 ^ (j.val + 1))),
          ftsMidEdgeLabel gd.pos r who j idx (midPhysCap j.val) le_rfl =
            .inr (.ftsMidEdgeGuard gd.pos r who j idx ⟨midPhysCap j.val - 1, by have := midPhysCap_pos j.val; omega⟩) := by
        intro idx; have hp := midPhysCap_pos j.val
        have hfn : ∀ m (hm : m ≤ midPhysCap j.val), 0 < m →
            ftsMidEdgeLabel gd.pos r who j idx m hm = .inr (.ftsMidEdgeGuard gd.pos r who j idx ⟨m - 1, by omega⟩) := by
          intro m _ h0; cases m with | zero => omega | succ k => rfl
        exact hfn (midPhysCap j.val) le_rfl hp
      by_cases hev : curIdx.val % 2 = 0
      · have hcEq : (⟨2 * pidx.val, h2l⟩ : Fin (2 ^ (j.val + 1))) = curIdx := Fin.ext (by dsimp [pidx]; omega)
        have hsEq : (⟨2 * pidx.val + 1, h2r⟩ : Fin (2 ^ (j.val + 1))) = sibIdx := Fin.ext (by dsimp [pidx, sibIdx, siblingIdx]; rw [if_pos hev]; omega)
        simp only [lt, rt, pr, hev, ↓reduceIte] at hxs
        rw [htopLbl curIdx, htopLbl sibIdx, ← hcEq, ← hsEq]
        exact ⟨hxs.1, hpar0, hxs.2, hpar1⟩
      · have hcEq : (⟨2 * pidx.val + 1, h2r⟩ : Fin (2 ^ (j.val + 1))) = curIdx := Fin.ext (by dsimp [pidx]; omega)
        have hsEq : (⟨2 * pidx.val, h2l⟩ : Fin (2 ^ (j.val + 1))) = sibIdx := Fin.ext (by dsimp [pidx, sibIdx, siblingIdx]; rw [if_neg hev]; omega)
        simp only [lt, rt, pr, hev, ↓reduceIte] at hxs
        rw [htopLbl curIdx, htopLbl sibIdx, ← hcEq, ← hsEq]
        exact ⟨hxs.2, hpar1, hxs.1, hpar0⟩
    have hcurBack := ftsGuardChainM_midEdge_backward hrun gd.pos r who j curIdx (midPhysCap j.val) 0 (by omega) curIn
      (by simpa [Nat.zero_add] using hcur_sib.1) (by simpa [Nat.zero_add] using hcur_sib.2.1)
    have hcwLe := ftsMidCw_le_physCap gd r j
    have hsibXor : curIdx.val ^^^ 1 = sibIdx.val := (siblingIdx_eq_xor_one curIdx.val).symm
    have hsibBack := ftsGuardChainM_midEdge_backward hrun gd.pos r who j sibIdx (ftsMidCw gd r j)
      (midPhysCap j.val - ftsMidCw gd r j) (by omega) sibIn
      (by simpa [sibTop, hsibXor, Nat.sub_add_cancel hcwLe] using hcur_sib.2.2.1)
      (by simpa [Nat.sub_add_cancel hcwLe] using hcur_sib.2.2.2)
    exact ⟨hcurBack.1, hsibBack.1, hsibBack.2⟩
  -- Unfold the 3 levels (j = 0, then j = 1, then j = 2)
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, hst] at hstep
  simp only [ftsOwnerRootSite, r.isLt, ↓reduceDIte] at hstep
  let slot := fun off => if hc : 2 + 3 * (15 - r.val) + off < CHAIN_SLOTS then p.chains ⟨2 + 3 * (15 - r.val) + off, hc⟩ else 0
  let cur2 := evalWithAnswerFn h (ftsGuardChainM gd.pos.val r.val 2 who.val lf.val false 0 PHYS_MID_2 cur)
  let sib2 := evalWithAnswerFn h (ftsGuardChainM gd.pos.val r.val 2 who.val (lf.val ^^^ 1) false (PHYS_MID_2 - ftsMidCw gd r 2) (ftsMidCw gd r 2) (slot 0))
  let pr2 := if lf.val % 2 = 0 then (cur2, sib2) else (sib2, cur2)
  let curIn1 := chainNodeOf (h (wireFtsNode gd.pos.val r.val 2 who.val (lf.val / 2) pr2.1 pr2.2))
  let cur1 := evalWithAnswerFn h (ftsGuardChainM gd.pos.val r.val 1 who.val (lf.val / 2) false 0 PHYS_MID_1 curIn1)
  let sib1 := evalWithAnswerFn h (ftsGuardChainM gd.pos.val r.val 1 who.val (lf.val / 2 ^^^ 1) false (PHYS_MID_1 - ftsMidCw gd r 1) (ftsMidCw gd r 1) (slot 1))
  let pr1 := if (lf.val / 2) % 2 = 0 then (cur1, sib1) else (sib1, cur1)
  let curIn0 := chainNodeOf (h (wireFtsNode gd.pos.val r.val 1 who.val (lf.val / 2 / 2) pr1.1 pr1.2))
  have hi0Lt : lf.val / 2 / 2 < 2 ^ (0 + 1) := by have := lf.isLt; omega
  have hdiv0 : lf.val / 2 / 2 / 2 = 0 := by have := lf.isLt; omega
  have hlev0 := hlevel ⟨0, by decide⟩ ⟨lf.val / 2 / 2, hi0Lt⟩ curIn0 (slot 2) (by
    have hp0 : (⟨lf.val / 2 / 2 / 2, by omega⟩ : Fin (2 ^ 0)) = ⟨0, by decide⟩ := Fin.ext hdiv0
    rw [hp0]
    simp only [siteRed, and_true]
    exact hstep)
  have hi1Lt : lf.val / 2 < 2 ^ (1 + 1) := by have := lf.isLt; omega
  have hlev1 := hlevel ⟨1, by decide⟩ ⟨lf.val / 2, hi1Lt⟩ curIn1 (slot 1) (by
    have hlbl1 : ftsMidEdgeLabel gd.pos r who ⟨0, by decide⟩ ⟨lf.val / 2 / 2, hi0Lt⟩ 0 (Nat.zero_le _) =
        .inr (.ftsMidNode gd.pos r who ⟨1, by decide⟩ ⟨lf.val / 2 / 2, hi0Lt⟩) := rfl
    rw [hlbl1] at hlev0
    simp only [siteRed, Nat.one_ne_zero, and_false, ↓reduceIte]
    exact hlev0.1)
  have hlev2 := hlevel ⟨2, by decide⟩ lf cur (slot 0) (by
    have hlbl2 : ftsMidEdgeLabel gd.pos r who ⟨1, by decide⟩ ⟨lf.val / 2, hi1Lt⟩ 0 (Nat.zero_le _) =
        .inr (.ftsMidNode gd.pos r who ⟨2, by decide⟩ ⟨lf.val / 2, hi1Lt⟩) := rfl
    rw [hlbl2] at hlev1
    simp only [siteRed, show (2 : Nat) ≠ 0 by decide, and_false, ↓reduceIte]
    exact hlev1.1)
  have hcurChild : cur = labelNode v (.inr (ftsOwnerRootSite gd.pos (r.val + 1)
      (ftsOwnerAt gd (r.val + 1)) (ftsOwnerAt_lt gd (r.val + 1)))) := by
    have hlbl3 : ftsMidEdgeLabel gd.pos r who ⟨2, by decide⟩ lf 0 (Nat.zero_le _) =
        .inr (ftsOwnerRootSite gd.pos (r.val + 1) (childOwner r.val who.val lf.val) (childOwner_lt _ _ _)) := rfl
    rw [hlbl3] at hlev2
    have hch := childOwner_ftsMidOwner gd r
    have hfn : ∀ a b (ha : a < ftsRowWidth (r.val + 1)) (hb : b < ftsRowWidth (r.val + 1)),
        a = b → ftsOwnerRootSite gd.pos (r.val + 1) a ha = ftsOwnerRootSite gd.pos (r.val + 1) b hb := by
      rintro _ _ _ _ rfl; rfl
    exact hlev2.1.trans (congrArg (fun x => labelNode v (.inr x)) (hfn _ _ _ _ hch))
  refine ⟨hcurChild, ?_, ?_⟩
  · -- ftsMidCovered sd gd r
    intro j
    fin_cases j
    · -- j = 0
      have hd0 := hrun.ftsMidEdgeDisclosed gd.pos r who ⟨0, by decide⟩ _ _ _ hlev0.2.2
      have hdiv4 : lf.val / 2 / 2 = lf.val / 4 := by omega
      rcases hd0 with hext | ⟨q, hq, hqp, hqo, hq1 | ⟨hq2, hq3⟩⟩
      · exact Or.inl fun x hx => hext x (by simpa [hdiv4] using hx)
      · exact Or.inr ⟨q, hq, hqp, hqo, Or.inl (by simpa [hdiv4] using hq1)⟩
      · refine Or.inr ⟨q, hq, hqp, hqo, Or.inr ⟨?_, ?_⟩⟩
        · have := siblingIdx_inj (by simpa [hdiv4] using hq2); simpa [lf] using this
        · have h1 : ftsMidCw q r 0 ≤ midPhysCap 0 := ftsMidCw_le_physCap q r 0; have h2 : ftsMidCw gd r 0 ≤ midPhysCap 0 := ftsMidCw_le_physCap gd r 0; have h3 : midPhysCap 0 - ftsMidCw q r 0 ≤ midPhysCap 0 - ftsMidCw gd r 0 := hq3; show ftsMidCw gd r 0 ≤ ftsMidCw q r 0; omega
    · -- j = 1
      have hd1 := hrun.ftsMidEdgeDisclosed gd.pos r who ⟨1, by decide⟩ _ _ _ hlev1.2.2
      rcases hd1 with hext | ⟨q, hq, hqp, hqo, hq1 | ⟨hq2, hq3⟩⟩
      · exact Or.inl fun x hx => hext x (by simpa using hx)
      · exact Or.inr ⟨q, hq, hqp, hqo, Or.inl (by simpa using hq1)⟩
      · refine Or.inr ⟨q, hq, hqp, hqo, Or.inr ⟨?_, ?_⟩⟩
        · have := siblingIdx_inj (by simpa using hq2); simpa [lf] using this
        · have h1 : ftsMidCw q r 1 ≤ midPhysCap 1 := ftsMidCw_le_physCap q r 1; have h2 : ftsMidCw gd r 1 ≤ midPhysCap 1 := ftsMidCw_le_physCap gd r 1; have h3 : midPhysCap 1 - ftsMidCw q r 1 ≤ midPhysCap 1 - ftsMidCw gd r 1 := hq3; show ftsMidCw gd r 1 ≤ ftsMidCw q r 1; omega
    · -- j = 2
      have hd2 := hrun.ftsMidEdgeDisclosed gd.pos r who ⟨2, by decide⟩ _ _ _ hlev2.2.2
      rcases hd2 with hext | ⟨q, hq, hqp, hqo, hq1 | ⟨hq2, hq3⟩⟩
      · exact Or.inl fun x hx => hext x (by simpa using hx)
      · exact Or.inr ⟨q, hq, hqp, hqo, Or.inl (by simpa using hq1)⟩
      · refine Or.inr ⟨q, hq, hqp, hqo, Or.inr ⟨?_, ?_⟩⟩
        · have := siblingIdx_inj (by simpa using hq2); simpa [lf] using this
        · have h1 : ftsMidCw q r 2 ≤ midPhysCap 2 := ftsMidCw_le_physCap q r 2; have h2 : ftsMidCw gd r 2 ≤ midPhysCap 2 := ftsMidCw_le_physCap gd r 2; have h3 : midPhysCap 2 - ftsMidCw q r 2 ≤ midPhysCap 2 - ftsMidCw gd r 2 := hq3; show ftsMidCw gd r 2 ≤ ftsMidCw q r 2; omega
  · -- Exact slots p.chains[cbase + off]
    intro off
    have hlt0 : 2 + 3 * (15 - r.val) + 0 < CHAIN_SLOTS := by have := r.isLt; unfold R_MID CHAIN_SLOTS at *; omega
    have hlt1 : 2 + 3 * (15 - r.val) + 1 < CHAIN_SLOTS := by have := r.isLt; unfold R_MID CHAIN_SLOTS at *; omega
    have hlt2 : 2 + 3 * (15 - r.val) + 2 < CHAIN_SLOTS := by have := r.isLt; unfold R_MID CHAIN_SLOTS at *; omega
    fin_cases off
    · have h0 := hlev2.2.1
      simp only [slot, hlt0, ↓reduceDIte] at h0
      exact h0
    · have h1 := hlev1.2.1
      simp only [slot, hlt1, ↓reduceDIte] at h1
      exact h1
    · have hdiv4 : lf.val / 2 / 2 = lf.val / 4 := by omega
      have hfn : ∀ a b (ha : a < 2 ^ (0 + 1)) (hb : b < 2 ^ (0 + 1)), a = b →
          ftsMidEdgeLabel gd.pos r who ⟨0, by decide⟩ ⟨a, ha⟩ (midPhysCap 0 - ftsMidCw gd r 0) (Nat.sub_le _ _) =
          ftsMidEdgeLabel gd.pos r who ⟨0, by decide⟩ ⟨b, hb⟩ (midPhysCap 0 - ftsMidCw gd r 0) (Nat.sub_le _ _) := by
        rintro _ _ _ _ rfl; rfl
      have h2 := hlev0.2.1
      simp only [slot, hlt2, ↓reduceDIte] at h2
      dsimp only
      rw [h2]; simp only [canonFtsMidRow, List.getD_cons_succ, List.getD_cons_zero]
      exact congrArg (labelNode v) (hfn _ _ _ _ (by rw [hdiv4]))

/-- Full FTS backward theorem: from `ftsVerifyM gd p = forestChildren v gd.pos`, recovers
    `ftsDigestCoveredGT sd gd` AND exact equality of `p.step1[4]`, `p.chains[0..49]`, `p.merkle[0..2]`. -/
theorem ftsVerifyM_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {sw : SignedWots} {sd : List HMsgOut} (hrun : GoodVerificationRun h v disclosed sw sd)
    (gd : HMsgOut) (p : ParsedSig)
    (hfts : evalWithAnswerFn h (ftsVerifyM gd p) = forestChildren v gd.pos) :
    ftsDigestCoveredGT sd gd ∧
    p.step1 ⟨4, by decide⟩ = canonFtsS1 v gd ∧
    (∀ k : Fin 50, p.chains ⟨k.val, by have := k.isLt; unfold CHAIN_SLOTS; omega⟩ =
      (canonFtsChains v gd).getD k.val 0) ∧
    (∀ k : Fin 3, p.merkle ⟨k.val, by have := k.isLt; unfold MERKLE_SLOTS; omega⟩ =
      (canonFtsUpperAuth v gd).getD k.val 0) := by
  -- 1. Invert upper u = 3 Merkle tree
  unfold ftsVerifyM at hfts
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure] at hfts
  set u0 := gd.path53.toNat / 2 ^ 50
  have hu0_eq_idx : u0 = (ftsUIdx gd).val := rfl
  have hu8 : u0 < 8 := (ftsUIdx gd).isLt
  set curMid := evalWithAnswerFn h (ftsVerifyMidGo gd p R_MID _)
  set s0 := p.merkle ⟨0, by decide⟩
  set pr0 := if u0 % 2 = 0 then (curMid, s0) else (s0, curMid)
  set ul0 := pr0.1
  set ur0 := pr0.2
  set curU1 := merkleNodeOf (h (wireFtsNode gd.pos.val S_UPPER 0 0 (u0 / 2) ul0 ur0))
  set s1 := p.merkle ⟨1, by decide⟩
  set pr1 := if (u0 / 2) % 2 = 0 then (curU1, s1) else (s1, curU1)
  set ul1 := pr1.1
  set ur1 := pr1.2
  set curU2 := merkleNodeOf (h (wireFtsNode gd.pos.val S_UPPER 1 0 (u0 / 4) ul1 ur1))
  set s2 := p.merkle ⟨2, by decide⟩
  have hpair2 := pair_bind_split (idx := u0 / 4) hfts
  have hu2_eq : curU2 = labelNode v (.inr (ftsUpperSite gd.pos 2 (u0 / 4) (by decide) (by unfold U_TOP; omega))) ∧
      s2 = (canonFtsUpperAuth v gd).getD 2 0 := by
    have h01 : u0 / 4 = 0 ∨ u0 / 4 = 1 := by omega
    rcases h01 with h0 | h1
    · simp only [h0, Nat.zero_mod, ↓reduceIte] at hpair2
      refine ⟨hpair2.1.trans ?_, hpair2.2.trans ?_⟩
      · simp [forestChildren, ftsUpperSite, h0]
      · simp [forestChildren, canonFtsUpperAuth, siblingIdx, ftsUpperSite, ← hu0_eq_idx, h0]
    · simp only [h1, Nat.one_mod, one_ne_zero, ↓reduceIte] at hpair2
      refine ⟨hpair2.1.trans ?_, hpair2.2.trans ?_⟩
      · simp [forestChildren, ftsUpperSite, h1]
      · simp [forestChildren, canonFtsUpperAuth, siblingIdx, ftsUpperSite, ← hu0_eq_idx, h1]
  -- Bind upper k = 1
  have hfrU1 : frame (wireFtsNode gd.pos.val S_UPPER 1 0 (u0 / 4) ul1 ur1) =
      some (.ftsUpper gd.pos ⟨1, by decide⟩ ⟨u0 / 4, by change u0 / 4 < 2; omega⟩, [ul1, ur1]) := by
    have hsq : siteQuery (.ftsUpper gd.pos ⟨1, by decide⟩ ⟨u0 / 4, by change u0 / 4 < 2; omega⟩) [ul1, ur1] =
        wireFtsNode gd.pos.val S_UPPER 1 0 (u0 / 4) ul1 ur1 := rfl
    rw [← hsq]; exact frame_siteQuery _ [ul1, ur1] rfl (fun _ _ _ hc => by cases hc)
  have hmU1 : matchesSite v (.ftsUpper gd.pos ⟨1, by decide⟩ ⟨u0 / 4, by change u0 / 4 < 2; omega⟩)
      (h (wireFtsNode gd.pos.val S_UPPER 1 0 (u0 / 4) ul1 ur1)) :=
    matchesSite_of_red (by intro hc; cases hc) (by simpa [siteRed, ftsUpperSite] using hu2_eq.1)
  obtain ⟨hxsU1, _⟩ := hrun.circuitBind _ _ [ul1, ur1] hfrU1 hmU1
  simp only [parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxsU1
  have hpair1 := pair_bind_split (idx := u0 / 2) (Prod.ext hxsU1.1 hxsU1.2)
  have hu1_eq : curU1 = labelNode v (.inr (ftsUpperSite gd.pos 1 (u0 / 2) (by decide) (by unfold U_TOP; omega))) ∧
      s1 = (canonFtsUpperAuth v gd).getD 1 0 := by
    have hfn : ∀ a b (ha : a < 4) (hb : b < 4), a = b →
        ftsUpperSite gd.pos 1 a (by decide) ha = ftsUpperSite gd.pos 1 b (by decide) hb := by
      rintro _ _ _ _ rfl; rfl
    by_cases hev : (u0 / 2) % 2 = 0
    · simp only [hev, ↓reduceIte] at hpair1
      refine ⟨hpair1.1.trans (congrArg (fun x => labelNode v (.inr x)) (hfn _ _ _ _ (by omega))),
              hpair1.2.trans ?_⟩
      simp only [canonFtsUpperAuth, List.getD_cons_succ, List.getD_cons_zero]
      exact congrArg (fun x => labelNode v (.inr x)) (hfn _ _ _ _ (by simp [← hu0_eq_idx, siblingIdx, hev]; omega))
    · simp only [hev, ↓reduceIte] at hpair1
      refine ⟨hpair1.1.trans (congrArg (fun x => labelNode v (.inr x)) (hfn _ _ _ _ (by omega))),
              hpair1.2.trans ?_⟩
      simp only [canonFtsUpperAuth, List.getD_cons_succ, List.getD_cons_zero]
      exact congrArg (fun x => labelNode v (.inr x)) (hfn _ _ _ _ (by simp [← hu0_eq_idx, siblingIdx, hev]; omega))
  -- Bind upper k = 0
  have hfrU0 : frame (wireFtsNode gd.pos.val S_UPPER 0 0 (u0 / 2) ul0 ur0) =
      some (.ftsUpper gd.pos ⟨0, by decide⟩ ⟨u0 / 2, by change u0 / 2 < 4; omega⟩, [ul0, ur0]) := by
    have hsq : siteQuery (.ftsUpper gd.pos ⟨0, by decide⟩ ⟨u0 / 2, by change u0 / 2 < 4; omega⟩) [ul0, ur0] =
        wireFtsNode gd.pos.val S_UPPER 0 0 (u0 / 2) ul0 ur0 := rfl
    rw [← hsq]; exact frame_siteQuery _ [ul0, ur0] rfl (fun _ _ _ hc => by cases hc)
  have hmU0 : matchesSite v (.ftsUpper gd.pos ⟨0, by decide⟩ ⟨u0 / 2, by change u0 / 2 < 4; omega⟩)
      (h (wireFtsNode gd.pos.val S_UPPER 0 0 (u0 / 2) ul0 ur0)) :=
    matchesSite_of_red (by intro hc; cases hc) (by simpa [siteRed, ftsUpperSite] using hu1_eq.1)
  obtain ⟨hxsU0, _⟩ := hrun.circuitBind _ _ [ul0, ur0] hfrU0 hmU0
  simp only [parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxsU0
  have hpair0 := pair_bind_split (idx := u0) (Prod.ext hxsU0.1 hxsU0.2)
  have hu0_eq : curMid = labelNode v (.inr (ftsOwnerRootSite gd.pos 0 (ftsOwnerAt gd 0) (ftsOwnerAt_lt gd 0))) ∧
      s0 = (canonFtsUpperAuth v gd).getD 0 0 := by
    have hfn : ∀ a b (ha : a < 8) (hb : b < 8), a = b →
        ftsUpperSite gd.pos 0 a (by decide) ha = ftsUpperSite gd.pos 0 b (by decide) hb := by
      rintro _ _ _ _ rfl; rfl
    have hown0 : ftsOwnerAt gd 0 = u0 := ftsOwnerAt_zero gd
    by_cases hev : u0 % 2 = 0
    · simp only [hev, ↓reduceIte] at hpair0
      refine ⟨hpair0.1.trans ?_, hpair0.2.trans ?_⟩
      · simp only [ftsOwnerRootSite, show (0 : Nat) < R_MID by decide, ↓reduceDIte]
        have hfin : (⟨2 * (u0 / 2), by change 2 * (u0 / 2) < 8; omega⟩ : Fin (ftsRowWidth 0)) = ⟨ftsOwnerAt gd 0, ftsOwnerAt_lt gd 0⟩ :=
          Fin.ext (by dsimp only; rw [hown0]; omega)
        simp only [ftsUpperSite, hfin]; rfl
      · simp only [canonFtsUpperAuth, List.getD_cons_zero]
        exact congrArg (fun x => labelNode v (.inr x)) (hfn _ _ _ _ (by simp [← hu0_eq_idx, siblingIdx, hev]; omega))
    · simp only [hev, ↓reduceIte] at hpair0
      refine ⟨hpair0.1.trans ?_, hpair0.2.trans ?_⟩
      · simp only [ftsOwnerRootSite, show (0 : Nat) < R_MID by decide, ↓reduceDIte]
        have hfin : (⟨2 * (u0 / 2) + 1, by change 2 * (u0 / 2) + 1 < 8; omega⟩ : Fin (ftsRowWidth 0)) = ⟨ftsOwnerAt gd 0, ftsOwnerAt_lt gd 0⟩ :=
          Fin.ext (by dsimp only; rw [hown0]; omega)
        simp only [ftsUpperSite, hfin]; rfl
      · simp only [canonFtsUpperAuth, List.getD_cons_zero]
        exact congrArg (fun x => labelNode v (.inr x)) (hfn _ _ _ _ (by simp [← hu0_eq_idx, siblingIdx, hev]; omega))
  -- 2. Invert ftsVerifyMidGo (rows 0 up to 15)
  have hmidBack : ∀ (rem : Nat) (hrem : rem ≤ R_MID) (curIn : Node),
      evalWithAnswerFn h (ftsVerifyMidGo gd p rem curIn) =
        labelNode v (.inr (ftsOwnerRootSite gd.pos 0 (ftsOwnerAt gd 0) (ftsOwnerAt_lt gd 0))) →
      curIn = labelNode v (.inr (ftsOwnerRootSite gd.pos rem (ftsOwnerAt gd rem) (ftsOwnerAt_lt gd rem))) ∧
      (∀ r : Fin R_MID, r.val < rem → ftsMidCovered sd gd r ∧
        ∀ off : Fin 3,
          p.chains ⟨2 + 3 * (15 - r.val) + off.val, by have := r.isLt; have := off.isLt; unfold R_MID CHAIN_SLOTS at *; omega⟩ =
            (canonFtsMidRow v gd r).getD off.val 0) := by
    intro rem
    induction rem with
    | zero =>
      intro _ curIn heq
      simp only [ftsVerifyMidGo, evalWithAnswerFn_pure] at heq
      exact ⟨heq, fun r hr => by omega⟩
    | succ rem ih =>
      intro hrem curIn heq
      let rFin : Fin R_MID := ⟨rem, by omega⟩
      unfold ftsVerifyMidGo at heq
      simp only [evalWithAnswerFn_bind, show rem < R_MID by omega, ↓reduceDIte] at heq
      obtain ⟨hnext, hprev⟩ := ih (by omega) _ heq
      have hownR : ftsOwnerAt gd rem = (ftsMidOwner gd rFin).val := by simp [ftsOwnerAt, rFin.isLt, rFin]
      have hnext' := hnext.trans (congrArg (fun x => labelNode v (.inr x)) (by
        have hfn : ∀ a b (ha : a < ftsRowWidth rem) (hb : b < ftsRowWidth rem), a = b →
            ftsOwnerRootSite gd.pos rem a ha = ftsOwnerRootSite gd.pos rem b hb := by rintro _ _ _ _ rfl; rfl
        exact hfn (ftsOwnerAt gd rem) (ftsMidOwner gd rFin).val (ftsOwnerAt_lt gd rem) (ftsMidOwner gd rFin).isLt hownR))
      obtain ⟨hcurIn, hcovR, hslotsR⟩ := ftsMidRow_verify_backward hrun gd p rFin curIn (by simpa [evalWithAnswerFn_bind] using hnext')
      refine ⟨hcurIn, fun r' hr' => ?_⟩
      by_cases heqr : r'.val = rem
      · have hrf : r' = rFin := Fin.ext heqr
        subst hrf; exact ⟨hcovR, hslotsR⟩
      · exact hprev r' (by omega)
  obtain ⟨htermRoot, hmidAll⟩ := hmidBack R_MID le_rfl _ hu0_eq.1
  -- 3. Invert terminal SdT2 row s = 16
  let who15 := ftsTermOwner gd
  let x15 := ftsTermLeaf gd
  have hcwT := decodeTermCw_valid gd.termRank
  have htermLevel : ∀ (j : Fin L_TERM) (curIdx : Fin (2 ^ (j.val + 1))) (curIn sibIn : Node),
      let pidx : Fin (2 ^ j.val) := ⟨curIdx.val / 2, by have hlt := curIdx.isLt; have hp : 2 ^ (j.val + 1) = 2 ^ j.val * 2 := Nat.pow_succ 2 j.val; omega⟩
      let sibIdx : Fin (2 ^ (j.val + 1)) := ⟨siblingIdx curIdx.val, siblingIdx_lt_pow (by omega) curIdx.isLt⟩
      let curTop := evalWithAnswerFn h (ftsGuardChainM gd.pos.val S_TERM j.val who15.val curIdx.val false 0 (termCap j.val) curIn)
      let sibTop := evalWithAnswerFn h (ftsGuardChainM gd.pos.val S_TERM j.val who15.val (curIdx.val ^^^ 1) false (termCap j.val - ftsTermCw gd ⟨j.val, by have := j.isLt; unfold L_TERM at *; omega⟩) (ftsTermCw gd ⟨j.val, by have := j.isLt; unfold L_TERM at *; omega⟩) sibIn)
      let (lt, rt) := if curIdx.val % 2 = 0 then (curTop, sibTop) else (sibTop, curTop)
      chainNodeOf (h (wireFtsNode gd.pos.val S_TERM j.val who15.val pidx.val lt rt)) =
        labelNode v (.inr (.ftsTermNode gd.pos who15 j pidx)) →
      curIn = labelNode v (ftsTermEdgeLabel gd.pos who15 j curIdx 0 (Nat.zero_le _)) ∧
      sibIn = labelNode v (ftsTermEdgeLabel gd.pos who15 j sibIdx (termCap j.val - ftsTermCw gd ⟨j.val, by have := j.isLt; unfold L_TERM at *; omega⟩) (Nat.sub_le _ _)) ∧
      disclosed (ftsTermEdgeLabel gd.pos who15 j sibIdx (termCap j.val - ftsTermCw gd ⟨j.val, by have := j.isLt; unfold L_TERM at *; omega⟩) (Nat.sub_le _ _)) := by
    intro j curIdx curIn sibIn pidx sibIdx curTop sibTop hnode
    let mSite : Site := .ftsTermNode gd.pos who15 j pidx
    set pr := if curIdx.val % 2 = 0 then (curTop, sibTop) else (sibTop, curTop)
    set lt := pr.1
    set rt := pr.2
    have hfr : frame (wireFtsNode gd.pos.val S_TERM j.val who15.val pidx.val lt rt) = some (mSite, [lt, rt]) := by
      have hsq : siteQuery mSite [lt, rt] = wireFtsNode gd.pos.val S_TERM j.val who15.val pidx.val lt rt := rfl
      rw [← hsq]; exact frame_siteQuery mSite [lt, rt] rfl (fun _ _ _ hc => by dsimp only [mSite] at hc; cases hc)
    have hmatch := matchesSite_of_red (s := mSite) (by intro hc; dsimp only [mSite, topRootSite] at hc; cases hc) (by simpa [mSite, siteRed] using hnode)
    obtain ⟨hxs, hpd⟩ := hrun.circuitBind _ mSite [lt, rt] hfr hmatch
    simp only [mSite, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
    have h2l : 2 * pidx.val < 2 ^ (j.val + 1) := by have := pidx.isLt; rw [pow_succ]; omega
    have h2r : 2 * pidx.val + 1 < 2 ^ (j.val + 1) := by have := pidx.isLt; rw [pow_succ]; omega
    have hpar0 := hpd _ List.mem_cons_self
    have hpar1 := hpd _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have htopLbl : ∀ (idx : Fin (2 ^ (j.val + 1))),
        ftsTermEdgeLabel gd.pos who15 j idx (termCap j.val) le_rfl =
          .inr (.ftsTermEdgeGuard gd.pos who15 j idx ⟨termCap j.val - 1, by have := termCap_pos j.val; omega⟩) := by
      intro idx; have hp := termCap_pos j.val
      have hfn : ∀ m (hm : m ≤ termCap j.val), 0 < m →
          ftsTermEdgeLabel gd.pos who15 j idx m hm = .inr (.ftsTermEdgeGuard gd.pos who15 j idx ⟨m - 1, by omega⟩) := by
        intro m _ h0; cases m with | zero => omega | succ k => rfl
      exact hfn (termCap j.val) le_rfl hp
    have hcur_sib :
        curTop = labelNode v (ftsTermEdgeLabel gd.pos who15 j curIdx (termCap j.val) le_rfl) ∧
        disclosed (ftsTermEdgeLabel gd.pos who15 j curIdx (termCap j.val) le_rfl) ∧
        sibTop = labelNode v (ftsTermEdgeLabel gd.pos who15 j sibIdx (termCap j.val) le_rfl) ∧
        disclosed (ftsTermEdgeLabel gd.pos who15 j sibIdx (termCap j.val) le_rfl) := by
      by_cases hev : curIdx.val % 2 = 0
      · have hcEq : (⟨2 * pidx.val, h2l⟩ : Fin (2 ^ (j.val + 1))) = curIdx := Fin.ext (by dsimp [pidx]; omega)
        have hsEq : (⟨2 * pidx.val + 1, h2r⟩ : Fin (2 ^ (j.val + 1))) = sibIdx := Fin.ext (by dsimp [pidx, sibIdx, siblingIdx]; rw [if_pos hev]; omega)
        simp only [lt, rt, pr, hev, ↓reduceIte] at hxs
        rw [htopLbl curIdx, htopLbl sibIdx, ← hcEq, ← hsEq]
        exact ⟨hxs.1, hpar0, hxs.2, hpar1⟩
      · have hcEq : (⟨2 * pidx.val + 1, h2r⟩ : Fin (2 ^ (j.val + 1))) = curIdx := Fin.ext (by dsimp [pidx]; omega)
        have hsEq : (⟨2 * pidx.val, h2l⟩ : Fin (2 ^ (j.val + 1))) = sibIdx := Fin.ext (by dsimp [pidx, sibIdx, siblingIdx]; rw [if_neg hev]; omega)
        simp only [lt, rt, pr, hev, ↓reduceIte] at hxs
        rw [htopLbl curIdx, htopLbl sibIdx, ← hcEq, ← hsEq]
        exact ⟨hxs.2, hpar1, hxs.1, hpar0⟩
    have hcurBack := ftsGuardChainM_termEdge_backward hrun gd.pos who15 j curIdx (termCap j.val) 0 (by omega) curIn
      (by simpa [Nat.zero_add] using hcur_sib.1) (by simpa [Nat.zero_add] using hcur_sib.2.1)
    have hcwLe := ftsTermCw_le_cap gd ⟨j.val, by have := j.isLt; unfold L_TERM at *; omega⟩
    have hsibXor : curIdx.val ^^^ 1 = sibIdx.val := (siblingIdx_eq_xor_one curIdx.val).symm
    have hsibBack := ftsGuardChainM_termEdge_backward hrun gd.pos who15 j sibIdx
      (ftsTermCw gd ⟨j.val, by have := j.isLt; unfold L_TERM at *; omega⟩)
      (termCap j.val - ftsTermCw gd ⟨j.val, by have := j.isLt; unfold L_TERM at *; omega⟩) (by dsimp only at hcwLe; omega) sibIn
      (by simpa [sibTop, hsibXor, Nat.sub_add_cancel hcwLe] using hcur_sib.2.2.1)
      (by simpa [Nat.sub_add_cancel hcwLe] using hcur_sib.2.2.2)
    exact ⟨hcurBack.1, hsibBack.1, hsibBack.2⟩
  let gtop := evalWithAnswerFn h (ftsGuardChainM gd.pos.val S_TERM 2 who15.val x15.val true
      (CAPS_TERM_2 - ftsTermCw gd 2) (ftsTermCw gd 2) (p.step1 ⟨4, by decide⟩))
  let curLf := chainNodeOf (h (wireFtsLeaf gd.pos.val who15.val x15.val gtop))
  let curT1 := evalWithAnswerFn h (ftsGuardChainM gd.pos.val S_TERM 1 who15.val x15.val false 0 CAPS_TERM_1 curLf)
  let sibT1 := evalWithAnswerFn h (ftsGuardChainM gd.pos.val S_TERM 1 who15.val (x15.val ^^^ 1) false
      (CAPS_TERM_1 - ftsTermCw gd 1) (ftsTermCw gd 1) (p.chains ⟨0, by decide⟩))
  let prT1 := if x15.val % 2 = 0 then (curT1, sibT1) else (sibT1, curT1)
  let curT0In := chainNodeOf (h (wireFtsNode gd.pos.val S_TERM 1 who15.val (x15.val / 2) prT1.1 prT1.2))
  simp only [ftsOwnerRootSite, show ¬ R_MID < R_MID by decide, ↓reduceDIte] at htermRoot
  have hown16 : ftsOwnerAt gd R_MID = who15.val := ftsOwnerAt_term gd
  have hwf : (⟨ftsOwnerAt gd R_MID, by simpa [ftsRowWidth, R_MID, W_FULL] using ftsOwnerAt_lt gd R_MID⟩ : Fin W_FULL) = who15 :=
    Fin.ext hown16
  rw [hwf] at htermRoot
  have hx0Lt : x15.val / 2 < 2 ^ (0 + 1) := by have := x15.isLt; omega
  have ht0 := htermLevel ⟨0, by decide⟩ ⟨x15.val / 2, hx0Lt⟩ curT0In (p.chains ⟨1, by decide⟩) (by
    have hp0 : (⟨x15.val / 2 / 2, by have := x15.isLt; omega⟩ : Fin (2 ^ 0)) = ⟨0, by decide⟩ := Fin.ext (by have := x15.isLt; omega)
    rw [hp0]
    exact htermRoot)
  have ht1 := htermLevel ⟨1, by decide⟩ x15 curLf (p.chains ⟨0, by decide⟩) (by
    have hlbl : ftsTermEdgeLabel gd.pos who15 ⟨0, by decide⟩ ⟨x15.val / 2, hx0Lt⟩ 0 (Nat.zero_le _) =
        .inr (.ftsTermNode gd.pos who15 ⟨1, by decide⟩ ⟨x15.val / 2, hx0Lt⟩) := rfl
    rw [hlbl] at ht0
    exact ht0.1)
  -- Invert Tag 5 H_fts_leaf & leaf guard
  have hfrLf : frame (wireFtsLeaf gd.pos.val who15.val x15.val gtop) = some (.ftsTermLeaf gd.pos who15 x15, [gtop]) := by
    have hsq : siteQuery (.ftsTermLeaf gd.pos who15 x15) [gtop] = wireFtsLeaf gd.pos.val who15.val x15.val gtop := rfl
    rw [← hsq]; exact frame_siteQuery _ [gtop] rfl (fun _ _ _ hc => by cases hc)
  have hmLf := matchesSite_of_red (s := .ftsTermLeaf gd.pos who15 x15) (by intro hc; cases hc)
    (by simpa [siteRed, ftsTermEdgeLabel] using ht1.1)
  obtain ⟨hxsLf, hpdLf⟩ := hrun.circuitBind _ (.ftsTermLeaf gd.pos who15 x15) [gtop] hfrLf hmLf
  simp only [parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxsLf
  have hlfGuardTop : ftsTermLeafLabel gd.pos who15 x15 CAPS_TERM_2 le_rfl =
      .inr (.ftsTermLeafGuard gd.pos who15 x15 ⟨CAPS_TERM_2 - 1, by decide⟩) := rfl
  have hcap2g : ftsTermCw gd 2 ≤ CAPS_TERM_2 := ftsTermCw_le_cap gd 2
  have hlfBack := ftsGuardChainM_termLeaf_backward hrun gd.pos who15 x15 (ftsTermCw gd 2)
    (CAPS_TERM_2 - ftsTermCw gd 2) (by omega)
    (p.step1 ⟨4, by decide⟩)
    (by simpa [Nat.sub_add_cancel hcap2g, hlfGuardTop] using hxsLf)
    (by simpa [Nat.sub_add_cancel hcap2g, hlfGuardTop] using hpdLf _ List.mem_cons_self)
  -- Combine coverage + canonical slots!
  refine ⟨⟨⟨?_, ?_⟩, fun r => (hmidAll r r.isLt).1⟩, hlfBack.1, ?_, ?_⟩
  · -- ftsTermLeafReq
    obtain ⟨q, hq, hqp, hqo, hql, hqd⟩ := hrun.ftsTermLeafDisclosed gd.pos who15 x15 _ _ hlfBack.2
    have hcap2q : ftsTermCw q 2 ≤ CAPS_TERM_2 := ftsTermCw_le_cap q 2
    exact ⟨q, hq, hqp, hqo, hql, by omega⟩
  · -- ftsTermEdgeReq
    intro j
    fin_cases j
    · obtain ⟨q, hq, hqp, hqo, hq1 | ⟨hq2, hq3⟩⟩ := hrun.ftsTermEdgeDisclosed gd.pos who15 ⟨0, by decide⟩ _ _ _ ht0.2.2
      · exact ⟨q, hq, hqp, hqo, Or.inl (by simpa using hq1)⟩
      · have h1 : ftsTermCw q 0 ≤ termCap 0 := ftsTermCw_le_cap q 0
        have h2 : ftsTermCw gd 0 ≤ termCap 0 := ftsTermCw_le_cap gd 0
        have h3 : termCap 0 - ftsTermCw q 0 ≤ termCap 0 - ftsTermCw gd 0 := hq3
        exact ⟨q, hq, hqp, hqo, Or.inr ⟨siblingIdx_inj (by simpa using hq2), by show ftsTermCw gd 0 ≤ ftsTermCw q 0; omega⟩⟩
    · obtain ⟨q, hq, hqp, hqo, hq1 | ⟨hq2, hq3⟩⟩ := hrun.ftsTermEdgeDisclosed gd.pos who15 ⟨1, by decide⟩ _ _ _ ht1.2.2
      · exact ⟨q, hq, hqp, hqo, Or.inl (by simpa using hq1)⟩
      · have h1 : ftsTermCw q 1 ≤ termCap 1 := ftsTermCw_le_cap q 1
        have h2 : ftsTermCw gd 1 ≤ termCap 1 := ftsTermCw_le_cap gd 1
        have h3 : termCap 1 - ftsTermCw q 1 ≤ termCap 1 - ftsTermCw gd 1 := hq3
        exact ⟨q, hq, hqp, hqo, Or.inr ⟨siblingIdx_inj (by simpa using hq2), by show ftsTermCw gd 1 ≤ ftsTermCw q 1; omega⟩⟩
  · -- p.chains[0..49] = canonFtsChains v gd
    intro k
    by_cases hk2 : k.val < 2
    · have hk01 : k.val = 0 ∨ k.val = 1 := by omega
      rcases hk01 with h0 | h1
      · simp only [h0, canonFtsChains, canonFtsTermEdges, List.cons_append, List.getD_cons_zero]
        exact ht1.2.1
      · simp only [h1, canonFtsChains, canonFtsTermEdges, List.cons_append, List.getD_cons_succ, List.getD_cons_zero]
        exact ht0.2.1
    · let stepVal := (k.val - 2) / 3
      let offVal := (k.val - 2) % 3
      have hstLt : stepVal < R_MID := by have := k.isLt; unfold R_MID; omega
      have hoffLt : offVal < 3 := Nat.mod_lt _ (by decide)
      let rFin : Fin R_MID := ⟨15 - stepVal, by unfold R_MID at *; omega⟩
      have hkEq : 2 + 3 * (15 - rFin.val) + offVal = k.val := by dsimp [rFin, stepVal, offVal]; omega
      have hslot := (hmidAll rFin rFin.isLt).2 ⟨offVal, hoffLt⟩
      have hfin : (⟨k.val, by have := k.isLt; unfold CHAIN_SLOTS; omega⟩ : Fin CHAIN_SLOTS) =
          ⟨2 + 3 * (15 - rFin.val) + offVal, by have := rFin.isLt; unfold R_MID CHAIN_SLOTS at *; omega⟩ := Fin.ext hkEq.symm
      rw [hfin, hslot]
      -- Match (canonFtsChains v gd).getD k.val 0
      unfold canonFtsChains
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by simp [length_canonFtsTermEdges]; omega)]
      simp only [length_canonFtsTermEdges]
      have hflat : ∀ (L : List (List Node)), (∀ xs ∈ L, xs.length = 3) →
          ∀ idx, idx < 3 * L.length →
          L.flatten[idx]? = (L.getD (idx / 3) [])[idx % 3]? := by
        intro L
        induction L with
        | nil => intro _ idx hlt; simp at hlt
        | cons a rest ih =>
          intro hlen idx hlt
          have ha3 : a.length = 3 := hlen a List.mem_cons_self
          by_cases h3 : idx < 3
          · rw [List.flatten_cons, List.getElem?_append_left (by omega)]
            simp [Nat.div_eq_of_lt h3, Nat.mod_eq_of_lt h3]
          · rw [List.flatten_cons, List.getElem?_append_right (by omega), ha3]
            have h1 := ih (fun xs hx => hlen xs (List.mem_cons_of_mem a hx)) (idx - 3) (by simp at hlt; omega)
            rw [h1]
            have hdiv : idx / 3 = (idx - 3) / 3 + 1 := by omega
            have hmod : idx % 3 = (idx - 3) % 3 := by omega
            simp [hdiv, hmod]
      rw [hflat _ (by intro xs hx; simp at hx; obtain ⟨st, rfl⟩ := hx; rfl) (k.val - 2) (by have := k.isLt; simp [R_MID]; omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, loc_getElem?_finRange hstLt]
      simp [List.getD_eq_getElem?_getD, rFin, stepVal, offVal]
  · -- p.merkle[0..2] = canonFtsUpperAuth v gd
    intro k
    fin_cases k
    · exact hu0_eq.2
    · exact hu1_eq.2
    · exact hu2_eq.2

/-- Backward WOTS leaf verification (`verifyLeafM`): recovers `sw w = some (ctr0, cw0)`, `cw0 = d`,
    and exact canonical chain slots `s1` and `oths`. -/
theorem verifyLeafM_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {sw : SignedWots} {sd : List HMsgOut} (hrun : GoodVerificationRun h v disclosed sw sd)
    (w : WotsLeaf) (hpres : w.leaf.val < htN w.l.val) (d : WotsDigits w.l.val) (hd : ValidWots w.l.val d)
    (s1 : Node) (oths : List Node) (hothsLen : oths.length = htL w.l.val - 1)
    (hleaf : evalWithAnswerFn h (verifyLeafM w.l.val w.tree.val w.leaf.val d s1 oths) =
      labelNode v (.inr (.htLeaf w.l w.tree w.leaf))) :
    (∃ ctr0, sw w = some (ctr0, d)) ∧
    s1 = (canonHtSavedChains v w d).getD (Scheme.wotsStep1Idx w.l.val d) 0 ∧
    oths = removeAt (Scheme.wotsStep1Idx w.l.val d) (canonHtSavedChains v w d) := by
  unfold verifyLeafM at hleaf
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure] at hleaf
  set eps := evalWithAnswerFn h (verifyWotsChainsGo w.l.val w.tree.val w.leaf.val d s1 oths (Scheme.wotsStep1Idx w.l.val d) (htL w.l.val) 0 [])
  have hgoLen : ∀ rem ci acc,
      (evalWithAnswerFn h (verifyWotsChainsGo w.l.val w.tree.val w.leaf.val d s1 oths (Scheme.wotsStep1Idx w.l.val d) rem ci acc)).length =
        acc.length + rem := by
    intro rem; induction rem with
    | zero => intro _ acc; simp [verifyWotsChainsGo]
    | succ rem ih => intro ci acc; simp only [verifyWotsChainsGo, evalWithAnswerFn_bind, ih]; simp; omega
  have hepsLen : eps.length = arity (.htLeaf w.l w.tree w.leaf) := by
    simpa [arity, parents, hpres] using hgoLen (htL w.l.val) 0 []
  have hfr : frame (wireWotsPk w.l.val w.tree.val w.leaf.val eps) = some (.htLeaf w.l w.tree w.leaf, eps) := by
    have hsq : siteQuery (.htLeaf w.l w.tree w.leaf) eps = wireWotsPk w.l.val w.tree.val w.leaf.val eps := by
      simp [siteQuery, hpres]
    rw [← hsq]; exact frame_siteQuery (.htLeaf w.l w.tree w.leaf) eps hepsLen (fun _ _ _ hc hnp => by cases hc; exact absurd hpres hnp)
  have hm := matchesSite_of_red (s := .htLeaf w.l w.tree w.leaf) (by intro hc; cases hc) (by simpa [siteRed] using hleaf)
  obtain ⟨hepsEq, hpd⟩ := hrun.circuitBind _ (.htLeaf w.l w.tree w.leaf) eps hfr hm
  -- Extract per-chain output from verifyWotsChainsGo
  have hgoEq : ∀ rem ci acc, ci + rem = htL w.l.val →
      evalWithAnswerFn h (verifyWotsChainsGo w.l.val w.tree.val w.leaf.val d s1 oths (Scheme.wotsStep1Idx w.l.val d) rem ci acc) =
        acc.reverse ++ (List.range' ci rem).map fun k =>
          let b := htBase w.l.val k
          let dv := if hk : k < htL w.l.val then (d ⟨k, hk⟩).val else 0
          evalWithAnswerFn h (wotsChainM w.l.val w.tree.val w.leaf.val k ((b - 1) - dv) dv
            (slotChainNode s1 oths (Scheme.wotsStep1Idx w.l.val d) k)) := by
    intro rem; induction rem with
    | zero => intro _ acc _; simp [verifyWotsChainsGo]
    | succ rem ih =>
      intro ci acc hsum
      simp only [verifyWotsChainsGo, evalWithAnswerFn_bind, ih (ci + 1) _ (by omega)]
      rw [List.reverse_cons, List.append_assoc, List.range'_succ, List.map_cons]; simp
  have hchain : ∀ (ci : Fin (htL w.l.val)),
      slotChainNode s1 oths (Scheme.wotsStep1Idx w.l.val d) ci.val =
        labelNode v (htChainLabel w.l w.tree w.leaf ci (htMaxStep w.l.val ci.val - (d ci).val) (Nat.sub_le _ _)) ∧
      ∃ ctr0 cw0, sw w = some (ctr0, cw0) ∧ (d ci).val ≤ (cw0 ci).val := by
    intro ci
    have hciTop : evalWithAnswerFn h (wotsChainM w.l.val w.tree.val w.leaf.val ci.val
        (htMaxStep w.l.val ci.val - (d ci).val) (d ci).val (slotChainNode s1 oths (Scheme.wotsStep1Idx w.l.val d) ci.val)) =
        labelNode v (htChainLabel w.l w.tree w.leaf ci (htMaxStep w.l.val ci.val) le_rfl) := by
      have hget := congrArg (fun L => L[ci.val]?) hepsEq
      dsimp only [eps] at hget
      rw [hgoEq (htL w.l.val) 0 [] (by simp)] at hget
      simp only [List.reverse_nil, List.nil_append, List.getElem?_map, List.getElem?_range' ci.isLt,
        Nat.zero_add, Nat.one_mul, ci.isLt, ↓reduceDIte, parents, hpres, ↓reduceIte, List.map_map,
        loc_getElem?_finRange ci.isLt, Option.map_some, Option.some.injEq, Function.comp_apply] at hget
      have hpos := htMaxStep_pos w.l.val ci.val
      have hlbl : ∀ m (hm : m ≤ htMaxStep w.l.val ci.val), 0 < m →
          htChainLabel w.l w.tree w.leaf ci m hm = .inr (.htF w.l w.tree w.leaf ci ⟨m - 1, by omega⟩) := by
        intro m _ hp; cases m with | zero => omega | succ k => rfl
      rw [hlbl (htMaxStep w.l.val ci.val) le_rfl hpos]
      simpa [htMaxStep] using hget
    have hciD : disclosed (htChainLabel w.l w.tree w.leaf ci (htMaxStep w.l.val ci.val) le_rfl) := by
      have hpos := htMaxStep_pos w.l.val ci.val
      have hlbl : ∀ m (hm : m ≤ htMaxStep w.l.val ci.val), 0 < m →
          htChainLabel w.l w.tree w.leaf ci m hm = .inr (.htF w.l w.tree w.leaf ci ⟨m - 1, by omega⟩) := by
        intro m _ hp; cases m with | zero => omega | succ k => rfl
      rw [hlbl (htMaxStep w.l.val ci.val) le_rfl hpos]
      apply hpd
      simp only [parents, hpres, ↓reduceIte, List.mem_map]
      exact ⟨ci, List.mem_finRange ci, rfl⟩
    have hdLe : (d ci).val ≤ htMaxStep w.l.val ci.val := by have := (d ci).isLt; unfold htMaxStep; omega
    have hback := wotsChainM_backward hrun w.l w.tree w.leaf ci (d ci).val (htMaxStep w.l.val ci.val - (d ci).val)
      (by omega) _ (by simpa [Nat.sub_add_cancel hdLe] using hciTop) (by simpa [Nat.sub_add_cancel hdLe] using hciD)
    obtain ⟨ctr0, cw0, hsw, hle⟩ := hrun.htDisclosed w ci _ _ hback.2
    have hcwLe : (cw0 ci).val ≤ htMaxStep w.l.val ci.val := by have := (cw0 ci).isLt; unfold htMaxStep; omega
    exact ⟨hback.1, ctr0, cw0, hsw, by omega⟩
  -- Use wots_incomparable across all ci to prove cw0 = d!
  obtain ⟨_, ctr0, cw0, hsw0, _⟩ := hchain ⟨0, htL_pos w.l.val⟩
  have hleAll : ∀ ci : Fin (htL w.l.val), (d ci).val ≤ (cw0 ci).val := by
    intro ci
    obtain ⟨_, ctr1, cw1, hsw1, hle1⟩ := hchain ci
    rw [hsw0] at hsw1
    have hcwEq : cw0 = cw1 := (Prod.mk.inj (Option.some.inj hsw1)).2
    rwa [hcwEq]
  have hdeq : d = cw0 := wots_incomparable hd (hrun.signedWotsValid w ctr0 cw0 hsw0) hleAll
  subst hdeq
  refine ⟨⟨ctr0, hsw0⟩, ?_, ?_⟩
  · have hi1 := wotsStep1Idx_lt w.l.isLt d
    have hc := (hchain ⟨Scheme.wotsStep1Idx w.l.val d, hi1⟩).1
    simp only [slotChainNode, ↓reduceIte] at hc
    rw [hc, canonHtSavedChains, List.getD_eq_getElem?_getD, List.getElem?_map, loc_getElem?_finRange hi1]
    simp
  · have hi1 := wotsStep1Idx_lt w.l.isLt d
    have hlenR : (removeAt (Scheme.wotsStep1Idx w.l.val d) (canonHtSavedChains v w d)).length = htL w.l.val - 1 := by
      rw [length_removeAt _ _ (by rw [length_canonHtSavedChains]; exact hi1), length_canonHtSavedChains]
    apply List.ext_getElem (by omega)
    intro i h1 h2
    have hiLt : i < htL w.l.val - 1 := by omega
    by_cases hlt : i < Scheme.wotsStep1Idx w.l.val d
    · have hc := (hchain ⟨i, by omega⟩).1
      simp only [slotChainNode, show i ≠ Scheme.wotsStep1Idx w.l.val d by omega, ↓reduceIte, hlt] at hc
      have hg1 : oths[i] = oths.getD i 0 := by simp [List.getD_eq_getElem?_getD, h1]
      have hg2 : (removeAt (Scheme.wotsStep1Idx w.l.val d) (canonHtSavedChains v w d))[i] =
          (removeAt (Scheme.wotsStep1Idx w.l.val d) (canonHtSavedChains v w d)).getD i 0 := by
        simp [List.getD_eq_getElem?_getD, h2]
      rw [hg1, hc, hg2, getD_removeAt_lt 0 _ i _ hlt]
      unfold canonHtSavedChains
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, loc_getElem?_finRange (show i < htL w.l.val by omega)]
      rfl
    · have hc := (hchain ⟨i + 1, by omega⟩).1
      simp only [slotChainNode, show i + 1 ≠ Scheme.wotsStep1Idx w.l.val d by omega, ↓reduceIte,
        show ¬ i + 1 < Scheme.wotsStep1Idx w.l.val d by omega, Nat.add_sub_cancel] at hc
      have hg1 : oths[i] = oths.getD i 0 := by simp [List.getD_eq_getElem?_getD, h1]
      have hg2 : (removeAt (Scheme.wotsStep1Idx w.l.val d) (canonHtSavedChains v w d))[i] =
          (removeAt (Scheme.wotsStep1Idx w.l.val d) (canonHtSavedChains v w d)).getD i 0 := by
        simp [List.getD_eq_getElem?_getD, h2]
      rw [hg1, hc, hg2, getD_removeAt_ge 0 _ i _ (by omega)]
      unfold canonHtSavedChains
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, loc_getElem?_finRange (show i + 1 < htL w.l.val by omega)]
      rfl

/-- Backward HT Merkle auth climb (`verifyAuthGo`):
    - for `l < 3`, from `Sum.inl (honestMsgChild (l+1))`, recovers `leafNd` and all `htHeight l` auth slots;
    - for `l = 3`, from `Sum.inr rawTop` with `pkRootOf rawTop = pkRootOf (v.av topRootSite)`, recovers
      `leafNd` and all `9` auth slots! -/
theorem verifyAuthGo_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {sw : SignedWots} {sd : List HMsgOut} (hrun : GoodVerificationRun h v disclosed sw sd)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (p : ParsedSig) :
    ∀ (rem k : Nat) (hsum : k + rem = htHeight l.val) (hremPos : 0 < rem) (cur : Node)
      (res : Sum (Node × Node) (BitVec 256)),
      evalWithAnswerFn h (verifyAuthGo l.val tree.val p rem k (leaf.val / 2 ^ k) cur) = res →
      (match res with
       | Sum.inl (cL, cR) => l.val < 3 ∧
           cL = labelNode v (.inr (htTreeSite l tree (htHeight l.val - 1) 0 (Nat.sub_le _ _) (loc_htTopChild_lt l (by decide)))) ∧
           cR = labelNode v (.inr (htTreeSite l tree (htHeight l.val - 1) 1 (Nat.sub_le _ _) (loc_htTopChild_lt l (by decide))))
       | Sum.inr rawTop => l.val = 3 ∧ pkRootOf rawTop = pkRootOf (v.av topRootSite)) →
      cur = labelNode v (.inr (htTreeSite l tree k (leaf.val / 2 ^ k) (by omega) (by
        apply Nat.div_lt_of_lt_mul
        rw [← pow_add, show k + (htHeight l.val - k) = htHeight l.val by omega]
        exact leaf.isLt))) ∧
      (∀ i, k ≤ i → ∀ hi : i < htHeight l.val,
        p.merkle ⟨htMerkleBase l.val + i, by fin_cases l <;> simp [htMerkleBase, htHeight, MERKLE_SLOTS] at hi ⊢ <;> omega⟩ =
          (canonHtAuthPiece v ⟨l, tree, leaf⟩).getD i 0) := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ rem ih =>
    intro k hsum _ cur res hclimb hpost
    have hltSlot : htMerkleBase l.val + k < MERKLE_SLOTS := by
      fin_cases l <;> simp [htMerkleBase, htHeight, MERKLE_SLOTS] at * <;> omega
    set sib := p.merkle ⟨htMerkleBase l.val + k, hltSlot⟩
    unfold verifyAuthGo at hclimb
    simp only [hltSlot, ↓reduceDIte] at hclimb
    cases rem with
    | zero =>
      have hkTop : k = htHeight l.val - 1 := by omega
      have hdiv2 : leaf.val / 2 ^ k = 0 ∨ leaf.val / 2 ^ k = 1 := by
        have hp : 2 ^ htHeight l.val = 2 ^ k * 2 := by rw [← pow_succ, show k + 1 = htHeight l.val by omega]
        have hlt2 : leaf.val / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (by rw [← hp]; exact leaf.isLt)
        generalize leaf.val / 2 ^ k = x at hlt2 ⊢; omega
      by_cases hl3 : l.val < 3
      · rw [if_pos ⟨hl3, rfl⟩, evalWithAnswerFn_pure] at hclimb
        subst hclimb
        rcases hpost with ⟨_, hL, hR⟩
        have hpair := pair_bind_split (idx := leaf.val / 2 ^ k) (Prod.ext hL hR)
        have hsiteEq : ∀ k1 k2 (hk1 : k1 ≤ htHeight l.val) (hk2 : k2 ≤ htHeight l.val)
            idx1 idx2 (h1 : idx1 < 2 ^ (htHeight l.val - k1)) (h2 : idx2 < 2 ^ (htHeight l.val - k2)),
            k1 = k2 → idx1 = idx2 → htTreeSite l tree k1 idx1 hk1 h1 = htTreeSite l tree k2 idx2 hk2 h2 := by
          rintro _ _ _ _ _ _ _ _ rfl rfl; rfl
        rcases hdiv2 with hd0 | hd1
        · simp only [hd0, Nat.zero_mod, ↓reduceIte] at hpair
          refine ⟨?_, fun i hki hilt => ?_⟩
          · exact hpair.1.trans (congrArg (fun x => labelNode v (.inr x)) (hsiteEq _ _ _ _ _ _ _ _ hkTop.symm hd0.symm))
          · have hik : i = k := by omega
            subst i
            simp only [canonHtAuthPiece, List.getD_eq_getElem?_getD, List.getElem?_map,
              loc_getElem?_finRange (show k < htHeight l.val by omega), Option.map_some, Option.getD_some]
            exact hpair.2.trans (congrArg (fun x => labelNode v (.inr x))
              (hsiteEq _ _ _ _ _ _ _ _ hkTop.symm (by simp [siblingIdx, hd0])))
        · simp only [hd1, Nat.one_mod, one_ne_zero, ↓reduceIte] at hpair
          refine ⟨?_, fun i hki hilt => ?_⟩
          · exact hpair.1.trans (congrArg (fun x => labelNode v (.inr x)) (hsiteEq _ _ _ _ _ _ _ _ hkTop.symm hd1.symm))
          · have hik : i = k := by omega
            subst i
            simp only [canonHtAuthPiece, List.getD_eq_getElem?_getD, List.getElem?_map,
              loc_getElem?_finRange (show k < htHeight l.val by omega), Option.map_some, Option.getD_some]
            exact hpair.2.trans (congrArg (fun x => labelNode v (.inr x))
              (hsiteEq _ _ _ _ _ _ _ _ hkTop.symm (by simp [siblingIdx, hd1])))
      · rw [if_neg (by omega)] at hclimb
        have hlEq3 : l.val = 3 := by have := l.isLt; unfold D_LAYERS at this; omega
        have hlF : l = ⟨3, by decide⟩ := Fin.ext hlEq3
        subst hlF
        simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, and_self, ↓reduceIte, evalWithAnswerFn_pure] at hclimb
        subst hclimb
        have htr0 : tree.val = 0 := by have h := tree.isLt; change tree.val < 1 at h; omega
        have htF : tree = ⟨0, by decide⟩ := Fin.ext htr0
        subst htF
        have hk8 : k = 8 := by simp [htHeight] at hkTop; exact hkTop
        subst hk8
        have hdiv0 : leaf.val / 2 ^ 8 / 2 = 0 := by omega
        set pr := if (leaf.val / 2 ^ 8) % 2 = 0 then (cur, sib) else (sib, cur)
        set lt := pr.1
        set rt := pr.2
        have hfr : frame (wireHtNode 3 0 8 (leaf.val / 2 ^ 8 / 2) lt rt) = some (topRootSite, [lt, rt]) := by
          have hsq : siteQuery topRootSite [lt, rt] = wireHtNode 3 0 8 (leaf.val / 2 ^ 8 / 2) lt rt := by
            rw [hdiv0]; rfl
          rw [← hsq]; exact frame_siteQuery _ [lt, rt] rfl (fun _ _ _ hc => by dsimp only [topRootSite] at hc; cases hc)
        have hmatch := matchesSite_of_pk (v := v) hpost.2
        obtain ⟨hxs, _⟩ := hrun.circuitBind _ topRootSite [lt, rt] hfr hmatch
        unfold topRootSite at hxs
        simp only [parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
        have hpair := pair_bind_split (idx := leaf.val / 2 ^ 8) (Prod.ext hxs.1 hxs.2)
        have hsiteEq3 : ∀ idx1 idx2 (h1 : idx1 < 2 ^ (htHeight 3 - 8)) (h2 : idx2 < 2 ^ (htHeight 3 - 8)),
            idx1 = idx2 → htTreeSite ⟨3, by decide⟩ ⟨0, by decide⟩ 8 idx1 (by decide) h1 =
              htTreeSite ⟨3, by decide⟩ ⟨0, by decide⟩ 8 idx2 (by decide) h2 := by
          rintro _ _ _ _ rfl; rfl
        rcases hdiv2 with hd0 | hd1
        · simp only [hd0, Nat.zero_mod, ↓reduceIte] at hpair
          refine ⟨hpair.1.trans (congrArg (fun x => labelNode v (.inr x)) (hsiteEq3 _ _ _ _ hd0.symm)), fun i hki hilt => ?_⟩
          have hik : i = 8 := by simp [htHeight] at hilt; omega
          subst i
          simp only [canonHtAuthPiece, List.getD_eq_getElem?_getD, List.getElem?_map,
            loc_getElem?_finRange (show 8 < htHeight 3 by decide), Option.map_some, Option.getD_some]
          exact hpair.2.trans (congrArg (fun x => labelNode v (.inr x))
            (hsiteEq3 _ _ _ _ (by rw [siblingIdx, hd0]; decide)))
        · simp only [hd1, Nat.one_mod, one_ne_zero, ↓reduceIte] at hpair
          refine ⟨hpair.1.trans (congrArg (fun x => labelNode v (.inr x)) (hsiteEq3 _ _ _ _ hd1.symm)), fun i hki hilt => ?_⟩
          have hik : i = 8 := by simp [htHeight] at hilt; omega
          subst i
          simp only [canonHtAuthPiece, List.getD_eq_getElem?_getD, List.getElem?_map,
            loc_getElem?_finRange (show 8 < htHeight 3 by decide), Option.map_some, Option.getD_some]
          exact hpair.2.trans (congrArg (fun x => labelNode v (.inr x))
            (hsiteEq3 _ _ _ _ (by rw [siblingIdx, hd1]; decide)))
    | succ rem' =>
      rw [if_neg (by omega)] at hclimb
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, show ¬ (l.val = 3 ∧ rem' + 1 = 0) by omega,
        ↓reduceIte] at hclimb
      have hdivNext : leaf.val / 2 ^ (k + 1) = leaf.val / 2 ^ k / 2 := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul]
      rw [← hdivNext] at hclimb
      obtain ⟨hmid, hrest⟩ := ih (k + 1) (by omega) (by omega) _ res hclimb hpost
      set pr := if (leaf.val / 2 ^ k) % 2 = 0 then (cur, sib) else (sib, cur)
      set lt := pr.1
      set rt := pr.2
      have hidxLt : leaf.val / 2 ^ (k + 1) < 2 ^ (htHeight l.val - 1 - k) := by
        rw [show htHeight l.val - 1 - k = htHeight l.val - (k + 1) by omega]
        apply Nat.div_lt_of_lt_mul
        rw [← pow_add, show k + 1 + (htHeight l.val - (k + 1)) = htHeight l.val by omega]
        exact leaf.isLt
      let hSite : Site := .htH l tree ⟨k, by omega⟩ ⟨leaf.val / 2 ^ (k + 1), hidxLt⟩
      have hfr : frame (wireHtNode l.val tree.val k (leaf.val / 2 ^ (k + 1)) lt rt) = some (hSite, [lt, rt]) := by
        have hsq : siteQuery hSite [lt, rt] = wireHtNode l.val tree.val k (leaf.val / 2 ^ (k + 1)) lt rt := rfl
        rw [← hsq]; exact frame_siteQuery hSite [lt, rt] rfl (fun _ _ _ hc => by dsimp only [hSite] at hc; cases hc)
      have hne : hSite ≠ topRootSite := by
        intro hc
        have hl3 : l.val = 3 := congrArg (fun s : Site => match s with | .htH l _ _ _ => l.val | _ => 99) hc
        have hk8 : k = 8 := congrArg (fun s : Site => match s with | .htH _ _ h _ => h.val | _ => 99) hc
        rw [hl3] at hsum; simp [htHeight] at hsum; omega
      have hmatch := matchesSite_of_red hne (by simpa [hSite, siteRed, htTreeSite] using hmid)
      obtain ⟨hxs, _⟩ := hrun.circuitBind _ hSite [lt, rt] hfr hmatch
      simp only [hSite, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
      have hpair := pair_bind_split (idx := leaf.val / 2 ^ k) (Prod.ext hxs.1 hxs.2)
      have hfn : ∀ a b (ha : a < 2 ^ (htHeight l.val - k)) (hb : b < 2 ^ (htHeight l.val - k)), a = b →
          htTreeSite l tree k a (by omega) ha = htTreeSite l tree k b (by omega) hb := by
        rintro _ _ _ _ rfl; rfl
      have hcur_sib :
          cur = labelNode v (.inr (htTreeSite l tree k (leaf.val / 2 ^ k) (by omega) (by
            apply Nat.div_lt_of_lt_mul; rw [← pow_add, show k + (htHeight l.val - k) = htHeight l.val by omega]; exact leaf.isLt))) ∧
          sib = (canonHtAuthPiece v ⟨l, tree, leaf⟩).getD k 0 := by
        simp only [canonHtAuthPiece, List.getD_eq_getElem?_getD, List.getElem?_map,
          loc_getElem?_finRange (show k < htHeight l.val by omega), Option.map_some, Option.getD_some]
        by_cases hev : (leaf.val / 2 ^ k) % 2 = 0
        · simp only [hev, ↓reduceIte] at hpair
          exact ⟨hpair.1.trans (congrArg (fun x => labelNode v (.inr x)) (hfn _ _ _ _ (by rw [hdivNext]; omega))),
                 hpair.2.trans (congrArg (fun x => labelNode v (.inr x)) (hfn _ _ _ _ (by rw [hdivNext]; simp [siblingIdx, hev]; omega)))⟩
        · simp only [hev, ↓reduceIte] at hpair
          exact ⟨hpair.1.trans (congrArg (fun x => labelNode v (.inr x)) (hfn _ _ _ _ (by rw [hdivNext]; omega))),
                 hpair.2.trans (congrArg (fun x => labelNode v (.inr x)) (hfn _ _ _ _ (by rw [hdivNext]; simp [siblingIdx, hev]; omega)))⟩
      refine ⟨hcur_sib.1, fun i hki hilt => ?_⟩
      by_cases hik : i = k
      · subst hik; exact hcur_sib.2
      · exact hrest i (by omega) hilt

private theorem verifyHtLoop_step {h : Hash} (p : ParsedSig) (rem l remPos : Nat)
    (hl : D_LAYERS - (rem + 1) = l) (hltD : l < D_LAYERS) (cur : Node × Node) :
    evalWithAnswerFn h (verifyHtLoop p (rem + 1) remPos cur) =
      match decodeHWots l (h (wireHWots l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l)
          (p.ctrsHt ⟨l, hltD⟩) cur.1 cur.2)) with
      | none => none
      | some d =>
          match evalWithAnswerFn h (verifyAuthGo l (remPos / 2 ^ htHeight l) p (htHeight l) 0
              (remPos % 2 ^ htHeight l)
              (evalWithAnswerFn h (verifyLeafM l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) d
                (p.step1 ⟨l, by unfold D_LAYERS STEP1_SLOTS at *; omega⟩) (htOthersOf p l)))) with
          | Sum.inl nextChild => evalWithAnswerFn h (verifyHtLoop p rem (remPos / 2 ^ htHeight l) nextChild)
          | Sum.inr rawTop => some rawTop := by
  subst hl
  have hltS : D_LAYERS - (rem + 1) < STEP1_SLOTS := by unfold D_LAYERS STEP1_SLOTS at *; omega
  conv_lhs => unfold verifyHtLoop
  dsimp only
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, dif_pos hltD]
  cases decodeHWots (D_LAYERS - (rem + 1))
      (h (wireHWots (D_LAYERS - (rem + 1)) (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1)))
        (remPos % 2 ^ htHeight (D_LAYERS - (rem + 1)))
        (p.ctrsHt ⟨D_LAYERS - (rem + 1), hltD⟩) cur.1 cur.2)) with
  | none => simp [evalWithAnswerFn_pure]
  | some d =>
    simp only [evalWithAnswerFn_bind, dif_pos hltS]
    cases evalWithAnswerFn h (verifyAuthGo (D_LAYERS - (rem + 1)) (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1))) p
        (htHeight (D_LAYERS - (rem + 1))) 0 (remPos % 2 ^ htHeight (D_LAYERS - (rem + 1)))
        (evalWithAnswerFn h (verifyLeafM (D_LAYERS - (rem + 1)) (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1)))
          (remPos % 2 ^ htHeight (D_LAYERS - (rem + 1))) d
          (p.step1 ⟨D_LAYERS - (rem + 1), hltS⟩)
          (htOthersOf p (D_LAYERS - (rem + 1)))))) <;>
      simp [evalWithAnswerFn_pure]

/-- Master deterministic forgery localization (`localize_forgery`):
    if `verifyIdeal` accepts `sig` against `pkRootOf (v.av topRootSite)` under `GoodVerificationRun`,
    then `gd` is `ftsDigestCoveredGT`, every HT layer `l ∈ Fin 4` was signed in `sw`, and `sig`
    equals `canonicalSig v p.r gd ctrs cws`! -/
theorem localize_forgery {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {sw : SignedWots} {sd : List HMsgOut} (hrun : GoodVerificationRun h v disclosed sw sd)
    {msg : Message} {sig : Bytes S_BYTES}
    (hver : evalWithAnswerFn h (verifyIdeal (msg, pkRootOf (v.av topRootSite), sig)) = some ()) :
    ∃ (p : ParsedSig) (gd : HMsgOut) (ctrs : Fin D_LAYERS → Nat)
      (cws : (l : Fin D_LAYERS) → WotsDigits l.val),
      decodeSig sig = some p ∧
      decodeHMsg (h (wireHMsg p.r msg)) = some gd ∧
      ftsDigestCoveredGT sd gd ∧
      (∀ l : Fin D_LAYERS, sw (wotsLeafOfPos l gd.pos) = some (ctrs l, cws l)) ∧
      sig = canonicalSig v p.r gd ctrs cws := by
  unfold verifyIdeal at hver
  dsimp only at hver
  cases hdecSig : decodeSig sig with
  | none => rw [hdecSig] at hver; simp at hver
  | some p =>
    rw [hdecSig] at hver
    have henc := decodeSig_encodable hdecSig
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hver
    cases hdecMsg : decodeHMsg (h (wireHMsg p.r msg)) with
    | none => rw [hdecMsg] at hver; simp at hver
    | some gd =>
      rw [hdecMsg] at hver
      simp only [evalWithAnswerFn_bind] at hver
      cases htopOpt : evalWithAnswerFn h (verifyHtLoop p D_LAYERS gd.pos.val (evalWithAnswerFn h (ftsVerifyM gd p))) with
      | none => rw [htopOpt] at hver; simp at hver
      | some rawTop =>
        rw [htopOpt] at hver
        simp only [evalWithAnswerFn_pure] at hver
        split_ifs at hver with hpk
        · -- Invert verifyHtLoop across the 4 layers (bottom-up from l = 3 down to l = 0!)
          have hlayerBack : ∀ (l : Fin D_LAYERS) (curIn : Node × Node) (res : Sum (Node × Node) (BitVec 256)),
              let w := wotsLeafOfPos l gd.pos
              let hwAns := h (wireHWots l.val w.tree.val w.leaf.val (p.ctrsHt l) curIn.1 curIn.2)
              ∀ d, decodeHWots l.val hwAns = some d →
              evalWithAnswerFn h (verifyAuthGo l.val w.tree.val p (htHeight l.val) 0 w.leaf.val
                (evalWithAnswerFn h (verifyLeafM l.val w.tree.val w.leaf.val d
                  (p.step1 ⟨l.val, by have := l.isLt; unfold D_LAYERS STEP1_SLOTS at *; omega⟩)
                  (htOthersOf p l.val)))) = res →
              (match res with
               | Sum.inl (cL, cR) => ∃ hl3 : l.val < 3, (cL, cR) = honestMsgChild v (wotsLeafOfPos ⟨l.val + 1, by unfold D_LAYERS; omega⟩ gd.pos)
               | Sum.inr rt => l.val = 3 ∧ pkRootOf rt = pkRootOf (v.av topRootSite)) →
              ∃ ctr0, sw w = some (ctr0, d) ∧
                p.ctrsHt l = ctr0 ∧
                curIn = honestMsgChild v w ∧
                p.step1 ⟨l.val, by have := l.isLt; unfold D_LAYERS STEP1_SLOTS at *; omega⟩ =
                  (canonHtSavedChains v w d).getD (Scheme.wotsStep1Idx l.val d) 0 ∧
                htOthersOf p l.val = removeAt (Scheme.wotsStep1Idx l.val d) (canonHtSavedChains v w d) ∧
                (∀ i (hi : i < htHeight l.val),
                  p.merkle ⟨htMerkleBase l.val + i, by fin_cases l <;> simp [htMerkleBase, htHeight, MERKLE_SLOTS] at hi ⊢ <;> omega⟩ =
                    (canonHtAuthPiece v w).getD i 0) := by
            intro l curIn res w hwAns d hd hclimb hpost
            obtain ⟨hleafEq, hauthEq⟩ := verifyAuthGo_backward hrun l w.tree w.leaf p (htHeight l.val) 0
              (by simp) (by fin_cases l <;> decide) _ res (by simpa using hclimb) (by
                cases res with
                | inr rt => exact hpost
                | inl pr =>
                  rcases hpost with ⟨hl3, hpr⟩
                  have hsc := honestMsgChild_wotsLeafOfPos_succ v gd.pos l.val hl3
                  rw [hsc] at hpr
                  have hp := Prod.mk.inj hpr
                  refine ⟨hl3, ?_, ?_⟩
                  · fin_cases l <;> exact hp.1
                  · fin_cases l <;> exact hp.2)
            have hpres := htLeaf_lt_htN_of_lt_htInst l.val l.isLt gd.pos.isLt
            have hdValid : ValidWots l.val d := by
              have hs : (decodeHWots l.val hwAns).isSome := by simp [hd]
              have h1 := wotsAcceptEquiv_fst l.val l.isLt ⟨hwAns, hs⟩
              rw [hd] at h1
              exact (Option.some.inj h1) ▸ (wotsAcceptEquiv l.val l.isLt ⟨hwAns, hs⟩).1.2
            have hothsLen : (htOthersOf p l.val).length = htL l.val - 1 := by simp [htOthersOf]
            obtain ⟨⟨ctr0, hsw⟩, hs1Eq, hothsEq⟩ := verifyLeafM_backward hrun ⟨l, w.tree, w.leaf⟩ hpres d hdValid
              (p.step1 ⟨l.val, by have := l.isLt; unfold D_LAYERS STEP1_SLOTS at *; omega⟩)
              (htOthersOf p l.val) hothsLen
              (by rw [hleafEq]; congr 2; simp [htTreeSite]; rfl)
            have hctrLt : p.ctrsHt l < 2 ^ 24 := lt_trans (henc.1 l) (htMaxCtr_lt l.val)
            obtain ⟨hctrEq, hcurEq⟩ := hrun.wotsBind w (p.ctrsHt l) curIn.1 curIn.2 ctr0 d hsw hctrLt hd
            exact ⟨ctr0, hsw, hctrEq, hcurEq, hs1Eq, hothsEq, fun i hi => hauthEq i (Nat.zero_le i) hi⟩
          -- Unroll verifyHtLoop for layers 0, 1, 2, 3
          have hpos0 : gd.pos.val % 2 ^ htHeight 0 = (wotsLeafOfPos ⟨0, by decide⟩ gd.pos).leaf.val ∧
              gd.pos.val / 2 ^ htHeight 0 = (wotsLeafOfPos ⟨0, by decide⟩ gd.pos).tree.val := by
            simp [wotsLeafOfPos, htLeaf, htTree, htBitOffset]
          have hstepPos : ∀ (l : Nat) (hl : l < 3),
              (wotsLeafOfPos ⟨l, by unfold D_LAYERS; omega⟩ gd.pos).tree.val % 2 ^ htHeight (l + 1) =
                (wotsLeafOfPos ⟨l + 1, by unfold D_LAYERS; omega⟩ gd.pos).leaf.val ∧
              (wotsLeafOfPos ⟨l, by unfold D_LAYERS; omega⟩ gd.pos).tree.val / 2 ^ htHeight (l + 1) =
                (wotsLeafOfPos ⟨l + 1, by unfold D_LAYERS; omega⟩ gd.pos).tree.val := by
            intro l hl
            change htTree l gd.pos.val % 2 ^ htHeight (l + 1) = _ ∧ htTree l gd.pos.val / 2 ^ htHeight (l + 1) = _
            rw [ht_remPos_next l hl]; exact ⟨rfl, ht_remPos_div (l + 1) gd.pos.val⟩
          set c0 := evalWithAnswerFn h (ftsVerifyM gd p)
          rw [show D_LAYERS = 3 + 1 from rfl, verifyHtLoop_step p 3 0 gd.pos.val rfl (by decide), hpos0.1, hpos0.2] at htopOpt
          cases hd0 : decodeHWots 0 (h (wireHWots 0 (wotsLeafOfPos ⟨0, by decide⟩ gd.pos).tree.val (wotsLeafOfPos ⟨0, by decide⟩ gd.pos).leaf.val (p.ctrsHt ⟨0, by decide⟩) c0.1 c0.2)) with
          | none => rw [hd0] at htopOpt; simp at htopOpt
          | some d0 =>
            rw [hd0] at htopOpt; dsimp only at htopOpt
            cases hcl0 : evalWithAnswerFn h (verifyAuthGo 0 (wotsLeafOfPos ⟨0, by decide⟩ gd.pos).tree.val p (htHeight 0) 0 (wotsLeafOfPos ⟨0, by decide⟩ gd.pos).leaf.val (evalWithAnswerFn h (verifyLeafM 0 (wotsLeafOfPos ⟨0, by decide⟩ gd.pos).tree.val (wotsLeafOfPos ⟨0, by decide⟩ gd.pos).leaf.val d0 (p.step1 ⟨0, by decide⟩) (htOthersOf p 0)))) with
            | inr rt =>
              -- Impossible: verifyAuthGo at l = 0 never returns inr
              exfalso
              have hne : ∀ rem k idx cur, rem > 0 → (evalWithAnswerFn h (verifyAuthGo 0 (wotsLeafOfPos ⟨0, by decide⟩ gd.pos).tree.val p rem k idx cur)).isLeft := by
                intro rem; induction rem with
                | zero => intro _ _ _ h0; omega
                | succ rem ih =>
                  intro k idx cur _
                  cases rem with
                  | zero => simp [verifyAuthGo]
                  | succ rem' =>
                    simp only [verifyAuthGo, show ¬ (0 < 3 ∧ rem' + 1 = 0) by omega,
                      show ¬ (0 = 3 ∧ rem' + 1 = 0) by omega, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
                    exact ih (k + 1) (idx / 2) _ (by omega)
              have hleft := hne (htHeight 0) 0 (wotsLeafOfPos ⟨0, by decide⟩ gd.pos).leaf.val (evalWithAnswerFn h (verifyLeafM 0 (wotsLeafOfPos ⟨0, by decide⟩ gd.pos).tree.val (wotsLeafOfPos ⟨0, by decide⟩ gd.pos).leaf.val d0 (p.step1 ⟨0, by decide⟩) (htOthersOf p 0))) (by decide)
              rw [hcl0] at hleft; simp at hleft
            | inl c1 =>
              rw [hcl0] at htopOpt; dsimp only at htopOpt
              rw [verifyHtLoop_step p 2 1 _ rfl (by decide)] at htopOpt
              rw [(hstepPos 0 (by decide)).1, (hstepPos 0 (by decide)).2] at htopOpt
              cases hd1 : decodeHWots 1 (h (wireHWots 1 (wotsLeafOfPos ⟨1, by decide⟩ gd.pos).tree.val (wotsLeafOfPos ⟨1, by decide⟩ gd.pos).leaf.val (p.ctrsHt ⟨1, by decide⟩) c1.1 c1.2)) with
              | none => rw [hd1] at htopOpt; simp at htopOpt
              | some d1 =>
                rw [hd1] at htopOpt; dsimp only at htopOpt
                cases hcl1 : evalWithAnswerFn h (verifyAuthGo 1 (wotsLeafOfPos ⟨1, by decide⟩ gd.pos).tree.val p (htHeight 1) 0 (wotsLeafOfPos ⟨1, by decide⟩ gd.pos).leaf.val (evalWithAnswerFn h (verifyLeafM 1 (wotsLeafOfPos ⟨1, by decide⟩ gd.pos).tree.val (wotsLeafOfPos ⟨1, by decide⟩ gd.pos).leaf.val d1 (p.step1 ⟨1, by decide⟩) (htOthersOf p 1)))) with
                | inr rt =>
                  exfalso
                  have hne : ∀ rem k idx cur, rem > 0 → (evalWithAnswerFn h (verifyAuthGo 1 (wotsLeafOfPos ⟨1, by decide⟩ gd.pos).tree.val p rem k idx cur)).isLeft := by
                    intro rem; induction rem with
                    | zero => intro _ _ _ h0; omega
                    | succ rem ih =>
                      intro k idx cur _
                      cases rem with
                      | zero => simp [verifyAuthGo]
                      | succ rem' =>
                        simp only [verifyAuthGo, show ¬ (1 < 3 ∧ rem' + 1 = 0) by omega,
                          show ¬ (1 = 3 ∧ rem' + 1 = 0) by omega, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
                        exact ih (k + 1) (idx / 2) _ (by omega)
                  have hleft := hne (htHeight 1) 0 (wotsLeafOfPos ⟨1, by decide⟩ gd.pos).leaf.val (evalWithAnswerFn h (verifyLeafM 1 (wotsLeafOfPos ⟨1, by decide⟩ gd.pos).tree.val (wotsLeafOfPos ⟨1, by decide⟩ gd.pos).leaf.val d1 (p.step1 ⟨1, by decide⟩) (htOthersOf p 1))) (by decide)
                  rw [hcl1] at hleft; simp at hleft
                | inl c2 =>
                  rw [hcl1] at htopOpt; dsimp only at htopOpt
                  rw [verifyHtLoop_step p 1 2 _ rfl (by decide)] at htopOpt
                  rw [(hstepPos 1 (by decide)).1, (hstepPos 1 (by decide)).2] at htopOpt
                  cases hd2 : decodeHWots 2 (h (wireHWots 2 (wotsLeafOfPos ⟨2, by decide⟩ gd.pos).tree.val (wotsLeafOfPos ⟨2, by decide⟩ gd.pos).leaf.val (p.ctrsHt ⟨2, by decide⟩) c2.1 c2.2)) with
                  | none => rw [hd2] at htopOpt; simp at htopOpt
                  | some d2 =>
                    rw [hd2] at htopOpt; dsimp only at htopOpt
                    cases hcl2 : evalWithAnswerFn h (verifyAuthGo 2 (wotsLeafOfPos ⟨2, by decide⟩ gd.pos).tree.val p (htHeight 2) 0 (wotsLeafOfPos ⟨2, by decide⟩ gd.pos).leaf.val (evalWithAnswerFn h (verifyLeafM 2 (wotsLeafOfPos ⟨2, by decide⟩ gd.pos).tree.val (wotsLeafOfPos ⟨2, by decide⟩ gd.pos).leaf.val d2 (p.step1 ⟨2, by decide⟩) (htOthersOf p 2)))) with
                    | inr rt =>
                      exfalso
                      have hne : ∀ rem k idx cur, rem > 0 → (evalWithAnswerFn h (verifyAuthGo 2 (wotsLeafOfPos ⟨2, by decide⟩ gd.pos).tree.val p rem k idx cur)).isLeft := by
                        intro rem; induction rem with
                        | zero => intro _ _ _ h0; omega
                        | succ rem ih =>
                          intro k idx cur _
                          cases rem with
                          | zero => simp [verifyAuthGo]
                          | succ rem' =>
                            simp only [verifyAuthGo, show ¬ (2 < 3 ∧ rem' + 1 = 0) by omega,
                              show ¬ (2 = 3 ∧ rem' + 1 = 0) by omega, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
                            exact ih (k + 1) (idx / 2) _ (by omega)
                      have hleft := hne (htHeight 2) 0 (wotsLeafOfPos ⟨2, by decide⟩ gd.pos).leaf.val (evalWithAnswerFn h (verifyLeafM 2 (wotsLeafOfPos ⟨2, by decide⟩ gd.pos).tree.val (wotsLeafOfPos ⟨2, by decide⟩ gd.pos).leaf.val d2 (p.step1 ⟨2, by decide⟩) (htOthersOf p 2))) (by decide)
                      rw [hcl2] at hleft; simp at hleft
                    | inl c3 =>
                      rw [hcl2] at htopOpt; dsimp only at htopOpt
                      rw [verifyHtLoop_step p 0 3 _ rfl (by decide)] at htopOpt
                      rw [(hstepPos 2 (by decide)).1, (hstepPos 2 (by decide)).2] at htopOpt
                      cases hd3 : decodeHWots 3 (h (wireHWots 3 (wotsLeafOfPos ⟨3, by decide⟩ gd.pos).tree.val (wotsLeafOfPos ⟨3, by decide⟩ gd.pos).leaf.val (p.ctrsHt ⟨3, by decide⟩) c3.1 c3.2)) with
                      | none => rw [hd3] at htopOpt; simp at htopOpt
                      | some d3 =>
                        rw [hd3] at htopOpt; dsimp only at htopOpt
                        cases hcl3 : evalWithAnswerFn h (verifyAuthGo 3 (wotsLeafOfPos ⟨3, by decide⟩ gd.pos).tree.val p (htHeight 3) 0 (wotsLeafOfPos ⟨3, by decide⟩ gd.pos).leaf.val (evalWithAnswerFn h (verifyLeafM 3 (wotsLeafOfPos ⟨3, by decide⟩ gd.pos).tree.val (wotsLeafOfPos ⟨3, by decide⟩ gd.pos).leaf.val d3 (p.step1 ⟨3, by decide⟩) (htOthersOf p 3)))) with
                        | inl nxt =>
                          rw [hcl3] at htopOpt; simp [verifyHtLoop] at htopOpt
                        | inr rt3 =>
                          rw [hcl3] at htopOpt
                          simp only [Option.some.injEq] at htopOpt
                          subst htopOpt
                          -- Apply hlayerBack from layer 3 down to layer 0!
                          obtain ⟨ctr3, hsw3, hct3, hc3Eq, hs1_3, hoth3, hauth3⟩ :=
                            hlayerBack ⟨3, by decide⟩ c3 (Sum.inr rt3) d3 hd3 hcl3 ⟨rfl, hpk⟩
                          obtain ⟨ctr2, hsw2, hct2, hc2Eq, hs1_2, hoth2, hauth2⟩ :=
                            hlayerBack ⟨2, by decide⟩ c2 (Sum.inl c3) d2 hd2 hcl2 ⟨by decide, hc3Eq⟩
                          obtain ⟨ctr1, hsw1, hct1, hc1Eq, hs1_1, hoth1, hauth1⟩ :=
                            hlayerBack ⟨1, by decide⟩ c1 (Sum.inl c2) d1 hd1 hcl1 ⟨by decide, hc2Eq⟩
                          obtain ⟨ctr0, hsw0, hct0, hc0Eq, hs1_0, hoth0, hauth0⟩ :=
                            hlayerBack ⟨0, by decide⟩ c0 (Sum.inl c1) d0 hd0 hcl0 ⟨by decide, hc1Eq⟩
                          rw [honestMsgChild_wotsLeafOfPos_zero v gd.pos] at hc0Eq
                          obtain ⟨hcov, hftsS1, hftsCh, hftsAuth⟩ := ftsVerifyM_backward hrun gd p hc0Eq
                          let ctrs : Fin D_LAYERS → Nat := fun l =>
                            match l with
                            | ⟨0, _⟩ => ctr0 | ⟨1, _⟩ => ctr1 | ⟨2, _⟩ => ctr2 | ⟨3, _⟩ => ctr3
                          let cws : (l : Fin D_LAYERS) → WotsDigits l.val := fun l =>
                            match l with
                            | ⟨0, _⟩ => d0 | ⟨1, _⟩ => d1 | ⟨2, _⟩ => d2 | ⟨3, _⟩ => d3
                          have hswAll : ∀ l : Fin D_LAYERS, sw (wotsLeafOfPos l gd.pos) = some (ctrs l, cws l) := by
                            intro l; fin_cases l <;> assumption
                          have hpEq : p = canonicalParsedSig v p.r gd ctrs cws := by
                            apply ParsedSig.ext'
                            · rfl
                            · funext l; fin_cases l <;> simp [canonicalParsedSig, mkParsedSig, ctrs, hct0, hct1, hct2, hct3]
                            · funext k; fin_cases k <;>
                                simp [canonicalParsedSig, mkParsedSig, canonHtS1s, cws, D_LAYERS, List.finRange_succ,
                                  hs1_0, hs1_1, hs1_2, hs1_3, hftsS1]
                            · funext k
                              by_cases hk50 : k.val < 50
                              · simpa [canonicalParsedSig, mkParsedSig, hk50] using hftsCh ⟨k.val, hk50⟩
                              · simp only [canonicalParsedSig, mkParsedSig, hk50, ↓reduceIte]
                                have hothGet : ∀ (l : Nat) (i : Nat), i < htL l - 1 → ∀ hb : htChainBase l + i < CHAIN_SLOTS,
                                    (htOthersOf p l).getD i 0 = p.chains ⟨htChainBase l + i, hb⟩ := by
                                  intro l i hi hb
                                  simp [htOthersOf, List.getD_eq_getElem?_getD, hi, hb]
                                have hfr4 : List.finRange D_LAYERS = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := rfl
                                unfold canonHtOths
                                rw [hfr4]
                                simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, cws]
                                rw [← hoth0, ← hoth1, ← hoth2, ← hoth3]
                                have hlenO0 : (htOthersOf p 0).length = 20 := by simp [htOthersOf, htL]
                                have hlenO1 : (htOthersOf p 1).length = 21 := by simp [htOthersOf, htL]
                                have hlenO2 : (htOthersOf p 2).length = 19 := by simp [htOthersOf, htL]
                                have hkLt := k.isLt; unfold CHAIN_SLOTS at hkLt
                                by_cases h70 : k.val < 70
                                · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlenO0]; omega)]
                                  simpa [htChainBase, List.getD_eq_getElem?_getD, show 50 + (k.val - 50) = k.val by omega, Fin.eta] using
                                    (hothGet 0 (k.val - 50) (by simp [htL]; omega) (by simp [htChainBase, CHAIN_SLOTS]; omega)).symm
                                · by_cases h91 : k.val < 91
                                  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlenO0]; omega),
                                      hlenO0, List.getElem?_append_left (by rw [hlenO1]; omega)]
                                    simpa [htChainBase, List.getD_eq_getElem?_getD, show k.val - 50 - 20 = k.val - 70 by omega, show 70 + (k.val - 70) = k.val by omega, Fin.eta] using
                                      (hothGet 1 (k.val - 70) (by simp [htL]; omega) (by simp [htChainBase, CHAIN_SLOTS]; omega)).symm
                                  · by_cases h110 : k.val < 110
                                    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlenO0]; omega),
                                        hlenO0, List.getElem?_append_right (by rw [hlenO1]; omega),
                                        hlenO1, List.getElem?_append_left (by rw [hlenO2]; omega)]
                                      simpa [htChainBase, List.getD_eq_getElem?_getD, show k.val - 50 - 20 - 21 = k.val - 91 by omega, show 91 + (k.val - 91) = k.val by omega, Fin.eta] using
                                        (hothGet 2 (k.val - 91) (by simp [htL]; omega) (by simp [htChainBase, CHAIN_SLOTS]; omega)).symm
                                    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlenO0]; omega),
                                        hlenO0, List.getElem?_append_right (by rw [hlenO1]; omega),
                                        hlenO1, List.getElem?_append_right (by rw [hlenO2]; omega), hlenO2]
                                      simpa [htChainBase, List.getD_eq_getElem?_getD, show k.val - 50 - 20 - 21 - 19 = k.val - 110 by omega, show 110 + (k.val - 110) = k.val by omega, Fin.eta] using
                                        (hothGet 3 (k.val - 110) (by simp [htL]; omega) (by simp [htChainBase, CHAIN_SLOTS]; omega)).symm
                            · funext k
                              by_cases hk3 : k.val < 3
                              · simpa [canonicalParsedSig, mkParsedSig, hk3] using hftsAuth ⟨k.val, hk3⟩
                              · simp only [canonicalParsedSig, mkParsedSig, hk3, ↓reduceIte]
                                have hfr4 : List.finRange D_LAYERS = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := rfl
                                have hlenA0 : (canonHtAuthPiece v (wotsLeafOfPos ⟨0, by decide⟩ gd.pos)).length = 9 := by
                                  rw [length_canonHtAuthPiece]; rfl
                                have hlenA1 : (canonHtAuthPiece v (wotsLeafOfPos ⟨1, by decide⟩ gd.pos)).length = 10 := by
                                  rw [length_canonHtAuthPiece]; rfl
                                have hlenA2 : (canonHtAuthPiece v (wotsLeafOfPos ⟨2, by decide⟩ gd.pos)).length = 9 := by
                                  rw [length_canonHtAuthPiece]; rfl
                                unfold canonHtAuths
                                rw [hfr4]
                                simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
                                have hkLt := k.isLt; unfold MERKLE_SLOTS at hkLt
                                by_cases h12 : k.val < 12
                                · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlenA0]; omega)]
                                  simpa [htMerkleBase, List.getD_eq_getElem?_getD, show 3 + (k.val - 3) = k.val by omega] using hauth0 (k.val - 3) (by simp [htHeight]; omega)
                                · by_cases h22 : k.val < 22
                                  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlenA0]; omega),
                                      hlenA0, List.getElem?_append_left (by rw [hlenA1]; omega)]
                                    simpa [htMerkleBase, List.getD_eq_getElem?_getD, show k.val - 3 - 9 = k.val - 12 by omega, show 12 + (k.val - 12) = k.val by omega] using hauth1 (k.val - 12) (by simp [htHeight]; omega)
                                  · by_cases h31 : k.val < 31
                                    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlenA0]; omega),
                                        hlenA0, List.getElem?_append_right (by rw [hlenA1]; omega),
                                        hlenA1, List.getElem?_append_left (by rw [hlenA2]; omega)]
                                      simpa [htMerkleBase, List.getD_eq_getElem?_getD, show k.val - 3 - 9 - 10 = k.val - 22 by omega, show 22 + (k.val - 22) = k.val by omega] using hauth2 (k.val - 22) (by simp [htHeight]; omega)
                                    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlenA0]; omega),
                                        hlenA0, List.getElem?_append_right (by rw [hlenA1]; omega),
                                        hlenA1, List.getElem?_append_right (by rw [hlenA2]; omega), hlenA2]
                                      simpa [htMerkleBase, List.getD_eq_getElem?_getD, show k.val - 3 - 9 - 10 - 9 = k.val - 31 by omega, show 31 + (k.val - 31) = k.val by omega] using hauth3 (k.val - 31) (by simp [htHeight]; omega)
                          have hsigEq : sig = canonicalSig v p.r gd ctrs cws := by
                            rw [← encodeSig_of_decodeSig hdecSig, hpEq]; rfl
                          exact ⟨p, gd, ctrs, cws, rfl, hdecMsg, hcov, hswAll, hsigEq⟩
        · simp at hver

end ShrincsGolfCandidate.Cubic3S.Security.Localize

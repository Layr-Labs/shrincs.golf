import ShrincsGolfCandidate.Cubic3S.Scheme

/-!
# FROZEN `Cubic3S` (`C2+`, `S = 2,851 B`) Honest Correctness

Proves `ShrincsGolfCandidate.Cubic3S.Scheme.honest_correct`: for every deterministic oracle `h`,
key `sk`, and message `msg`, if `keygenIdeal sk = some pk` and `signIdeal (sk, msg) = some sig`,
then `verifyIdeal (msg, pk, sig) = some ()`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Scheme

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Lib.FiniteTable (Programs hQuery)
open ShrincsGolfCandidate.Lib.BudgetsInfra
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Wire
open scoped BigOperators

/-! ### 8. Honest Correctness (`honest_correct`: `verifyIdeal (msg, pk, sig) = some ()`) -/

private theorem ftsGuardWithSave_none (h : Hash) (pos s j who idx cap : Nat) (isTermLeaf : Bool) (nd : Node) :
    (evalWithAnswerFn h (ftsGuardWithSave pos s j who idx cap isTermLeaf none nd)).2 = none := by
  simp [ftsGuardWithSave]

private theorem ftsGuardWithSave_some (h : Hash) (pos s j who idx cap : Nat) (isTermLeaf : Bool)
    (d : Nat) (nd : Node) :
    let res := evalWithAnswerFn h (ftsGuardWithSave pos s j who idx cap isTermLeaf (some d) nd)
    ∃ sv, res.2 = some sv ∧
      evalWithAnswerFn h (ftsGuardChainM pos s j who idx isTermLeaf (cap - d) d sv) = res.1 ∧
      (InStep1 nd → InStep1 sv) := by
  refine ⟨evalWithAnswerFn h (ftsGuardChainM pos s j who idx isTermLeaf 0 (cap - d) nd), ?_, ?_, ?_⟩
  · simp [ftsGuardWithSave]
  · simp [ftsGuardWithSave, evalWithAnswerFn_bind]
  · intro hnd; exact inStep1_ftsGuardChainM h pos s j who idx isTermLeaf 0 (cap - d) nd hnd

private theorem ftsMergePairM_miss (h : Hash) (pos s j who pidx cap : Nat) (isRow0Root : Bool)
    (saveSib : Option (Nat × Nat)) (lt rt : Node)
    (hmiss : ∀ sib d, saveSib = some (sib, d) → sib ≠ 2 * pidx ∧ sib ≠ 2 * pidx + 1) :
    (evalWithAnswerFn h (ftsMergePairM pos s j who pidx cap isRow0Root saveSib lt rt)).2 = none := by
  unfold ftsMergePairM
  cases saveSib with
  | none =>
    simp [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, ftsGuardWithSave_none]
  | some p =>
    obtain ⟨h1, h2⟩ := hmiss p.1 p.2 rfl
    simp [Ne.symm h1, Ne.symm h2, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery,
      evalWithAnswerFn_pure, ftsGuardWithSave_none]

private theorem ftsMergePairM_root_ok (h : Hash) (pos s j who pidx cap : Nat) (isRow0Root : Bool)
    (saveSib : Option (Nat × Nat)) (lt rt : Node) :
    let r := (evalWithAnswerFn h (ftsMergePairM pos s j who pidx cap isRow0Root saveSib lt rt)).1
    if isRow0Root then InMerkle r else InChain r := by
  unfold ftsMergePairM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
  split_ifs
  · exact inMerkle_merkleNodeOf _
  · exact inChain_chainNodeOf _

private theorem ftsMergePairM_verify (h : Hash) (pos s j who pidx cap : Nat) (isRow0Root : Bool)
    (sibIdx d : Nat) (lt rt : Node) (hpair : sibIdx = 2 * pidx ∨ sibIdx = 2 * pidx + 1) :
    let res := evalWithAnswerFn h (ftsMergePairM pos s j who pidx cap isRow0Root (some (sibIdx, d)) lt rt)
    ∃ sv, res.2 = some sv ∧
      (sibIdx = 2 * pidx →
        let gl := evalWithAnswerFn h (ftsGuardChainM pos s j who (2 * pidx) false (cap - d) d sv)
        let gr := evalWithAnswerFn h (ftsGuardChainM pos s j who (2 * pidx + 1) false 0 cap rt)
        res.1 = (if isRow0Root then merkleNodeOf else chainNodeOf) (h (wireFtsNode pos s j who pidx gl gr))) ∧
      (sibIdx = 2 * pidx + 1 →
        let gl := evalWithAnswerFn h (ftsGuardChainM pos s j who (2 * pidx) false 0 cap lt)
        let gr := evalWithAnswerFn h (ftsGuardChainM pos s j who (2 * pidx + 1) false (cap - d) d sv)
        res.1 = (if isRow0Root then merkleNodeOf else chainNodeOf) (h (wireFtsNode pos s j who pidx gl gr))) ∧
      (InChain lt → InChain rt → InChain sv) := by
  rcases hpair with rfl | rfl
  · refine ⟨evalWithAnswerFn h (ftsGuardChainM pos s j who (2 * pidx) false 0 (cap - d) lt), ?_, ?_, ?_, ?_⟩
    · simp [ftsMergePairM, ftsGuardWithSave, show ¬ (2 * pidx + 1 = 2 * pidx) by omega]
    · intro _
      simp only [ftsMergePairM, ftsGuardWithSave, ↓reduceIte, show ¬ (2 * pidx + 1 = 2 * pidx) by omega,
        evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
      split_ifs <;> rfl
    · intro hne; omega
    · intro hlt _; exact inChain_ftsGuardChainM h pos s j who (2 * pidx) 0 (cap - d) lt hlt
  · refine ⟨evalWithAnswerFn h (ftsGuardChainM pos s j who (2 * pidx + 1) false 0 (cap - d) rt), ?_, ?_, ?_, ?_⟩
    · simp [ftsMergePairM, ftsGuardWithSave, show ¬ (2 * pidx = 2 * pidx + 1) by omega]
    · intro hne; omega
    · intro _
      simp only [ftsMergePairM, ftsGuardWithSave, ↓reduceIte, show ¬ (2 * pidx = 2 * pidx + 1) by omega,
        evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
      split_ifs <;> rfl
    · intro _ hrt; exact inChain_ftsGuardChainM h pos s j who (2 * pidx + 1) 0 (cap - d) rt hrt

private theorem ftsTermOwnerM_root_inChain (h : Hash) (skSeed : BitVec 128) (pos who : Nat)
    (targetLeaf : Option Nat) (cw : Cw3) :
    InChain (evalWithAnswerFn h (ftsTermOwnerM skSeed pos who targetLeaf cw)).1 := by
  unfold ftsTermOwnerM
  rw [evalWithAnswerFn_bind]; generalize evalWithAnswerFn h (hQuery (wireFtsPrf pos who 0 skSeed)) = p0
  rw [evalWithAnswerFn_bind]; generalize evalWithAnswerFn h (ftsGuardWithSave pos S_TERM 2 who 0 CAPS_TERM_2 true _ _) = g0
  rw [evalWithAnswerFn_bind]; generalize evalWithAnswerFn h (hQuery (wireFtsLeaf pos who 0 g0.1)) = l0
  rw [evalWithAnswerFn_bind]; generalize evalWithAnswerFn h (ftsGuardWithSave pos S_TERM 2 who 1 CAPS_TERM_2 true _ _) = g1
  rw [evalWithAnswerFn_bind]; generalize evalWithAnswerFn h (hQuery (wireFtsLeaf pos who 1 g1.1)) = l1
  rw [evalWithAnswerFn_bind]; generalize evalWithAnswerFn h (hQuery (wireFtsPrf pos who 1 skSeed)) = p1
  rw [evalWithAnswerFn_bind]; generalize evalWithAnswerFn h (ftsGuardWithSave pos S_TERM 2 who 2 CAPS_TERM_2 true _ _) = g2
  rw [evalWithAnswerFn_bind]; generalize evalWithAnswerFn h (hQuery (wireFtsLeaf pos who 2 g2.1)) = l2
  rw [evalWithAnswerFn_bind]; generalize evalWithAnswerFn h (ftsGuardWithSave pos S_TERM 2 who 3 CAPS_TERM_2 true _ _) = g3
  rw [evalWithAnswerFn_bind]; generalize evalWithAnswerFn h (hQuery (wireFtsLeaf pos who 3 g3.1)) = l3
  rw [evalWithAnswerFn_bind]; generalize evalWithAnswerFn h (ftsMergePairM pos S_TERM 1 who 0 CAPS_TERM_1 false _ _ _) = m4
  rw [evalWithAnswerFn_bind]; generalize evalWithAnswerFn h (ftsMergePairM pos S_TERM 1 who 1 CAPS_TERM_1 false _ _ _) = m5
  rw [evalWithAnswerFn_bind]
  have hr := ftsMergePairM_root_ok h pos S_TERM 0 who 0 CAPS_TERM_0 false (targetLeaf.map fun tl => ((tl / 2) ^^^ 1, cw 0)) m4.1 m5.1
  dsimp only at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
  generalize hm6 : evalWithAnswerFn h (ftsMergePairM pos S_TERM 0 who 0 CAPS_TERM_0 false _ m4.1 m5.1) = m6 at hr ⊢
  rcases m6 with ⟨m6_1, m6_2⟩
  generalize (((g0.2.or g1.2).or g2.2).or g3.2) = o1
  generalize (m4.2.or m5.2) = o2
  cases o1 <;> cases o2 <;> cases m6_2 <;> simpa only [evalWithAnswerFn_pure] using hr

private theorem ftsTermOwnerM_none_snd (h : Hash) (skSeed : BitVec 128) (pos who : Nat) (cw : Cw3) :
    (evalWithAnswerFn h (ftsTermOwnerM skSeed pos who none cw)).2 = none := by
  unfold ftsTermOwnerM
  simp only [Option.map_none,
    show ¬ ((none : Option Nat) = some 0) by simp, show ¬ ((none : Option Nat) = some 1) by simp,
    show ¬ ((none : Option Nat) = some 2) by simp, show ¬ ((none : Option Nat) = some 3) by simp,
    ↓reduceIte, evalWithAnswerFn_bind]
  rw [ftsGuardWithSave_none, ftsGuardWithSave_none, ftsGuardWithSave_none, ftsGuardWithSave_none]
  simp only [Option.none_or, evalWithAnswerFn_pure]

private theorem ftsMidOwnerM_root_ok (h : Hash) (pos s who : Nat) (src : List Node)
    (targetLeaf : Option Nat) (cw : Cw3) :
    let r := (evalWithAnswerFn h (ftsMidOwnerM pos s who src targetLeaf cw)).1
    if s = 0 then InMerkle r else InChain r := by
  unfold ftsMidOwnerM
  rw [evalWithAnswerFn_bind]; generalize evalWithAnswerFn h (ftsMergePairM pos s 2 who 0 PHYS_MID_2 false _ _ _) = r0
  rw [evalWithAnswerFn_bind]; generalize evalWithAnswerFn h (ftsMergePairM pos s 2 who 1 PHYS_MID_2 false _ _ _) = r1
  rw [evalWithAnswerFn_bind]; generalize evalWithAnswerFn h (ftsMergePairM pos s 2 who 2 PHYS_MID_2 false _ _ _) = r2
  rw [evalWithAnswerFn_bind]; generalize evalWithAnswerFn h (ftsMergePairM pos s 2 who 3 PHYS_MID_2 false _ _ _) = r3
  rw [evalWithAnswerFn_bind]; generalize evalWithAnswerFn h (ftsMergePairM pos s 1 who 0 PHYS_MID_1 false _ r0.1 r1.1) = r4
  rw [evalWithAnswerFn_bind]; generalize evalWithAnswerFn h (ftsMergePairM pos s 1 who 1 PHYS_MID_1 false _ r2.1 r3.1) = r5
  rw [evalWithAnswerFn_bind]
  have hr := ftsMergePairM_root_ok h pos s 0 who 0 PHYS_MID_0 (decide (s = 0)) (targetLeaf.map fun tl => ((tl / 4) ^^^ 1, cw 0)) r4.1 r5.1
  dsimp only at hr; simp only [decide_eq_true_eq] at hr
  generalize evalWithAnswerFn h (ftsMergePairM pos s 0 who 0 PHYS_MID_0 (decide (s = 0)) _ r4.1 r5.1) = r6 at hr ⊢
  rcases r6 with ⟨r6_1, r6_2⟩
  generalize (((r0.2.or r1.2).or r2.2).or r3.2) = o1
  generalize (r4.2.or r5.2) = o2
  cases o1 <;> cases o2 <;> cases r6_2 <;> simpa only [evalWithAnswerFn_pure] using hr

private theorem ftsMidOwnerM_none_snd (h : Hash) (pos s who : Nat) (src : List Node) (cw : Cw3) :
    (evalWithAnswerFn h (ftsMidOwnerM pos s who src none cw)).2 = none := by
  unfold ftsMidOwnerM
  simp only [Option.map_none]
  rw [evalWithAnswerFn_bind]
  have h0 := ftsMergePairM_miss h pos s 2 who 0 PHYS_MID_2 false none (src.getD ((who * 8 + 0) % W_FULL) 0) (src.getD ((who * 8 + 1) % W_FULL) 0) (by simp)
  generalize evalWithAnswerFn h (ftsMergePairM pos s 2 who 0 PHYS_MID_2 false none _ _) = r0 at h0 ⊢
  rw [evalWithAnswerFn_bind]
  have h1 := ftsMergePairM_miss h pos s 2 who 1 PHYS_MID_2 false none (src.getD ((who * 8 + 2) % W_FULL) 0) (src.getD ((who * 8 + 3) % W_FULL) 0) (by simp)
  generalize evalWithAnswerFn h (ftsMergePairM pos s 2 who 1 PHYS_MID_2 false none _ _) = r1 at h1 ⊢
  rw [evalWithAnswerFn_bind]
  have h2 := ftsMergePairM_miss h pos s 2 who 2 PHYS_MID_2 false none (src.getD ((who * 8 + 4) % W_FULL) 0) (src.getD ((who * 8 + 5) % W_FULL) 0) (by simp)
  generalize evalWithAnswerFn h (ftsMergePairM pos s 2 who 2 PHYS_MID_2 false none _ _) = r2 at h2 ⊢
  rw [evalWithAnswerFn_bind]
  have h3 := ftsMergePairM_miss h pos s 2 who 3 PHYS_MID_2 false none (src.getD ((who * 8 + 6) % W_FULL) 0) (src.getD ((who * 8 + 7) % W_FULL) 0) (by simp)
  generalize evalWithAnswerFn h (ftsMergePairM pos s 2 who 3 PHYS_MID_2 false none _ _) = r3 at h3 ⊢
  rw [evalWithAnswerFn_bind]; generalize evalWithAnswerFn h (ftsMergePairM pos s 1 who 0 PHYS_MID_1 false none r0.1 r1.1) = r4
  rw [evalWithAnswerFn_bind]; generalize evalWithAnswerFn h (ftsMergePairM pos s 1 who 1 PHYS_MID_1 false none r2.1 r3.1) = r5
  rw [evalWithAnswerFn_bind]; generalize evalWithAnswerFn h (ftsMergePairM pos s 0 who 0 PHYS_MID_0 (decide (s = 0)) none r4.1 r5.1) = r6
  simp [h0, h1, h2, h3, evalWithAnswerFn_pure]

private theorem ftsTermOwnerM_spec (h : Hash) (skSeed : BitVec 128) (pos who x15 : Nat)
    (hx : x15 < 4) (cw : Cw3) :
    let res := evalWithAnswerFn h (ftsTermOwnerM skSeed pos who (some x15) cw)
    ∃ nL n1 n0, res.2 = some (nL, n1, n0) ∧ InStep1 nL ∧ InChain n1 ∧ InChain n0 ∧ InChain res.1 ∧
      (let gtop := evalWithAnswerFn h (ftsGuardChainM pos S_TERM 2 who x15 true (CAPS_TERM_2 - cw 2) (cw 2) nL)
       let cur := chainNodeOf (h (wireFtsLeaf pos who x15 gtop))
       let cur1 := evalWithAnswerFn h (ftsGuardChainM pos S_TERM 1 who x15 false 0 CAPS_TERM_1 cur)
       let sib1 := evalWithAnswerFn h (ftsGuardChainM pos S_TERM 1 who (x15 ^^^ 1) false (CAPS_TERM_1 - cw 1) (cw 1) n1)
       let (l1, r1) := if x15 % 2 = 0 then (cur1, sib1) else (sib1, cur1)
       let cur' := chainNodeOf (h (wireFtsNode pos S_TERM 1 who (x15 / 2) l1 r1))
       let i0 := x15 / 2
       let cur0 := evalWithAnswerFn h (ftsGuardChainM pos S_TERM 0 who i0 false 0 CAPS_TERM_0 cur')
       let sib0 := evalWithAnswerFn h (ftsGuardChainM pos S_TERM 0 who (i0 ^^^ 1) false (CAPS_TERM_0 - cw 0) (cw 0) n0)
       let (l0, r0) := if i0 % 2 = 0 then (cur0, sib0) else (sib0, cur0)
       chainNodeOf (h (wireFtsNode pos S_TERM 0 who 0 l0 r0)) = res.1) := by
  have hx4 : x15 = 0 ∨ x15 = 1 ∨ x15 = 2 ∨ x15 = 3 := by omega
  rcases hx4 with rfl | rfl | rfl | rfl <;> (
    unfold ftsTermOwnerM
    simp only [Option.map_some, Option.some.injEq,
      show (0 : Nat) ^^^ 1 = 1 by decide, show (1 : Nat) ^^^ 1 = 0 by decide,
      show (2 : Nat) ^^^ 1 = 3 by decide, show (3 : Nat) ^^^ 1 = 2 by decide]
    rw [evalWithAnswerFn_bind]; generalize hp0 : evalWithAnswerFn h (hQuery (wireFtsPrf pos who 0 skSeed)) = p0
    rw [evalWithAnswerFn_bind]; generalize hg0 : evalWithAnswerFn h (ftsGuardWithSave pos S_TERM 2 who 0 CAPS_TERM_2 true _ _) = g0
    rw [evalWithAnswerFn_bind]; generalize hl0 : evalWithAnswerFn h (hQuery (wireFtsLeaf pos who 0 g0.1)) = l0
    rw [evalWithAnswerFn_bind]; generalize hg1 : evalWithAnswerFn h (ftsGuardWithSave pos S_TERM 2 who 1 CAPS_TERM_2 true _ _) = g1
    rw [evalWithAnswerFn_bind]; generalize hl1 : evalWithAnswerFn h (hQuery (wireFtsLeaf pos who 1 g1.1)) = l1
    rw [evalWithAnswerFn_bind]; generalize hp1 : evalWithAnswerFn h (hQuery (wireFtsPrf pos who 1 skSeed)) = p1
    rw [evalWithAnswerFn_bind]; generalize hg2 : evalWithAnswerFn h (ftsGuardWithSave pos S_TERM 2 who 2 CAPS_TERM_2 true _ _) = g2
    rw [evalWithAnswerFn_bind]; generalize hl2 : evalWithAnswerFn h (hQuery (wireFtsLeaf pos who 2 g2.1)) = l2
    rw [evalWithAnswerFn_bind]; generalize hg3 : evalWithAnswerFn h (ftsGuardWithSave pos S_TERM 2 who 3 CAPS_TERM_2 true _ _) = g3
    rw [evalWithAnswerFn_bind]; generalize hl3 : evalWithAnswerFn h (hQuery (wireFtsLeaf pos who 3 g3.1)) = l3
    rw [evalWithAnswerFn_bind]; generalize hm4 : evalWithAnswerFn h (ftsMergePairM pos S_TERM 1 who 0 CAPS_TERM_1 false _ _ _) = m4
    rw [evalWithAnswerFn_bind]; generalize hm5 : evalWithAnswerFn h (ftsMergePairM pos S_TERM 1 who 1 CAPS_TERM_1 false _ _ _) = m5
    rw [evalWithAnswerFn_bind]; generalize hm6 : evalWithAnswerFn h (ftsMergePairM pos S_TERM 0 who 0 CAPS_TERM_0 false _ m4.1 m5.1) = m6
    have hm4_ch : InChain m4.1 := by rw [← hm4]; simpa using ftsMergePairM_root_ok h pos S_TERM 1 who 0 CAPS_TERM_1 false _ (chainNodeOf l0) (chainNodeOf l1)
    have hm5_ch : InChain m5.1 := by rw [← hm5]; simpa using ftsMergePairM_root_ok h pos S_TERM 1 who 1 CAPS_TERM_1 false _ (chainNodeOf l2) (chainNodeOf l3)
    have hm6_ch : InChain m6.1 := by rw [← hm6]; simpa using ftsMergePairM_root_ok h pos S_TERM 0 who 0 CAPS_TERM_0 false _ m4.1 m5.1
    first
    | (obtain ⟨nL, hL2, hL1, hLs1⟩ := ftsGuardWithSave_some h pos S_TERM 2 who 0 CAPS_TERM_2 true (cw 2) (seedNode (p0.extractLsb' 0 128))
       simp only [↓reduceIte] at hg0; rw [hg0] at hL2 hL1
       have hgn1 : g1.2 = none := by rw [← hg1, if_neg (by decide)]; exact ftsGuardWithSave_none ..
       have hgn2 : g2.2 = none := by rw [← hg2, if_neg (by decide)]; exact ftsGuardWithSave_none ..
       have hgn3 : g3.2 = none := by rw [← hg3, if_neg (by decide)]; exact ftsGuardWithSave_none ..
       obtain ⟨n1, h12, _, h1v, h1ch⟩ := ftsMergePairM_verify h pos S_TERM 1 who 0 CAPS_TERM_1 false 1 (cw 1) (chainNodeOf l0) (chainNodeOf l1) (Or.inr rfl)
       rw [hm4] at h12 h1v
       have hmn5 : m5.2 = none := by rw [← hm5]; exact ftsMergePairM_miss _ _ _ _ _ _ _ _ _ _ _ (by intro _ _ h'; cases h'; decide)
       obtain ⟨n0, h02, _, h0v, h0ch⟩ := ftsMergePairM_verify h pos S_TERM 0 who 0 CAPS_TERM_0 false 1 (cw 0) m4.1 m5.1 (Or.inr rfl)
       rw [hm6] at h02 h0v
       refine ⟨nL, n1, n0, by simp [hL2, hgn1, hgn2, hgn3, h12, hmn5, h02], hLs1 (inStep1_seedNode _),
         h1ch (inChain_chainNodeOf _) (inChain_chainNodeOf _), h0ch hm4_ch hm5_ch,
         by simp [hL2, hgn1, hgn2, hgn3, h12, hmn5, h02, hm6_ch], ?_⟩
       have h0v' := h0v rfl; have h1v' := h1v rfl; dsimp only at h0v' h1v'
       have hl0' : l0 = h (wireFtsLeaf pos who 0 g0.1) := by rw [← hl0, evalWithAnswerFn_hQuery]
       simp only [hL2, hgn1, hgn2, hgn3, h12, hmn5, h02, Option.some_or, Option.none_or, evalWithAnswerFn_pure]
       rw [h0v', h1v', hl0', ← hL1]; simp)
    | (obtain ⟨nL, hL2, hL1, hLs1⟩ := ftsGuardWithSave_some h pos S_TERM 2 who 1 CAPS_TERM_2 true (cw 2) (seedNode (p0.extractLsb' 128 128))
       simp only [↓reduceIte] at hg1; rw [hg1] at hL2 hL1
       have hgn0 : g0.2 = none := by rw [← hg0, if_neg (by decide)]; exact ftsGuardWithSave_none ..
       have hgn2 : g2.2 = none := by rw [← hg2, if_neg (by decide)]; exact ftsGuardWithSave_none ..
       have hgn3 : g3.2 = none := by rw [← hg3, if_neg (by decide)]; exact ftsGuardWithSave_none ..
       obtain ⟨n1, h12, h1v, _, h1ch⟩ := ftsMergePairM_verify h pos S_TERM 1 who 0 CAPS_TERM_1 false 0 (cw 1) (chainNodeOf l0) (chainNodeOf l1) (Or.inl rfl)
       rw [hm4] at h12 h1v
       have hmn5 : m5.2 = none := by rw [← hm5]; exact ftsMergePairM_miss _ _ _ _ _ _ _ _ _ _ _ (by intro _ _ h'; cases h'; decide)
       obtain ⟨n0, h02, _, h0v, h0ch⟩ := ftsMergePairM_verify h pos S_TERM 0 who 0 CAPS_TERM_0 false 1 (cw 0) m4.1 m5.1 (Or.inr rfl)
       rw [hm6] at h02 h0v
       refine ⟨nL, n1, n0, by simp [hL2, hgn0, hgn2, hgn3, h12, hmn5, h02], hLs1 (inStep1_seedNode _),
         h1ch (inChain_chainNodeOf _) (inChain_chainNodeOf _), h0ch hm4_ch hm5_ch,
         by simp [hL2, hgn0, hgn2, hgn3, h12, hmn5, h02, hm6_ch], ?_⟩
       have h0v' := h0v rfl; have h1v' := h1v rfl; dsimp only at h0v' h1v'
       have hl1' : l1 = h (wireFtsLeaf pos who 1 g1.1) := by rw [← hl1, evalWithAnswerFn_hQuery]
       simp only [hL2, hgn0, hgn2, hgn3, h12, hmn5, h02, Option.some_or, Option.none_or, evalWithAnswerFn_pure]
       rw [h0v', h1v', hl1', ← hL1]; simp)
    | (obtain ⟨nL, hL2, hL1, hLs1⟩ := ftsGuardWithSave_some h pos S_TERM 2 who 2 CAPS_TERM_2 true (cw 2) (seedNode (p1.extractLsb' 0 128))
       simp only [↓reduceIte] at hg2; rw [hg2] at hL2 hL1
       have hgn0 : g0.2 = none := by rw [← hg0, if_neg (by decide)]; exact ftsGuardWithSave_none ..
       have hgn1 : g1.2 = none := by rw [← hg1, if_neg (by decide)]; exact ftsGuardWithSave_none ..
       have hgn3 : g3.2 = none := by rw [← hg3, if_neg (by decide)]; exact ftsGuardWithSave_none ..
       obtain ⟨n1, h12, _, h1v, h1ch⟩ := ftsMergePairM_verify h pos S_TERM 1 who 1 CAPS_TERM_1 false 3 (cw 1) (chainNodeOf l2) (chainNodeOf l3) (Or.inr rfl)
       rw [hm5] at h12 h1v
       have hmn4 : m4.2 = none := by rw [← hm4]; exact ftsMergePairM_miss _ _ _ _ _ _ _ _ _ _ _ (by intro _ _ h'; cases h'; decide)
       obtain ⟨n0, h02, h0v, _, h0ch⟩ := ftsMergePairM_verify h pos S_TERM 0 who 0 CAPS_TERM_0 false 0 (cw 0) m4.1 m5.1 (Or.inl rfl)
       rw [hm6] at h02 h0v
       refine ⟨nL, n1, n0, by simp [hL2, hgn0, hgn1, hgn3, h12, hmn4, h02], hLs1 (inStep1_seedNode _),
         h1ch (inChain_chainNodeOf _) (inChain_chainNodeOf _), h0ch hm4_ch hm5_ch,
         by simp [hL2, hgn0, hgn1, hgn3, h12, hmn4, h02, hm6_ch], ?_⟩
       have h0v' := h0v rfl; have h1v' := h1v rfl; dsimp only at h0v' h1v'
       have hl2' : l2 = h (wireFtsLeaf pos who 2 g2.1) := by rw [← hl2, evalWithAnswerFn_hQuery]
       simp only [hL2, hgn0, hgn1, hgn3, h12, hmn4, h02, Option.some_or, Option.none_or, evalWithAnswerFn_pure]
       rw [h0v', h1v', hl2', ← hL1]; simp)
    | (obtain ⟨nL, hL2, hL1, hLs1⟩ := ftsGuardWithSave_some h pos S_TERM 2 who 3 CAPS_TERM_2 true (cw 2) (seedNode (p1.extractLsb' 128 128))
       simp only [↓reduceIte] at hg3; rw [hg3] at hL2 hL1
       have hgn0 : g0.2 = none := by rw [← hg0, if_neg (by decide)]; exact ftsGuardWithSave_none ..
       have hgn1 : g1.2 = none := by rw [← hg1, if_neg (by decide)]; exact ftsGuardWithSave_none ..
       have hgn2 : g2.2 = none := by rw [← hg2, if_neg (by decide)]; exact ftsGuardWithSave_none ..
       obtain ⟨n1, h12, h1v, _, h1ch⟩ := ftsMergePairM_verify h pos S_TERM 1 who 1 CAPS_TERM_1 false 2 (cw 1) (chainNodeOf l2) (chainNodeOf l3) (Or.inl rfl)
       rw [hm5] at h12 h1v
       have hmn4 : m4.2 = none := by rw [← hm4]; exact ftsMergePairM_miss _ _ _ _ _ _ _ _ _ _ _ (by intro _ _ h'; cases h'; decide)
       obtain ⟨n0, h02, h0v, _, h0ch⟩ := ftsMergePairM_verify h pos S_TERM 0 who 0 CAPS_TERM_0 false 0 (cw 0) m4.1 m5.1 (Or.inl rfl)
       rw [hm6] at h02 h0v
       refine ⟨nL, n1, n0, by simp [hL2, hgn0, hgn1, hgn2, h12, hmn4, h02], hLs1 (inStep1_seedNode _),
         h1ch (inChain_chainNodeOf _) (inChain_chainNodeOf _), h0ch hm4_ch hm5_ch,
         by simp [hL2, hgn0, hgn1, hgn2, h12, hmn4, h02, hm6_ch], ?_⟩
       have h0v' := h0v rfl; have h1v' := h1v rfl; dsimp only at h0v' h1v'
       have hl3' : l3 = h (wireFtsLeaf pos who 3 g3.1) := by rw [← hl3, evalWithAnswerFn_hQuery]
       simp only [hL2, hgn0, hgn1, hgn2, h12, hmn4, h02, Option.some_or, Option.none_or, evalWithAnswerFn_pure]
       rw [h0v', h1v', hl3', ← hL1]; simp))

private theorem ftsMidOwnerM_spec (h : Hash) (pos s who leaf : Nat) (src : List Node)
    (hsrc : ∀ k, InChain (src.getD k 0)) (hl : leaf < 8) (cw : Cw3) :
    let res := evalWithAnswerFn h (ftsMidOwnerM pos s who src (some leaf) cw)
    ∃ n2 n1 n0, res.2 = some (n2, n1, n0) ∧ InChain n2 ∧ InChain n1 ∧ InChain n0 ∧
      (if s = 0 then InMerkle res.1 else InChain res.1) ∧
      (let cur := src.getD ((who * 8 + leaf) % W_FULL) 0
       let cur2 := evalWithAnswerFn h (ftsGuardChainM pos s 2 who leaf false 0 PHYS_MID_2 cur)
       let sib2 := evalWithAnswerFn h (ftsGuardChainM pos s 2 who (leaf ^^^ 1) false (PHYS_MID_2 - cw 2) (cw 2) n2)
       let (l2, r2) := if leaf % 2 = 0 then (cur2, sib2) else (sib2, cur2)
       let cur := chainNodeOf (h (wireFtsNode pos s 2 who (leaf / 2) l2 r2))
       let i1 := leaf / 2
       let cur1 := evalWithAnswerFn h (ftsGuardChainM pos s 1 who i1 false 0 PHYS_MID_1 cur)
       let sib1 := evalWithAnswerFn h (ftsGuardChainM pos s 1 who (i1 ^^^ 1) false (PHYS_MID_1 - cw 1) (cw 1) n1)
       let (l1, r1) := if i1 % 2 = 0 then (cur1, sib1) else (sib1, cur1)
       let cur := chainNodeOf (h (wireFtsNode pos s 1 who (i1 / 2) l1 r1))
       let i0 := i1 / 2
       let cur0 := evalWithAnswerFn h (ftsGuardChainM pos s 0 who i0 false 0 PHYS_MID_0 cur)
       let sib0 := evalWithAnswerFn h (ftsGuardChainM pos s 0 who (i0 ^^^ 1) false (PHYS_MID_0 - cw 0) (cw 0) n0)
       let (l0, r0) := if i0 % 2 = 0 then (cur0, sib0) else (sib0, cur0)
       let ans0 := h (wireFtsNode pos s 0 who 0 l0 r0)
       (if s = 0 then merkleNodeOf ans0 else chainNodeOf ans0) = res.1) := by
  have hl8 : leaf = 0 ∨ leaf = 1 ∨ leaf = 2 ∨ leaf = 3 ∨ leaf = 4 ∨ leaf = 5 ∨ leaf = 6 ∨ leaf = 7 := by omega
  rcases hl8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
    unfold ftsMidOwnerM
    simp only [Option.map_some,
      show (0 : Nat) ^^^ 1 = 1 by decide, show (1 : Nat) ^^^ 1 = 0 by decide,
      show (2 : Nat) ^^^ 1 = 3 by decide, show (3 : Nat) ^^^ 1 = 2 by decide,
      show (4 : Nat) ^^^ 1 = 5 by decide, show (5 : Nat) ^^^ 1 = 4 by decide,
      show (6 : Nat) ^^^ 1 = 7 by decide, show (7 : Nat) ^^^ 1 = 6 by decide]
    rw [evalWithAnswerFn_bind]; generalize hr0 : evalWithAnswerFn h (ftsMergePairM pos s 2 who 0 PHYS_MID_2 false _ _ _) = r0
    rw [evalWithAnswerFn_bind]; generalize hr1 : evalWithAnswerFn h (ftsMergePairM pos s 2 who 1 PHYS_MID_2 false _ _ _) = r1
    rw [evalWithAnswerFn_bind]; generalize hr2 : evalWithAnswerFn h (ftsMergePairM pos s 2 who 2 PHYS_MID_2 false _ _ _) = r2
    rw [evalWithAnswerFn_bind]; generalize hr3 : evalWithAnswerFn h (ftsMergePairM pos s 2 who 3 PHYS_MID_2 false _ _ _) = r3
    rw [evalWithAnswerFn_bind]; generalize hr4 : evalWithAnswerFn h (ftsMergePairM pos s 1 who 0 PHYS_MID_1 false _ r0.1 r1.1) = r4
    rw [evalWithAnswerFn_bind]; generalize hr5 : evalWithAnswerFn h (ftsMergePairM pos s 1 who 1 PHYS_MID_1 false _ r2.1 r3.1) = r5
    rw [evalWithAnswerFn_bind]; generalize hr6 : evalWithAnswerFn h (ftsMergePairM pos s 0 who 0 PHYS_MID_0 (decide (s = 0)) _ r4.1 r5.1) = r6
    have hr0c : InChain r0.1 := by rw [← hr0]; simpa using ftsMergePairM_root_ok h pos s 2 who 0 PHYS_MID_2 false _ _ _
    have hr1c : InChain r1.1 := by rw [← hr1]; simpa using ftsMergePairM_root_ok h pos s 2 who 1 PHYS_MID_2 false _ _ _
    have hr2c : InChain r2.1 := by rw [← hr2]; simpa using ftsMergePairM_root_ok h pos s 2 who 2 PHYS_MID_2 false _ _ _
    have hr3c : InChain r3.1 := by rw [← hr3]; simpa using ftsMergePairM_root_ok h pos s 2 who 3 PHYS_MID_2 false _ _ _
    have hr4c : InChain r4.1 := by rw [← hr4]; simpa using ftsMergePairM_root_ok h pos s 1 who 0 PHYS_MID_1 false _ r0.1 r1.1
    have hr5c : InChain r5.1 := by rw [← hr5]; simpa using ftsMergePairM_root_ok h pos s 1 who 1 PHYS_MID_1 false _ r2.1 r3.1
    have hr6ok : if s = 0 then InMerkle r6.1 else InChain r6.1 := by
      rw [← hr6]; simpa [decide_eq_true_eq] using ftsMergePairM_root_ok h pos s 0 who 0 PHYS_MID_0 (decide (s = 0)) _ r4.1 r5.1
    have hmiss2 : ∀ {pidx sib d lt rt}, sib ≠ 2 * pidx → sib ≠ 2 * pidx + 1 →
        (evalWithAnswerFn h (ftsMergePairM pos s 2 who pidx PHYS_MID_2 false (some (sib, d)) lt rt)).2 = none :=
      fun h1 h2 => ftsMergePairM_miss _ _ _ _ _ _ _ _ _ _ _ (by intro _ _ h'; cases h'; exact ⟨h1, h2⟩)
    have hmiss1 : ∀ {pidx sib d lt rt}, sib ≠ 2 * pidx → sib ≠ 2 * pidx + 1 →
        (evalWithAnswerFn h (ftsMergePairM pos s 1 who pidx PHYS_MID_1 false (some (sib, d)) lt rt)).2 = none :=
      fun h1 h2 => ftsMergePairM_miss _ _ _ _ _ _ _ _ _ _ _ (by intro _ _ h'; cases h'; exact ⟨h1, h2⟩)
    first
    | (obtain ⟨n2, h22, _, h2v, h2ch⟩ := ftsMergePairM_verify h pos s 2 who 0 PHYS_MID_2 false 1 (cw 2) _ _ (Or.inr rfl)
       rw [hr0] at h22 h2v
       have hn1 : r1.2 = none := by rw [← hr1]; exact hmiss2 (by decide) (by decide)
       have hn2 : r2.2 = none := by rw [← hr2]; exact hmiss2 (by decide) (by decide)
       have hn3 : r3.2 = none := by rw [← hr3]; exact hmiss2 (by decide) (by decide)
       obtain ⟨n1, h12, _, h1v, h1ch⟩ := ftsMergePairM_verify h pos s 1 who 0 PHYS_MID_1 false 1 (cw 1) r0.1 r1.1 (Or.inr rfl)
       rw [hr4] at h12 h1v
       have hn5 : r5.2 = none := by rw [← hr5]; exact hmiss1 (by decide) (by decide)
       obtain ⟨n0, h02, _, h0v, h0ch⟩ := ftsMergePairM_verify h pos s 0 who 0 PHYS_MID_0 (decide (s = 0)) 1 (cw 0) r4.1 r5.1 (Or.inr rfl)
       rw [hr6] at h02 h0v
       refine ⟨n2, n1, n0, by simp [h22, hn1, hn2, hn3, h12, hn5, h02], h2ch (hsrc _) (hsrc _), h1ch hr0c hr1c, h0ch hr4c hr5c,
         by simp [h22, hn1, hn2, hn3, h12, hn5, h02]; exact hr6ok, ?_⟩
       simp only [h22, hn1, hn2, hn3, h12, hn5, h02, Option.some_or, Option.none_or, evalWithAnswerFn_pure,
         show (0 : Nat) % 2 = 0 by decide, show (0 : Nat) / 2 = 0 by decide, ↓reduceIte, show (0 : Nat) ^^^ 1 = 1 by decide]
       rw [h0v rfl, h1v rfl, h2v rfl]; split_ifs <;> simp [*])
    | (obtain ⟨n2, h22, h2v, _, h2ch⟩ := ftsMergePairM_verify h pos s 2 who 0 PHYS_MID_2 false 0 (cw 2) _ _ (Or.inl rfl)
       rw [hr0] at h22 h2v
       have hn1 : r1.2 = none := by rw [← hr1]; exact hmiss2 (by decide) (by decide)
       have hn2 : r2.2 = none := by rw [← hr2]; exact hmiss2 (by decide) (by decide)
       have hn3 : r3.2 = none := by rw [← hr3]; exact hmiss2 (by decide) (by decide)
       obtain ⟨n1, h12, _, h1v, h1ch⟩ := ftsMergePairM_verify h pos s 1 who 0 PHYS_MID_1 false 1 (cw 1) r0.1 r1.1 (Or.inr rfl)
       rw [hr4] at h12 h1v
       have hn5 : r5.2 = none := by rw [← hr5]; exact hmiss1 (by decide) (by decide)
       obtain ⟨n0, h02, _, h0v, h0ch⟩ := ftsMergePairM_verify h pos s 0 who 0 PHYS_MID_0 (decide (s = 0)) 1 (cw 0) r4.1 r5.1 (Or.inr rfl)
       rw [hr6] at h02 h0v
       refine ⟨n2, n1, n0, by simp [h22, hn1, hn2, hn3, h12, hn5, h02], h2ch (hsrc _) (hsrc _), h1ch hr0c hr1c, h0ch hr4c hr5c,
         by simp [h22, hn1, hn2, hn3, h12, hn5, h02]; exact hr6ok, ?_⟩
       simp only [h22, hn1, hn2, hn3, h12, hn5, h02, Option.some_or, Option.none_or, evalWithAnswerFn_pure,
         show ¬ ((1 : Nat) % 2 = 0) by decide, show (1 : Nat) / 2 = 0 by decide, show (0 : Nat) % 2 = 0 by decide,
         show (0 : Nat) / 2 = 0 by decide, ↓reduceIte, show (1 : Nat) ^^^ 1 = 0 by decide, show (0 : Nat) ^^^ 1 = 1 by decide]
       rw [h0v rfl, h1v rfl, h2v rfl]; split_ifs <;> simp [*])
    | (obtain ⟨n2, h22, _, h2v, h2ch⟩ := ftsMergePairM_verify h pos s 2 who 1 PHYS_MID_2 false 3 (cw 2) _ _ (Or.inr rfl)
       rw [hr1] at h22 h2v
       have hn0 : r0.2 = none := by rw [← hr0]; exact hmiss2 (by decide) (by decide)
       have hn2 : r2.2 = none := by rw [← hr2]; exact hmiss2 (by decide) (by decide)
       have hn3 : r3.2 = none := by rw [← hr3]; exact hmiss2 (by decide) (by decide)
       obtain ⟨n1, h12, h1v, _, h1ch⟩ := ftsMergePairM_verify h pos s 1 who 0 PHYS_MID_1 false 0 (cw 1) r0.1 r1.1 (Or.inl rfl)
       rw [hr4] at h12 h1v
       have hn5 : r5.2 = none := by rw [← hr5]; exact hmiss1 (by decide) (by decide)
       obtain ⟨n0, h02, _, h0v, h0ch⟩ := ftsMergePairM_verify h pos s 0 who 0 PHYS_MID_0 (decide (s = 0)) 1 (cw 0) r4.1 r5.1 (Or.inr rfl)
       rw [hr6] at h02 h0v
       refine ⟨n2, n1, n0, by simp [h22, hn0, hn2, hn3, h12, hn5, h02], h2ch (hsrc _) (hsrc _), h1ch hr0c hr1c, h0ch hr4c hr5c,
         by simp [h22, hn0, hn2, hn3, h12, hn5, h02]; exact hr6ok, ?_⟩
       simp only [h22, hn0, hn2, hn3, h12, hn5, h02, Option.some_or, Option.none_or, evalWithAnswerFn_pure,
         show (2 : Nat) % 2 = 0 by decide, show (2 : Nat) / 2 = 1 by decide, show ¬ ((1 : Nat) % 2 = 0) by decide,
         show (1 : Nat) / 2 = 0 by decide, show (0 : Nat) % 2 = 0 by decide, ↓reduceIte,
         show (2 : Nat) ^^^ 1 = 3 by decide, show (1 : Nat) ^^^ 1 = 0 by decide, show (0 : Nat) ^^^ 1 = 1 by decide]
       rw [h0v rfl, h1v rfl, h2v rfl]; split_ifs <;> simp [*])
    | (obtain ⟨n2, h22, h2v, _, h2ch⟩ := ftsMergePairM_verify h pos s 2 who 1 PHYS_MID_2 false 2 (cw 2) _ _ (Or.inl rfl)
       rw [hr1] at h22 h2v
       have hn0 : r0.2 = none := by rw [← hr0]; exact hmiss2 (by decide) (by decide)
       have hn2 : r2.2 = none := by rw [← hr2]; exact hmiss2 (by decide) (by decide)
       have hn3 : r3.2 = none := by rw [← hr3]; exact hmiss2 (by decide) (by decide)
       obtain ⟨n1, h12, h1v, _, h1ch⟩ := ftsMergePairM_verify h pos s 1 who 0 PHYS_MID_1 false 0 (cw 1) r0.1 r1.1 (Or.inl rfl)
       rw [hr4] at h12 h1v
       have hn5 : r5.2 = none := by rw [← hr5]; exact hmiss1 (by decide) (by decide)
       obtain ⟨n0, h02, _, h0v, h0ch⟩ := ftsMergePairM_verify h pos s 0 who 0 PHYS_MID_0 (decide (s = 0)) 1 (cw 0) r4.1 r5.1 (Or.inr rfl)
       rw [hr6] at h02 h0v
       refine ⟨n2, n1, n0, by simp [h22, hn0, hn2, hn3, h12, hn5, h02], h2ch (hsrc _) (hsrc _), h1ch hr0c hr1c, h0ch hr4c hr5c,
         by simp [h22, hn0, hn2, hn3, h12, hn5, h02]; exact hr6ok, ?_⟩
       simp only [h22, hn0, hn2, hn3, h12, hn5, h02, Option.some_or, Option.none_or, evalWithAnswerFn_pure,
         show ¬ ((3 : Nat) % 2 = 0) by decide, show (3 : Nat) / 2 = 1 by decide, show ¬ ((1 : Nat) % 2 = 0) by decide,
         show (1 : Nat) / 2 = 0 by decide, show (0 : Nat) % 2 = 0 by decide, ↓reduceIte,
         show (3 : Nat) ^^^ 1 = 2 by decide, show (1 : Nat) ^^^ 1 = 0 by decide, show (0 : Nat) ^^^ 1 = 1 by decide]
       rw [h0v rfl, h1v rfl, h2v rfl]; split_ifs <;> simp [*])
    | (obtain ⟨n2, h22, _, h2v, h2ch⟩ := ftsMergePairM_verify h pos s 2 who 2 PHYS_MID_2 false 5 (cw 2) _ _ (Or.inr rfl)
       rw [hr2] at h22 h2v
       have hn0 : r0.2 = none := by rw [← hr0]; exact hmiss2 (by decide) (by decide)
       have hn1 : r1.2 = none := by rw [← hr1]; exact hmiss2 (by decide) (by decide)
       have hn3 : r3.2 = none := by rw [← hr3]; exact hmiss2 (by decide) (by decide)
       obtain ⟨n1, h12, _, h1v, h1ch⟩ := ftsMergePairM_verify h pos s 1 who 1 PHYS_MID_1 false 3 (cw 1) r2.1 r3.1 (Or.inr rfl)
       rw [hr5] at h12 h1v
       have hn4 : r4.2 = none := by rw [← hr4]; exact hmiss1 (by decide) (by decide)
       obtain ⟨n0, h02, h0v, _, h0ch⟩ := ftsMergePairM_verify h pos s 0 who 0 PHYS_MID_0 (decide (s = 0)) 0 (cw 0) r4.1 r5.1 (Or.inl rfl)
       rw [hr6] at h02 h0v
       refine ⟨n2, n1, n0, by simp [h22, hn0, hn1, hn3, h12, hn4, h02], h2ch (hsrc _) (hsrc _), h1ch hr2c hr3c, h0ch hr4c hr5c,
         by simp [h22, hn0, hn1, hn3, h12, hn4, h02]; exact hr6ok, ?_⟩
       simp only [h22, hn0, hn1, hn3, h12, hn4, h02, Option.some_or, Option.none_or, evalWithAnswerFn_pure,
         show (4 : Nat) % 2 = 0 by decide, show (4 : Nat) / 2 = 2 by decide, show (2 : Nat) % 2 = 0 by decide,
         show (2 : Nat) / 2 = 1 by decide, show ¬ ((1 : Nat) % 2 = 0) by decide, ↓reduceIte,
         show (4 : Nat) ^^^ 1 = 5 by decide, show (2 : Nat) ^^^ 1 = 3 by decide, show (1 : Nat) ^^^ 1 = 0 by decide]
       rw [h0v rfl, h1v rfl, h2v rfl]; split_ifs <;> simp [*])
    | (obtain ⟨n2, h22, h2v, _, h2ch⟩ := ftsMergePairM_verify h pos s 2 who 2 PHYS_MID_2 false 4 (cw 2) _ _ (Or.inl rfl)
       rw [hr2] at h22 h2v
       have hn0 : r0.2 = none := by rw [← hr0]; exact hmiss2 (by decide) (by decide)
       have hn1 : r1.2 = none := by rw [← hr1]; exact hmiss2 (by decide) (by decide)
       have hn3 : r3.2 = none := by rw [← hr3]; exact hmiss2 (by decide) (by decide)
       obtain ⟨n1, h12, _, h1v, h1ch⟩ := ftsMergePairM_verify h pos s 1 who 1 PHYS_MID_1 false 3 (cw 1) r2.1 r3.1 (Or.inr rfl)
       rw [hr5] at h12 h1v
       have hn4 : r4.2 = none := by rw [← hr4]; exact hmiss1 (by decide) (by decide)
       obtain ⟨n0, h02, h0v, _, h0ch⟩ := ftsMergePairM_verify h pos s 0 who 0 PHYS_MID_0 (decide (s = 0)) 0 (cw 0) r4.1 r5.1 (Or.inl rfl)
       rw [hr6] at h02 h0v
       refine ⟨n2, n1, n0, by simp [h22, hn0, hn1, hn3, h12, hn4, h02], h2ch (hsrc _) (hsrc _), h1ch hr2c hr3c, h0ch hr4c hr5c,
         by simp [h22, hn0, hn1, hn3, h12, hn4, h02]; exact hr6ok, ?_⟩
       simp only [h22, hn0, hn1, hn3, h12, hn4, h02, Option.some_or, Option.none_or, evalWithAnswerFn_pure,
         show ¬ ((5 : Nat) % 2 = 0) by decide, show (5 : Nat) / 2 = 2 by decide, show (2 : Nat) % 2 = 0 by decide,
         show (2 : Nat) / 2 = 1 by decide, show ¬ ((1 : Nat) % 2 = 0) by decide, ↓reduceIte,
         show (5 : Nat) ^^^ 1 = 4 by decide, show (2 : Nat) ^^^ 1 = 3 by decide, show (1 : Nat) ^^^ 1 = 0 by decide]
       rw [h0v rfl, h1v rfl, h2v rfl]; split_ifs <;> simp [*])
    | (obtain ⟨n2, h22, _, h2v, h2ch⟩ := ftsMergePairM_verify h pos s 2 who 3 PHYS_MID_2 false 7 (cw 2) _ _ (Or.inr rfl)
       rw [hr3] at h22 h2v
       have hn0 : r0.2 = none := by rw [← hr0]; exact hmiss2 (by decide) (by decide)
       have hn1 : r1.2 = none := by rw [← hr1]; exact hmiss2 (by decide) (by decide)
       have hn2 : r2.2 = none := by rw [← hr2]; exact hmiss2 (by decide) (by decide)
       obtain ⟨n1, h12, h1v, _, h1ch⟩ := ftsMergePairM_verify h pos s 1 who 1 PHYS_MID_1 false 2 (cw 1) r2.1 r3.1 (Or.inl rfl)
       rw [hr5] at h12 h1v
       have hn4 : r4.2 = none := by rw [← hr4]; exact hmiss1 (by decide) (by decide)
       obtain ⟨n0, h02, h0v, _, h0ch⟩ := ftsMergePairM_verify h pos s 0 who 0 PHYS_MID_0 (decide (s = 0)) 0 (cw 0) r4.1 r5.1 (Or.inl rfl)
       rw [hr6] at h02 h0v
       refine ⟨n2, n1, n0, by simp [h22, hn0, hn1, hn2, h12, hn4, h02], h2ch (hsrc _) (hsrc _), h1ch hr2c hr3c, h0ch hr4c hr5c,
         by simp [h22, hn0, hn1, hn2, h12, hn4, h02]; exact hr6ok, ?_⟩
       simp only [h22, hn0, hn1, hn2, h12, hn4, h02, Option.some_or, Option.none_or, evalWithAnswerFn_pure,
         show (6 : Nat) % 2 = 0 by decide, show (6 : Nat) / 2 = 3 by decide, show ¬ ((3 : Nat) % 2 = 0) by decide,
         show (3 : Nat) / 2 = 1 by decide, show ¬ ((1 : Nat) % 2 = 0) by decide, ↓reduceIte,
         show (6 : Nat) ^^^ 1 = 7 by decide, show (3 : Nat) ^^^ 1 = 2 by decide, show (1 : Nat) ^^^ 1 = 0 by decide]
       rw [h0v rfl, h1v rfl, h2v rfl]; split_ifs <;> simp [*])
    | (obtain ⟨n2, h22, h2v, _, h2ch⟩ := ftsMergePairM_verify h pos s 2 who 3 PHYS_MID_2 false 6 (cw 2) _ _ (Or.inl rfl)
       rw [hr3] at h22 h2v
       have hn0 : r0.2 = none := by rw [← hr0]; exact hmiss2 (by decide) (by decide)
       have hn1 : r1.2 = none := by rw [← hr1]; exact hmiss2 (by decide) (by decide)
       have hn2 : r2.2 = none := by rw [← hr2]; exact hmiss2 (by decide) (by decide)
       obtain ⟨n1, h12, h1v, _, h1ch⟩ := ftsMergePairM_verify h pos s 1 who 1 PHYS_MID_1 false 2 (cw 1) r2.1 r3.1 (Or.inl rfl)
       rw [hr5] at h12 h1v
       have hn4 : r4.2 = none := by rw [← hr4]; exact hmiss1 (by decide) (by decide)
       obtain ⟨n0, h02, h0v, _, h0ch⟩ := ftsMergePairM_verify h pos s 0 who 0 PHYS_MID_0 (decide (s = 0)) 0 (cw 0) r4.1 r5.1 (Or.inl rfl)
       rw [hr6] at h02 h0v
       refine ⟨n2, n1, n0, by simp [h22, hn0, hn1, hn2, h12, hn4, h02], h2ch (hsrc _) (hsrc _), h1ch hr2c hr3c, h0ch hr4c hr5c,
         by simp [h22, hn0, hn1, hn2, h12, hn4, h02]; exact hr6ok, ?_⟩
       simp only [h22, hn0, hn1, hn2, h12, hn4, h02, Option.some_or, Option.none_or, evalWithAnswerFn_pure,
         show ¬ ((7 : Nat) % 2 = 0) by decide, show (7 : Nat) / 2 = 3 by decide, show ¬ ((3 : Nat) % 2 = 0) by decide,
         show (3 : Nat) / 2 = 1 by decide, show ¬ ((1 : Nat) % 2 = 0) by decide, ↓reduceIte,
         show (7 : Nat) ^^^ 1 = 6 by decide, show (3 : Nat) ^^^ 1 = 2 by decide, show (1 : Nat) ^^^ 1 = 0 by decide]
       rw [h0v rfl, h1v rfl, h2v rfl]; split_ifs <;> simp [*]))

/-- Helper: `ftsTermRowGo` produces a length-`W_FULL` list of `InChain` roots and extracts `who15`'s tuple. -/
private theorem ftsTermRowM_spec (h : Hash) (skSeed : BitVec 128) (pos who15 x15 : Nat)
    (hwho : who15 < W_FULL) (hx : x15 < 4) (cw : Cw3) :
    let res := evalWithAnswerFn h (ftsTermRowM skSeed pos who15 x15 cw)
    res.1.length = W_FULL ∧ (∀ k, InChain (res.1.getD k 0)) ∧
    res.2 = (evalWithAnswerFn h (ftsTermOwnerM skSeed pos who15 (some x15) cw)).2.getD (0, 0, 0) ∧
    res.1.getD who15 0 = (evalWithAnswerFn h (ftsTermOwnerM skSeed pos who15 (some x15) cw)).1 := by
  have hgo : ∀ rem acc saved, rem ≤ W_FULL → acc.length = W_FULL - rem →
      (∀ x ∈ acc, InChain x) →
      (W_FULL - rem > who15 →
        saved = (evalWithAnswerFn h (ftsTermOwnerM skSeed pos who15 (some x15) cw)).2.getD (0, 0, 0) ∧
        acc.reverse.getD who15 0 = (evalWithAnswerFn h (ftsTermOwnerM skSeed pos who15 (some x15) cw)).1) →
      let res := evalWithAnswerFn h (ftsTermRowGo skSeed pos who15 x15 cw rem acc saved)
      res.1.length = W_FULL ∧ (∀ x ∈ res.1, InChain x) ∧
      res.2 = (evalWithAnswerFn h (ftsTermOwnerM skSeed pos who15 (some x15) cw)).2.getD (0, 0, 0) ∧
      res.1.getD who15 0 = (evalWithAnswerFn h (ftsTermOwnerM skSeed pos who15 (some x15) cw)).1 := by
    intro rem
    induction rem with
    | zero =>
      intro acc saved _ hlen hmem hpast
      simp only [ftsTermRowGo, evalWithAnswerFn_pure, List.length_reverse, Nat.sub_zero] at hlen ⊢
      obtain ⟨hs, hg⟩ := hpast (by omega)
      exact ⟨hlen, fun x hx => hmem x (List.mem_reverse.mp hx), hs, hg⟩
    | succ rem ih =>
      intro acc saved hle hlen hmem hpast
      set who := W_FULL - (rem + 1)
      have hroot_ch : InChain (evalWithAnswerFn h (ftsTermOwnerM skSeed pos who
          (if who = who15 then some x15 else none) cw)).1 :=
        ftsTermOwnerM_root_inChain h skSeed pos who _ cw
      unfold ftsTermRowGo
      simp only [evalWithAnswerFn_bind]
      apply ih _ _ (by omega) (by simp [hlen]; omega)
      · intro x hx; simp only [List.mem_cons] at hx; rcases hx with rfl | hx; exact hroot_ch; exact hmem x hx
      · intro hgt
        by_cases heq : who = who15
        · have heq' : W_FULL - (rem + 1) = who15 := heq
          obtain ⟨nL, n1, n0, h2, _⟩ := ftsTermOwnerM_spec h skSeed pos who15 x15 hx cw
          simp only [heq', ↓reduceIte, h2, Option.getD_some, List.reverse_cons]
          refine ⟨trivial, ?_⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hlen]; omega)]
          simp [hlen, heq]
        · have hprev : W_FULL - (rem + 1) > who15 := by omega
          obtain ⟨hs, hg⟩ := hpast hprev
          have hnone : (evalWithAnswerFn h (ftsTermOwnerM skSeed pos who none cw)).2 = none :=
            ftsTermOwnerM_none_snd h skSeed pos who cw
          have heq' : W_FULL - (rem + 1) ≠ who15 := heq
          simp only [heq', ↓reduceIte, hnone]
          refine ⟨hs, ?_⟩
          rw [List.reverse_cons, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by simp [hlen]; omega)]
          simpa [List.getD_eq_getElem?_getD] using hg
  have h0 := hgo W_FULL [] (0, 0, 0) le_rfl rfl (by simp) (by omega)
  refine ⟨h0.1, fun k => ?_, h0.2.2.1, h0.2.2.2⟩
  by_cases hk : k < (evalWithAnswerFn h (ftsTermRowM skSeed pos who15 x15 cw)).1.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    exact h0.2.1 _ (List.getElem_mem hk)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    exact inChain_zero

/-- Helper: `ftsMidRowM` produces a length-`ftsRowWidth s` list of roots and extracts `whoT`'s tuple. -/
private theorem ftsMidRowM_spec (h : Hash) (pos s whoT leafT : Nat) (src : List Node)
    (hsrc : ∀ k, InChain (src.getD k 0)) (hwho : whoT < ftsRowWidth s) (hl : leafT < 8)
    (cw : Cw3) :
    let res := evalWithAnswerFn h (ftsMidRowM pos s whoT leafT src cw)
    res.1.length = ftsRowWidth s ∧
    (∀ k, if s = 0 then InMerkle (res.1.getD k 0) else InChain (res.1.getD k 0)) ∧
    res.2 = (evalWithAnswerFn h (ftsMidOwnerM pos s whoT src (some leafT) cw)).2.getD (0, 0, 0) ∧
    res.1.getD whoT 0 = (evalWithAnswerFn h (ftsMidOwnerM pos s whoT src (some leafT) cw)).1 := by
  set wS := ftsRowWidth s
  have hgo : ∀ rem acc saved, rem ≤ wS → acc.length = wS - rem →
      (∀ x ∈ acc, if s = 0 then InMerkle x else InChain x) →
      (wS - rem > whoT →
        saved = (evalWithAnswerFn h (ftsMidOwnerM pos s whoT src (some leafT) cw)).2.getD (0, 0, 0) ∧
        acc.reverse.getD whoT 0 = (evalWithAnswerFn h (ftsMidOwnerM pos s whoT src (some leafT) cw)).1) →
      let res := evalWithAnswerFn h (ftsMidRowGo pos s wS whoT leafT src cw rem acc saved)
      res.1.length = wS ∧ (∀ x ∈ res.1, if s = 0 then InMerkle x else InChain x) ∧
      res.2 = (evalWithAnswerFn h (ftsMidOwnerM pos s whoT src (some leafT) cw)).2.getD (0, 0, 0) ∧
      res.1.getD whoT 0 = (evalWithAnswerFn h (ftsMidOwnerM pos s whoT src (some leafT) cw)).1 := by
    intro rem
    induction rem with
    | zero =>
      intro acc saved _ hlen hmem hpast
      simp only [ftsMidRowGo, evalWithAnswerFn_pure, List.length_reverse, Nat.sub_zero] at hlen ⊢
      obtain ⟨hs, hg⟩ := hpast (by omega)
      exact ⟨hlen, fun x hx => hmem x (List.mem_reverse.mp hx), hs, hg⟩
    | succ rem ih =>
      intro acc saved hle hlen hmem hpast
      set who := wS - (rem + 1)
      have hroot_ok : if s = 0 then
          InMerkle (evalWithAnswerFn h (ftsMidOwnerM pos s who src (if who = whoT then some leafT else none) cw)).1
        else
          InChain (evalWithAnswerFn h (ftsMidOwnerM pos s who src (if who = whoT then some leafT else none) cw)).1 :=
        ftsMidOwnerM_root_ok h pos s who src _ cw
      unfold ftsMidRowGo
      simp only [evalWithAnswerFn_bind]
      apply ih _ _ (by omega) (by simp [hlen]; omega)
      · intro x hx; simp only [List.mem_cons] at hx; rcases hx with rfl | hx; exact hroot_ok; exact hmem x hx
      · intro hgt
        by_cases heq : who = whoT
        · have heq' : wS - (rem + 1) = whoT := heq
          obtain ⟨n2, n1, n0, h2, _⟩ := ftsMidOwnerM_spec h pos s whoT leafT src hsrc hl cw
          simp only [heq', ↓reduceIte, h2, Option.getD_some, List.reverse_cons]
          refine ⟨trivial, ?_⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hlen]; omega)]
          simp [hlen, heq]
        · have hprev : wS - (rem + 1) > whoT := by omega
          obtain ⟨hs, hg⟩ := hpast hprev
          have hnone : (evalWithAnswerFn h (ftsMidOwnerM pos s who src none cw)).2 = none :=
            ftsMidOwnerM_none_snd h pos s who src cw
          have heq' : wS - (rem + 1) ≠ whoT := heq
          simp only [heq', ↓reduceIte, hnone]
          refine ⟨hs, ?_⟩
          rw [List.reverse_cons, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by simp [hlen]; omega)]
          simpa [List.getD_eq_getElem?_getD] using hg
  have h0 := hgo wS [] (0, 0, 0) le_rfl (by simp) (by simp) (by omega)
  refine ⟨h0.1, fun k => ?_, h0.2.2.1, h0.2.2.2⟩
  by_cases hk : k < (evalWithAnswerFn h (ftsMidRowM pos s whoT leafT src cw)).1.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    exact h0.2.1 _ (List.getElem_mem hk)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    split_ifs
    · exact inMerkle_zero
    · exact inChain_zero

private theorem ftsUpperSignM_verify (h : Hash) (pos u0 : Nat) (hu : u0 < 8) (t8 : List Node) :
    let up := evalWithAnswerFn h (ftsUpperSignM pos u0 t8)
    let cur := t8.getD (u0 % W_FULL) 0
    let s0 := up.2.getD 0 0
    let (ul0, ur0) := if u0 % 2 = 0 then (cur, s0) else (s0, cur)
    let cur1 := merkleNodeOf (h (wireFtsNode pos S_UPPER 0 0 (u0 / 2) ul0 ur0))
    let s1 := up.2.getD 1 0
    let (ul1, ur1) := if (u0 / 2) % 2 = 0 then (cur1, s1) else (s1, cur1)
    let cur2 := merkleNodeOf (h (wireFtsNode pos S_UPPER 1 0 (u0 / 4) ul1 ur1))
    let s2 := up.2.getD 2 0
    (if (u0 / 4) % 2 = 0 then (cur2, s2) else (s2, cur2)) = up.1 := by
  dsimp only
  have hu8 : u0 = 0 ∨ u0 = 1 ∨ u0 = 2 ∨ u0 = 3 ∨ u0 = 4 ∨ u0 = 5 ∨ u0 = 6 ∨ u0 = 7 := by omega
  rcases hu8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
    unfold ftsUpperSignM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, W_FULL,
      show (0 : Nat) ^^^ 1 = 1 by decide, show (1 : Nat) ^^^ 1 = 0 by decide,
      show (2 : Nat) ^^^ 1 = 3 by decide, show (3 : Nat) ^^^ 1 = 2 by decide,
      show (4 : Nat) ^^^ 1 = 5 by decide, show (5 : Nat) ^^^ 1 = 4 by decide,
      show (6 : Nat) ^^^ 1 = 7 by decide, show (7 : Nat) ^^^ 1 = 6 by decide]
    rfl)

/-- FTS sign-verify correctness & range bounds! -/
theorem ftsSignM_spec (h : Hash) (skSeed : BitVec 128) (gd : HMsgOut) :
    let res := evalWithAnswerFn h (ftsSignM skSeed gd)
    InStep1 res.2.1 ∧ res.2.2.1.length = 50 ∧ (∀ x ∈ res.2.2.1, InChain x) ∧
    res.2.2.2.length = 3 ∧ (∀ x ∈ res.2.2.2, InMerkle x) ∧
    (∀ p : ParsedSig,
      p.step1 ⟨4, by decide⟩ = res.2.1 →
      (∀ k : Fin 50, p.chains ⟨k.val, by unfold CHAIN_SLOTS; omega⟩ = res.2.2.1.getD k.val 0) →
      (∀ k : Fin 3, p.merkle ⟨k.val, by unfold MERKLE_SLOTS; omega⟩ = res.2.2.2.getD k.val 0) →
      evalWithAnswerFn h (ftsVerifyM gd p) = res.1) := by
  have hpath := gd.path53.isLt
  have hx15 : gd.path53.toNat % 4 < 4 := Nat.mod_lt _ (by decide)
  have hwho15 : (gd.path53.toNat / 4) % W_FULL < W_FULL := Nat.mod_lt _ (by decide)
  have htermRow := ftsTermRowM_spec h skSeed gd.pos.val ((gd.path53.toNat / 4) % W_FULL)
    (gd.path53.toNat % 4) hwho15 hx15 (decodeTermCw gd.termRank)
  obtain ⟨nL, n1, n0, ht2, hInL, hIn1, hIn0, _, hTermVer⟩ :=
    ftsTermOwnerM_spec h skSeed gd.pos.val ((gd.path53.toNat / 4) % W_FULL)
      (gd.path53.toNat % 4) hx15 (decodeTermCw gd.termRank)
  have hmidGo : ∀ rem src saved, rem ≤ R_MID →
      (∀ k, InChain (src.getD k 0)) →
      saved.length = 3 * (R_MID - rem) →
      (∀ x ∈ saved, InChain x) →
      let mRes := evalWithAnswerFn h (ftsMidRowsGo gd rem src saved)
      mRes.1.length = (if rem = 0 then src.length else ftsRowWidth 0) ∧
      (rem > 0 → ∀ k, InMerkle (mRes.1.getD k 0)) ∧
      mRes.2.length = 3 * R_MID ∧ (∀ x ∈ mRes.2, InChain x) ∧
      (∀ p : ParsedSig,
        (∀ j, (hj : j < 3 * R_MID) → p.chains ⟨2 + j, by unfold CHAIN_SLOTS; unfold R_MID at hj; omega⟩ = mRes.2.getD j 0) →
        evalWithAnswerFn h (ftsVerifyMidGo gd p rem
          (src.getD ((gd.path53.toNat / 2 ^ (2 + 3 * (R_MID - rem))) % W_FULL) 0)) =
        mRes.1.getD ((gd.path53.toNat / 2 ^ 50) % W_FULL) 0) := by
    intro rem
    induction rem with
    | zero =>
      intro src saved _ _ hlen hmem
      simp only [ftsMidRowsGo, ftsVerifyMidGo, evalWithAnswerFn_pure, Nat.sub_zero, ↓reduceIte] at hlen ⊢
      refine ⟨trivial, fun h0 => absurd h0 (by omega), hlen, hmem, fun _ _ => ?_⟩
      unfold R_MID; rfl
    | succ rem ih =>
      intro src saved hrem hsrc hlen hmem
      set s := rem
      set step := 15 - s
      have hsLt : s < R_MID := by unfold R_MID at hrem ⊢; omega
      have hleaf : (ftsMidStep gd.path53.toNat s).1 < 8 := Nat.mod_lt _ (by decide)
      have hs15 : s ≤ 15 := by unfold R_MID at hrem; omega
      have hpath53 : gd.path53.toNat < 9007199254740992 := by
        have : 2 ^ PATH_BITS = 9007199254740992 := by decide
        omega
      have hwho : (ftsMidStep gd.path53.toNat s).2 < ftsRowWidth s := by
        unfold ftsMidStep ftsRowWidth; dsimp only
        have hdiv : gd.path53.toNat / 2 ^ (2 + 3 * (15 - s)) / 8 = gd.path53.toNat / 2 ^ (50 - 3 * s) := by
          rw [Nat.div_div_eq_div_mul, show (8 : Nat) = 2 ^ 3 by decide, ← pow_add]
          congr 2; omega
        rw [hdiv]
        match s with
        | 0 => simp only [W_FULL]; omega
        | 1 => simp only [W_FULL]; omega
        | s' + 2 => exact Nat.mod_lt _ (by decide)
      have hrow := ftsMidRowM_spec h gd.pos.val s (ftsMidStep gd.path53.toNat s).2
        (ftsMidStep gd.path53.toNat s).1 src hsrc hwho hleaf (decodeMidCw (gd.midRanks ⟨s, hsLt⟩))
      obtain ⟨n2, n1, n0, hm2, hIn2, hIn1, hIn0, _, hMidVer⟩ :=
        ftsMidOwnerM_spec h gd.pos.val s (ftsMidStep gd.path53.toNat s).2
          (ftsMidStep gd.path53.toNat s).1 src hsrc hleaf (decodeMidCw (gd.midRanks ⟨s, hsLt⟩))
      have hdst_ch : ∀ k, InChain ((evalWithAnswerFn h (ftsMidRowM gd.pos.val s
          (ftsMidStep gd.path53.toNat s).2 (ftsMidStep gd.path53.toNat s).1 src
          (decodeMidCw (gd.midRanks ⟨s, hsLt⟩)))).1.getD k 0) := fun k => by
        have := hrow.2.1 k
        split_ifs at this with hs0
        · exact inChain_of_inMerkle this
        · exact this
      have hstep_eq : 3 * (R_MID - rem) = saved.length + 3 := by omega
      have hih := ih
        (evalWithAnswerFn h (ftsMidRowM gd.pos.val s (ftsMidStep gd.path53.toNat s).2
          (ftsMidStep gd.path53.toNat s).1 src (decodeMidCw (gd.midRanks ⟨s, hsLt⟩)))).1
        (saved ++ [n2, n1, n0]) (by omega) hdst_ch (by simp [hlen]; omega)
        (fun x hx => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with hx | rfl | rfl | rfl
          · exact hmem x hx
          · exact hIn2
          · exact hIn1
          · exact hIn0)
      dsimp only
      unfold ftsMidRowsGo
      simp only [hsLt, ↓reduceDIte, evalWithAnswerFn_bind]
      have hres2 : (evalWithAnswerFn h (ftsMidRowM gd.pos.val s (ftsMidStep gd.path53.toNat s).2
          (ftsMidStep gd.path53.toNat s).1 src (decodeMidCw (gd.midRanks ⟨s, hsLt⟩)))).2 = (n2, n1, n0) := by
        rw [hrow.2.2.1, hm2]; rfl
      have hres_pair : evalWithAnswerFn h (ftsMidRowM gd.pos.val s (ftsMidStep gd.path53.toNat s).2
          (ftsMidStep gd.path53.toNat s).1 src (decodeMidCw (gd.midRanks ⟨s, hsLt⟩))) =
          ((evalWithAnswerFn h (ftsMidRowM gd.pos.val s (ftsMidStep gd.path53.toNat s).2
            (ftsMidStep gd.path53.toNat s).1 src (decodeMidCw (gd.midRanks ⟨s, hsLt⟩)))).1, (n2, n1, n0)) :=
        Prod.ext rfl hres2
      rw [hres_pair]; dsimp only
      refine ⟨?_, ?_, hih.2.2.1, hih.2.2.2.1, fun p hp => ?_⟩
      · cases rem with
        | zero => exact hih.1.trans hrow.1
        | succ _ => exact hih.1
      · intro _
        cases rem with
        | zero =>
          intro k
          have hs0 : s = 0 := rfl
          simpa [hs0, ftsMidRowsGo, evalWithAnswerFn_pure] using hrow.2.1 k
        | succ _ => exact hih.2.1 (by omega)
      · unfold ftsVerifyMidGo
        simp only [hsLt, ↓reduceDIte, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
        have hc_eq : ∀ off < 3,
            (if h : 2 + 3 * (15 - s) + off < CHAIN_SLOTS then p.chains ⟨2 + 3 * (15 - s) + off, h⟩ else 0) =
              ([n2, n1, n0] : List Node).getD off 0 := by
          intro off hoff
          have hlt : 2 + 3 * (15 - s) + off < CHAIN_SLOTS := by unfold CHAIN_SLOTS; omega
          rw [dif_pos hlt]
          have hidx : 3 * (15 - s) + off < 3 * R_MID := by unfold R_MID; omega
          have hsaved_eq : saved.length = 3 * (15 - s) := by unfold R_MID at hlen; omega
          let src' := (evalWithAnswerFn h (ftsMidRowM gd.pos.val s (ftsMidStep gd.path53.toNat s).2
              (ftsMidStep gd.path53.toNat s).1 src (decodeMidCw (gd.midRanks ⟨s, hsLt⟩)))).1
          have hpre : (evalWithAnswerFn h (ftsMidRowsGo gd rem src' (saved ++ [n2, n1, n0]))).2.getD (3 * (15 - s) + off) 0 =
              ([n2, n1, n0] : List Node).getD off 0 := by
            -- `ftsMidRowsGo` only appends to `saved`
            have happ : ∀ r sc sv, ∃ tail, (evalWithAnswerFn h (ftsMidRowsGo gd r sc sv)).2 = sv ++ tail := by
              intro r; induction r with
              | zero => intro sc sv; exact ⟨[], by simp [ftsMidRowsGo]⟩
              | succ r ihr =>
                intro sc sv
                unfold ftsMidRowsGo; simp only [evalWithAnswerFn_bind]
                rcases evalWithAnswerFn h (ftsMidRowM gd.pos.val r (ftsMidStep gd.path53.toNat r).2
                    (ftsMidStep gd.path53.toNat r).1 sc
                    (if hs : r < R_MID then decodeMidCw (gd.midRanks ⟨r, hs⟩) else decodeMidCw ⟨0, by decide⟩)) with
                  ⟨dst, a, b, c⟩
                dsimp only
                obtain ⟨t, ht⟩ := ihr dst (sv ++ [a, b, c])
                exact ⟨[a, b, c] ++ t, by simpa [List.append_assoc] using ht⟩
            obtain ⟨tail, htail⟩ := happ rem src' (saved ++ [n2, n1, n0])
            rw [htail, List.append_assoc, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega), hsaved_eq, Nat.add_sub_cancel_left,
                List.getElem?_append_left (by simp; omega)]
            rfl
          have hlt' : 2 + (3 * (15 - s) + off) < CHAIN_SLOTS := by omega
          have hfin : (⟨2 + 3 * (15 - s) + off, hlt⟩ : Fin CHAIN_SLOTS) =
              ⟨2 + (3 * (15 - s) + off), hlt'⟩ := Fin.ext (Nat.add_assoc 2 (3 * (15 - s)) off)
          rw [hfin, hp _ hidx, hpre]
        have hget3 : ∀ (a b c : Node), [a, b, c].getD 0 0 = a ∧ [a, b, c].getD 1 0 = b ∧ [a, b, c].getD 2 0 = c :=
          fun _ _ _ => ⟨rfl, rfl, rfl⟩
        rw [hc_eq 0 (by decide), hc_eq 1 (by decide), hc_eq 2 (by decide),
            (hget3 n2 n1 n0).1, (hget3 n2 n1 n0).2.1, (hget3 n2 n1 n0).2.2]
        have hidx_eq : ((gd.path53.toNat / 2 ^ (2 + 3 * (R_MID - (rem + 1)))) % W_FULL) =
            ((ftsMidStep gd.path53.toNat s).2 * 8 + (ftsMidStep gd.path53.toNat s).1) % W_FULL := by
          unfold ftsMidStep W_FULL R_MID
          have heq1 : R_MID - (rem + 1) = 15 - s := by unfold R_MID; omega
          rw [show 16 - (rem + 1) = 15 - s by omega]
          set q := gd.path53.toNat / 2 ^ (2 + 3 * (15 - s))
          have : ((q / 8) % 512 * 8 + q % 8) % 512 = q % 512 := by omega
          exact this.symm
        rw [hidx_eq]
        dsimp only at hMidVer
        rw [hMidVer, ← hrow.2.2.2]
        have hnext_idx : (ftsMidStep gd.path53.toNat s).2 =
            (gd.path53.toNat / 2 ^ (2 + 3 * (R_MID - rem))) % W_FULL := by
          unfold ftsMidStep; dsimp only
          rw [Nat.div_div_eq_div_mul, show (8 : Nat) = 2 ^ 3 by decide, ← pow_add]
          congr 3; dsimp only [s]; unfold R_MID; omega
        have harg : (evalWithAnswerFn h (ftsMidRowM gd.pos.val s (ftsMidStep gd.path53.toNat s).2
            (ftsMidStep gd.path53.toNat s).1 src (decodeMidCw (gd.midRanks ⟨s, hsLt⟩)))).1.getD
              (ftsMidStep gd.path53.toNat s).2 0 =
            (evalWithAnswerFn h (ftsMidRowM gd.pos.val s (ftsMidStep gd.path53.toNat s).2
            (ftsMidStep gd.path53.toNat s).1 src (decodeMidCw (gd.midRanks ⟨s, hsLt⟩)))).1.getD
              ((gd.path53.toNat / 2 ^ (2 + 3 * (R_MID - rem))) % W_FULL) 0 :=
          congrArg (fun idx => (evalWithAnswerFn h (ftsMidRowM gd.pos.val s (ftsMidStep gd.path53.toNat s).2
            (ftsMidStep gd.path53.toNat s).1 src (decodeMidCw (gd.midRanks ⟨s, hsLt⟩)))).1.getD idx 0) hnext_idx
        rw [harg]
        exact hih.2.2.2.2 p hp
  let termRow1 := (evalWithAnswerFn h (ftsTermRowM skSeed gd.pos.val ((gd.path53.toNat / 4) % W_FULL)
      (gd.path53.toNat % 4) (decodeTermCw gd.termRank))).1
  have hmid := hmidGo R_MID termRow1 [] le_rfl htermRow.2.1 (by simp) (by simp)
  have htres2 : (evalWithAnswerFn h (ftsTermRowM skSeed gd.pos.val ((gd.path53.toNat / 4) % W_FULL)
      (gd.path53.toNat % 4) (decodeTermCw gd.termRank))).2 = (nL, n1, n0) := by
    rw [htermRow.2.2.1, ht2]; rfl
  have htres : evalWithAnswerFn h (ftsTermRowM skSeed gd.pos.val ((gd.path53.toNat / 4) % W_FULL)
      (gd.path53.toNat % 4) (decodeTermCw gd.termRank)) =
      (termRow1, (nL, n1, n0)) :=
    Prod.ext rfl htres2
  dsimp only; unfold ftsSignM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  rw [htres]
  dsimp only
  set top8 := (evalWithAnswerFn h (ftsMidRowsGo gd R_MID termRow1 [])).1
  have hu0 : gd.path53.toNat / 1125899906842624 < 8 := by
    have : 2 ^ PATH_BITS = 9007199254740992 := by decide
    omega
  have hup_ok : ∀ x ∈ (evalWithAnswerFn h (ftsUpperSignM gd.pos.val (gd.path53.toNat / 2 ^ 50) top8)).2, InMerkle x := by
    intro x hx
    simp only [ftsUpperSignM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hmid.2.1 (by decide) _
    · have h4 : gd.path53.toNat / 1125899906842624 / 2 = 0 ∨ gd.path53.toNat / 1125899906842624 / 2 = 1 ∨
                gd.path53.toNat / 1125899906842624 / 2 = 2 ∨ gd.path53.toNat / 1125899906842624 / 2 = 3 := by omega
      rcases h4 with h4 | h4 | h4 | h4 <;>
        simp [h4, show (0 : Nat) ^^^ 1 = 1 by decide, show (1 : Nat) ^^^ 1 = 0 by decide,
          show (2 : Nat) ^^^ 1 = 3 by decide, show (3 : Nat) ^^^ 1 = 2 by decide, inMerkle_merkleNodeOf]
    · have h2 : gd.path53.toNat / 1125899906842624 / 4 = 0 ∨ gd.path53.toNat / 1125899906842624 / 4 = 1 := by omega
      rcases h2 with h2 | h2 <;>
        simp [h2, show (0 : Nat) ^^^ 1 = 1 by decide, show (1 : Nat) ^^^ 1 = 0 by decide, inMerkle_merkleNodeOf]
  refine ⟨hInL, by rw [List.length_append, hmid.2.2.1]; simp [R_MID], ?_, by simp [ftsUpperSignM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure], hup_ok, ?_⟩
  · intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl) | hx
    · exact hIn1
    · exact hIn0
    · exact hmid.2.2.2.1 x hx
  · intro p hpS1 hpCh hpMk
    unfold ftsVerifyM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
    have hget2 : ∀ (a b : Node) (t : List Node), ([a, b] ++ t).getD 0 0 = a ∧ ([a, b] ++ t).getD 1 0 = b :=
      fun _ _ _ => ⟨rfl, rfl⟩
    rw [hpS1, hpCh ⟨0, by decide⟩, hpCh ⟨1, by decide⟩]
    dsimp only
    rw [(hget2 n1 n0 _).1, (hget2 n1 n0 _).2]
    dsimp only at hTermVer ⊢
    rw [hTermVer, ← htermRow.2.2.2]
    have hpMid : ∀ j (hj : j < 3 * R_MID),
        p.chains ⟨2 + j, by unfold R_MID at hj; unfold CHAIN_SLOTS; omega⟩ =
          (evalWithAnswerFn h (ftsMidRowsGo gd R_MID termRow1 [])).2.getD j 0 := fun j hj => by
      have hj' : j < 48 := by unfold R_MID at hj; exact hj
      have := hpCh ⟨2 + j, by omega⟩
      simpa [Nat.add_comm 2 j, List.getD_cons_succ] using this
    have hstart : (gd.path53.toNat / 4) % W_FULL =
        (gd.path53.toNat / 2 ^ (2 + 3 * (R_MID - R_MID))) % W_FULL := by simp
    have harg : ∀ xs : List Node, xs.getD ((gd.path53.toNat / 4) % W_FULL) 0 =
        xs.getD ((gd.path53.toNat / 2 ^ (2 + 3 * (R_MID - R_MID))) % W_FULL) 0 :=
      fun xs => congrArg (fun idx => xs.getD idx 0) hstart
    rw [harg, hmid.2.2.2.2 p hpMid]
    rw [hpMk ⟨0, by decide⟩, hpMk ⟨1, by decide⟩, hpMk ⟨2, by decide⟩]
    have hu0' : gd.path53.toNat / 2 ^ 50 < 8 := hu0
    have hup := ftsUpperSignM_verify h gd.pos.val (gd.path53.toNat / 2 ^ 50) hu0' top8
    dsimp only at hup
    exact hup

/-- HT WOTS leaf sign-verify correctness & node range bounds! -/
private theorem htBuildLeafM_spec (h : Hash) (skSeed : BitVec 128) (l tree leaf : Nat)
    (hl : l < D_LAYERS) (d : WotsDigits l) (hd : ValidWots l d) (skipTop : Bool) :
    let res := evalWithAnswerFn h (htBuildLeafM skSeed l tree leaf (some d) skipTop)
    res.2.length = htL l ∧
    InStep1 (res.2.getD (wotsStep1Idx l d) 0) ∧
    (∀ ci < htL l, ci ≠ wotsStep1Idx l d → InChain (res.2.getD ci 0)) ∧
    evalWithAnswerFn h (verifyLeafM l tree leaf d (res.2.getD (wotsStep1Idx l d) 0)
      (removeAt (wotsStep1Idx l d) res.2)) =
      (evalWithAnswerFn h (htBuildLeafM skSeed l tree leaf none false)).1 := by
  -- Both `skipTop = false` and `skipTop = true` save the exact same `mid` list!
  have hgo : ∀ rem ci cached eps1 eps2 sv, ci + rem = htL l →
      let r1 := evalWithAnswerFn h (wotsLeafChainsGo skSeed l tree leaf (some d) skipTop rem ci cached eps1 sv)
      let r2 := evalWithAnswerFn h (wotsLeafChainsGo skSeed l tree leaf none false rem ci cached eps2 [])
      r1.2.length = sv.length + rem ∧
      (∀ k < rem,
        let mid := r1.2.getD (sv.length + k) 0
        InStep1 mid ∧
        (∀ hlt : ci + k < htL l, (d ⟨ci + k, hlt⟩).val ≠ htBase l (ci + k) - 2 → InChain mid) ∧
        evalWithAnswerFn h (wotsChainM l tree leaf (ci + k)
          ((htBase l (ci + k) - 1) - (if hlt : ci + k < htL l then (d ⟨ci + k, hlt⟩).val else 0))
          (if hlt : ci + k < htL l then (d ⟨ci + k, hlt⟩).val else 0) mid) =
        r2.1.getD (eps2.length + k) 0) ∧
      r2.1.length = eps2.length + rem := by
    intro rem
    induction rem with
    | zero =>
      intro ci cached eps1 eps2 sv _
      simp [wotsLeafChainsGo]
    | succ rem ih =>
      intro ci cached eps1 eps2 sv hsum
      have hci : ci < htL l := by omega
      have hv : (d ⟨ci, hci⟩).val ≤ htBase l ci - 1 := Nat.le_pred_of_lt (d ⟨ci, hci⟩).isLt
      have hbase2 := htBase_ge_two l ci
      let sdOf (c : BitVec 128) : Node × BitVec 128 :=
        if ci % 2 = 0 then
          let ans := h (wireWotsPrf l tree leaf (ci / 2) skSeed)
          (seedNode (ans.extractLsb' 0 128), ans.extractLsb' 128 128)
        else (seedNode c, c)
      set sd := (sdOf cached).1
      set cached' := (sdOf cached).2
      set pre := (htBase l ci - 1) - (d ⟨ci, hci⟩).val
      set mid0 := evalWithAnswerFn h (wotsChainM l tree leaf ci 0 pre sd)
      set top0 := evalWithAnswerFn h (wotsChainM l tree leaf ci 0 (htBase l ci - 1) sd)
      have hmid_top : evalWithAnswerFn h (wotsChainM l tree leaf ci pre (d ⟨ci, hci⟩).val mid0) = top0 := by
        have hadd := congrArg (evalWithAnswerFn h) (wotsChainM_add l tree leaf ci pre (d ⟨ci, hci⟩).val 0 sd)
        simp only [Nat.zero_add, evalWithAnswerFn_bind] at hadd
        have hsum_pre : pre + (d ⟨ci, hci⟩).val = htBase l ci - 1 := by dsimp only [pre]; omega
        rwa [hsum_pre] at hadd
      have hih := ih (ci + 1) cached' (if skipTop then eps1 else top0 :: eps1) (top0 :: eps2) (mid0 :: sv) (by omega)
      have hstep1 : evalWithAnswerFn h (wotsLeafChainsGo skSeed l tree leaf (some d) skipTop (rem + 1) ci cached eps1 sv) =
          evalWithAnswerFn h (wotsLeafChainsGo skSeed l tree leaf (some d) skipTop rem (ci + 1) cached'
            (if skipTop then eps1 else top0 :: eps1) (mid0 :: sv)) := by
        conv_lhs => rw [wotsLeafChainsGo]
        by_cases hev : ci % 2 = 0
        · have hsd : sd = seedNode ((h (wireWotsPrf l tree leaf (ci / 2) skSeed)).extractLsb' 0 128) := by
            simp [sd, sdOf, hev]
          have hc' : cached' = (h (wireWotsPrf l tree leaf (ci / 2) skSeed)).extractLsb' 128 128 := by
            simp [cached', sdOf, hev]
          cases hsk : skipTop
          · simp only [hev, hsk, hci, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true,
              evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, ← hsd, ← hc']
            change evalWithAnswerFn h (wotsLeafChainsGo skSeed l tree leaf (some d) false rem (ci + 1) cached'
              (evalWithAnswerFn h (wotsChainM l tree leaf ci pre (d ⟨ci, hci⟩).val mid0) :: eps1) (mid0 :: sv)) = _
            rw [hmid_top]
          · simp only [hev, hsk, hci, ↓reduceIte, ↓reduceDIte,
              evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, ← hsd, ← hc']
            rfl
        · have hsd : sd = seedNode cached := by simp [sd, sdOf, hev]
          have hc' : cached' = cached := by simp [cached', sdOf, hev]
          cases hsk : skipTop
          · simp only [hev, hsk, hci, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true,
              evalWithAnswerFn_bind, evalWithAnswerFn_pure, ← hsd]
            simp only [← hc']
            change evalWithAnswerFn h (wotsLeafChainsGo skSeed l tree leaf (some d) false rem (ci + 1) cached'
              (evalWithAnswerFn h (wotsChainM l tree leaf ci pre (d ⟨ci, hci⟩).val mid0) :: eps1) (mid0 :: sv)) = _
            rw [hmid_top]
          · simp only [hev, hsk, hci, ↓reduceIte, ↓reduceDIte,
              evalWithAnswerFn_bind, evalWithAnswerFn_pure, ← hsd]
            simp only [← hc']
            rfl
      have hstep2 : evalWithAnswerFn h (wotsLeafChainsGo skSeed l tree leaf none false (rem + 1) ci cached eps2 []) =
          evalWithAnswerFn h (wotsLeafChainsGo skSeed l tree leaf none false rem (ci + 1) cached' (top0 :: eps2) []) := by
        conv_lhs => unfold wotsLeafChainsGo
        by_cases hev : ci % 2 = 0 <;>
          simp [sd, cached', sdOf, hev, top0, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
      rw [hstep1, hstep2]
      have happ_sv : ∀ r c1 ca e1 s1, ∃ t, (evalWithAnswerFn h (wotsLeafChainsGo skSeed l tree leaf (some d) skipTop r c1 ca e1 s1)).2 = s1.reverse ++ t := by
        intro r; induction r with
        | zero => intro _ _ _ s1; exact ⟨[], by simp [wotsLeafChainsGo]⟩
        | succ r ihr =>
          intro c1 ca e1 s1
          rw [wotsLeafChainsGo]
          have hstep : ∀ s' c' e', ∃ t, (evalWithAnswerFn h (wotsLeafChainsGo skSeed l tree leaf (some d) skipTop r (c1 + 1) c' e' (s' :: s1))).2 = s1.reverse ++ t := by
            intro s' c' e'; obtain ⟨t, ht⟩ := ihr (c1 + 1) c' e' (s' :: s1)
            exact ⟨s' :: t, by simpa [List.reverse_cons, List.append_assoc] using ht⟩
          by_cases hev : c1 % 2 = 0 <;> (
            simp only [hev, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
            by_cases hsk : skipTop = true
            · simp only [hsk, ↓reduceIte]; simpa only [hsk] using hstep _ _ _
            · simp only [hsk, Bool.false_eq_true, ↓reduceIte, evalWithAnswerFn_bind]
              have hskf : skipTop = false := Bool.eq_false_iff.mpr hsk
              simpa only [hskf] using hstep _ _ _)
      have happ_ep : ∀ r c1 ca e2, ∃ t, (evalWithAnswerFn h (wotsLeafChainsGo skSeed l tree leaf none false r c1 ca e2 [])).1 = e2.reverse ++ t := by
        intro r; induction r with
        | zero => intro _ _ e2; exact ⟨[], by simp [wotsLeafChainsGo]⟩
        | succ r ihr =>
          intro c1 ca e2
          rw [wotsLeafChainsGo]
          have hstep : ∀ t0 c', ∃ t, (evalWithAnswerFn h (wotsLeafChainsGo skSeed l tree leaf none false r (c1 + 1) c' (t0 :: e2) [])).1 = e2.reverse ++ t := by
            intro t0 c'; obtain ⟨t, ht⟩ := ihr (c1 + 1) c' (t0 :: e2)
            exact ⟨t0 :: t, by simpa [List.reverse_cons, List.append_assoc] using ht⟩
          by_cases hev : c1 % 2 = 0 <;> (
            simp only [hev, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
            exact hstep _ _)
      refine ⟨by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hih.1, fun k hk => ?_,
        by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hih.2.2⟩
      cases k with
      | zero =>
        obtain ⟨t1, ht1⟩ := happ_sv rem (ci + 1) cached' (if skipTop then eps1 else top0 :: eps1) (mid0 :: sv)
        obtain ⟨t2, ht2⟩ := happ_ep rem (ci + 1) cached' (top0 :: eps2)
        have hmid_eq : (evalWithAnswerFn h (wotsLeafChainsGo skSeed l tree leaf (some d) skipTop rem (ci + 1) cached'
            (if skipTop then eps1 else top0 :: eps1) (mid0 :: sv))).2.getD (sv.length + 0) 0 = mid0 := by
          rw [ht1, List.reverse_cons, List.append_assoc, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by simp), List.length_reverse]
          simp
        have htop_eq : (evalWithAnswerFn h (wotsLeafChainsGo skSeed l tree leaf none false rem (ci + 1) cached'
            (top0 :: eps2) [])).1.getD (eps2.length + 0) 0 = top0 := by
          rw [ht2, List.reverse_cons, List.append_assoc, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by simp), List.length_reverse]
          simp
        rw [hmid_eq, htop_eq]
        have hsd_ch : InChain sd := by
          dsimp only [sd, sdOf]; split_ifs <;> exact inChain_seedNode _
        refine ⟨inStep1_wotsChainM h l tree leaf ci 0 pre sd (inStep1_of_inChain hsd_ch), fun _ hne => ?_, ?_⟩
        · exact inChain_wotsChainM_ne_one h l tree leaf ci pre sd hsd_ch (by
            dsimp only [pre]; simp only [Nat.add_zero] at hne; omega)
        · simp only [Nat.add_zero, hci, ↓reduceDIte]; exact hmid_top
      | succ k' =>
        have h1 := hih.2.1 k' (by omega)
        have heq1 : sv.length + (k' + 1) = (mid0 :: sv).length + k' := by simp; omega
        have heq2 : eps2.length + (k' + 1) = (top0 :: eps2).length + k' := by simp; omega
        have heq3 : ci + (k' + 1) = ci + 1 + k' := by omega
        rw [heq1, heq2, heq3]
        exact h1
  have h0 := hgo (htL l) 0 0 [] [] [] (Nat.zero_add _)
  have hlen : (evalWithAnswerFn h (htBuildLeafM skSeed l tree leaf (some d) skipTop)).2.length = htL l := by
    unfold htBuildLeafM
    cases skipTop <;> simpa [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure] using h0.1
  have hsv_eq : (evalWithAnswerFn h (htBuildLeafM skSeed l tree leaf (some d) skipTop)).2 =
      (evalWithAnswerFn h (wotsLeafChainsGo skSeed l tree leaf (some d) skipTop (htL l) 0 0 [] [])).2 := by
    unfold htBuildLeafM
    cases skipTop <;> simp [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
  have hi1_lt : wotsStep1Idx l d < htL l := wotsStep1Idx_lt hl d
  -- If `ci ≠ wotsStep1Idx l d`, then `d[ci] ≠ htBase l ci - 2` (by `hd.2 : wotsStep1Count l d ≤ 1`)!
  have hne_s1 : ∀ ci (hci : ci < htL l), ci ≠ wotsStep1Idx l d → (d ⟨ci, hci⟩).val ≠ htBase l ci - 2 := by
    intro ci hci hne heq
    have hcnt := hd.2
    -- Prove that `wotsStep1Idx l d` equals `ci` whenever `d[ci] = b - 2` and count ≤ 1!
    have hfold : ∀ (n : Nat) (acc : Nat), n ≤ htL l →
        (∀ j, (hj : j < htL l) → j < n → (d ⟨j, hj⟩).val = htBase l j - 2 → j = ci) →
        (ci < n → (List.range n).foldl
          (fun a x => if h : x < htL l then if (d ⟨x, h⟩).val = htBase l x - 2 then x else a else a) acc = ci) := by
      intro n
      induction n with
      | zero => intro _ _ _ h; omega
      | succ n ihn =>
        intro acc hn hall hlt
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hn' : n < htL l := by omega
        by_cases hcn : ci = n
        · subst hcn; simp [hn', heq]
        · have hne_n : (d ⟨n, hn'⟩).val ≠ htBase l n - 2 := fun h' => hcn (hall n hn' (by omega) h').symm
          simp only [hn', ↓reduceDIte, hne_n, ↓reduceIte]
          exact ihn acc (by omega) (fun j hj hjn => hall j hj (by omega)) (by omega)
    have hall : ∀ j (hj : j < htL l), j < htL l → (d ⟨j, hj⟩).val = htBase l j - 2 → j = ci := by
      intro j hj _ hjeq
      by_contra hji
      have h2 : 2 ≤ (Finset.univ.filter fun x : Fin (htL l) => (d x).val = htBase l x.val - 2).card := by
        have hsub : ({⟨j, hj⟩, ⟨ci, hci⟩} : Finset (Fin (htL l))) ⊆
            Finset.univ.filter fun x : Fin (htL l) => (d x).val = htBase l x.val - 2 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hx with rfl | rfl <;> assumption
        have hcard : ({⟨j, hj⟩, ⟨ci, hci⟩} : Finset (Fin (htL l))).card = 2 :=
          Finset.card_pair (fun h' => hji (congrArg Fin.val h'))
        have hle := Finset.card_le_card hsub
        rw [hcard] at hle; exact hle
      unfold wotsStep1Count at hcnt; omega
    exact hne (hfold (htL l) 0 le_rfl hall hci).symm
  have hd_eq : ∀ (a b : Nat) (ha : a < htL l) (hb : b < htL l), a = b → (d ⟨a, ha⟩).val = (d ⟨b, hb⟩).val := by
    rintro a _ ha _ rfl; rfl
  refine ⟨hlen, ?_, ?_, ?_⟩
  · rw [hsv_eq]; simpa using (h0.2.1 (wotsStep1Idx l d) hi1_lt).1
  · intro ci hci hne
    rw [hsv_eq]
    have h0i := (h0.2.1 ci hci).2.1 (by simpa using hci)
    rw [hd_eq (0 + ci) ci (by simpa using hci) hci (Nat.zero_add ci), Nat.zero_add] at h0i
    simpa [Nat.zero_add] using h0i (hne_s1 ci hci hne)
  · -- `verifyLeafM` reconstructs the exact endpoint list of `htBuildLeafM ... none false`!
    set sv := (evalWithAnswerFn h (htBuildLeafM skSeed l tree leaf (some d) skipTop)).2
    set epsFull := (evalWithAnswerFn h (wotsLeafChainsGo skSeed l tree leaf none false (htL l) 0 0 [] [])).1
    have hveps : ∀ rem ci acc, ci + rem = htL l →
        (∀ j < acc.length, acc.reverse.getD j 0 = epsFull.getD j 0) →
        acc.length = ci →
        evalWithAnswerFn h (verifyWotsChainsGo l tree leaf d (sv.getD (wotsStep1Idx l d) 0)
          (removeAt (wotsStep1Idx l d) sv) (wotsStep1Idx l d) rem ci acc) = epsFull := by
      intro rem
      induction rem with
      | zero =>
        intro ci acc hsum hacc hal
        simp only [verifyWotsChainsGo, evalWithAnswerFn_pure]
        apply List.ext_getElem (by rw [List.length_reverse, hal, show epsFull.length = htL l by simpa [epsFull] using h0.2.2]; omega)
        intro j h1 h2
        have hj := hacc j (by simpa using h1)
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using hj
      | succ rem ihr =>
        intro ci acc hsum hacc hal
        have hci : ci < htL l := by omega
        unfold verifyWotsChainsGo
        simp only [evalWithAnswerFn_bind]
        rw [slotChainNode_of_list sv (wotsStep1Idx l d) ci (by omega)]
        have htop_ci : evalWithAnswerFn h (wotsChainM l tree leaf ci
            ((htBase l ci - 1) - (if h : ci < htL l then (d ⟨ci, h⟩).val else 0))
            (if h : ci < htL l then (d ⟨ci, h⟩).val else 0) (sv.getD ci 0)) = epsFull.getD ci 0 := by
          have h0c := (h0.2.1 ci hci).2.2
          simp only [List.length_nil, Nat.zero_add, hci, ↓reduceDIte] at h0c ⊢
          rw [hd_eq (0 + ci) ci (by simpa using hci) hci (Nat.zero_add ci)] at h0c
          rw [hsv_eq]; exact h0c
        rw [htop_ci]
        apply ihr (ci + 1) _ (by omega)
        · intro j hj
          simp only [List.length_cons, List.reverse_cons] at hj ⊢
          by_cases hlt : j < acc.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hlt])]
            exact hacc j hlt
          · have heq : j = ci := by omega
            subst heq
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hal]), List.length_reverse, hal]
            simp
        · simp [hal]
    unfold verifyLeafM htBuildLeafM
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, evalWithAnswerFn_bind,
      evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
    rw [hveps (htL l) 0 [] (Nat.zero_add _) (by simp) rfl]

/-- Climbing the auth path of `htSubtreeM` from the target leaf reproduces its root (and raw top answer)! -/
private theorem htSubtreeM_auth_spec (h : Hash) (skSeed : BitVec 128) (l tree leaf : Nat)
    (hl : l < D_LAYERS) (d : WotsDigits l) (hd : ValidWots l d) (p : ParsedSig) :
    ∀ k base, base * 2 ^ k ≤ leaf → leaf < (base + 1) * 2 ^ k →
      (l = 3 → leaf < htN 3) →
      let res := evalWithAnswerFn h (htSubtreeM skSeed l tree (some leaf) (some d) k base)
      res.2.2.1.length = k ∧
      (∀ x ∈ res.2.2.1, InMerkle x) ∧
      res.2.2.2 = (evalWithAnswerFn h (htBuildLeafM skSeed l tree leaf (some d) false)).2 := by
  intro k
  induction k with
  | zero =>
    intro base hlo hhi hlt3
    have hbe : base = leaf := by omega
    subst base
    unfold htSubtreeM
    have hnpad : ¬ (l = 3 ∧ leaf ≥ htN 3) := by intro ⟨h1, h2⟩; have := hlt3 h1; omega
    simp [hnpad, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  | succ k ih =>
    intro base hlo hhi hlt3
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
    have hsub_mk : ∀ tL tD k' b', InMerkle (evalWithAnswerFn h (htSubtreeM skSeed l tree tL tD k' b')).1 := by
      intro tL tD k' b'
      cases k' with
      | zero =>
        unfold htSubtreeM
        split_ifs
        · simp [padLeafM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, inMerkle_merkleNodeOf]
        · simp [htBuildLeafM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, inMerkle_merkleNodeOf]
      | succ k'' =>
        unfold htSubtreeM
        simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
        cases tL with | none => exact inMerkle_merkleNodeOf _ | some _ => dsimp only; split_ifs <;> exact inMerkle_merkleNodeOf _
    unfold htSubtreeM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    by_cases hL : leaf / 2 ^ k = 2 * base
    · have hloL : (2 * base) * 2 ^ k ≤ leaf := by rw [← hL]; exact Nat.div_mul_le_self _ _
      have hhiL : leaf < (2 * base + 1) * 2 ^ k := by
        have := Nat.lt_div_mul_add (a := leaf) (b := 2 ^ k) (by positivity)
        rw [hL] at this; linarith
      have ihL := ih (2 * base) hloL hhiL hlt3
      simp only [hL, ↓reduceIte, evalWithAnswerFn_pure]
      refine ⟨by simp [ihL.1], fun x hx => ?_, ihL.2.2⟩
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact ihL.2.1 x hx
      · exact hsub_mk _ _ _ _
    · have hR : leaf / 2 ^ k = 2 * base + 1 := by
        have h1 : 2 * base ≤ leaf / 2 ^ k := (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [hp] at hlo; linarith)
        have h2 : leaf / 2 ^ k < 2 * base + 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [hp] at hhi; linarith)
        omega
      have hloR : (2 * base + 1) * 2 ^ k ≤ leaf := by rw [← hR]; exact Nat.div_mul_le_self _ _
      have hhiR : leaf < (2 * base + 1 + 1) * 2 ^ k := by
        have := Nat.lt_div_mul_add (a := leaf) (b := 2 ^ k) (by positivity)
        rw [hR] at this; linarith
      have ihR := ih (2 * base + 1) hloR hhiR hlt3
      simp only [hL, ↓reduceIte]
      simp only [hR, ↓reduceIte, evalWithAnswerFn_pure]
      refine ⟨by simp [ihR.1], fun x hx => ?_, ihR.2.2⟩
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact ihR.2.1 x hx
      · exact hsub_mk _ _ _ _

/-- Climbing a sibling-auth list `(auth : List Node)` reproduces `htSubtreeM`'s root and top raw answer! -/
private theorem climb_htSubtreeM (h : Hash) (skSeed : BitVec 128) (l tree leaf : Nat)
    (hl : l < D_LAYERS) (d : WotsDigits l) (hd : ValidWots l d) (p : ParsedSig) :
    ∀ k base (rem : Nat), base * 2 ^ k ≤ leaf → leaf < (base + 1) * 2 ^ k →
      (l = 3 → leaf < htN 3) →
      (∀ j < k, (if hlt : htMerkleBase l + j < MERKLE_SLOTS then p.merkle ⟨htMerkleBase l + j, hlt⟩ else 0) =
        (evalWithAnswerFn h (htSubtreeM skSeed l tree (some leaf) (some d) k base)).2.2.1.getD j 0) →
      ∀ (cur : Node), cur = (evalWithAnswerFn h (htBuildLeafM skSeed l tree leaf none false)).1 →
      (k = 0 → rem = 0 → True) ∧
      (∀ rem', rem' > 0 →
        evalWithAnswerFn h (verifyAuthGo l tree p (k + rem') 0 leaf cur) =
        evalWithAnswerFn h (verifyAuthGo l tree p rem' k (leaf / 2 ^ k)
          (evalWithAnswerFn h (htSubtreeM skSeed l tree (some leaf) (some d) k base)).1)) ∧
      (l = 3 → k > 0 → evalWithAnswerFn h (verifyAuthGo 3 tree p k 0 leaf cur) =
        Sum.inr (evalWithAnswerFn h (htSubtreeM skSeed l tree (some leaf) (some d) k base)).2.1) := by
  intro k
  induction k with
  | zero =>
    intro base _ hlo hhi hlt3 _ cur hcur
    have hbe : base = leaf := by omega
    subst base
    have hnpad : ¬ (l = 3 ∧ leaf ≥ htN 3) := by intro ⟨h1, h2⟩; have := hlt3 h1; omega
    have hr1 : (evalWithAnswerFn h (htSubtreeM skSeed l tree (some leaf) (some d) 0 leaf)).1 = cur := by
      rw [hcur]; unfold htSubtreeM; simp only [hnpad, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      exact evalWithAnswerFn_htBuildLeafM_fst h skSeed l tree leaf (some d)
    refine ⟨fun _ _ => trivial, fun rem' _ => by simp [hr1], fun _ h0 => by omega⟩
  | succ k ih =>
    intro base _ hlo hhi hlt3 hmk cur hcur
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
    have hdiv_step : leaf / 2 ^ k / 2 = base := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
      have h1 : base ≤ leaf / 2 ^ (k + 1) := (Nat.le_div_iff_mul_le (by positivity)).mpr hlo
      have h2 : leaf / 2 ^ (k + 1) < base + 1 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hhi
      omega
    have hdiv_k1 : leaf / 2 ^ (k + 1) = base := by
      have h1 : base ≤ leaf / 2 ^ (k + 1) := (Nat.le_div_iff_mul_le (by positivity)).mpr hlo
      have h2 : leaf / 2 ^ (k + 1) < base + 1 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hhi
      omega
    by_cases hL : leaf / 2 ^ k = 2 * base
    · have hloL : (2 * base) * 2 ^ k ≤ leaf := by rw [← hL]; exact Nat.div_mul_le_self _ _
      have hhiL : leaf < (2 * base + 1) * 2 ^ k := by
        have := Nat.lt_div_mul_add (a := leaf) (b := 2 ^ k) (by positivity)
        rw [hL] at this; linarith
      have hauthL := htSubtreeM_auth_spec h skSeed l tree leaf hl d hd p k (2 * base) hloL hhiL hlt3
      have hmkL : ∀ j < k, (if hlt : htMerkleBase l + j < MERKLE_SLOTS then p.merkle ⟨htMerkleBase l + j, hlt⟩ else 0) =
          (evalWithAnswerFn h (htSubtreeM skSeed l tree (some leaf) (some d) k (2 * base))).2.2.1.getD j 0 := by
        intro j hj
        have := hmk j (by omega)
        unfold htSubtreeM at this
        simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, hL, ↓reduceIte] at this
        rw [this, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hauthL.1]; exact hj)]
        rfl
      have hsibk : (if hlt : htMerkleBase l + k < MERKLE_SLOTS then p.merkle ⟨htMerkleBase l + k, hlt⟩ else 0) =
          (evalWithAnswerFn h (htSubtreeM skSeed l tree (some leaf) (some d) k (2 * base + 1))).1 := by
        have := hmk k (by omega)
        unfold htSubtreeM at this
        simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, hL, ↓reduceIte] at this
        rw [this, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hauthL.1]), hauthL.1]
        simp
      have hihL := ih (2 * base) 0 hloL hhiL hlt3 hmkL cur hcur
      have hev : (leaf / 2 ^ k) % 2 = 0 := by rw [hL]; omega
      refine ⟨fun h0 _ => by omega, fun rem' hrem' => ?_, fun hl3 _ => ?_⟩
      · rw [show k + 1 + rem' = k + (rem' + 1) by omega, hihL.2.1 (rem' + 1) (by omega)]
        conv_lhs => rw [verifyAuthGo]
        simp only [show ¬ (l < 3 ∧ rem' = 0) by omega, show ¬ (l = 3 ∧ rem' = 0) by omega,
          ↓reduceIte, hsibk, hev, hdiv_step, hdiv_k1, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
        congr 2; rw [htSubtreeM]; simp [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, hL]
      · subst hl3
        rw [hihL.2.1 1 (by omega)]
        conv_lhs => rw [verifyAuthGo]
        simp only [show ¬ (3 < 3 ∧ 0 = 0) by decide, show (3 = 3 ∧ 0 = 0) by decide, ↓reduceIte, hsibk, hev, hdiv_step,
          evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
        congr 1; rw [htSubtreeM]; simp [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, hL]
    · have hR : leaf / 2 ^ k = 2 * base + 1 := by
        have h1 : 2 * base ≤ leaf / 2 ^ k := (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [hp] at hlo; linarith)
        have h2 : leaf / 2 ^ k < 2 * base + 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [hp] at hhi; linarith)
        omega
      have hloR : (2 * base + 1) * 2 ^ k ≤ leaf := by rw [← hR]; exact Nat.div_mul_le_self _ _
      have hhiR : leaf < (2 * base + 1 + 1) * 2 ^ k := by
        have := Nat.lt_div_mul_add (a := leaf) (b := 2 ^ k) (by positivity)
        rw [hR] at this; linarith
      have hauthR := htSubtreeM_auth_spec h skSeed l tree leaf hl d hd p k (2 * base + 1) hloR hhiR hlt3
      have hmkR : ∀ j < k, (if hlt : htMerkleBase l + j < MERKLE_SLOTS then p.merkle ⟨htMerkleBase l + j, hlt⟩ else 0) =
          (evalWithAnswerFn h (htSubtreeM skSeed l tree (some leaf) (some d) k (2 * base + 1))).2.2.1.getD j 0 := by
        intro j hj
        have := hmk j (by omega)
        rw [htSubtreeM] at this
        simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, hL, ↓reduceIte] at this
        simp only [hR, ↓reduceIte, evalWithAnswerFn_pure] at this
        rw [this, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hauthR.1]; exact hj)]
        rfl
      have hsibk : (if hlt : htMerkleBase l + k < MERKLE_SLOTS then p.merkle ⟨htMerkleBase l + k, hlt⟩ else 0) =
          (evalWithAnswerFn h (htSubtreeM skSeed l tree (some leaf) (some d) k (2 * base))).1 := by
        have := hmk k (by omega)
        rw [htSubtreeM] at this
        simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, hL, ↓reduceIte] at this
        simp only [hR, ↓reduceIte, evalWithAnswerFn_pure] at this
        rw [this, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hauthR.1]), hauthR.1]
        simp
      have hihR := ih (2 * base + 1) 0 hloR hhiR hlt3 hmkR cur hcur
      have hodd : ¬ (leaf / 2 ^ k) % 2 = 0 := by rw [hR]; omega
      refine ⟨fun h0 _ => by omega, fun rem' hrem' => ?_, fun hl3 _ => ?_⟩
      · rw [show k + 1 + rem' = k + (rem' + 1) by omega, hihR.2.1 (rem' + 1) (by omega)]
        conv_lhs => rw [verifyAuthGo]
        simp only [show ¬ (l < 3 ∧ rem' = 0) by omega, show ¬ (l = 3 ∧ rem' = 0) by omega,
          ↓reduceIte, hsibk, hodd, hdiv_step, hdiv_k1, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
        congr 2; rw [htSubtreeM]
        simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, hL, ↓reduceIte]
        simp [hR, evalWithAnswerFn_pure]
      · subst hl3
        rw [hihR.2.1 1 (by omega)]
        conv_lhs => rw [verifyAuthGo]
        simp only [show ¬ (3 < 3 ∧ 0 = 0) by decide, show (3 = 3 ∧ 0 = 0) by decide, ↓reduceIte, hsibk, hodd, hdiv_step,
          evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
        congr 1; rw [htSubtreeM]
        simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, hL, ↓reduceIte]
        simp [hR, evalWithAnswerFn_pure]

/-- `htTreeSkipM` returns the exact same `(auth, saved)` as `htSubtreeM ... (some leaf) (some d)`! -/
private theorem htTreeSkipM_eq_htSubtreeM (h : Hash) (skSeed : BitVec 128) (leaf : Nat)
    (hleaf : leaf < htN 3) (d : WotsDigits 3) :
    ∀ k base, base * 2 ^ k ≤ leaf → leaf < (base + 1) * 2 ^ k →
      evalWithAnswerFn h (htTreeSkipM skSeed 3 0 leaf d k base) =
        let res := evalWithAnswerFn h (htSubtreeM skSeed 3 0 (some leaf) (some d) k base)
        (res.2.2.1, res.2.2.2) := by
  have hleaf_sv : (evalWithAnswerFn h (htBuildLeafM skSeed 3 0 leaf (some d) true)).2 =
      (evalWithAnswerFn h (htBuildLeafM skSeed 3 0 leaf (some d) false)).2 := by
    have hgo : ∀ rem ci cached eps1 eps2 sv,
        (evalWithAnswerFn h (wotsLeafChainsGo skSeed 3 0 leaf (some d) true rem ci cached eps1 sv)).2 =
        (evalWithAnswerFn h (wotsLeafChainsGo skSeed 3 0 leaf (some d) false rem ci cached eps2 sv)).2 := by
      intro rem
      induction rem with
      | zero => intro _ _ _ _ _; simp [wotsLeafChainsGo]
      | succ rem ih =>
        intro ci cached eps1 eps2 sv
        unfold wotsLeafChainsGo
        by_cases hev : ci % 2 = 0 <;>
          simp only [hev, Bool.false_eq_true, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure] <;>
          exact ih (ci + 1) _ _ _ _
    unfold htBuildLeafM
    simp only [Option.isSome_some, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
    exact hgo (htL 3) 0 0 [] [] []
  intro k
  induction k with
  | zero =>
    intro base hlo hhi
    have hbe : base = leaf := by omega
    subst base
    have hnpad : ¬ htN 3 ≤ leaf := by omega
    rw [htTreeSkipM, htSubtreeM]
    simp [hnpad, evalWithAnswerFn_bind, evalWithAnswerFn_pure, hleaf_sv]
  | succ k ih =>
    intro base hlo hhi
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
    rw [htTreeSkipM, htSubtreeM]
    by_cases hL : leaf / 2 ^ k = 2 * base
    · have hloL : (2 * base) * 2 ^ k ≤ leaf := by rw [← hL]; exact Nat.div_mul_le_self _ _
      have hhiL : leaf < (2 * base + 1) * 2 ^ k := by
        have := Nat.lt_div_mul_add (a := leaf) (b := 2 ^ k) (by positivity)
        rw [hL] at this; linarith
      have hih := ih (2 * base) hloL hhiL
      simp only [hL, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
      rw [hih, evalWithAnswerFn_htSubtreeM_fst h skSeed 3 0 (some leaf) (some d) k (2 * base + 1)]
    · have hR : leaf / 2 ^ k = 2 * base + 1 := by
        have h1 : 2 * base ≤ leaf / 2 ^ k := (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [hp] at hlo; linarith)
        have h2 : leaf / 2 ^ k < 2 * base + 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [hp] at hhi; linarith)
        omega
      have hloR : (2 * base + 1) * 2 ^ k ≤ leaf := by rw [← hR]; exact Nat.div_mul_le_self _ _
      have hhiR : leaf < (2 * base + 1 + 1) * 2 ^ k := by
        have := Nat.lt_div_mul_add (a := leaf) (b := 2 ^ k) (by positivity)
        rw [hR] at this; linarith
      have hih := ih (2 * base + 1) hloR hhiR
      simp only [hL, ↓reduceIte]
      simp only [hR, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
      rw [hih, evalWithAnswerFn_htSubtreeM_fst h skSeed 3 0 (some leaf) (some d) k (2 * base)]

/-- Helper: `searchLoop` returning `some (ctr, d)` means `ctr < fuel` and `decode (h (inputs ctr)) = some d`. -/
theorem evalWithAnswerFn_searchLoop_some {β : Type} (h : Hash) (inputs : Nat → Query)
    (decode : BitVec 256 → Option β) :
    ∀ fuel start ctr v,
      evalWithAnswerFn h (searchLoop inputs decode fuel start) = some (ctr, v) →
      start ≤ ctr ∧ ctr < start + fuel ∧ decode (h (inputs ctr)) = some v := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h1; cases h1
  | succ fuel ih =>
    intro start ctr v h1
    unfold searchLoop at h1
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at h1
    cases hd : decode (h (inputs start)) with
    | some v0 =>
      rw [hd] at h1; simp only [evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      exact ⟨le_rfl, by omega, hd⟩
    | none =>
      rw [hd] at h1
      obtain ⟨hge, hlt, heq⟩ := ih (start + 1) ctr v h1
      exact ⟨by omega, by omega, heq⟩

/-- Helper: `signTryLoopPlain` returning `some res` yields the accepted trial `j` and `gd`. -/
theorem evalWithAnswerFn_signTryLoopPlain_some (h : Hash) (skSeed : BitVec 128) (r0 : RVal) (msg : Message) :
    ∀ fuel i res,
      evalWithAnswerFn h (signTryLoopPlain skSeed r0 msg fuel i) = some res →
      ∃ j gd, i ≤ j ∧ j < i + fuel ∧ res.1 = rAt r0 j ∧
        decodeHMsg (h (wireHMsg (rAt r0 j) msg)) = some gd ∧
        let ftsRes := evalWithAnswerFn h (ftsSignM skSeed gd)
        res.2.1 = ftsRes.2.1 ∧ res.2.2.1 = ftsRes.2.2.1 ∧ res.2.2.2.1 = ftsRes.2.2.2 ∧
        evalWithAnswerFn h (signHtLoopE skSeed D_LAYERS gd.pos.val ftsRes.1 [] [] [] []) = Sum.inr res.2.2.2.2 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h1; cases h1
  | succ fuel ih =>
    intro i res h1
    unfold signTryLoopPlain at h1
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at h1
    cases hdec : decodeHMsg (h (wireHMsg (rAt r0 i) msg)) with
    | none =>
      rw [hdec] at h1
      obtain ⟨j, gd, hge, hlt, hr⟩ := ih (i + 1) res h1
      exact ⟨j, gd, by omega, by omega, hr⟩
    | some gd =>
      rw [hdec] at h1; dsimp only at h1
      simp only [evalWithAnswerFn_bind] at h1
      cases hht : evalWithAnswerFn h (signHtLoopE skSeed D_LAYERS gd.pos.val
          (evalWithAnswerFn h (ftsSignM skSeed gd)).1 [] [] [] []) with
      | inl _ =>
        rw [hht] at h1
        obtain ⟨j, gd', hge, hlt, hr⟩ := ih (i + 1) res h1
        exact ⟨j, gd', by omega, by omega, hr⟩
      | inr htOut =>
        rw [hht] at h1
        simp only [evalWithAnswerFn_pure, Option.some.injEq] at h1
        subst h1
        exact ⟨i, gd, le_rfl, by omega, rfl, hdec, rfl, rfl, rfl, hht⟩

/-- `htSubtreeM` raw top answer for `L3` is independent of `(targetLeaf, targetD)` (matches `keygenIdeal`). -/
private theorem evalWithAnswerFn_htSubtreeM_rawRoot (h : Hash) (skSeed : BitVec 128) (l tree : Nat)
    (targetLeaf : Option Nat) (targetD : Option (WotsDigits l)) (k base : Nat) (hk : 1 ≤ k) :
    (evalWithAnswerFn h (htSubtreeM skSeed l tree targetLeaf targetD k base)).2.1 =
      (evalWithAnswerFn h (htSubtreeM skSeed l tree none none k base)).2.1 := by
  cases k with
  | zero => omega
  | succ k =>
    rw [htSubtreeM, htSubtreeM]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    cases targetLeaf with
    | none =>
      simp only [evalWithAnswerFn_pure]
      rw [evalWithAnswerFn_htSubtreeM_fst h skSeed l tree none targetD k (2 * base),
          evalWithAnswerFn_htSubtreeM_fst h skSeed l tree none targetD k (2 * base + 1)]
    | some tl =>
      dsimp only
      split_ifs <;> (
        simp only [evalWithAnswerFn_pure]
        rw [evalWithAnswerFn_htSubtreeM_fst h skSeed l tree (some tl) targetD k (2 * base),
            evalWithAnswerFn_htSubtreeM_fst h skSeed l tree (some tl) targetD k (2 * base + 1)])

private theorem signHtLoopE_step (h : Hash) (skSeed : BitVec 128) (rem1 rem l remPos tree leaf : Nat)
    (hrem : rem1 = rem + 1) (hl : D_LAYERS - (rem + 1) = l)
    (htr : remPos / 2 ^ htHeight l = tree) (hlf : remPos % 2 ^ htHeight l = leaf)
    (cur : Node × Node) (s1s oths auths : List Node) (ctrs : List Nat)
    (out : List Node × List Node × List Node × List Nat)
    (hht : evalWithAnswerFn h (signHtLoopE skSeed rem1 remPos cur s1s oths auths ctrs) = Sum.inr out) :
    ∃ ctrL d res,
      evalWithAnswerFn h (searchLoop (fun c => wireHWots l tree leaf c cur.1 cur.2) (decodeHWots l) (htMaxCtr l) 0) =
        some (ctrL, d) ∧
      res = evalWithAnswerFn h (htLayerSignM skSeed l tree leaf d) ∧
      evalWithAnswerFn h (signHtLoopE skSeed rem tree res.1 (s1s ++ [res.2.2.getD (wotsStep1Idx l d) 0])
        (oths ++ removeAt (wotsStep1Idx l d) res.2.2) (auths ++ res.2.1) (ctrL :: ctrs)) = Sum.inr out := by
  subst hrem hl htr hlf
  rw [signHtLoopE] at hht
  simp only [evalWithAnswerFn_bind] at hht
  cases hs : evalWithAnswerFn h (searchLoop (fun c => wireHWots (D_LAYERS - (rem + 1))
      (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1))) (remPos % 2 ^ htHeight (D_LAYERS - (rem + 1))) c cur.1 cur.2)
      (decodeHWots (D_LAYERS - (rem + 1))) (htMaxCtr (D_LAYERS - (rem + 1))) 0) with
  | none => rw [hs] at hht; simp only [evalWithAnswerFn_pure] at hht; cases hht
  | some p =>
    rcases p with ⟨ctrL, d⟩; rw [hs] at hht; dsimp only at hht
    rw [evalWithAnswerFn_bind] at hht
    exact ⟨ctrL, d, _, rfl, rfl, hht⟩

private theorem verifyHtLoop_step (h : Hash) (p : ParsedSig) (rem1 rem l remPos tree leaf ctr : Nat)
    (hrem : rem1 = rem + 1) (hl : D_LAYERS - (rem + 1) = l)
    (htr : remPos / 2 ^ htHeight l = tree) (hlf : remPos % 2 ^ htHeight l = leaf)
    (hl4 : l < D_LAYERS) (cur : Node × Node) (d : WotsDigits l)
    (hct : p.ctrsHt ⟨l, hl4⟩ = ctr)
    (hdw : decodeHWots l (h (wireHWots l tree leaf ctr cur.1 cur.2)) = some d) :
    evalWithAnswerFn h (verifyHtLoop p rem1 remPos cur) =
      let s1 := p.step1 ⟨l, by unfold D_LAYERS at hl4; unfold STEP1_SLOTS; omega⟩
      let leafNd := evalWithAnswerFn h (verifyLeafM l tree leaf d s1 (htOthersOf p l))
      match evalWithAnswerFn h (verifyAuthGo l tree p (htHeight l) 0 leaf leafNd) with
      | Sum.inl nextChild => evalWithAnswerFn h (verifyHtLoop p rem tree nextChild)
      | Sum.inr rawTop => some rawTop := by
  subst hrem hl htr hlf
  rw [verifyHtLoop]
  have hs1_lt : D_LAYERS - (rem + 1) < STEP1_SLOTS := by unfold D_LAYERS at hl4 ⊢; unfold STEP1_SLOTS; omega
  simp only [hl4, hs1_lt, ↓reduceDIte, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, hct, hdw]
  cases evalWithAnswerFn h (verifyAuthGo (D_LAYERS - (rem + 1)) (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1))) p
    (htHeight (D_LAYERS - (rem + 1))) 0 (remPos % 2 ^ htHeight (D_LAYERS - (rem + 1)))
    (evalWithAnswerFn h (verifyLeafM (D_LAYERS - (rem + 1)) (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1)))
      (remPos % 2 ^ htHeight (D_LAYERS - (rem + 1))) d (p.step1 ⟨D_LAYERS - (rem + 1), hs1_lt⟩)
      (htOthersOf p (D_LAYERS - (rem + 1)))))) <;> simp [evalWithAnswerFn_pure]

private theorem htTreeTopM_spec (h : Hash) (skSeed : BitVec 128) (l tree leaf : Nat) (hl : l < 3)
    (d : WotsDigits l) (hd : ValidWots l d) (hleaf : leaf < 2 ^ htHeight l) (p : ParsedSig) :
    let r := evalWithAnswerFn h (htTreeTopM skSeed l tree leaf d)
    r.2.1.length = htHeight l ∧ (∀ x ∈ r.2.1, InMerkle x) ∧
    r.2.2 = (evalWithAnswerFn h (htBuildLeafM skSeed l tree leaf (some d) false)).2 := by
  have hne3 : l ≠ 3 := by omega
  have hposH : 1 ≤ htHeight l := by
    have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have h2h : 2 ^ htHeight l = 2 * 2 ^ (htHeight l - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hposH, pow_succ, Nat.mul_comm]
  have hsub_mk : ∀ tL tD k b, InMerkle (evalWithAnswerFn h (htSubtreeM skSeed l tree tL tD k b)).1 := by
    intro tL tD k b; cases k with
    | zero =>
      unfold htSubtreeM; simp [hne3, htBuildLeafM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery,
        inMerkle_merkleNodeOf]
    | succ k' =>
      unfold htSubtreeM; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      cases tL with | none => exact inMerkle_merkleNodeOf _ | some _ => dsimp only; split_ifs <;> exact inMerkle_merkleNodeOf _
  unfold htTreeTopM
  simp only [evalWithAnswerFn_bind]
  by_cases h0 : leaf / 2 ^ (htHeight l - 1) = 0
  · have hhi : leaf < 1 * 2 ^ (htHeight l - 1) := by
      have := Nat.lt_div_mul_add (a := leaf) (b := 2 ^ (htHeight l - 1)) (by positivity)
      rw [h0] at this; linarith
    have ha := htSubtreeM_auth_spec h skSeed l tree leaf (by unfold D_LAYERS; omega) d hd
      p (htHeight l - 1) 0 (by simp) hhi (fun h3 => absurd h3 hne3)
    simp only [h0, ↓reduceIte, evalWithAnswerFn_pure]
    refine ⟨by simp [ha.1]; omega, fun x hx => ?_, ha.2.2⟩
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl; exact ha.2.1 x hx; exact hsub_mk _ _ _ _
  · have h1 : leaf / 2 ^ (htHeight l - 1) = 1 := by
      have hlt2 : leaf / 2 ^ (htHeight l - 1) < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [h2h] at hleaf; linarith)
      exact Nat.eq_of_le_of_lt_succ (Nat.pos_of_ne_zero h0) hlt2
    have hlo : 1 * 2 ^ (htHeight l - 1) ≤ leaf := by
      have := Nat.div_mul_le_self leaf (2 ^ (htHeight l - 1))
      rwa [h1] at this
    have hhi : leaf < 2 * 2 ^ (htHeight l - 1) := by linarith
    have ha := htSubtreeM_auth_spec h skSeed l tree leaf (by unfold D_LAYERS; omega) d hd
      p (htHeight l - 1) 1 hlo hhi (fun h3 => absurd h3 hne3)
    simp only [h0, ↓reduceIte, evalWithAnswerFn_pure]
    refine ⟨by simp [ha.1]; omega, fun x hx => ?_, ha.2.2⟩
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl; exact ha.2.1 x hx; exact hsub_mk _ _ _ _

private theorem climb_htTreeTopM (h : Hash) (skSeed : BitVec 128) (l tree leaf : Nat) (hl : l < 3)
    (d : WotsDigits l) (hd : ValidWots l d) (hleaf : leaf < 2 ^ htHeight l) (pSig : ParsedSig)
    (hmk : ∀ j < htHeight l, (if hlt : htMerkleBase l + j < MERKLE_SLOTS then pSig.merkle ⟨htMerkleBase l + j, hlt⟩ else 0) =
      (evalWithAnswerFn h (htTreeTopM skSeed l tree leaf d)).2.1.getD j 0) :
    evalWithAnswerFn h (verifyAuthGo l tree pSig (htHeight l) 0 leaf
      (evalWithAnswerFn h (htBuildLeafM skSeed l tree leaf none false)).1) =
    Sum.inl (evalWithAnswerFn h (htTreeTopM skSeed l tree leaf d)).1 := by
  have hne3 : l ≠ 3 := by omega
  have hposH : 1 ≤ htHeight l := by
    have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have h2h : 2 ^ htHeight l = 2 * 2 ^ (htHeight l - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hposH, pow_succ, Nat.mul_comm]
  by_cases h0 : leaf / 2 ^ (htHeight l - 1) = 0
  · have hhi : leaf < 1 * 2 ^ (htHeight l - 1) := by
      have := Nat.lt_div_mul_add (a := leaf) (b := 2 ^ (htHeight l - 1)) (by positivity)
      rw [h0] at this; linarith
    have haL := htSubtreeM_auth_spec h skSeed l tree leaf (by unfold D_LAYERS; omega) d hd pSig
      (htHeight l - 1) 0 (by simp) hhi (fun h3 => absurd h3 hne3)
    have hmkL : ∀ j < htHeight l - 1,
        (if hlt : htMerkleBase l + j < MERKLE_SLOTS then pSig.merkle ⟨htMerkleBase l + j, hlt⟩ else 0) =
        (evalWithAnswerFn h (htSubtreeM skSeed l tree (some leaf) (some d) (htHeight l - 1) 0)).2.2.1.getD j 0 := by
      intro j hj
      have := hmk j (by omega)
      unfold htTreeTopM at this
      simp only [evalWithAnswerFn_bind, h0, ↓reduceIte, evalWithAnswerFn_pure] at this
      rw [this, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [haL.1]; exact hj)]; rfl
    have hsib : (if hlt : htMerkleBase l + (htHeight l - 1) < MERKLE_SLOTS then pSig.merkle ⟨htMerkleBase l + (htHeight l - 1), hlt⟩ else 0) =
        (evalWithAnswerFn h (htSubtreeM skSeed l tree (some leaf) (some d) (htHeight l - 1) 1)).1 := by
      have := hmk (htHeight l - 1) (by omega)
      unfold htTreeTopM at this
      simp only [evalWithAnswerFn_bind, h0, ↓reduceIte, evalWithAnswerFn_pure] at this
      rw [this, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [haL.1]), haL.1]; simp
    have hc := climb_htSubtreeM h skSeed l tree leaf (by unfold D_LAYERS; omega) d hd pSig
      (htHeight l - 1) 0 0 (by simp) hhi (fun h3 => absurd h3 hne3) hmkL _ rfl
    rw [← Nat.sub_add_cancel hposH, hc.2.1 1 (by decide)]
    rw [verifyAuthGo]; unfold htTreeTopM
    simp only [hl, and_self, ↓reduceIte, hsib, h0, show (0 : Nat) % 2 = 0 by decide,
      evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  · have h1 : leaf / 2 ^ (htHeight l - 1) = 1 := by
      have hlt2 : leaf / 2 ^ (htHeight l - 1) < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [h2h] at hleaf; linarith)
      exact Nat.eq_of_le_of_lt_succ (Nat.pos_of_ne_zero h0) hlt2
    have hlo : 1 * 2 ^ (htHeight l - 1) ≤ leaf := by
      have := Nat.div_mul_le_self leaf (2 ^ (htHeight l - 1))
      rwa [h1] at this
    have hhi : leaf < 2 * 2 ^ (htHeight l - 1) := by linarith
    have haR := htSubtreeM_auth_spec h skSeed l tree leaf (by unfold D_LAYERS; omega) d hd pSig
      (htHeight l - 1) 1 hlo hhi (fun h3 => absurd h3 hne3)
    have hmkR : ∀ j < htHeight l - 1,
        (if hlt : htMerkleBase l + j < MERKLE_SLOTS then pSig.merkle ⟨htMerkleBase l + j, hlt⟩ else 0) =
        (evalWithAnswerFn h (htSubtreeM skSeed l tree (some leaf) (some d) (htHeight l - 1) 1)).2.2.1.getD j 0 := by
      intro j hj
      have := hmk j (by omega)
      unfold htTreeTopM at this
      simp only [evalWithAnswerFn_bind, h0, ↓reduceIte, evalWithAnswerFn_pure] at this
      rw [this, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [haR.1]; exact hj)]; rfl
    have hsib : (if hlt : htMerkleBase l + (htHeight l - 1) < MERKLE_SLOTS then pSig.merkle ⟨htMerkleBase l + (htHeight l - 1), hlt⟩ else 0) =
        (evalWithAnswerFn h (htSubtreeM skSeed l tree (some leaf) (some d) (htHeight l - 1) 0)).1 := by
      have := hmk (htHeight l - 1) (by omega)
      unfold htTreeTopM at this
      simp only [evalWithAnswerFn_bind, h0, ↓reduceIte, evalWithAnswerFn_pure] at this
      rw [this, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [haR.1]), haR.1]; simp
    have hc := climb_htSubtreeM h skSeed l tree leaf (by unfold D_LAYERS; omega) d hd pSig
      (htHeight l - 1) 1 0 hlo hhi (fun h3 => absurd h3 hne3) hmkR _ rfl
    rw [← Nat.sub_add_cancel hposH, hc.2.1 1 (by decide)]
    rw [verifyAuthGo]; unfold htTreeTopM
    simp only [hl, and_self, ↓reduceIte, hsib, h1, show ¬ ((1 : Nat) % 2 = 0) by decide,
      evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem honest_correct_encodable
    (r : RVal) (ftsS1 : Node) (ftsCh ftsAuth : List Node)
    (hfts_s1 : InStep1 ftsS1) (hfts_ch_len : ftsCh.length = 50) (hfts_ch_in : ∀ x ∈ ftsCh, InChain x)
    (hfts_au_len : ftsAuth.length = 3) (hfts_au_in : ∀ x ∈ ftsAuth, InMerkle x)
    (ctr0 ctr1 ctr2 ctr3 : Nat)
    (hctr0 : ctr0 < htMaxCtr 0) (hctr1 : ctr1 < htMaxCtr 1)
    (hctr2 : ctr2 < htMaxCtr 2) (hctr3 : ctr3 < htMaxCtr 3)
    (d0 : WotsDigits 0) (d1 : WotsDigits 1) (d2 : WotsDigits 2) (d3 : WotsDigits 3)
    (res0 res1 res2 res3 : (Node × Node) × List Node × List Node)
    (h0_sv_len : res0.2.2.length = htL 0) (h0_s1 : InStep1 (res0.2.2.getD (wotsStep1Idx 0 d0) 0))
    (h0_ch : ∀ ci < htL 0, ci ≠ wotsStep1Idx 0 d0 → InChain (res0.2.2.getD ci 0))
    (h0_au_in : ∀ x ∈ res0.2.1, InMerkle x)
    (h1_sv_len : res1.2.2.length = htL 1) (h1_s1 : InStep1 (res1.2.2.getD (wotsStep1Idx 1 d1) 0))
    (h1_ch : ∀ ci < htL 1, ci ≠ wotsStep1Idx 1 d1 → InChain (res1.2.2.getD ci 0))
    (h1_au_in : ∀ x ∈ res1.2.1, InMerkle x)
    (h2_sv_len : res2.2.2.length = htL 2) (h2_s1 : InStep1 (res2.2.2.getD (wotsStep1Idx 2 d2) 0))
    (h2_ch : ∀ ci < htL 2, ci ≠ wotsStep1Idx 2 d2 → InChain (res2.2.2.getD ci 0))
    (h2_au_in : ∀ x ∈ res2.2.1, InMerkle x)
    (h3_sv_len : res3.2.2.length = htL 3) (h3_s1 : InStep1 (res3.2.2.getD (wotsStep1Idx 3 d3) 0))
    (h3_ch : ∀ ci < htL 3, ci ≠ wotsStep1Idx 3 d3 → InChain (res3.2.2.getD ci 0))
    (h3_au_in : ∀ x ∈ res3.2.1, InMerkle x)
    (s1s oths auths : List Node) (ctrs : List Nat)
    (hs1s : [] ++ [res0.2.2.getD (wotsStep1Idx 0 d0) 0] ++ [res1.2.2.getD (wotsStep1Idx 1 d1) 0] ++
      [res2.2.2.getD (wotsStep1Idx 2 d2) 0] ++ [res3.2.2.getD (wotsStep1Idx 3 d3) 0] = s1s)
    (hoths : [] ++ removeAt (wotsStep1Idx 0 d0) res0.2.2 ++ removeAt (wotsStep1Idx 1 d1) res1.2.2 ++
      removeAt (wotsStep1Idx 2 d2) res2.2.2 ++ removeAt (wotsStep1Idx 3 d3) res3.2.2 = oths)
    (hauths : [] ++ res0.2.1 ++ res1.2.1 ++ res2.2.1 ++ res3.2.1 = auths)
    (hctrs : [ctr3, ctr2, ctr1, ctr0].reverse = ctrs) :
    Encodable (mkParsedSig r ftsS1 ftsCh ftsAuth s1s oths auths ctrs) := by
  refine ⟨fun l => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · have hl := l.isLt; unfold D_LAYERS at hl
    have : l.val = 0 ∨ l.val = 1 ∨ l.val = 2 ∨ l.val = 3 := by omega
    rcases this with h0 | h0 | h0 | h0 <;>
      (simp [mkParsedSig, ← hctrs, h0]; omega)
  · have hk := k.isLt; unfold STEP1_SLOTS at hk
    have : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 := by omega
    rcases this with h0 | h0 | h0 | h0 | h0
    · simp only [mkParsedSig, ← hs1s, h0, show 0 < D_LAYERS by decide, ↓reduceIte,
        List.nil_append, List.cons_append, List.getD_cons_zero]; exact h0_s1
    · simp only [mkParsedSig, ← hs1s, h0, show 1 < D_LAYERS by decide, ↓reduceIte,
        List.nil_append, List.cons_append, List.getD_cons_succ, List.getD_cons_zero]; exact h1_s1
    · simp only [mkParsedSig, ← hs1s, h0, show 2 < D_LAYERS by decide, ↓reduceIte,
        List.nil_append, List.cons_append, List.getD_cons_succ, List.getD_cons_zero]; exact h2_s1
    · simp only [mkParsedSig, ← hs1s, h0, show 3 < D_LAYERS by decide, ↓reduceIte,
        List.nil_append, List.cons_append, List.getD_cons_succ, List.getD_cons_zero]; exact h3_s1
    · simp only [mkParsedSig, h0, show ¬ (4 < D_LAYERS) by decide, ↓reduceIte]; exact hfts_s1
  · have hk := k.isLt; unfold CHAIN_SLOTS at hk
    simp only [mkParsedSig]
    by_cases hk50 : k.val < 50
    · rw [if_pos hk50]
      have hlt : k.val < ftsCh.length := by rw [hfts_ch_len]; exact hk50
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      exact hfts_ch_in _ (List.getElem_mem hlt)
    · rw [if_neg hk50, ← hoths]
      have hmem_rem : ∀ (l : Nat) (xs : List Node) (i1 : Nat),
          xs.length = htL l → i1 < htL l → (∀ ci < htL l, ci ≠ i1 → InChain (xs.getD ci 0)) →
          ∀ x ∈ removeAt i1 xs, InChain x := by
        intro l xs i1 hxl hi1 hch x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        have hlen_r : (removeAt i1 xs).length = xs.length - 1 := length_removeAt i1 xs (by omega)
        have hget : (removeAt i1 xs)[j] = (removeAt i1 xs).getD j 0 := by simp [List.getD_eq_getElem?_getD, hj]
        rw [hget]
        by_cases hlt : j < i1
        · rw [getD_removeAt_lt 0 i1 j xs hlt]; exact hch j (by omega) (by omega)
        · rw [getD_removeAt_ge 0 i1 j xs (by omega)]; exact hch (j + 1) (by omega) (by omega)
      have h0_ok := hmem_rem 0 _ _ h0_sv_len (wotsStep1Idx_lt (by decide) d0) h0_ch
      have h1_ok := hmem_rem 1 _ _ h1_sv_len (wotsStep1Idx_lt (by decide) d1) h1_ch
      have h2_ok := hmem_rem 2 _ _ h2_sv_len (wotsStep1Idx_lt (by decide) d2) h2_ch
      have h3_ok := hmem_rem 3 _ _ h3_sv_len (wotsStep1Idx_lt (by decide) d3) h3_ch
      have hall : ∀ x ∈ ([] ++ removeAt (wotsStep1Idx 0 d0) res0.2.2 ++
          removeAt (wotsStep1Idx 1 d1) res1.2.2 ++ removeAt (wotsStep1Idx 2 d2) res2.2.2 ++
          removeAt (wotsStep1Idx 3 d3) res3.2.2), InChain x := by
        intro x hx; simp only [List.nil_append, List.mem_append] at hx
        rcases hx with ((hx0 | hx1) | hx2) | hx3
        · exact h0_ok x hx0
        · exact h1_ok x hx1
        · exact h2_ok x hx2
        · exact h3_ok x hx3
      by_cases hlt : k.val - 50 < ([] ++ removeAt (wotsStep1Idx 0 d0) res0.2.2 ++
          removeAt (wotsStep1Idx 1 d1) res1.2.2 ++ removeAt (wotsStep1Idx 2 d2) res2.2.2 ++
          removeAt (wotsStep1Idx 3 d3) res3.2.2).length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact hall _ (List.getElem_mem hlt)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]; exact inChain_zero
  · have hk := k.isLt; unfold MERKLE_SLOTS at hk
    simp only [mkParsedSig]
    by_cases hk3 : k.val < 3
    · rw [if_pos hk3]
      have hlt : k.val < ftsAuth.length := by rw [hfts_au_len]; exact hk3
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      exact hfts_au_in _ (List.getElem_mem hlt)
    · rw [if_neg hk3, ← hauths]
      have hall : ∀ x ∈ ([] ++ res0.2.1 ++ res1.2.1 ++ res2.2.1 ++ res3.2.1), InMerkle x := by
        intro x hx; simp only [List.nil_append, List.mem_append] at hx
        rcases hx with ((hx0 | hx1) | hx2) | hx3
        · exact h0_au_in x hx0
        · exact h1_au_in x hx1
        · exact h2_au_in x hx2
        · exact h3_au_in x hx3
      by_cases hlt : k.val - 3 < ([] ++ res0.2.1 ++ res1.2.1 ++ res2.2.1 ++ res3.2.1).length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact hall _ (List.getElem_mem hlt)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]; exact inMerkle_zero

private theorem honest_correct_others
    (r : RVal) (ftsS1 : Node) (ftsCh ftsAuth : List Node)
    (d0 : WotsDigits 0) (d1 : WotsDigits 1) (d2 : WotsDigits 2) (d3 : WotsDigits 3)
    (res0 res1 res2 res3 : (Node × Node) × List Node × List Node)
    (h0_sv_len : res0.2.2.length = htL 0) (h1_sv_len : res1.2.2.length = htL 1)
    (h2_sv_len : res2.2.2.length = htL 2) (h3_sv_len : res3.2.2.length = htL 3)
    (s1s oths auths : List Node) (ctrs : List Nat)
    (hoths : [] ++ removeAt (wotsStep1Idx 0 d0) res0.2.2 ++ removeAt (wotsStep1Idx 1 d1) res1.2.2 ++
      removeAt (wotsStep1Idx 2 d2) res2.2.2 ++ removeAt (wotsStep1Idx 3 d3) res3.2.2 = oths) :
    let pSig := mkParsedSig r ftsS1 ftsCh ftsAuth s1s oths auths ctrs
    htOthersOf pSig 0 = removeAt (wotsStep1Idx 0 d0) res0.2.2 ∧
    htOthersOf pSig 1 = removeAt (wotsStep1Idx 1 d1) res1.2.2 ∧
    htOthersOf pSig 2 = removeAt (wotsStep1Idx 2 d2) res2.2.2 ∧
    htOthersOf pSig 3 = removeAt (wotsStep1Idx 3 d3) res3.2.2 := by
  intro pSig
  have hlen_o0 : (removeAt (wotsStep1Idx 0 d0) res0.2.2).length = 20 := by
    rw [length_removeAt _ _ (by rw [h0_sv_len]; exact wotsStep1Idx_lt (by decide) d0), h0_sv_len]; decide
  have hlen_o1 : (removeAt (wotsStep1Idx 1 d1) res1.2.2).length = 21 := by
    rw [length_removeAt _ _ (by rw [h1_sv_len]; exact wotsStep1Idx_lt (by decide) d1), h1_sv_len]; decide
  have hlen_o2 : (removeAt (wotsStep1Idx 2 d2) res2.2.2).length = 19 := by
    rw [length_removeAt _ _ (by rw [h2_sv_len]; exact wotsStep1Idx_lt (by decide) d2), h2_sv_len]; decide
  have hlen_o3 : (removeAt (wotsStep1Idx 3 d3) res3.2.2).length = 22 := by
    rw [length_removeAt _ _ (by rw [h3_sv_len]; exact wotsStep1Idx_lt (by decide) d3), h3_sv_len]; decide
  have hslice : ∀ (a b c e : List Node),
      a.length = 20 → b.length = 21 → c.length = 19 → e.length = 22 →
      (List.range 20).map (fun i => (a ++ b ++ c ++ e).getD (0 + i) 0) = a ∧
      (List.range 21).map (fun i => (a ++ b ++ c ++ e).getD (20 + i) 0) = b ∧
      (List.range 19).map (fun i => (a ++ b ++ c ++ e).getD (41 + i) 0) = c ∧
      (List.range 22).map (fun i => (a ++ b ++ c ++ e).getD (60 + i) 0) = e := by
    intro a b c e ha hb hc he
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply List.ext_getElem (by simp [ha]); intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, Nat.zero_add, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp [ha, hb, hc]; omega),
          List.getElem?_append_left (by simp [ha, hb]; omega),
          List.getElem?_append_left (by omega), List.getElem?_eq_getElem h2]; rfl
    · apply List.ext_getElem (by simp [hb]); intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp [ha, hb, hc]; omega),
          List.getElem?_append_left (by simp [ha, hb]; omega),
          List.getElem?_append_right (by omega), ha, show 20 + i - 20 = i by omega,
          List.getElem?_eq_getElem h2]; rfl
    · apply List.ext_getElem (by simp [hc]); intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp [ha, hb, hc]; omega),
          List.getElem?_append_right (by simp [ha, hb]),
          List.length_append, ha, hb, show 41 + i - (20 + 21) = i by omega,
          List.getElem?_eq_getElem h2]; rfl
    · apply List.ext_getElem (by simp [he]); intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by simp [ha, hb, hc]),
          List.length_append, List.length_append, ha, hb, hc,
          show 60 + i - (20 + 21 + 19) = i by omega,
          List.getElem?_eq_getElem h2]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold htOthersOf htChainBase htL; simp only [pSig, mkParsedSig, ← hoths, List.nil_append]
    refine Eq.trans ?_ (hslice _ _ _ _ hlen_o0 hlen_o1 hlen_o2 hlen_o3).1
    apply List.map_congr_left; intro i hi
    have hi' : i < 20 := List.mem_range.mp hi
    simp only [show 50 + i < CHAIN_SLOTS by unfold CHAIN_SLOTS; omega, ↓reduceDIte,
      show ¬ (50 + i < 50) by omega, ↓reduceIte, show 50 + i - 50 = 0 + i by omega]
  · unfold htOthersOf htChainBase htL; simp only [pSig, mkParsedSig, ← hoths, List.nil_append]
    refine Eq.trans ?_ (hslice _ _ _ _ hlen_o0 hlen_o1 hlen_o2 hlen_o3).2.1
    apply List.map_congr_left; intro i hi
    have hi' : i < 21 := List.mem_range.mp hi
    simp only [show 70 + i < CHAIN_SLOTS by unfold CHAIN_SLOTS; omega, ↓reduceDIte,
      show ¬ (70 + i < 50) by omega, ↓reduceIte, show 70 + i - 50 = 20 + i by omega]
  · unfold htOthersOf htChainBase htL; simp only [pSig, mkParsedSig, ← hoths, List.nil_append]
    refine Eq.trans ?_ (hslice _ _ _ _ hlen_o0 hlen_o1 hlen_o2 hlen_o3).2.2.1
    apply List.map_congr_left; intro i hi
    have hi' : i < 19 := List.mem_range.mp hi
    simp only [show 91 + i < CHAIN_SLOTS by unfold CHAIN_SLOTS; omega, ↓reduceDIte,
      show ¬ (91 + i < 50) by omega, ↓reduceIte, show 91 + i - 50 = 41 + i by omega]
  · unfold htOthersOf htChainBase htL; simp only [pSig, mkParsedSig, ← hoths, List.nil_append]
    refine Eq.trans ?_ (hslice _ _ _ _ hlen_o0 hlen_o1 hlen_o2 hlen_o3).2.2.2
    apply List.map_congr_left; intro i hi
    have hi' : i < 22 := List.mem_range.mp hi
    simp only [show 110 + i < CHAIN_SLOTS by unfold CHAIN_SLOTS; omega, ↓reduceDIte,
      show ¬ (110 + i < 50) by omega, ↓reduceIte, show 110 + i - 50 = 60 + i by omega]

private theorem honest_correct_merkle
    (r : RVal) (ftsS1 : Node) (ftsCh ftsAuth : List Node)
    (res0 res1 res2 res3 : (Node × Node) × List Node × List Node)
    (h0_au_len : res0.2.1.length = 9) (h1_au_len : res1.2.1.length = 10) (h2_au_len : res2.2.1.length = 9)
    (s1s oths auths : List Node) (ctrs : List Nat)
    (hauths : [] ++ res0.2.1 ++ res1.2.1 ++ res2.2.1 ++ res3.2.1 = auths) :
    let pSig := mkParsedSig r ftsS1 ftsCh ftsAuth s1s oths auths ctrs
    (∀ j < htHeight 0, (if hlt : htMerkleBase 0 + j < MERKLE_SLOTS then pSig.merkle ⟨htMerkleBase 0 + j, hlt⟩ else 0) = res0.2.1.getD j 0) ∧
    (∀ j < htHeight 1, (if hlt : htMerkleBase 1 + j < MERKLE_SLOTS then pSig.merkle ⟨htMerkleBase 1 + j, hlt⟩ else 0) = res1.2.1.getD j 0) ∧
    (∀ j < htHeight 2, (if hlt : htMerkleBase 2 + j < MERKLE_SLOTS then pSig.merkle ⟨htMerkleBase 2 + j, hlt⟩ else 0) = res2.2.1.getD j 0) ∧
    (∀ j < htHeight 3, (if hlt : htMerkleBase 3 + j < MERKLE_SLOTS then pSig.merkle ⟨htMerkleBase 3 + j, hlt⟩ else 0) = res3.2.1.getD j 0) := by
  intro pSig
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj; change j < 9 at hj
    simp only [htMerkleBase, show 3 + j < MERKLE_SLOTS by unfold MERKLE_SLOTS; omega, ↓reduceDIte,
      pSig, mkParsedSig, show ¬ (3 + j < 3) by omega, ↓reduceIte, Nat.add_sub_cancel_left, ← hauths, List.nil_append]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp only [List.length_append, h0_au_len, h1_au_len, h2_au_len]; omega),
        List.getElem?_append_left (by simp only [List.length_append, h0_au_len, h1_au_len]; omega),
        List.getElem?_append_left (by omega)]
  · intro j hj; change j < 10 at hj
    simp only [htMerkleBase, show 12 + j < MERKLE_SLOTS by unfold MERKLE_SLOTS; omega, ↓reduceDIte,
      pSig, mkParsedSig, show ¬ (12 + j < 3) by omega, ↓reduceIte, show 12 + j - 3 = 9 + j by omega, ← hauths, List.nil_append]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp only [List.length_append, h0_au_len, h1_au_len, h2_au_len]; omega),
        List.getElem?_append_left (by simp only [List.length_append, h0_au_len, h1_au_len]; omega),
        List.getElem?_append_right (by omega), h0_au_len, Nat.add_sub_cancel_left]
  · intro j hj; change j < 9 at hj
    simp only [htMerkleBase, show 22 + j < MERKLE_SLOTS by unfold MERKLE_SLOTS; omega, ↓reduceDIte,
      pSig, mkParsedSig, show ¬ (22 + j < 3) by omega, ↓reduceIte, show 22 + j - 3 = 19 + j by omega, ← hauths, List.nil_append]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp only [List.length_append, h0_au_len, h1_au_len, h2_au_len]; omega),
        List.getElem?_append_right (by simp only [List.length_append, h0_au_len, h1_au_len]; omega),
        List.length_append, h0_au_len, h1_au_len, show 19 + j - (9 + 10) = j by omega]
  · intro j hj; change j < 9 at hj
    simp only [htMerkleBase, show 31 + j < MERKLE_SLOTS by unfold MERKLE_SLOTS; omega, ↓reduceDIte,
      pSig, mkParsedSig, show ¬ (31 + j < 3) by omega, ↓reduceIte, show 31 + j - 3 = 28 + j by omega, ← hauths, List.nil_append]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp only [List.length_append, h0_au_len, h1_au_len, h2_au_len]; omega),
        List.length_append, List.length_append, h0_au_len, h1_au_len, h2_au_len,
        show 28 + j - (9 + 10 + 9) = j by omega]

private theorem verifyIdeal_of_parts (h : Hash) (msg : Message) (pk : PublicKey) (topRaw : BitVec 256)
    (sig : Bytes S_BYTES) (pSig : ParsedSig) (gd : HMsgOut) (ch0 : Node × Node)
    (hds : decodeSig sig = some pSig)
    (hdec : decodeHMsg (h (wireHMsg pSig.r msg)) = some gd)
    (hfts : evalWithAnswerFn h (ftsVerifyM gd pSig) = ch0)
    (hht : evalWithAnswerFn h (verifyHtLoop pSig D_LAYERS gd.pos.val ch0) = some topRaw)
    (hkg : pkRootOf topRaw = pk) :
    evalWithAnswerFn h (verifyIdeal (msg, pk, sig)) = some () := by
  unfold verifyIdeal
  dsimp only
  rw [hds]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  rw [hdec]
  simp only [evalWithAnswerFn_bind]
  rw [hfts, hht]
  dsimp only
  rw [if_pos hkg, evalWithAnswerFn_pure]

private theorem honest_correct_htLoop (h : Hash) (pSig : ParsedSig) (gd : HMsgOut)
    (ch0 : Node × Node) (topRaw : BitVec 256)
    (tree0 leaf0 tree1 leaf1 tree2 leaf2 leaf3 : Nat)
    (htr0 : gd.pos.val / 2 ^ htHeight 0 = tree0) (hlf0 : gd.pos.val % 2 ^ htHeight 0 = leaf0)
    (htr1 : tree0 / 2 ^ htHeight 1 = tree1) (hlf1 : tree0 % 2 ^ htHeight 1 = leaf1)
    (htr2 : tree1 / 2 ^ htHeight 2 = tree2) (hlf2 : tree1 % 2 ^ htHeight 2 = leaf2)
    (htr3 : tree2 / 2 ^ htHeight 3 = 0) (hlf3 : tree2 % 2 ^ htHeight 3 = leaf3)
    (ctr0 ctr1 ctr2 ctr3 : Nat)
    (hct0 : pSig.ctrsHt ⟨0, by decide⟩ = ctr0) (hct1 : pSig.ctrsHt ⟨1, by decide⟩ = ctr1)
    (hct2 : pSig.ctrsHt ⟨2, by decide⟩ = ctr2) (hct3 : pSig.ctrsHt ⟨3, by decide⟩ = ctr3)
    (d0 : WotsDigits 0) (d1 : WotsDigits 1) (d2 : WotsDigits 2) (d3 : WotsDigits 3)
    (res0 res1 res2 res3 : (Node × Node) × List Node × List Node)
    (hdw0 : decodeHWots 0 (h (wireHWots 0 tree0 leaf0 ctr0 ch0.1 ch0.2)) = some d0)
    (hdw1 : decodeHWots 1 (h (wireHWots 1 tree1 leaf1 ctr1 res0.1.1 res0.1.2)) = some d1)
    (hdw2 : decodeHWots 2 (h (wireHWots 2 tree2 leaf2 ctr2 res1.1.1 res1.1.2)) = some d2)
    (hdw3 : decodeHWots 3 (h (wireHWots 3 0 leaf3 ctr3 res2.1.1 res2.1.2)) = some d3)
    (hps0 : pSig.step1 ⟨0, by decide⟩ = res0.2.2.getD (wotsStep1Idx 0 d0) 0)
    (hps1 : pSig.step1 ⟨1, by decide⟩ = res1.2.2.getD (wotsStep1Idx 1 d1) 0)
    (hps2 : pSig.step1 ⟨2, by decide⟩ = res2.2.2.getD (wotsStep1Idx 2 d2) 0)
    (hps3 : pSig.step1 ⟨3, by decide⟩ = res3.2.2.getD (wotsStep1Idx 3 d3) 0)
    (ho0 : htOthersOf pSig 0 = removeAt (wotsStep1Idx 0 d0) res0.2.2)
    (ho1 : htOthersOf pSig 1 = removeAt (wotsStep1Idx 1 d1) res1.2.2)
    (ho2 : htOthersOf pSig 2 = removeAt (wotsStep1Idx 2 d2) res2.2.2)
    (ho3 : htOthersOf pSig 3 = removeAt (wotsStep1Idx 3 d3) res3.2.2)
    (leafNd0 leafNd1 leafNd2 leafNd3 : Node)
    (h0_leaf : evalWithAnswerFn h (verifyLeafM 0 tree0 leaf0 d0 (res0.2.2.getD (wotsStep1Idx 0 d0) 0) (removeAt (wotsStep1Idx 0 d0) res0.2.2)) = leafNd0)
    (h1_leaf : evalWithAnswerFn h (verifyLeafM 1 tree1 leaf1 d1 (res1.2.2.getD (wotsStep1Idx 1 d1) 0) (removeAt (wotsStep1Idx 1 d1) res1.2.2)) = leafNd1)
    (h2_leaf : evalWithAnswerFn h (verifyLeafM 2 tree2 leaf2 d2 (res2.2.2.getD (wotsStep1Idx 2 d2) 0) (removeAt (wotsStep1Idx 2 d2) res2.2.2)) = leafNd2)
    (h3_leaf : evalWithAnswerFn h (verifyLeafM 3 0 leaf3 d3 (res3.2.2.getD (wotsStep1Idx 3 d3) 0) (removeAt (wotsStep1Idx 3 d3) res3.2.2)) = leafNd3)
    (h0_cl : evalWithAnswerFn h (verifyAuthGo 0 tree0 pSig (htHeight 0) 0 leaf0 leafNd0) = Sum.inl res0.1)
    (h1_cl : evalWithAnswerFn h (verifyAuthGo 1 tree1 pSig (htHeight 1) 0 leaf1 leafNd1) = Sum.inl res1.1)
    (h2_cl : evalWithAnswerFn h (verifyAuthGo 2 tree2 pSig (htHeight 2) 0 leaf2 leafNd2) = Sum.inl res2.1)
    (h3_cl : evalWithAnswerFn h (verifyAuthGo 3 0 pSig (htHeight 3) 0 leaf3 leafNd3) = Sum.inr topRaw) :
    evalWithAnswerFn h (verifyHtLoop pSig D_LAYERS gd.pos.val ch0) = some topRaw := by
  rw [verifyHtLoop_step h pSig D_LAYERS 3 0 gd.pos.val tree0 leaf0 ctr0 rfl rfl htr0 hlf0 (by decide) ch0 d0 hct0 hdw0]
  dsimp only; rw [hps0, ho0, h0_leaf, h0_cl]; dsimp only
  rw [verifyHtLoop_step h pSig 3 2 1 tree0 tree1 leaf1 ctr1 rfl rfl htr1 hlf1 (by decide) res0.1 d1 hct1 hdw1]
  dsimp only; rw [hps1, ho1, h1_leaf, h1_cl]; dsimp only
  rw [verifyHtLoop_step h pSig 2 1 2 tree1 tree2 leaf2 ctr2 rfl rfl htr2 hlf2 (by decide) res1.1 d2 hct2 hdw2]
  dsimp only; rw [hps2, ho2, h2_leaf, h2_cl]; dsimp only
  rw [verifyHtLoop_step h pSig 1 0 3 tree2 0 leaf3 ctr3 rfl rfl htr3 hlf3 (by decide) res2.1 d3 hct3 hdw3]
  dsimp only; rw [hps3, ho3, h3_leaf, h3_cl]

private theorem honest_correct_core (h : Hash) (msg : Message) (pk : PublicKey)
    (topRaw : BitVec 256) (hkg : pkRootOf topRaw = pk)
    (r : RVal) (gd : HMsgOut) (hdecHMsg : decodeHMsg (h (wireHMsg r msg)) = some gd)
    (ch0 : Node × Node) (ftsS1 : Node) (ftsCh ftsAuth : List Node)
    (hfts_ver : ∀ p : ParsedSig, p.step1 ⟨4, by decide⟩ = ftsS1 →
      (∀ k : Fin 50, p.chains ⟨k.val, by unfold CHAIN_SLOTS; omega⟩ = ftsCh.getD k.val 0) →
      (∀ k : Fin 3, p.merkle ⟨k.val, by unfold MERKLE_SLOTS; omega⟩ = ftsAuth.getD k.val 0) →
      evalWithAnswerFn h (ftsVerifyM gd p) = ch0)
    (tree0 leaf0 tree1 leaf1 tree2 leaf2 leaf3 : Nat)
    (htr0 : gd.pos.val / 2 ^ htHeight 0 = tree0) (hlf0 : gd.pos.val % 2 ^ htHeight 0 = leaf0)
    (htr1 : tree0 / 2 ^ htHeight 1 = tree1) (hlf1 : tree0 % 2 ^ htHeight 1 = leaf1)
    (htr2 : tree1 / 2 ^ htHeight 2 = tree2) (hlf2 : tree1 % 2 ^ htHeight 2 = leaf2)
    (htr3 : tree2 / 2 ^ htHeight 3 = 0) (hlf3 : tree2 % 2 ^ htHeight 3 = leaf3)
    (ctr0 ctr1 ctr2 ctr3 : Nat)
    (d0 : WotsDigits 0) (d1 : WotsDigits 1) (d2 : WotsDigits 2) (d3 : WotsDigits 3)
    (res0 res1 res2 res3 : (Node × Node) × List Node × List Node)
    (hdw0 : decodeHWots 0 (h (wireHWots 0 tree0 leaf0 ctr0 ch0.1 ch0.2)) = some d0)
    (hdw1 : decodeHWots 1 (h (wireHWots 1 tree1 leaf1 ctr1 res0.1.1 res0.1.2)) = some d1)
    (hdw2 : decodeHWots 2 (h (wireHWots 2 tree2 leaf2 ctr2 res1.1.1 res1.1.2)) = some d2)
    (hdw3 : decodeHWots 3 (h (wireHWots 3 0 leaf3 ctr3 res2.1.1 res2.1.2)) = some d3)
    (leafNd0 leafNd1 leafNd2 leafNd3 : Node)
    (h0_sv_len : res0.2.2.length = htL 0)
    (h0_leaf : evalWithAnswerFn h (verifyLeafM 0 tree0 leaf0 d0 (res0.2.2.getD (wotsStep1Idx 0 d0) 0) (removeAt (wotsStep1Idx 0 d0) res0.2.2)) = leafNd0)
    (h0_au_len : res0.2.1.length = 9)
    (h0_climb : ∀ p : ParsedSig,
      (∀ j < htHeight 0, (if hlt : htMerkleBase 0 + j < MERKLE_SLOTS then p.merkle ⟨htMerkleBase 0 + j, hlt⟩ else 0) = res0.2.1.getD j 0) →
      evalWithAnswerFn h (verifyAuthGo 0 tree0 p (htHeight 0) 0 leaf0 leafNd0) = Sum.inl res0.1)
    (h1_sv_len : res1.2.2.length = htL 1)
    (h1_leaf : evalWithAnswerFn h (verifyLeafM 1 tree1 leaf1 d1 (res1.2.2.getD (wotsStep1Idx 1 d1) 0) (removeAt (wotsStep1Idx 1 d1) res1.2.2)) = leafNd1)
    (h1_au_len : res1.2.1.length = 10)
    (h1_climb : ∀ p : ParsedSig,
      (∀ j < htHeight 1, (if hlt : htMerkleBase 1 + j < MERKLE_SLOTS then p.merkle ⟨htMerkleBase 1 + j, hlt⟩ else 0) = res1.2.1.getD j 0) →
      evalWithAnswerFn h (verifyAuthGo 1 tree1 p (htHeight 1) 0 leaf1 leafNd1) = Sum.inl res1.1)
    (h2_sv_len : res2.2.2.length = htL 2)
    (h2_leaf : evalWithAnswerFn h (verifyLeafM 2 tree2 leaf2 d2 (res2.2.2.getD (wotsStep1Idx 2 d2) 0) (removeAt (wotsStep1Idx 2 d2) res2.2.2)) = leafNd2)
    (h2_au_len : res2.2.1.length = 9)
    (h2_climb : ∀ p : ParsedSig,
      (∀ j < htHeight 2, (if hlt : htMerkleBase 2 + j < MERKLE_SLOTS then p.merkle ⟨htMerkleBase 2 + j, hlt⟩ else 0) = res2.2.1.getD j 0) →
      evalWithAnswerFn h (verifyAuthGo 2 tree2 p (htHeight 2) 0 leaf2 leafNd2) = Sum.inl res2.1)
    (h3_sv_len : res3.2.2.length = htL 3)
    (h3_leaf : evalWithAnswerFn h (verifyLeafM 3 0 leaf3 d3 (res3.2.2.getD (wotsStep1Idx 3 d3) 0) (removeAt (wotsStep1Idx 3 d3) res3.2.2)) = leafNd3)
    (h3_climb : ∀ p : ParsedSig,
      (∀ j < htHeight 3, (if hlt : htMerkleBase 3 + j < MERKLE_SLOTS then p.merkle ⟨htMerkleBase 3 + j, hlt⟩ else 0) = res3.2.1.getD j 0) →
      evalWithAnswerFn h (verifyAuthGo 3 0 p (htHeight 3) 0 leaf3 leafNd3) = Sum.inr topRaw)
    (s1s oths auths : List Node) (ctrs : List Nat)
    (hs1s : [] ++ [res0.2.2.getD (wotsStep1Idx 0 d0) 0] ++ [res1.2.2.getD (wotsStep1Idx 1 d1) 0] ++
      [res2.2.2.getD (wotsStep1Idx 2 d2) 0] ++ [res3.2.2.getD (wotsStep1Idx 3 d3) 0] = s1s)
    (hoths : [] ++ removeAt (wotsStep1Idx 0 d0) res0.2.2 ++ removeAt (wotsStep1Idx 1 d1) res1.2.2 ++
      removeAt (wotsStep1Idx 2 d2) res2.2.2 ++ removeAt (wotsStep1Idx 3 d3) res3.2.2 = oths)
    (hauths : [] ++ res0.2.1 ++ res1.2.1 ++ res2.2.1 ++ res3.2.1 = auths)
    (hctrs : [ctr3, ctr2, ctr1, ctr0].reverse = ctrs)
    (hEnc : Encodable (mkParsedSig r ftsS1 ftsCh ftsAuth s1s oths auths ctrs)) :
    evalWithAnswerFn h (verifyIdeal (msg, pk, packSignRes (r, ftsS1, ftsCh, ftsAuth, s1s, oths, auths, ctrs))) = some () := by
  unfold packSignRes; dsimp only
  let pSig := mkParsedSig r ftsS1 ftsCh ftsAuth s1s oths auths ctrs
  have hdec' : decodeHMsg (h (wireHMsg pSig.r msg)) = some gd := hdecHMsg
  have hfts_v : evalWithAnswerFn h (ftsVerifyM gd pSig) = ch0 :=
    hfts_ver pSig (by simp [pSig, mkParsedSig, D_LAYERS])
      (fun k => by simp [pSig, mkParsedSig, k.isLt])
      (fun k => by simp [pSig, mkParsedSig, k.isLt])
  have ho_eq := honest_correct_others r ftsS1 ftsCh ftsAuth d0 d1 d2 d3 res0 res1 res2 res3
    h0_sv_len h1_sv_len h2_sv_len h3_sv_len s1s oths auths ctrs hoths
  have hmk := honest_correct_merkle r ftsS1 ftsCh ftsAuth res0 res1 res2 res3
    h0_au_len h1_au_len h2_au_len s1s oths auths ctrs hauths
  have hct0 : pSig.ctrsHt ⟨0, by decide⟩ = ctr0 := by simp [pSig, mkParsedSig, ← hctrs]
  have hct1 : pSig.ctrsHt ⟨1, by decide⟩ = ctr1 := by simp [pSig, mkParsedSig, ← hctrs]
  have hct2 : pSig.ctrsHt ⟨2, by decide⟩ = ctr2 := by simp [pSig, mkParsedSig, ← hctrs]
  have hct3 : pSig.ctrsHt ⟨3, by decide⟩ = ctr3 := by simp [pSig, mkParsedSig, ← hctrs]
  have hps0 : pSig.step1 ⟨0, by decide⟩ = res0.2.2.getD (wotsStep1Idx 0 d0) 0 := by
    simp only [pSig, mkParsedSig, ← hs1s, show 0 < D_LAYERS by decide, ↓reduceIte,
      List.nil_append, List.cons_append, List.getD_cons_zero]
  have hps1 : pSig.step1 ⟨1, by decide⟩ = res1.2.2.getD (wotsStep1Idx 1 d1) 0 := by
    simp only [pSig, mkParsedSig, ← hs1s, show 1 < D_LAYERS by decide, ↓reduceIte,
      List.nil_append, List.cons_append, List.getD_cons_succ, List.getD_cons_zero]
  have hps2 : pSig.step1 ⟨2, by decide⟩ = res2.2.2.getD (wotsStep1Idx 2 d2) 0 := by
    simp only [pSig, mkParsedSig, ← hs1s, show 2 < D_LAYERS by decide, ↓reduceIte,
      List.nil_append, List.cons_append, List.getD_cons_succ, List.getD_cons_zero]
  have hps3 : pSig.step1 ⟨3, by decide⟩ = res3.2.2.getD (wotsStep1Idx 3 d3) 0 := by
    simp only [pSig, mkParsedSig, ← hs1s, show 3 < D_LAYERS by decide, ↓reduceIte,
      List.nil_append, List.cons_append, List.getD_cons_succ, List.getD_cons_zero]
  have hverLoop := honest_correct_htLoop h pSig gd ch0 topRaw
    tree0 leaf0 tree1 leaf1 tree2 leaf2 leaf3 htr0 hlf0 htr1 hlf1 htr2 hlf2 htr3 hlf3
    ctr0 ctr1 ctr2 ctr3 hct0 hct1 hct2 hct3 d0 d1 d2 d3 res0 res1 res2 res3
    hdw0 hdw1 hdw2 hdw3 hps0 hps1 hps2 hps3 ho_eq.1 ho_eq.2.1 ho_eq.2.2.1 ho_eq.2.2.2
    leafNd0 leafNd1 leafNd2 leafNd3 h0_leaf h1_leaf h2_leaf h3_leaf
    (h0_climb pSig hmk.1) (h1_climb pSig hmk.2.1) (h2_climb pSig hmk.2.2.1) (h3_climb pSig hmk.2.2.2)
  exact verifyIdeal_of_parts h msg pk topRaw (encodeSig pSig) pSig gd ch0 (decodeSig_encodeSig pSig hEnc) hdec' hfts_v hverLoop hkg

/-- **Honest Correctness (`honest_correct`)**:
    For every deterministic oracle `h`, key `sk`, and message `msg`, if `keygenIdeal` produces `pk`
    and `signIdeal` produces `sig`, then `verifyIdeal (msg, pk, sig) = some ()`! -/
theorem honest_correct (h : Hash) (sk : SecretKey) (msg : Message)
    (pk : PublicKey) (sig : Bytes S_BYTES)
    (hkg : evalWithAnswerFn h (keygenIdeal sk) = some pk)
    (hsg : evalWithAnswerFn h (signIdeal (sk, msg)) = some sig) :
    evalWithAnswerFn h (verifyIdeal (msg, pk, sig)) = some () := by
  have hkg' : pkRootOf (evalWithAnswerFn h (htSubtreeM (skSeedOf sk) 3 0 none none (htHeight 3) 0)).2.1 = pk := by
    unfold keygenIdeal at hkg
    rw [evalWithAnswerFn_bind] at hkg
    generalize hx : evalWithAnswerFn h (htSubtreeM (skSeedOf sk) 3 0 none none (htHeight 3) 0) = x at hkg ⊢
    rcases x with ⟨_, rawRoot, _, _⟩
    simpa [evalWithAnswerFn_pure] using hkg
  replace hsg := evalWithAnswerFn_signIdeal_some h (sk, msg) sig hsg
  unfold signIdealPlain at hsg
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure] at hsg
  cases htry : evalWithAnswerFn h (signTryLoopPlain (skSeedOf sk)
      (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) msg M_FTS 0) with
  | none => rw [htry] at hsg; cases hsg
  | some res =>
    rw [htry] at hsg
    simp only [Option.map_some, Option.some.injEq] at hsg
    obtain ⟨j, gd, _, _, hr, hdecHMsg, hfs1, hfch, hfau, hht⟩ :=
      evalWithAnswerFn_signTryLoopPlain_some h (skSeedOf sk) _ msg M_FTS 0 res htry
    rcases res with ⟨r, ftsS1, ftsCh, ftsAuth, s1s, oths, auths, ctrs⟩
    dsimp only at hr hfs1 hfch hfau hht hsg
    have hpos_lt : gd.pos.val < HT_INST := gd.pos.isLt
    let pos0 := gd.pos.val
    let leaf0 := pos0 % 2 ^ htHeight 0
    let tree0 := pos0 / 2 ^ htHeight 0
    let ch0 := (evalWithAnswerFn h (ftsSignM (skSeedOf sk) gd)).1
    obtain ⟨ctr0, d0, res0, hs0, hres0, hht1⟩ := signHtLoopE_step h (skSeedOf sk) D_LAYERS 3 0 pos0 tree0 leaf0 rfl rfl rfl rfl ch0 [] [] [] [] _ hht
    obtain ⟨_, hctr0_lt, hdw0⟩ := evalWithAnswerFn_searchLoop_some h _ _ _ _ _ _ hs0
    have hd0v : ValidWots 0 d0 := by
      unfold decodeHWots at hdw0; dsimp only at hdw0; split_ifs at hdw0 with _ hv <;> cases hdw0; exact hv
    let leaf1 := tree0 % 2 ^ htHeight 1
    let tree1 := tree0 / 2 ^ htHeight 1
    obtain ⟨ctr1, d1, res1, hs1, hres1, hht2⟩ := signHtLoopE_step h (skSeedOf sk) 3 2 1 tree0 tree1 leaf1 rfl rfl rfl rfl res0.1 _ _ _ _ _ hht1
    obtain ⟨_, hctr1_lt, hdw1⟩ := evalWithAnswerFn_searchLoop_some h _ _ _ _ _ _ hs1
    have hd1v : ValidWots 1 d1 := by
      unfold decodeHWots at hdw1; dsimp only at hdw1; split_ifs at hdw1 with _ hv <;> cases hdw1; exact hv
    let leaf2 := tree1 % 2 ^ htHeight 2
    let tree2 := tree1 / 2 ^ htHeight 2
    obtain ⟨ctr2, d2, res2, hs2, hres2, hht3⟩ := signHtLoopE_step h (skSeedOf sk) 2 1 2 tree1 tree2 leaf2 rfl rfl rfl rfl res1.1 _ _ _ _ _ hht2
    obtain ⟨_, hctr2_lt, hdw2⟩ := evalWithAnswerFn_searchLoop_some h _ _ _ _ _ _ hs2
    have hd2v : ValidWots 2 d2 := by
      unfold decodeHWots at hdw2; dsimp only at hdw2; split_ifs at hdw2 with _ hv <;> cases hdw2; exact hv
    let leaf3 := tree2 % 2 ^ htHeight 3
    let tree3 := tree2 / 2 ^ htHeight 3
    obtain ⟨ctr3, d3, res3, hs3, hres3, hht4⟩ := signHtLoopE_step h (skSeedOf sk) 1 0 3 tree2 tree3 leaf3 rfl rfl rfl rfl res2.1 _ _ _ _ _ hht3
    obtain ⟨_, hctr3_lt, hdw3⟩ := evalWithAnswerFn_searchLoop_some h _ _ _ _ _ _ hs3
    have hd3v : ValidWots 3 d3 := by
      unfold decodeHWots at hdw3; dsimp only at hdw3; split_ifs at hdw3 with _ hv <;> cases hdw3; exact hv
    unfold signHtLoopE at hht4
    simp only [evalWithAnswerFn_pure, Sum.inr.injEq, Prod.mk.injEq] at hht4
    rcases hht4 with ⟨hs1s, hoths, hauths, hctrs⟩
    rw [Nat.zero_add] at hctr0_lt hctr1_lt hctr2_lt hctr3_lt
    have htree3_zero : tree3 = 0 := by
      change gd.pos.val / 2 ^ 9 / 2 ^ 10 / 2 ^ 9 / 2 ^ 9 = 0
      have : gd.pos.val < 128849018880 := hpos_lt; omega
    have hleaf3_lt : leaf3 < htN 3 := by
      change gd.pos.val / 2 ^ 9 / 2 ^ 10 / 2 ^ 9 % 2 ^ 9 < 480
      have : gd.pos.val < 128849018880 := hpos_lt; omega
    have hleaf0_lt : leaf0 < 2 ^ htHeight 0 := Nat.mod_lt _ (by positivity)
    have hleaf1_lt : leaf1 < 2 ^ htHeight 1 := Nat.mod_lt _ (by positivity)
    have hleaf2_lt : leaf2 < 2 ^ htHeight 2 := Nat.mod_lt _ (by positivity)
    have hL0 := htBuildLeafM_spec h (skSeedOf sk) 0 tree0 leaf0 (by decide) d0 hd0v false
    have hL1 := htBuildLeafM_spec h (skSeedOf sk) 1 tree1 leaf1 (by decide) d1 hd1v false
    have hL2 := htBuildLeafM_spec h (skSeedOf sk) 2 tree2 leaf2 (by decide) d2 hd2v false
    have hL3 := htBuildLeafM_spec h (skSeedOf sk) 3 0 leaf3 (by decide) d3 hd3v true
    let pSig := mkParsedSig r ftsS1 ftsCh ftsAuth s1s oths auths ctrs
    have hres0_def : res0 = evalWithAnswerFn h (htTreeTopM (skSeedOf sk) 0 tree0 leaf0 d0) := by rw [hres0]; simp [htLayerSignM]
    have hres1_def : res1 = evalWithAnswerFn h (htTreeTopM (skSeedOf sk) 1 tree1 leaf1 d1) := by rw [hres1]; simp [htLayerSignM]
    have hres2_def : res2 = evalWithAnswerFn h (htTreeTopM (skSeedOf sk) 2 tree2 leaf2 d2) := by rw [hres2]; simp [htLayerSignM]
    have hr0 := htTreeTopM_spec h (skSeedOf sk) 0 tree0 leaf0 (by decide) d0 hd0v hleaf0_lt pSig
    have hr1 := htTreeTopM_spec h (skSeedOf sk) 1 tree1 leaf1 (by decide) d1 hd1v hleaf1_lt pSig
    have hr2 := htTreeTopM_spec h (skSeedOf sk) 2 tree2 leaf2 (by decide) d2 hd2v hleaf2_lt pSig
    have hres0_sv : res0.2.2 = (evalWithAnswerFn h (htBuildLeafM (skSeedOf sk) 0 tree0 leaf0 (some d0) false)).2 := by rw [hres0_def]; exact hr0.2.2
    have hres1_sv : res1.2.2 = (evalWithAnswerFn h (htBuildLeafM (skSeedOf sk) 1 tree1 leaf1 (some d1) false)).2 := by rw [hres1_def]; exact hr1.2.2
    have hres2_sv : res2.2.2 = (evalWithAnswerFn h (htBuildLeafM (skSeedOf sk) 2 tree2 leaf2 (some d2) false)).2 := by rw [hres2_def]; exact hr2.2.2
    have hr3_eq : (res3.2.1, res3.2.2) =
        ((evalWithAnswerFn h (htSubtreeM (skSeedOf sk) 3 0 (some leaf3) (some d3) (htHeight 3) 0)).2.2.1,
         (evalWithAnswerFn h (htSubtreeM (skSeedOf sk) 3 0 (some leaf3) (some d3) (htHeight 3) 0)).2.2.2) := by
      have := htTreeSkipM_eq_htSubtreeM h (skSeedOf sk) leaf3 hleaf3_lt d3 (htHeight 3) 0 (by simp)
        (by simpa [Nat.one_mul] using lt_of_lt_of_le hleaf3_lt (by decide : htN 3 ≤ 2 ^ htHeight 3))
      rw [hres3]
      simpa [htLayerSignM, htree3_zero, evalWithAnswerFn_bind, evalWithAnswerFn_pure] using this
    have hr3_sub := htSubtreeM_auth_spec h (skSeedOf sk) 3 0 leaf3 (by decide) d3 hd3v
      pSig (htHeight 3) 0 (by simp)
      (by simpa [Nat.one_mul] using lt_of_lt_of_le hleaf3_lt (by decide : htN 3 ≤ 2 ^ htHeight 3)) (fun _ => hleaf3_lt)
    have hr3_sv_eq : res3.2.2 = (evalWithAnswerFn h (htBuildLeafM (skSeedOf sk) 3 0 leaf3 (some d3) true)).2 := by
      have h1 := congrArg Prod.snd hr3_eq
      rw [h1, hr3_sub.2.2]
      have := htTreeSkipM_eq_htSubtreeM h (skSeedOf sk) leaf3 hleaf3_lt d3 0 leaf3 (by simp) (by simp)
      have hnp : ¬ (htN 3 ≤ leaf3) := by omega
      simpa [htTreeSkipM, htSubtreeM, hnp, evalWithAnswerFn_map, evalWithAnswerFn_bind, evalWithAnswerFn_pure] using (congrArg Prod.snd this).symm
    have hfts := ftsSignM_spec h (skSeedOf sk) gd
    have hEnc := honest_correct_encodable r ftsS1 ftsCh ftsAuth
      (by rw [hfs1]; exact hfts.1) (by rw [hfch]; exact hfts.2.1) (by rw [hfch]; exact hfts.2.2.1)
      (by rw [hfau]; exact hfts.2.2.2.1) (by rw [hfau]; exact hfts.2.2.2.2.1)
      ctr0 ctr1 ctr2 ctr3 hctr0_lt hctr1_lt hctr2_lt hctr3_lt
      d0 d1 d2 d3 res0 res1 res2 res3
      (by rw [hres0_sv]; exact hL0.1) (by rw [hres0_sv]; exact hL0.2.1) (by rw [hres0_sv]; exact hL0.2.2.1)
      (fun x hx => by rw [hres0_def] at hx; exact hr0.2.1 x hx)
      (by rw [hres1_sv]; exact hL1.1) (by rw [hres1_sv]; exact hL1.2.1) (by rw [hres1_sv]; exact hL1.2.2.1)
      (fun x hx => by rw [hres1_def] at hx; exact hr1.2.1 x hx)
      (by rw [hres2_sv]; exact hL2.1) (by rw [hres2_sv]; exact hL2.2.1) (by rw [hres2_sv]; exact hL2.2.2.1)
      (fun x hx => by rw [hres2_def] at hx; exact hr2.2.1 x hx)
      (by rw [hr3_sv_eq]; exact hL3.1) (by rw [hr3_sv_eq]; exact hL3.2.1) (by rw [hr3_sv_eq]; exact hL3.2.2.1)
      (fun x hx => by rw [congrArg Prod.fst hr3_eq] at hx; exact hr3_sub.2.1 x hx)
      s1s oths auths ctrs hs1s hoths hauths hctrs
    rw [← hsg]
    exact honest_correct_core h msg pk
      (evalWithAnswerFn h (htSubtreeM (skSeedOf sk) 3 0 none none (htHeight 3) 0)).2.1 hkg'
      r gd (by rw [hr]; exact hdecHMsg)
      ch0 ftsS1 ftsCh ftsAuth
      (fun p hs1 hc hm => hfts.2.2.2.2.2 p (by rw [← hfs1]; exact hs1) (fun k => by rw [← hfch]; exact hc k) (fun k => by rw [← hfau]; exact hm k))
      tree0 leaf0 tree1 leaf1 tree2 leaf2 leaf3 rfl rfl rfl rfl rfl rfl htree3_zero rfl
      ctr0 ctr1 ctr2 ctr3
      d0 d1 d2 d3 res0 res1 res2 res3
      hdw0 hdw1 hdw2 (by rw [← htree3_zero]; exact hdw3)
      (evalWithAnswerFn h (htBuildLeafM (skSeedOf sk) 0 tree0 leaf0 none false)).1
      (evalWithAnswerFn h (htBuildLeafM (skSeedOf sk) 1 tree1 leaf1 none false)).1
      (evalWithAnswerFn h (htBuildLeafM (skSeedOf sk) 2 tree2 leaf2 none false)).1
      (evalWithAnswerFn h (htBuildLeafM (skSeedOf sk) 3 0 leaf3 none false)).1
      (by rw [hres0_sv]; exact hL0.1) (by rw [hres0_sv]; exact hL0.2.2.2) (by rw [hres0_def]; exact hr0.1)
      (fun p hmk => by rw [hres0_def]; exact climb_htTreeTopM h (skSeedOf sk) 0 tree0 leaf0 (by decide) d0 hd0v hleaf0_lt p (by simpa [← hres0_def] using hmk))
      (by rw [hres1_sv]; exact hL1.1) (by rw [hres1_sv]; exact hL1.2.2.2) (by rw [hres1_def]; exact hr1.1)
      (fun p hmk => by rw [hres1_def]; exact climb_htTreeTopM h (skSeedOf sk) 1 tree1 leaf1 (by decide) d1 hd1v hleaf1_lt p (by simpa [← hres1_def] using hmk))
      (by rw [hres2_sv]; exact hL2.1) (by rw [hres2_sv]; exact hL2.2.2.2) (by rw [hres2_def]; exact hr2.1)
      (fun p hmk => by rw [hres2_def]; exact climb_htTreeTopM h (skSeedOf sk) 2 tree2 leaf2 (by decide) d2 hd2v hleaf2_lt p (by simpa [← hres2_def] using hmk))
      (by rw [hr3_sv_eq]; exact hL3.1) (by rw [hr3_sv_eq]; exact hL3.2.2.2)
      (fun p hmk => by
        have hc3 := (climb_htSubtreeM h (skSeedOf sk) 3 0 leaf3 (by decide) d3 hd3v p (htHeight 3) 0 0 (by simp)
          (by simpa [Nat.one_mul] using lt_of_lt_of_le hleaf3_lt (by decide : htN 3 ≤ 2 ^ htHeight 3))
          (fun _ => hleaf3_lt) (by rw [← congrArg Prod.fst hr3_eq]; exact hmk) _ rfl).2.2 rfl (by decide)
        exact hc3.trans (congrArg Sum.inr (evalWithAnswerFn_htSubtreeM_rawRoot h (skSeedOf sk) 3 0 (some leaf3) (some d3) (htHeight 3) 0 (by decide))))
      s1s oths auths ctrs hs1s hoths hauths hctrs hEnc

end ShrincsGolfCandidate.Cubic3S.Scheme

import ShrincsGolfCandidate.M167_2832.SecExtractBgs

/-!
# `M167_2832` Backward Verifier Extraction — Part 2: Hypertree, `localize_forgery`, and `no_forgery_when_good` (`SecExtract.lean`)

Zero dependency on `Bgs4.Scheme`. Exports:
- `htChainM_backward`, `htVerifyChainsM_backward`, `htVerifyClimbM_backward`,
  `verifyHtLayerM_core_backward`, `verifyHtLayerM_lt3_backward`, `verifyHtLayerM_3_backward`
- `localize_forgery`
- `queriedOn`, `evalWithAnswerFn_congr_queriedOn`, `not_matchesSite_xor`,
  `decodeHWotsTarget_allOnes`, `trial_index_unique`, `no_forgery_when_good`.
-/

namespace ShrincsGolfCandidate.M167_2832.SecExtract

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.OccComplete (KnownList bgsCoveredList)
open ShrincsGolfCandidate.M167_2832.SecCircuit
open ShrincsGolfCandidate.M167_2832.SecFrame
open ShrincsGolfCandidate.M167_2832.SecHonest
open ShrincsGolfCandidate.M167_2832.SecDisclosed
open ShrincsGolfCandidate.M167_2832.Budgets (M167Sizes)
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-! ### 1. Hypertree Backward Extraction -/

theorem htChainM_backward {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRun h v sd sw)
    (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val)) (lf : Fin (2 ^ htHeight l.val))
    (ci : Fin (htL l.val)) :
    ∀ steps start (hst : start + steps ≤ htW l.val - 1) (nd : Node),
      evalWithAnswerFn h (htChainM l.val tr.val lf.val ci.val start steps nd) =
        labelNode v (htChainLabel l tr lf ci (start + steps) hst) →
      Disclosed sd sw (htChainLabel l tr lf ci (start + steps) hst) →
      nd = labelNode v (htChainLabel l tr lf ci start (by omega)) ∧
      Disclosed sd sw (htChainLabel l tr lf ci start (by omega)) := by
  intro steps
  induction steps with
  | zero =>
    intro start hst nd heq hdisc
    simp only [htChainM, evalWithAnswerFn_pure, Nat.add_zero] at heq hdisc ⊢
    exact ⟨heq, hdisc⟩
  | succ steps ih =>
    intro start hst nd heq hdisc
    simp only [htChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    have hadd : start + 1 + steps = start + (steps + 1) := by omega
    have hstepEq : evalWithAnswerFn h (htChainM l.val tr.val lf.val ci.val (start + 1) steps
        (chainRed start (h (wireF l.val tr.val lf.val ci.val start nd)))) =
        labelNode v (htChainLabel l tr lf ci (start + 1 + steps) (by omega)) := by
      rw [heq]; simp only [hadd]
    have hstepDisc : Disclosed sd sw (htChainLabel l tr lf ci (start + 1 + steps) (by omega)) := by
      simpa only [hadd] using hdisc
    obtain ⟨hmid, _⟩ := ih (start + 1) (by omega) _ hstepEq hstepDisc
    let site : Site := .htF l tr lf ci ⟨start, by omega⟩
    have hfr : frame (wireF l.val tr.val lf.val ci.val start nd) = some (site, [nd]) :=
      frame_siteQuery site [nd] rfl
    have hne : site ≠ topRootSite := by intro hc; dsimp only [site, topRootSite] at hc; cases hc
    have hmatch : matchesSite v site (h (wireF l.val tr.val lf.val ci.val start nd)) := by
      apply matchesSite_of_red hne
      dsimp only [site, siteRed, labelNode_inr]
      unfold chainRed htChainLabel at hmid
      simp only [labelNode_inr, siteRed] at hmid
      split_ifs at hmid ⊢ <;> exact hmid
    obtain ⟨hxs, hpd⟩ := hrun.circuitBind _ site [nd] hfr hmatch
    simp only [site, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
    exact ⟨hxs, hpd _ (by simp [site, parents])⟩

private def cntInRange (s1a s1b base len : Nat) : Nat :=
  (if base ≤ s1a ∧ s1a < base + len then 1 else 0) +
  (if base ≤ s1b ∧ s1b < base + len then 1 else 0)

private theorem cntInRange_le {s1a s1b : Nat} (hne : s1a ≠ s1b) (base len : Nat) :
    cntInRange s1a s1b base len ≤ len := by
  unfold cntInRange
  by_cases h0 : len = 0
  · subst h0; simp
  · by_cases h1 : len = 1
    · subst h1; split_ifs <;> omega
    · split_ifs <;> omega

private theorem step1Before_le {s1a s1b : Nat} (hne : s1a ≠ s1b) (c : Nat) :
    cntInRange s1a s1b 0 c ≤ c := cntInRange_le hne 0 c

theorem htVerifyChainsM_backward {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRun h v sd sw)
    (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val)) (lf : Fin (2 ^ htHeight l.val))
    (wdigs : WotsDigits) (hval : wotsValid l.val wdigs) (p : ParsedSig) (chainOff : Nat) :
    let s1a := step1Idx l.val wdigs
    let s1b := step1Idx2 l.val wdigs
    ∀ rem c off acc,
      c + rem = htL l.val →
      off = chainOff + (c - cntInRange s1a s1b 0 c) →
      evalWithAnswerFn h (htVerifyChainsM l.val tr.val lf.val s1a s1b chainOff wdigs p rem c off acc) =
        (List.finRange (htL l.val)).map (fun ci => labelNode v (htChainLabel l tr lf ci (htW l.val - 1) le_rfl)) →
      (∀ ci : Fin (htL l.val), Disclosed sd sw (htChainLabel l tr lf ci (htW l.val - 1) le_rfl)) →
      ∀ ci : Fin (htL l.val), c ≤ ci.val →
        let mid :=
          if ci.val = s1a then
            if hly : htStep1Off l.val < N_STEP1 then p.step1 ⟨htStep1Off l.val, hly⟩ else 0
          else if ci.val = s1b then
            if hly : htStep1Off l.val + 1 < N_STEP1 then p.step1 ⟨htStep1Off l.val + 1, hly⟩ else 0
          else if h : chainOff + (ci.val - cntInRange s1a s1b 0 ci.val) < N_CHAINS then
            p.chains ⟨chainOff + (ci.val - cntInRange s1a s1b 0 ci.val), h⟩ else 0
        mid = labelNode v (htChainLabel l tr lf ci ((htW l.val - 1) - wotsNat wdigs ci.val) (Nat.sub_le _ _)) ∧
        Disclosed sd sw (htChainLabel l tr lf ci ((htW l.val - 1) - wotsNat wdigs ci.val) (Nat.sub_le _ _)) := by
  dsimp only
  let s1a := step1Idx l.val wdigs
  let s1b := step1Idx2 l.val wdigs
  have hne : s1a ≠ s1b := step1Idx_ne_step1Idx2 l.val wdigs
  intro rem
  induction rem with
  | zero => intro c _ _ hcr _ _ _ ci hci; omega
  | succ rem ih =>
    intro c off acc hcr hoff heq hdisc
    have hcLt : c < htL l.val := by omega
    simp only [htVerifyChainsM, evalWithAnswerFn_bind] at heq
    let midC :=
      if c = s1a then
        if hly : htStep1Off l.val < N_STEP1 then p.step1 ⟨htStep1Off l.val, hly⟩ else 0
      else if c = s1b then
        if hly : htStep1Off l.val + 1 < N_STEP1 then p.step1 ⟨htStep1Off l.val + 1, hly⟩ else 0
      else if h : off < N_CHAINS then p.chains ⟨off, h⟩ else 0
    let off' := if c = s1a then off else if c = s1b then off else off + 1
    have hpairEq : (if c = s1a then (if hly : htStep1Off l.val < N_STEP1 then p.step1 ⟨htStep1Off l.val, hly⟩ else 0, off)
        else if c = s1b then (if hly : htStep1Off l.val + 1 < N_STEP1 then p.step1 ⟨htStep1Off l.val + 1, hly⟩ else 0, off)
        else (if h : off < N_CHAINS then p.chains ⟨off, h⟩ else 0, off + 1)) = (midC, off') := by
      dsimp only [midC, off']; split_ifs <;> simp
    rw [hpairEq] at heq
    have hoff' : off' = chainOff + ((c + 1) - cntInRange s1a s1b 0 (c + 1)) := by
      have hleC := step1Before_le hne c
      dsimp only [off']; rw [hoff]; unfold cntInRange at hleC ⊢
      by_cases ha : c = s1a
      · rw [if_pos ha]; split_ifs <;> omega
      · rw [if_neg ha]
        by_cases hb : c = s1b
        · rw [if_pos hb]; split_ifs <;> omega
        · rw [if_neg hb]; split_ifs <;> omega
    have hrest := ih (c + 1) off' _ (by omega) hoff' heq hdisc
    have hlenAll : ∀ r' c' o' a',
        (evalWithAnswerFn h (htVerifyChainsM l.val tr.val lf.val s1a s1b chainOff wdigs p r' c' o' a')).length =
          a'.length + r' := by
      intro r'; induction r' with
      | zero => intro _ _ a'; simp [htVerifyChainsM]
      | succ r' ihr =>
        intro c' o' a'; simp only [htVerifyChainsM, evalWithAnswerFn_bind, ihr]; simp; omega
    have hpref : ∀ r' c' o' a',
        (evalWithAnswerFn h (htVerifyChainsM l.val tr.val lf.val s1a s1b chainOff wdigs p r' c' o' a')).take a'.length =
          a'.reverse := by
      intro r'; induction r' with
      | zero => intro _ _ a'; simp [htVerifyChainsM]
      | succ r' ihr =>
        intro c' o' a'
        simp only [htVerifyChainsM, evalWithAnswerFn_bind]
        let pr := if c' = s1a then
            (if hly : htStep1Off l.val < N_STEP1 then p.step1 ⟨htStep1Off l.val, hly⟩ else 0, o')
          else if c' = s1b then
            (if hly : htStep1Off l.val + 1 < N_STEP1 then p.step1 ⟨htStep1Off l.val + 1, hly⟩ else 0, o')
          else
            (if h : o' < N_CHAINS then p.chains ⟨o', h⟩ else 0, o' + 1)
        let nxt := evalWithAnswerFn h (htChainM l.val tr.val lf.val c'
          ((htW l.val - 1) - wotsNat wdigs c') (wotsNat wdigs c') pr.1)
        have h1 := ihr (c' + 1) pr.2 (nxt :: a')
        have h2 := congrArg (List.take a'.length) h1
        rw [List.take_take, List.length_cons, Nat.min_eq_left (Nat.le_succ _)] at h2
        conv_rhs at h2 =>
          rw [List.reverse_cons, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
        exact h2
    have haccLen : acc.length = c := by
      have hl := congrArg List.length heq
      rw [hlenAll] at hl; simp at hl; omega
    have hendEq : evalWithAnswerFn h (htChainM l.val tr.val lf.val c
        ((htW l.val - 1) - wotsNat wdigs c) (wotsNat wdigs c) midC) =
        labelNode v (htChainLabel l tr lf ⟨c, hcLt⟩ (htW l.val - 1) le_rfl) := by
      let nxt := evalWithAnswerFn h (htChainM l.val tr.val lf.val c
        ((htW l.val - 1) - wotsNat wdigs c) (wotsNat wdigs c) midC)
      have htk := hpref rem (c + 1) off' (nxt :: acc)
      change (evalWithAnswerFn h (htVerifyChainsM l.val tr.val lf.val s1a s1b chainOff wdigs p rem (c + 1) off' (nxt :: acc))).take (nxt :: acc).length = (nxt :: acc).reverse at htk
      rw [heq] at htk
      have hgc := congrArg (fun xs => xs.getD c 0) htk
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at hgc
      rw [List.reverse_cons, List.getElem?_append_right (by simp [haccLen]),
          List.length_reverse, haccLen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hgc
      rw [List.getElem?_take_of_lt (by simp [haccLen]),
          List.getElem?_eq_getElem (by simp [hcLt]), Option.getD_some,
          List.getElem_map, List.getElem_finRange] at hgc
      exact hgc.symm
    have hdvLt : wotsNat wdigs c ≤ htW l.val - 1 := by
      have h22 : c < 22 := lt_of_lt_of_le hcLt (WotsCode.htL_le_22 l.val)
      have hw := hval.1 ⟨c, h22⟩
      simp only [wotsNat, h22, ↓reduceDIte]; omega
    have hsubAdd : (htW l.val - 1) - wotsNat wdigs c + wotsNat wdigs c = htW l.val - 1 :=
      Nat.sub_add_cancel hdvLt
    have hcBack := htChainM_backward hrun l tr lf ⟨c, hcLt⟩ (wotsNat wdigs c)
      ((htW l.val - 1) - wotsNat wdigs c) (by omega) midC
      (by simpa only [hsubAdd] using hendEq) (by simpa only [hsubAdd] using hdisc ⟨c, hcLt⟩)
    intro ci hci
    by_cases hEq : ci.val = c
    · have hciFin : ci = ⟨c, hcLt⟩ := Fin.ext hEq
      subst hciFin
      have hmidEq : (if c = s1a then
            if hly : htStep1Off l.val < N_STEP1 then p.step1 ⟨htStep1Off l.val, hly⟩ else 0
          else if c = s1b then
            if hly : htStep1Off l.val + 1 < N_STEP1 then p.step1 ⟨htStep1Off l.val + 1, hly⟩ else 0
          else if h : chainOff + (c - cntInRange s1a s1b 0 c) < N_CHAINS then
            p.chains ⟨chainOff + (c - cntInRange s1a s1b 0 c), h⟩ else 0) = midC := by
        dsimp only [midC]; rw [hoff]
      rw [hmidEq]; exact hcBack
    · exact hrest ci (by omega)

theorem htVerifyClimbM_backward {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRun h v sd sw)
    (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val)) (authList : List Node)
    (lf : Fin (2 ^ htHeight l.val)) :
    ∀ rem k (hkr : k + rem < htHeight l.val) (cur : Node) (lastRaw : BitVec 256),
      (evalWithAnswerFn h (htVerifyClimbM l.val tr.val authList rem k (lf.val / 2 ^ k) cur lastRaw)).1 =
        labelNode v (.inr (htTreeLabel l tr (k + rem) (lf.val / 2 ^ (k + rem)) (Nat.le_of_lt hkr) (by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hkr)]; exact lf.isLt))) →
      Disclosed sd sw (.inr (htTreeLabel l tr (k + rem) (lf.val / 2 ^ (k + rem)) (Nat.le_of_lt hkr) (by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hkr)]; exact lf.isLt))) →
      cur = labelNode v (.inr (htTreeLabel l tr k (lf.val / 2 ^ k) (by omega) (by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]; exact lf.isLt))) ∧
      Disclosed sd sw (.inr (htTreeLabel l tr k (lf.val / 2 ^ k) (by omega) (by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]; exact lf.isLt))) ∧
      ∀ j (hj : j < rem),
        authList.getD (k + j) 0 = labelNode v (.inr (htTreeLabel l tr (k + j)
          (siblingIdx (lf.val / 2 ^ (k + j))) (by omega) (by
            have hlt : lf.val / 2 ^ (k + j) < 2 ^ (htHeight l.val - (k + j)) := by
              rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]; exact lf.isLt
            exact siblingIdx_lt_pow (by omega) hlt))) := by
  intro rem
  induction rem with
  | zero =>
    intro k hkr cur lastRaw heq hdisc
    simp only [htVerifyClimbM, evalWithAnswerFn_pure, Nat.add_zero] at heq hdisc ⊢
    exact ⟨heq, hdisc, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ rem ih =>
    intro k hkr cur lastRaw heq hdisc
    have hkLt : k < htHeight l.val := by omega
    have hdiv : (lf.val / 2 ^ k) / 2 = lf.val / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    simp only [htVerifyClimbM, evalWithAnswerFn_bind, evalWithAnswerFn_htNodeHashM] at heq
    rw [hdiv] at heq
    have hadd : k + 1 + rem = k + (rem + 1) := by omega
    have htlCongr : ∀ {a b : Nat} (ha : a ≤ htHeight l.val) (hb : b ≤ htHeight l.val)
        {ia ib : Nat} (hia : ia < 2 ^ (htHeight l.val - a)) (hib : ib < 2 ^ (htHeight l.val - b)),
        a = b → ia = ib → htTreeLabel l tr a ia ha hia = htTreeLabel l tr b ib hb hib := by
      rintro a _ _ _ ia _ _ _ rfl rfl; rfl
    have heq' : (evalWithAnswerFn h (htVerifyClimbM l.val tr.val authList rem (k + 1) (lf.val / 2 ^ (k + 1))
        (merkleNodeOf (htNodeExtra l.val k) (htNodeVal h l.val tr.val (lf.val / 2 ^ (k + 1)) k
          (if (lf.val / 2 ^ k) % 2 = 0 then cur else authList.getD k 0)
          (if (lf.val / 2 ^ k) % 2 = 0 then authList.getD k 0 else cur)))
        (htNodeVal h l.val tr.val (lf.val / 2 ^ (k + 1)) k
          (if (lf.val / 2 ^ k) % 2 = 0 then cur else authList.getD k 0)
          (if (lf.val / 2 ^ k) % 2 = 0 then authList.getD k 0 else cur)))).1 =
        labelNode v (.inr (htTreeLabel l tr (k + 1 + rem) (lf.val / 2 ^ (k + 1 + rem)) (by omega) (by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]; exact lf.isLt))) := by
      rw [heq]; exact congrArg (fun s => labelNode v (.inr s)) (htlCongr _ _ _ _ hadd.symm (by rw [hadd]))
    have hdisc' : Disclosed sd sw (.inr (htTreeLabel l tr (k + 1 + rem) (lf.val / 2 ^ (k + 1 + rem)) (by omega) (by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]; exact lf.isLt))) := by
      rwa [htlCongr _ _ _ _ hadd (by rw [hadd])]
    obtain ⟨hnxtEq, hnxtDisc, hrest⟩ := ih (k + 1) (by omega) _ _ heq' hdisc'
    let sib := authList.getD k 0
    let left := if (lf.val / 2 ^ k) % 2 = 0 then cur else sib
    let right := if (lf.val / 2 ^ k) % 2 = 0 then sib else cur
    have hidxLt : lf.val / 2 ^ (k + 1) < 2 ^ (htHeight l.val - 1 - k) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show htHeight l.val - 1 - k + (k + 1) = htHeight l.val by omega]
      exact lf.isLt
    have hidxLt' : lf.val / 2 ^ (k + 1) < 2 ^ (htHeight l.val - (k + 1)) := by
      simpa only [show htHeight l.val - (k + 1) = htHeight l.val - 1 - k by omega] using hidxLt
    let site : Site := .htH l tr ⟨k, hkLt⟩ ⟨lf.val / 2 ^ (k + 1), hidxLt⟩
    have hsiteEq : htTreeLabel l tr (k + 1) (lf.val / 2 ^ (k + 1)) (by omega) hidxLt' = site := rfl
    rw [hsiteEq] at hnxtEq
    have hfr : frame (wireH l.val tr.val (lf.val / 2 ^ (k + 1)) k left right) = some (site, [left, right]) :=
      frame_siteQuery site [left, right] rfl
    have hne : site ≠ topRootSite := by
      intro hc
      have hl3 : l.val = 3 := by
        have := congrArg (fun s => match s with | .htH l' _ _ _ => l'.val | _ => 0) hc
        simpa [site, topRootSite] using this
      have hk8 : k = 8 := by
        have := congrArg (fun s => match s with | .htH _ _ hh _ => hh.val | _ => 0) hc
        simpa [site, topRootSite] using this
      have hht3 : htHeight l.val = 9 := by rw [hl3]; rfl
      omega
    have hmatch : matchesSite v site (htNodeVal h l.val tr.val (lf.val / 2 ^ (k + 1)) k left right) := by
      apply matchesSite_of_red hne
      change merkleNodeOf (htNodeExtra l.val k) _ = labelNode v (.inr site)
      exact hnxtEq
    obtain ⟨hxs, hpd⟩ := hrun.circuitBind _ site [left, right] hfr hmatch
    have h21 : 2 * (lf.val / 2 ^ (k + 1)) + 1 < 2 ^ (htHeight l.val - k) := by
      have haux : ∀ a b : Nat, a < b → 2 * a + 1 < 2 * b := by omega
      rw [show htHeight l.val - k = (htHeight l.val - 1 - k) + 1 by omega, pow_succ' 2 (htHeight l.val - 1 - k)]
      exact haux _ _ hidxLt
    have hp0 := hpd (.inr (htTreeLabel l tr k (2 * (lf.val / 2 ^ (k + 1))) (by omega) (Nat.lt_of_succ_lt h21)))
      (by simp [site, parents])
    have hp1 := hpd (.inr (htTreeLabel l tr k (2 * (lf.val / 2 ^ (k + 1)) + 1) (by omega) h21))
      (by simp [site, parents])
    simp only [site, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
    have h2m : 2 * (lf.val / 2 ^ (k + 1)) = 2 * ((lf.val / 2 ^ k) / 2) := by rw [← hdiv]
    have hlfKLt : lf.val / 2 ^ k < 2 ^ (htHeight l.val - k) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]; exact lf.isLt
    have hsibKLt : siblingIdx (lf.val / 2 ^ k) < 2 ^ (htHeight l.val - k) := siblingIdx_lt_pow (by omega) hlfKLt
    have hpair : (cur = labelNode v (.inr (htTreeLabel l tr k (lf.val / 2 ^ k) (by omega) hlfKLt)) ∧
        Disclosed sd sw (.inr (htTreeLabel l tr k (lf.val / 2 ^ k) (by omega) hlfKLt))) ∧
      sib = labelNode v (.inr (htTreeLabel l tr k (siblingIdx (lf.val / 2 ^ k)) (by omega) hsibKLt)) := by
      by_cases hev : (lf.val / 2 ^ k) % 2 = 0
      · have h0 : 2 * (lf.val / 2 ^ (k + 1)) = lf.val / 2 ^ k := by omega
        have h1 : 2 * (lf.val / 2 ^ (k + 1)) + 1 = siblingIdx (lf.val / 2 ^ k) := by rw [siblingIdx_eq_ite, if_pos hev]; omega
        have hL : left = cur := by simp [left, hev]
        have hR : right = sib := by simp [right, hev]
        rw [hL, hR] at hxs
        rw [htlCongr _ (Nat.le_of_lt hkLt) _ hlfKLt rfl h0, htlCongr _ (Nat.le_of_lt hkLt) _ hsibKLt rfl h1] at hxs
        rw [htlCongr _ (Nat.le_of_lt hkLt) _ hlfKLt rfl h0] at hp0
        exact ⟨⟨hxs.1, hp0⟩, hxs.2⟩
      · have h0 : 2 * (lf.val / 2 ^ (k + 1)) = siblingIdx (lf.val / 2 ^ k) := by rw [siblingIdx_eq_ite, if_neg hev]; omega
        have h1 : 2 * (lf.val / 2 ^ (k + 1)) + 1 = lf.val / 2 ^ k := by omega
        have hL : left = sib := by simp [left, hev]
        have hR : right = cur := by simp [right, hev]
        rw [hL, hR] at hxs
        rw [htlCongr _ (Nat.le_of_lt hkLt) _ hsibKLt rfl h0, htlCongr _ (Nat.le_of_lt hkLt) _ hlfKLt rfl h1] at hxs
        rw [htlCongr _ (Nat.le_of_lt hkLt) _ hlfKLt rfl h1] at hp1
        exact ⟨⟨hxs.2, hp1⟩, hxs.1⟩
    refine ⟨hpair.1.1, hpair.1.2, ?_⟩
    intro j hj
    cases j with
    | zero => simpa only [Nat.add_zero] using hpair.2
    | succ j' =>
      simpa only [show k + (j' + 1) = k + 1 + j' by omega] using hrest j' (by omega)

/-- Extract the top L3 root step (`k = 8` of `htVerifyClimbM 3 0`) from `pkRootOf finalRaw = pkRootOf (v.av topRootSite)`. -/
private theorem htVerifyClimbM_l3_top {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRun h v sd sw) (authList : List Node)
    (lf3 : Fin (2 ^ htHeight 3)) (leafM : Node)
    (hpk : pkRootOf (evalWithAnswerFn h (htVerifyClimbM 3 0 authList 9 0 lf3.val leafM 0)).2 =
      pkRootOf (v.av topRootSite)) :
    leafM = labelNode v (.inr (.htLeaf ⟨3, by decide⟩ ⟨0, by decide⟩ lf3)) ∧
    Disclosed sd sw (.inr (.htLeaf ⟨3, by decide⟩ ⟨0, by decide⟩ lf3)) ∧
    authList.getD 0 0 = labelNode v (.inr (.htLeaf ⟨3, by decide⟩ ⟨0, by decide⟩
      ⟨siblingIdx lf3.val, siblingIdx_lt_pow (by decide) lf3.isLt⟩)) ∧
    (∀ j : Fin 7, authList.getD (j.val + 1) 0 = labelNode v (.inr (htTreeLabel ⟨3, by decide⟩ ⟨0, by decide⟩
      (j.val + 1) (siblingIdx (lf3.val / 2 ^ (j.val + 1))) (by have := j.isLt; simp [htHeight]; omega)
      (htMidSib_lt (l := 3) (by decide) lf3.isLt (by simp [htMidAuthLen]))))) ∧
    authList.getD 8 0 = (if lf3.val / 256 = 0 then labelNode v (.inr l3Top1Site) else labelNode v (.inr l3Top0Site)) := by
  have hsplit : ∀ (rem : Nat) (k idx : Nat) (cur : Node) (lr : BitVec 256),
      evalWithAnswerFn h (htVerifyClimbM 3 0 authList (rem + 1) k idx cur lr) =
        let c' := (evalWithAnswerFn h (htVerifyClimbM 3 0 authList rem k idx cur lr)).1
        let idx' := idx / 2 ^ rem
        let sib := authList.getD (k + rem) 0
        let left := if idx' % 2 = 0 then c' else sib
        let right := if idx' % 2 = 0 then sib else c'
        let hv := htNodeVal h 3 0 (idx' / 2) (k + rem) left right
        (merkleNodeOf (htNodeExtra 3 (k + rem)) hv, hv) := by
    intro rem; induction rem with
    | zero =>
      intro k idx cur lr
      dsimp only
      rw [pow_zero, Nat.div_one]
      simp only [htVerifyClimbM, evalWithAnswerFn_bind, evalWithAnswerFn_htNodeHashM, evalWithAnswerFn_pure, Nat.add_zero]
    | succ rem ih =>
      intro k idx cur lr
      let sib0 := authList.getD k 0
      let left0 := if idx % 2 = 0 then cur else sib0
      let right0 := if idx % 2 = 0 then sib0 else cur
      let hv0 := htNodeVal h 3 0 (idx / 2) k left0 right0
      have hstep : ∀ n, evalWithAnswerFn h (htVerifyClimbM 3 0 authList (n + 1) k idx cur lr) =
          evalWithAnswerFn h (htVerifyClimbM 3 0 authList n (k + 1) (idx / 2) (merkleNodeOf (htNodeExtra 3 k) hv0) hv0) := by
        intro n; simp only [htVerifyClimbM, evalWithAnswerFn_bind, evalWithAnswerFn_htNodeHashM]; rfl
      rw [hstep (rem + 1), ih (k + 1) (idx / 2) (merkleNodeOf (htNodeExtra 3 k) hv0) hv0, hstep rem]
      dsimp only
      have hdiv1 : idx / 2 / 2 ^ rem = idx / 2 ^ (rem + 1) := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
      rw [hdiv1, show k + 1 + rem = k + (rem + 1) by omega]
  have hsp8 := hsplit 8 0 lf3.val leafM 0
  rw [hsp8] at hpk; dsimp only at hpk
  let cur8 := (evalWithAnswerFn h (htVerifyClimbM 3 0 authList 8 0 lf3.val leafM 0)).1
  let sib8 := authList.getD 8 0
  have hdiv256 : lf3.val / 2 ^ 8 / 2 = 0 := by have := lf3.isLt; simp [htHeight] at this; omega
  let left8 := if (lf3.val / 2 ^ 8) % 2 = 0 then cur8 else sib8
  let right8 := if (lf3.val / 2 ^ 8) % 2 = 0 then sib8 else cur8
  have hfr : frame (wireH 3 0 0 8 left8 right8) = some (topRootSite, [left8, right8]) :=
    frame_siteQuery topRootSite [left8, right8] rfl
  have hmatch : matchesSite v topRootSite (h (wireH 3 0 0 8 left8 right8)) := by
    unfold matchesSite; rw [if_pos rfl]
    rw [hdiv256, Nat.zero_add] at hpk
    exact hpk
  obtain ⟨hxs, _⟩ := hrun.circuitBind _ topRootSite [left8, right8] hfr hmatch
  simp only [topRootSite, parents, htTreeLabel, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
  have hbit : lf3.val / 256 = 0 ∨ lf3.val / 256 = 1 := by have := lf3.isLt; simp [htHeight] at this; omega
  have hcur8 : cur8 = labelNode v (.inr (htTreeLabel ⟨3, by decide⟩ ⟨0, by decide⟩ 8 (lf3.val / 2 ^ 8) (by decide)
      (by have := lf3.isLt; simp [htHeight] at this ⊢; omega))) ∧
      Disclosed sd sw (.inr (htTreeLabel ⟨3, by decide⟩ ⟨0, by decide⟩ 8 (lf3.val / 2 ^ 8) (by decide)
      (by have := lf3.isLt; simp [htHeight] at this ⊢; omega))) ∧
      sib8 = if lf3.val / 256 = 0 then labelNode v (.inr l3Top1Site) else labelNode v (.inr l3Top0Site) := by
    rcases hbit with hb0 | hb1
    · have hmod : (lf3.val / 2 ^ 8) % 2 = 0 := by change (lf3.val / 256) % 2 = 0; rw [hb0]
      have hL : left8 = cur8 := by change (if (lf3.val / 2 ^ 8) % 2 = 0 then cur8 else sib8) = cur8; rw [if_pos hmod]
      have hR : right8 = sib8 := by change (if (lf3.val / 2 ^ 8) % 2 = 0 then sib8 else cur8) = sib8; rw [if_pos hmod]
      rw [hL, hR] at hxs
      have h8Eq : htTreeLabel ⟨3, by decide⟩ ⟨0, by decide⟩ 8 (lf3.val / 2 ^ 8) (by decide)
          (by have := lf3.isLt; simp [htHeight] at this ⊢; omega) = l3Top0Site := by
        unfold htTreeLabel l3Top0Site; dsimp only
        congr 1; exact Fin.ext (by change lf3.val / 256 = 0; exact hb0)
      rw [h8Eq, if_pos hb0]
      exact ⟨hxs.1, disclosed_l3Top0Site sd sw, hxs.2⟩
    · have hmod : (lf3.val / 2 ^ 8) % 2 ≠ 0 := by change (lf3.val / 256) % 2 ≠ 0; rw [hb1]; decide
      have hL : left8 = sib8 := by change (if (lf3.val / 2 ^ 8) % 2 = 0 then cur8 else sib8) = sib8; rw [if_neg hmod]
      have hR : right8 = cur8 := by change (if (lf3.val / 2 ^ 8) % 2 = 0 then sib8 else cur8) = cur8; rw [if_neg hmod]
      rw [hL, hR] at hxs
      have h8Eq : htTreeLabel ⟨3, by decide⟩ ⟨0, by decide⟩ 8 (lf3.val / 2 ^ 8) (by decide)
          (by have := lf3.isLt; simp [htHeight] at this ⊢; omega) = l3Top1Site := by
        unfold htTreeLabel l3Top1Site; dsimp only
        congr 1; exact Fin.ext (by change lf3.val / 256 = 1; exact hb1)
      rw [h8Eq, if_neg (by omega)]
      exact ⟨hxs.2, disclosed_l3Top1Site sd sw, hxs.1⟩
  have hcl := htVerifyClimbM_backward hrun ⟨3, by decide⟩ ⟨0, by decide⟩ authList lf3 8 0 (by decide) leafM 0
    (by simpa only [pow_zero, Nat.div_one, Nat.zero_add] using hcur8.1)
    (by simpa only [Nat.zero_add] using hcur8.2.1)
  have hlf0 : htTreeLabel ⟨3, by decide⟩ ⟨0, by decide⟩ 0 (lf3.val / 2 ^ 0) (by decide)
      (by rw [pow_zero, Nat.div_one]; exact lf3.isLt) = .htLeaf ⟨3, by decide⟩ ⟨0, by decide⟩ lf3 := by
    unfold htTreeLabel; dsimp only; congr 1; exact Fin.ext (by simp)
  rw [hlf0] at hcl
  refine ⟨hcl.1, hcl.2.1, ?_, ?_, hcur8.2.2⟩
  · have h0 := hcl.2.2 0 (by decide)
    change authList.getD 0 0 = labelNode v (.inr (htTreeLabel ⟨3, by decide⟩ ⟨0, by decide⟩ 0 (siblingIdx (lf3.val / 2 ^ 0)) (by decide) _)) at h0
    rw [h0]; congr 1; congr 1
    unfold htTreeLabel; dsimp only; congr 1; exact Fin.ext (by simp)
  · intro j
    simpa only [Nat.zero_add] using hcl.2.2 (j.val + 1) (by have := j.isLt; omega)

private theorem filterMap_zipIdx_eq_map {s1a s1b : Nat} (hne : s1a ≠ s1b)
    (f : Nat → Node) : ∀ (xs : List Node) (base off : Nat),
    (∀ k < xs.length, base + k ≠ s1a → base + k ≠ s1b →
      f (off + (k - cntInRange s1a s1b base k)) = xs.getD k 0) →
    (xs.zipIdx base).filterMap (fun (nd, c) => if c = s1a ∨ c = s1b then none else some nd) =
      (List.range (xs.length - cntInRange s1a s1b base xs.length)).map (fun i => f (off + i)) := by
  intro xs
  induction xs with
  | nil => intro base off _; simp [cntInRange]
  | cons a tl ih =>
    intro base off hspec
    simp only [List.zipIdx_cons, List.filterMap_cons, List.length_cons]
    by_cases hbase : base = s1a ∨ base = s1b
    · rw [if_pos hbase]
      have hcnt : cntInRange s1a s1b base (tl.length + 1) =
          1 + cntInRange s1a s1b (base + 1) tl.length := by
        unfold cntInRange; rcases hbase with rfl | rfl <;> (split_ifs <;> omega)
      rw [hcnt, show tl.length + 1 - (1 + cntInRange s1a s1b (base + 1) tl.length) =
          tl.length - cntInRange s1a s1b (base + 1) tl.length by omega]
      apply ih (base + 1) off
      intro k hk hka hkb
      have hk1 := hspec (k + 1) (by simp; omega) (by omega) (by omega)
      have hcntK : cntInRange s1a s1b base (k + 1) = 1 + cntInRange s1a s1b (base + 1) k := by
        unfold cntInRange; rcases hbase with rfl | rfl <;> (split_ifs <;> omega)
      rw [hcntK, show k + 1 - (1 + cntInRange s1a s1b (base + 1) k) =
          k - cntInRange s1a s1b (base + 1) k by omega] at hk1
      simpa using hk1
    · rw [if_neg hbase]
      have hneA : base ≠ s1a := fun h => hbase (Or.inl h)
      have hneB : base ≠ s1b := fun h => hbase (Or.inr h)
      have hcnt : cntInRange s1a s1b base (tl.length + 1) =
          cntInRange s1a s1b (base + 1) tl.length := by
        unfold cntInRange; split_ifs <;> omega
      have hle : cntInRange s1a s1b (base + 1) tl.length ≤ tl.length :=
        cntInRange_le hne (base + 1) tl.length
      rw [hcnt, show tl.length + 1 - cntInRange s1a s1b (base + 1) tl.length =
          (tl.length - cntInRange s1a s1b (base + 1) tl.length) + 1 by omega,
          List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg₂ List.cons ?_ ?_
      · have h0 := hspec 0 (by simp) (by omega) (by omega)
        have hcnt0 : cntInRange s1a s1b base 0 = 0 := by unfold cntInRange; split_ifs <;> omega
        rw [hcnt0] at h0
        simpa using h0.symm
      · rw [ih (base + 1) (off + 1)]
        · apply List.map_congr_left; intro i _; dsimp only [Function.comp_def]; congr 1; omega
        · intro k hk hka hkb
          have hk1 := hspec (k + 1) (by simp; omega) (by omega) (by omega)
          have hcntK : cntInRange s1a s1b base (k + 1) = cntInRange s1a s1b (base + 1) k := by
            unfold cntInRange; split_ifs <;> omega
          have hleK : cntInRange s1a s1b (base + 1) k ≤ k := cntInRange_le hne (base + 1) k
          rw [hcntK, show off + (k + 1 - cntInRange s1a s1b (base + 1) k) =
              off + 1 + (k - cntInRange s1a s1b (base + 1) k) by omega] at hk1
          simpa using hk1

private theorem splitStep1Chain_of_extract {ly : Nat} {wdigs : WotsDigits}
    (p : ParsedSig) (hs1Off : htStep1Off ly + htC ly ≤ N_STEP1)
    (chs : List Node) (hlen : chs.length = htL ly)
    (heq : ∀ ci : Fin (htL ly),
      (if ci.val = step1Idx ly wdigs then
         if hly : htStep1Off ly < N_STEP1 then p.step1 ⟨htStep1Off ly, hly⟩ else 0
       else if ci.val = step1Idx2 ly wdigs then
         if hly : htStep1Off ly + 1 < N_STEP1 then p.step1 ⟨htStep1Off ly + 1, hly⟩ else 0
       else if h : htChainOff ly + (ci.val - cntInRange (step1Idx ly wdigs) (step1Idx2 ly wdigs) 0 ci.val) < N_CHAINS then
         p.chains ⟨htChainOff ly + (ci.val - cntInRange (step1Idx ly wdigs) (step1Idx2 ly wdigs) 0 ci.val), h⟩ else 0) =
      chs.getD ci.val 0) :
    sliceStep1 p (htStep1Off ly) (htC ly) = (splitStep1Chain ly wdigs chs).1 ∧
    sliceChains p (htChainOff ly) (htL ly - htC ly) = (splitStep1Chain ly wdigs chs).2 := by
  let s1a := step1Idx ly wdigs
  let s1b := step1Idx2 ly wdigs
  have hs1aLt : s1a < htL ly := step1Idx_lt ly wdigs
  have hne : s1a ≠ s1b := step1Idx_ne_step1Idx2 ly wdigs
  have h1 : sliceStep1 p (htStep1Off ly) (htC ly) = (splitStep1Chain ly wdigs chs).1 := by
    have ha := heq ⟨s1a, hs1aLt⟩
    dsimp only at ha
    rw [if_pos (rfl : s1a = step1Idx ly wdigs)] at ha
    rcases htC_eq_one_or_two ly with hC | hC
    · unfold sliceStep1 splitStep1Chain; dsimp only
      rw [hC, if_neg (by decide : (1 : Nat) ≠ 2)]
      simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero]
      exact congrArg (· :: []) ha
    · have hs1bLt : s1b < htL ly := step1Idx2_lt ly wdigs hC
      have hb := heq ⟨s1b, hs1bLt⟩
      dsimp only at hb
      rw [if_neg hne.symm, if_pos (rfl : s1b = step1Idx2 ly wdigs)] at hb
      unfold sliceStep1 splitStep1Chain; dsimp only
      rw [hC, if_pos rfl]
      simp only [show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil, Nat.add_zero]
      exact congrArg₂ List.cons ha (congrArg (· :: []) hb)
  have h2 : sliceChains p (htChainOff ly) (htL ly - htC ly) = (splitStep1Chain ly wdigs chs).2 := by
    unfold splitStep1Chain; dsimp only
    have hcntTot : cntInRange s1a s1b 0 chs.length = htC ly := by
      rw [hlen]; unfold cntInRange
      rcases htC_eq_one_or_two ly with hC | hC
      · have hs1bEq : s1b = htL ly := step1Idx2_eq_htL ly wdigs (by omega)
        rw [hC, hs1bEq]; simp [hs1aLt]
      · have hs1bLt : s1b < htL ly := step1Idx2_lt ly wdigs hC
        rw [hC]; simp [hs1aLt, hs1bLt]
    have hfm := filterMap_zipIdx_eq_map hne
      (fun idx => if h : idx < N_CHAINS then p.chains ⟨idx, h⟩ else 0)
      chs 0 (htChainOff ly) (fun k hk hka hkb => by
        have hk' : k < htL ly := by omega
        have hci := heq ⟨k, hk'⟩
        simp only [Nat.zero_add] at hka hkb
        simp only [show ¬ (k = step1Idx ly wdigs) from hka, show ¬ (k = step1Idx2 ly wdigs) from hkb,
          ↓reduceIte] at hci
        exact hci)
    rw [hfm, hcntTot, hlen]; rfl
  exact ⟨h1, h2⟩

/-- Extract one verified HT layer `l : Fin D_LAYERS` from its leaf node and auth path. -/
theorem verifyHtLayerM_core_backward {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRun h v sd sw) (gd : GoodDigest) (p : ParsedSig)
    (hpEnc : Encodable p) (l : Fin D_LAYERS) (curLeft curRight : Node)
    {wdigs : WotsDigits} {tDec : Nat} {auth0 : Node}
    (hdecW : decodeHWotsCarry l.val (h (wireHWots l.val (htTree l.val gd.posNat) (gd.htLeafAt l.val) (p.rHt l) curLeft curRight)) = some (wdigs, tDec))
    (hrec0 : auth0Reconstruct l.val (p.auth0Rem l) tDec = some auth0)
    (hleafEq : merkleNodeOf (htLeafExtra l.val) (htLeafVal h l.val (htTree l.val gd.posNat) (gd.htLeafAt l.val)
        (evalWithAnswerFn h (htVerifyChainsM l.val (htTree l.val gd.posNat) (gd.htLeafAt l.val)
          (step1Idx l.val wdigs) (step1Idx2 l.val wdigs) (htChainOff l.val) wdigs p (htL l.val) 0 (htChainOff l.val) []))) =
      labelNode v (.inr (.htLeaf l (wotsLeafOfPos l (htPosToFin gd.htPos)).tree (wotsLeafOfPos l (htPosToFin gd.htPos)).leaf)))
    (hauth0Eq : auth0 = labelNode v (.inr (auth0Site (wotsLeafOfPos l (htPosToFin gd.htPos))))) :
    let pos := htPosToFin gd.htPos
    let wl := wotsLeafOfPos l pos
    ∃ ctr0,
      sw wl = some (ctr0, wdigs) ∧
      p.rHt l = ctr0 ∧
      (curLeft, curRight) = honestMsgPair v wl ∧
      p.auth0Rem l = (auth0Strip l.val (labelNode v (.inr (auth0Site wl)))).1 ∧
      sliceStep1 p (htStep1Off l.val) (htC l.val) = canonicalHtStep1 v pos l wdigs ∧
      sliceChains p (htChainOff l.val) (htL l.val - htC l.val) = canonicalHtRestChains v pos l wdigs := by
  dsimp only
  let pos := htPosToFin gd.htPos
  let wl := wotsLeafOfPos l pos
  have hlfEq : gd.htLeafAt l.val = wl.leaf.val := gd_htLeafAt_eq_htLeaf gd l.isLt
  have htrEq : htTree l.val gd.posNat = wl.tree.val := rfl
  have hlfN : wl.leaf.val < htN l.val := by rw [← hlfEq]; exact gd_htLeafAt_lt gd l.isLt
  have hvalX : wotsValidX l.val wdigs := decodeHWotsCarry_validX hdecW
  let ends := evalWithAnswerFn h (htVerifyChainsM l.val wl.tree.val wl.leaf.val
    (step1Idx l.val wdigs) (step1Idx2 l.val wdigs) (htChainOff l.val) wdigs p (htL l.val) 0 (htChainOff l.val) [])
  have hlenEnds : ends.length = htL l.val := by
    have hl : ∀ r' c' o' a',
        (evalWithAnswerFn h (htVerifyChainsM l.val wl.tree.val wl.leaf.val
          (step1Idx l.val wdigs) (step1Idx2 l.val wdigs) (htChainOff l.val) wdigs p r' c' o' a')).length = a'.length + r' := by
      intro r'; induction r' with
      | zero => intro _ _ a'; simp [htVerifyChainsM]
      | succ r' ihr => intro c' o' a'; simp only [htVerifyChainsM, evalWithAnswerFn_bind, ihr]; simp; omega
    simpa [ends] using hl (htL l.val) 0 (htChainOff l.val) []
  let leafSite : Site := .htLeaf l wl.tree wl.leaf
  have hfr : frame (wireWotsLeaf l.val wl.tree.val wl.leaf.val ends) = some (leafSite, ends) := by
    have := frame_siteQuery leafSite ends (by simp [leafSite, parents, hlfN, hlenEnds])
    simpa only [leafSite, siteQuery, hlfN, ↓reduceIte] using this
  have hne : leafSite ≠ topRootSite := by intro hc; dsimp only [leafSite, topRootSite] at hc; cases hc
  have hmatch : matchesSite v leafSite (htLeafVal h l.val wl.tree.val wl.leaf.val ends) := by
    apply matchesSite_of_red hne
    change merkleNodeOf (htLeafExtra l.val) _ = labelNode v (.inr leafSite)
    rw [hlfEq, htrEq] at hleafEq
    exact hleafEq
  obtain ⟨hxs, hpd⟩ := hrun.circuitBind _ leafSite ends hfr hmatch
  have hendsEq : ends = (List.finRange (htL l.val)).map (fun ci => labelNode v (htChainLabel l wl.tree wl.leaf ci (htW l.val - 1) le_rfl)) := by
    simpa only [leafSite, parents, if_pos hlfN, List.map_map, Function.comp_def] using hxs
  have hdiscAll : ∀ ci : Fin (htL l.val), Disclosed sd sw (htChainLabel l wl.tree wl.leaf ci (htW l.val - 1) le_rfl) :=
    fun ci => hpd _ (by simp only [leafSite, parents, if_pos hlfN, List.mem_map]; exact ⟨ci, List.mem_finRange _, rfl⟩)
  have hchBack := htVerifyChainsM_backward hrun l wl.tree wl.leaf wdigs hvalX.1 p (htChainOff l.val)
    (htL l.val) 0 (htChainOff l.val) [] (Nat.zero_add _) (by simp [cntInRange]) hendsEq hdiscAll
  have hci0 : 0 < htL l.val := htL_pos l.val
  obtain ⟨ctr0, cw0, hsw0, _⟩ := disclosed_htChainLabel wl ⟨0, hci0⟩ _ _ (hchBack ⟨0, hci0⟩ (Nat.zero_le _)).2
  have hle : ∀ ci : Fin (htL l.val), wotsNat wdigs ci.val ≤ wotsNat cw0 ci.val := by
    intro ci
    obtain ⟨ctr', cw', hsw', hle'⟩ := disclosed_htChainLabel wl ci _ _ (hchBack ci (Nat.zero_le _)).2
    rw [hsw0] at hsw'; injection hsw' with hp; have hcw : cw0 = cw' := (Prod.mk.inj hp).2; subst hcw
    have h22 : ci.val < 22 := lt_of_lt_of_le ci.isLt (WotsCode.htL_le_22 l.val)
    have hvalid0 : wotsValid l.val cw0 := (hrun.signedWotsValid wl ctr0 cw0 hsw0).1
    have hw1 : wotsNat wdigs ci.val ≤ htW l.val - 1 := by
      have := hvalX.1.1 ⟨ci.val, h22⟩; simp only [wotsNat, h22, ↓reduceDIte]; omega
    have hw2 : wotsNat cw0 ci.val ≤ htW l.val - 1 := by
      have := hvalid0.1 ⟨ci.val, h22⟩; simp only [wotsNat, h22, ↓reduceDIte]; omega
    dsimp only [wl, wotsLeafOfPos] at hle'; omega
  have hwdEq : wdigs = cw0 := wotsDigits_eq_of_le_and_sum_eq hvalX.1 (hrun.signedWotsValid wl ctr0 cw0 hsw0).1 hle
  subst hwdEq
  have htLt : tDec < htCarryT l.val := decodeHWotsCarry_carry_lt hdecW
  obtain ⟨hremEq, hcarryEq⟩ := auth0Reconstruct_strip_eq htLt hrec0
  rw [hauth0Eq] at hremEq hcarryEq
  have hdecTgt : decodeHWotsTarget l.val (auth0CarryOf v wl)
      (h (wireHWots l.val wl.tree.val wl.leaf.val (p.rHt l) curLeft curRight)) = some wdigs := by
    rw [decodeHWotsTarget_some_iff]
    have hcar : auth0CarryOf v wl = tDec := hcarryEq
    rw [hcar, ← hlfEq, ← htrEq]
    exact hdecW
  obtain ⟨hctrMod, hpairEq⟩ := hrun.wotsBind wl (p.rHt l) curLeft curRight ctr0 wdigs hsw0 hdecTgt
  have hctrLt : p.rHt l < 2 ^ 24 := lt_trans (hpEnc.1 l) (htMaxCtr_lt_pow24 l.val)
  have hctrEq : p.rHt l = ctr0 := by rw [Nat.mod_eq_of_lt hctrLt] at hctrMod; exact hctrMod
  have hs1Off : htStep1Off l.val + htC l.val ≤ N_STEP1 := by fin_cases l <;> decide
  have hsp := splitStep1Chain_of_extract p hs1Off (canonicalHtChainsAll v pos l wdigs)
    (by simp [canonicalHtChainsAll]) (fun ci => by
      have h1 := (hchBack ci (Nat.zero_le _)).1
      unfold canonicalHtChainsAll
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
          List.getElem_map, List.getElem_finRange]
      exact h1)
  exact ⟨ctr0, hsw0, hctrEq, hpairEq, hremEq.symm, hsp.1, hsp.2⟩

/-- Extract a lower HT layer (`l.val < 3`) given its expected output pair `(nextLeft, nextRight)`. -/
theorem verifyHtLayerM_lt3_backward {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRun h v sd sw) (gd : GoodDigest) (p : ParsedSig)
    (hpEnc : Encodable p) (authTop : Node) (l : Fin D_LAYERS) (hl3 : l.val < 3)
    (curLeft curRight : Node) {lastRaw : BitVec 256}
    (hver : evalWithAnswerFn h (verifyHtLayerM gd p authTop l.val l.isLt curLeft curRight) =
      some (honestMsgPair v (wotsLeafOfPos ⟨l.val + 1, by unfold D_LAYERS; omega⟩ (htPosToFin gd.htPos)), lastRaw))
    (hd0 : Disclosed sd sw (.inr (honestMsgChild (wotsLeafOfPos ⟨l.val + 1, by unfold D_LAYERS; omega⟩ (htPosToFin gd.htPos)) ⟨0, by decide⟩)))
    (hd1 : Disclosed sd sw (.inr (honestMsgChild (wotsLeafOfPos ⟨l.val + 1, by unfold D_LAYERS; omega⟩ (htPosToFin gd.htPos)) ⟨1, by decide⟩))) :
    let pos := htPosToFin gd.htPos
    let wl := wotsLeafOfPos l pos
    ∃ ctr0 wdigs,
      sw wl = some (ctr0, wdigs) ∧
      p.rHt l = ctr0 ∧
      (curLeft, curRight) = honestMsgPair v wl ∧
      p.auth0Rem l = (auth0Strip l.val (labelNode v (.inr (auth0Site wl)))).1 ∧
      sliceStep1 p (htStep1Off l.val) (htC l.val) = canonicalHtStep1 v pos l wdigs ∧
      sliceChains p (htChainOff l.val) (htL l.val - htC l.val) = canonicalHtRestChains v pos l wdigs ∧
      sliceMerkle p (htMerkleOff l.val) (htMidAuthLen l.val) = canonicalHtMidAuth v pos l := by
  dsimp only
  let pos := htPosToFin gd.htPos
  let wl := wotsLeafOfPos l pos
  let lNext : Fin D_LAYERS := ⟨l.val + 1, by unfold D_LAYERS; omega⟩
  have hlfEq : gd.htLeafAt l.val = wl.leaf.val := gd_htLeafAt_eq_htLeaf gd l.isLt
  have htrEq : htTree l.val gd.posNat = wl.tree.val := rfl
  change evalWithAnswerFn h (verifyHtLayerM gd p authTop l.val l.isLt curLeft curRight) =
      some (honestMsgPair v (wotsLeafOfPos lNext pos), lastRaw) at hver
  change Disclosed sd sw (.inr (honestMsgChild (wotsLeafOfPos lNext pos) ⟨0, by decide⟩)) at hd0
  change Disclosed sd sw (.inr (honestMsgChild (wotsLeafOfPos lNext pos) ⟨1, by decide⟩)) at hd1
  unfold verifyHtLayerM at hver; dsimp only at hver
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hver
  cases hdecW : decodeHWotsCarry l.val (h (wireHWots l.val (htTree l.val gd.posNat) (gd.htLeafAt l.val) (p.rHt l) curLeft curRight)) with
  | none => rw [hdecW] at hver; simp at hver
  | some wt =>
    rcases wt with ⟨wdigs, tDec⟩
    rw [hdecW] at hver; dsimp only at hver
    cases hrec0 : auth0Reconstruct l.val (p.auth0Rem l) tDec with
    | none => rw [hrec0] at hver; simp at hver
    | some auth0 =>
      rw [hrec0] at hver; dsimp only at hver
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_htLeafHashM, if_pos hl3,
          evalWithAnswerFn_bind, evalWithAnswerFn_pure] at hver
      injection hver with hpairRaw
      have hpairEq := congrArg Prod.fst hpairRaw
      have hchild : ∀ b : Fin 2, honestMsgChild (wotsLeafOfPos lNext pos) b =
          htTreeLabel l wl.tree (htHeight l.val - 1) b.val (Nat.sub_le _ _)
            (by have := htHeight_pos l.val; have := b.isLt; rw [show htHeight l.val - (htHeight l.val - 1) = 1 by omega]; omega) := by
        intro b; unfold honestMsgChild wotsLeafOfPos lNext; dsimp only
        rw [dif_neg (Nat.succ_ne_zero l.val)]
        have htrNext : htTree (l.val + 1) pos.val * 2 ^ htHeight (l.val + 1) + htLeaf (l.val + 1) pos.val = wl.tree.val :=
          htTree_succ_mul_add_leaf hl3 pos.val
        have htrNextLt : htTree (l.val + 1) pos.val * 2 ^ htHeight (l.val + 1) + htLeaf (l.val + 1) pos.val < 2 ^ htTreeBits l.val := by
          rw [htrNext]; exact wl.tree.isLt
        have hfin : (⟨htTree (l.val + 1) pos.val * 2 ^ htHeight (l.val + 1) + htLeaf (l.val + 1) pos.val, htrNextLt⟩ : Fin (2 ^ htTreeBits l.val)) = wl.tree :=
          Fin.ext htrNext
        simp only [Nat.add_sub_cancel]
        exact congrArg (fun t => htTreeLabel l t _ _ _ _) hfin
      have hht2 : 2 ≤ htHeight l.val := by
        have : l.val = 0 ∨ l.val = 1 ∨ l.val = 2 := by omega
        rcases this with h | h | h <;> simp [h, htHeight]
      have hbit : wl.leaf.val / 2 ^ (htHeight l.val - 1) = 0 ∨ wl.leaf.val / 2 ^ (htHeight l.val - 1) = 1 := by
        have hlfP : wl.leaf.val < 2 * 2 ^ (htHeight l.val - 1) := by
          have hlt : wl.leaf.val < 2 ^ htHeight l.val := wl.leaf.isLt
          rwa [show htHeight l.val = (htHeight l.val - 1) + 1 by omega, pow_succ' 2 (htHeight l.val - 1)] at hlt
        have hpos : 0 < 2 ^ (htHeight l.val - 1) := by positivity
        have hlt2 : wl.leaf.val / 2 ^ (htHeight l.val - 1) < 2 := by
          rw [Nat.div_lt_iff_lt_mul hpos]; linarith
        generalize wl.leaf.val / 2 ^ (htHeight l.val - 1) = q at hlt2 ⊢
        omega
      let authList := auth0 :: sliceMerkle p (htMerkleOff l.val) (htHeight l.val - 2)
      let topIdx := htMerkleOff l.val + (htHeight l.val - 2)
      have htopLt : topIdx < N_MERKLE_UNCARRY := by
        have : l.val = 0 ∨ l.val = 1 ∨ l.val = 2 := by omega
        rcases this with h | h | h <;> simp [topIdx, h, htMerkleOff, htHeight, N_MERKLE_UNCARRY]
      set curH := (evalWithAnswerFn h (htVerifyClimbM l.val wl.tree.val authList (htHeight l.val - 1) 0 wl.leaf.val
          (merkleNodeOf (htLeafExtra l.val) (htLeafVal h l.val wl.tree.val wl.leaf.val
            (evalWithAnswerFn h (htVerifyChainsM l.val wl.tree.val wl.leaf.val
              (step1Idx l.val wdigs) (step1Idx2 l.val wdigs) (htChainOff l.val) wdigs p (htL l.val) 0 (htChainOff l.val) [])))) 0)).1
      have htlCongr : ∀ ia ib hia hib, ia = ib →
          htTreeLabel l wl.tree (htHeight l.val - 1) ia (Nat.sub_le _ _) hia =
          htTreeLabel l wl.tree (htHeight l.val - 1) ib (Nat.sub_le _ _) hib := by
        rintro ia _ _ _ rfl; rfl
      have hmidTop : htHeight l.val - 2 < htMidAuthLen l.val := by
        simp only [htMidAuthLen, hl3, ↓reduceIte]; omega
      have hcurTop :
          curH = labelNode v (.inr (htTreeLabel l wl.tree (htHeight l.val - 1) (wl.leaf.val / 2 ^ (htHeight l.val - 1))
            (Nat.sub_le _ _) (by rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]; exact wl.leaf.isLt))) ∧
          Disclosed sd sw (.inr (htTreeLabel l wl.tree (htHeight l.val - 1) (wl.leaf.val / 2 ^ (htHeight l.val - 1))
            (Nat.sub_le _ _) (by rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]; exact wl.leaf.isLt))) ∧
          p.merkle ⟨topIdx, htopLt⟩ = labelNode v (.inr (htTreeLabel l wl.tree (htHeight l.val - 1)
            (siblingIdx (wl.leaf.val / 2 ^ (htHeight l.val - 1))) (Nat.sub_le _ _)
            (by have := htMidSib_lt l.isLt wl.leaf.isLt hmidTop; simpa only [show htHeight l.val - 2 + 1 = htHeight l.val - 1 by omega] using this))) := by
        rcases hbit with hb0 | hb1
        · have hmod : (wl.leaf.val / 2 ^ (htHeight l.val - 1)) % 2 = 0 := by rw [hb0]
          rw [hlfEq, htrEq, dif_pos htopLt, if_pos hmod] at hpairEq
          have h1 := congrArg Prod.fst hpairEq; have h2 := congrArg Prod.snd hpairEq
          dsimp only [honestMsgPair] at h1 h2
          rw [hchild 0] at h1; rw [hchild ⟨0, by decide⟩] at hd0
          rw [hchild 1] at h2; rw [hchild ⟨1, by decide⟩] at hd1
          rw [htlCongr _ _ _ (by rw [show htHeight l.val - (htHeight l.val - 1) = 1 by omega]; decide) hb0]
          refine ⟨h1, hd0, ?_⟩
          rw [h2]; exact congrArg (fun s => labelNode v (.inr s))
            (htlCongr _ _ (by rw [show htHeight l.val - (htHeight l.val - 1) = 1 by omega]; decide) _ (by rw [hb0]; decide))
        · have hmod : (wl.leaf.val / 2 ^ (htHeight l.val - 1)) % 2 ≠ 0 := by rw [hb1]; decide
          rw [hlfEq, htrEq, dif_pos htopLt, if_neg hmod] at hpairEq
          have h1 := congrArg Prod.fst hpairEq; have h2 := congrArg Prod.snd hpairEq
          dsimp only [honestMsgPair] at h1 h2
          rw [hchild 0] at h1; rw [hchild ⟨0, by decide⟩] at hd0
          rw [hchild 1] at h2; rw [hchild ⟨1, by decide⟩] at hd1
          rw [htlCongr _ _ _ (by rw [show htHeight l.val - (htHeight l.val - 1) = 1 by omega]; decide) hb1]
          refine ⟨h2, hd1, ?_⟩
          rw [h1]; exact congrArg (fun s => labelNode v (.inr s))
            (htlCongr _ _ (by rw [show htHeight l.val - (htHeight l.val - 1) = 1 by omega]; decide) _ (by rw [hb1]; decide))
      have hcl := htVerifyClimbM_backward hrun l wl.tree authList wl.leaf (htHeight l.val - 1) 0 (by omega) _ 0
        (by simpa only [pow_zero, Nat.div_one, Nat.zero_add] using hcurTop.1)
        (by simpa only [Nat.zero_add] using hcurTop.2.1)
      have hlf0 : htTreeLabel l wl.tree 0 (wl.leaf.val / 2 ^ 0) (Nat.zero_le _)
          (by rw [pow_zero, Nat.div_one]; exact wl.leaf.isLt) = .htLeaf l wl.tree wl.leaf := by
        unfold htTreeLabel; dsimp only; congr 1; exact Fin.ext (by simp)
      rw [hlf0] at hcl
      have ha0Eq : auth0 = labelNode v (.inr (auth0Site wl)) := by
        have h0 := hcl.2.2 0 (by omega)
        have hget0 : authList.getD (0 + 0) 0 = auth0 := rfl
        rw [hget0] at h0
        rw [h0]
        congr 1; congr 1
        unfold htTreeLabel auth0Site; dsimp only [wl]
        congr 1; exact Fin.ext (by simp)
      have hlfM := hcl.1
      rw [← hlfEq, ← htrEq] at hlfM
      obtain ⟨ctr0, hsw0, hrEq, hprEq, hremEq, hs1Eq, hchEq⟩ :=
        verifyHtLayerM_core_backward hrun gd p hpEnc l curLeft curRight hdecW hrec0 hlfM ha0Eq
      refine ⟨ctr0, wdigs, hsw0, hrEq, hprEq, hremEq, hs1Eq, hchEq, ?_⟩
      apply List.ext_getElem (by simp [sliceMerkle, canonicalHtMidAuth])
      intro j hj1 hj2
      simp only [sliceMerkle, List.length_map, List.length_range, htMidAuthLen, hl3, ↓reduceIte] at hj1
      have hsmLt : htMerkleOff l.val + j < N_MERKLE_UNCARRY := by dsimp [topIdx] at htopLt; omega
      have hL : (sliceMerkle p (htMerkleOff l.val) (htMidAuthLen l.val))[j] = p.merkle ⟨htMerkleOff l.val + j, hsmLt⟩ := by
        simp [sliceMerkle, hsmLt]
      rw [hL]
      simp only [canonicalHtMidAuth, List.getElem_map, List.getElem_finRange]
      by_cases hjTop : j < htHeight l.val - 2
      · have hclJ := hcl.2.2 (j + 1) (by omega)
        have hgetA : authList.getD (0 + (j + 1)) 0 = p.merkle ⟨htMerkleOff l.val + j, hsmLt⟩ := by
          simp only [Nat.zero_add, authList, List.getD_cons_succ]
          exact sliceMerkle_getD p (htMerkleOff l.val) (htHeight l.val - 2) j hjTop hsmLt
        rw [← hgetA, hclJ]
        have htlC : ∀ {a b : Nat} (ha : a ≤ htHeight l.val) (hb : b ≤ htHeight l.val)
            {ia ib : Nat} (hia : ia < 2 ^ (htHeight l.val - a)) (hib : ib < 2 ^ (htHeight l.val - b)),
            a = b → ia = ib → htTreeLabel l wl.tree a ia ha hia = htTreeLabel l wl.tree b ib hb hib := by
          rintro a _ _ _ ia _ _ _ rfl rfl; rfl
        exact congrArg (fun s => labelNode v (.inr s))
          (htlC _ _ _ _ (by simp only [Fin.val_cast, Nat.zero_add]) (by simp only [Fin.val_cast, Nat.zero_add]; rfl))
      · have hjEq : j = htHeight l.val - 2 := by omega
        have hfin : (⟨htMerkleOff l.val + j, hsmLt⟩ : Fin N_MERKLE_UNCARRY) = ⟨topIdx, htopLt⟩ := Fin.ext (by dsimp [topIdx]; omega)
        rw [hfin, hcurTop.2.2]
        have htlC : ∀ {a b : Nat} (ha : a ≤ htHeight l.val) (hb : b ≤ htHeight l.val)
            {ia ib : Nat} (hia : ia < 2 ^ (htHeight l.val - a)) (hib : ib < 2 ^ (htHeight l.val - b)),
            a = b → ia = ib → htTreeLabel l wl.tree a ia ha hia = htTreeLabel l wl.tree b ib hb hib := by
          rintro a _ _ _ ia _ _ _ rfl rfl; rfl
        exact congrArg (fun s => labelNode v (.inr s))
          (htlC _ _ _ _ (by simp only [Fin.val_cast]; omega)
            (by simp only [Fin.val_cast]; rw [show j + 1 = htHeight l.val - 1 by omega]))

/-- Extract the top HT layer (`l = 3`) from `pkRootOf finalRaw = pkRootOf (v.av topRootSite)`. -/
theorem verifyHtLayerM_3_backward {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRun h v sd sw) (gd : GoodDigest) (p : ParsedSig)
    (hpEnc : Encodable p) (authTop : Node) (curLeft curRight : Node)
    {pair3 : Node × Node} {finalRaw : BitVec 256}
    (hver : evalWithAnswerFn h (verifyHtLayerM gd p authTop 3 (by decide) curLeft curRight) = some (pair3, finalRaw))
    (hpk : pkRootOf finalRaw = pkRootOf (v.av topRootSite)) :
    let pos := htPosToFin gd.htPos
    let l3 : Fin D_LAYERS := ⟨3, by decide⟩
    let wl := wotsLeafOfPos l3 pos
    ∃ ctr0 wdigs,
      sw wl = some (ctr0, wdigs) ∧
      p.rHt l3 = ctr0 ∧
      (curLeft, curRight) = honestMsgPair v wl ∧
      p.auth0Rem l3 = (auth0Strip 3 (labelNode v (.inr (auth0Site wl)))).1 ∧
      sliceStep1 p (htStep1Off 3) (htC 3) = canonicalHtStep1 v pos l3 wdigs ∧
      sliceChains p (htChainOff 3) (htL 3 - htC 3) = canonicalHtRestChains v pos l3 wdigs ∧
      sliceMerkle p (htMerkleOff 3) 7 = canonicalHtMidAuth v pos l3 ∧
      authTop = (if gd.lf3.val / 256 = 0 then labelNode v (.inr l3Top1Site) else labelNode v (.inr l3Top0Site)) := by
  dsimp only
  let pos := htPosToFin gd.htPos
  let l3 : Fin D_LAYERS := ⟨3, by decide⟩
  let wl := wotsLeafOfPos l3 pos
  have hlfEq : gd.htLeafAt 3 = wl.leaf.val := gd_htLeafAt_eq_htLeaf gd (by decide)
  have hlf3Eq : gd.lf3.val = wl.leaf.val := hlfEq
  have htr3 : htTree 3 gd.posNat = 0 := (gd_htTree_eq gd).1
  unfold verifyHtLayerM at hver; dsimp only at hver
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hver
  cases hdecW : decodeHWotsCarry 3 (h (wireHWots 3 (htTree 3 gd.posNat) (gd.htLeafAt 3) (p.rHt l3) curLeft curRight)) with
  | none => rw [hdecW] at hver; simp at hver
  | some wt =>
    rcases wt with ⟨wdigs, tDec⟩
    rw [hdecW] at hver; dsimp only at hver
    cases hrec0 : auth0Reconstruct 3 (p.auth0Rem l3) tDec with
    | none => rw [hrec0] at hver; simp at hver
    | some auth0 =>
      rw [hrec0] at hver; dsimp only at hver
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_htLeafHashM, if_neg (by decide),
          evalWithAnswerFn_bind, evalWithAnswerFn_pure] at hver
      injection hver with hpr
      have hrawEq : (evalWithAnswerFn h (htVerifyClimbM 3 0 (auth0 :: sliceMerkle p (htMerkleOff 3) 7 ++ [authTop]) 9 0 wl.leaf.val
          (merkleNodeOf (htLeafExtra 3) (htLeafVal h 3 (htTree 3 gd.posNat) (gd.htLeafAt 3)
            (evalWithAnswerFn h (htVerifyChainsM 3 (htTree 3 gd.posNat) (gd.htLeafAt 3)
              (step1Idx 3 wdigs) (step1Idx2 3 wdigs) (htChainOff 3) wdigs p (htL 3) 0 (htChainOff 3) [])))) 0)).2 = finalRaw := by
        simpa only [hlfEq] using congrArg Prod.snd hpr
      rw [← hrawEq] at hpk
      obtain ⟨hleafEq, _, ha0Eq, hmidEq, haTopEq⟩ := htVerifyClimbM_l3_top hrun _ wl.leaf _ hpk
      have htrFin : wl.tree = (⟨0, by decide⟩ : Fin (2 ^ htTreeBits 3)) := Fin.ext htr3
      have hleafEq' : merkleNodeOf (htLeafExtra 3) (htLeafVal h 3 (htTree 3 gd.posNat) (gd.htLeafAt 3)
          (evalWithAnswerFn h (htVerifyChainsM 3 (htTree 3 gd.posNat) (gd.htLeafAt 3)
            (step1Idx 3 wdigs) (step1Idx2 3 wdigs) (htChainOff 3) wdigs p (htL 3) 0 (htChainOff 3) []))) =
          labelNode v (.inr (.htLeaf l3 wl.tree wl.leaf)) := by
        rw [htrFin]; exact hleafEq
      have ha0Eq' : auth0 = labelNode v (.inr (auth0Site wl)) := by
        simp only [List.cons_append, List.getD_cons_zero] at ha0Eq
        unfold auth0Site; rw [ha0Eq]
        exact congrArg (fun t => labelNode v (.inr (.htLeaf l3 t _))) htrFin.symm
      have haTopEq' : authTop = if gd.lf3.val / 256 = 0 then labelNode v (.inr l3Top1Site) else labelNode v (.inr l3Top0Site) := by
        have h8 : (auth0 :: sliceMerkle p (htMerkleOff 3) 7 ++ [authTop]).getD 8 0 = authTop := by
          rw [List.cons_append, List.getD_cons_succ, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by simp [sliceMerkle])]
          simp [sliceMerkle]
        rw [h8, ← hlf3Eq] at haTopEq; exact haTopEq
      obtain ⟨ctr0, hsw0, hrEq, hprEq, hremEq, hs1Eq, hchEq⟩ :=
        verifyHtLayerM_core_backward hrun gd p hpEnc l3 curLeft curRight hdecW hrec0 hleafEq' ha0Eq'
      refine ⟨ctr0, wdigs, hsw0, hrEq, hprEq, hremEq, hs1Eq, hchEq, ?_, haTopEq'⟩
      apply List.ext_getElem (by simp [sliceMerkle, canonicalHtMidAuth, htMidAuthLen])
      intro j hj1 hj2
      simp only [sliceMerkle, List.length_map, List.length_range] at hj1
      have hsmLt : htMerkleOff 3 + j < N_MERKLE_UNCARRY := by
        have h30 : htMerkleOff 3 = 30 := rfl
        have h37 : N_MERKLE_UNCARRY = 37 := rfl
        omega
      have hL : (sliceMerkle p (htMerkleOff 3) 7)[j] = p.merkle ⟨htMerkleOff 3 + j, hsmLt⟩ := by
        simp [sliceMerkle, hsmLt]
      rw [hL]
      have hmj := hmidEq ⟨j, hj1⟩
      have hgetM : (auth0 :: sliceMerkle p (htMerkleOff 3) 7 ++ [authTop]).getD (j + 1) 0 =
          p.merkle ⟨htMerkleOff 3 + j, hsmLt⟩ := by
        rw [List.cons_append, List.getD_cons_succ, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simp [sliceMerkle]; exact hj1)]
        simpa only [← List.getD_eq_getElem?_getD] using sliceMerkle_getD p (htMerkleOff 3) 7 j hj1 hsmLt
      rw [hgetM] at hmj
      rw [hmj]
      simp only [canonicalHtMidAuth, List.getElem_map, List.getElem_finRange]
      exact congrArg (fun t => labelNode v (.inr (htTreeLabel l3 t _ _ _ _))) htrFin.symm

/-! ### 2. Fast `ParsedSig` Extensionality & `localize_forgery` -/

private theorem sliceStep1_join (p : ParsedSig) (o a b : Nat) :
    sliceStep1 p o a ++ sliceStep1 p (o + a) b = sliceStep1 p o (a + b) := by
  unfold sliceStep1
  rw [List.range_add, List.map_append, List.map_map]; congr 1
  apply List.map_congr_left; intro x _; simp only [Function.comp_def, Nat.add_assoc]

private theorem sliceStep1_getD (p : ParsedSig) (off len j : Nat) (hj : j < len) (hlt : off + j < N_STEP1) :
    (sliceStep1 p off len).getD j 0 = p.step1 ⟨off + j, hlt⟩ := by
  unfold sliceStep1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hj]), Option.getD_some,
      List.getElem_map, List.getElem_range, dif_pos hlt]

private theorem sliceChains_join (p : ParsedSig) (o a b : Nat) :
    sliceChains p o a ++ sliceChains p (o + a) b = sliceChains p o (a + b) := by
  unfold sliceChains
  rw [List.range_add, List.map_append, List.map_map]; congr 1
  apply List.map_congr_left; intro x _; simp only [Function.comp_def, Nat.add_assoc]

private theorem sliceMerkle_join (p : ParsedSig) (o a b : Nat) :
    sliceMerkle p o a ++ sliceMerkle p (o + a) b = sliceMerkle p o (a + b) := by
  unfold sliceMerkle
  rw [List.range_add, List.map_append, List.map_map]; congr 1
  apply List.map_congr_left; intro x _; simp only [Function.comp_def, Nat.add_assoc]

section ParsedSigCanon

attribute [local irreducible] htPosToFin auth0Strip labelNode wotsLeafOfPos auth0Site
  canonicalBgsStep1 canonicalBgsRoundEdges canonicalBgsEdges canonicalBgsMerkle
  canonicalHtStep1 canonicalHtRestChains canonicalHtMidAuth canonicalAuthTopRem

private theorem parsedSig_eq_canonical {v : CircuitVals} {gd : GoodDigest}
    {cws : Fin D_LAYERS → WotsDigits} {r : RVal} {ctrs : Fin D_LAYERS → Nat} {p : ParsedSig}
    (hr : p.r = r)
    (hrHt : ∀ l : Fin D_LAYERS, p.rHt l = ctrs l)
    (hTop : p.authTopRem = canonicalAuthTopRem v gd)
    (hA0 : ∀ l : Fin D_LAYERS, p.auth0Rem l = (auth0Strip l.val (labelNode v (.inr (auth0Site (wotsLeafOfPos l (htPosToFin gd.htPos)))))).1)
    (hS0 : p.step1 ⟨0, by decide⟩ = canonicalBgsStep1 v gd)
    (hSHt : ∀ l : Fin D_LAYERS, sliceStep1 p (htStep1Off l.val) (htC l.val) =
      canonicalHtStep1 v (htPosToFin gd.htPos) l (cws l))
    (hBgsCh : ∀ ri : Fin BGS_ROUNDS, sliceChains p (bgsRoundEdgeOff ri.val) (bgsRoundL ri.val) = canonicalBgsRoundEdges v gd ri)
    (hHtCh : ∀ l : Fin D_LAYERS, sliceChains p (htChainOff l.val) (htL l.val - htC l.val) =
      canonicalHtRestChains v (htPosToFin gd.htPos) l (cws l))
    (hBgsMk : ∀ j : Fin 4, p.merkle ⟨j.val, by have := j.isLt; unfold N_MERKLE_UNCARRY; omega⟩ =
      (canonicalBgsMerkle v gd).getD j.val 0)
    (hHtMk : ∀ l : Fin D_LAYERS, sliceMerkle p (htMerkleOff l.val) (htMidAuthLen l.val) =
      canonicalHtMidAuth v (htPosToFin gd.htPos) l) :
    p = canonicalParsedSig v gd cws r ctrs := by
  let pos := htPosToFin gd.htPos
  have hmk : ∀ (p1 p2 : ParsedSig),
      p1.r = p2.r → p1.rHt = p2.rHt → p1.authTopRem = p2.authTopRem → p1.auth0Rem = p2.auth0Rem →
      p1.step1 = p2.step1 → p1.chains = p2.chains → p1.merkle = p2.merkle → p1 = p2 := by
    rintro ⟨_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_⟩ rfl rfl rfl rfl rfl rfl rfl; rfl
  apply hmk
  · exact hr
  · funext l; rw [hrHt l]; unfold canonicalParsedSig mkParsedSig; dsimp only
    rcases l with ⟨lv, hlv⟩
    have : lv = 0 ∨ lv = 1 ∨ lv = 2 ∨ lv = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp only [List.getD_cons_zero, List.getD_cons_succ]
  · exact hTop
  · funext l; rw [hA0 l]; unfold canonicalParsedSig mkParsedSig; dsimp only
    rcases l with ⟨lv, hlv⟩
    have : lv = 0 ∨ lv = 1 ∨ lv = 2 ∨ lv = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp only [List.getD_cons_zero, List.getD_cons_succ]
  · funext i
    have hS0' : sliceStep1 p 0 1 = [canonicalBgsStep1 v gd] := by
      simp only [sliceStep1, List.range_one, List.map_singleton, Nat.add_zero,
        show (0 : Nat) < N_STEP1 by decide, ↓reduceDIte, hS0]
    have hs1All : sliceStep1 p 0 N_STEP1 =
        [canonicalBgsStep1 v gd] ++
        canonicalHtStep1 v pos ⟨0, by decide⟩ (cws ⟨0, by decide⟩) ++
        canonicalHtStep1 v pos ⟨1, by decide⟩ (cws ⟨1, by decide⟩) ++
        canonicalHtStep1 v pos ⟨2, by decide⟩ (cws ⟨2, by decide⟩) ++
        canonicalHtStep1 v pos ⟨3, by decide⟩ (cws ⟨3, by decide⟩) := by
      rw [← hS0', ← hSHt ⟨0, by decide⟩, ← hSHt ⟨1, by decide⟩, ← hSHt ⟨2, by decide⟩, ← hSHt ⟨3, by decide⟩]
      change sliceStep1 p 0 8 =
        sliceStep1 p 0 1 ++ sliceStep1 p 1 2 ++ sliceStep1 p 3 2 ++
        sliceStep1 p 5 1 ++ sliceStep1 p 6 2
      rw [sliceStep1_join p 0 1 2, sliceStep1_join p 0 3 2,
          sliceStep1_join p 0 5 1, sliceStep1_join p 0 6 2]
    have hget := congrArg (fun xs => xs.getD i.val 0) hs1All
    rw [sliceStep1_getD p 0 N_STEP1 i.val i.isLt (by simp)] at hget
    have hfi : (⟨0 + i.val, by have := i.isLt; omega⟩ : Fin N_STEP1) = i := Fin.ext (Nat.zero_add i.val)
    rw [hfi] at hget
    unfold canonicalParsedSig mkParsedSig; dsimp only
    exact hget
  · funext i
    have hbgs46 : sliceChains p 0 46 = canonicalBgsEdges v gd := by
      unfold canonicalBgsEdges
      have hfr : List.finRange BGS_ROUNDS =
          [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
           ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
           ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩] := by decide
      rw [hfr]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [← hBgsCh ⟨0, by decide⟩, ← hBgsCh ⟨1, by decide⟩, ← hBgsCh ⟨2, by decide⟩,
          ← hBgsCh ⟨3, by decide⟩, ← hBgsCh ⟨4, by decide⟩, ← hBgsCh ⟨5, by decide⟩,
          ← hBgsCh ⟨6, by decide⟩, ← hBgsCh ⟨7, by decide⟩, ← hBgsCh ⟨8, by decide⟩,
          ← hBgsCh ⟨9, by decide⟩, ← hBgsCh ⟨10, by decide⟩, ← hBgsCh ⟨11, by decide⟩]
      change sliceChains p 0 46 =
        sliceChains p 0 4 ++ (sliceChains p 4 4 ++ (sliceChains p 8 4 ++ (sliceChains p 12 4 ++
        (sliceChains p 16 4 ++ (sliceChains p 20 4 ++ (sliceChains p 24 4 ++ (sliceChains p 28 4 ++
        (sliceChains p 32 4 ++ (sliceChains p 36 4 ++ (sliceChains p 40 4 ++ sliceChains p 44 2))))))))))
      rw [sliceChains_join p 40 4 2, sliceChains_join p 36 4 6, sliceChains_join p 32 4 10,
          sliceChains_join p 28 4 14, sliceChains_join p 24 4 18, sliceChains_join p 20 4 22,
          sliceChains_join p 16 4 26, sliceChains_join p 12 4 30, sliceChains_join p 8 4 34,
          sliceChains_join p 4 4 38, sliceChains_join p 0 4 42]
    have hchAll : sliceChains p 0 N_CHAINS =
        canonicalBgsEdges v gd ++
        canonicalHtRestChains v pos ⟨0, by decide⟩ (cws ⟨0, by decide⟩) ++
        canonicalHtRestChains v pos ⟨1, by decide⟩ (cws ⟨1, by decide⟩) ++
        canonicalHtRestChains v pos ⟨2, by decide⟩ (cws ⟨2, by decide⟩) ++
        canonicalHtRestChains v pos ⟨3, by decide⟩ (cws ⟨3, by decide⟩) := by
      rw [← hbgs46, ← hHtCh ⟨0, by decide⟩, ← hHtCh ⟨1, by decide⟩, ← hHtCh ⟨2, by decide⟩, ← hHtCh ⟨3, by decide⟩]
      change sliceChains p 0 125 =
        sliceChains p 0 46 ++ sliceChains p 46 20 ++ sliceChains p 66 20 ++
        sliceChains p 86 19 ++ sliceChains p 105 20
      rw [sliceChains_join p 0 46 20, sliceChains_join p 0 66 20,
          sliceChains_join p 0 86 19, sliceChains_join p 0 105 20]
    have hget := congrArg (fun xs => xs.getD i.val 0) hchAll
    rw [sliceChains_getD p 0 N_CHAINS i.val i.isLt (by simp)] at hget
    have hfi : (⟨0 + i.val, by have := i.isLt; omega⟩ : Fin N_CHAINS) = i := Fin.ext (Nat.zero_add i.val)
    rw [hfi] at hget
    unfold canonicalParsedSig mkParsedSig; dsimp only
    exact hget
  · funext j
    have hbgs4 : sliceMerkle p 0 4 = canonicalBgsMerkle v gd := by
      apply List.ext_getElem (by simp [sliceMerkle, canonicalBgsMerkle])
      intro k hk1 hk2
      simp only [sliceMerkle, List.length_map, List.length_range] at hk1
      have hL : (sliceMerkle p 0 4)[k] = p.merkle ⟨k, by unfold N_MERKLE_UNCARRY; omega⟩ := by
        simp [sliceMerkle, show k < N_MERKLE_UNCARRY by unfold N_MERKLE_UNCARRY; omega]
      have hR : (canonicalBgsMerkle v gd)[k] = (canonicalBgsMerkle v gd).getD k 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some]
      rw [hL, hR]; exact hBgsMk ⟨k, hk1⟩
    have hmkAll : sliceMerkle p 0 N_MERKLE_UNCARRY =
        canonicalBgsMerkle v gd ++
        canonicalHtMidAuth v pos ⟨0, by decide⟩ ++
        canonicalHtMidAuth v pos ⟨1, by decide⟩ ++
        canonicalHtMidAuth v pos ⟨2, by decide⟩ ++
        canonicalHtMidAuth v pos ⟨3, by decide⟩ := by
      rw [← hbgs4, ← hHtMk ⟨0, by decide⟩, ← hHtMk ⟨1, by decide⟩, ← hHtMk ⟨2, by decide⟩, ← hHtMk ⟨3, by decide⟩]
      change sliceMerkle p 0 37 =
        sliceMerkle p 0 4 ++ sliceMerkle p 4 9 ++ sliceMerkle p 13 9 ++
        sliceMerkle p 22 8 ++ sliceMerkle p 30 7
      rw [sliceMerkle_join p 0 4 9, sliceMerkle_join p 0 13 9,
          sliceMerkle_join p 0 22 8, sliceMerkle_join p 0 30 7]
    have hget := congrArg (fun xs => xs.getD j.val 0) hmkAll
    rw [sliceMerkle_getD p 0 N_MERKLE_UNCARRY j.val j.isLt (by simp)] at hget
    have hfj : (⟨0 + j.val, by have := j.isLt; omega⟩ : Fin N_MERKLE_UNCARRY) = j := Fin.ext (Nat.zero_add j.val)
    rw [hfj] at hget
    unfold canonicalParsedSig mkParsedSig; dsimp only
    exact hget

end ParsedSigCanon

attribute [local irreducible] bgsVerifyFtsM verifyHtLayerM encodeSig canonicalParsedSig
  auth0Strip labelNode auth0Site
  canonicalBgsStep1 canonicalBgsRoundEdges canonicalBgsEdges canonicalBgsMerkle
  canonicalHtStep1 canonicalHtRestChains canonicalHtMidAuth

/-- **Forgery localization**: on any `GoodVerificationRun`, every accepting signature decodes to a
    canonical signature for a BGS-covered digest whose four HT WOTS leaves were all signed. -/
theorem localize_forgery {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRun h v sd sw)
    (hcons : SignedConsistent sd sw)
    {msg : Message} {sig : Sig}
    (hver : evalWithAnswerFn h (verifyIdeal (pkRootOf (v.av topRootSite)) msg sig) = true) :
    ∃ (p : ParsedSig) (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
      decodeSig sig = some p ∧
      decodeHMsgTarget (l3CarryOf v) (h (wireHMsg p.r msg)) = some gd ∧
      bgsCoveredList (histAt sd gd.posNat) gd.bgs ∧
      (∀ l : Fin D_LAYERS, sw (wotsLeafOfPos l (htPosToFin gd.htPos)) = some (ctrs l, cws l)) ∧
      p = canonicalParsedSig v gd cws p.r ctrs ∧
      sig = encodeSig (canonicalParsedSig v gd cws p.r ctrs) := by
  unfold verifyIdeal at hver
  cases hdec : decodeSig sig with
  | none => rw [hdec] at hver; simp at hver
  | some p =>
    rw [hdec] at hver; dsimp only at hver
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hver
    cases hmsg : decodeHMsgCarry (h (wireHMsg p.r msg)) with
    | none => rw [hmsg] at hver; simp at hver
    | some gc =>
      rcases gc with ⟨gd, carryMsg⟩
      rw [hmsg] at hver; dsimp only at hver
      cases hrecTop : authTopReconstruct p.authTopRem carryMsg with
      | none => rw [hrecTop] at hver; simp at hver
      | some authTop =>
        rw [hrecTop] at hver; dsimp only at hver
        rw [evalWithAnswerFn_bind] at hver
        set bgsP := evalWithAnswerFn h (bgsVerifyFtsM gd p) with hbgsP_def
        rw [evalWithAnswerFn_bind] at hver
        cases hv0 : evalWithAnswerFn h (verifyHtLayerM gd p authTop 0 (by decide) bgsP.1 bgsP.2) with
        | none => rw [hv0] at hver; simp at hver
        | some r0 =>
          rcases r0 with ⟨⟨l0, r0'⟩, raw0⟩; rw [hv0] at hver; dsimp only at hver
          rw [evalWithAnswerFn_bind] at hver
          cases hv1 : evalWithAnswerFn h (verifyHtLayerM gd p authTop 1 (by decide) l0 r0') with
          | none => rw [hv1] at hver; simp at hver
          | some r1 =>
            rcases r1 with ⟨⟨l1, r1'⟩, raw1⟩; rw [hv1] at hver; dsimp only at hver
            rw [evalWithAnswerFn_bind] at hver
            cases hv2 : evalWithAnswerFn h (verifyHtLayerM gd p authTop 2 (by decide) l1 r1') with
            | none => rw [hv2] at hver; simp at hver
            | some r2 =>
              rcases r2 with ⟨⟨l2, r2'⟩, raw2⟩; rw [hv2] at hver; dsimp only at hver
              rw [evalWithAnswerFn_bind] at hver
              cases hv3 : evalWithAnswerFn h (verifyHtLayerM gd p authTop 3 (by decide) l2 r2') with
              | none => rw [hv3] at hver; simp at hver
              | some r3 =>
                rcases r3 with ⟨p3, finalRaw⟩; rw [hv3] at hver; dsimp only at hver
                rw [evalWithAnswerFn_pure] at hver
                have hpk : pkRootOf finalRaw = pkRootOf (v.av topRootSite) := beq_iff_eq.mp hver
                have hpEnc : Encodable p := decodeSig_encodable hdec
                let pos := htPosToFin gd.htPos
                have hnotNone : ∀ l : Fin D_LAYERS, ∀ ctr w, sw (wotsLeafOfPos l pos) = some (ctr, w) →
                    ∀ b : Fin 2, Disclosed sd sw (.inr (honestMsgChild (wotsLeafOfPos l pos) b)) := by
                  intro l ctr w hswL b
                  obtain ⟨gd', hmem, hEq⟩ := hcons.toDigest _ (by rw [hswL]; rfl)
                  by_cases h0 : l.val = 0
                  · have hl0 : l = ⟨0, by decide⟩ := Fin.ext h0; subst hl0
                    have hposEq : gd'.posNat = pos.val := by
                      have h1 := congrArg (fun x : WotsLeaf => x.tree.val) hEq
                      have h2 := congrArg (fun x : WotsLeaf => x.leaf.val) hEq
                      have hd1 := htTree_zero_mul_add_leaf pos.val
                      have hd2 := htTree_zero_mul_add_leaf gd'.posNat
                      dsimp [wotsLeafOfPos] at h1 h2
                      change htTree 0 pos.val = htTree 0 gd'.posNat at h1
                      change htLeaf 0 pos.val = htLeaf 0 gd'.posNat at h2
                      rw [h1, h2] at hd1; rw [← hd2, hd1]
                    unfold honestMsgChild wotsLeafOfPos; dsimp only [↓reduceDIte]
                    left; refine ⟨gd'.bgs, mem_histAt_iff.mpr ⟨gd', hmem, ?_, rfl⟩, ?_⟩
                    · rw [hposEq]; exact (htTree_zero_mul_add_leaf pos.val).symm
                    · have h16 : gd'.bgs.uInit.val < 16 := gd'.bgs.uInit.isLt
                      have h01 : gd'.bgs.uInit.val / 2 ^ 3 = 0 ∨ gd'.bgs.uInit.val / 2 ^ 3 = 1 := by omega
                      have hb01 : b.val = 0 ∨ b.val = 1 := by have := b.isLt; omega
                      rcases h01 with hu | hu <;> rcases hb01 with hb | hb
                      · left; simpa [BGS_U_LOG, hb] using hu
                      · right; simp only [hb, siblingIdx]; rw [show (2 : Nat) + 1 = 3 from rfl, hu]; decide
                      · right; simp only [hb, siblingIdx]; rw [show (2 : Nat) + 1 = 3 from rfl, hu]; decide
                      · left; simpa [BGS_U_LOG, hb] using hu
                  · have hprev : (sw (wotsLeafOfPos ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩ (htPosToFin gd'.htPos))).isSome :=
                      hcons.ofDigest gd' hmem ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩
                    have htrEq : htTree (l.val - 1) gd'.posNat =
                        (wotsLeafOfPos l pos).tree.val * 2 ^ htHeight l.val + (wotsLeafOfPos l pos).leaf.val := by
                      have h1 := congrArg (fun x : WotsLeaf => x.tree.val) hEq
                      have h2 := congrArg (fun x : WotsLeaf => x.leaf.val) hEq
                      dsimp [wotsLeafOfPos] at h1 h2 ⊢
                      rw [h1, h2]
                      have hlm1 : l.val - 1 < 3 := by have := l.isLt; unfold D_LAYERS at *; omega
                      change htTree (l.val - 1) gd'.posNat = htTree l.val gd'.posNat * 2 ^ htHeight l.val + htLeaf l.val gd'.posNat
                      simpa only [show l.val - 1 + 1 = l.val by omega] using (htTree_succ_mul_add_leaf hlm1 gd'.posNat).symm
                    unfold honestMsgChild
                    have hwl0 : (wotsLeafOfPos l pos).l.val ≠ 0 := h0
                    rw [dif_neg hwl0]
                    have hhtGt : 1 < htHeight (l.val - 1) := by
                      have : l.val - 1 = 0 ∨ l.val - 1 = 1 ∨ l.val - 1 = 2 := by have := l.isLt; unfold D_LAYERS at *; omega
                      rcases this with h | h | h <;> simp [h, htHeight]
                    have hhtSub : htHeight (l.val - 1) - 1 = (htHeight (l.val - 1) - 2) + 1 := by omega
                    have htrLt : (wotsLeafOfPos l pos).tree.val * 2 ^ htHeight l.val + (wotsLeafOfPos l pos).leaf.val <
                        2 ^ htTreeBits (l.val - 1) := by
                      rw [← htrEq]; exact (wotsLeafOfPos ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩ (htPosToFin gd'.htPos)).tree.isLt
                    have hlbl : htTreeLabel ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩
                        ⟨(wotsLeafOfPos l pos).tree.val * 2 ^ htHeight l.val + (wotsLeafOfPos l pos).leaf.val, htrLt⟩
                        (htHeight (l.val - 1) - 1) b.val (Nat.sub_le _ _)
                        (by rw [show htHeight (l.val - 1) - (htHeight (l.val - 1) - 1) = 1 by omega]; exact b.isLt) =
                        .htH ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩
                        ⟨(wotsLeafOfPos l pos).tree.val * 2 ^ htHeight l.val + (wotsLeafOfPos l pos).leaf.val, htrLt⟩
                        ⟨htHeight (l.val - 1) - 2, by dsimp only; omega⟩
                        ⟨b.val, by rw [show htHeight (l.val - 1) - 1 - (htHeight (l.val - 1) - 2) = 1 by omega]; exact b.isLt⟩ := by
                      have hfn : ∀ lv (hlv : lv ≤ htHeight (l.val - 1)) (k : Nat) (hk : k < htHeight (l.val - 1))
                          (hi1 : b.val < 2 ^ (htHeight (l.val - 1) - lv))
                          (hi2 : b.val < 2 ^ (htHeight (l.val - 1) - 1 - k)), lv = k + 1 →
                          htTreeLabel ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩
                            ⟨(wotsLeafOfPos l pos).tree.val * 2 ^ htHeight l.val + (wotsLeafOfPos l pos).leaf.val, htrLt⟩
                            lv b.val hlv hi1 =
                          .htH ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩
                            ⟨(wotsLeafOfPos l pos).tree.val * 2 ^ htHeight l.val + (wotsLeafOfPos l pos).leaf.val, htrLt⟩
                            ⟨k, hk⟩ ⟨b.val, hi2⟩ := by
                        rintro _ _ k hk hi1 hi2 rfl; rfl
                      exact hfn _ _ _ _ _ _ hhtSub
                    change Disclosed sd sw (.inr (htTreeLabel ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩
                        ⟨(wotsLeafOfPos l pos).tree.val * 2 ^ htHeight l.val + (wotsLeafOfPos l pos).leaf.val, htrLt⟩
                        (htHeight (l.val - 1) - 1) b.val (Nat.sub_le _ _)
                        (by rw [show htHeight (l.val - 1) - (htHeight (l.val - 1) - 1) = 1 by omega]; exact b.isLt)))
                    rw [hlbl]; right
                    refine ⟨(wotsLeafOfPos ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩ (htPosToFin gd'.htPos)).leaf, ?_, ?_⟩
                    · have htrFin : (⟨(wotsLeafOfPos l pos).tree.val * 2 ^ htHeight l.val + (wotsLeafOfPos l pos).leaf.val, htrLt⟩ : Fin (2 ^ htTreeBits (l.val - 1))) =
                          (wotsLeafOfPos ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩ (htPosToFin gd'.htPos)).tree :=
                        Fin.ext htrEq.symm
                      rw [htrFin]; exact hprev
                    · have hlfLt := (wotsLeafOfPos ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩ (htPosToFin gd'.htPos)).leaf.isLt
                      have hlfP : (wotsLeafOfPos ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩ (htPosToFin gd'.htPos)).leaf.val <
                          2 * 2 ^ (htHeight (l.val - 1) - 2 + 1) := by
                        have hlt' : (wotsLeafOfPos ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩ (htPosToFin gd'.htPos)).leaf.val <
                            2 ^ htHeight (l.val - 1) := hlfLt
                        rwa [show htHeight (l.val - 1) = (htHeight (l.val - 1) - 2 + 1) + 1 by omega,
                          pow_succ' 2 (htHeight (l.val - 1) - 2 + 1)] at hlt'
                      have hlt2 : (wotsLeafOfPos ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩ (htPosToFin gd'.htPos)).leaf.val /
                          2 ^ (htHeight (l.val - 1) - 2 + 1) < 2 := by
                        rw [Nat.div_lt_iff_lt_mul (by positivity)]; linarith
                      have h01 : (wotsLeafOfPos ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩ (htPosToFin gd'.htPos)).leaf.val /
                          2 ^ (htHeight (l.val - 1) - 2 + 1) = 0 ∨
                          (wotsLeafOfPos ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩ (htPosToFin gd'.htPos)).leaf.val /
                          2 ^ (htHeight (l.val - 1) - 2 + 1) = 1 := by
                        generalize (wotsLeafOfPos ⟨l.val - 1, by have := l.isLt; unfold D_LAYERS at *; omega⟩ (htPosToFin gd'.htPos)).leaf.val /
                          2 ^ (htHeight (l.val - 1) - 2 + 1) = q at hlt2 ⊢; omega
                      have hb01 : b.val = 0 ∨ b.val = 1 := by have := b.isLt; omega
                      rcases h01 with hq | hq <;> rcases hb01 with hb | hb
                      · left; dsimp only; omega
                      · right; refine ⟨by dsimp only; omega, by dsimp only; rw [hq, hb]; decide⟩
                      · right; refine ⟨by dsimp only; omega, by dsimp only; rw [hq, hb]; decide⟩
                      · left; dsimp only; omega
                obtain ⟨ctr3, cw3, hsw3, hr3, hpr3, ha03, hs13, hch3, hmk3, haTopEq⟩ :=
                  verifyHtLayerM_3_backward hrun gd p hpEnc authTop l2 r2' hv3 hpk
                obtain ⟨ctr2, cw2, hsw2, hr2, hpr2, ha02, hs12, hch2, hmk2⟩ :=
                  verifyHtLayerM_lt3_backward hrun gd p hpEnc authTop ⟨2, by decide⟩ (by decide) l1 r1'
                    (by rw [hpr3] at hv2; exact hv2) (hnotNone ⟨3, by decide⟩ ctr3 cw3 hsw3 ⟨0, by decide⟩)
                    (hnotNone ⟨3, by decide⟩ ctr3 cw3 hsw3 ⟨1, by decide⟩)
                obtain ⟨ctr1, cw1, hsw1, hr1, hpr1, ha01, hs11, hch1, hmk1⟩ :=
                  verifyHtLayerM_lt3_backward hrun gd p hpEnc authTop ⟨1, by decide⟩ (by decide) l0 r0'
                    (by rw [hpr2] at hv1; exact hv1) (hnotNone ⟨2, by decide⟩ ctr2 cw2 hsw2 ⟨0, by decide⟩)
                    (hnotNone ⟨2, by decide⟩ ctr2 cw2 hsw2 ⟨1, by decide⟩)
                obtain ⟨ctr0, cw0, hsw0, hr0, hpr0, ha00, hs10, hch0, hmk0⟩ :=
                  verifyHtLayerM_lt3_backward hrun gd p hpEnc authTop ⟨0, by decide⟩ (by decide) bgsP.1 bgsP.2
                    (by rw [hpr1] at hv0; exact hv0) (hnotNone ⟨1, by decide⟩ ctr1 cw1 hsw1 ⟨0, by decide⟩)
                    (hnotNone ⟨1, by decide⟩ ctr1 cw1 hsw1 ⟨1, by decide⟩)
                obtain ⟨hbgsS1, hbgsCh, hbgsMk, hcov⟩ :=
                  bgsVerifyFtsM_backward hrun gd p (by rw [← hbgsP_def]; exact hpr0)
                    (hnotNone ⟨0, by decide⟩ ctr0 cw0 hsw0 ⟨0, by decide⟩)
                    (hnotNone ⟨0, by decide⟩ ctr0 cw0 hsw0 ⟨1, by decide⟩)
                have hcarryLt : carryMsg < HMSG_T_MSG := decodeHMsgCarry_carry_lt hmsg
                obtain ⟨hremTop, hcarTop⟩ := authTopReconstruct_strip_eq hcarryLt hrecTop
                rw [haTopEq] at hremTop hcarTop
                have hmsgTgt : decodeHMsgTarget (l3CarryOf v) (h (wireHMsg p.r msg)) = some gd := by
                  rw [decodeHMsgTarget_some_iff]
                  unfold l3CarryOf; rw [hcarTop]; exact hmsg
                let ctrs : Fin D_LAYERS → Nat := ![ctr0, ctr1, ctr2, ctr3]
                let cws : Fin D_LAYERS → WotsDigits := ![cw0, cw1, cw2, cw3]
                have hpEq : p = canonicalParsedSig v gd cws p.r ctrs :=
                  parsedSig_eq_canonical rfl
                    (fun l => by rcases l with ⟨lv, hlv⟩; unfold D_LAYERS at hlv; have : lv = 0 ∨ lv = 1 ∨ lv = 2 ∨ lv = 3 := by omega
                                 rcases this with rfl | rfl | rfl | rfl; exact hr0; exact hr1; exact hr2; exact hr3)
                    hremTop.symm
                    (fun l => by rcases l with ⟨lv, hlv⟩; unfold D_LAYERS at hlv; have : lv = 0 ∨ lv = 1 ∨ lv = 2 ∨ lv = 3 := by omega
                                 rcases this with rfl | rfl | rfl | rfl; exact ha00; exact ha01; exact ha02; exact ha03)
                    hbgsS1
                    (fun l => by rcases l with ⟨lv, hlv⟩; unfold D_LAYERS at hlv; have : lv = 0 ∨ lv = 1 ∨ lv = 2 ∨ lv = 3 := by omega
                                 rcases this with rfl | rfl | rfl | rfl; exact hs10; exact hs11; exact hs12; exact hs13)
                    hbgsCh
                    (fun l => by rcases l with ⟨lv, hlv⟩; unfold D_LAYERS at hlv; have : lv = 0 ∨ lv = 1 ∨ lv = 2 ∨ lv = 3 := by omega
                                 rcases this with rfl | rfl | rfl | rfl; exact hch0; exact hch1; exact hch2; exact hch3)
                    hbgsMk
                    (fun l => by rcases l with ⟨lv, hlv⟩; unfold D_LAYERS at hlv; have : lv = 0 ∨ lv = 1 ∨ lv = 2 ∨ lv = 3 := by omega
                                 rcases this with rfl | rfl | rfl | rfl; exact hmk0; exact hmk1; exact hmk2; exact hmk3)
                refine ⟨p, gd, ctrs, cws, rfl, hmsgTgt, hcov, ?_, hpEq, ?_⟩
                · intro l; rcases l with ⟨lv, hlv⟩; unfold D_LAYERS at hlv; have : lv = 0 ∨ lv = 1 ∨ lv = 2 ∨ lv = 3 := by omega
                  rcases this with rfl | rfl | rfl | rfl; exact hsw0; exact hsw1; exact hsw2; exact hsw3
                · rw [← hpEq]; exact (encodeSig_decodeSig hdec).symm

/-! ### 3. `queriedOn`, `not_matchesSite_xor`, `decodeHWotsTarget_allOnes`, `no_forgery_when_good` -/

/-- The list of oracle queries `p` makes when run against `h`. -/
def queriedOn {α : Type} (h : Hash) (p : OracleComp HashSpec α) : List Query :=
  OracleComp.construct (fun _ => []) (fun q _ next => q :: next (h q)) p

theorem evalWithAnswerFn_congr_queriedOn {α : Type} {h1 h2 : Hash} (p : OracleComp HashSpec α)
    (hag : ∀ q ∈ queriedOn h1 p, h1 q = h2 q) :
    evalWithAnswerFn h1 p = evalWithAnswerFn h2 p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    have hq : h1 q = h2 q := hag q List.mem_cons_self
    change evalWithAnswerFn h1 (k (h1 q)) = evalWithAnswerFn h2 (k (h2 q))
    rw [← hq]
    exact ih (h1 q) (fun q' hq' => hag q' (List.mem_cons_of_mem q hq'))

private theorem toNat_mod_two_siteRed (s : Site) (x : BitVec 256) :
    (siteRed s x).toNat % 2 = x.toNat % 2 := by
  have hs : ∀ y : BitVec 256, (step1NodeOf y).toNat % 2 = y.toNat % 2 := by
    intro y; rw [step1NodeOf_toNat]; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega
  have hc : ∀ y : BitVec 256, (chainNodeOf y).toNat % 2 = y.toNat % 2 := by
    intro y; rw [chainNodeOf_toNat]; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega
  have hm : ∀ (e : Nat) (y : BitVec 256), (merkleNodeOf e y).toNat % 2 = y.toNat % 2 := by
    intro e y; rw [merkleNodeOf_toNat]; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega
  cases s with
  | bgsLeaf11 _ _ _ st => simp only [siteRed]; split_ifs; exact hs x; exact hc x
  | bgsLeafGL => exact hc x
  | bgsEdge => exact hc x
  | bgsNode _ _ _ _ _ => simp only [siteRed]; split_ifs; exact hm _ x; exact hc x
  | bgsMerkle => exact hm _ x
  | htF _ _ _ _ st => simp only [siteRed]; split_ifs; exact hs x; exact hc x
  | htLeaf => exact hm _ x
  | htH => exact hm _ x

private theorem toNat_xor_one_mod_two (x : BitVec 256) : (x ^^^ 1#256).toNat % 2 ≠ x.toNat % 2 := by
  have h0 : (x ^^^ 1#256).getLsbD 0 = !(x.getLsbD 0) := by simp
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat] at h0
  simp only [Nat.testBit_zero] at h0
  intro h; rw [h] at h0; cases (decide (x.toNat % 2 = 1)) <;> simp_all

theorem not_matchesSite_xor (v : CircuitVals) (s : Site) : ¬ matchesSite v s (v.av s ^^^ 1#256) := by
  unfold matchesSite
  have hp : ∀ y : BitVec 256, (pkRootOf y).toNat % 2 = y.toNat % 2 := by
    intro y; simp [pkRootOf, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
  split_ifs with htop
  · subst htop; intro h
    apply toNat_xor_one_mod_two (v.av topRootSite)
    rw [← hp, ← hp (v.av topRootSite), h]
  · intro h
    apply toNat_xor_one_mod_two (v.av s)
    rw [← toNat_mod_two_siteRed s, ← toNat_mod_two_siteRed s (v.av s), h]

theorem decodeHWotsTarget_allOnes (l c : Nat) :
    decodeHWotsTarget l c (BitVec.allOnes 256) = none := by
  unfold decodeHWotsTarget decodeHWotsCarry; dsimp only
  have hall : hWotsX144 (BitVec.allOnes 256) = 2 ^ 144 - 1 := by
    unfold hWotsX144; simp [BitVec.extractLsb']
  have hcap := wots_x144_cap l
  rw [hall, if_neg (by omega)]

theorem trial_index_unique {h : Hash} {v : CircuitVals} {r0 : RVal} {msg : Message} {i j : Nat}
    {gi gj : GoodDigest}
    (hri : ∀ k < i, TrialRejected h v r0 msg k)
    (hdi : decodeHMsgTarget (l3CarryOf v) (h (wireHMsg (rAt r0 i) msg)) = some gi)
    (hai : ∀ l : Fin D_LAYERS, (honestWotsSearch h v (wotsLeafOfPos l (htPosToFin gi.htPos))).isSome)
    (hrj : ∀ k < j, TrialRejected h v r0 msg k)
    (hdj : decodeHMsgTarget (l3CarryOf v) (h (wireHMsg (rAt r0 j) msg)) = some gj)
    (haj : ∀ l : Fin D_LAYERS, (honestWotsSearch h v (wotsLeafOfPos l (htPosToFin gj.htPos))).isSome) :
    i = j := by
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · obtain ⟨l, hl⟩ := hrj i hlt gi hdi
    have := hai l; rw [hl] at this; cases this
  · exact heq
  · obtain ⟨l, hl⟩ := hri j hgt gj hdj
    have := haj l; rw [hl] at this; cases this

theorem length_queriedOn_le_compBlocks {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    (queriedOn h p).length ≤ compBlocks h p := by
  induction p using OracleComp.inductionOn with
  | pure a => exact Nat.zero_le _
  | query_bind q k ih =>
    change (queriedOn h (k (h q))).length + 1 ≤ q.blocks + compBlocks h (k (h q))
    have := ih (h q)
    unfold Query.blocks; omega

/-- Some previous answer leads to a repeat call outside a short list. -/
theorem exists_siteRepQuery_not_mem (L : List Query) (hL : L.length < 2 ^ 256) (s : Site)
    (i : Nat) (hs : i < siteExtra s) : ∃ y : BitVec 256, siteRepQuery s i y ∉ L := by
  classical
  by_contra hcon
  push Not at hcon
  have hinj : Function.Injective (siteRepQuery s i) := fun _ _ h => (siteRepQuery_inj hs hs h).2.2
  have h1 : (Finset.univ.image (siteRepQuery s i)).card ≤ L.toFinset.card :=
    Finset.card_le_card fun q hq => by
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hq
      exact List.mem_toFinset.mpr (hcon y)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_bitVec] at h1
  exact absurd (h1.trans (List.toFinset_card_le L)) (not_le.mpr hL)

/-- Change a hash outside the list `L`. The parsers are arbitrary here, so that nothing ever unfolds them. -/
private theorem exists_hash_outside {A B : Type} (h_real : Hash) (L : List Query) (fr : Query → Option (Site × A))
    (rf : Query → Option (Site × B)) (f : Site → BitVec 256) (g : Site → B → BitVec 256) (c : BitVec 256) :
    ∃ h_ver : Hash, (∀ q ∈ L, h_ver q = h_real q) ∧
      (∀ q ∉ L, ∀ s a, fr q = some (s, a) → h_ver q = f s) ∧
      (∀ q ∉ L, fr q = none → ∀ s b, rf q = some (s, b) → h_ver q = g s b) ∧
      (∀ q ∉ L, fr q = none → rf q = none → h_ver q = c) := by
  classical
  refine ⟨fun q => if q ∈ L then h_real q else match fr q with
    | some (s, _) => f s
    | none => match rf q with
      | some (s, b) => g s b
      | none => c, fun q hq => if_pos hq, fun q hq s a h => ?_, fun q hq h s b h' => ?_, fun q hq h h' => ?_⟩
  · dsimp only; rw [if_neg hq, h]
  · dsimp only; rw [if_neg hq, h, h']
  · dsimp only; rw [if_neg hq, h, h']

/-- **No forgery on good runs (`M167_2832`)**. -/
theorem no_forgery_when_good {h_real : Hash} {sk : SecretKey} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    {log : SigningLog M167Sizes} {msg : Message} {sig : Sig}
    (hag : AgreesOnCircuit h_real (skSeedOf sk) v)
    (hcons : SignedConsistent sd sw)
    (hswReal : ∀ w ctr0 cw0, sw w = some (ctr0, cw0) → honestWotsSearch h_real v w = some (ctr0, cw0))
    (hver : evalWithAnswerFn h_real (verifyIdeal (pkRootOf (v.av topRootSite)) msg sig) = true)
    (Q_ver : Query → Prop)
    (hQver : ∀ q ∈ queriedOn h_real (verifyIdeal (pkRootOf (v.av topRootSite)) msg sig), Q_ver q)
    (hCirc : ∀ q s xs, Q_ver q → frame q = some (s, xs) →
      (∀ i < siteExtra s, Q_ver (siteRepQuery s i (repVal h_real (siteRepQuery s) i (h_real q)))) →
      matchesSite v s (repVal h_real (siteRepQuery s) (siteExtra s) (h_real q)) →
      xs = (parents s).map (labelNode v) ∧ ∀ u ∈ parents s, Disclosed sd sw u)
    (hWots : ∀ q w c lt rt ctr0 cw0, Q_ver q → wotsFrame q = some (w, c, lt, rt) →
      sw w = some (ctr0, cw0) → decodeHWotsTarget w.l.val (auth0CarryOf v w) (h_real q) = some cw0 →
      c = ctr0 % 2 ^ 24 ∧ (lt, rt) = honestMsgPair v w)
    (hMsg : ∀ q r m gd, Q_ver q → hMsgFrame q = some (r, m) →
      decodeHMsgTarget (l3CarryOf v) (h_real q) = some gd → bgsCoveredList (histAt sd gd.posNat) gd.bgs →
      ∃ sig', log.Contains m sig' ∧ evalWithAnswerFn h_real (signIdealPlain sk m) = some sig' ∧
        ∃ (i : Nat) (gd' : GoodDigest),
          (∀ k < i, TrialRejected h_real v (rOfAns (h_real (wirePrfMsg (skPrfOf sk) m))) m k) ∧
          decodeHMsgTarget (l3CarryOf v) (h_real (wireHMsg (rAt (rOfAns (h_real (wirePrfMsg (skPrfOf sk) m))) i) m)) = some gd' ∧
          (∀ l : Fin D_LAYERS,
            (honestWotsSearch h_real v (wotsLeafOfPos l (htPosToFin gd'.htPos))).isSome) ∧
          r = rAt (rOfAns (h_real (wirePrfMsg (skPrfOf sk) m))) i) :
    log.Contains msg sig := by
  classical
  set L := queriedOn h_real (verifyIdeal (pkRootOf (v.av topRootSite)) msg sig) with hLdef
  have hLlen : L.length < 2 ^ 256 :=
    lt_of_le_of_lt ((length_queriedOn_le_compBlocks _ _).trans (compBlocks_verifyIdeal_le _ _ _ _))
      (by unfold VERIFY_COMPS; norm_num)
  -- Outside the verify queries: last calls miss, and intermediate calls of a repeated site lead outside as well.
  have hfresh : ∀ (s : Site) (i : Nat), ∃ y : BitVec 256, i < siteExtra s → siteRepQuery s i y ∉ L := fun s i => by
    by_cases hs : i < siteExtra s
    · obtain ⟨y, hy⟩ := exists_siteRepQuery_not_mem L hLlen s i hs; exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose fresh hfreshSpec using hfresh
  obtain ⟨h_ver, hin, hfirst, hrep, hother⟩ := exists_hash_outside h_real L frame repFrame
    (fun s => if siteExtra s = 0 then v.av s ^^^ 1#256 else fresh s 0)
    (fun s b => if b.1 + 1 < siteExtra s then fresh s (b.1 + 1) else v.av s ^^^ 1#256)
    (BitVec.allOnes 256)
  have hcongr : evalWithAnswerFn h_real (verifyIdeal (pkRootOf (v.av topRootSite)) msg sig) =
      evalWithAnswerFn h_ver (verifyIdeal (pkRootOf (v.av topRootSite)) msg sig) := by
    apply evalWithAnswerFn_congr_queriedOn
    intro q hq; exact (hin q hq).symm
  have hver' : evalWithAnswerFn h_ver (verifyIdeal (pkRootOf (v.av topRootSite)) msg sig) = true :=
    hcongr.symm.trans hver
  have hrun : GoodVerificationRun h_ver v sd sw := {
    circuitBind := by
      intro q s xs hfr hmatch
      have hcases : siteExtra s = 0 ∨ siteExtra s = 1 ∨ siteExtra s = 2 := by
        have := siteExtra_le s; unfold REP_MAX at this; omega
      rcases hcases with h0 | h1 | h2
      · rw [h0] at hmatch
        change matchesSite v s (h_ver q) at hmatch
        by_cases hq : q ∈ L
        · rw [hin q hq] at hmatch
          exact hCirc q s xs (hQver q hq) hfr (fun i hi => by omega) (by rw [h0]; exact hmatch)
        · rw [hfirst q hq s xs hfr, if_pos h0] at hmatch
          exact absurd hmatch (not_matchesSite_xor v s)
      · rw [h1] at hmatch
        change matchesSite v s (h_ver (siteRepQuery s 0 (h_ver q))) at hmatch
        by_cases hr : siteRepQuery s 0 (h_ver q) ∈ L
        · by_cases hq : q ∈ L
          · have hvq : h_ver q = h_real q := hin q hq
            have hvr : h_ver (siteRepQuery s 0 (h_ver q)) = h_real (siteRepQuery s 0 (h_ver q)) := hin _ hr
            rw [hvr, hvq] at hmatch
            rw [hvq] at hr
            refine hCirc q s xs (hQver q hq) hfr (fun i hi => ?_) (by rw [h1]; exact hmatch)
            obtain rfl : i = 0 := by omega
            exact hQver _ hr
          · have hvq : h_ver q = fresh s 0 := by
              rw [hfirst q hq s xs hfr, if_neg (by omega)]
            rw [hvq] at hr
            exact absurd hr (hfreshSpec s 0 (by omega))
        · have hvr : h_ver (siteRepQuery s 0 (h_ver q)) = v.av s ^^^ 1#256 := by
            rw [hrep _ hr (frame_siteRepQuery s 0 _) s _ (repFrame_siteRepQuery s 0 _ (by omega)),
                if_neg (by omega)]
          rw [hvr] at hmatch
          exact absurd hmatch (not_matchesSite_xor v s)
      · rw [h2] at hmatch
        change matchesSite v s (h_ver (siteRepQuery s 1 (h_ver (siteRepQuery s 0 (h_ver q))))) at hmatch
        by_cases hr1 : siteRepQuery s 1 (h_ver (siteRepQuery s 0 (h_ver q))) ∈ L
        · by_cases hr0 : siteRepQuery s 0 (h_ver q) ∈ L
          · by_cases hq : q ∈ L
            · have hvq : h_ver q = h_real q := hin q hq
              have hvr0 : h_ver (siteRepQuery s 0 (h_ver q)) = h_real (siteRepQuery s 0 (h_ver q)) := hin _ hr0
              have hvr1 : h_ver (siteRepQuery s 1 (h_ver (siteRepQuery s 0 (h_ver q)))) =
                  h_real (siteRepQuery s 1 (h_ver (siteRepQuery s 0 (h_ver q)))) := hin _ hr1
              rw [hvr1, hvr0, hvq] at hmatch
              rw [hvr0, hvq] at hr1
              rw [hvq] at hr0
              refine hCirc q s xs (hQver q hq) hfr (fun i hi => ?_) (by rw [h2]; exact hmatch)
              have hi01 : i = 0 ∨ i = 1 := by omega
              rcases hi01 with rfl | rfl
              · exact hQver _ hr0
              · exact hQver _ hr1
            · have hvq : h_ver q = fresh s 0 := by
                rw [hfirst q hq s xs hfr, if_neg (by omega)]
              rw [hvq] at hr0
              exact absurd hr0 (hfreshSpec s 0 (by omega))
          · have hvr0 : h_ver (siteRepQuery s 0 (h_ver q)) = fresh s 1 := by
              rw [hrep _ hr0 (frame_siteRepQuery s 0 _) s _ (repFrame_siteRepQuery s 0 _ (by omega)),
                  if_pos (by omega)]
            rw [hvr0] at hr1
            exact absurd hr1 (hfreshSpec s 1 (by omega))
        · have hvr1 : h_ver (siteRepQuery s 1 (h_ver (siteRepQuery s 0 (h_ver q)))) = v.av s ^^^ 1#256 := by
            rw [hrep _ hr1 (frame_siteRepQuery s 1 _) s _ (repFrame_siteRepQuery s 1 _ (by omega)),
                if_neg (by omega)]
          rw [hvr1] at hmatch
          exact absurd hmatch (not_matchesSite_xor v s)
    wotsBind := by
      intro w ctr lt rt ctr0 cw0 hsw hdec
      set q := wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt
      by_cases hq : q ∈ L
      · rw [hin q hq] at hdec
        have hRes := hWots q w (ctr % 2 ^ 24) lt rt ctr0 cw0 (hQver q hq) (wotsFrame_wireHWots w ctr lt rt) hsw hdec
        have hsr := hswReal w ctr0 cw0 hsw
        unfold honestWotsSearch at hsr
        obtain ⟨_, hctr0Lt, _, _⟩ := evalWithAnswerFn_searchLoopSkip_some h_real _ _ _ (htMaxCtr w.l.val) 0 _ (ctr0, cw0) hsr
        have hc24 : ctr0 < 2 ^ 24 := by
          rw [Nat.zero_add] at hctr0Lt
          exact lt_trans hctr0Lt (htMaxCtr_lt_pow24 w.l.val)
        exact ⟨hRes.1.trans (Nat.mod_eq_of_lt hc24), hRes.2⟩
      · exfalso
        have hfrNone : frame q = none := by
          cases hf : frame q with
          | none => rfl
          | some res =>
            have h0 := queryTag_eq_zero_of_frame hf
            have h4 := queryTag_wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt
            rw [h0] at h4; simp [TAG_CIRCUIT, TAG_H_WOTS] at h4
        have hrfNone : repFrame q = none := repFrame_eq_none_of_queryTag_ne (by
          rw [queryTag_wireHWots]; decide)
        rw [hother q hq hfrNone hrfNone, decodeHWotsTarget_allOnes] at hdec
        cases hdec
    signedWotsValid := hcons.validWots
  }
  obtain ⟨p, gd, ctrs, cws, hdecSig, hdecMsg, hcov, hswAll, _, hsigEq⟩ :=
    localize_forgery hrun hcons hver'
  have hqMsgMem : wireHMsg p.r msg ∈ L := by
    rw [hLdef]; unfold verifyIdeal; simp only [hdecSig, queriedOn, hQuery]
    exact List.mem_cons_self
  have hqMsg : Q_ver (wireHMsg p.r msg) := hQver _ hqMsgMem
  have hdecMsgReal : decodeHMsgTarget (l3CarryOf v) (h_real (wireHMsg p.r msg)) = some gd := by
    rw [← hin _ hqMsgMem]; exact hdecMsg
  obtain ⟨sig', hLog', hSign', i, gd', hrej, hdec', hacc, hrEq⟩ :=
    hMsg _ p.r msg gd hqMsg (hMsgFrame_wireHMsg p.r msg) hdecMsgReal hcov
  obtain ⟨i', gd'', ctrs', cws', _, hrej', hdec'', hS', hsigEq'⟩ := eval_signIdealPlain_honest hag hSign'
  have hacc' : ∀ l : Fin D_LAYERS,
      (honestWotsSearch h_real v (wotsLeafOfPos l (htPosToFin gd''.htPos))).isSome := by
    intro l; rw [hS' l]; rfl
  have hii : i = i' := trial_index_unique hrej hdec' hacc hrej' hdec'' hacc'
  subst hii
  have hgd' : gd' = gd'' := by rw [hdec'] at hdec''; exact Option.some.inj hdec''
  subst hgd'
  have hgdEq : gd = gd' := by
    rw [hrEq] at hdecMsgReal; rw [hdecMsgReal] at hdec'; exact Option.some.inj hdec'
  subst hgdEq
  have hctrsEq : ctrs = ctrs' ∧ cws = cws' := by
    have hpt : ∀ l : Fin D_LAYERS, ctrs l = ctrs' l ∧ cws l = cws' l := by
      intro l
      have h1 := hswReal (wotsLeafOfPos l (htPosToFin gd.htPos)) (ctrs l) (cws l) (hswAll l)
      have h2 := hS' l
      rw [h1] at h2; injection h2 with hp; exact Prod.mk.inj hp
    exact ⟨funext fun l => (hpt l).1, funext fun l => (hpt l).2⟩
  rcases hctrsEq with ⟨rfl, rfl⟩
  have hsigSame : sig = sig' := by rw [hsigEq, hsigEq', hrEq]
  rwa [hsigSame]

end ShrincsGolfCandidate.M167_2832.SecExtract

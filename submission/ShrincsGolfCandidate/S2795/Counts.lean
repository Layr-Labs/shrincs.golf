import ShrincsGolfCandidate.S2795.Scheme

/-! # Compressions of keygen and verify (`Counts.lean`) -/

namespace ShrincsGolfCandidate.S2795.Scheme

open ShrincsGolf OracleComp OracleSpec

namespace Counts

open ShrincsGolfCandidate.S2795.Wire

/-! ### Number of WOTS words -/

/-- Continue with the literal value of `n` (kernel evaluation). -/
def litK {β : Type} (n : Nat) (k : Nat → β) : β := match Nat.add n 1 with | 0 => k 0 | m + 1 => k m

theorem litK_eq {β : Type} (n : Nat) (k : Nat → β) : litK n k = k n := rfl

/-- Sliding window sums of the first list; the second list holds the entries that leave the window, `c` is the last sum. -/
def slide : Nat → List Nat → List Nat → List Nat
  | c, a :: as, b :: bs => litK (Nat.sub (Nat.add c a) b) fun c' => c' :: slide c' as bs
  | _, _, _ => []

/-- `cntW w k 0, ..., cntW w k V`. -/
def cntRow (w V : Nat) : Nat → List Nat
  | 0 => 1 :: List.replicate V 0
  | k + 1 => slide 0 (cntRow w V k) (List.replicate w 0 ++ cntRow w V k)

/-- Window sum of `f` at `t`. -/
def win (w : Nat) (f : Nat → Nat) (t : Nat) : Nat := ∑ d ∈ Finset.range w, if d ≤ t then f (t - d) else 0

theorem win_succ (w : Nat) (f : Nat → Nat) (t : Nat) :
    win w f (t + 1) + (if w ≤ t + 1 then f (t + 1 - w) else 0) = win w f t + f (t + 1) := by
  have e := (Finset.sum_range_succ (fun d => if d ≤ t + 1 then f (t + 1 - d) else 0) w).symm.trans
    (Finset.sum_range_succ' (fun d => if d ≤ t + 1 then f (t + 1 - d) else 0) w)
  simp only [Nat.add_le_add_iff_right, Nat.add_sub_add_right, Nat.zero_le, if_true, Nat.sub_zero] at e
  exact e

theorem win_zero {w : Nat} (hw : 0 < w) (f : Nat → Nat) : win w f 0 = f 0 := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  rw [win, Finset.sum_range_succ', Finset.sum_eq_zero fun d _ => if_neg (by omega)]
  simp

theorem slide_map (w : Nat) (f : Nat → Nat) : ∀ n s (bs : List Nat), n ≤ bs.length →
    (∀ i < n, bs.getD i 0 = if w ≤ s + 1 + i then f (s + 1 + i - w) else 0) →
    slide (win w f s) ((List.range' (s + 1) n).map f) bs = (List.range' (s + 1) n).map (win w f)
  | 0, _, _, _, _ => by rw [List.range'_zero, List.map_nil, slide]; rfl; simp
  | n + 1, s, [], h, _ => by simp at h
  | n + 1, s, b :: bs, h, hb => by
    have h0 := hb 0 (by omega)
    rw [List.getD_cons_zero, Nat.add_zero] at h0
    have e : Nat.sub (Nat.add (win w f s) (f (s + 1))) b = win w f (s + 1) := by
      have := win_succ w f s
      rw [← h0] at this
      change win w f s + f (s + 1) - b = _
      omega
    rw [List.range'_succ, List.map_cons, slide, litK_eq, e, List.map_cons]
    congr 1
    refine slide_map w f n (s + 1) bs (by simpa using h) fun i hi => ?_
    have := hb (i + 1) (by omega)
    rw [List.getD_cons_succ] at this
    rw [this, show s + 1 + (i + 1) = s + 1 + 1 + i by omega]

theorem slide_row {w : Nat} (hw : 0 < w) (V : Nat) (f : Nat → Nat) :
    slide 0 ((List.range' 0 (V + 1)).map f) (List.replicate w 0 ++ (List.range' 0 (V + 1)).map f) = (List.range' 0 (V + 1)).map (win w f) := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  rw [List.replicate_succ, List.cons_append]
  nth_rw 1 [List.range'_succ]
  nth_rw 2 [List.range'_succ]
  rw [List.map_cons, slide, litK_eq, List.map_cons]
  have e : Nat.sub (Nat.add 0 (f 0)) 0 = win (v + 1) f 0 := by rw [win_zero hw]; exact Nat.zero_add _
  rw [e]
  congr 1
  refine slide_map (v + 1) f V 0 _ (by simp; omega) fun i hi => ?_
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < v
  · rw [List.getElem?_append_left (by simpa using h), if_neg (by omega)]; simp [h]
  · rw [List.getElem?_append_right (by simpa using h), if_pos (by omega), List.getElem?_map, List.length_replicate,
      List.getElem?_range' (by omega)]
    simp only [Option.map_some, Option.getD_some]
    congr 1; omega

theorem cntRow_eq {w : Nat} (hw : 0 < w) (V : Nat) : ∀ k, cntRow w V k = (List.range' 0 (V + 1)).map (cntW w k)
  | 0 => by
    rw [cntRow, List.range'_succ, List.map_cons]
    congr 1
    symm
    rw [List.eq_replicate_iff]
    refine ⟨by simp, fun b hb => ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hb
    have := (List.mem_range'_1.1 ht).1
    rw [cntW, if_neg (by omega)]
  | k + 1 => by
    rw [cntRow, cntRow_eq hw V k]
    exact slide_row hw V (cntW w k)

/-- Number of words, from one row. -/
def totRow (w V h g : Nat) : Nat := (List.zipWith (· * ·) (cntRow w V h) (cntRow w V g).reverse).sum

theorem totRow_eq {w : Nat} (hw : 0 < w) (V h g : Nat) : totRow w V h g = ∑ j ∈ Finset.range (V + 1), cntW w h j * cntW w g (V - j) := by
  have e : (cntRow w V g).reverse = (List.range' 0 (V + 1)).map fun j => cntW w g (V - j) := by
    rw [cntRow_eq hw]
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp at h1 ⊢
  rw [totRow, e, cntRow_eq hw, List.zipWith_map, List.zipWith_self, ← List.range_eq_range']
  rfl

theorem totRow_all : ∀ l < 4, N_HTX l = totRow (htW l) (htV l) (htLeft l) (htRight l) := by decide +kernel

/-! ### Digit sum of an unranked word -/

theorem digFind_spec (w k s : Nat) : ∀ fuel d r, r < (∑ j ∈ Finset.range fuel, if d + j ≤ s then cntW w k (s - (d + j)) else 0) →
    (digFind w k s fuel d r).1 ≤ s ∧ (digFind w k s fuel d r).2 < cntW w k (s - (digFind w k s fuel d r).1)
  | 0, _, _, h => by simp at h
  | fuel + 1, d, r, h => by
    rw [Finset.sum_range_succ', Nat.add_zero, Finset.sum_congr rfl fun j _ => by rw [show d + (j + 1) = d + 1 + j by omega]] at h
    simp only [digFind]
    by_cases hr : r < if d ≤ s then cntW w k (s - d) else 0
    · rw [if_pos hr]
      by_cases hd : d ≤ s
      · rw [if_pos hd] at hr; exact ⟨hd, hr⟩
      · rw [if_neg hd] at hr; omega
    · rw [if_neg hr]
      exact digFind_spec w k s fuel (d + 1) _ (by omega)

theorem unrankHalf_spec (w : Nat) : ∀ k s r, r < cntW w k s → (unrankHalf w k s r).length = k ∧ (unrankHalf w k s r).sum = s
  | 0, s, r, h => by
    rw [cntW] at h
    by_cases hs : s = 0
    · simp [unrankHalf, hs]
    · rw [if_neg hs] at h; omega
  | k + 1, s, r, h => by
    have := digFind_spec w k s w 0 r (by simpa only [cntW, Nat.zero_add] using h)
    have ih := unrankHalf_spec w k _ _ this.2
    simp only [unrankHalf]
    rw [List.length_cons, List.sum_cons, ih.1, ih.2]
    omega

theorem splitFind_spec (w h g V : Nat) : ∀ fuel s0 r, s0 + fuel = V →
    r < (∑ j ∈ Finset.range (fuel + 1), cntW w h (s0 + j) * cntW w g (V - (s0 + j))) →
    (splitFind w h g V fuel s0 r).1 ≤ V ∧ (splitFind w h g V fuel s0 r).2 <
      cntW w h (splitFind w h g V fuel s0 r).1 * cntW w g (V - (splitFind w h g V fuel s0 r).1)
  | 0, s0, r, e, hr => by
    rw [Finset.sum_range_one, Nat.add_zero] at hr
    exact ⟨by rw [splitFind]; omega, hr⟩
  | fuel + 1, s0, r, e, hr => by
    rw [Finset.sum_range_succ', Nat.add_zero s0, Finset.sum_congr rfl fun j _ => by rw [show s0 + (j + 1) = s0 + 1 + j by omega]] at hr
    simp only [splitFind]
    by_cases h' : r < cntW w h s0 * cntW w g (V - s0)
    · rw [if_pos h']; exact ⟨by omega, h'⟩
    · rw [if_neg h']
      exact splitFind_spec w h g V fuel (s0 + 1) _ (by omega) (by omega)

/-- Length and digit sum of word number `r`. -/
theorem unrankWots_sum {l r : Nat} (hl : l < 4) (hr : r < N_HTX l) : (unrankWots l r).length = htL l ∧ (unrankWots l r).sum = htV l := by
  have hh : htLeft l + htRight l = htL l := by unfold htLeft htRight; omega
  rw [totRow_all l hl, totRow_eq (by interval_cases l <;> decide)] at hr
  have h1 := splitFind_spec (htW l) (htLeft l) (htRight l) (htV l) (htV l) 0 r (by omega) (by simpa only [Nat.zero_add] using hr)
  simp only [unrankWots]
  generalize splitFind (htW l) (htLeft l) (htRight l) (htV l) (htV l) 0 r = x at h1 ⊢
  have hR : 0 < cntW (htW l) (htRight l) (htV l - x.1) := Nat.pos_of_ne_zero fun h0 => by rw [h0] at h1; simp at h1
  have a := unrankHalf_spec (htW l) (htLeft l) x.1 _ ((Nat.div_lt_iff_lt_mul hR).2 h1.2)
  have b := unrankHalf_spec (htW l) (htRight l) (htV l - x.1) _ (Nat.mod_lt x.2 hR)
  rw [List.length_append, List.sum_append, a.1, a.2, b.1, b.2]
  omega

/-! ### Sums over lists -/

theorem sum_getD : ∀ (v : List Nat) n, v.length = n → ∑ d ∈ Finset.range n, v.getD d 0 = v.sum
  | [], n, h => by subst h; rfl
  | a :: v, n, h => by
    subst h
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, List.getD_cons_zero, Nat.add_comm]
    congr 1
    exact sum_getD v _ rfl

/-! ### Chains -/

theorem cost_htChain (h : Hash) (l tree lf ch : Nat) : ∀ n st nd, compBlocks h (htChainM l tree lf ch st n nd) = n
  | 0, _, _ => rfl
  | n + 1, st, nd => by
    rw [htChainM, compBlocks_bind, compBlocks_hQuery, blocks_wireF, cost_htChain h l tree lf ch n]; omega

theorem cost_ftsChain (h : Hash) (pos r ow d idx : Nat) : ∀ n st nd, compBlocks h (ftsChainM pos r ow d idx st n nd) = n
  | 0, _, _ => rfl
  | n + 1, st, nd => by
    rw [ftsChainM, compBlocks_bind, compBlocks_hQuery, blocks_wireBgsGuard, cost_ftsChain h pos r ow d idx n]; omega

theorem cost_htNode (h : Hash) (l tree idx k : Nat) (a b : Node) : compBlocks h (htNodeHashM l tree idx k a b) = 1 + htNodeExtra l k := by
  rw [htNodeHashM, compBlocks_repHashM h _ _ _ fun j x => blocks_wireHRep l tree idx k j x, blocks_wireH]

/-! ### Keygen -/

theorem cost_coefs (h : Hash) (seed : BitVec 128) (l tree g : Nat) : compBlocks h (coefsM seed l tree g) = grpCalls l g := by
  rw [coefsM, compBlocks_bind, compBlocks_pure, compBlocks_seqM, Finset.sum_congr rfl fun j _ => by
    rw [compBlocks_hQuery, blocks_wirePrfHt], Finset.sum_const, Finset.card_range, smul_eq_mul]
  omega

theorem cost_htLeaf (h : Hash) (l tree lf : Nat) (coefs : List Nat) :
    compBlocks h (htLeafM l tree lf coefs []) = htL l * (htW l - 1) + 6 + htLeafExtra l := by
  rw [htLeafM, compBlocks_bind, compBlocks_bind, compBlocks_pure,
    compBlocks_repHashM h _ _ _ fun j x => blocks_wireWotsLeafRep l tree lf j x, blocks_wireWotsLeaf, compBlocks_seqM,
    Finset.sum_congr rfl fun j _ => by
      rw [compBlocks_bind, compBlocks_bind, compBlocks_pure, cost_htChain, cost_htChain, List.getD_nil, Nat.sub_zero, Nat.add_zero],
    Finset.sum_const, Finset.card_range, smul_eq_mul]
  change _ + (6 + htLeafExtra l) + 0 = _
  omega

theorem cost_htLeaves (h : Hash) (seed : BitVec 128) (l tree : Nat) : compBlocks h (htLeavesM seed l tree none []) =
    ∑ g ∈ Finset.range (nGrps l), (grpCalls l g + grpLeaves l g * (htL l * (htW l - 1) + 6 + htLeafExtra l)) := by
  rw [htLeavesM, compBlocks_bind, compBlocks_pure, compBlocks_seqM, Nat.add_zero]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Nat.zero_add, compBlocks_bind, cost_coefs, compBlocks_seqM, Finset.sum_congr rfl fun j _ => cost_htLeaf h l tree _ _,
    Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem length_htLeaves (h : Hash) (seed : BitVec 128) (l tree : Nat) :
    (evalWithAnswerFn h (htLeavesM seed l tree none [])).length = ((List.range' 0 (nGrps l)).map (grpLeaves l)).sum := by
  rw [htLeavesM, evalWithAnswerFn_bind, eval_seqM, evalWithAnswerFn_pure, List.length_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun g _ => ?_
  rw [Function.comp_apply, evalWithAnswerFn_bind, eval_seqM, List.length_map, List.length_range']

/-- Cost of `n` levels above `len` nodes of height `k`. -/
def lvCost (l sh : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, k, len => len / 2 * (1 + htNodeExtra l k) + lvCost l sh n (k + 1) (if k = 0 then len / 2 + sh else len / 2)

theorem cost_htLevels (h : Hash) (l tree : Nat) (sh : List Node) :
    ∀ n k cur, compBlocks h (htLevelsM l tree sh n k cur) = lvCost l sh.length n k cur.length
  | 0, _, _ => rfl
  | n + 1, k, cur => by
    rw [htLevelsM, compBlocks_bind, compBlocks_bind, compBlocks_pure, cost_htLevels h l tree sh n, compBlocks_seqM,
      Finset.sum_congr rfl fun j _ => by rw [compBlocks_bind, compBlocks_pure, cost_htNode, Nat.add_zero],
      Finset.sum_const, Finset.card_range, smul_eq_mul, lvCost, Nat.add_zero, eval_seqM]
    congr 2
    split_ifs <;> simp only [List.length_append, List.length_map, List.length_range']

theorem keygen_leaves : ∑ g ∈ Finset.range (nGrps 3), (grpCalls 3 g + grpLeaves 3 g * (htL 3 * (htW 3 - 1) + 6 + htLeafExtra 3)) = 393919 := by
  decide +kernel
theorem keygen_length : ((List.range' 0 (nGrps 3)).map (grpLeaves 3)).sum = 423 := by decide +kernel
theorem keygen_levels : lvCost 3 (423 - htDeep 3) (htHeight 3 - 1) 0 (min (htDeep 3) 423) = 675 := by decide +kernel

theorem cost_topTree (h : Hash) (seed : BitVec 128) : compBlocks h (htTreeM seed 3 0 none []) = 394594 := by
  rw [htTreeM, compBlocks_bind, cost_htLeaves, keygen_leaves]
  have e := (length_htLeaves h seed 3 0).trans keygen_length
  generalize evalWithAnswerFn h (htLeavesM seed 3 0 none []) = lv at e ⊢
  rw [compBlocks_bind, compBlocks_pure, cost_htLevels, List.length_drop, List.length_take, List.length_map, e, keygen_levels]

/-! ### Verify: few-time layer -/

theorem cost_ftsNode (h : Hash) (pos r ow d idx : Nat) (a b : Node) :
    compBlocks h (ftsNodeM pos r ow d idx a b) = 1 + bgsNodeExtra pos r d := by
  rw [ftsNodeM, compBlocks_bind, compBlocks_pure,
    compBlocks_repHashM h _ _ _ fun j x => blocks_wireBgsNodeRep pos r ow d idx j x, blocks_wireBgsNode, Nat.add_zero]

theorem cost_ftsClimb (h : Hash) (pos r ow : Nat) (ds : List Nat) (eds : Nat → Node) : ∀ n idx cur,
    compBlocks h (ftsVerifyClimbM pos r ow ds eds n idx cur) =
      (∑ d ∈ Finset.range n, (cap r d + ds.getD d 0)) +
        if r = 0 then n + if 0 < n ∧ posSh pos = 0 then 1 else 0 else n - 1
  | 0, _, _ => by rw [ftsVerifyClimbM, compBlocks_pure, Finset.sum_range_zero]; split_ifs <;> omega
  | d + 1, idx, cur => by
    rw [ftsVerifyClimbM, Finset.sum_range_succ]
    simp only [compBlocks_bind, cost_ftsChain]
    by_cases c : r ≠ 0 ∧ d = 0
    · obtain ⟨c1, rfl⟩ := c
      rw [if_pos ⟨c1, rfl⟩, compBlocks_pure, if_neg c1, Finset.sum_range_zero]; omega
    · rw [if_neg c, compBlocks_bind, cost_ftsNode, cost_ftsClimb h pos r ow ds eds d, bgsNodeExtra]
      split_ifs <;> omega

theorem digits_mem (c : Choice) {r : Nat} (hr : r < 15) : c.digits r ∈ words r := by
  rw [Choice.digits, dif_pos hr, digitsOf]
  have : (c.wd ⟨r, hr⟩).val < (words r).length := (c.wd ⟨r, hr⟩).isLt.trans_eq (words_length r hr).symm
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this, Option.getD_some]
  exact List.getElem_mem this

/-- Cost of round `r`. -/
def rdCost (r : Nat) : Nat :=
  (∑ d ∈ Finset.range (roundL r), cap r d) + roundE r + (if r = 0 then roundL r else roundL r - 1) + if r = 14 then 0 else 1

theorem caps_length : ∀ r < 15, (caps r).length = roundL r + if r = 14 then 1 else 0 := by decide

theorem cost_ftsRounds (h : Hash) (gd : GoodDigest) (p : ParsedSig) : ∀ n t, n ≤ 15 →
    compBlocks h (ftsVerifyRoundsM gd p n t) = (∑ r ∈ Finset.range n, rdCost r) + if 0 < n ∧ gd.pos.sh = 0 then 1 else 0
  | 0, _, _ => by simp [ftsVerifyRoundsM]
  | r + 1, t, hn => by
    have hw := words_spec r (by omega) _ (digits_mem gd.ch (r := r) (by omega))
    have hs := sum_getD _ _ (hw.1.trans (caps_length r (by omega)))
    rw [hw.2.1] at hs
    rw [ftsVerifyRoundsM, Finset.sum_range_succ, rdCost]
    by_cases c : r = 14
    · subst c
      rw [if_pos rfl, Finset.sum_range_succ] at hs
      simp only [if_true, compBlocks_bind, cost_ftsChain, cost_ftsClimb]
      rw [cost_ftsRounds h gd p 14 _ (by omega), Finset.sum_add_distrib]
      change _ + (gd.ch.digits 14).getD 2 0 = _ at hs
      rw [← hs]
      simp only [show ¬ ((14 : Nat) = 0) by decide, show (0 : Nat) < 14 by decide, show (0 : Nat) < 14 + 1 by decide,
        if_false, true_and]
      omega
    · rw [if_neg c, Nat.add_zero] at hs
      simp only [if_neg c, compBlocks_bind, compBlocks_pure, compBlocks_hQuery, blocks_wireBgsMerge, cost_ftsClimb, posSh_nat]
      rw [cost_ftsRounds h gd p r _ (by omega), Finset.sum_add_distrib, hs]
      by_cases r0 : r = 0
      · subst r0; simp only [roundL, if_true]; split_ifs <;> omega
      · split_ifs <;> omega

theorem cost_ftsTree (h : Hash) (pos : Nat) (sib : Nat → Node) : ∀ n k idx cur,
    compBlocks h (ftsVerifyTreeM pos sib n k idx cur) = ((List.range' k n).map fun j => 1 + bgsMerkleExtra pos j).sum
  | 0, _, _, _ => rfl
  | n + 1, k, idx, cur => by
    rw [ftsVerifyTreeM]
    simp only [compBlocks_bind, ftsMerkleM, compBlocks_pure,
      compBlocks_repHashM h _ _ _ fun j x => blocks_wireBgsMerkleRep pos k (idx / 2) j x, blocks_wireBgsMerkle,
      cost_ftsTree h pos sib n, List.range'_succ, List.map_cons, List.sum_cons, Nat.add_zero]

theorem rounds_total : ∑ r ∈ Finset.range 15, rdCost r = 553 := by decide +kernel

theorem ftsTree_sum : ∀ sh < 3,
    ((List.range' 0 (3 + sh)).map fun j => 1 + if sh ≤ j + 1 then 1 else 0).sum + (if sh = 0 then 1 else 0) = 7 + sh := by
  decide

theorem cost_ftsVerify (h : Hash) (gd : GoodDigest) (p : ParsedSig) : compBlocks h (ftsVerifyM gd p) = 560 + gd.pos.sh := by
  have hsh : gd.pos.sh < 3 := by unfold HTPos.sh shallow; split_ifs <;> omega
  have hts := ftsTree_sum gd.pos.sh hsh
  rw [ftsVerifyM]
  simp only [compBlocks_bind, compBlocks_pure, cost_ftsTree, bgsMerkleExtra, posSh_nat]
  rw [cost_ftsRounds h gd p 15 _ le_rfl, rounds_total, HTPos.uLog]
  have e1 : 4 + gd.pos.sh - 1 = 3 + gd.pos.sh := by omega
  rw [e1]
  split_ifs at hts ⊢ <;> omega

/-! ### Verify: hypertree -/

theorem cost_htClimb (h : Hash) (l tree : Nat) : ∀ n k idx cur raw path, compBlocks h (htVerifyClimbM l tree n k idx cur raw path) =
    ((List.range' k n).map fun j => 1 + htNodeExtra l j).sum
  | 0, _, _, _, _, _ => rfl
  | n + 1, k, idx, cur, raw, path => by
    rw [htVerifyClimbM]
    simp only [compBlocks_bind, cost_htNode]
    rw [cost_htClimb h l tree n, List.range'_succ, List.map_cons, List.sum_cons]

theorem climb_sum : ∀ l < 4, ∀ s < 2, (s = 1 → htDeep l < htN l) →
    ((List.range' s (htHeight l - s - 1)).map fun j => 1 + htNodeExtra l j).sum + s =
    htHeight l - 1 + htDbl l := by decide +kernel

theorem decodeHWots_sum {l : Nat} (hl : l < 4) {a : BitVec 256} {ds : List Nat} {c : Nat} (e : decodeHWots l a = some (ds, c)) :
    ds.length = htL l ∧ ds.sum = htV l := by
  simp only [decodeHWots] at e
  split_ifs at e
  have e1 : unrankWots l (hWotsX a % N_HTX l) = ds := congrArg Prod.fst (Option.some.inj e)
  rw [← e1]
  exact unrankWots_sum hl (Nat.mod_lt _ (by interval_cases l <;> decide))

/-- Cost of layer `l`, plus 1 for a shallow leaf. -/
def lyCost (l : Nat) : Nat := htV l + (htHeight l - 1 + htDbl l) + 7 + htLeafExtra l

theorem cost_layer (h : Hash) (p : HTPos) (sg : ParsedSig) {l : Nat} (hl : l < 4) (msg : Node × Node) :
    compBlocks h (verifyLayerM p sg l msg) + shallow l (p.leafAt l) ≤ lyCost l := by
  have hs : shallow l (p.leafAt l) < 2 := by unfold shallow; split_ifs <;> omega
  have hn : p.leafAt l < htN l := by
    interval_cases l
    exacts [p.lf0.isLt, p.lf1.isLt, p.lf2.isLt, p.lf3.isLt]
  have hc := climb_sum l hl _ hs (by unfold shallow; intro h1; split_ifs at h1; omega)
  rw [verifyLayerM]
  simp only [compBlocks_bind, compBlocks_hQuery, blocks_wireHWots]
  generalize evalWithAnswerFn h (hQuery _) = a
  rcases e : decodeHWots l a with _ | ⟨ds, carry⟩
  · simp only [compBlocks_pure, lyCost]; omega
  have hd := decodeHWots_sum hl e
  have hd' := sum_getD _ _ hd.1
  rw [hd.2] at hd'
  dsimp only
  rcases auth0Join l (sg.carried (l + 1)) carry with _ | auth0
  · simp only [compBlocks_pure, lyCost]; omega
  rw [compBlocks_bind, compBlocks_seqM]
  simp only [cost_htChain, Nat.zero_add, hd']
  generalize evalWithAnswerFn h (seqM _ _ _) = ends
  rw [compBlocks_bind, compBlocks_repHashM h _ _ _ fun j x => blocks_wireWotsLeafRep l (htTree l p.nat) (p.leafAt l) j x,
    blocks_wireWotsLeaf]
  generalize evalWithAnswerFn h (repHashM _ _ _) = la
  rw [compBlocks_bind, cost_htClimb]
  generalize evalWithAnswerFn h (htVerifyClimbM _ _ _ _ _ _ _ _) = res
  rcases res with ⟨nd, _⟩
  dsimp only
  split_ifs <;> simp only [compBlocks_pure, lyCost, WOTS_LEAF_BLOCKS] <;> omega

theorem layers_total : lyCost 0 + lyCost 1 + lyCost 2 + lyCost 3 = 1724 := by decide

theorem cost_verifyTopOpt (h : Hash) (pk : PublicKey) (lf3 : Nat) (nd3 : Node) (rem carry : Nat) (authTop0 : Node) :
    compBlocks h (verifyTopOptM pk lf3 nd3 rem carry authTop0) ≤ 2 := by
  unfold verifyTopOptM
  simp only [compBlocks_bind, cost_htNode]
  have h8 : htNodeExtra 3 8 = 0 := by decide
  rw [h8]
  split_ifs
  · simp only [compBlocks_pure]; omega
  · cases authTopJoin rem carry 1 with
    | none => simp only [compBlocks_pure]; omega
    | some authTop1 => simp only [compBlocks_bind, compBlocks_pure, cost_htNode, h8]; omega

theorem cost_verifyTop (h : Hash) (pk : PublicKey) (lf3 : Nat) (nd3 : Node) (rem carry : Nat) (authTop0 : Node) :
    compBlocks h (verifyTopM pk lf3 nd3 rem carry authTop0) ≤ 2 := by
  rw [verifyTopM, compBlocks_bind, compBlocks_pure, Nat.add_zero]
  exact cost_verifyTopOpt h pk lf3 nd3 rem carry authTop0

end Counts

open Counts Wire

theorem compBlocks_keygenIdeal (h : Hash) (sk : SecretKey) : compBlocks h (keygenIdeal sk) = KEYGEN_COMPS := by
  rw [keygenIdeal, compBlocks_bind, cost_topTree]
  generalize evalWithAnswerFn h (htTreeM (skSeedOf sk) 3 0 none []) = y
  obtain ⟨lv, m⟩ := y
  rw [compBlocks_bind, compBlocks_pure, cost_htNode]
  rfl

/-- On every route; a rejected signature may cost less. -/
theorem compBlocks_verifyIdeal_le (h : Hash) (pk : PublicKey) (msg : Message) (sig : Sig) :
    compBlocks h (verifyIdeal pk msg sig) ≤ VERIFY_COMPS := by
  have T := layers_total
  unfold verifyIdeal
  generalize decodeSig sig = o
  clear sig
  rcases o with _ | sg
  · simp only [compBlocks_pure]; omega
  simp only [compBlocks_bind, compBlocks_hQuery, blocks_wireHMsg, VERIFY_COMPS]
  generalize evalWithAnswerFn h (hQuery _) = a
  rcases decodeHMsg a with _ | ⟨gd, carry⟩
  · simp only [compBlocks_pure]; omega
  dsimp only
  rcases authTopJoin sg.authTopRem carry 0 with _ | authTop0
  · simp only [compBlocks_pure]; omega
  simp only [compBlocks_bind, cost_ftsVerify]
  have c0 := fun m => cost_layer h gd.pos sg (l := 0) (by decide) m
  have c1 := fun m => cost_layer h gd.pos sg (l := 1) (by decide) m
  have c2 := fun m => cost_layer h gd.pos sg (l := 2) (by decide) m
  have c3 := fun m => cost_layer h gd.pos sg (l := 3) (by decide) m
  have d1 := c1 0
  have d3 := c3 0
  have hsh : gd.pos.sh = shallow 1 (gd.pos.leafAt 1) + shallow 3 (gd.pos.leafAt 3) := rfl
  generalize evalWithAnswerFn h (ftsVerifyM gd sg) = m0
  replace c0 := c0 m0
  rcases evalWithAnswerFn h (verifyLayerM gd.pos sg 0 m0) with _ | m1
  · simp only [compBlocks_pure]; omega
  simp only [compBlocks_bind]
  replace c1 := c1 m1
  rcases evalWithAnswerFn h (verifyLayerM gd.pos sg 1 m1) with _ | m2
  · simp only [compBlocks_pure]; omega
  simp only [compBlocks_bind]
  replace c2 := c2 m2
  rcases evalWithAnswerFn h (verifyLayerM gd.pos sg 2 m2) with _ | m3
  · simp only [compBlocks_pure]; omega
  simp only [compBlocks_bind]
  replace c3 := c3 m3
  rcases evalWithAnswerFn h (verifyLayerM gd.pos sg 3 m3) with _ | ⟨nd3, _⟩
  · simp only [compBlocks_pure]; omega
  dsimp only
  have ct := cost_verifyTop h pk gd.pos.lf3.val nd3 sg.authTopRem carry authTop0
  omega

end ShrincsGolfCandidate.S2795.Scheme

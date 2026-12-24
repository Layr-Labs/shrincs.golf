-- Modified 2026-12-18 by Kasimir. Use the paired 2,753-byte wire and matching carry.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.SkelScheme
import ShrincsGolfCandidate.Match.BudCode
import ShrincsGolfCandidate.Match.CodeWDigBud
import ShrincsGolfCandidate.S2795.Counts
import ShrincsGolfCandidate.S2795.Infra
set_option debug.skipKernelTC true

/-!
# Compressions of verify (`BudCount.lean`)

From `S2795/Counts.lean`. `compBlocks_verifyIdeal_le`: at most `UNPAIRED_COMPS` for every oracle and every input.
-/

namespace ShrincsGolfCandidate.S2769.Bud

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM compBlocks compBlocks_pure compBlocks_hQuery compBlocks_bind compBlocks_seqM eval_seqM)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind onlyQueries_mono)
open scoped BigOperators ENNReal

export ShrincsGolfCandidate.S2795.Scheme.Counts (cntRow cntRow_eq totRow totRow_eq unrankHalf_spec splitFind_spec sum_getD)
open ShrincsGolfCandidate.S2795 (cntW splitFind unrankHalf)
open ShrincsGolfCandidate.CodeW (words words_spec words_length)

/-! ### Parts -/

theorem unrankWots_sum {l r : Nat} (hl : l < 4) (hr : r < N_HTX l) :
    (unrankWots l r).length = htL l ∧ (unrankWots l r).sum = htV l := by
  have hw := (wots_cut hl _).1 (unrankWots_ok hl hr)
  exact ⟨hw.1, hw.2.2⟩

theorem cost_htChain (h : Hash) (l tree lf ch : Nat) : ∀ n st nd, compBlocks h (htChainM l tree lf ch st n nd) = n
  | 0, _, _ => rfl
  | n + 1, st, nd => by
    rw [htChainM, compBlocks_bind, compBlocks_hQuery, blocks_wireF, cost_htChain h l tree lf ch n]; omega

theorem foldA_add (l : Nat) : Fold.foldA l + 3 = htL l := by unfold Fold.foldA htL; split <;> omega

theorem blocks_wireFold (l tree lf c st : Nat) (x : Node) (t : Node × Node) : (Scheme.Fold.wireFold l tree lf c st x t).blocks = 1 := mkQuery_blocks 1 (by decide) _
theorem blocks_wireFoldLeaf (l tree lf nonce : Nat) (es : List Node) : (Scheme.Fold.wireFoldLeaf l tree lf nonce es).blocks = 1 := mkQuery_blocks 1 (by decide) _

theorem cost_foldChain (h : Hash) (l tree lf ch : Nat) (es : List Node) : ∀ n st nd, compBlocks h (Scheme.Fold.foldChainM l tree lf ch es st n nd) = n
  | 0, _, _ => rfl
  | n + 1, st, nd => by
    rw [Scheme.Fold.foldChainM, compBlocks_bind, compBlocks_hQuery, blocks_wireFold, cost_foldChain h l tree lf ch es n]; omega

theorem cost_ftsChain (h : Hash) (pos r ow d idx : Nat) : ∀ n st nd, compBlocks h (ftsChainM pos r ow d idx st n nd) = n
  | 0, _, _ => rfl
  | n + 1, st, nd => by
    rw [ftsChainM, compBlocks_bind, compBlocks_hQuery, blocks_wireBgsGuard, cost_ftsChain h pos r ow d idx n]; omega

theorem cost_coefs (h : Hash) (seed : BitVec 128) (l tree : Nat) :
    compBlocks h (coefsM seed l tree) = htCalls l := by
  simp only [coefsM, compBlocks_bind, compBlocks_seqM, compBlocks_pure, compBlocks_hQuery,
    wireHtCall, blocks_wirePrfHt, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, Nat.add_zero]

theorem keygen_leaves : htCalls 3 + htN 3 * (htL 3 * (htW 3 - 1)) = KEYGEN_LEAVES := by
  exact Nat.add_comm _ _

theorem cost_ftsNode (h : Hash) (pos r ow d idx nonce : Nat) (a b : Node) : compBlocks h (ftsNodeM pos r ow d idx nonce a b) = 1 := by
  rw [ftsNodeM, compBlocks_bind, compBlocks_pure, compBlocks_hQuery]
  split <;> rfl

open ShrincsGolfCandidate.CodeW (capAt capsAt wordsAt wordsAt_ok)

theorem cost_ftsClimb (h : Hash) (U pos r ow nonce : Nat) (ds : List Nat) (eds : Nat → Node) :
    ∀ n idx cur, compBlocks h (ftsVerifyClimbM U pos r ow nonce ds eds n idx cur) =
      (∑ d ∈ Finset.range n, (capAt U ow r d + ds.getD d 0)) + (n - 1)
  | 0, _, _ => by rw [ftsVerifyClimbM, compBlocks_pure, Finset.sum_range_zero]
  | d + 1, idx, cur => by
    rw [ftsVerifyClimbM, Finset.sum_range_succ]
    simp only [compBlocks_bind, cost_ftsChain]
    by_cases c : d = 0
    · subst c
      rw [if_pos rfl, compBlocks_pure, Finset.sum_range_zero]; omega
    · rw [if_neg c, compBlocks_bind, cost_ftsNode, cost_ftsClimb h U pos r ow nonce ds eds d]
      omega

private theorem digitsAt_mem (U : Nat) (c : Choice) {r : Nat} (hr : r < 15) :
    c.digitsAt U r ∈ wordsAt U (owner U c r) r := by
  rw [CodeW.Choice.digitsAt, dif_pos hr, CodeW.digitsAt]
  have hi := (c.wd ⟨r, hr⟩).isLt.trans_eq (wordsAt_ok U (owner U c r) r hr).1.symm
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

/-- Cost of the two chains at each edge, binary joins and one base merge. -/
def rdCost (U ow r : Nat) : Nat :=
  (∑ d ∈ Finset.range (roundL r), capAt U ow r d) + roundE r + (roundL r - 1) +
    if r = 14 then 0 else 1

private theorem capsAt_length (U ow r : Nat) (hr : r < 15) :
    (capsAt U ow r).length = roundL r + if r = 14 then 1 else 0 := by
  unfold capsAt
  by_cases h : r = 1
  · subst r
    simp only [if_true, show 1 ≠ 14 by decide, if_false]
    split_ifs <;> rfl
  · rw [if_neg h]
    interval_cases r <;> rfl

/-! ### Extra merge calls on a verification path -/

open ShrincsGolfCandidate.CodeW.Mean (owner_succ leaf_lt)

private theorem lane_lt (U : Nat) (c : Choice) {r : Nat} (hr : 0 < r) :
    smLane (owner U c r) < 8 := by
  obtain _ | r := r
  · omega
  unfold smLane
  rw [CodeW.owner]
  unfold child
  split <;> omega

/-- Each middle round shifts the two low octal digits up one place. -/
private theorem lane_shift (U : Nat) (c : Choice) {r : Nat} (lo : 2 ≤ r) (hi : r < 14) :
    smLane (owner U c (r + 1)) = owner U c r / 8 % 8 ∧
    owner U c (r + 1) / 8 % 8 = owner U c r % 8 := by
  have hl := leaf_lt c r
  have e : roundL r = 3 := by unfold roundL; rw [if_neg (by omega), if_pos hi]
  rw [e] at hl
  have shift : owner U c (r + 1) / 8 = owner U c r % 64 := by
    rw [owner_succ U c (by omega), child, e, Nat.mod_mul_right_div_self _ 8 64]
    congr 1
    omega
  unfold smLane
  rw [← Nat.div_div_eq_div_mul _ 8 8, shift, Nat.mod_mul_right_div_self _ 8 8,
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 64)]
  exact ⟨rfl, rfl⟩

private theorem lane_digit (U : Nat) (c : Choice) {r i : Nat}
    (lo : 2 ≤ r) (hi : r + i ≤ 14) (hi' : i < 3) :
    owner U c r / 8 ^ (2 - i) % 8 = smLane (owner U c (r + i)) := by
  interval_cases i
  · exact Nat.mod_eq_of_lt (lane_lt U c (r := r) (by omega))
  · exact (lane_shift U c lo (by omega)).1.symm
  · rw [(lane_shift U c (r := r + 1) (by omega) (by omega)).1,
      (lane_shift U c lo (by omega)).2]
    exact congrArg (· % 8) (Nat.div_one _)

/-- The mask counts low lanes strictly later in the same four-round block. -/
private theorem ahead_path (U : Nat) (c : Choice) {r n : Nat}
    (lo : 2 ≤ r) (hi : r + n ≤ 14) (hn : n ≤ 3) :
    smAhead (owner U c r) n =
      (((List.range n).map fun i => smLane (owner U c (r + i))).filter (· < 3)).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [smAhead, lane_digit U c lo (by omega) (by omega), ih (by omega) (by omega),
      List.range_succ, List.map_append, List.map_singleton]
    simp only [← List.countP_eq_length_filter, List.countP_append, List.countP_singleton,
      decide_eq_true_eq]

private theorem extra_block (U : Nat) (c : Choice) (r : Nat)
    (lo : 2 ≤ r) (hi : r + 4 ≤ 14) (start : (r - 2) % 4 = 0) :
    (((List.range 4).map (r + ·)).filter fun k =>
      smExtra k (owner U c k) (c.leaf k)).length ≤ 2 := by
  rw [List.filter_map, List.length_map]
  have lanes := smExtra_lanes _ (lane_lt U c (r := r) (by omega))
    _ (lane_lt U c (r := r + 1) (by omega)) _ (lane_lt U c (r := r + 2) (by omega))
    _ (lane_lt U c (r := r + 3) (by omega))
  refine le_of_eq_of_le (congrArg List.length (List.filter_congr ?_)) lanes
  intro i hi'
  rw [List.mem_range] at hi'
  have rest : smRest (r + i) = 3 - i := by unfold smRest; omega
  have step : child (r + i) (owner U c (r + i)) (c.leaf (r + i)) =
      owner U c (r + i + 1) := (owner_succ U c (by omega)).symm
  simp only [Function.comp_apply, smExtra, smMasked, step, rest, show 2 ≤ r + i by omega,
    show r + i < 14 by omega, smLaneAt, show r + i ≠ 1 by omega, if_false, false_or, true_and]
  rw [ahead_path U c (by omega) (by omega) (by omega), Bool.and_comm]
  interval_cases i <;> rfl

private theorem extra_off {r : Nat} (hr : r < 1 ∨ 14 ≤ r) (ow lf : Nat) :
    smExtra r ow lf = false := by
  have h : smMasked r (child r ow lf) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have := smMasked_round h
    omega
  simp only [smExtra, h, Bool.false_and]

theorem smExtra_path (U : Nat) (c : Choice) :
    ((List.range 15).filter fun r => smExtra r (owner U c r) (c.leaf r)).length ≤ 7 := by
  rw [show List.range 15 = [0, 1] ++ (List.range 4).map (2 + ·) ++
      (List.range 4).map (6 + ·) ++ (List.range 4).map (10 + ·) ++ [14] from rfl]
  simp only [List.filter_append, List.length_append, List.filter_cons, List.filter_nil,
    extra_off (r := 0) (by decide),
    extra_off (r := 14) (by decide), Bool.false_eq_true, if_false, List.length_nil]
  have b0 := extra_block U c 2 (by decide) (by decide) (by decide)
  have b1 := extra_block U c 6 (by decide) (by decide) (by decide)
  have b2 := extra_block U c 10 (by decide) (by decide) (by decide)
  split <;> simp only [List.length_cons, List.length_nil] <;> omega

private theorem extraAt_off (U r ow lf : Nat) (hr : r = 0 ∨ r = 14) :
    smExtraAt U r ow lf = false := by
  rcases hr with rfl | rfl <;> simp [smExtraAt, smMaskedAt, smMasks]

/-- Boolean flags of the path, including the stride-32 lane for round 1. -/
def pathFlags (U : Nat) (c : Choice) (r : Nat) : Bool :=
  decide (smLaneAt r (owner U c r) < 3)

private theorem fullMask (a b c : Bool) : (0xff : Nat).testBit (maskClass a b c) = true := by
  revert a b c
  decide +kernel

private theorem extraAt_flag (U : Nat) (c : Choice) {r : Nat} (hr : 1 ≤ r) (hr' : r < 14) :
    (if smExtraAt U r (owner U c r) (c.leaf r) then 1 else 0) =
      maskCharge ((smMasks U).getD r 0) (pathFlags U c r) (pathFlags U c (r + 1))
        (pathFlags U c (r + 2)) (pathFlags U c (r + 3)) := by
  have step : child r (owner U c r) (c.leaf r) = owner U c (r + 1) :=
    (owner_succ U c (by omega)).symm
  rw [smExtraAt, smMaskedAt, step, maskCharge, Bool.and_comm]
  change (if pathFlags U c r && _ then 1 else 0) = _
  by_cases h : r ≤ 11
  · have h1 : owner U c (r + 1) / 8 % 8 = smLane (owner U c (r + 2)) :=
      lane_digit U c (r := r + 1) (i := 1) (by omega) (by omega) (by decide)
    have h2 : owner U c (r + 1) % 8 = smLane (owner U c (r + 3)) := by
      simpa only [show 8 ^ (2 - 2) = 1 by decide, Nat.div_one] using
        lane_digit U c (r := r + 1) (i := 2) (by omega) (by omega) (by decide)
    have hc : smClass (owner U c (r + 1)) =
        maskClass (pathFlags U c (r + 1)) (pathFlags U c (r + 2)) (pathFlags U c (r + 3)) := by
      simp only [smClass, pathFlags, maskClass, smLaneAt, show r + 1 ≠ 1 by omega,
        show r + 2 ≠ 1 by omega, show r + 3 ≠ 1 by omega, if_false, decide_eq_true_eq]
      rw [← h1, ← h2]
      rfl
    rw [hc]
  · have hm : (smMasks U).getD r 0 = 0xff := by interval_cases r <;> rfl
    have hc : (0xff : Nat).testBit (smClass (owner U c (r + 1))) = true := by
      unfold smClass
      split <;> split <;> split <;> decide
    rw [hm, hc, fullMask]

private theorem filter_step (f : Nat → Bool) (n : Nat) :
    ((List.range (n + 1)).filter f).length =
      ((List.range n).filter f).length + if f n then 1 else 0 := by
  rw [List.range_succ, ← List.countP_eq_length_filter, List.countP_append,
    List.countP_singleton, List.countP_eq_length_filter]

private theorem filter_sum (f : Nat → Bool) (n : Nat) :
    ((List.range n).filter f).length = ∑ r ∈ Finset.range n, if f r then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [filter_step, ih, Finset.sum_range_succ]

theorem smExtraAt_path (U : Nat) (c : Choice) :
    ((List.range 15).filter fun r => smExtraAt U r (owner U c r) (c.leaf r)).length =
      maskExtras U (pathFlags U c) := by
  rw [filter_sum, Finset.sum_range_succ]
  simp only [extraAt_off U 14 _ _ (Or.inr rfl), Bool.false_eq_true, if_false, Nat.add_zero]
  rw [Finset.sum_range_eq_add_Ico _ (by decide : 1 ≤ 14)]
  simp only [extraAt_off U 0 _ _ (Or.inl rfl), Bool.false_eq_true, if_false, Nat.zero_add]
  apply Finset.sum_congr rfl
  intro r hr
  exact extraAt_flag U c (Finset.mem_Ico.mp hr).1 (Finset.mem_Ico.mp hr).2

theorem cost_ftsVerifyMerge (h : Hash) (U pos r ow lf : Nat) (t : Node × Node) :
    compBlocks h (ftsVerifyMergeM U pos r ow lf t) = 1 + if smExtraAt U r ow lf then 1 else 0 := by
  by_cases e : smExtraAt U r ow lf <;>
    simp only [ftsVerifyMergeM, e, Bool.false_eq_true, ↓reduceIte, compBlocks_bind, compBlocks_hQuery,
      blocks_wireBgsMerge, compBlocks_pure, Nat.add_zero]

theorem cost_ftsRounds (h : Hash) (gd : GoodDigest) (p : ParsedSig) : ∀ n t, n ≤ 15 →
    compBlocks h (ftsVerifyRoundsM gd p n t) = (∑ r ∈ Finset.range n, rdCost gd.pos.U (gd.owner r) r) +
      ((List.range n).filter fun r => smExtraAt gd.pos.U r (gd.owner r) (gd.ch.leaf r)).length
  | 0, _, _ => rfl
  | r + 1, t, hn => by
    have hr : r < 15 := by omega
    have hw := (wordsAt_ok gd.pos.U (gd.owner r) r hr).2 _ (digitsAt_mem gd.pos.U gd.ch hr)
    have hs := sum_getD _ _ (hw.1.trans (capsAt_length gd.pos.U (gd.owner r) r hr))
    rw [hw.2.1] at hs
    rw [ftsVerifyRoundsM, Finset.sum_range_succ, filter_step, rdCost]
    by_cases c : r = 14
    · subst c
      rw [if_pos rfl, Finset.sum_range_succ] at hs
      simp only [if_true, compBlocks_bind, cost_ftsChain, cost_ftsClimb,
        extraAt_off gd.pos.U 14 _ _ (Or.inr rfl), Bool.false_eq_true, if_false]
      rw [cost_ftsRounds h gd p 14 _ (by omega), Finset.sum_add_distrib]
      change _ + (gd.ch.digitsAt gd.pos.U 14).getD 2 0 = _ at hs
      omega
    · rw [if_neg c, Nat.add_zero] at hs
      simp only [if_neg c, compBlocks_bind, cost_ftsVerifyMerge, cost_ftsClimb]
      rw [cost_ftsRounds h gd p r _ (by omega), Finset.sum_add_distrib, hs]
      omega

private theorem rdCost_ne_one (U ow r : Nat) (hr : r ≠ 1) :
    rdCost U ow r = rdCost 16 0 r := by
  simp only [rdCost, capAt, capsAt, if_neg hr]

private theorem rdCost_one (U ow : Nat) :
    rdCost U ow 1 = if U = 16 ∧ ¬ CodeW.lane1 ow < 3 then 37 else 36 := by
  unfold rdCost capAt capsAt
  simp only [if_true, roundL, show 1 < 2 by decide, roundE, Nat.reduceEqDiff, if_false]
  by_cases hu : U = 16
  · by_cases hl : CodeW.lane1 ow < 3 <;> simp only [hu, hl, true_and, not_true,
      not_false_eq_true, if_true, if_false] <;> decide +kernel
  · simp only [hu, if_false, false_and]
    decide +kernel

theorem rounds_total (U : Nat) (c : Choice) :
    ∑ r ∈ Finset.range 15, rdCost U (owner U c r) r =
      if U = 16 ∧ pathFlags U c 1 = false then 522 else 521 := by
  have h : ∑ r ∈ Finset.range 15, (if r = 1 then 0 else rdCost 16 0 r) = 485 := by
    decide +kernel
  have he (r : Nat) : rdCost U (owner U c r) r =
      (if r = 1 then rdCost U (owner U c 1) 1 else 0) +
      (if r = 1 then 0 else rdCost 16 0 r) := by
    by_cases e : r = 1
    · subst r; simp
    · simp [e, rdCost_ne_one U _ r e]
  rw [Finset.sum_congr rfl (fun r _ => he r), Finset.sum_add_distrib, h]
  simp only [Finset.sum_ite_eq', Finset.mem_range, show 1 < 15 by decide,
    if_true, rdCost_one, pathFlags, smLaneAt, decide_eq_false_iff_not]
  split <;> rfl

theorem cost_ftsRounds_full (h : Hash) (gd : GoodDigest) (p : ParsedSig) (t : Node × Node) :
    compBlocks h (ftsVerifyRoundsM gd p ROUNDS t) =
      (if gd.pos.U = 16 ∧ pathFlags gd.pos.U gd.ch 1 = false then 522 else 521) +
      maskExtras gd.pos.U (pathFlags gd.pos.U gd.ch) := by
  rw [cost_ftsRounds h gd p ROUNDS t (by decide)]
  exact congrArg₂ (· + ·) (rounds_total gd.pos.U gd.ch) (smExtraAt_path gd.pos.U gd.ch)

theorem decodeHWots_sum {l : Nat} (hl : l < 4) {a : BitVec 256} {ds : List Nat} {c : Nat} (e : decodeHWots l a = some (ds, c)) :
    ds.length = htL l ∧ ds.sum = htV l := by
  simp only [decodeHWots] at e
  split_ifs at e
  have e1 : unrankWots l (hWotsX a % N_HTX l) = ds := congrArg Prod.fst (Option.some.inj e)
  rw [← e1]
  exact unrankWots_sum hl (Nat.mod_lt _ (by interval_cases l <;> decide))

theorem climb_cost (h : Hash) {ask : Nat → Nat → Node → Node → Query} (ha : ∀ k i a b, (ask k i a b).blocks = 1) (sib : Nat → Node → Node) :
    ∀ n k idx cur, compBlocks h (climbM ask sib n k idx cur) = n
  | 0, _, _, _ => rfl
  | n + 1, k, idx, cur => by
    rw [climbM]
    simp only [compBlocks_bind, compBlocks_hQuery, ha, climb_cost h ha sib n]
    omega

theorem blocks_HN (l tree i k n : Nat) (a b : Node) : (wireHN l tree i k n a b).blocks = 1 := mkQuery_blocks 1 (by decide) _
theorem blocks_rootN (pos ow n : Nat) (a b : Node) : (wireRootN pos ow n a b).blocks = 1 := mkQuery_blocks 1 (by decide) _

theorem cost_ftsVerify (h : Hash) (gd : GoodDigest) (p : ParsedSig) :
    compBlocks h (ftsVerifyM gd p) ≤ 532 + gd.pos.sh := by
  rw [ftsVerifyM]
  simp only [compBlocks_bind, compBlocks_pure, compBlocks_hQuery, blocks_rootN,
    climb_cost h (fun k i a b => blocks_wireBgsMerkle _ k i a b)]
  rw [cost_ftsRounds_full, HTPos.uLog]
  have hr := maskRounds_le gd.pos.U (pathFlags gd.pos.U gd.ch)
  omega

theorem cost_pkChainM (h : Hash) (p : Node × Node) : compBlocks h (pkChainM p) = 3 := by
  simp only [pkChainM, compBlocks_bind, compBlocks_hQuery, blocks_HN, blocks_wireHRep, compBlocks_pure]

private theorem fold_walk_cost (h : Hash) (r : S54F.Row) (a : S54F.Address)
    (v : S54F.Table) (c n st : Nat) (x : Node) :
    compBlocks h (r.walkM a v c n st x) = n := by
  induction n generalizing st x with
  | zero => rfl
  | succ n ih =>
    have hq : (r.query a v c st x).blocks = 1 := by unfold S54F.Row.query; split <;> rfl
    rw [S54F.Row.walkM, compBlocks_bind, compBlocks_hQuery, hq,
      compBlocks_bind, ih, compBlocks_pure]
    omega

private theorem fold_run_cost (h : Hash) (r : S54F.Row) (a : S54F.Address) (d : S54F.Digits)
    (x : S54F.Sends) (n : Nat) :
    compBlocks h (r.runM a d x n) = ∑ c ∈ Finset.range n, d c := by
  induction n with
  | zero => rw [S54F.Row.runM, compBlocks_pure, Finset.sum_range_zero]
  | succ n ih =>
    rw [S54F.Row.runM, compBlocks_bind, ih, compBlocks_bind, fold_walk_cost, compBlocks_pure,
      Nat.add_zero, Finset.sum_range_succ]

private theorem fold_cost (h : Hash) (l tree lf nonce : Nat) (ds : List Nat) (x : Nat → Node)
    (hl : l < 4) (hd : ds.length = htL l ∧ ds.sum = htV l) :
    compBlocks h (Scheme.Fold.foldLeafM l tree lf nonce ds x) = htV l + 1 := by
  have hs : (Fold.row l).size = htL l := by interval_cases l <;> rfl
  rw [Scheme.Fold.foldLeafM, S54F.Row.foldM, compBlocks_bind, fold_run_cost, hs]
  simp only [S54F.Row.leafM, compBlocks_bind, compBlocks_hQuery, compBlocks_pure,
    show ∀ v, ((Fold.row l).finish (Scheme.Fold.address tree lf) nonce v).blocks = 1 from fun _ => rfl,
    Nat.add_zero]
  rw [sum_getD _ _ hd.1, hd.2]

/-- Cost of layer `l`, plus 1 for a shallow leaf. -/
def lyCost (l : Nat) : Nat := htV l + htHeight l + 1 + dblN l + if l = 3 then 3 else 0

theorem cost_layer (h : Hash) (p : HTPos) (sg : ParsedSig) (pkSum authTop : Nat) {l : Nat} (hl : l < 4) (msg : Node × Node) :
    compBlocks h (verifyLayerM p sg pkSum authTop l msg) + shallow l (p.leafAt l) ≤ lyCost l := by
  have hs : shallow l (p.leafAt l) < 2 := by unfold shallow; split_ifs <;> omega
  have hH : 9 ≤ htHeight l := by interval_cases l <;> decide
  rw [verifyLayerM]
  simp only [compBlocks_bind, compBlocks_hQuery, blocks_wireHWots]
  generalize evalWithAnswerFn h (hQuery _) = a
  rcases e : decodeHWots l a with _ | ⟨ds, carry⟩
  · simp only [compBlocks_pure, lyCost]; omega
  have hd := decodeHWots_sum hl e
  dsimp only
  by_cases ok : Fold.FoldOK l ds
  swap
  · rw [if_pos ok]; simp only [compBlocks_pure, lyCost]; omega
  rw [if_neg (not_not.2 ok)]
  rcases auth0Join l (sg.carried l) carry with _ | auth0
  · simp only [compBlocks_pure, lyCost]; omega
  simp only [compBlocks_bind, fold_cost h _ _ _ _ ds _ hl hd, compBlocks_hQuery,
    lyCost, blocks_HN, climb_cost h (fun k i a b => blocks_HN l _ i k 0 a b), pathLen]
  by_cases c : l = 3
  · simp only [if_pos c, compBlocks_bind, compBlocks_pure, cost_pkChainM]
    omega
  · simp only [if_neg c, compBlocks_pure]
    omega

theorem layers_total : lyCost 0 + lyCost 1 + lyCost 2 + lyCost 3 = 1726 := by decide

-- Keep the verifier's match motives independent of the concrete decoders and layer programs.
private def verifyBody (decoded : Option ParsedSig) (query : RVal → Message → Query) (msg : Message)
    (digest : BitVec 256 → Option (GoodDigest × Nat)) (join : Nat → Nat → Option Nat)
    (pad : HTPos → ParsedSig → Bool)
    (fts : GoodDigest → ParsedSig → OracleComp HashSpec (Node × Node))
    (ps : Nat) (lay : HTPos → ParsedSig → Nat → Nat → Nat → Node × Node →
      OracleComp HashSpec (Option ((Node × Node) × PublicKey))) (pk : PublicKey) : OracleComp HashSpec Bool := do
  match decoded with
  | none => pure false
  | some sg => do
    let a ← hQuery (query (widen sg.r) msg)
    match digest a with
    | none => pure false
    | some (gd, carry) => match join sg.authTopRem carry with
      | none => pure false
      | some authTop =>
        if !pad gd.pos sg then pure false
        else do
          let m0 ← fts gd sg
          match ← lay gd.pos sg ps authTop 0 m0 with
          | none => pure false
          | some (m1, _) => match ← lay gd.pos sg ps authTop 1 m1 with
            | none => pure false
            | some (m2, _) => match ← lay gd.pos sg ps authTop 2 m2 with
              | none => pure false
              | some (m3, _) => match ← lay gd.pos sg ps authTop 3 m3 with
                | none => pure false
                | some (_, pk') => pure (pk' == pk)

private theorem verifyBody_eq (pk : PublicKey) (msg : Message) (sig : Sig) :
    verifyIdeal pk msg sig =
    verifyBody (decodeSig sig) wireHMsg msg decodeHMsg authTopJoin padOK ftsVerifyM
      (pkUnpackSum pk) verifyLayerM pk := by
  unfold verifyIdeal verifyBody
  generalize decodeSig sig = decoded, decodeHMsg = digest, authTopJoin = join
  as_aux_lemma => rfl

private theorem compBlocks_verifyBody_le (h : Hash) (decoded : Option ParsedSig) (query : RVal → Message → Query) (msg : Message)
    (digest : BitVec 256 → Option (GoodDigest × Nat)) (join : Nat → Nat → Option Nat)
    (pad : HTPos → ParsedSig → Bool)
    (fts : GoodDigest → ParsedSig → OracleComp HashSpec (Node × Node))
    (ps : Nat) (lay : HTPos → ParsedSig → Nat → Nat → Nat → Node × Node →
      OracleComp HashSpec (Option ((Node × Node) × PublicKey))) (pk : PublicKey)
    (hquery : ∀ r m, (query r m).blocks = 1)
    (hfts : ∀ gd sg, compBlocks h (fts gd sg) ≤ 532 + gd.pos.sh)
    (hlay : ∀ p sg t {l : Nat}, l < 4 → ∀ m,
      compBlocks h (lay p sg ps t l m) + shallow l (p.leafAt l) ≤ lyCost l) :
    compBlocks h (verifyBody decoded query msg digest join pad fts ps lay pk) ≤ UNPAIRED_COMPS := by
  have T := layers_total
  unfold verifyBody
  rcases decoded with _ | sg
  · simp only [compBlocks_pure]; omega
  simp only [compBlocks_bind, compBlocks_hQuery, hquery, UNPAIRED_COMPS]
  generalize evalWithAnswerFn h (hQuery _) = a
  rcases digest a with _ | ⟨gd, carry⟩
  · simp only [compBlocks_pure]; omega
  dsimp only
  rcases join sg.authTopRem carry with _ | authTop
  · simp only [compBlocks_pure]; omega
  dsimp only
  by_cases hpad : (!pad gd.pos sg) = true
  · rw [if_pos hpad]; simp only [compBlocks_pure]; omega
  rw [if_neg hpad]
  simp only [compBlocks_bind]
  have hf := hfts gd sg
  have c0 := fun m => hlay gd.pos sg authTop (l := 0) (by decide) m
  have c1 := fun m => hlay gd.pos sg authTop (l := 1) (by decide) m
  have c2 := fun m => hlay gd.pos sg authTop (l := 2) (by decide) m
  have c3 := fun m => hlay gd.pos sg authTop (l := 3) (by decide) m
  have d1 := c1 0
  have d3 := c3 0
  have hsh : gd.pos.sh = shallow 1 (gd.pos.leafAt 1) + shallow 3 (gd.pos.leafAt 3) := rfl
  generalize evalWithAnswerFn h (fts gd sg) = m0
  replace c0 := c0 m0
  rcases evalWithAnswerFn h (lay gd.pos sg ps authTop 0 m0) with _ | ⟨m1, _⟩
  · simp only [compBlocks_pure]; omega
  simp only [compBlocks_bind]
  replace c1 := c1 m1
  rcases evalWithAnswerFn h (lay gd.pos sg ps authTop 1 m1) with _ | ⟨m2, _⟩
  · simp only [compBlocks_pure]; omega
  simp only [compBlocks_bind]
  replace c2 := c2 m2
  rcases evalWithAnswerFn h (lay gd.pos sg ps authTop 2 m2) with _ | ⟨m3, _⟩
  · simp only [compBlocks_pure]; omega
  simp only [compBlocks_bind]
  replace c3 := c3 m3
  rcases evalWithAnswerFn h (lay gd.pos sg ps authTop 3 m3) with _ | ⟨_, raw⟩
  · simp only [compBlocks_pure]; omega
  simp only [compBlocks_pure]; omega

/-- Each of the six routes has the same maximum compression allowance. -/
theorem verify_route (p : HTPos) (f : Nat → Bool) :
    1 + ((if p.U = 16 ∧ f 1 = false then 522 else 521) + maskExtras p.U f) +
      p.uLog + (lyCost 0 + lyCost 1 + lyCost 2 + lyCost 3 - p.sh) ≤ UNPAIRED_COMPS := by
  rw [layers_total, HTPos.uLog]
  refine verifyMask_le p.U f p.sh ?_
  unfold HTPos.sh shallow
  split_ifs <;> decide

theorem verify_compression_allowance : 5024 * VERIFY_COMPS ≤ 4121 * S_BYTES := by
  simpa only [Nat.mul_comm 5024] using verify_comps_le_limit

/-- All oracle answers and all inputs, including rejection. -/
theorem compBlocks_verifyIdeal_le (h : Hash) (pk : PublicKey) (msg : Message) (sig : Sig) :
    compBlocks h (verifyIdeal pk msg sig) ≤ UNPAIRED_COMPS := by
  rw [verifyBody_eq]
  exact compBlocks_verifyBody_le h _ _ _ _ _ _ _ _ _ _ blocks_wireHMsg (cost_ftsVerify h)
    (fun p sg t => cost_layer h p sg (pkUnpackSum pk) t)

end ShrincsGolfCandidate.S2769.Bud

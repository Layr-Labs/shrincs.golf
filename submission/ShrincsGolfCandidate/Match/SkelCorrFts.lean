import ShrincsGolfCandidate.Match.Bind2Fts
import ShrincsGolfCandidate.S2795.CorrectHt
import ShrincsGolfCandidate.S2795.RedDiscFts
import Mathlib.Data.List.GetD

/-!
# The verifier computes the signer's few-time values (`SkelCorrFts.lean`)

Forward direction, on the programs themselves: `rounds_fwd`.
-/

namespace ShrincsGolfCandidate.S2769.Corr

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Wire (wireBgsGuard wireBgsMerge wireBgsPrf)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Red (eval_seqM_range getD_map_range)

variable (h : Hash)

/-- `order` of two entries of a family. -/
theorem order_fam (f : Nat → Node) (i : Nat) : order i (f i) (f (i ^^^ 1)) = (f (2 * (i / 2)), f (2 * (i / 2) + 1)) := S2795.Correct.order_nodes f i

theorem fchain_add (pos r ow d i : Nat) : ∀ a st b x, evalWithAnswerFn h (ftsChainM pos r ow d i st (a + b) x) =
    evalWithAnswerFn h (ftsChainM pos r ow d i (st + a) b (evalWithAnswerFn h (ftsChainM pos r ow d i st a x)))
  | 0, st, b, x => by simp [ftsChainM]
  | a + 1, st, b, x => by
    rw [show a + 1 + b = (a + b) + 1 by omega, ftsChainM, ftsChainM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, fchain_add pos r ow d i a (st + 1) b,
      show st + 1 + a = st + (a + 1) by omega]

theorem save_fst {pos r ow d i e : Nat} (he : e ≤ cap r d) (x : Node) :
    (evalWithAnswerFn h (ftsChainSaveM pos r ow d i e x)).1 = evalWithAnswerFn h (ftsChainM pos r ow d i 0 (cap r d) x) := by
  have e1 := fchain_add h pos r ow d i (cap r d - e) 0 e x
  rw [Nat.sub_add_cancel he, Nat.zero_add] at e1
  rw [e1]; simp only [ftsChainSaveM, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
theorem save_snd (pos r ow d i e : Nat) (x : Node) : (evalWithAnswerFn h (ftsChainSaveM pos r ow d i e x)).1 =
    evalWithAnswerFn h (ftsChainM pos r ow d i (cap r d - e) e (evalWithAnswerFn h (ftsChainSaveM pos r ow d i e x)).2) := by
  simp only [ftsChainSaveM, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem div_lt {r lf d : Nat} (hlf : lf < 2 ^ roundL r) (hd : d + 1 ≤ roundL r) : lf / 2 ^ (roundL r - (d + 1)) < 2 ^ d * 2 := by
  rw [← pow_succ, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, show d + 1 + (roundL r - (d + 1)) = roundL r by omega]; exact hlf
theorem idx_lt {r lf d : Nat} (hlf : lf < 2 ^ roundL r) (hd : d + 1 ≤ roundL r) : lf / 2 ^ (roundL r - 1 - d) ^^^ 1 < 2 ^ (d + 1) := by
  have e : lf / 2 ^ (roundL r - 1 - d) < 2 ^ d * 2 := by
    rw [← pow_succ, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, show d + 1 + (roundL r - 1 - d) = roundL r by omega]; exact hlf
  rw [S2795.Red.xor_one_eq, pow_succ]; generalize lf / 2 ^ (roundL r - 1 - d) = i at *; split_ifs <;> omega

/-- Level `d` of one owner, as values. -/
def chs (pos r ow d e : Nat) (cur : List Node) (j : Nat) : Node × Node := evalWithAnswerFn h (ftsChainSaveM pos r ow d j e (cur.getD j 0))
def nxt (pos r ow d e : Nat) (cur : List Node) : List Node :=
  if d = 0 then (List.range (2 ^ (d + 1))).map fun j => (chs h pos r ow d e cur j).1
  else (List.range (2 ^ d)).map fun p => evalWithAnswerFn h (ftsNodeM pos r ow d p (chs h pos r ow d e cur (2 * p)).1 (chs h pos r ow d e cur (2 * p + 1)).1)

theorem climb_succ {pos r ow lf d : Nat} (ds : List Nat) (cur : List Node) (hi : lf / 2 ^ (roundL r - 1 - d) ^^^ 1 < 2 ^ (d + 1)) :
    evalWithAnswerFn h (ftsClimbM pos r ow lf ds (d + 1) cur) =
      ((evalWithAnswerFn h (ftsClimbM pos r ow lf ds d (nxt h pos r ow d (ds.getD d 0) cur))).1,
        (evalWithAnswerFn h (ftsClimbM pos r ow lf ds d (nxt h pos r ow d (ds.getD d 0) cur))).2 ++
          [(chs h pos r ow d (ds.getD d 0) cur (lf / 2 ^ (roundL r - 1 - d) ^^^ 1)).2]) := by
  have e1 : evalWithAnswerFn h (seqM (fun j => ftsChainSaveM pos r ow d j (ds.getD d 0) (cur.getD j 0)) (2 ^ (d + 1)) 0) =
      (List.range (2 ^ (d + 1))).map (chs h pos r ow d (ds.getD d 0) cur) := eval_seqM_range h _ _
  rw [ftsClimbM]
  simp only [evalWithAnswerFn_bind, e1]
  rw [getD_map_range _ _ hi]
  unfold nxt
  split_ifs with h0
  · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, List.map_map]; rfl
  · have e2 : evalWithAnswerFn h (seqM (fun p => ftsNodeM pos r ow d p ((((List.range (2 ^ (d + 1))).map (chs h pos r ow d (ds.getD d 0) cur)).map Prod.fst).getD (2 * p) 0)
        ((((List.range (2 ^ (d + 1))).map (chs h pos r ow d (ds.getD d 0) cur)).map Prod.fst).getD (2 * p + 1) 0)) (2 ^ d) 0) =
        (List.range (2 ^ d)).map fun p => evalWithAnswerFn h (ftsNodeM pos r ow d p (chs h pos r ow d (ds.getD d 0) cur (2 * p)).1
          (chs h pos r ow d (ds.getD d 0) cur (2 * p + 1)).1) := by
      rw [List.map_map, eval_seqM_range]
      refine List.map_congr_left fun p hp => ?_
      have hp := List.mem_range.1 hp
      rw [pow_succ, getD_map_range _ _ (by omega), getD_map_range _ _ (by omega)]; rfl
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, e2]

theorem climb_length {pos r ow lf : Nat} (ds : List Nat) (hlf : lf < 2 ^ roundL r) : ∀ n ≤ roundL r, ∀ cur,
    (evalWithAnswerFn h (ftsClimbM pos r ow lf ds n cur)).2.length = n
  | 0, _, _ => rfl
  | d + 1, hd, cur => by
    rw [climb_succ h ds cur (idx_lt hlf hd), List.length_append, climb_length ds hlf d (by omega)]; rfl

/-- **One owner.** -/
theorem climb_fwd {pos r ow lf : Nat} {ds : List Nat} (hds : ∀ d < roundL r, ds.getD d 0 ≤ cap r d) (hlf : lf < 2 ^ roundL r) (eds : Nat → Node) :
    ∀ d < roundL r, ∀ cur, (∀ j < d + 1, eds j = (evalWithAnswerFn h (ftsClimbM pos r ow lf ds (d + 1) cur)).2.getD j 0) →
      evalWithAnswerFn h (ftsVerifyClimbM pos r ow ds eds (d + 1) (lf / 2 ^ (roundL r - (d + 1))) (cur.getD (lf / 2 ^ (roundL r - (d + 1))) 0)) =
        ((evalWithAnswerFn h (ftsClimbM pos r ow lf ds (d + 1) cur)).1.getD 0 0, (evalWithAnswerFn h (ftsClimbM pos r ow lf ds (d + 1) cur)).1.getD 1 0) := by
  intro d
  induction d with
  | zero =>
    intro hd cur he
    have hx := idx_lt hlf hd
    have hs := he 0 (by omega)
    rw [climb_succ h ds cur hx] at hs ⊢
    rw [show roundL r - 1 - 0 = roundL r - (0 + 1) by omega] at hs hx
    set i := lf / 2 ^ (roundL r - (0 + 1)) with hi
    have hs : eds 0 = (chs h pos r ow 0 (ds.getD 0 0) cur (i ^^^ 1)).2 := hs
    rw [ftsVerifyClimbM]
    simp only [evalWithAnswerFn_bind, if_true, evalWithAnswerFn_pure]
    rw [← save_fst h (hds 0 hd), hs, chs, ← save_snd]
    refine (order_fam (fun j => (chs h pos r ow 0 (ds.getD 0 0) cur j).1) i).trans ?_
    have hi2 : i < 2 := by simpa using div_lt hlf hd
    rw [Nat.div_eq_of_lt hi2]
    simp only [ftsClimbM, evalWithAnswerFn_pure, nxt, if_true]; rfl
  | succ d ih =>
    intro hd cur he
    have hx := idx_lt hlf hd
    have hl := climb_length h (pos := pos) (ow := ow) ds hlf (d + 1) (by omega) (nxt h pos r ow (d + 1) (ds.getD (d + 1) 0) cur)
    have hs := he (d + 1) (by omega)
    have ht : ∀ j < d + 1, eds j = (evalWithAnswerFn h (ftsClimbM pos r ow lf ds (d + 1) (nxt h pos r ow (d + 1) (ds.getD (d + 1) 0) cur))).2.getD j 0 := fun j hj => by
      rw [he j (by omega), climb_succ h ds cur hx, List.getD_append _ _ _ _ (by rw [hl]; exact hj)]
    rw [climb_succ h ds cur hx] at hs ⊢
    rw [List.getD_append_right _ _ _ _ (by rw [hl]), hl, Nat.sub_self, List.getD_cons_zero] at hs
    have h3 := ih (by omega) _ ht
    rw [show roundL r - 1 - (d + 1) = roundL r - (d + 1 + 1) by omega] at hs hx
    have hdiv : lf / 2 ^ (roundL r - (d + 1)) = lf / 2 ^ (roundL r - (d + 1 + 1)) / 2 := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ, show roundL r - (d + 1 + 1) + 1 = roundL r - (d + 1) by omega]
    rw [hdiv] at h3
    set i := lf / 2 ^ (roundL r - (d + 1 + 1)) with hi
    have hi2 : i / 2 < 2 ^ (d + 1) := by have := div_lt hlf hd; rw [← hi] at this; omega
    rw [ftsVerifyClimbM]
    simp only [evalWithAnswerFn_bind, if_neg (Nat.succ_ne_zero d)]
    rw [← save_fst h (hds (d + 1) hd), hs, chs, ← save_snd]
    have ho := order_fam (fun j => (chs h pos r ow (d + 1) (ds.getD (d + 1) 0) cur j).1) i
    simp only [chs] at ho
    rw [ho]
    have hn : (nxt h pos r ow (d + 1) (ds.getD (d + 1) 0) cur).getD (i / 2) 0 = evalWithAnswerFn h (ftsNodeM pos r ow (d + 1) (i / 2)
        (chs h pos r ow (d + 1) (ds.getD (d + 1) 0) cur (2 * (i / 2))).1 (chs h pos r ow (d + 1) (ds.getD (d + 1) 0) cur (2 * (i / 2) + 1)).1) := by
      unfold nxt; rw [if_neg (Nat.succ_ne_zero d), getD_map_range _ _ hi2]
    rw [hn] at h3
    exact h3

/-! ### Rounds -/

/-- Edges sent before round `n`. -/
def eOff (n : Nat) : Nat := min (ftsEdgeOff n) 46
theorem eOff_eq : ∀ r < 15, ftsEdgeOff r = eOff r := by decide
theorem edgeOff_succ : ∀ r < 15, eOff (r + 1) = eOff r + roundL r := by decide
theorem roundL_pos (r : Nat) : 1 ≤ roundL r := by unfold CodeW.roundL; split_ifs <;> decide
theorem U_pos (p : HTPos) : 0 < p.U := Nat.two_pow_pos _

/-- Leaves of an owner: node, and the guard value that is sent. -/
def lvs (seed : BitVec 128) (pos r ow : Nat) (tops : List (Node × Node)) (e : Nat) : List (Node × Node) := evalWithAnswerFn h (ftsLeavesM seed pos r ow tops e)

theorem leaf_merge (seed : BitVec 128) {pos r ow x : Nat} (tops : List (Node × Node)) (e : Nat) (hr : r ≠ 14) (hx : x < 2 ^ roundL r) :
    (lvs h seed pos r ow tops e).getD x 0 = (chainNodeOf (h (wireBgsMerge pos r ow x (tops.getD (child r ow x) 0).1 (tops.getD (child r ow x) 0).2)), 0) := by
  rw [lvs, ftsLeavesM, if_neg hr, eval_seqM_range, getD_map_range _ _ hx]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
theorem leaf_guard (seed : BitVec 128) {pos ow x : Nat} (tops : List (Node × Node)) (e : Nat) (hx : x < 4) :
    ((lvs h seed pos 14 ow tops e).getD x 0).1 = evalWithAnswerFn h (ftsChainM pos 14 ow 2 x (cap 14 2 - e) e ((lvs h seed pos 14 ow tops e).getD x 0).2) := by
  rw [lvs, ftsLeavesM, if_pos rfl]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  rw [eval_seqM_range, getD_map_range _ _ hx]
  exact save_snd h _ _ _ _ _ _ _

theorem eval_owner (seed : BitVec 128) (pos r : Nat) (tops : List (Node × Node)) (lf : Nat) (ds : List Nat) (ow : Nat) :
    evalWithAnswerFn h (ftsOwnerM seed pos r tops lf ds ow) =
      let L := lvs h seed pos r ow tops (ds.getD 2 0)
      let c := evalWithAnswerFn h (ftsClimbM pos r ow lf ds (roundL r) (L.map Prod.fst))
      ((c.1.getD 0 0, c.1.getD 1 0), (L.getD lf 0).2, c.2) := by
  rw [ftsOwnerM]; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]; rfl

/-- The opened owner of round `r`. -/
def own (seed : BitVec 128) (gd : GoodDigest) (r : Nat) (tops : List (Node × Node)) (ow : Nat) : (Node × Node) × Node × List Node :=
  evalWithAnswerFn h (ftsOwnerM seed gd.pos.nat r tops (gd.ch.leaf r) (gd.ch.digits r) ow)
def nextTops (seed : BitVec 128) (gd : GoodDigest) (r : Nat) (tops : List (Node × Node)) : List (Node × Node) :=
  (List.range (nOwners gd.pos.U r)).map fun ow => (own h seed gd r tops ow).1

theorem rounds_succ (seed : BitVec 128) (gd : GoodDigest) {r : Nat} (hr : r < 15) (tops : List (Node × Node)) :
    evalWithAnswerFn h (ftsRoundsM seed gd (r + 1) tops) =
      let o := own h seed gd r tops (gd.owner r)
      let R := evalWithAnswerFn h (ftsRoundsM seed gd r (nextTops h seed gd r tops))
      (R.1, if r = 14 then o.2.1 else R.2.1, R.2.2 ++ o.2.2) := by
  have ho : gd.owner r < nOwners gd.pos.U r := S2769.owner_lt_nOwners (U_pos _) gd.ch r hr
  have e : evalWithAnswerFn h (seqM (ftsOwnerM seed gd.pos.nat r tops (gd.ch.leaf r) (gd.ch.digits r)) (nOwners gd.pos.U r) 0) =
      (List.range (nOwners gd.pos.U r)).map (own h seed gd r tops) := eval_seqM_range h _ _
  rw [ftsRoundsM]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, e]
  rw [getD_map_range _ _ ho, List.map_map]; rfl

theorem own_length (seed : BitVec 128) (gd : GoodDigest) (r : Nat) (tops : List (Node × Node)) (ow : Nat) : (own h seed gd r tops ow).2.2.length = roundL r := by
  rw [own, eval_owner]; exact climb_length h _ (S2769.leaf_lt gd.ch r) _ le_rfl _
theorem rounds_length (seed : BitVec 128) (gd : GoodDigest) : ∀ n ≤ 15, ∀ tops, (evalWithAnswerFn h (ftsRoundsM seed gd n tops)).2.2.length = eOff n
  | 0, _, _ => rfl
  | r + 1, hr, tops => by
    rw [rounds_succ h seed gd (by omega), edgeOff_succ r (by omega)]
    dsimp only
    rw [List.length_append, rounds_length seed gd r (by omega), own_length]

/-- **The few-time rounds**: guard and edges of the signer lead the verifier to the signer's top pair. -/
theorem rounds_fwd (seed : BitVec 128) (gd : GoodDigest) (sg : ParsedSig) : ∀ n ≤ 15, ∀ tops t, (n < 15 → t = tops.getD (gd.owner n) 0) →
    (n = 15 → sg.guard = (evalWithAnswerFn h (ftsRoundsM seed gd n tops)).2.1) →
    (∀ i < eOff n, sg.chainLike (1 + i) = (evalWithAnswerFn h (ftsRoundsM seed gd n tops)).2.2.getD i 0) →
    evalWithAnswerFn h (ftsVerifyRoundsM gd sg n t) = (evalWithAnswerFn h (ftsRoundsM seed gd n tops)).1.getD (gd.owner 0) 0
  | 0, _, tops, t, ht, _, _ => ht (by decide)
  | r + 1, hr, tops, t, ht, hg, he => by
    have hr' : r < 15 := hr
    have ho : gd.owner r < nOwners gd.pos.U r := S2769.owner_lt_nOwners (U_pos _) gd.ch r hr'
    have hlf := S2769.leaf_lt gd.ch r
    have hL := rounds_length h seed gd r (by omega) (nextTops h seed gd r tops)
    rw [rounds_succ h seed gd hr'] at hg he ⊢
    rw [edgeOff_succ r hr'] at he
    dsimp only at hg he ⊢
    have ih := rounds_fwd seed gd sg r (by omega) (nextTops h seed gd r tops) (own h seed gd r tops (gd.owner r)).1
      (fun _ => by rw [nextTops, getD_map_range _ _ ho]) (fun h0 => by omega)
      (fun i hi => by rw [he i (by omega), List.getD_append _ _ _ _ (by rw [hL]; exact hi)])
    have hed : ∀ d < roundL r, sg.chainLike (1 + ftsEdgeOff r + d) = (own h seed gd r tops (gd.owner r)).2.2.getD d 0 := fun d hd => by
      rw [eOff_eq r hr', Nat.add_assoc, he _ (by omega), List.getD_append_right _ _ _ _ (by rw [hL]; omega), hL, Nat.add_sub_cancel_left]
    rw [← ih, Bind2.rounds_succ, evalWithAnswerFn_bind, evalWithAnswerFn_bind]
    congr 2
    -- the leaf
    have hleaf : evalWithAnswerFn h (Bind2.leafM gd sg r t) =
        ((lvs h seed gd.pos.nat r (gd.owner r) tops ((gd.ch.digits r).getD 2 0)).map Prod.fst).getD (gd.ch.leaf r) 0 := by
      have hm : ((lvs h seed gd.pos.nat r (gd.owner r) tops ((gd.ch.digits r).getD 2 0)).map Prod.fst).getD (gd.ch.leaf r) 0 =
          ((lvs h seed gd.pos.nat r (gd.owner r) tops ((gd.ch.digits r).getD 2 0)).getD (gd.ch.leaf r) 0).1 :=
        List.getD_map (f := Prod.fst) (d := (0 : Node × Node)) ..
      rw [hm, Bind2.leafM]
      split_ifs with h14
      · subst h14
        rw [leaf_guard h seed tops _ hlf, hg rfl, if_pos rfl, own, eval_owner]
      · rw [leaf_merge h seed tops _ h14 hlf, ht (by omega)]
        simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
        have : gd.owner (r + 1) = child r (gd.owner r) (gd.ch.leaf r) := by
          unfold GoodDigest.owner CodeW.Choice.leaf; rw [CodeW.owner, dif_pos hr', dif_pos hr']
        rw [this]
    rw [hleaf]
    obtain ⟨d, hd⟩ : ∃ d, roundL r = d + 1 := ⟨roundL r - 1, by have := roundL_pos r; omega⟩
    have hc := climb_fwd h (pos := gd.pos.nat) (ow := gd.owner r) (ds := gd.ch.digits r) (fun d _ => S2769.digit_le gd.ch hr' d) hlf
      (fun d => sg.chainLike (1 + ftsEdgeOff r + d)) d (by omega) ((lvs h seed gd.pos.nat r (gd.owner r) tops ((gd.ch.digits r).getD 2 0)).map Prod.fst)
      (fun j hj => by rw [hed j (by omega), own, eval_owner, hd])
    rw [← hd, Nat.sub_self, pow_zero, Nat.div_one] at hc
    rw [hc, own, eval_owner]

end ShrincsGolfCandidate.S2769.Corr

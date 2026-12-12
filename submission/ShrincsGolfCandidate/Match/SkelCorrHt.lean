import ShrincsGolfCandidate.Match.SignFacts
import ShrincsGolfCandidate.Match.SkelCorrFts
import ShrincsGolfCandidate.S2795.CorrectSign

section E1SkelCorrRange

/-! # The few-time part: ranges, and the verified top pair (`SkelCorrRange.lean`): `rounds_in`, `fts_fwd` -/

namespace ShrincsGolfCandidate.S2769.Corr

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Wire (wireBgsGuard wireBgsMerge wireBgsPrf wireBgsMerkle)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Red (eval_seqM_range getD_map_range)

variable (h : Hash)

theorem red_in {r d st : Nat} (hn : ¬ (r = 14 ∧ d = 2 ∧ st = 0)) (a : BitVec 256) : InChain (ftsRed r d st a) := by
  unfold ftsRed; rw [if_neg hn]; exact inChain_chainNodeOf a
theorem fchain_in {pos r ow d i : Nat} (hn : ¬ (r = 14 ∧ d = 2)) : ∀ n st x, InChain x → InChain (evalWithAnswerFn h (ftsChainM pos r ow d i st n x))
  | 0, _, _, hx => hx
  | n + 1, st, x, _ => by
    rw [ftsChainM, evalWithAnswerFn_bind]
    exact fchain_in hn n _ _ (red_in (fun e => hn ⟨e.1, e.2.1⟩) _)
theorem fchain_in1 {pos r ow d i : Nat} : ∀ n st x, InStep1 x → InStep1 (evalWithAnswerFn h (ftsChainM pos r ow d i st n x))
  | 0, _, _, hx => hx
  | n + 1, st, x, _ => by
    rw [ftsChainM, evalWithAnswerFn_bind]
    refine fchain_in1 n _ _ ?_
    unfold ftsRed; split_ifs
    · exact inStep1_step1NodeOf _
    · exact chain_step1 (inChain_chainNodeOf _)

theorem nxt_in {pos r ow d e : Nat} (hd : ¬ (r = 14 ∧ d = 2)) {cur : List Node} (hc : ∀ x ∈ cur, InChain x) (he : e ≤ cap r d) : ∀ x ∈ nxt h pos r ow d e cur, InChain x := by
  intro x hx
  unfold nxt at hx
  split_ifs at hx
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    rw [chs, save_fst h he]; exact fchain_in h hd _ _ _ (getD_in zero_chain hc _)
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    rw [ftsNodeM, evalWithAnswerFn_bind]; exact inChain_chainNodeOf _
theorem climb_in {pos r ow lf : Nat} {ds : List Nat} (hds : ∀ d < roundL r, ds.getD d 0 ≤ cap r d) (hlf : lf < 2 ^ roundL r) (h14 : r = 14 → roundL r ≤ 2) : ∀ n ≤ roundL r, ∀ cur,
    (∀ x ∈ cur, InChain x) → ∀ x ∈ (evalWithAnswerFn h (ftsClimbM pos r ow lf ds n cur)).2, InChain x
  | 0, _, _, _, x, hx => by cases hx
  | d + 1, hd, cur, hc, x, hx => by
    have hd2 : ¬ (r = 14 ∧ d = 2) := by rintro ⟨e, rfl⟩; have := h14 e; omega
    rw [climb_succ h ds cur (idx_lt hlf hd)] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact climb_in hds hlf h14 d (by omega) _ (nxt_in h hd2 hc (hds d hd)) x hx
    · rw [List.mem_singleton.1 hx]
      simp only [chs, ftsChainSaveM, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      exact fchain_in h hd2 _ _ _ (getD_in zero_chain hc _)

theorem lvs_in (seed : BitVec 128) (pos r ow : Nat) (tops : List (Node × Node)) {e : Nat} (he : r = 14 → e ≤ cap 14 2) :
    ∀ x ∈ lvs h seed pos r ow tops e, InChain x.1 ∧ InStep1 x.2 := by
  intro x hx
  unfold lvs ftsLeavesM at hx
  split_ifs at hx with h14
  · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hx
    rw [eval_seqM_range] at hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    constructor
    · rw [save_fst h (he h14), show cap 14 2 = (cap 14 2 - 1) + 1 by decide, fchain_add, ftsChainM, evalWithAnswerFn_bind]
      exact red_in (r := 14) (d := 2) (st := 0 + (cap 14 2 - 1)) (by decide) _
    · simp only [ftsChainSaveM, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      exact fchain_in1 h _ _ _ (seed_in _)
  · rw [evalWithAnswerFn_pure] at hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    refine ⟨getD_in zero_chain ?_ _, chain_step1 zero_chain⟩
    unfold ftsMergeRowM
    split
    · have hc : child r ow j < 512 := Nat.mod_lt _ (by decide)
      rw [eval_seqM_range, getD_map_range _ _ hc]
      unfold ftsGroupM
      split
      · rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        intro n hn
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hn
        exact inChain_smValue _ _
      · rw [eval_seqM_range]
        intro n hn
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hn
        rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        exact inChain_chainNodeOf _
    · simp
  · rw [eval_seqM_range] at hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
    exact ⟨inChain_chainNodeOf _, chain_step1 zero_chain⟩

theorem own_in (seed : BitVec 128) (gd : GoodDigest) {r : Nat} (hr : r < 15) (tops : List (Node × Node)) (ow : Nat) :
    InStep1 (own h seed gd r tops ow).2.1 ∧ ∀ x ∈ (own h seed gd r tops ow).2.2, InChain x := by
  have hv := lvs_in h seed gd.pos.nat r ow tops (e := (gd.ch.digits r).getD 2 0) (by rintro rfl; exact S2769.digit_le gd.ch hr 2)
  rw [own, eval_owner]
  constructor
  · dsimp only
    by_cases hi : gd.ch.leaf r < (lvs h seed gd.pos.nat r ow tops ((gd.ch.digits r).getD 2 0)).length
    · rw [List.getD_eq_getElem _ _ hi]; exact (hv _ (List.getElem_mem hi)).2
    · rw [List.getD_eq_default _ _ (by omega)]; exact chain_step1 zero_chain
  · refine climb_in h (fun d _ => S2769.digit_le gd.ch hr d) (S2769.leaf_lt gd.ch r) (by rintro rfl; decide) _ le_rfl _ fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact (hv y hy).1

theorem rounds_in (seed : BitVec 128) (gd : GoodDigest) : ∀ n ≤ 15, ∀ tops, InStep1 (evalWithAnswerFn h (ftsRoundsM seed gd n tops)).2.1 ∧
    ∀ x ∈ (evalWithAnswerFn h (ftsRoundsM seed gd n tops)).2.2, InChain x
  | 0, _, _ => ⟨chain_step1 zero_chain, fun _ hx => by cases hx⟩
  | r + 1, hr, tops => by
    obtain ⟨i1, i2⟩ := rounds_in seed gd r (by omega) (nextTops h seed gd r tops)
    obtain ⟨o1, o2⟩ := own_in h seed gd (r := r) (by omega) tops (gd.owner r)
    rw [rounds_succ h seed gd (by omega)]
    dsimp only
    constructor
    · split_ifs
      · exact o1
      · exact i1
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact i2 x hx
      · exact o2 x hx

/-! ### The few-time layer -/

theorem sh_lt (p : HTPos) : p.sh < 3 := by
  have h1 := Bind2.shallow_lt 1 p.lf1.val
  have h3 := Bind2.shallow_lt 3 p.lf3.val
  unfold HTPos.sh; omega

/-- Output of a successful few-time layer. -/
structure FMade (seed : BitVec 128) (gd : GoodDigest) (f : FtsOut) (q : VT × VT) : Prop where
  guard : f.guard = (evalWithAnswerFn h (ftsRoundsM seed gd 15 [])).2.1
  edges : f.edges = (evalWithAnswerFn h (ftsRoundsM seed gd 15 [])).2.2
  pair : PairGood h (ftsCtx gd.pos.nat (evalWithAnswerFn h (ftsRoundsM seed gd 15 [])).1) (ftsShape gd.pos.uLog) gd.pos.uLog q
  path : f.path = (openPair q (route gd.pos.uLog (gd.owner 0))).1
  nonce : f.nonce = (openPair q (route gd.pos.uLog (gd.owner 0))).2
  top : f.top = nodesOf q

theorem ftsSignM_made (seed : BitVec 128) (gd : GoodDigest) (f : FtsOut) (e : evalWithAnswerFn h (ftsSignM seed gd) = some f) : ∃ q, FMade h seed gd f q := by
  rw [ftsSignM, evalWithAnswerFn_bind] at e
  dsimp only at e
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure] at e
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨q, rfl, rfl, Signer.search2M_good h _ _ _ _ hq, rfl, rfl, rfl⟩

/-- Facts about the path. -/
theorem fpath {seed : BitVec 128} {gd : GoodDigest} {f : FtsOut} {q : VT × VT} (hm : FMade h seed gd f q) :
    f.path.length = gd.pos.uLog ∧ f.nonce < mNonce 4 ∧ (∀ x ∈ f.path, InMerkle x) ∧ ∀ sg : ParsedSig, sg.non 4 = f.nonce → sg.guard = f.guard →
      (∀ i < 46, sg.chainLike (1 + i) = f.edges.getD i 0) →
      (∀ j < gd.pos.uLog, ∀ cur, agree (ftsBits gd.pos.uLog j) cur (f.path.getD j 0) = true → sibAt gd.pos sg j cur = f.path.getD j 0) →
      evalWithAnswerFn h (ftsVerifyM gd sg) = f.top := by
  have ho : gd.owner 0 < 2 ^ gd.pos.uLog := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hB := bits_fts gd.pos.sh (sh_lt _) (gd.owner 0) ho
  change bitsOn (ftsShape gd.pos.uLog) (route gd.pos.uLog (gd.owner 0)) = some (mNonce 4, (List.range gd.pos.uLog).map (ftsBits gd.pos.uLog)) at hB
  obtain ⟨hg, hed, hp, hpa, hn, ht⟩ := hm
  have hR := rounds_fwd h seed gd
  obtain ⟨m, hm⟩ : ∃ m, gd.pos.uLog = m + 1 := ⟨3 + gd.pos.sh, by unfold HTPos.uLog; omega⟩
  unfold ftsVerifyM
  rw [hpa, hn, ht, hg, hed]
  generalize gd.pos.uLog = u at *
  subst hm
  obtain ⟨t1, t2, t3, t4⟩ := tree_fwd h (kk := 0) (m := m) (ftsCtx gd.pos.nat (evalWithAnswerFn h (ftsRoundsM seed gd 15 [])).1) (by rw [Nat.zero_add]; exact hp) hB ho
  refine ⟨t1, t2, t3, fun sg s1 s2 s3 s4 => ?_⟩
  obtain ⟨nd, n1, n2⟩ := t4 (sibAt gd.pos sg) (fun j hj cur ha _ => by
    rw [getD_map_range _ _ hj] at ha
    rw [Nat.zero_add]; exact s4 j hj cur ha)
  have e := hR sg 15 le_rfl [] 0 (fun h => absurd h (lt_irrefl _)) (fun _ => s2) s3
  have ask : (fun k i => (ftsCtx gd.pos.nat (evalWithAnswerFn h (ftsRoundsM seed gd 15 [])).1).ask (k + 1) i 0) = wireBgsMerkle gd.pos.nat := by
    funext k i a b
    simp only [ftsCtx, if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel]
  have ask0 : ∀ n a b, (ftsCtx gd.pos.nat (evalWithAnswerFn h (ftsRoundsM seed gd 15 [])).1).ask 0 (gd.owner 0) n a b = wireRootN gd.pos.nat (gd.owner 0) n a b :=
    fun n a b => by simp only [ftsCtx, if_true]
  rw [ask, ask0] at n1
  rw [Nat.zero_add] at n2
  rw [evalWithAnswerFn_bind, show ROUNDS = 15 from rfl, e, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, s1, Nat.add_sub_cancel]
  dsimp only
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  change evalWithAnswerFn h (climbM _ _ m 0 (gd.owner 0) (merkleNodeOf (h (wireRootN gd.pos.nat (gd.owner 0) _
    ((evalWithAnswerFn h (ftsRoundsM seed gd 15 [])).1.getD (gd.owner 0) 0).1 ((evalWithAnswerFn h (ftsRoundsM seed gd 15 [])).1.getD (gd.owner 0) 0).2)))) = nd at n1
  rw [n1, n2]

end ShrincsGolfCandidate.S2769.Corr

end E1SkelCorrRange

section E1SkelCorrHt

/-! # One layer: the verifier's values are the signer's (`SkelCorrHt.lean`): `signLayerM_made`, `layer_fwd` -/

namespace ShrincsGolfCandidate.S2769.Corr

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Wire (wireHWots)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order evalWithAnswerFn_hQuery searchSkipM)
open ShrincsGolfCandidate.S2795.Red (eval_seqM_range getD_map_range xor_one_eq)
open ShrincsGolfCandidate.S2795.Correct (searchSkipM_spec)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM FoldOK)
open ShrincsGolfCandidate.S2769.Bind (lvls sibOf leafIdx_top leafAt_lt topM restM verifyLayerM_eq decode_spec wotsOK_getD)

variable (h : Hash)

/-! ### Leaves -/

theorem hchain_add (l tree lf c : Nat) : ∀ a st b x, evalWithAnswerFn h (htChainM l tree lf c st (a + b) x) =
    evalWithAnswerFn h (htChainM l tree lf c (st + a) b (evalWithAnswerFn h (htChainM l tree lf c st a x)))
  | 0, st, b, x => by simp [htChainM]
  | a + 1, st, b, x => by
    rw [show a + 1 + b = (a + b) + 1 by omega, htChainM, htChainM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, hchain_add l tree lf c a (st + 1) b,
      show st + 1 + a = st + (a + 1) by omega]

theorem foldchain_add (l tree lf c : Nat) (es : List Node) : ∀ a st b x, evalWithAnswerFn h (Scheme.Fold.foldChainM l tree lf c es st (a + b) x) =
    evalWithAnswerFn h (Scheme.Fold.foldChainM l tree lf c es (st + a) b (evalWithAnswerFn h (Scheme.Fold.foldChainM l tree lf c es st a x)))
  | 0, st, b, x => by simp [Scheme.Fold.foldChainM]
  | a + 1, st, b, x => by
    rw [show a + 1 + b = (a + b) + 1 by omega, Scheme.Fold.foldChainM, Scheme.Fold.foldChainM, evalWithAnswerFn_bind, evalWithAnswerFn_bind,
      foldchain_add l tree lf c es a (st + 1) b, show st + 1 + a = st + (a + 1) by omega]

theorem foldA_seven : ∀ l, foldA l + 3 = htL l
  | 0 | 1 | 2 | _ + 3 => rfl

/-- The 3 absorbing chains, as a sequence that starts at `foldA l`. -/
theorem eval_seq7 {α : Type} (f : Nat → OracleComp HashSpec α) (n a : Nat) : evalWithAnswerFn h (seqM f n a) = (List.range n).map fun j => evalWithAnswerFn h (f (a + j)) := by
  rw [S2795.Scheme.eval_seqM, List.range'_eq_map_range, List.map_map]; rfl

def coef (seed : BitVec 128) (l tree g : Nat) : List Nat := evalWithAnswerFn h (coefsM seed l tree g)
/-- Ordinary chain `c` of leaf `lf` after `st` steps. -/
def lowV (seed : BitVec 128) (l tree lf c st : Nat) : Node := evalWithAnswerFn h (htChainM l tree lf c 0 st (startOf (coef h seed l tree (lf / 12)) lf c))
def lowEs (seed : BitVec 128) (l tree lf : Nat) : List Node := (List.range (foldA l)).map fun c => lowV h seed l tree lf c (htW l - 1)
/-- Chain `c` of leaf `lf` after `st` steps. -/
def cval (seed : BitVec 128) (l tree lf c st : Nat) : Node :=
  if c < foldA l then lowV h seed l tree lf c st
  else evalWithAnswerFn h (Scheme.Fold.foldChainM l tree lf c (lowEs h seed l tree lf) 0 st (startOf (coef h seed l tree (lf / 12)) lf c))
def leafN (seed : BitVec 128) (l tree lf : Nat) : Node :=
  Scheme.Fold.leafVal h l tree lf (h (Scheme.Fold.wireFoldLeaf l tree lf ((List.range 3).map fun j => cval h seed l tree lf (foldA l + j) (htW l - 1))))
def opened (seed : BitVec 128) (l tree : Nat) (ds : List Nat) (lf : Nat) : List Node := (List.range (htL l)).map fun c => cval h seed l tree lf c (htW l - 1 - ds.getD c 0)

theorem low_end (seed : BitVec 128) (l tree lf c : Nat) {d : Nat} (hc : c < foldA l) (hd : d ≤ htW l - 1) :
    evalWithAnswerFn h (htChainM l tree lf c (htW l - 1 - d) d (cval h seed l tree lf c (htW l - 1 - d))) = cval h seed l tree lf c (htW l - 1) := by
  have e := hchain_add h l tree lf c (htW l - 1 - d) 0 d (startOf (coef h seed l tree (lf / 12)) lf c)
  rw [Nat.sub_add_cancel hd, Nat.zero_add] at e
  rw [cval, cval, if_pos hc, if_pos hc]
  exact e.symm
theorem high_end (seed : BitVec 128) (l tree lf c : Nat) {d : Nat} (hc : foldA l ≤ c) (hd : d ≤ htW l - 1) :
    evalWithAnswerFn h (Scheme.Fold.foldChainM l tree lf c (lowEs h seed l tree lf) (htW l - 1 - d) d (cval h seed l tree lf c (htW l - 1 - d))) =
      cval h seed l tree lf c (htW l - 1) := by
  have e := foldchain_add h l tree lf c (lowEs h seed l tree lf) (htW l - 1 - d) 0 d (startOf (coef h seed l tree (lf / 12)) lf c)
  rw [Nat.sub_add_cancel hd, Nat.zero_add] at e
  rw [cval, cval, if_neg (Nat.not_lt.2 hc), if_neg (Nat.not_lt.2 hc)]
  exact e.symm

theorem lowEs_eq (seed : BitVec 128) (l tree lf : Nat) : ((List.range (foldA l)).map fun c => cval h seed l tree lf c (htW l - 1)) = lowEs h seed l tree lf :=
  List.map_congr_left fun c hc => by rw [cval, if_pos (List.mem_range.1 hc)]

theorem eval_leaf (seed : BitVec 128) (l tree lf : Nat) {ds : List Nat} (hd : ∀ c, ds.getD c 0 ≤ htW l - 1) :
    evalWithAnswerFn h (htLeafM l tree lf (coef h seed l tree (lf / 12)) ds) = (leafN h seed l tree lf, opened h seed l tree ds lf) := by
  have e1 : ((List.range (foldA l)).map fun c => evalWithAnswerFn h (do
      let mid ← htChainM l tree lf c 0 (htW l - 1 - ds.getD c 0) (startOf (coef h seed l tree (lf / 12)) lf c)
      let fin ← htChainM l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid
      pure (fin, mid))) = (List.range (foldA l)).map fun c => (cval h seed l tree lf c (htW l - 1), cval h seed l tree lf c (htW l - 1 - ds.getD c 0)) := by
    refine List.map_congr_left fun c hc => ?_
    have hc := List.mem_range.1 hc
    have hv : evalWithAnswerFn h (htChainM l tree lf c 0 (htW l - 1 - ds.getD c 0) (startOf (coef h seed l tree (lf / 12)) lf c)) =
        cval h seed l tree lf c (htW l - 1 - ds.getD c 0) := by rw [cval, if_pos hc, lowV]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, hv, low_end h seed l tree lf c hc (hd c)]
  have e2 : ((List.range 3).map fun j => evalWithAnswerFn h (do
      let mid ← Scheme.Fold.foldChainM l tree lf (foldA l + j) (lowEs h seed l tree lf) 0 (htW l - 1 - ds.getD (foldA l + j) 0) (startOf (coef h seed l tree (lf / 12)) lf (foldA l + j))
      let fin ← Scheme.Fold.foldChainM l tree lf (foldA l + j) (lowEs h seed l tree lf) (htW l - 1 - ds.getD (foldA l + j) 0) (ds.getD (foldA l + j) 0) mid
      pure (fin, mid))) = (List.range 3).map fun j => (cval h seed l tree lf (foldA l + j) (htW l - 1), cval h seed l tree lf (foldA l + j) (htW l - 1 - ds.getD (foldA l + j) 0)) := by
    refine List.map_congr_left fun j _ => ?_
    have hc : foldA l ≤ foldA l + j := Nat.le_add_right _ _
    have hv : evalWithAnswerFn h (Scheme.Fold.foldChainM l tree lf (foldA l + j) (lowEs h seed l tree lf) 0 (htW l - 1 - ds.getD (foldA l + j) 0)
        (startOf (coef h seed l tree (lf / 12)) lf (foldA l + j))) = cval h seed l tree lf (foldA l + j) (htW l - 1 - ds.getD (foldA l + j) 0) := by
      rw [cval, if_neg (Nat.not_lt.2 hc)]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, hv, high_end h seed l tree lf _ hc (hd _)]
  have e3 : ((List.range (foldA l)).map fun c => (cval h seed l tree lf c (htW l - 1), cval h seed l tree lf c (htW l - 1 - ds.getD c 0))).map Prod.fst = lowEs h seed l tree lf := by
    rw [List.map_map]; exact lowEs_eq h seed l tree lf
  rw [htLeafM, evalWithAnswerFn_bind, eval_seqM_range, e1]
  rw [e3, evalWithAnswerFn_bind, eval_seq7, e2]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, Scheme.Fold.eval_leafFinM, List.map_map, List.map_append]
  rw [leafN, opened, ← foldA_seven l, List.range_add, List.map_append, List.map_map]; rfl

theorem groups_flatten : ∀ l < 4, ((List.range (nGrps l)).map fun g => (List.range (grpLeaves l g)).map fun j => 12 * g + j).flatten = List.range (htN l) := by
  decide +kernel

def leafOut (seed : BitVec 128) (l tree : Nat) (pre : Option Pre) (ds : List Nat) (lf : Nat) : Node × List Node :=
  (leafN h seed l tree lf, if pre.map Pre.lf = some lf then [] else opened h seed l tree ds lf)

theorem eval_leaves (seed : BitVec 128) {l : Nat} (hl : l < 4) (tree : Nat) (pre : Option Pre) {ds : List Nat} (hd : ∀ c, ds.getD c 0 ≤ htW l - 1)
    (hp : ∀ p, pre = some p → p.coefs = coef h seed l tree (p.lf / 12) ∧ p.nd = leafN h seed l tree p.lf) :
    evalWithAnswerFn h (htLeavesM seed l tree pre ds) = (List.range (htN l)).map (leafOut h seed l tree pre ds) := by
  rw [htLeavesM, evalWithAnswerFn_bind, eval_seqM_range, evalWithAnswerFn_pure, ← groups_flatten l hl, List.map_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun g _ => ?_
  have hmap : (List.map (leafOut h seed l tree pre ds) ∘ fun g => (List.range (grpLeaves l g)).map fun j => 12 * g + j) g =
      (List.range (grpLeaves l g)).map fun j => leafOut h seed l tree pre ds (12 * g + j) := List.map_map
  have hj4 {j : Nat} (hj : j ∈ List.range (grpLeaves l g)) : (12 * g + j) / 12 = g := by
    have := List.mem_range.1 hj; unfold grpLeaves at this; omega
  rw [hmap]
  rcases pre with _ | p
  · change evalWithAnswerFn h (coefsM seed l tree g >>= fun co => seqM (fun j => htLeafM l tree (12 * g + j) co ds) (grpLeaves l g) 0) = _
    rw [evalWithAnswerFn_bind, eval_seqM_range]
    refine List.map_congr_left fun j hj => ?_
    have e := eval_leaf h seed l tree (12 * g + j) hd
    rw [hj4 hj] at e
    exact e
  · obtain ⟨h1, h2⟩ := hp p rfl
    have hco : evalWithAnswerFn h (if p.lf / 12 = g then pure p.coefs else coefsM seed l tree g) = coef h seed l tree g := by
      split_ifs with hg
      · rw [evalWithAnswerFn_pure, h1, hg]
      · rfl
    trans evalWithAnswerFn h ((if p.lf / 12 = g then pure p.coefs else coefsM seed l tree g) >>= fun co =>
      seqM (fun j => if p.lf = 12 * g + j then pure (p.nd, []) else htLeafM l tree (12 * g + j) co ds) (grpLeaves l g) 0)
    · dsimp only; split_ifs <;> rfl
    rw [evalWithAnswerFn_bind, hco, eval_seqM_range]
    refine List.map_congr_left fun j hj => ?_
    have e := eval_leaf h seed l tree (12 * g + j) hd
    rw [hj4 hj] at e
    unfold leafOut
    simp only [Option.map_some, Option.some.injEq]
    split_ifs with hlf
    · rw [evalWithAnswerFn_pure, h2, hlf]
    · exact e

/-- Leaves of a tree. -/
def nodesL (seed : BitVec 128) (l tree : Nat) : List Node := (List.range (htN l)).map (leafN h seed l tree)

theorem eval_tree (seed : BitVec 128) {l : Nat} (hl : l < 4) (tree : Nat) (pre : Option Pre) {ds : List Nat} (hd : ∀ c, ds.getD c 0 ≤ htW l - 1)
    (hp : ∀ p, pre = some p → p.coefs = coef h seed l tree (p.lf / 12) ∧ p.nd = leafN h seed l tree p.lf) :
    evalWithAnswerFn h (htTreeM seed l tree pre ds) = ⟨nodesL h seed l tree, (List.range (htN l)).map fun lf => (leafOut h seed l tree pre ds lf).2,
      evalWithAnswerFn h (searchM (htCtx l tree (nodesL h seed l tree)) (htShape l) (htHeight l))⟩ := by
  have e1 : ((List.range (htN l)).map (leafOut h seed l tree pre ds)).map Prod.fst = nodesL h seed l tree := List.map_map
  have e2 : ((List.range (htN l)).map (leafOut h seed l tree pre ds)).map Prod.snd = (List.range (htN l)).map fun lf => (leafOut h seed l tree pre ds lf).2 := List.map_map
  rw [htTreeM, evalWithAnswerFn_bind, eval_leaves h seed hl tree pre hd hp]
  simp only [e1, e2, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

end ShrincsGolfCandidate.S2769.Corr

end E1SkelCorrHt

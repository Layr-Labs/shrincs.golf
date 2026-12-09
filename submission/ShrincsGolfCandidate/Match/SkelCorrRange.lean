import ShrincsGolfCandidate.Match.SkelCorrFts
import ShrincsGolfCandidate.Match.SkelCorrBits
import ShrincsGolfCandidate.Match.SignerUnsent
import ShrincsGolfCandidate.Match.BudGen

/-! # The few-time part: ranges, and the verified top pair (`SkelCorrRange.lean`): `rounds_in`, `fts_fwd` -/

namespace ShrincsGolfCandidate.S2769.Corr

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Wire (wireBgsGuard wireBgsMerge wireBgsPrf wireBgsMerkle wireHWots)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Red (eval_seqM_range getD_map_range)

variable (h : Hash)

theorem zero_chain : InChain 0 := by decide
theorem chain_step1 {x : Node} (hx : InChain x) : InStep1 x := lt_of_lt_of_le hx (Nat.mul_le_mul_right _ (by decide))
theorem seed_in (x : BitVec 128) : InStep1 (seedNode x) := by
  unfold InStep1 seedNode
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (x.isLt.trans (by decide))]
  exact x.isLt.trans (by decide)
theorem start_in (co : List Nat) (lf ch : Nat) : InChain (startOf co lf ch) := by
  have e : ∀ x cs, polyAt x cs < P_F := fun x cs => by
    cases cs
    · rw [polyAt]; decide
    · exact Nat.mod_lt _ (by decide)
  unfold InChain startOf; rw [BitVec.toNat_ofNat]
  exact ((Nat.mod_le _ _).trans_lt (e _ _)).trans (by decide)
theorem getD_in {P : Node → Prop} (h0 : P 0) {L : List Node} (hL : ∀ x ∈ L, P x) (i : Nat) : P (L.getD i 0) := by
  by_cases hi : i < L.length
  · rw [List.getD_eq_getElem _ _ hi]; exact hL _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]; exact h0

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
  · rw [eval_seqM_range] at hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
    exact ⟨inChain_chainNodeOf _, chain_step1 zero_chain⟩

theorem own_in (seed : BitVec 128) (gd : GoodDigest) {r : Nat} (hr : r < 15) (tops : List (Node × Node)) (ow : Nat) :
    InStep1 (own h seed gd r tops ow).2.1 ∧ ∀ x ∈ (own h seed gd r tops ow).2.2, InChain x := by
  have hv := lvs_in h seed gd.pos.nat r ow tops (e := (gd.ch.digits r).getD 2 0) (by rintro rfl; exact S2795.Red.digit_le gd.ch hr 2)
  rw [own, eval_owner]
  constructor
  · dsimp only
    by_cases hi : gd.ch.leaf r < (lvs h seed gd.pos.nat r ow tops ((gd.ch.digits r).getD 2 0)).length
    · rw [List.getD_eq_getElem _ _ hi]; exact (hv _ (List.getElem_mem hi)).2
    · rw [List.getD_eq_default _ _ (by omega)]; exact chain_step1 zero_chain
  · refine climb_in h (fun d _ => S2795.Red.digit_le gd.ch hr d) (S2795.Red.leaf_lt gd.ch r) (by rintro rfl; decide) _ le_rfl _ fun x hx => ?_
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

/-- The few-time top of a successful joint search, and its message call: accepted, with the word `ds`. -/
theorem ftsSignM_made (seed : BitVec 128) (gd : GoodDigest) (up : Pre) (f : FtsOut) (ds : List Nat) (e : evalWithAnswerFn h (ftsSignM seed gd up) = some (f, ds)) :
    ∃ q, FMade h seed gd f q ∧ accU (skipOK 0) 0 (auth0Strip 0 up.nd).2 (h (wireHWots 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) 0 q.1.val q.2.val)) = true ∧
      ds = (decodeHWotsTarget 0 (auth0Strip 0 up.nd).2 (h (wireHWots 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) 0 q.1.val q.2.val))).getD [] := by
  rw [ftsSignM, evalWithAnswerFn_bind] at e
  dsimp only at e
  rw [evalWithAnswerFn_bind, Bud.eval_fullUA_ans] at e
  generalize hq : evalWithAnswerFn h (fullU _ _ _ _) = s at e
  rcases s with _ | q
  · simp [Bud.ansU, evalWithAnswerFn_pure] at e
  simp only [Bud.ansU, Option.map_some, evalWithAnswerFn_pure] at e
  simp only [upCtx] at e
  rw [if_pos rfl] at e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  obtain ⟨g1, g2⟩ := Signer.fullU_good h _ _ _ _ _ hq
  have hK : 0 < gd.pos.uLog := by unfold HTPos.uLog; omega
  have g1 := Signer.pair_congr h (c := upCtx (ftsCtx gd.pos.nat (evalWithAnswerFn h (ftsRoundsM seed gd 15 [])).1) gd.pos.uLog 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0))
    (c' := ftsCtx gd.pos.nat (evalWithAnswerFn h (ftsRoundsM seed gd 15 [])).1) rfl hK (fun j hj => by
    funext i n a b; exact if_neg hj.ne) g1
  refine ⟨q, ⟨rfl, rfl, g1, rfl, rfl, rfl⟩, ?_, rfl⟩
  convert g2 using 3
  exact (if_pos rfl).symm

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
  obtain ⟨nd, n1, n2⟩ := t4 (sibAt gd.pos sg) (fun j hj cur ha => by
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

-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.SparseEquiv
import ShrincsGolfCandidate.Match.SignFacts
import ShrincsGolfCandidate.Match.SkelCorrFts
import ShrincsGolfCandidate.S2795.CorrectSign

section E1SkelCorrRange

/-! # Few-time ranges, eighth nonces and verification of the selected pair -/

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

theorem nxt_in {U pos r ow d e : Nat} (hd : ¬ (r = 14 ∧ d = 2)) {cur : List Node} (hc : ∀ x ∈ cur, InChain x) (he : e ≤ CodeW.capAt U ow r d) : ∀ x ∈ nxt h U pos r ow d e cur, InChain x := by
  intro x hx
  unfold nxt at hx
  split_ifs at hx
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    rw [chs, save_fst h he]; exact fchain_in h hd _ _ _ (getD_in zero_chain hc _)
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    rw [ftsNodeM, evalWithAnswerFn_bind]; exact inChain_chainNodeOf _
theorem climb_in {U pos r ow lf : Nat} {ds : List Nat} (hds : ∀ d < roundL r, ds.getD d 0 ≤ CodeW.capAt U ow r d) (hlf : lf < 2 ^ roundL r) (h14 : r = 14 → roundL r ≤ 2) : ∀ n ≤ roundL r, ∀ cur,
    (∀ x ∈ cur, InChain x) → ∀ x ∈ (evalWithAnswerFn h (ftsClimbM U pos r ow lf ds n cur)).2, InChain x
  | 0, _, _, _, x, hx => by cases hx
  | d + 1, hd, cur, hc, x, hx => by
    have hd2 : ¬ (r = 14 ∧ d = 2) := by rintro ⟨e, rfl⟩; have := h14 e; omega
    by_cases stop : r = 0 ∧ d = 3
    · obtain ⟨rfl, rfl⟩ := stop
      rw [eighth_stop h U pos ow lf ds cur hlf] at hx
      rw [List.mem_singleton.1 hx]
      simp only [chs, ftsChainSaveM, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      exact fchain_in h hd2 _ _ _ (getD_in zero_chain hc _)
    rw [climb_succ h (by omega) ds cur (idx_lt hlf hd)] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact climb_in hds hlf h14 d (by omega) _ (nxt_in h hd2 hc (hds d hd)) x hx
    · rw [List.mem_singleton.1 hx]
      simp only [chs, ftsChainSaveM, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      exact fchain_in h hd2 _ _ _ (getD_in zero_chain hc _)

theorem seedRow_in (n : Nat) (ds : List Nat) : ∀ x ∈ seedRow n ds, InStep1 x := by
  induction n generalizing ds with
  | zero => simp [seedRow]
  | succ n ih =>
    cases n with
    | zero => simpa [seedRow] using seed_in (BitVec.ofNat 128 (ds.headD 0))
    | succ n =>
      rw [seedRow]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact seed_in _
      · exact ih _ x hx

theorem rowSeeds_in (seed : BitVec 128) (gd : GoodDigest) (r : Nat) :
    ∀ x ∈ rowSeeds h seed gd r, InStep1 x := by
  unfold rowSeeds
  split
  · rw [ftsSeedsM, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    exact seedRow_in _ _
  · rw [evalWithAnswerFn_pure]; simp

theorem lvs_in (seeds : List Node) (hs : ∀ x ∈ seeds, InStep1 x) (pos U r ow : Nat) (tops : List (Node × Node)) {e : Nat} (he : r = 14 → e ≤ cap 14 2) :
    ∀ x ∈ lvs h seeds pos U r ow tops e, InChain x.1 ∧ InStep1 x.2 := by
  intro x hx
  unfold lvs ftsLeavesM at hx
  split_ifs at hx with h14
  · rw [eval_seqM_range] at hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    constructor
    · rw [save_fst h (U := U) (r := 14) (ow := ow) (d := 2) (he h14), show CodeW.capAt U ow 14 2 = cap 14 2 from rfl, show cap 14 2 = (cap 14 2 - 1) + 1 by decide, fchain_add, ftsChainM, evalWithAnswerFn_bind]
      exact red_in (r := 14) (d := 2) (st := 0 + (cap 14 2 - 1)) (by decide) _
    · simp only [ftsChainSaveM, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      exact fchain_in1 h _ _ _ (getD_in (chain_step1 zero_chain) hs _)
  · rw [evalWithAnswerFn_pure] at hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    refine ⟨getD_in zero_chain ?_ _, chain_step1 zero_chain⟩
    generalize hg : evalWithAnswerFn h (ftsMergeRowM _ _ _ _) = gs
    by_cases hj : smGroup r ow j < gs.length
    case neg => rw [List.getD_eq_default _ _ (by omega)]; simp
    rw [List.getD_eq_getElem _ _ hj]
    have hxs := List.getElem_mem hj
    generalize gs[smGroup r ow j] = xs at hxs ⊢
    rw [← hg] at hxs
    rw [ftsMergeRowM, eval_seqM_range] at hxs
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hxs
    unfold ftsGroupM
    split
    · rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      intro n hn
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hn
      exact inChain_smValue _ _
    · rw [eval_seqM_range]
      intro n hn
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hn
      rw [evalWithAnswerFn_map]
      exact inChain_chainNodeOf _
  · rw [eval_seqM_range] at hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
    exact ⟨inChain_chainNodeOf _, chain_step1 zero_chain⟩

private theorem rank_le (U ow : Nat) (c : Choice) {r : Nat} (hr : r < 15) (d : Nat) :
    (if t : r < 15 then CodeW.digitsAt U ow r (c.wd ⟨r,t⟩).val else []).getD d 0 ≤
      CodeW.capAt U ow r d := by
  have book := CodeW.wordsAt_ok U ow r hr
  have hk : (c.wd ⟨r, hr⟩).val < (CodeW.wordsAt U ow r).length := by
    rw [book.1]; exact (c.wd ⟨r,hr⟩).isLt
  rw [dif_pos hr, CodeW.digitsAt, List.getD_eq_getElem _ _ hk]
  have hw := book.2 _ (List.getElem_mem hk)
  by_cases hd : d < (CodeW.wordsAt U ow r)[(c.wd ⟨r,hr⟩).val].length
  · simpa only [CodeW.capAt, List.getD_eq_getElem?_getD] using hw.2.2 d hd
  · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

theorem own_in (seed : BitVec 128) (gd : GoodDigest) {r : Nat} (hr : r < 15) (tops : List (Node × Node)) (ow : Nat) :
    InStep1 (own h seed gd r tops ow).2.1 ∧ ∀ x ∈ (own h seed gd r tops ow).2.2, InChain x := by
  have hv := lvs_in h _ (rowSeeds_in h seed gd r) gd.pos.nat gd.pos.U r ow tops (e := (if t : r < 15 then CodeW.digitsAt gd.pos.U ow r (gd.ch.wd ⟨r,t⟩).val else []).getD 2 0) (by rintro rfl; exact rank_le gd.pos.U ow gd.ch hr 2)
  rw [own, eval_owner]
  constructor
  · dsimp only
    by_cases hi : gd.ch.leaf r < (lvs h (rowSeeds h seed gd r) gd.pos.nat gd.pos.U r ow tops ((if t : r < 15 then CodeW.digitsAt gd.pos.U ow r (gd.ch.wd ⟨r,t⟩).val else []).getD 2 0)).length
    · rw [List.getD_eq_getElem _ _ hi]; exact (hv _ (List.getElem_mem hi)).2
    · rw [List.getD_eq_default _ _ (by omega)]; exact chain_step1 zero_chain
  · refine climb_in h (fun d _ => rank_le gd.pos.U ow gd.ch hr d) (S2769.leaf_lt gd.ch r) (by rintro rfl; decide) _ le_rfl _ fun x hx => ?_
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

/-- A nonzero round supplies one pair per owner. -/
theorem nextTops_getD (seed : BitVec 128) (gd : GoodDigest) {r : Nat} (hr : r ≠ 0)
    (tops : List (Node × Node)) {ow : Nat} (ho : ow < nOwners gd.pos.U r) :
    (nextTops h seed gd r tops).getD ow 0 =
      (own h seed gd r tops ow).1.getD 0 0 := by
  let f := own h seed gd r tops
  have he (i : Nat) : (f i).1 = [(f i).1.getD 0 0] := by
    unfold f
    rw [own, eval_owner]
    simp only [if_neg hr]
    rfl
  have singleton (xs : List Nat) :
      (xs.map f).flatMap Prod.fst = xs.map (fun i => (f i).1.getD 0 0) := by
    induction xs with
    | nil => rfl
    | cons i xs ih => rw [List.map_cons, List.flatMap_cons, ih, he i]; rfl
  rw [nextTops, singleton, getD_map_range _ _ ho]

def verifyLeaf (gd : GoodDigest) (sg : ParsedSig) (r : Nat) (t : Node × Node) :
    OracleComp HashSpec Node :=
  if r = 14 then ftsChainM gd.pos.nat 14 (gd.owner 14) 2 (gd.ch.leaf r)
      (cap 14 2 - (gd.ch.digitsAt gd.pos.U r).getD 2 0) ((gd.ch.digitsAt gd.pos.U r).getD 2 0) sg.guard
  else ftsVerifyMergeM gd.pos.U gd.pos.nat r (gd.owner r) (gd.ch.leaf r) t

theorem verifyRounds_step (gd : GoodDigest) (sg : ParsedSig) (r : Nat) (t : Node × Node) :
    ftsVerifyRoundsM gd sg (r + 1) t =
    (verifyLeaf gd sg r t >>= fun nd =>
     ftsVerifyClimbM gd.pos.U gd.pos.nat r (gd.owner r) (sg.non 4) (gd.ch.digitsAt gd.pos.U r)
       (fun d => sg.chainLike (1 + ftsEdgeOff r + d)) (roundL r) (gd.ch.leaf r) nd >>=
     fun pair => ftsVerifyRoundsM gd sg r pair) := by
  rw [ftsVerifyRoundsM, verifyLeaf]; dsimp only; split_ifs <;> rfl

def inputs (seed : BitVec 128) (gd : GoodDigest) (r : Nat) (tops : List (Node × Node)) :
    List Node :=
  (lvs h (rowSeeds h seed gd r) gd.pos.nat gd.pos.U r (gd.owner r) tops
    ((gd.ch.digitsAt gd.pos.U r).getD 2 0)).map Prod.fst

theorem verifyLeaf_eq (seed : BitVec 128) (gd : GoodDigest) (sg : ParsedSig) {r : Nat}
    (hr : r < 15) (tops : List (Node × Node)) (t : Node × Node)
    (ht : r + 1 < 15 → t = tops.getD (gd.owner (r+1)) 0)
    (hg : r = 14 → sg.guard = (own h seed gd r tops (gd.owner r)).2.1) :
    evalWithAnswerFn h (verifyLeaf gd sg r t) = (inputs h seed gd r tops).getD (gd.ch.leaf r) 0 := by
  have ho : gd.owner r < nOwners gd.pos.U r := S2769.owner_lt_nOwners (U_pos _) gd.ch r hr
  have hlf := S2769.leaf_lt gd.ch r
  have hm (xs : List (Node × Node)) (i : Nat) : (xs.map Prod.fst).getD i 0 = (xs.getD i 0).1 :=
    List.getD_map (f := Prod.fst) (d := (0 : Node × Node)) ..
  rw [inputs, hm, verifyLeaf]
  split_ifs with h14
  · subst r
    rw [leaf_guard h _ tops _ hlf, hg rfl, own, eval_owner]; rfl
  · rw [leaf_merge h _ gd.pos tops _ (by omega) ho hlf, ht (by omega)]
    have : gd.owner (r + 1) = child r (gd.owner r) (gd.ch.leaf r) := by
      unfold GoodDigest.owner CodeW.Choice.leaf; rw [CodeW.owner, dif_pos hr, dif_pos hr]
    rw [this]

set_option maxHeartbeats 600000 in
/-- At the end of rounds 14 through 1, all but the first three guard openings
have been accounted for. The leaf of round zero is the selected merge. -/
theorem rounds_fwd (seed : BitVec 128) (gd : GoodDigest) (sg : ParsedSig) :
    ∀ n, 0 < n → n ≤ 15 → ∀ tops t, (n < 15 → t = tops.getD (gd.owner n) 0) →
    (n = 15 → sg.guard = (evalWithAnswerFn h (ftsRoundsM seed gd n tops)).2.1) →
    (∀ i < eOff n - 3, sg.chainLike (1 + (3 + i)) =
      (evalWithAnswerFn h (ftsRoundsM seed gd n tops)).2.2.getD i 0) →
    ∃ base, (evalWithAnswerFn h (ftsRoundsM seed gd n tops)).1 = nextTops h seed gd 0 base ∧
      (∀ j < 1, sg.chainLike (1 + (3 + j)) = (own h seed gd 0 base (gd.owner 0)).2.2.getD j 0) ∧
      evalWithAnswerFn h (ftsVerifyRoundsM gd sg n t) =
        evalWithAnswerFn h (ftsVerifyClimbM gd.pos.U gd.pos.nat 0 (gd.owner 0) (sg.non 4)
          (gd.ch.digitsAt gd.pos.U 0) (fun d => sg.chainLike (1 + d)) 4 (gd.ch.leaf 0)
          ((inputs h seed gd 0 base).getD (gd.ch.leaf 0) 0))
  | 0, hn, _, _, _, _, _, _ => by omega
  | r + 1, _, hr, tops, t, ht, hg, he => by
    have hr' : r < 15 := hr
    have ho : gd.owner r < nOwners gd.pos.U r := S2769.owner_lt_nOwners (U_pos gd.pos) gd.ch r hr'
    have hlf := S2769.leaf_lt gd.ch r
    have hL := rounds_length h seed gd r (by omega) (nextTops h seed gd r tops)
    rw [rounds_succ h seed gd hr'] at hg he ⊢
    dsimp only at hg he ⊢
    have hleaf := verifyLeaf_eq h seed gd sg hr' tops t ht (fun h14 => by
      rw [hg (by omega), if_pos h14])
    rw [verifyRounds_step, evalWithAnswerFn_bind, hleaf, evalWithAnswerFn_bind]
    by_cases hz : r = 0
    · subst r
      simp only [ftsRoundsM, evalWithAnswerFn_pure, List.nil_append] at he ⊢
      rw [ftsVerifyRoundsM, evalWithAnswerFn_pure]
      exact ⟨tops, rfl, fun j hj => he j hj, rfl⟩
    have hoff : 3 ≤ eOff r := (show ∀ k < 15, k ≠ 0 → 3 ≤ eOff k by decide) r hr' hz
    rw [edgeOff_succ r hr'] at he
    have hed : ∀ d < roundL r, sg.chainLike (1 + ftsEdgeOff r + d) =
        (own h seed gd r tops (gd.owner r)).2.2.getD d 0 := fun d hd => by
      rw [eOff_eq r hr', show 1 + eOff r + d = 1 + (3 + (eOff r - 3 + d)) by omega,
        he _ (by omega), List.getD_append_right _ _ _ _ (by rw [hL]; omega), hL, Nat.add_sub_cancel_left]
    refine rounds_fwd seed gd sg r (by omega) (by omega) (nextTops h seed gd r tops) _ ?_
      (by intro; omega) (fun i hi => by rw [he i (by omega), List.getD_append _ _ _ _ (by rw [hL]; exact hi)])
    intro _
    rw [nextTops_getD h seed gd hz _ ho]
    obtain ⟨d, hd⟩ : ∃ d, roundL r = d + 1 := ⟨roundL r - 1, by have := roundL_pos r; omega⟩
    have hc := climb_fwd h (U := gd.pos.U) (pos := gd.pos.nat) (ow := gd.owner r) hz (sg.non 4)
      (ds := gd.ch.digitsAt gd.pos.U r) (fun j _ => S2769.digitAt_le gd.pos.U gd.ch hr' j) hlf
      (fun j => sg.chainLike (1 + ftsEdgeOff r + j)) d (by omega) (inputs h seed gd r tops)
      (fun j hj => by rw [hed j (by omega), own, eval_owner, hd]; rfl)
    rw [← hd, Nat.sub_self, pow_zero, Nat.div_one] at hc
    rw [hc, own, eval_owner]
    dsimp only
    rw [if_neg hz]; rfl

/-- Select a eighth from a flat sequence of eight pairs per owner. -/
theorem flat_eight {α β : Type} (f : α → List β) (z : α) (d : β) (hf : ∀ a, (f a).length = 8)
    (xs : List α) (i j : Nat) (hi : i < xs.length) (hj : j < 8) :
    (xs.flatMap f).getD (8 * i + j) d = (f (xs.getD i z)).getD j d := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero => rw [Nat.mul_zero, Nat.zero_add, List.getD_append _ _ _ _ (by rw [hf]; exact hj), List.getD_cons_zero]
    | succ i =>
      rw [List.getD_append_right _ _ _ _ (by rw [hf]; omega), hf,
        show 8 * (i+1) + j - 8 = 8*i+j by omega, List.getD_cons_succ]
      exact ih i (by simpa using hi)

theorem eighth_at (seed : BitVec 128) (gd : GoodDigest) (base : List (Node × Node))
    (q : Nat) (hq : q < 8) :
    (nextTops h seed gd 0 base).getD (8 * gd.owner 0 + q) 0 =
      (own h seed gd 0 base (gd.owner 0)).1.getD q 0 := by
  have ho : gd.owner 0 < nOwners gd.pos.U 0 := S2769.owner_lt_nOwners (U_pos _) gd.ch 0 (by decide)
  have he (i : Nat) : (own h seed gd 0 base i).1.length = 8 := by
    rw [own, eval_owner]; dsimp only; rw [List.length_map, List.length_range]; rfl
  rw [nextTops, List.flatMap_map, flat_eight _ 0 0 he _ _ _ (by rw [List.length_range]; exact ho) hq,
    List.getD_eq_getElem (List.range (nOwners gd.pos.U 0)) _ (by rw [List.length_range]; exact ho), List.getElem_range]

def guardPair (pos ow d idx : Nat) (ds : List Nat) (cur : List Node) : Node × Node :=
  ((chs h 16 pos 0 ow d (ds.getD d 0) cur (2 * idx)).1,
   (chs h 16 pos 0 ow d (ds.getD d 0) cur (2 * idx + 1)).1)

theorem guard_step (pos ow n d i : Nat) (hd : d ≠ 0) (ds : List Nat)
    (he : ds.getD d 0 ≤ cap 0 d) (eds : Nat → Node) (cur : List Node)
    (hs : eds d = (chs h 16 pos 0 ow d (ds.getD d 0) cur (i ^^^ 1)).2) :
    evalWithAnswerFn h (ftsVerifyClimbM 16 pos 0 ow n ds eds (d+1) i (cur.getD i 0)) =
    let p := guardPair h pos ow d (i / 2) ds cur
    evalWithAnswerFn h (ftsVerifyClimbM 16 pos 0 ow n ds eds d (i / 2)
      (evalWithAnswerFn h (ftsNodeM pos 0 ow d (i/2) n p.1 p.2))) := by
  rw [ftsVerifyClimbM]
  simp only [evalWithAnswerFn_bind, if_neg hd]
  rw [← save_fst h (U := 16) (ow := ow) (r := 0) (d := d) he, hs, chs, ← save_snd]
  have ho := order_fam (fun j => (chs h 16 pos 0 ow d (ds.getD d 0) cur j).1) i
  simp only [chs] at ho
  rw [ho]; rfl


theorem verify_zero (U pos ow n : Nat) (ds : List Nat) (eds : Nat → Node) :
    ∀ d i x, ftsVerifyClimbM U pos 0 ow n ds eds d i x =
      ftsVerifyClimbM 16 pos 0 ow n ds eds d i x
  | 0, _, _ => rfl
  | d+1, i, x => by
    simp only [ftsVerifyClimbM, show CodeW.capAt U ow 0 d = CodeW.capAt 16 ow 0 d from rfl,
      verify_zero U pos ow n ds eds d]

theorem eighth_fwd (U pos ow n lf : Nat) (hlf : lf < 16) (ds : List Nat)
    (hd : ∀ d, ds.getD d 0 ≤ cap 0 d) (eds : Nat → Node) (cur : List Node)
    (hs : ∀ j < 1, eds (3+j) = (evalWithAnswerFn h (ftsClimbM U pos 0 ow lf ds 4 cur)).2.getD j 0) :
    evalWithAnswerFn h (ftsVerifyClimbM U pos 0 ow n ds eds 4 lf (cur.getD lf 0)) =
    let ends := (evalWithAnswerFn h (ftsClimbM U pos 0 ow lf ds 4 cur)).1
    let x := ends.getD (2 * (lf/2)) 0
    let y := ends.getD (2 * (lf/2) + 1) 0
    evalWithAnswerFn h (ftsVerifyClimbM 16 pos 0 ow n ds eds 3 (lf/2)
      (chainNodeOf (h (wireEighthN pos ow (lf/2) n x y)))) := by
  have h3 := hs 0 (by decide)
  rw [eighth_stop h _ _ _ _ _ _ hlf] at h3 ⊢
  rw [show 2 ^ (roundL 0 - 1 - 3) = 1 from rfl, Nat.div_one] at h3
  change eds 3 = (chs h 16 pos 0 ow 3 (ds.getD 3 0) cur (lf ^^^ 1)).2 at h3
  rw [verify_zero, guard_step h pos ow n 3 lf (by decide) ds (hd 3) eds cur h3]
  dsimp only
  rw [getD_map_range _ _ (by omega), getD_map_range _ _ (by omega),
    ftsNodeM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
  rfl

theorem verify_eighth (seed : BitVec 128) (gd : GoodDigest) (sg : ParsedSig)
    (hg : sg.guard = (evalWithAnswerFn h (ftsRoundsM seed gd 15 [])).2.1)
    (he : ∀ i < 43, sg.chainLike (1 + (3 + i)) =
      (evalWithAnswerFn h (ftsRoundsM seed gd 15 [])).2.2.getD i 0) :
    evalWithAnswerFn h (ftsVerifyRoundsM gd sg 15 0) =
    let q := gd.ch.leaf 0 / 2
    let p := (evalWithAnswerFn h (ftsRoundsM seed gd 15 [])).1.getD (8 * gd.owner 0 + q) 0
    evalWithAnswerFn h (ftsVerifyClimbM 16 gd.pos.nat 0 (gd.owner 0) (sg.non 4)
      (gd.ch.digits 0) (fun d => sg.chainLike (1+d)) 3 q
      (chainNodeOf (h (wireEighthN gd.pos.nat (gd.owner 0) q (sg.non 4) p.1 p.2)))) := by
  obtain ⟨base, hb, hs, hv⟩ := rounds_fwd h seed gd sg 15 (by decide) le_rfl [] 0
    (by intro; omega) (fun _ => hg) he
  have hlf : gd.ch.leaf 0 < 16 := S2769.leaf_lt gd.ch 0
  have hq : gd.ch.leaf 0 / 2 < 8 := by omega
  rw [hv, hb]
  dsimp only
  rw [eighth_at h seed gd base _ hq, own, eval_owner]
  dsimp only
  rw [if_pos rfl, getD_map_range _ _ hq]
  exact eighth_fwd h gd.pos.U _ _ _ _ hlf _ (S2769.digit_le gd.ch (by decide)) _ _ (fun j hj => by
    rw [hs j hj, own, eval_owner]; rfl)

/-- Follow just the owner bits. The subtree still has three guard levels. -/
def cut : Tr → List Bool → Option (Tr × List Nat)
  | t, [] => some (t, [])
  | .join b _ l r, x :: bs => (cut (if x then r else l) bs).map fun q => (q.1, q.2 ++ [b])
  | _, _ => none

theorem cut_fts : ∀ s < 3, ∀ o < 2 ^ (4 + s),
    cut (ftsShape (4+s)) (route (4+s) o) =
      some (ownerShape (4+s), (List.range (4+s)).map (ftsMod (4+s))) := by
  intro s hs; interval_cases s <;> decide +kernel

open ShrincsGolfCandidate.S2795.Wire (wireBgsNode)

section OwnerPath
variable (pos : Nat) (tops : List (Node × Node)) (ds : List Nat)

theorem upper_in {t : Tr} {k i : Nat} {v : VT}
    (hv : v.Good h (ftsCtx pos tops ds) t (k + 3) i) : InMerkle v.val := by
  cases t <;> cases v
  · have e := hv.2
    have ex := congrArg Prod.fst e
    dsimp only at ex
    rw [VT.val, ex]; exact inMerkle_merkleNodeOf _
  · exact hv.elim
  · exact hv.elim
  · have e := hv.2.1
    have ex := congrArg Prod.fst e
    dsimp only at ex
    rw [VT.val, ex]; exact inMerkle_merkleNodeOf _

/-- At the owner, the two guard siblings precede all Merkle siblings.
Only the prefix of the list of saved values matters. -/
def Follows (v w : VT) (bs : List Bool) (S : List Node) : Prop :=
  ∀ tail, (v.path (bs ++ tail)).1 = (w.path tail).1 ++ S ∧
    (v.path (bs ++ tail)).2 = (w.path tail).2 ∧
    ∃ ys, v.openings (bs ++ tail) = w.openings tail ++ ys

theorem owner_node {ow : Nat} {base : Tr} :
    ∀ m t i v B, VT.Good h (ftsCtx pos tops ds) t (m + 3) i v →
    cut t (route m ow) = some (base, B) → ow / 2 ^ m = i →
    ∃ w S, VT.Good h (ftsCtx pos tops ds) base 3 ow w ∧ Follows v w (route m ow) S ∧
      S.length = m ∧ B.length = m ∧ (∀ x ∈ S, InMerkle x) ∧
      ∀ sib, SibOk sib 0 m S B →
        evalWithAnswerFn h (climbM (wireBgsMerkle pos) sib m 0 ow w.val) = v.val := by
  intro m
  induction m with
  | zero =>
    intro t i v B hv hb hi
    rw [pow_zero, Nat.div_one] at hi
    subst i
    rw [show route 0 ow = [] from rfl, cut] at hb
    cases hb
    exact ⟨v, [], hv, fun tail => ⟨(List.append_nil _).symm, rfl, [], (List.append_nil _).symm⟩,
      rfl, rfl, by simp, fun _ _ => rfl⟩
  | succ m ih =>
    intro t i v B hv hb hi
    rw [route_succ] at hb ⊢
    rcases t with _ | ⟨b, n, tl, tr⟩
    · cases hb
    rcases v with _ | ⟨x, l, r, mid⟩
    · exact hv.elim
    obtain ⟨ag, hx, g1, g2⟩ := hv
    rw [cut] at hb
    obtain ⟨⟨t0, B0⟩, hb0, e⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have hg : VT.Good h (ftsCtx pos tops ds) (if ow.testBit m then tr else tl) (m + 3)
        (ow / 2 ^ m) (if ow.testBit m then r else l) := by
      rw [bit_div, hi]
      cases ow.testBit m
      · exact g1
      · exact g2
    obtain ⟨w, S, hw, hp, hs, hB, hS, hf⟩ := ih _ _ _ _ hg hb0 rfl
    have hm : InMerkle (if ow.testBit m then l else r).val := by
      cases ow.testBit m
      · exact upper_in h pos tops ds (k := m) g2
      · exact upper_in h pos tops ds (k := m) g1
    refine ⟨w, S ++ [(if ow.testBit m then l else r).val], hw, ?_,
      by rw [List.length_append, hs]; rfl, by rw [List.length_append, hB]; rfl, ?_, ?_⟩
    · intro tail
      obtain ⟨e1,e2,ys,e3⟩ := hp tail
      simp only [List.cons_append, VT.path, VT.openings, e1, e2, e3, List.append_assoc]
      exact ⟨trivial, trivial, ys ++ [(if ow.testBit m then l else r).mid], rfl⟩
    · intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hS y hy
      · rw [List.mem_singleton.mp hy]; exact hm
    · intro sib hsb
      obtain ⟨s1,s2⟩ := sib_init hs hB hsb
      rw [climb_snoc]
      dsimp only
      rw [hf sib s1, hi]
      have ha := agree_side ag (ow.testBit m)
      rw [val_side] at s2 ⊢
      rw [s2 _ ha, order_bit (bit_div ow m), Nat.zero_add]
      change (x, mid) = (merkleNodeOf (h (wireBgsMerkle pos m i l.val r.val)), 0) at hx
      exact (Prod.mk.inj hx).1.symm

def savedPair (q : VT × VT) : List Bool → List Node
  | [] => []
  | b :: rest => (if b then q.2 else q.1).openings rest

theorem owner_path {u ow : Nat} {p : VT × VT} (hu : 0 < u)
    (hp : PairGood h (ftsCtx pos tops ds) (ftsShape u) (u + 3) p)
    (hb : cut (ftsShape u) (route u ow) = some (ownerShape u, (List.range u).map (ftsMod u)))
    (hi : ow < 2 ^ u) :
    ∃ w S, VT.Good h (ftsCtx pos tops ds) (ownerShape u) 3 ow w ∧
      (∀ tail, (openPair p (route u ow ++ tail)).1 = (w.path tail).1 ++ S ∧
        (openPair p (route u ow ++ tail)).2 = (w.path tail).2 ∧
        ∃ ys, savedPair p (route u ow ++ tail) = w.openings tail ++ ys) ∧
      S.length = u ∧ (∀ x ∈ S, InMerkle x) ∧
      ∀ sib, SibOk sib 0 u S ((List.range u).map (ftsMod u)) →
        let nd := evalWithAnswerFn h (climbM (wireBgsMerkle pos) sib (u-1) 0 ow w.val)
        order (ow / 2 ^ (u-1)) nd (sib (u-1) nd) = nodesOf p := by
  cases u with
  | zero => omega
  | succ m =>
    rw [route_succ] at hb ⊢
    generalize ftsShape (m + 1) = t at hp hb
    rcases t with _ | ⟨b,n,tl,tr⟩
    · exact hp.elim
    obtain ⟨ag,g1,g2⟩ := hp
    rw [cut] at hb
    obtain ⟨⟨t0,B0⟩,hb0,e⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨rfl,eB⟩ := Prod.mk.inj e
    have hd := bit_div ow m
    have hg : VT.Good h (ftsCtx pos tops ds) (if ow.testBit m then tr else tl) (m+3)
        (ow / 2 ^ m) (if ow.testBit m then p.2 else p.1) := by
      rw [hd, Nat.div_eq_of_lt hi]
      cases ow.testBit m
      · exact g1
      · exact g2
    obtain ⟨w,S,hw,hp,hs,hB,hS,hf⟩ := owner_node h pos tops ds _ _ _ _ _ hg hb0 rfl
    have hm : InMerkle (if ow.testBit m then p.1 else p.2).val := by
      cases ow.testBit m
      · exact upper_in h pos tops ds (k := m) g2
      · exact upper_in h pos tops ds (k := m) g1
    refine ⟨w, S ++ [(if ow.testBit m then p.1 else p.2).val], hw, ?_,
      by rw [List.length_append,hs]; rfl, ?_, ?_⟩
    · intro tail
      obtain ⟨e1,e2,ys,e3⟩ := hp tail
      simp only [List.cons_append, openPair, savedPair, e1, e2, e3, List.append_assoc]
      exact ⟨trivial,trivial,ys,rfl⟩
    · intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hS y hy
      · rw [List.mem_singleton.mp hy]; exact hm
    · intro sib hsb
      rw [← eB] at hsb
      obtain ⟨s1,s2⟩ := sib_init hs hB hsb
      dsimp only [Nat.succ_sub_one]
      rw [hf sib s1]
      have ha := agree_side ag (ow.testBit m)
      rw [val_side, Nat.zero_add] at s2
      rw [val_side, s2 _ ha, order_bit hd]
      rfl

/-- A saved sibling guard can be resumed at the transmitted digit. -/
def Resumes (ow d i : Nat) (v : VT) : Prop :=
  evalWithAnswerFn h (ftsChainM pos 0 ow d i (cap 0 d - ds.getD d 0) (ds.getD d 0) v.mid) = v.val ∧
  InChain v.mid

def Ends (ow d i : Nat) (v : VT) (x : Node) : Prop :=
  evalWithAnswerFn h (ftsChainM pos 0 ow d i 0 (cap 0 d) x) = v.val

theorem saved_guard {ow d i : Nat} {x : Node} {v : VT} (hx : InChain x)
    (hd : ds.getD d 0 ≤ cap 0 d)
    (e : (v.val, v.mid) = evalWithAnswerFn h (ftsChainSaveM 16 pos 0 ow d i (ds.getD d 0) x)) :
    Ends h pos ow d i v x ∧ Resumes h pos ds ow d i v := by
  constructor
  · unfold Ends; rw [show cap 0 d = CodeW.capAt 16 ow 0 d from rfl, ← save_fst h (U := 16) (ow := ow) (r := 0) (d := d) hd, ← e]
  · unfold Resumes
    have eq := save_snd h 16 pos 0 ow d i (ds.getD d 0) x
    rw [← e] at eq
    refine ⟨eq.symm, ?_⟩
    have es := congrArg Prod.snd e
    simp only [ftsChainSaveM, evalWithAnswerFn_bind, evalWithAnswerFn_pure] at es
    rw [es]
    exact fchain_in h (by simp) _ _ _ hx

def eighthStart (ow q n : Nat) : Node :=
  let p := tops.getD (8*ow+q) 0
  chainNodeOf (h (wireEighthN pos ow q n p.1 p.2))

theorem eighth_good {ow q : Nat} (hq : q < 8) {v : VT}
    (hd : ds.getD 2 0 ≤ cap 0 2)
    (hv : v.Good h (ftsCtx pos tops ds) (.tip (mNonce 4)) 0 (8*ow+q)) :
    (v.path []).1 = [] ∧ (v.path []).2 < mNonce 4 ∧ v.openings [] = [] ∧
    Ends h pos ow 2 q v (eighthStart h pos tops ow q (v.path []).2) ∧
    Resumes h pos ds ow 2 q v := by
  cases v with
  | up => exact hv.elim
  | low x n mid =>
    refine ⟨rfl,hv.1,rfl, saved_guard h pos ds (inChain_chainNodeOf _) hd ?_⟩
    have he := hv.2
    change (x,mid) = evalWithAnswerFn h (ftsChainSaveM 16 pos 0 ((8*ow+q)/8) 2 ((8*ow+q)%8) (ds.getD 2 0)
      (chainNodeOf (h (wireEighthN pos ((8*ow+q)/8) ((8*ow+q)%8) n (tops.getD (8*ow+q) 0).1 (tops.getD (8*ow+q) 0).2)))) at he
    rw [show (8*ow+q)/8 = ow by omega, show (8*ow+q)%8 = q by omega] at he
    exact he

def quarterStart (ow i : Nat) (x y : VT) : Node :=
  chainNodeOf (h (wireBgsNode pos 0 ow 2 i x.val y.val))

def QuarterShape (u : Nat) : Tr :=
  .join 1 (mQuarterCap u) (.tip (mNonce 4)) (.tip (mNonce 4))

theorem quarter_good {ow i u : Nat} (hi : i < 4) {v : VT}
    (hd : ds.getD 1 0 ≤ cap 0 1)
    (hv : v.Good h (ftsCtx pos tops ds) (QuarterShape u) 1 (4*ow+i)) :
    Resumes h pos ds ow 1 i v ∧
    ∃ x y mid, v = .up v.val x y mid ∧ Ends h pos ow 1 i v (quarterStart h pos ow i x y) ∧
      x.Good h (ftsCtx pos tops ds) (.tip (mNonce 4)) 0 (8*ow+2*i) ∧
      y.Good h (ftsCtx pos tops ds) (.tip (mNonce 4)) 0 (8*ow+(2*i+1)) := by
  cases v with
  | low => exact hv.elim
  | up z x y mid =>
    obtain ⟨_,he,hx,hy⟩ := hv
    change (z,mid) = evalWithAnswerFn h (ftsChainSaveM 16 pos 0 ((4*ow+i)/4) 1 ((4*ow+i)%4) (ds.getD 1 0)
      (chainNodeOf (h (wireBgsNode pos 0 ((4*ow+i)/4) 2 ((4*ow+i)%4) x.val y.val)))) at he
    rw [show (4*ow+i)/4 = ow by omega, show (4*ow+i)%4 = i by omega] at he
    have eg := saved_guard h pos ds (v := .up z x y mid) (ow := ow) (i := i)
      (x := quarterStart h pos ow i x y) (inChain_chainNodeOf _) hd he
    rw [show 8*ow+2*i = 2*(4*ow+i) by omega, show 8*ow+(2*i+1) = 2*(4*ow+i)+1 by omega]
    exact ⟨eg.2, x,y,mid,rfl,eg.1,hx,hy⟩

/-- Apply the active guard in full and finish the other guard from its checkpoint. -/
def halfStart (ow i : Nat) (x y : VT) : Node :=
  chainNodeOf (h (wireBgsNode pos 0 ow 1 i x.val y.val))

def HalfShape (u : Nat) : Tr :=
  .join 1 (mHalfCap u) (QuarterShape u) (QuarterShape u)

theorem half_good {ow i u : Nat} (hi : i < 2) {v : VT}
    (hd : ds.getD 0 0 ≤ cap 0 0)
    (hv : v.Good h (ftsCtx pos tops ds) (HalfShape u) 2 (2*ow+i)) :
    Resumes h pos ds ow 0 i v ∧
    ∃ x y mid, v = .up v.val x y mid ∧ Ends h pos ow 0 i v (halfStart h pos ow i x y) ∧
      x.Good h (ftsCtx pos tops ds) (QuarterShape u) 1 (4*ow+2*i) ∧
      y.Good h (ftsCtx pos tops ds) (QuarterShape u) 1 (4*ow+(2*i+1)) := by
  cases v with
  | low => exact hv.elim
  | up z x y mid =>
    obtain ⟨_,he,hx,hy⟩ := hv
    change (z,mid) = evalWithAnswerFn h (ftsChainSaveM 16 pos 0 ((2*ow+i)/2) 0 ((2*ow+i)%2) (ds.getD 0 0)
      (chainNodeOf (h (wireBgsNode pos 0 ((2*ow+i)/2) 1 ((2*ow+i)%2) x.val y.val)))) at he
    rw [show (2*ow+i)/2 = ow by omega, show (2*ow+i)%2 = i by omega] at he
    have eg := saved_guard h pos ds (v := .up z x y mid) (ow := ow) (i := i)
      (x := halfStart h pos ow i x y) (inChain_chainNodeOf _) hd he
    rw [show 4*ow+2*i = 2*(2*ow+i) by omega, show 4*ow+(2*i+1) = 2*(2*ow+i)+1 by omega]
    exact ⟨eg.2, x,y,mid,rfl,eg.1,hx,hy⟩

/-- Apply the active guard in full and finish the other guard from its checkpoint. -/
theorem finish_pair {ow d i j : Nat} {b : Bool} (hi : i = 2*j+b.toNat)
    (x y : VT) {z : Node} (ha : Ends h pos ow d i (if b then y else x) z)
    (hb : Resumes h pos ds ow d (i ^^^ 1) (if b then x else y)) :
    order i (evalWithAnswerFn h (ftsChainM pos 0 ow d i 0 (cap 0 d) z))
      (evalWithAnswerFn h (ftsChainM pos 0 ow d (i ^^^ 1) (cap 0 d - ds.getD d 0)
        (ds.getD d 0) (if b then x else y).mid)) = (x.val, y.val) := by
  unfold Ends at ha
  rw [ha, hb.1, val_side, val_side, order_bit hi]

theorem quarter_path {ow i q u : Nat} {v : VT} {b : Bool} (hi : i < 4)
    (hq : q = 2*i+b.toNat) (hd : ∀ d, ds.getD d 0 ≤ cap 0 d)
    (hv : v.Good h (ftsCtx pos tops ds) (QuarterShape u) 1 (4*ow+i)) :
    (v.path [b]).1.length = 1 ∧ (v.path [b]).2 < mNonce 4 ∧
    ∃ s z, v.openings [b] = [s] ∧ InChain s ∧ Ends h pos ow 1 i v z ∧
    ∀ eds : Nat → Node, eds 2 = s →
      evalWithAnswerFn h (ftsVerifyClimbM 16 pos 0 ow (v.path [b]).2 ds eds 3 q
        (eighthStart h pos tops ow q (v.path [b]).2)) =
      evalWithAnswerFn h (ftsVerifyClimbM 16 pos 0 ow (v.path [b]).2 ds eds 2 i z) := by
  obtain ⟨_, x, y, mid, ev, he, hx, hy⟩ := quarter_good h pos tops ds hi (hd 1) hv
  have act : (if b then y else x).Good h (ftsCtx pos tops ds) (.tip (mNonce 4)) 0 (8*ow+q) := by
    cases b <;> subst q
    · simpa using hx
    · exact hy
  have other : (if b then x else y).Good h (ftsCtx pos tops ds) (.tip (mNonce 4)) 0 (8*ow+(q ^^^ 1)) := by
    rw [S2795.Red.xor_one_eq]
    cases b <;> subst q
    · simpa using hy
    · simpa using hx
  have hq8 : q < 8 := by cases b <;> simp at hq <;> omega
  obtain ⟨e1,e2,e3,ea,_⟩ := eighth_good h pos tops ds hq8 (hd 2) act
  have eb := (eighth_good h pos tops ds (by rw [S2795.Red.xor_one_eq]; split <;> omega) (hd 2) other).2.2.2.2
  rw [ev]
  simp only [VT.path, VT.openings, e1, e3, List.nil_append]
  rw [ev] at he
  refine ⟨rfl, e2, _, _, rfl, eb.2, he, fun eds hed => ?_⟩
  · rw [ftsVerifyClimbM]
    simp only [evalWithAnswerFn_bind, if_neg (Nat.succ_ne_zero 1), hed]
    rw [show CodeW.capAt 16 ow 0 2 = cap 0 2 from rfl, finish_pair h pos ds hq x y ea eb, show q / 2 = i by cases b <;> simp at hq <;> omega, ftsNodeM,
      evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
    rfl


theorem half_path {ow i j q u : Nat} {v : VT} {b c : Bool} (hi : i < 2)
    (hj : j = 2*i+b.toNat) (hq : q = 2*j+c.toNat) (hd : ∀ d, ds.getD d 0 ≤ cap 0 d)
    (hv : v.Good h (ftsCtx pos tops ds) (HalfShape u) 2 (2*ow+i)) :
    (v.path [b,c]).1.length = 2 ∧ (v.path [b,c]).2 < mNonce 4 ∧
    ∃ s t z, v.openings [b,c] = [t,s] ∧ InChain s ∧ InChain t ∧ Ends h pos ow 0 i v z ∧
    ∀ eds : Nat → Node, eds 1 = s → eds 2 = t →
      evalWithAnswerFn h (ftsVerifyClimbM 16 pos 0 ow (v.path [b,c]).2 ds eds 3 q
        (eighthStart h pos tops ow q (v.path [b,c]).2)) =
      evalWithAnswerFn h (ftsVerifyClimbM 16 pos 0 ow (v.path [b,c]).2 ds eds 1 i z) := by
  obtain ⟨_, x, y, mid, ev, he, hx, hy⟩ := half_good h pos tops ds hi (hd 0) hv
  have act : (if b then y else x).Good h (ftsCtx pos tops ds) (QuarterShape u) 1 (4*ow+j) := by
    cases b <;> subst j
    · simpa using hx
    · exact hy
  have other : (if b then x else y).Good h (ftsCtx pos tops ds) (QuarterShape u) 1 (4*ow+(j ^^^ 1)) := by
    rw [S2795.Red.xor_one_eq]
    cases b <;> subst j
    · simpa using hy
    · simpa using hx
  have hj4 : j < 4 := by cases b <;> simp at hj <;> omega
  obtain ⟨hL, hn, t, z, hopen, ht, ea, evr⟩ := quarter_path h pos tops ds hj4 hq hd act
  have eb := (quarter_good h pos tops ds (by rw [S2795.Red.xor_one_eq]; split <;> omega) (hd 1) other).1
  rw [ev] at he ⊢
  simp only [VT.path, VT.openings, hL, hopen, List.length_append, List.length_singleton]
  refine ⟨trivial, hn, _, _, _, rfl, eb.2, ht, he, fun eds hed het => ?_⟩
  rw [evr eds het, ftsVerifyClimbM]
  simp only [evalWithAnswerFn_bind, if_neg (Nat.succ_ne_zero 0), hed]
  rw [show CodeW.capAt 16 ow 0 1 = cap 0 1 from rfl, finish_pair h pos ds hj x y ea eb, show j / 2 = i by cases b <;> simp at hj <;> omega, ftsNodeM,
    evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
  rfl

theorem owner_guards {ow q u : Nat} {v : VT}
    (hq : q < 8) (hd : ∀ d, ds.getD d 0 ≤ cap 0 d)
    (hv : v.Good h (ftsCtx pos tops ds) (ownerShape u) 3 ow) :
    let bs := route 3 q
    (v.path bs).1.length = 3 ∧ (v.path bs).2 < mNonce 4 ∧
    ∃ a b c, v.openings bs = [c,b,a] ∧ InChain a ∧ InChain b ∧ InChain c ∧
    ∀ eds : Nat → Node, eds 0 = a → eds 1 = b → eds 2 = c →
      let pair := evalWithAnswerFn h (ftsVerifyClimbM 16 pos 0 ow (v.path bs).2 ds eds 3 q
        (eighthStart h pos tops ow q (v.path bs).2))
      merkleNodeOf (h (wireRootN pos ow 0 pair.1 pair.2)) = v.val := by
  cases v with
  | low => exact hv.elim
  | up z x y mid =>
    obtain ⟨_,he,hx,hy⟩ := hv
    change (z,mid) = (merkleNodeOf (h (wireRootN pos ow 0 x.val y.val)), 0) at he
    let i := q / 4
    let j := q / 2
    let a := q.testBit 2
    let b := q.testBit 1
    let c := q.testBit 0
    have hi : i < 2 := by unfold i; omega
    have ha : i = 2*0 + a.toNat := by
      have hh := bit_div q 2
      rw [Nat.div_eq_of_lt (by exact hq : q < 2 ^ (2+1))] at hh
      exact hh
    have hb : j = 2*i + b.toNat := bit_div q 1
    have hc : q = 2*j + c.toNat := by
      have hh := bit_div q 0
      rw [pow_zero, Nat.div_one] at hh
      exact hh
    have act : (if a then y else x).Good h (ftsCtx pos tops ds) (HalfShape u) 2 (2*ow+i) := by
      rw [ha]
      cases a
      · exact hx
      · exact hy
    have other : (if a then x else y).Good h (ftsCtx pos tops ds) (HalfShape u) 2 (2*ow+(i ^^^ 1)) := by
      rw [ha]
      cases a
      · exact hy
      · exact hx
    obtain ⟨hlen,hn,s,t,z0,hopen,hs,ht,hz,hr⟩ := half_path h pos tops ds hi hb hc hd act
    have ho := (half_good h pos tops ds (by rw [S2795.Red.xor_one_eq]; split <;> omega) (hd 0) other).1
    rw [show route 3 q = [a,b,c] from rfl]
    dsimp only [VT.path, VT.openings]
    rw [List.length_append, hlen, hopen]
    refine ⟨rfl,hn,_,_,_,rfl,ho.2,hs,ht,fun eds e0 e1 e2 => ?_⟩
    have endEq (n : Nat) : evalWithAnswerFn h (ftsVerifyClimbM 16 pos 0 ow n ds eds 1 i z0) = (x.val, y.val) := by
      rw [ftsVerifyClimbM]
      simp only [evalWithAnswerFn_bind, if_true, evalWithAnswerFn_pure, e0]
      exact finish_pair h pos ds ha x y hz ho
    rw [hr eds e1 e2, endEq]
    exact (Prod.mk.inj he).1.symm

end OwnerPath

theorem sh_lt (p : HTPos) : p.sh < 3 := by
  have h1 := Bind2.shallow_lt 1 p.lf1.val
  have h3 := Bind2.shallow_lt 3 p.lf3.val
  unfold HTPos.sh; omega

/-- All of the transmitted few-time data is opened from one selected pair. -/
structure FMade (seed : BitVec 128) (gd : GoodDigest) (f : FtsOut) (q : VT × VT) : Prop where
  pair : PairGood h (ftsCtx gd.pos.nat (evalWithAnswerFn h (ftsRoundsM seed gd 15 [])).1
    (gd.ch.digits 0)) (ftsShape gd.pos.uLog) (gd.pos.uLog + 3) q
  opened : f = openFts gd q (evalWithAnswerFn h (ftsRoundsM seed gd 15 [])).2.1
    (evalWithAnswerFn h (ftsRoundsM seed gd 15 [])).2.2

theorem FMade.guard {h : Hash} {seed : BitVec 128} {gd : GoodDigest} {f : FtsOut} {q : VT × VT}
    (hm : FMade h seed gd f q) : f.guard = (evalWithAnswerFn h (ftsRoundsM seed gd 15 [])).2.1 := by
  rw [hm.opened, openFts]

theorem FMade.top {h : Hash} {seed : BitVec 128} {gd : GoodDigest} {f : FtsOut} {q : VT × VT}
    (hm : FMade h seed gd f q) : f.top = nodesOf q := by rw [hm.opened]; rfl

theorem openFts_fields (gd : GoodDigest) (q : VT × VT) (g : Node) (es : List Node) :
    let bs := route gd.pos.uLog (gd.owner 0) ++ route 3 (gd.ch.leaf 0 / 2)
    let o := openFts gd q g es
    o.path = (openPair q bs).1.drop 3 ∧ o.nonce = (openPair q bs).2 ∧
    o.edges = [(savedPair q bs).getD 2 0, (savedPair q bs).getD 1 0, (savedPair q bs).getD 0 0] ++ es := by
  unfold openFts
  dsimp only
  generalize route gd.pos.uLog (gd.owner 0) ++ route 3 (gd.ch.leaf 0 / 2) = bs
  cases bs <;> exact ⟨rfl,rfl,rfl⟩

attribute [local irreducible] evalWithAnswerFn ftsRoundsM ftsVerifyRoundsM eighthStart

set_option maxHeartbeats 600000 in
theorem fpath_spec {seed : BitVec 128} {gd : GoodDigest} {f : FtsOut} {q : VT × VT}
    (hm : FMade h seed gd f q) :
    f.path.length = gd.pos.uLog ∧ f.nonce < mNonce 4 ∧ (∀ x ∈ f.path, InMerkle x) ∧
    (∃ a b c, InChain a ∧ InChain b ∧ InChain c ∧ f.edges = [a,b,c] ++ (evalWithAnswerFn h (ftsRoundsM seed gd 15 [])).2.2) ∧
    ∀ sg : ParsedSig, sg.non 4 = f.nonce → sg.guard = f.guard →
      (∀ i < 46, sg.chainLike (1 + i) = f.edges.getD i 0) →
      (∀ j < gd.pos.uLog, ∀ cur, agree (ftsMod gd.pos.uLog j) cur (f.path.getD j 0) = true →
        sibAt gd.pos sg j cur = f.path.getD j 0) →
      evalWithAnswerFn h (ftsVerifyM gd sg) = f.top := by
  have ho : gd.owner 0 < 2 ^ gd.pos.uLog := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hl : gd.ch.leaf 0 < 16 := S2769.leaf_lt gd.ch 0
  have hu : 0 < gd.pos.uLog := by unfold HTPos.uLog; omega
  have hb := cut_fts gd.pos.sh (sh_lt _) (gd.owner 0) ho
  obtain ⟨w,S,hw,hp,hS,hIn,hup⟩ := owner_path h _ _ _ hu hm.pair hb ho
  obtain ⟨p1,p2,ys,p3⟩ := hp (route 3 (gd.ch.leaf 0 / 2))
  obtain ⟨hwlen,hn,a,b,c,hopen,ha,hb,hc,hend⟩ := owner_guards h _ _ _ (q := gd.ch.leaf 0 / 2)
    (by omega) (S2769.digit_le gd.ch (by decide)) hw
  have fields := openFts_fields gd q (evalWithAnswerFn h (ftsRoundsM seed gd 15 [])).2.1
    (evalWithAnswerFn h (ftsRoundsM seed gd 15 [])).2.2
  dsimp only at fields
  have drop3 (xs : List Node) (hx : xs.length = 3) : (xs ++ S).drop 3 = S := by rw [← hx, List.drop_left]
  rw [← hm.opened, p1, p2, p3, hopen, drop3 _ hwlen] at fields
  obtain ⟨fp,fn,fe⟩ := fields
  change f.edges = [a,b,c] ++ _ at fe
  refine ⟨by rw [fp,hS], by rw [fn]; exact hn, by rw [fp]; exact hIn, ⟨a,b,c,ha,hb,hc,fe⟩, ?_⟩
  intro sg hnonce hg he hs
  rw [fe] at he
  rw [fp] at hs
  have eq := verify_eighth h seed gd sg (hg.trans hm.guard) (fun i hi => by
    rw [he _ (by omega), List.getD_append_right _ _ _ _ (by simp), show 3 + i - [a,b,c].length = i by simp])
  rw [hnonce, fn] at eq
  have er := hend (fun d => sg.chainLike (1+d)) (he 0 (by decide)) (he 1 (by decide)) (he 2 (by decide))
  dsimp only at er eq
  unfold eighthStart at er
  rw [← eq] at er
  have hup' := hup (sibAt gd.pos sg) (fun j hj cur hag => by
    rw [getD_map_range _ _ hj] at hag
    rw [Nat.zero_add]; exact hs j hj cur hag)
  rw [ftsVerifyM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery,
    show ROUNDS = 15 from rfl, er, evalWithAnswerFn_bind, evalWithAnswerFn_pure, hm.top]
  exact hup'

end ShrincsGolfCandidate.S2769.Corr
end E1SkelCorrRange

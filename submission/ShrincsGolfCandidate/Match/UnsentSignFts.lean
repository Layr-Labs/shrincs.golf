import ShrincsGolfCandidate.Match.SkelCorrFts
import ShrincsGolfCandidate.Match.RedPlantMerge
import ShrincsGolfCandidate.Match.UnsentSignBase
import ShrincsGolfCandidate.Match.RedPkD

/-!
# The few-time rounds of the signer on a hash that agrees with the plant (`UnsentSignFts.lean`)

The proofs of `RedPkGFts.lean`, which needs package G.
-/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_pure asked_hQuery Within)
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Wire (wireBgsMerge)

/-- A shared child consumes exactly the ordered five raw calls. -/
theorem asked_group_shared (h : Hash) (g : MergeGroup) (tp : Node × Node) :
    asked h (ftsGroupM g.pos.val g.r.val g.t.val tp) =
      ([3, 4, 5, 6, 7] : List (Fin 8)).map fun j => siteQuery (g.site j) [tp.1, tp.2] := by
  rw [ftsGroupM, if_pos g.masked, asked_bind, asked_pure, List.append_nil]
  rfl

/-- The signer and a verifier reading one lane share a lazy oracle, including any earlier calls. -/
theorem lazy_group_lane (cache : HashSpec.QueryCache) (g : MergeGroup) (j : Fin 8) (tp : Node × Node) :
    let run : OracleComp HashSpec (Node × Node) := do
      let row ← ftsGroupM g.pos.val g.r.val g.t.val tp
      let x ← ftsVerifyMergeM g.pos.val g.r.val (smOwner g.t.val j.val) (g.t.val % 8) tp
      pure (row.getD j.val 0, x)
    Pr[fun v => v.1.1 = v.1.2 | (simulateQ HashSpec.randomOracle run).run cache] = 1 := by
  intro run
  refine (probEvent_eq_one_simulateQ_randomOracle_run_iff run cache
    (fun z => z.1 = z.2)).2 fun h _ => ?_
  simp only [run, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  have e := Corr.group_lane h (pos := g.pos.val) tp g.round g.r.isLt
    (lt_of_lt_of_le (g.owner_lt j) (nOwners_posU_le _ _)) g.leaf_lt
  rw [g.child_eq, show smLane (smOwner g.t.val j.val) = j.val from g.lane_site j] at e
  exact e

end ShrincsGolfCandidate.S2769.Red

namespace ShrincsGolfCandidate.S2769.Red.SignU

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2769.Red.PkACD (SiteAgrees)
open ShrincsGolfCandidate.S2795.Wire (wireBgsGuard wireBgsMerge wireBgsNode wireBgsPrf)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Red (eval_seqM_range getD_map_range digit_le choice_leaf_lt owner_lt_nOwners sib_lt halves_getD cap_pos roundL_pos cap_guard)

/-! ### Values by number -/

/-- Value after `st` steps of the edge chain on node `i` of depth `d + 1`. -/
def edgeVal (v : CircuitVals) (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (d : Fin (roundL r.val)) (i st : Nat) : Node :=
  if hi : i < 2 ^ (d.val + 1) ∧ st ≤ cap r.val d.val then labelNode v (edgeLabel pos r ow d ⟨i, hi.1⟩ st hi.2) else 0
/-- The two chain ends on top of an owner. -/
def topAt (v : CircuitVals) (pos : PosN) (r : Nat) (o : Nat) : Node × Node :=
  if h : ∃ hr : r < 15, o < nOwners (posU pos.val) r then (labelNode v (topEdge pos ⟨r, h.1⟩ ⟨o, h.2⟩ 0), labelNode v (topEdge pos ⟨r, h.1⟩ ⟨o, h.2⟩ 1)) else 0
/-- Edge value that a target with leaf `lf` and digits `ds` opens at level `d`. -/
def edgeAt (v : CircuitVals) (pos : PosN) (r : Nat) (o lf : Nat) (ds : List Nat) (d : Nat) : Node :=
  if h : ∃ hr : r < 15, o < nOwners (posU pos.val) r ∧ d < roundL r then
    edgeVal v pos ⟨r, h.1⟩ ⟨o, h.2.1⟩ ⟨d, h.2.2⟩ (lf / 2 ^ (roundL r - 1 - d) ^^^ 1) (cap r d - ds.getD d 0) else 0

theorem edgeLabel_pos (pos r ow d i) : ∀ st hst (h0 : 0 < st),
    edgeLabel pos r ow d i st hst = .inr (.bgsEdge pos r ow d i ⟨st - 1, by omega⟩)
  | _ + 1, _, _ => rfl

theorem edgeVal_end (v : CircuitVals) (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (d : Fin (roundL r.val)) (i : Fin (2 ^ (d.val + 1))) :
    edgeVal v pos r ow d i.val (cap r.val d.val) = labelNode v (edgeEnd pos r ow d i) := by
  unfold edgeVal; rw [dif_pos ⟨i.isLt, le_rfl⟩, edgeLabel_pos _ _ _ _ _ _ _ (cap_pos r.isLt d.isLt)]; rfl

/-- The guard chain starts at position `pos` are the ones that the scheme takes from the PRF. -/
def GuardStarts (h : Hash) (sk : BitVec 128) (v : CircuitVals) (pos : PosN) : Prop := ∀ o x, v.gs ⟨pos, o, x⟩ = (h (wireBgsPrf pos.val 14 o.val (x.val / 2) sk)).extractLsb' (128 * (x.val % 2)) 128

section
variable {h : Hash} {v : CircuitVals} (ha : SiteAgrees h v)
include ha

/-! ### Chains -/

theorem eval_edgeChain (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (d : Fin (roundL r.val)) (i : Nat) (hi : i < 2 ^ (d.val + 1)) :
    ∀ n st, st + n ≤ cap r.val d.val →
      evalWithAnswerFn h (ftsChainM pos.val r.val ow.val d.val i st n (edgeVal v pos r ow d i st)) = edgeVal v pos r ow d i (st + n)
  | 0, _, _ => rfl
  | n + 1, st, hn => by
    have e : h (wireBgsGuard pos.val r.val ow.val d.val i st (edgeVal v pos r ow d i st)) = v.av (.bgsEdge pos r ow d ⟨i, hi⟩ ⟨st, by omega⟩) := by
      unfold edgeVal; rw [dif_pos ⟨hi, by omega⟩]; exact ha (.bgsEdge pos r ow d ⟨i, hi⟩ ⟨st, by omega⟩)
    have e' : ftsRed r.val d.val st (v.av (.bgsEdge pos r ow d ⟨i, hi⟩ ⟨st, by omega⟩)) = edgeVal v pos r ow d i (st + 1) := by
      have hd := d.isLt
      have hn : ¬ (r.val = 14 ∧ d.val = 2 ∧ st = 0) := fun ⟨a, b, _⟩ => absurd (b ▸ a ▸ hd : 2 < roundL 14) (by decide)
      unfold edgeVal ftsRed; rw [dif_pos ⟨hi, by omega⟩, if_neg hn]; rfl
    rw [ftsChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, e, e', eval_edgeChain pos r ow d i hi n (st + 1) (by omega)]
    congr 1; omega

theorem eval_guardChain (pos : PosN) (ow x : Nat) (ho : ow < 512) (hx : x < 4) : ∀ n st, st + n ≤ 19 →
    evalWithAnswerFn h (ftsChainM pos.val 14 ow 2 x st n (guardVal v pos ow x st)) = guardVal v pos ow x (st + n)
  | 0, _, _ => rfl
  | n + 1, st, hn => by
    have e : h (wireBgsGuard pos.val 14 ow 2 x st (guardVal v pos ow x st)) = v.av (.bgsGuard pos ⟨ow, ho⟩ ⟨x, hx⟩ ⟨st, by omega⟩) := by
      unfold guardVal; rw [dif_pos ⟨ho, hx, by omega⟩]; exact ha (.bgsGuard pos ⟨ow, ho⟩ ⟨x, hx⟩ ⟨st, by omega⟩)
    have e' : ftsRed 14 2 st (v.av (.bgsGuard pos ⟨ow, ho⟩ ⟨x, hx⟩ ⟨st, by omega⟩)) = guardVal v pos ow x (st + 1) := by
      unfold guardVal ftsRed; rw [dif_pos ⟨ho, hx, by omega⟩]
      change _ = (if st = 0 then step1NodeOf else chainNodeOf) _
      by_cases h0 : st = 0
      · rw [if_pos ⟨rfl, rfl, h0⟩, if_pos h0]
      · rw [if_neg fun a => h0 a.2.2, if_neg h0]
    rw [ftsChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, e, e', eval_guardChain pos ow x ho hx n (st + 1) (by omega)]
    congr 1; omega

/-! ### One owner -/

/-- Values at the chain starts of level `d`: the leaves, or the nodes of depth `d + 1`. -/
def edgeRow (v : CircuitVals) (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (d : Fin (roundL r.val)) : List Node :=
  (List.range (2 ^ (d.val + 1))).map fun i => edgeVal v pos r ow d i 0

theorem eval_ftsNodeM (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (d : Fin (roundL r.val)) (p : Fin (2 ^ d.val)) (hr : d.val ≠ 0) :
    evalWithAnswerFn h (ftsNodeM pos.val r.val ow.val d.val p.val (edgeVal v pos r ow d (2 * p.val) (cap r.val d.val))
      (edgeVal v pos r ow d (2 * p.val + 1) (cap r.val d.val))) = labelNode v (.inr (.bgsNode pos r ow d p hr)) := by
  have hp := p.isLt
  have h2 : 2 ^ (d.val + 1) = 2 * 2 ^ d.val := pow_succ' _ _
  have e1 := edgeVal_end v pos r ow d ⟨2 * p.val, by omega⟩
  have e2 := edgeVal_end v pos r ow d ⟨2 * p.val + 1, by omega⟩
  dsimp only at e1 e2
  have e : h (wireBgsNode pos.val r.val ow.val d.val p.val (labelNode v (edgeEnd pos r ow d ⟨2 * p.val, by omega⟩))
      (labelNode v (edgeEnd pos r ow d ⟨2 * p.val + 1, by omega⟩))) = v.av (.bgsNode pos r ow d p hr) := ha (.bgsNode pos r ow d p hr)
  rw [e1, e2, ftsNodeM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, e, evalWithAnswerFn_pure]; rfl

omit ha in
theorem edgeVal_node (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (d : Nat) (hd : d + 1 < roundL r.val) (p : Fin (2 ^ (d + 1))) :
    edgeVal v pos r ow ⟨d, by omega⟩ p.val 0 = labelNode v (.inr (.bgsNode pos r ow ⟨d + 1, hd⟩ p (Nat.succ_ne_zero _))) := by
  unfold edgeVal
  rw [dif_pos ⟨p.isLt, Nat.zero_le _⟩]
  unfold edgeLabel; rw [dif_neg (by change ¬ d + 1 = roundL r.val; omega)]

omit ha in
theorem ftsClimbM_succ (pos r ow lf : Nat) (ds : List Nat) (d : Nat) (cur : List Node) : ftsClimbM pos r ow lf ds (d + 1) cur =
    (seqM (fun j => ftsChainSaveM pos r ow d j (ds.getD d 0) (cur.getD j 0)) (2 ^ (d + 1)) 0 >>= fun ch =>
      (if d = 0 then pure (ch.map Prod.fst)
        else seqM (fun p => ftsNodeM pos r ow d p ((ch.map Prod.fst).getD (2 * p) 0) ((ch.map Prod.fst).getD (2 * p + 1) 0)) (2 ^ d) 0) >>= fun nxt =>
      ftsClimbM pos r ow lf ds d nxt >>= fun t => pure (t.1, t.2 ++ [(ch.getD (lf / 2 ^ (roundL r - 1 - d) ^^^ 1) 0).2])) := by
  rw [ftsClimbM]; congr 1; funext ch; dsimp only; split_ifs <;> rfl

/-- All chains of level `d`: ends and opened values. -/
theorem eval_edgeRow (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (d : Fin (roundL r.val)) (e : Nat) (he : e ≤ cap r.val d.val) :
    evalWithAnswerFn h (seqM (fun j => ftsChainSaveM pos.val r.val ow.val d.val j e ((edgeRow v pos r ow d).getD j 0)) (2 ^ (d.val + 1)) 0) =
      (List.range (2 ^ (d.val + 1))).map fun j => (edgeVal v pos r ow d j (cap r.val d.val), edgeVal v pos r ow d j (cap r.val d.val - e)) := by
  rw [eval_seqM_range]
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.1 hj
  have e1 := eval_edgeChain ha pos r ow d j hj (cap r.val d.val - e) 0 (by omega)
  have e2 := eval_edgeChain ha pos r ow d j hj e (cap r.val d.val - e) (by omega)
  rw [Nat.zero_add] at e1
  rw [Nat.sub_add_cancel he] at e2
  unfold edgeRow
  rw [getD_map_range _ _ hj, ftsChainSaveM, evalWithAnswerFn_bind, e1, evalWithAnswerFn_bind, e2, evalWithAnswerFn_pure]

theorem eval_ftsClimbM (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (lf : Nat) (ds : List Nat) (hlf : lf < 2 ^ roundL r.val)
    (hds : ∀ d, ds.getD d 0 ≤ cap r.val d) : ∀ d (hd : d < roundL r.val),
      evalWithAnswerFn h (ftsClimbM pos.val r.val ow.val lf ds (d + 1) (edgeRow v pos r ow ⟨d, hd⟩)) =
        ([labelNode v (topEdge pos r ow 0), labelNode v (topEdge pos r ow 1)], (List.range (d + 1)).map (edgeAt v pos r.val ow.val lf ds)) := by
  intro d
  induction d with
  | zero =>
    intro hd
    have hch := eval_edgeRow ha pos r ow ⟨0, hd⟩ (ds.getD 0 0) (hds 0)
    dsimp only at hch
    have hs := sib_lt hd hlf
    have hout : edgeAt v pos r.val ow.val lf ds 0 =
        edgeVal v pos r ow ⟨0, hd⟩ (lf / 2 ^ (roundL r.val - 1 - 0) ^^^ 1) (cap r.val 0 - ds.getD 0 0) := by
      unfold edgeAt; rw [dif_pos ⟨r.isLt, ow.isLt, hd⟩]
    rw [ftsClimbM_succ, evalWithAnswerFn_bind, hch, evalWithAnswerFn_bind]
    have hends : ((List.range (2 ^ (0 + 1))).map fun j => (edgeVal v pos r ow ⟨0, hd⟩ j (cap r.val 0), edgeVal v pos r ow ⟨0, hd⟩ j (cap r.val 0 - ds.getD 0 0))).map Prod.fst =
        [labelNode v (topEdge pos r ow 0), labelNode v (topEdge pos r ow 1)] := by
      have e1 := edgeVal_end v pos r ow ⟨0, hd⟩ ⟨0, Nat.two_pos⟩
      have e2 := edgeVal_end v pos r ow ⟨0, hd⟩ ⟨1, Nat.one_lt_two⟩
      dsimp only at e1 e2
      change [edgeVal v pos r ow ⟨0, hd⟩ 0 (cap r.val 0), edgeVal v pos r ow ⟨0, hd⟩ 1 (cap r.val 0)] = _
      rw [e1, e2]; rfl
    rw [if_pos rfl, hends, evalWithAnswerFn_pure]
    refine Prod.ext rfl ?_
    change [(_ : Node)] = [_]
    rw [hout, getD_map_range _ _ hs]
  | succ d ih =>
    intro hd
    have hch := eval_edgeRow ha pos r ow ⟨d + 1, hd⟩ (ds.getD (d + 1) 0) (hds _)
    dsimp only at hch
    have hs := sib_lt hd hlf
    have hout : edgeAt v pos r.val ow.val lf ds (d + 1) =
        edgeVal v pos r ow ⟨d + 1, hd⟩ (lf / 2 ^ (roundL r.val - 1 - (d + 1)) ^^^ 1) (cap r.val (d + 1) - ds.getD (d + 1) 0) := by
      unfold edgeAt; rw [dif_pos ⟨r.isLt, ow.isLt, hd⟩]
    rw [ftsClimbM_succ, evalWithAnswerFn_bind, hch, evalWithAnswerFn_bind]
    simp only [List.map_map]
    have hn : evalWithAnswerFn h (seqM (fun p => ftsNodeM pos.val r.val ow.val (d + 1) p
        (((List.range (2 ^ (d + 1 + 1))).map (Prod.fst ∘ fun j => (edgeVal v pos r ow ⟨d + 1, hd⟩ j (cap r.val (d + 1)),
          edgeVal v pos r ow ⟨d + 1, hd⟩ j (cap r.val (d + 1) - ds.getD (d + 1) 0)))).getD (2 * p) 0)
        (((List.range (2 ^ (d + 1 + 1))).map (Prod.fst ∘ fun j => (edgeVal v pos r ow ⟨d + 1, hd⟩ j (cap r.val (d + 1)),
          edgeVal v pos r ow ⟨d + 1, hd⟩ j (cap r.val (d + 1) - ds.getD (d + 1) 0)))).getD (2 * p + 1) 0)) (2 ^ (d + 1)) 0) =
        edgeRow v pos r ow ⟨d, by omega⟩ := by
      rw [eval_seqM_range]
      refine List.map_congr_left fun p hp => ?_
      have hp := List.mem_range.1 hp
      have h2 : 2 ^ (d + 1 + 1) = 2 * 2 ^ (d + 1) := pow_succ' _ _
      rw [getD_map_range _ _ (by omega), getD_map_range _ _ (by omega)]
      exact (eval_ftsNodeM ha pos r ow ⟨d + 1, hd⟩ ⟨p, hp⟩ (Nat.succ_ne_zero _)).trans (edgeVal_node pos r ow d hd ⟨p, hp⟩).symm
    rw [if_neg (Nat.succ_ne_zero d), hn, evalWithAnswerFn_bind, ih (by omega), evalWithAnswerFn_pure]
    refine Prod.ext rfl ?_
    rw [List.range_succ (n := d + 1), List.map_append]
    change _ ++ [_] = _ ++ [_]
    rw [hout, getD_map_range _ _ hs]

/-! ### Leaves of an owner -/

theorem eval_ftsLeavesM (sk : BitVec 128) (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (tops : List (Node × Node)) (e : Nat)
    (hg : GuardStarts h sk v pos) (he : r.val = 14 → e ≤ 19)
    (ht : r.val < 14 → tops = (List.range (nOwners (posU pos.val) (r.val + 1))).map (topAt v pos (r.val + 1))) :
    evalWithAnswerFn h (ftsLeavesM sk pos.val r.val ow.val tops (evalWithAnswerFn h (ftsMergeRowM pos.val r.val tops)) e) = (List.range (2 ^ roundL r.val)).map fun x =>
      (edgeVal v pos r ow ⟨roundL r.val - 1, Nat.sub_lt (roundL_pos _) Nat.one_pos⟩ x 0, if r.val = 14 then guardVal v pos ow.val x (19 - e) else 0) := by
  have hL := roundL_pos r.val
  unfold ftsLeavesM
  by_cases h14 : r.val = 14
  · rw [if_pos h14]
    obtain rfl : r = 14 := Fin.ext h14
    have he := he rfl
    have ho : ow.val < 512 := ow.isLt
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_hQuery, eval_seqM_range]
    refine List.map_congr_left fun x hx => ?_
    have hx : x < 4 := by have := List.mem_range.1 hx; exact lt_of_lt_of_eq this (by decide)
    have e0 : seedNode ([(h (wireBgsPrf pos.val 14 ow.val 0 sk)).extractLsb' 0 128, (h (wireBgsPrf pos.val 14 ow.val 0 sk)).extractLsb' 128 128,
        (h (wireBgsPrf pos.val 14 ow.val 1 sk)).extractLsb' 0 128, (h (wireBgsPrf pos.val 14 ow.val 1 sk)).extractLsb' 128 128].getD x 0) =
        guardVal v pos ow.val x 0 := by
      unfold guardVal; rw [dif_pos ⟨ho, hx, Nat.zero_le _⟩]
      change _ = seedNode (v.gs ⟨pos, ⟨ow.val, ho⟩, ⟨x, hx⟩⟩)
      rw [hg]
      exact congrArg seedNode (halves_getD (fun i => h (wireBgsPrf pos.val 14 ow.val i sk)) hx)
    have c1 := eval_guardChain ha pos ow.val x ho hx (19 - e) 0 (by omega)
    have c2 := eval_guardChain ha pos ow.val x ho hx e (19 - e) (by omega)
    rw [Nat.zero_add] at c1
    rw [Nat.sub_add_cancel he] at c2
    have e3 : edgeVal v pos 14 ow ⟨1, by decide⟩ x 0 = guardVal v pos ow.val x 19 := by
      unfold edgeVal guardVal; rw [dif_pos ⟨hx, Nat.zero_le _⟩, dif_pos ⟨ho, hx, le_rfl⟩]
      unfold edgeLabel; rw [dif_pos (by decide), dif_pos h14]; rfl
    rw [e0, ftsChainSaveM, cap_guard, evalWithAnswerFn_bind, c1, evalWithAnswerFn_bind, c2, evalWithAnswerFn_pure]
    exact Prod.ext e3.symm rfl
  · have hr := r.isLt
    let u : Fin 14 := ⟨r.val, by omega⟩
    have pair : ∀ x : Fin (2 ^ roundL r.val),
        (parents (.bgsMerge pos u ow x)).map (labelNode v) =
          [(tops.getD (child r.val ow.val x.val) 0).1, (tops.getD (child r.val ow.val x.val) 0).2] := by
      intro x
      have hc := child_lt ow.isLt x.isLt
      rw [ht u.isLt, getD_map_range _ _ hc]
      unfold topAt
      rw [dif_pos ⟨by omega, hc⟩]
      rfl
    have leaf : ∀ x : Fin (2 ^ roundL r.val),
        edgeVal v pos r ow ⟨roundL r.val - 1, Nat.sub_lt hL Nat.one_pos⟩ x.val 0 =
          labelNode v (.inr (.bgsMerge pos u ow x)) := by
      intro x
      unfold edgeVal
      rw [dif_pos ⟨by change x.val < 2 ^ (roundL r.val - 1 + 1); rw [Nat.sub_add_cancel hL]; exact x.isLt, Nat.zero_le _⟩]
      unfold edgeLabel
      rw [dif_pos (Nat.sub_add_cancel hL), dif_neg h14]
    rw [if_neg h14]
    by_cases h2 : 2 ≤ r.val
    · rw [if_pos h2, evalWithAnswerFn_pure]
      refine List.map_congr_left fun x hx => ?_
      let i : Fin (2 ^ roundL r.val) := ⟨x, List.mem_range.mp hx⟩
      exact Prod.ext ((eval_merge_row h v ha pos u h2 ow i tops (pair i)).trans (leaf i).symm)
        (if_neg h14).symm
    · rw [if_neg h2, eval_seqM_range]
      refine List.map_congr_left fun x hx => ?_
      let i : Fin (2 ^ roundL r.val) := ⟨x, List.mem_range.mp hx⟩
      have hm : smMasked r.val (child r.val ow.val x) = false := by simp [smMasked, h2]
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
      exact Prod.ext ((unshared_value h v ha pos u ow i _ (pair i) hm).trans (leaf i).symm)
        (if_neg h14).symm

/-- One owner: its top, the opened guard value (last round) and the opened edges. -/
theorem eval_ftsOwnerM (sk : BitVec 128) (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (tops : List (Node × Node)) (lf : Nat) (ds : List Nat)
    (hg : GuardStarts h sk v pos) (hlf : lf < 2 ^ roundL r.val) (hds : ∀ d, ds.getD d 0 ≤ cap r.val d)
    (ht : r.val < 14 → tops = (List.range (nOwners (posU pos.val) (r.val + 1))).map (topAt v pos (r.val + 1))) :
    evalWithAnswerFn h (ftsOwnerM sk pos.val r.val tops (evalWithAnswerFn h (ftsMergeRowM pos.val r.val tops)) lf ds ow.val) =
      (topAt v pos r.val ow.val, if r.val = 14 then guardVal v pos ow.val lf (19 - ds.getD 2 0) else 0,
        (List.range (roundL r.val)).map (edgeAt v pos r.val ow.val lf ds)) := by
  have hL := roundL_pos r.val
  have he : r.val = 14 → ds.getD 2 0 ≤ 19 := fun h14 => by have := hds 2; rw [h14, cap_guard] at this; exact this
  have hc := eval_ftsClimbM ha pos r ow lf ds hlf hds (roundL r.val - 1) (by omega)
  have hrow : edgeRow v pos r ow ⟨roundL r.val - 1, by omega⟩ = ((List.range (2 ^ roundL r.val)).map fun x =>
      (edgeVal v pos r ow ⟨roundL r.val - 1, Nat.sub_lt (roundL_pos _) Nat.one_pos⟩ x 0,
        if r.val = 14 then guardVal v pos ow.val x (19 - ds.getD 2 0) else (0 : Node))).map Prod.fst := by
    unfold edgeRow; rw [List.map_map]; dsimp only; rw [Nat.sub_add_cancel hL]; rfl
  rw [Nat.sub_add_cancel hL, hrow] at hc
  rw [ftsOwnerM, evalWithAnswerFn_bind, eval_ftsLeavesM ha sk pos r ow tops _ hg he ht, evalWithAnswerFn_bind, hc, evalWithAnswerFn_pure]
  rw [getD_map_range _ _ hlf]
  unfold topAt; rw [dif_pos ⟨r.isLt, ow.isLt⟩]; rfl

/-! ### All rounds -/

theorem eval_ftsRoundsM (sk : BitVec 128) (gd : GoodDigest) (hg : GuardStarts h sk v (posFin gd.pos)) : ∀ n ≤ 15, ∀ tops : List (Node × Node),
    (n < 15 → tops = (List.range (nOwners gd.pos.U n)).map (topAt v (posFin gd.pos) n)) → 0 < n →
    evalWithAnswerFn h (ftsRoundsM sk gd n tops) = ((List.range gd.pos.U).map (topAt v (posFin gd.pos) 0),
      if n = 15 then guardVal v (posFin gd.pos) (gd.owner 14) (gd.ch.leaf 14) (19 - (gd.ch.digits 14).getD 2 0) else 0,
      (List.range n).flatMap fun r => (List.range (roundL r)).map (edgeAt v (posFin gd.pos) r (gd.owner r) (gd.ch.leaf r) (gd.ch.digits r))) := by
  have hU : posU (posFin gd.pos).val = gd.pos.U := posU_nat gd.pos
  intro n
  induction n with
  | zero => intro _ _ _ h0; exact absurd h0 (lt_irrefl 0)
  | succ r ih =>
    intro hn tops ht _
    have hr : r < 15 := hn
    have how : gd.owner r < nOwners gd.pos.U r := owner_lt_nOwners (Nat.two_pow_pos _) gd.ch r hr
    have hos : evalWithAnswerFn h (seqM (ftsOwnerM sk gd.pos.nat r tops (evalWithAnswerFn h (ftsMergeRowM gd.pos.nat r tops)) (gd.ch.leaf r) (gd.ch.digits r)) (nOwners gd.pos.U r) 0) =
        (List.range (nOwners gd.pos.U r)).map fun o => (topAt v (posFin gd.pos) r o,
          if r = 14 then guardVal v (posFin gd.pos) o (gd.ch.leaf r) (19 - (gd.ch.digits r).getD 2 0) else 0,
          (List.range (roundL r)).map (edgeAt v (posFin gd.pos) r o (gd.ch.leaf r) (gd.ch.digits r))) := by
      rw [eval_seqM_range]
      refine List.map_congr_left fun o ho => ?_
      have ho := List.mem_range.1 ho
      exact eval_ftsOwnerM ha sk (posFin gd.pos) ⟨r, hr⟩ ⟨o, by rw [hU]; exact ho⟩ tops _ _ hg (choice_leaf_lt gd.ch hr) (digit_le gd.ch hr)
        (fun h14 => by rw [hU]; exact ht (Nat.succ_lt_succ h14))
    have hfst : ((List.range (nOwners gd.pos.U r)).map fun o => (topAt v (posFin gd.pos) r o,
          if r = 14 then guardVal v (posFin gd.pos) o (gd.ch.leaf r) (19 - (gd.ch.digits r).getD 2 0) else (0 : Node),
          (List.range (roundL r)).map (edgeAt v (posFin gd.pos) r o (gd.ch.leaf r) (gd.ch.digits r)))).map Prod.fst =
        (List.range (nOwners gd.pos.U r)).map (topAt v (posFin gd.pos) r) := List.map_map
    rw [ftsRoundsM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, hos]
    dsimp only
    rw [getD_map_range _ _ how, hfst, evalWithAnswerFn_bind, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.eq_zero_or_pos r with rfl | h0
    · rfl
    · rw [ih (by omega) _ (fun _ => rfl) h0, evalWithAnswerFn_pure]
      dsimp only
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      by_cases h14 : r = 14
      · subst h14; rfl
      · dsimp only; rw [if_neg h14, if_neg (by omega), if_neg (by omega)]

end

end ShrincsGolfCandidate.S2769.Red.SignU

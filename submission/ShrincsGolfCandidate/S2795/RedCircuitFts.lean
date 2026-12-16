-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.RedCircuitEval
import ShrincsGolfCandidate.Match.CodeWBase

/-!
# The circuit is the scheme: few-time layer (`RedCircuitFts.lean`)

`eval_ftsSignM`: under a hash that agrees with the circuit values `v`, `ftsSignM` returns the circuit's top pair, guard value, edges and
siblings of the target's path.

The last part states the bounds on digits, leaves and owners for the weighted code of 2,760 (`CodeW.Choice`). Its namespace is `S2769`, so that
in every `S2769.*` file these names come before `open ShrincsGolfCandidate.S2795.Red (digit_le ...)`.
So inside `namespace ShrincsGolfCandidate.S2769` (or below it) the bare names (`digit_le`, `leaf_lt`, `owner_lt_nOwners`, `cap_pos`, ...)
are the `CodeW` ones of this file; elsewhere they are those of `S2795.Red`.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-! ### Digits and owners of a choice -/

theorem digit_le (c : Choice) {r : Nat} (hr : r < 15) (d : Nat) : (c.digits r).getD d 0 ≤ cap r d := by
  have hk : (c.wd ⟨r, hr⟩).val < (words r).length := by rw [words_length r hr]; exact (c.wd ⟨r, hr⟩).isLt
  have e : c.digits r = (words r)[(c.wd ⟨r, hr⟩).val] := by
    unfold Choice.digits; rw [dif_pos hr]; unfold digitsOf; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  by_cases hd : d < (c.digits r).length
  · rw [e] at hd ⊢; exact (words_spec r hr _ (List.getElem_mem hk)).2.2 d hd
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.zero_le _

theorem choice_leaf_lt (c : Choice) {r : Nat} (hr : r < 15) : c.leaf r < 2 ^ roundL r := by
  unfold Choice.leaf; rw [dif_pos hr]; exact (c.lf ⟨r, hr⟩).isLt

theorem owner_lt_nOwners {U : Nat} (hU : 0 < U) (c : Choice) : ∀ r < 15, owner U c r < nOwners U r
  | 0, _ => Nat.mod_lt _ hU
  | r + 1, hr => by
    have h := child_lt (owner_lt_nOwners hU c r (by omega)) (c.lf ⟨r, by omega⟩).isLt
    rw [owner, dif_pos (by omega : r < 15)]; exact h

/-! ### Values by number -/

/-- Value after `st` steps of the edge chain on node `i` of depth `d + 1`. -/
def edgeVal (v : CircuitVals) (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (d : Fin (roundL r.val)) (i st : Nat) : Node :=
  if hi : i < 2 ^ (d.val + 1) ∧ st ≤ cap r.val d.val then labelNode v (edgeLabel pos r ow d ⟨i, hi.1⟩ st hi.2) else 0
/-- Value after `st` steps of the guard chain of leaf `x`. -/
def guardVal (v : CircuitVals) (pos : PosN) (ow x st : Nat) : Node :=
  if hi : ow < 512 ∧ x < 4 ∧ st ≤ 19 then labelNode v (guardLabel pos ⟨ow, hi.1⟩ ⟨x, hi.2.1⟩ st hi.2.2) else 0
/-- Node `i` at height `k` of the tree over the round-0 owners. -/
def ownerVal (v : CircuitVals) (pos : PosN) (k i : Nat) : Node :=
  if hi : k ≤ posULog pos.val - 1 ∧ i < 2 ^ (posULog pos.val - k) then labelNode v (.inr (ownerNode pos k i hi.1 hi.2)) else 0

/-- Top of an owner: root (round 0) or the two chain ends. -/
def ownerTops (v : CircuitVals) (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) : List Node :=
  if r.val = 0 then [ownerVal v pos 0 ow.val] else (topEdges pos r ow).map (labelNode v)
def ownerTop (v : CircuitVals) (pos : PosN) (r : Nat) (o : Nat) : Node × Node :=
  if h : ∃ hr : r < 15, o < nOwners (posU pos.val) r then
    ((ownerTops v pos ⟨r, h.1⟩ ⟨o, h.2⟩).getD 0 0, (ownerTops v pos ⟨r, h.1⟩ ⟨o, h.2⟩).getD 1 0) else 0
/-- Edge value that a target with leaf `lf` and digits `ds` opens at level `d`. -/
def edgeOut (v : CircuitVals) (pos : PosN) (r : Nat) (o lf : Nat) (ds : List Nat) (d : Nat) : Node :=
  if h : ∃ hr : r < 15, o < nOwners (posU pos.val) r ∧ d < roundL r then
    edgeVal v pos ⟨r, h.1⟩ ⟨o, h.2.1⟩ ⟨d, h.2.2⟩ (lf / 2 ^ (roundL r - 1 - d) ^^^ 1) (cap r d - ds.getD d 0) else 0

theorem edgeLabel_pos (pos r ow d i) : ∀ st hst (h0 : 0 < st),
    edgeLabel pos r ow d i st hst = .inr (.bgsEdge pos r ow d i ⟨st - 1, by omega⟩)
  | _ + 1, _, _ => rfl

theorem edgeVal_end (v : CircuitVals) (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (d : Fin (roundL r.val)) (i : Fin (2 ^ (d.val + 1))) :
    edgeVal v pos r ow d i.val (cap r.val d.val) = labelNode v (edgeEnd pos r ow d i) := by
  unfold edgeVal; rw [dif_pos ⟨i.isLt, le_rfl⟩, edgeLabel_pos _ _ _ _ _ _ _ (cap_pos r.isLt d.isLt)]; rfl

/-- The guard chain starts at position `pos` are the ones that the scheme takes from the PRF. -/
def GuardStarts (h : Hash) (sk : BitVec 128) (v : CircuitVals) (pos : PosN) : Prop := ∀ o x, v.gs ⟨pos, o, x⟩ = prfGuards h sk ⟨pos, o, x⟩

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
      unfold edgeVal; rw [dif_pos ⟨hi, by omega⟩]; exact ha.single (s := .bgsEdge pos r ow d ⟨i, hi⟩ ⟨st, by omega⟩) rfl
    have e' : ftsRed r.val d.val st (v.av (.bgsEdge pos r ow d ⟨i, hi⟩ ⟨st, by omega⟩)) = edgeVal v pos r ow d i (st + 1) := by
      rw [← siteRed_edge pos r ow d ⟨i, hi⟩ ⟨st, by omega⟩]
      unfold edgeVal; rw [dif_pos ⟨hi, by omega⟩]; rfl
    rw [ftsChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, e, e', eval_edgeChain pos r ow d i hi n (st + 1) (by omega)]
    congr 1; omega

theorem eval_guardChain (pos : PosN) (ow x : Nat) (ho : ow < 512) (hx : x < 4) : ∀ n st, st + n ≤ 19 →
    evalWithAnswerFn h (ftsChainM pos.val 14 ow 2 x st n (guardVal v pos ow x st)) = guardVal v pos ow x (st + n)
  | 0, _, _ => rfl
  | n + 1, st, hn => by
    have e : h (wireBgsGuard pos.val 14 ow 2 x st (guardVal v pos ow x st)) = v.av (.bgsGuard pos ⟨ow, ho⟩ ⟨x, hx⟩ ⟨st, by omega⟩) := by
      unfold guardVal; rw [dif_pos ⟨ho, hx, by omega⟩]; exact ha.single (s := .bgsGuard pos ⟨ow, ho⟩ ⟨x, hx⟩ ⟨st, by omega⟩) rfl
    have e' : ftsRed 14 2 st (v.av (.bgsGuard pos ⟨ow, ho⟩ ⟨x, hx⟩ ⟨st, by omega⟩)) = guardVal v pos ow x (st + 1) := by
      rw [← siteRed_guard pos ⟨ow, ho⟩ ⟨x, hx⟩ ⟨st, by omega⟩]
      unfold guardVal; rw [dif_pos ⟨ho, hx, by omega⟩]; rfl
    rw [ftsChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, e, e', eval_guardChain pos ow x ho hx n (st + 1) (by omega)]
    congr 1; omega

/-! ### One owner -/

/-- Values at the chain starts of level `d`: the leaves, or the nodes of depth `d + 1`. -/
def edgeRow (v : CircuitVals) (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (d : Fin (roundL r.val)) : List Node :=
  (List.range (2 ^ (d.val + 1))).map fun i => edgeVal v pos r ow d i 0

theorem eval_ftsNodeM (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (d : Fin (roundL r.val)) (p : Fin (2 ^ d.val)) (hr : r.val = 0 ∨ d.val ≠ 0) :
    evalWithAnswerFn h (ftsNodeM pos.val r.val ow.val d.val p.val (edgeVal v pos r ow d (2 * p.val) (cap r.val d.val))
      (edgeVal v pos r ow d (2 * p.val + 1) (cap r.val d.val))) = labelNode v (.inr (.bgsNode pos r ow d p hr)) := by
  have hp := p.isLt
  have h2 : 2 ^ (d.val + 1) = 2 * 2 ^ d.val := pow_succ' _ _
  have e1 := edgeVal_end v pos r ow d ⟨2 * p.val, by omega⟩
  have e2 := edgeVal_end v pos r ow d ⟨2 * p.val + 1, by omega⟩
  dsimp only at e1 e2
  have e : h (wireBgsNode pos.val r.val ow.val d.val p.val (labelNode v (edgeEnd pos r ow d ⟨2 * p.val, by omega⟩))
      (labelNode v (edgeEnd pos r ow d ⟨2 * p.val + 1, by omega⟩))) = v.av (.bgsNode pos r ow d p hr) := ha.single (s := .bgsNode pos r ow d p hr) rfl
  rw [e1, e2, ftsNodeM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, e, evalWithAnswerFn_pure, labelNode_site]
  change _ = (if r.val = 0 ∧ d.val = 0 then merkleNodeOf 0 else chainNodeOf) _
  split_ifs <;> rfl

omit ha in
theorem edgeVal_node (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (d : Nat) (hd : d + 1 < roundL r.val) (p : Fin (2 ^ (d + 1))) :
    edgeVal v pos r ow ⟨d, by omega⟩ p.val 0 = labelNode v (.inr (.bgsNode pos r ow ⟨d + 1, hd⟩ p (.inr (Nat.succ_ne_zero _)))) := by
  unfold edgeVal
  rw [dif_pos ⟨p.isLt, Nat.zero_le _⟩]
  unfold edgeLabel; rw [dif_neg (by change ¬ d + 1 = roundL r.val; omega)]

omit ha in
theorem sib_lt {L d lf : Nat} (hd : d < L) (hlf : lf < 2 ^ L) : lf / 2 ^ (L - 1 - d) ^^^ 1 < 2 ^ (d + 1) := by
  have h1 : lf / 2 ^ (L - 1 - d) < 2 ^ (d + 1) := by
    apply Nat.div_lt_of_lt_mul; rw [← pow_add]; rwa [show L - 1 - d + (d + 1) = L by omega]
  rw [pow_succ'] at h1 ⊢; exact xor_one_lt h1

omit ha in
theorem ftsClimbM_succ (pos r ow lf : Nat) (ds : List Nat) (d : Nat) (cur : List Node) : ftsClimbM pos r ow lf ds (d + 1) cur =
    (seqM (fun j => ftsChainSaveM pos r ow d j (ds.getD d 0) (cur.getD j 0)) (2 ^ (d + 1)) 0 >>= fun ch =>
      (if r ≠ 0 ∧ d = 0 then pure (ch.map Prod.fst)
        else seqM (fun p => ftsNodeM pos r ow d p ((ch.map Prod.fst).getD (2 * p) 0) ((ch.map Prod.fst).getD (2 * p + 1) 0)) (2 ^ d) 0) >>= fun nxt =>
      ftsClimbM pos r ow lf ds d nxt >>= fun t => pure (t.1, t.2 ++ [(ch.getD (lf / 2 ^ (roundL r - 1 - d) ^^^ 1) 0).2])) := by
  rw [ftsClimbM]; congr 1; funext ch; dsimp only; split_ifs <;> rfl

omit ha in
theorem halves_getD (f : Nat → BitVec 256) {x : Nat} (hx : x < 4) : [(f 0).extractLsb' 0 128, (f 0).extractLsb' 128 128, (f 1).extractLsb' 0 128,
    (f 1).extractLsb' 128 128].getD x 0 = (f (x / 2)).extractLsb' (128 * (x % 2)) 128 := by
  generalize ha : f 0 = a at *
  rcases x with _ | _ | _ | _ | x
  · rw [← ha]; rfl
  · rw [← ha]; rfl
  · rfl
  · rfl
  · omega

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
        (ownerTops v pos r ow, (List.range (d + 1)).map (edgeOut v pos r.val ow.val lf ds)) := by
  intro d
  induction d with
  | zero =>
    intro hd
    have hch := eval_edgeRow ha pos r ow ⟨0, hd⟩ (ds.getD 0 0) (hds 0)
    dsimp only at hch
    have hs := sib_lt hd hlf
    have hout : edgeOut v pos r.val ow.val lf ds 0 =
        edgeVal v pos r ow ⟨0, hd⟩ (lf / 2 ^ (roundL r.val - 1 - 0) ^^^ 1) (cap r.val 0 - ds.getD 0 0) := by
      unfold edgeOut; rw [dif_pos ⟨r.isLt, ow.isLt, hd⟩]
    rw [ftsClimbM_succ, evalWithAnswerFn_bind, hch, evalWithAnswerFn_bind]
    have hends : ((List.range (2 ^ (0 + 1))).map fun j => (edgeVal v pos r ow ⟨0, hd⟩ j (cap r.val 0), edgeVal v pos r ow ⟨0, hd⟩ j (cap r.val 0 - ds.getD 0 0))).map Prod.fst =
        (topEdges pos r ow).map (labelNode v) := by
      have e1 := edgeVal_end v pos r ow ⟨0, hd⟩ ⟨0, Nat.two_pos⟩
      have e2 := edgeVal_end v pos r ow ⟨0, hd⟩ ⟨1, Nat.one_lt_two⟩
      dsimp only at e1 e2
      change [edgeVal v pos r ow ⟨0, hd⟩ 0 (cap r.val 0), edgeVal v pos r ow ⟨0, hd⟩ 1 (cap r.val 0)] = _
      rw [e1, e2]; rfl
    have hn : evalWithAnswerFn h (if r.val ≠ 0 ∧ (0 : Nat) = 0 then pure ((topEdges pos r ow).map (labelNode v))
        else seqM (fun p => ftsNodeM pos.val r.val ow.val 0 p (((topEdges pos r ow).map (labelNode v)).getD (2 * p) 0)
          (((topEdges pos r ow).map (labelNode v)).getD (2 * p + 1) 0)) (2 ^ 0) 0) = ownerTops v pos r ow := by
      unfold ownerTops
      by_cases h0 : r.val = 0
      · rw [if_neg (by omega), if_pos h0, eval_seqM_range]
        obtain rfl : r = 0 := Fin.ext h0
        have e := eval_ftsNodeM ha pos 0 ow ⟨0, hd⟩ ⟨0, Nat.one_pos⟩ (.inl rfl)
        have e1 := edgeVal_end v pos 0 ow ⟨0, hd⟩ ⟨0, Nat.two_pos⟩
        have e2 := edgeVal_end v pos 0 ow ⟨0, hd⟩ ⟨1, Nat.one_lt_two⟩
        dsimp only at e e1 e2
        simp only [Nat.mul_zero, Nat.zero_add] at e
        rw [e1, e2] at e
        have hov : ownerVal v pos 0 ow.val = labelNode v (.inr (ownerRoot pos ow)) := by
          unfold ownerVal; rw [dif_pos ⟨Nat.zero_le _, ow.isLt⟩]; rfl
        rw [hov]; exact congrArg (fun x => [x]) e
      · rw [if_pos ⟨h0, rfl⟩, if_neg h0]; rfl
    rw [← hends] at hn
    rw [hn]
    refine Prod.ext rfl ?_
    change [(_ : Node)] = [_]
    rw [hout, getD_map_range _ _ hs]
  | succ d ih =>
    intro hd
    have hch := eval_edgeRow ha pos r ow ⟨d + 1, hd⟩ (ds.getD (d + 1) 0) (hds _)
    dsimp only at hch
    have hs := sib_lt hd hlf
    have hout : edgeOut v pos r.val ow.val lf ds (d + 1) =
        edgeVal v pos r ow ⟨d + 1, hd⟩ (lf / 2 ^ (roundL r.val - 1 - (d + 1)) ^^^ 1) (cap r.val (d + 1) - ds.getD (d + 1) 0) := by
      unfold edgeOut; rw [dif_pos ⟨r.isLt, ow.isLt, hd⟩]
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
      exact (eval_ftsNodeM ha pos r ow ⟨d + 1, hd⟩ ⟨p, hp⟩ (.inr (Nat.succ_ne_zero _))).trans (edgeVal_node pos r ow d hd ⟨p, hp⟩).symm
    rw [if_neg (by omega), hn, evalWithAnswerFn_bind, ih (by omega), evalWithAnswerFn_pure]
    refine Prod.ext rfl ?_
    rw [List.range_succ (n := d + 1), List.map_append]
    change _ ++ [_] = _ ++ [_]
    rw [hout, getD_map_range _ _ hs]

/-! ### Leaves of an owner -/

omit ha in
theorem ownerTop_eq (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (h0 : r.val ≠ 0) :
    ownerTop v pos r.val ow.val = (labelNode v (edgeEnd pos r ow ⟨0, roundL_pos _⟩ ⟨0, Nat.two_pos⟩), labelNode v (edgeEnd pos r ow ⟨0, roundL_pos _⟩ ⟨1, Nat.one_lt_two⟩)) := by
  unfold ownerTop; rw [dif_pos ⟨r.isLt, ow.isLt⟩]; unfold ownerTops; rw [if_neg h0]; rfl

omit ha in
theorem ownerTop_zero (pos : PosN) {o : Nat} (ho : o < posU pos.val) : (ownerTop v pos 0 o).1 = ownerVal v pos 0 o := by
  unfold ownerTop; rw [dif_pos ⟨by decide, ho⟩]; unfold ownerTops; rw [if_pos rfl]; rfl

theorem eval_ftsLeavesM (sk : BitVec 128) (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (tops : List (Node × Node)) (e : Nat)
    (hg : GuardStarts h sk v pos) (he : r.val = 14 → e ≤ 19)
    (ht : r.val < 14 → tops = (List.range (nOwners (posU pos.val) (r.val + 1))).map (ownerTop v pos (r.val + 1))) :
    evalWithAnswerFn h (ftsLeavesM sk pos.val r.val ow.val tops e) = (List.range (2 ^ roundL r.val)).map fun x =>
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
    rw [if_neg h14, eval_seqM_range]
    refine List.map_congr_left fun x hx => ?_
    have hx := List.mem_range.1 hx
    have hc := child_lt ow.isLt hx
    have e1 : h (wireBgsMerge pos.val r.val ow.val x (ownerTop v pos (r.val + 1) (child r.val ow.val x)).1 (ownerTop v pos (r.val + 1) (child r.val ow.val x)).2) =
        v.av (.bgsMerge pos ⟨r.val, by omega⟩ ow ⟨x, hx⟩) := by
      have et := ownerTop_eq (v := v) pos ⟨r.val + 1, by omega⟩ ⟨child r.val ow.val x, hc⟩ (Nat.succ_ne_zero _)
      dsimp only at et
      rw [et]; exact ha.single (s := .bgsMerge pos ⟨r.val, by omega⟩ ow ⟨x, hx⟩) rfl
    have e2 : edgeVal v pos r ow ⟨roundL r.val - 1, Nat.sub_lt hL Nat.one_pos⟩ x 0 = chainNodeOf (v.av (.bgsMerge pos ⟨r.val, by omega⟩ ow ⟨x, hx⟩)) := by
      unfold edgeVal; rw [dif_pos ⟨by change x < 2 ^ (roundL r.val - 1 + 1); rwa [Nat.sub_add_cancel hL], Nat.zero_le _⟩]
      unfold edgeLabel; rw [dif_pos (Nat.sub_add_cancel hL), dif_neg h14]; rfl
    dsimp only
    rw [ht (by omega), getD_map_range _ _ hc, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, e1, evalWithAnswerFn_pure, e2, if_neg h14]

/-- One owner: its top, the opened guard value (last round) and the opened edges. -/
theorem eval_ftsOwnerM (sk : BitVec 128) (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (tops : List (Node × Node)) (lf : Nat) (ds : List Nat)
    (hg : GuardStarts h sk v pos) (hlf : lf < 2 ^ roundL r.val) (hds : ∀ d, ds.getD d 0 ≤ cap r.val d)
    (ht : r.val < 14 → tops = (List.range (nOwners (posU pos.val) (r.val + 1))).map (ownerTop v pos (r.val + 1))) :
    evalWithAnswerFn h (ftsOwnerM sk pos.val r.val tops lf ds ow.val) =
      (ownerTop v pos r.val ow.val, if r.val = 14 then guardVal v pos ow.val lf (19 - ds.getD 2 0) else 0,
        (List.range (roundL r.val)).map (edgeOut v pos r.val ow.val lf ds)) := by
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
  have e : ownerTop v pos r.val ow.val = ((ownerTops v pos r ow).getD 0 0, (ownerTops v pos r ow).getD 1 0) := by
    unfold ownerTop; rw [dif_pos ⟨r.isLt, ow.isLt⟩]
  rw [e]

/-! ### All rounds -/

theorem eval_ftsRoundsM (sk : BitVec 128) (gd : GoodDigest) (hg : GuardStarts h sk v (posFin gd.pos)) : ∀ n ≤ 15, ∀ tops : List (Node × Node),
    (n < 15 → tops = (List.range (nOwners gd.pos.U n)).map (ownerTop v (posFin gd.pos) n)) → 0 < n →
    evalWithAnswerFn h (ftsRoundsM sk gd n tops) = ((List.range gd.pos.U).map (ownerTop v (posFin gd.pos) 0),
      if n = 15 then guardVal v (posFin gd.pos) (gd.owner 14) (gd.ch.leaf 14) (19 - (gd.ch.digits 14).getD 2 0) else 0,
      (List.range n).flatMap fun r => (List.range (roundL r)).map (edgeOut v (posFin gd.pos) r (gd.owner r) (gd.ch.leaf r) (gd.ch.digits r))) := by
  have hU : posU (posFin gd.pos).val = gd.pos.U := posU_nat gd.pos
  intro n
  induction n with
  | zero => intro _ _ _ h0; exact absurd h0 (lt_irrefl 0)
  | succ r ih =>
    intro hn tops ht _
    have hr : r < 15 := hn
    have how : gd.owner r < nOwners gd.pos.U r := owner_lt_nOwners (Nat.two_pow_pos _) gd.ch r hr
    have hos : evalWithAnswerFn h (seqM (ftsOwnerM sk gd.pos.nat r tops (gd.ch.leaf r) (gd.ch.digits r)) (nOwners gd.pos.U r) 0) =
        (List.range (nOwners gd.pos.U r)).map fun o => (ownerTop v (posFin gd.pos) r o,
          if r = 14 then guardVal v (posFin gd.pos) o (gd.ch.leaf r) (19 - (gd.ch.digits r).getD 2 0) else 0,
          (List.range (roundL r)).map (edgeOut v (posFin gd.pos) r o (gd.ch.leaf r) (gd.ch.digits r))) := by
      rw [eval_seqM_range]
      refine List.map_congr_left fun o ho => ?_
      have ho := List.mem_range.1 ho
      exact eval_ftsOwnerM ha sk (posFin gd.pos) ⟨r, hr⟩ ⟨o, by rw [hU]; exact ho⟩ tops _ _ hg (choice_leaf_lt gd.ch hr) (digit_le gd.ch hr)
        (fun h14 => by rw [hU]; exact ht (Nat.succ_lt_succ h14))
    have hfst : ((List.range (nOwners gd.pos.U r)).map fun o => (ownerTop v (posFin gd.pos) r o,
          if r = 14 then guardVal v (posFin gd.pos) o (gd.ch.leaf r) (19 - (gd.ch.digits r).getD 2 0) else (0 : Node),
          (List.range (roundL r)).map (edgeOut v (posFin gd.pos) r o (gd.ch.leaf r) (gd.ch.digits r)))).map Prod.fst =
        (List.range (nOwners gd.pos.U r)).map (ownerTop v (posFin gd.pos) r) := List.map_map
    rw [ftsRoundsM, evalWithAnswerFn_bind, hos]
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

/-! ### Tree over the round-0 owners -/

def ownerRow (v : CircuitVals) (pos : PosN) (k : Nat) : List Node := (List.range (2 ^ (posULog pos.val - k))).map (ownerVal v pos k)

theorem eval_ftsTreeM (pos : PosN) : ∀ n k idx, k + n ≤ posULog pos.val - 1 → idx < 2 ^ (posULog pos.val - k) →
    evalWithAnswerFn h (ftsTreeM pos.val n k idx (ownerRow v pos k)) =
      (ownerRow v pos (k + n), (List.range (n + 1)).map fun j => ownerVal v pos (k + j) (idx / 2 ^ j ^^^ 1)) := by
  have hsib : ∀ k idx, k < posULog pos.val → idx < 2 ^ (posULog pos.val - k) → (ownerRow v pos k).getD (idx ^^^ 1) 0 = ownerVal v pos k (idx ^^^ 1) := by
    intro k idx hk hi
    have h2 : 2 ^ (posULog pos.val - k) = 2 * 2 ^ (posULog pos.val - (k + 1)) := by rw [← pow_succ']; congr 1; omega
    unfold ownerRow; rw [getD_map_range _ _ (by rw [h2] at hi ⊢; exact xor_one_lt hi)]
  have h4 := posULog_ge pos.val
  intro n
  induction n with
  | zero => intro k idx hk hi; rw [ftsTreeM, evalWithAnswerFn_pure, hsib k idx (by omega) hi]; simp
  | succ n ih =>
    intro k idx hk hi
    have h2 : 2 ^ (posULog pos.val - k) = 2 * 2 ^ (posULog pos.val - (k + 1)) := by rw [← pow_succ']; congr 1; omega
    have hlen : (ownerRow v pos k).length / 2 = 2 ^ (posULog pos.val - (k + 1)) := by
      unfold ownerRow; rw [List.length_map, List.length_range, h2]; omega
    have hn : evalWithAnswerFn h (seqM (fun p => ftsMerkleM pos.val k p ((ownerRow v pos k).getD (2 * p) 0) ((ownerRow v pos k).getD (2 * p + 1) 0))
        ((ownerRow v pos k).length / 2) 0) = ownerRow v pos (k + 1) := by
      rw [hlen, eval_seqM_range]
      refine List.map_congr_left fun p hp => ?_
      have hp := List.mem_range.1 hp
      have hp' : p < 2 ^ (posULog pos.val - 1 - k) := lt_of_lt_of_eq hp (by congr 1; omega)
      have e : h (wireBgsMerkle pos.val k p (ownerVal v pos k (2 * p)) (ownerVal v pos k (2 * p + 1))) = v.av (.bgsMerkle pos ⟨k, by omega⟩ ⟨p, hp'⟩) := by
        unfold ownerVal; rw [dif_pos ⟨by omega, by omega⟩, dif_pos ⟨by omega, by omega⟩]
        exact ha.single (s := .bgsMerkle pos ⟨k, by omega⟩ ⟨p, hp'⟩) rfl
      unfold ownerRow
      rw [getD_map_range _ _ (by omega), getD_map_range _ _ (by omega), ftsMerkleM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, e]
      unfold ownerVal; rw [dif_pos ⟨by omega, hp⟩]; rfl
    rw [ftsTreeM, evalWithAnswerFn_bind, hn, evalWithAnswerFn_bind, ih (k + 1) (idx / 2) (by omega) (by omega), evalWithAnswerFn_pure]
    rw [hsib k idx (by omega) hi, List.range_succ_eq_map (n := n + 1), List.map_cons, List.map_map]
    refine Prod.ext (by dsimp only; congr 1; omega) ?_
    dsimp only
    congr 1
    · simp
    · refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp, Nat.div_div_eq_div_mul, pow_succ']
      congr 1; omega

omit ha in
theorem ownerRow_zero (pos : PosN) : ((List.range (posU pos.val)).map (ownerTop v pos 0)).map Prod.fst = ownerRow v pos 0 := by
  unfold ownerRow
  rw [List.map_map, Nat.sub_zero]
  exact List.map_congr_left fun o ho => ownerTop_zero pos (List.mem_range.1 ho)

/-- Tree part of the few-time signer. -/
theorem eval_ftsTree_top (pos : PosN) (o : Nat) (ho : o < posU pos.val) :
    evalWithAnswerFn h (ftsTreeM pos.val (posULog pos.val - 1) 0 o (ownerRow v pos 0) >>= fun t => pure ((t.1.getD 0 0, t.1.getD 1 0), t.2)) =
      ((ownerVal v pos (posULog pos.val - 1) 0, ownerVal v pos (posULog pos.val - 1) 1),
        (List.range (posULog pos.val)).map fun j => ownerVal v pos j (o / 2 ^ j ^^^ 1)) := by
  have h4 := posULog_ge pos.val
  have e2 : ∀ i < 2, (ownerRow v pos (posULog pos.val - 1)).getD i 0 = ownerVal v pos (posULog pos.val - 1) i := by
    intro i hi
    unfold ownerRow
    rw [getD_map_range _ _ (by rw [show posULog pos.val - (posULog pos.val - 1) = 1 by omega]; exact hi)]
  rw [evalWithAnswerFn_bind, eval_ftsTreeM ha pos (posULog pos.val - 1) 0 o (by omega) ho, evalWithAnswerFn_pure]
  simp only [Nat.zero_add, e2 0 (by decide), e2 1 (by decide), Nat.sub_add_cancel (show 1 ≤ posULog pos.val by omega)]

/-- **The few-time signer returns the circuit's values**: top pair, guard value, edges, siblings. -/
theorem eval_ftsSignM (sk : BitVec 128) (gd : GoodDigest) (hg : GuardStarts h sk v (posFin gd.pos)) :
    evalWithAnswerFn h (ftsSignM sk gd) =
      ((ownerVal v (posFin gd.pos) (gd.pos.uLog - 1) 0, ownerVal v (posFin gd.pos) (gd.pos.uLog - 1) 1),
        guardVal v (posFin gd.pos) (gd.owner 14) (gd.ch.leaf 14) (19 - (gd.ch.digits 14).getD 2 0),
        (List.range 15).flatMap fun r => (List.range (roundL r)).map (edgeOut v (posFin gd.pos) r (gd.owner r) (gd.ch.leaf r) (gd.ch.digits r)),
        (List.range gd.pos.uLog).map fun j => ownerVal v (posFin gd.pos) j (gd.owner 0 / 2 ^ j ^^^ 1)) := by
  have hL : posULog (posFin gd.pos).val = gd.pos.uLog := posULog_nat gd.pos
  have hU : posU (posFin gd.pos).val = gd.pos.U := posU_nat gd.pos
  have how : gd.owner 0 < nOwners gd.pos.U 0 := owner_lt_nOwners (Nat.two_pow_pos _) gd.ch 0 (by decide)
  rw [nOwners_zero, ← hU] at how
  have hR := eval_ftsRoundsM ha sk gd hg 15 le_rfl [] (fun h => absurd h (lt_irrefl _)) (by decide)
  have hT := eval_ftsTree_top ha (posFin gd.pos) _ how
  have hrow := ownerRow_zero (v := v) (posFin gd.pos)
  have hs : ftsSignM sk gd = ftsRoundsM sk gd 15 [] >>= fun x =>
    ftsTreeM (posFin gd.pos).val (gd.pos.uLog - 1) 0 (gd.owner 0) (x.1.map Prod.fst) >>= fun t => pure ((t.1.getD 0 0, t.1.getD 1 0), x.2.1, x.2.2, t.2) := rfl
  rw [hU] at hrow
  rw [hL, evalWithAnswerFn_bind, evalWithAnswerFn_pure] at hT
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hT
  rw [hs, evalWithAnswerFn_bind, hR, if_pos rfl, hrow, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  exact Prod.ext h1 (Prod.ext rfl (Prod.ext rfl h2))

end

end ShrincsGolfCandidate.S2795.Red

/-! ## The weighted code of 2,760 (`CodeW.Choice`): digits, leaves and owners

Copies of the lemmas of `RedCircuit.lean` and of the first section above for the constants of `CodeWBase.lean`. Only the caps of the words
matter, so the repeated words of `CodeW.words` change nothing. -/

namespace ShrincsGolfCandidate.S2769

open ShrincsGolfCandidate.CodeW

/-- The child of an owner is an owner. -/
theorem child_lt {U r o x : Nat} (ho : o < nOwners U r) (hx : x < 2 ^ roundL r) : child r o x < nOwners U (r + 1) := by
  have h512 : child r o x < 512 := Nat.mod_lt _ (by decide)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hx' : x < 16 := hx
    have ho' : o < U := ho
    have hle : child 0 o x ≤ o * 16 + x := Nat.mod_le _ _
    change child 0 o x < min (16 * U) 512
    omega
  · unfold nOwners; rw [if_neg (by omega), if_neg (by omega)]; exact h512

theorem roundL_pos (r : Nat) : 0 < roundL r := by unfold roundL; split_ifs <;> decide
theorem cap_bounds : ∀ r < 15, ∀ d < roundL r, 0 < cap r d ∧ cap r d ≤ 14 := by decide
theorem cap_pos {r d : Nat} (hr : r < 15) (hd : d < roundL r) : 0 < cap r d := (cap_bounds r hr d hd).1
theorem cap_le {r d : Nat} (hr : r < 15) (hd : d < roundL r) : cap r d ≤ 14 := (cap_bounds r hr d hd).2
theorem roundL_le (r : Nat) : roundL r ≤ 4 := by unfold roundL; split_ifs <;> decide
/-- Length of a guard chain. -/
theorem cap_guard : cap 14 2 = 17 := by decide

/-- All route-dependent codebooks respect the caps at their actual owner. -/
theorem digitAt_le (U : Nat) (c : Choice) {r : Nat} (hr : r < 15) (d : Nat) :
    c.digitAt U r d ≤ capAt U (owner U c r) r d := by
  have book := wordsAt_ok U (owner U c r) r hr
  have hk : (c.wd ⟨r, hr⟩).val < (wordsAt U (owner U c r) r).length := by
    rw [book.1]; exact (c.wd ⟨r,hr⟩).isLt
  simp only [Choice.digitAt, Choice.digitsAt, dif_pos hr, digitsAt,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  generalize he : (wordsAt U (owner U c r) r)[(c.wd ⟨r,hr⟩).val] = w
  have hw := book.2 _ (List.getElem_mem hk)
  rw [he] at hw
  by_cases hd : d < w.length
  · simpa only [capAt, List.getD_eq_getElem?_getD] using hw.2.2 d hd
  · rw [List.getElem?_eq_none (by omega)]; exact Nat.zero_le _

theorem digit_le (c : Choice) {r : Nat} (hr : r < 15) (d : Nat) : (c.digits r).getD d 0 ≤ cap r d := by
  have hk : (c.wd ⟨r, hr⟩).val < (words r).length := by rw [words_length r hr]; exact (c.wd ⟨r, hr⟩).isLt
  have e : c.digits r = (words r)[(c.wd ⟨r, hr⟩).val] := by
    unfold Choice.digits; rw [dif_pos hr]; unfold digitsOf; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  by_cases hd : d < (c.digits r).length
  · rw [e] at hd ⊢; exact (words_spec r hr _ (List.getElem_mem hk)).2.2 d hd
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.zero_le _

theorem choice_leaf_lt (c : Choice) {r : Nat} (hr : r < 15) : c.leaf r < 2 ^ roundL r := by
  unfold Choice.leaf; rw [dif_pos hr]; exact (c.lf ⟨r, hr⟩).isLt

theorem owner_lt_nOwners {U : Nat} (hU : 0 < U) (c : Choice) : ∀ r < 15, owner U c r < nOwners U r
  | 0, _ => Nat.mod_lt _ hU
  | r + 1, hr => by
    have h := child_lt (owner_lt_nOwners hU c r (by omega)) (c.lf ⟨r, by omega⟩).isLt
    rw [owner, dif_pos (by omega : r < 15)]; exact h

end ShrincsGolfCandidate.S2769

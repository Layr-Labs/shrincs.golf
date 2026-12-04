import ShrincsGolfCandidate.V3.Compact2942.ScanFts
import ShrincsGolfCandidate.V3.Compact2942.VerifyTight2942
import ShrincsGolfCandidate.V3.Compact2942.Lifetime

namespace ShrincsGolfCandidate.V3.Compact2942.Recover
open ShrincsGolf OracleComp OracleSpec Wire Requests Digits BgsCode Spec VerifyHt VerifyHt2942 VerifyTight2942
open BigOperators

set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

@[simp] private theorem eval_hashQuery (h : Hash) (q : Query) :
    evalWithAnswerFn h (HashSpec.query q) = h q := rfl

/-! ### 1. Monadic HashSpec Verifier Matching `VerifyTight2942.verifyOn2942` -/

def bgsGuardChainO (ri ow lf : Nat) (treeIdx : BitVec 64) (node : Node129) (start : Nat) :
    Nat → OracleComp HashSpec Node129
  | 0 => pure node
  | steps + 1 => do
    let h ← HashSpec.query (reqBgsGuard ri ow lf start treeIdx node)
    bgsGuardChainO ri ow lf treeIdx (loNode129 h) (start + 1) steps

private theorem bgsGuardChainO_spec (h : Hash) (ri ow lf : Nat) (treeIdx : BitVec 64)
    (node : Node129) (start steps : Nat) :
    evalWithAnswerFn h (bgsGuardChainO ri ow lf treeIdx node start steps) =
      bgsGuardChainF h ri ow lf treeIdx node start steps ∧
    Table.calls h (bgsGuardChainO ri ow lf treeIdx node start steps) = steps := by
  induction steps generalizing node start with
  | zero => simp [bgsGuardChainO, bgsGuardChainF]
  | succ steps ih =>
    rw [bgsGuardChainO, bgsGuardChainF, evalWithAnswerFn_bind, eval_hashQuery, Table.calls_query_bind]
    obtain ⟨he, hc⟩ := ih (loNode129 (h (reqBgsGuard ri ow lf start treeIdx node))) (start + 1)
    exact ⟨he, by omega⟩

def bgsEdgeChainO (ri ow d idx : Nat) (treeIdx : BitVec 64) (node : Node129) (start : Nat) :
    Nat → OracleComp HashSpec Node129
  | 0 => pure node
  | steps + 1 => do
    let h ← HashSpec.query (reqBgsEdge ri ow d idx start treeIdx node)
    bgsEdgeChainO ri ow d idx treeIdx (loNode129 h) (start + 1) steps

private theorem bgsEdgeChainO_spec (h : Hash) (ri ow d idx : Nat) (treeIdx : BitVec 64)
    (node : Node129) (start steps : Nat) :
    evalWithAnswerFn h (bgsEdgeChainO ri ow d idx treeIdx node start steps) =
      bgsEdgeChainF h ri ow d idx treeIdx node start steps ∧
    Table.calls h (bgsEdgeChainO ri ow d idx treeIdx node start steps) = steps := by
  induction steps generalizing node start with
  | zero => simp [bgsEdgeChainO, bgsEdgeChainF]
  | succ steps ih =>
    rw [bgsEdgeChainO, bgsEdgeChainF, evalWithAnswerFn_bind, eval_hashQuery, Table.calls_query_bind]
    obtain ⟨he, hc⟩ := ih (loNode129 (h (reqBgsEdge ri ow d idx start treeIdx node))) (start + 1)
    exact ⟨he, by omega⟩

def bgsVerifyClimbEdge6O (treeIdx : BitVec 64) (ri : Fin 7) (ow lf : Nat)
    (e : Fin 7 → Nat) (rsig : BgsRound6Sig) (leafNode : Node129) : (k : Nat) → OracleComp HashSpec Node129
  | 0 => pure leafNode
  | k + 1 => do
    let cur ← bgsVerifyClimbEdge6O treeIdx ri ow lf e rsig leafNode k
    if hk : k < 6 then
      let d := 5 - k
      let cd := bgsC6 ⟨d, by omega⟩
      let myIdx := lf / 2 ^ k
      let sibIdx := myIdx ^^^ 1
      let pathEnd ← bgsEdgeChainO ri.val ow d myIdx treeIdx cur 0 cd
      let sibNode := rsig.edges ⟨k, hk⟩
      let ed := e ⟨d, by omega⟩
      let sibEnd ← bgsEdgeChainO ri.val ow d sibIdx treeIdx sibNode (cd - ed) ed
      let left := if myIdx % 2 = 0 then pathEnd else sibEnd
      let right := if myIdx % 2 = 0 then sibEnd else pathEnd
      let m ← HashSpec.query (reqBgsMerge ri.val ow d (myIdx / 2) treeIdx left right)
      pure (loNode129 m)
    else pure cur

private def climb6Term (e : Fin 7 → Nat) (j : Nat) : Nat :=
  if hj : j < 6 then bgsC6 ⟨5 - j, by omega⟩ + e ⟨5 - j, by omega⟩ + 1 else 0

private theorem bgsVerifyClimbEdge6O_spec (h : Hash) (treeIdx : BitVec 64) (ri : Fin 7) (ow lf : Nat)
    (e : Fin 7 → Nat) (rsig : BgsRound6Sig) (leafNode : Node129) (k : Nat) (hk : k ≤ 6) :
    evalWithAnswerFn h (bgsVerifyClimbEdge6O treeIdx ri ow lf e rsig leafNode k) =
      bgsVerifyClimbEdge6F h treeIdx ri ow lf e rsig leafNode k ∧
    Table.calls h (bgsVerifyClimbEdge6O treeIdx ri ow lf e rsig leafNode k) =
      ∑ j ∈ Finset.range k, climb6Term e j := by
  induction k with
  | zero => simp [bgsVerifyClimbEdge6O, bgsVerifyClimbEdge6F]
  | succ k ih =>
    obtain ⟨he, hc⟩ := ih (by omega)
    have hlt : k < 6 := by omega
    rw [bgsVerifyClimbEdge6O, bgsVerifyClimbEdge6F, evalWithAnswerFn_bind, Table.calls_bind, he, hc]
    simp only [dif_pos hlt]
    rw [evalWithAnswerFn_bind, Table.calls_bind]
    have h1 := bgsEdgeChainO_spec h ri.val ow (5 - k) (lf / 2 ^ k) treeIdx
      (bgsVerifyClimbEdge6F h treeIdx ri ow lf e rsig leafNode k) 0 (bgsC6 ⟨5 - k, by omega⟩)
    rw [h1.1, h1.2, evalWithAnswerFn_bind, Table.calls_bind]
    have h2 := bgsEdgeChainO_spec h ri.val ow (5 - k) ((lf / 2 ^ k) ^^^ 1) treeIdx
      (rsig.edges ⟨k, hlt⟩) (bgsC6 ⟨5 - k, by omega⟩ - e ⟨5 - k, by omega⟩) (e ⟨5 - k, by omega⟩)
    rw [h2.1, h2.2, evalWithAnswerFn_bind, eval_hashQuery, evalWithAnswerFn_pure,
      Table.calls_query_bind, Table.calls_pure, Finset.sum_range_succ, climb6Term, dif_pos hlt]
    exact ⟨rfl, by omega⟩

def bgsVerifyRound6O (treeIdx : BitVec 64) (ri : Fin 7) (ow lf : Nat)
    (cw : Fin 7640) (rsig : BgsRound6Sig) (childRoot : Node129) : OracleComp HashSpec Node129 := do
  let e := unrankCw6 cw
  let e6 := e ⟨6, by decide⟩
  let g11 ← bgsGuardChainO ri.val ow lf treeIdx rsig.guard (11 - e6) e6
  let lm ← HashSpec.query (reqBgsLeaf ri.val ow lf treeIdx g11 childRoot)
  bgsVerifyClimbEdge6O treeIdx ri ow lf e rsig (loNode129 lm) 6

private theorem sum_climb6 (e : Fin 7 → Nat) :
    (∑ j ∈ Finset.range 6, climb6Term e j) + e ⟨6, by decide⟩ = 40 + ∑ i : Fin 7, e i := by
  rw [Fin.sum_univ_seven]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, climb6Term,
    show 0 < 6 by decide, show 1 < 6 by decide, show 2 < 6 by decide,
    show 3 < 6 by decide, show 4 < 6 by decide, show 5 < 6 by decide, ↓reduceDIte]
  change (bgsC6 5 + e 5 + 1) + (bgsC6 4 + e 4 + 1) + (bgsC6 3 + e 3 + 1) +
    (bgsC6 2 + e 2 + 1) + (bgsC6 1 + e 1 + 1) + (bgsC6 0 + e 0 + 1) + e 6 = _
  have hc : bgsC6 5 + bgsC6 4 + bgsC6 3 + bgsC6 2 + bgsC6 1 + bgsC6 0 = 34 := by decide
  omega

private theorem bgsVerifyRound6O_spec (h : Hash) (treeIdx : BitVec 64) (ri : Fin 7) (ow lf : Nat)
    (cw : Fin 7640) (rsig : BgsRound6Sig) (childRoot : Node129) :
    evalWithAnswerFn h (bgsVerifyRound6O treeIdx ri ow lf cw rsig childRoot) =
      bgsVerifyRound6F h treeIdx ri ow lf cw rsig childRoot ∧
    Table.calls h (bgsVerifyRound6O treeIdx ri ow lf cw rsig childRoot) = 60 := by
  unfold bgsVerifyRound6O bgsVerifyRound6F
  dsimp only
  rw [evalWithAnswerFn_bind, Table.calls_bind]
  have hg := bgsGuardChainO_spec h ri.val ow lf treeIdx rsig.guard (11 - unrankCw6 cw ⟨6, by decide⟩) (unrankCw6 cw ⟨6, by decide⟩)
  rw [hg.1, hg.2, evalWithAnswerFn_bind, eval_hashQuery, Table.calls_query_bind]
  have hc := bgsVerifyClimbEdge6O_spec h treeIdx ri ow lf (unrankCw6 cw) rsig
    (loNode129 (h (reqBgsLeaf ri.val ow lf treeIdx (bgsGuardChainF h ri.val ow lf treeIdx rsig.guard (11 - unrankCw6 cw ⟨6, by decide⟩) (unrankCw6 cw ⟨6, by decide⟩)) childRoot)))
    6 le_rfl
  rw [hc.1, hc.2]
  refine ⟨rfl, ?_⟩
  have h1 := sum_climb6 (unrankCw6 cw)
  have h2 := unrankCw6_sum cw
  omega

def bgsVerifyClimbEdge5O (treeIdx : BitVec 64) (ow lf : Nat)
    (e : Fin 6 → Nat) (rsig : BgsRound5Sig) (leafNode : Node129) : (k : Nat) → OracleComp HashSpec Node129
  | 0 => pure leafNode
  | k + 1 => do
    let cur ← bgsVerifyClimbEdge5O treeIdx ow lf e rsig leafNode k
    if hk : k < 5 then
      let d := 4 - k
      let cd := bgsC5 ⟨d, by omega⟩
      let myIdx := lf / 2 ^ k
      let sibIdx := myIdx ^^^ 1
      let pathEnd ← bgsEdgeChainO 7 ow d myIdx treeIdx cur 0 cd
      let sibNode := rsig.edges ⟨k, hk⟩
      let ed := e ⟨d, by omega⟩
      let sibEnd ← bgsEdgeChainO 7 ow d sibIdx treeIdx sibNode (cd - ed) ed
      let left := if myIdx % 2 = 0 then pathEnd else sibEnd
      let right := if myIdx % 2 = 0 then sibEnd else pathEnd
      let m ← HashSpec.query (reqBgsMerge 7 ow d (myIdx / 2) treeIdx left right)
      pure (loNode129 m)
    else pure cur

private def climb5Term (e : Fin 6 → Nat) (j : Nat) : Nat :=
  if hj : j < 5 then bgsC5 ⟨4 - j, by omega⟩ + e ⟨4 - j, by omega⟩ + 1 else 0

private theorem bgsVerifyClimbEdge5O_spec (h : Hash) (treeIdx : BitVec 64) (ow lf : Nat)
    (e : Fin 6 → Nat) (rsig : BgsRound5Sig) (leafNode : Node129) (k : Nat) (hk : k ≤ 5) :
    evalWithAnswerFn h (bgsVerifyClimbEdge5O treeIdx ow lf e rsig leafNode k) =
      bgsVerifyClimbEdge5F h treeIdx ow lf e rsig leafNode k ∧
    Table.calls h (bgsVerifyClimbEdge5O treeIdx ow lf e rsig leafNode k) =
      ∑ j ∈ Finset.range k, climb5Term e j := by
  induction k with
  | zero => simp [bgsVerifyClimbEdge5O, bgsVerifyClimbEdge5F]
  | succ k ih =>
    obtain ⟨he, hc⟩ := ih (by omega)
    have hlt : k < 5 := by omega
    rw [bgsVerifyClimbEdge5O, bgsVerifyClimbEdge5F, evalWithAnswerFn_bind, Table.calls_bind, he, hc]
    simp only [dif_pos hlt]
    rw [evalWithAnswerFn_bind, Table.calls_bind]
    have h1 := bgsEdgeChainO_spec h 7 ow (4 - k) (lf / 2 ^ k) treeIdx
      (bgsVerifyClimbEdge5F h treeIdx ow lf e rsig leafNode k) 0 (bgsC5 ⟨4 - k, by omega⟩)
    rw [h1.1, h1.2, evalWithAnswerFn_bind, Table.calls_bind]
    have h2 := bgsEdgeChainO_spec h 7 ow (4 - k) ((lf / 2 ^ k) ^^^ 1) treeIdx
      (rsig.edges ⟨k, hlt⟩) (bgsC5 ⟨4 - k, by omega⟩ - e ⟨4 - k, by omega⟩) (e ⟨4 - k, by omega⟩)
    rw [h2.1, h2.2, evalWithAnswerFn_bind, eval_hashQuery, evalWithAnswerFn_pure,
      Table.calls_query_bind, Table.calls_pure, Finset.sum_range_succ, climb5Term, dif_pos hlt]
    exact ⟨rfl, by omega⟩

def bgsVerifyRound5O (treeIdx : BitVec 64) (ow lf : Nat)
    (cw : Fin 3150) (rsig : BgsRound5Sig) (childRoot : Node129) : OracleComp HashSpec Node129 := do
  let e := unrankCw5 cw
  let e5 := e ⟨5, by decide⟩
  let g13 ← bgsGuardChainO 7 ow lf treeIdx rsig.guard (13 - e5) e5
  let lm ← HashSpec.query (reqBgsLeaf 7 ow lf treeIdx g13 childRoot)
  bgsVerifyClimbEdge5O treeIdx ow lf e rsig (loNode129 lm) 5

private theorem sum_climb5 (e : Fin 6 → Nat) :
    (∑ j ∈ Finset.range 5, climb5Term e j) + e ⟨5, by decide⟩ = 41 + ∑ i : Fin 6, e i := by
  rw [Fin.sum_univ_six]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, climb5Term,
    show 0 < 5 by decide, show 1 < 5 by decide, show 2 < 5 by decide,
    show 3 < 5 by decide, show 4 < 5 by decide, ↓reduceDIte]
  change (bgsC5 4 + e 4 + 1) + (bgsC5 3 + e 3 + 1) + (bgsC5 2 + e 2 + 1) +
    (bgsC5 1 + e 1 + 1) + (bgsC5 0 + e 0 + 1) + e 5 = _
  have hc : bgsC5 4 + bgsC5 3 + bgsC5 2 + bgsC5 1 + bgsC5 0 = 36 := by decide
  omega

private theorem bgsVerifyRound5O_spec (h : Hash) (treeIdx : BitVec 64) (ow lf : Nat)
    (cw : Fin 3150) (rsig : BgsRound5Sig) (childRoot : Node129) :
    evalWithAnswerFn h (bgsVerifyRound5O treeIdx ow lf cw rsig childRoot) =
      bgsVerifyRound5F h treeIdx ow lf cw rsig childRoot ∧
    Table.calls h (bgsVerifyRound5O treeIdx ow lf cw rsig childRoot) = 66 := by
  unfold bgsVerifyRound5O bgsVerifyRound5F
  dsimp only
  rw [evalWithAnswerFn_bind, Table.calls_bind]
  have hg := bgsGuardChainO_spec h 7 ow lf treeIdx rsig.guard (13 - unrankCw5 cw ⟨5, by decide⟩) (unrankCw5 cw ⟨5, by decide⟩)
  rw [hg.1, hg.2, evalWithAnswerFn_bind, eval_hashQuery, Table.calls_query_bind]
  have hc := bgsVerifyClimbEdge5O_spec h treeIdx ow lf (unrankCw5 cw) rsig
    (loNode129 (h (reqBgsLeaf 7 ow lf treeIdx (bgsGuardChainF h 7 ow lf treeIdx rsig.guard (13 - unrankCw5 cw ⟨5, by decide⟩) (unrankCw5 cw ⟨5, by decide⟩)) childRoot)))
    5 le_rfl
  rw [hc.1, hc.2]
  refine ⟨rfl, ?_⟩
  have h1 := sum_climb5 (unrankCw5 cw)
  have h2 := unrankCw5_sum cw
  omega

def bgsVerifyRoundsO (dec : HMsgDecoded) (bgs6 : Fin 7 → BgsRound6Sig) (bgs7 : BgsRound5Sig) :
    (k : Nat) → OracleComp HashSpec Node129
  | 0 => pure (0#64, 0#64, 0#1)
  | k + 1 => do
    let child ← bgsVerifyRoundsO dec bgs6 bgs7 k
    if hk0 : k = 0 then
      bgsVerifyRound5O (BitVec.ofNat 64 dec.treeIdx.val) (dec.leaves6 ⟨6, by decide⟩).val
        dec.leaf7.val dec.cw7 bgs7 child
    else if hk : k < 8 then
      let ri : Fin 7 := ⟨7 - k, by omega⟩
      let ow := if h0 : ri.val = 0 then dec.uIdx.val else (dec.leaves6 ⟨ri.val - 1, by omega⟩).val
      bgsVerifyRound6O (BitVec.ofNat 64 dec.treeIdx.val) ri ow
        (dec.leaves6 ri).val (dec.cws6 ri) (bgs6 ri) child
    else pure child

private theorem bgsVerifyRoundsO_spec (h : Hash) (dec : HMsgDecoded)
    (bgs6 : Fin 7 → BgsRound6Sig) (bgs7 : BgsRound5Sig) :
    evalWithAnswerFn h (bgsVerifyRoundsO dec bgs6 bgs7 8) = bgsVerifyRoundsF h dec bgs6 bgs7 8 ∧
    Table.calls h (bgsVerifyRoundsO dec bgs6 bgs7 8) = 486 := by
  have step (k : Nat) (hk : k ≤ 8) :
      evalWithAnswerFn h (bgsVerifyRoundsO dec bgs6 bgs7 k) = bgsVerifyRoundsF h dec bgs6 bgs7 k ∧
      Table.calls h (bgsVerifyRoundsO dec bgs6 bgs7 k) = if k = 0 then 0 else 66 + 60 * (k - 1) := by
    induction k with
    | zero => simp [bgsVerifyRoundsO, bgsVerifyRoundsF]
    | succ k ih =>
      obtain ⟨he, hc⟩ := ih (by omega)
      rw [bgsVerifyRoundsO, bgsVerifyRoundsF, evalWithAnswerFn_bind, Table.calls_bind, he, hc]
      by_cases h0 : k = 0
      · subst h0
        rw [dif_pos rfl, dif_pos rfl, (bgsVerifyRound5O_spec h _ _ _ _ _ _).1,
          (bgsVerifyRound5O_spec h _ _ _ _ _ _).2]
        exact ⟨rfl, by decide⟩
      · have hlt : k < 8 := by omega
        rw [dif_neg h0, dif_neg h0, dif_pos hlt, dif_pos hlt,
          (bgsVerifyRound6O_spec h _ _ _ _ _ _ _).1, (bgsVerifyRound6O_spec h _ _ _ _ _ _ _).2,
          if_neg h0, if_neg (by omega : ¬ (k + 1 = 0))]
        exact ⟨rfl, by omega⟩
  simpa using step 8 le_rfl

def bgsVerifyTopClimbO (treeIdx : BitVec 64) (uIdx : Nat) (uPath : Fin 4 → Node) (r0Root : Node) :
    (k : Nat) → OracleComp HashSpec Node
  | 0 => pure r0Root
  | k + 1 => do
    let cur ← bgsVerifyTopClimbO treeIdx uIdx uPath r0Root k
    if hk : k < 4 then
      let lvl := 3 - k
      let idx := uIdx / 2 ^ k
      let sib := uPath ⟨k, hk⟩
      let left := if idx % 2 = 0 then cur else sib
      let right := if idx % 2 = 0 then sib else cur
      let m ← HashSpec.query (reqBgsTopMerge lvl (idx / 2) treeIdx left right)
      pure (loNode m)
    else pure cur

private theorem bgsVerifyTopClimbO_spec (h : Hash) (treeIdx : BitVec 64) (uIdx : Nat)
    (uPath : Fin 4 → Node) (r0Root : Node) (k : Nat) (hk : k ≤ 4) :
    evalWithAnswerFn h (bgsVerifyTopClimbO treeIdx uIdx uPath r0Root k) =
      bgsVerifyTopClimbF h treeIdx uIdx uPath r0Root k ∧
    Table.calls h (bgsVerifyTopClimbO treeIdx uIdx uPath r0Root k) = k := by
  induction k with
  | zero => simp [bgsVerifyTopClimbO, bgsVerifyTopClimbF]
  | succ k ih =>
    obtain ⟨he, hc⟩ := ih (by omega)
    have hlt : k < 4 := by omega
    rw [bgsVerifyTopClimbO, bgsVerifyTopClimbF, evalWithAnswerFn_bind, Table.calls_bind, he, hc,
      dif_pos hlt, dif_pos hlt, evalWithAnswerFn_bind, eval_hashQuery, evalWithAnswerFn_pure,
      Table.calls_query_bind, Table.calls_pure]
    exact ⟨rfl, by omega⟩

def bgsVerifyO (dec : HMsgDecoded) (sig : Spec.Sig) : OracleComp HashSpec Node := do
  let r0Root ← bgsVerifyRoundsO dec sig.bgs6 sig.bgs7 8
  bgsVerifyTopClimbO (BitVec.ofNat 64 dec.treeIdx.val) dec.uIdx.val sig.uPath (node129To128 r0Root) 4

theorem bgsVerifyO_spec (h : Hash) (dec : HMsgDecoded) (sig : Spec.Sig) :
    evalWithAnswerFn h (bgsVerifyO dec sig) = bgsVerifyF h dec sig.uPath sig.bgs6 sig.bgs7 ∧
    Table.calls h (bgsVerifyO dec sig) = 490 := by
  unfold bgsVerifyO bgsVerifyF
  rw [evalWithAnswerFn_bind, Table.calls_bind, (bgsVerifyRoundsO_spec h dec sig.bgs6 sig.bgs7).1,
    (bgsVerifyRoundsO_spec h dec sig.bgs6 sig.bgs7).2]
  have ht := bgsVerifyTopClimbO_spec h (BitVec.ofNat 64 dec.treeIdx.val) dec.uIdx.val sig.uPath
    (node129To128 (bgsVerifyRoundsF h dec sig.bgs6 sig.bgs7 8)) 4 le_rfl
  exact ⟨ht.1, by rw [ht.2]⟩

/-! ### 2. Monadic WOTS Scan + Chains + XMSS Matching `layerOn2942` -/

def wotsScanO (l : Fin 4) (treeIdx baseCtr : Nat) (cur : Node) :
    Nat → Nat → OracleComp HashSpec (Option (Nat × Node))
  | 0, off => do
    let ans ← HashSpec.query (reqWotsDigest l.val (htLeafIdx treeIdx l) (baseCtr + off) (htTreeAddr treeIdx l) cur)
    let d := loNode ans
    pure (if wotsAccept l d.1 d.2 then some (off, d) else none)
  | fuel + 1, off => do
    let ans ← HashSpec.query (reqWotsDigest l.val (htLeafIdx treeIdx l) (baseCtr + off) (htTreeAddr treeIdx l) cur)
    let d := loNode ans
    if wotsAccept l d.1 d.2 then pure (some (off, d))
    else wotsScanO l treeIdx baseCtr cur fuel (off + 1)

theorem wotsScanO_spec (h : Hash) (i : Nat) (l : Fin 4) (treeIdx baseCtr : Nat) (cur : Node)
    (fuel off : Nat) :
    evalWithAnswerFn h (wotsScanO l treeIdx baseCtr cur fuel off) =
      (wotsScanOn (fun _ => h) i l treeIdx baseCtr cur fuel off).found ∧
    Table.calls h (wotsScanO l treeIdx baseCtr cur fuel off) =
      (wotsScanOn (fun _ => h) i l treeIdx baseCtr cur fuel off).calls := by
  induction fuel generalizing i off with
  | zero =>
    unfold wotsScanO wotsScanOn
    simp only [evalWithAnswerFn_bind, eval_hashQuery, evalWithAnswerFn_pure, Table.calls_query_bind, Table.calls_pure]
    split <;> exact ⟨rfl, rfl⟩
  | succ fuel ih =>
    unfold wotsScanO wotsScanOn
    simp only [evalWithAnswerFn_bind, eval_hashQuery, Table.calls_query_bind]
    by_cases ha : wotsAccept l
        (loNode (h (reqWotsDigest l.val (htLeafIdx treeIdx l) (baseCtr + off) (htTreeAddr treeIdx l) cur))).1
        (loNode (h (reqWotsDigest l.val (htLeafIdx treeIdx l) (baseCtr + off) (htTreeAddr treeIdx l) cur))).2 = true
    · simp [ha, evalWithAnswerFn_pure, Table.calls_pure]
    · rw [if_neg ha, if_neg ha]
      obtain ⟨he, hc⟩ := ih (i + 1) (off + 1)
      exact ⟨he, by rw [hc]⟩

def wotsChainO (layer : Fin 4) (lf ch : Nat) (htTree : BitVec 64)
    (node : Node129) (start : Nat) : Nat → OracleComp HashSpec Node129
  | 0 => pure node
  | steps + 1 => do
    let ans ← HashSpec.query (reqWotsStep layer.val lf ch start htTree node)
    wotsChainO layer lf ch htTree (loNode129 ans) (start + 1) steps

private theorem wotsChainO_spec (h : Hash) (layer : Fin 4) (lf ch : Nat) (htTree : BitVec 64)
    (node : Node129) (start steps : Nat) :
    evalWithAnswerFn h (wotsChainO layer lf ch htTree node start steps) =
      wotsChainF h layer lf ch htTree node start steps ∧
    Table.calls h (wotsChainO layer lf ch htTree node start steps) = steps := by
  induction steps generalizing node start with
  | zero => simp [wotsChainO, wotsChainF]
  | succ steps ih =>
    rw [wotsChainO, wotsChainF, evalWithAnswerFn_bind, eval_hashQuery, Table.calls_query_bind]
    obtain ⟨he, hc⟩ := ih (loNode129 (h (reqWotsStep layer.val lf ch start htTree node))) (start + 1)
    exact ⟨he, by omega⟩

def wotsChainsO (l : Fin 4) (treeIdx : Nat) (d : Node) (sig : HtLayerSig l) :
    (n : Nat) → OracleComp HashSpec (Fin (htL l) → Node129)
  | 0 => pure (fun c => sig.wots c)
  | n + 1 => do
    let acc ← wotsChainsO l treeIdx d sig n
    if hn : n < htL l then
      let c : Fin (htL l) := ⟨n, hn⟩
      let dig := extractDigit l d.1 d.2 c
      let res ← wotsChainO l (htLeafIdx treeIdx l) n (htTreeAddr treeIdx l) (sig.wots c) dig (htW l - 1 - dig)
      pure (fun j => if j.val = n then res else acc j)
    else pure acc

private theorem wotsChainsO_spec (h : Hash) (l : Fin 4) (treeIdx : Nat) (d : Node)
    (sig : HtLayerSig l) (n : Nat) (hn : n ≤ htL l) :
    (∀ c : Fin (htL l), c.val < n → evalWithAnswerFn h (wotsChainsO l treeIdx d sig n) c =
      wotsChainF h l (htLeafIdx treeIdx l) c.val (htTreeAddr treeIdx l) (sig.wots c)
        (extractDigit l d.1 d.2 c) (htW l - 1 - extractDigit l d.1 d.2 c)) ∧
    Table.calls h (wotsChainsO l treeIdx d sig n) = chainCalls l d.1 d.2 n := by
  induction n with
  | zero =>
    refine ⟨fun c hc => by omega, by simp [wotsChainsO, chainCalls]⟩
  | succ n ih =>
    obtain ⟨he, hc⟩ := ih (by omega)
    have hlt : n < htL l := by omega
    rw [wotsChainsO, evalWithAnswerFn_bind, Table.calls_bind, dif_pos hlt]
    simp only [evalWithAnswerFn_bind, Table.calls_bind, evalWithAnswerFn_pure, Table.calls_pure,
      wotsChainO_spec]
    refine ⟨?_, ?_⟩
    · intro c hc'
      by_cases hcn : c.val = n
      · rw [if_pos hcn]
        have hce : c = ⟨n, hlt⟩ := Fin.ext hcn
        subst c; rfl
      · rw [if_neg hcn]; exact he c (by omega)
    · rw [hc]; unfold chainCalls; rw [Finset.sum_range_succ]
      change _ + (htW l - 1 - extractDigit l d.1 d.2 ⟨n, hlt⟩ + 0) =
        _ + (if h : n < htL l then htW l - 1 - extractDigit l d.1 d.2 ⟨n, h⟩ else 0)
      rw [dif_pos hlt, Nat.add_zero]

def xmssClimbO (l : Fin 4) (htTree : BitVec 64) (lf : Nat)
    (leafVal : Node) (auth : Fin (htH l) → Node) : (k : Nat) → OracleComp HashSpec (Option Node)
  | 0 => pure (some leafVal)
  | k + 1 => do
    let some cur ← xmssClimbO l htTree lf leafVal auth k | return none
    if hk : k < htH l then
      let idx := lf / 2 ^ k
      let sibIdx := idx ^^^ 1
      let sib := auth ⟨k, hk⟩
      if sibIdx < xmssLevelCount (htN l) k then
        let left := if idx % 2 = 0 then cur else sib
        let right := if idx % 2 = 0 then sib else cur
        let ans ← HashSpec.query (reqXmssNode l.val (k + 1) (idx / 2) htTree left right)
        pure (some (loNode ans))
      else
        pure (if sib = (0#64, 0#64) then some cur else none)
    else pure (some cur)

private theorem xmssClimbO_spec (h : Hash) (i : Nat) (l : Fin 4) (htTree : BitVec 64) (lf : Nat)
    (leafVal : Node) (auth : Fin (htH l) → Node) (k : Nat) (hk : k ≤ htH l) :
    evalWithAnswerFn h (xmssClimbO l htTree lf leafVal auth k) =
      (xmssOn (fun _ => h) i l lf htTree (authOn l ⟨fun _ => (0, 0, 0), auth, 0⟩) leafVal k).node ∧
    Table.calls h (xmssClimbO l htTree lf leafVal auth k) =
      (xmssOn (fun _ => h) i l lf htTree (authOn l ⟨fun _ => (0, 0, 0), auth, 0⟩) leafVal k).calls := by
  induction k with
  | zero => simp [xmssClimbO, xmssOn]
  | succ k ih =>
    obtain ⟨he, hc⟩ := ih (by omega)
    have hlt : k < htH l := by omega
    rw [xmssClimbO, xmssOn, evalWithAnswerFn_bind, Table.calls_bind, he, hc]
    set prev := xmssOn (fun _ => h) i l lf htTree (authOn l ⟨fun _ => (0, 0, 0), auth, 0⟩) leafVal k
    cases hp : prev.node with
    | none => simp [hp, evalWithAnswerFn_pure, Table.calls_pure]
    | some cur =>
      simp only [dif_pos hlt]
      have ha : authOn l ⟨fun _ => (0, 0, 0), auth, 0⟩ k = auth ⟨k, hlt⟩ := dif_pos hlt
      rw [ha]
      by_cases hp2 : (lf / 2 ^ k ^^^ 1) < xmssLevelCount (htN l) k
      · rw [if_pos hp2, if_pos hp2,
          evalWithAnswerFn_bind, eval_hashQuery, evalWithAnswerFn_pure,
          Table.calls_query_bind, Table.calls_pure, Nat.add_zero]
        exact ⟨rfl, rfl⟩
      · rw [if_neg hp2, if_neg hp2,
          evalWithAnswerFn_pure, Table.calls_pure, Nat.add_zero]
        by_cases hz : auth ⟨k, hlt⟩ = (0#64, 0#64)
        · have h1 : auth ⟨k, hlt⟩ = (0, 0) := hz
          rw [if_pos hz, if_pos h1, hp]; exact ⟨rfl, rfl⟩
        · have h1 : auth ⟨k, hlt⟩ ≠ (0, 0) := hz
          rw [if_neg hz, if_neg h1]; exact ⟨rfl, rfl⟩

def htLayerO (treeIdx : Nat) (l : Fin 4) (sig : HtLayerSig l) (cur : Node) :
    OracleComp HashSpec (Option (Nat × Node)) := do
  let some (off, d) ← wotsScanO l treeIdx sig.ctr.toNat cur (wotsMaxOff l) 0 | return none
  let ends ← wotsChainsO l treeIdx d sig (htL l)
  let rootAns ← HashSpec.query (reqWotsCompress (htL l) (htL_le_22 l) l.val (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) ends)
  let climbed ← xmssClimbO l (htTreeAddr treeIdx l) (htLeafIdx treeIdx l) (loNode rootAns) sig.auth (htH l)
  pure (climbed.map (fun r => (off, r)))

theorem htLayerO_spec (h : Hash) (i : Nat) (treeIdx : Nat) (l : Fin 4) (sig : HtLayerSig l) (cur : Node) :
    evalWithAnswerFn h (htLayerO treeIdx l sig cur) =
      (layerOn2942 (fun _ => h) i treeIdx l sig cur).node ∧
    Table.calls h (htLayerO treeIdx l sig cur) =
      (layerOn2942 (fun _ => h) i treeIdx l sig cur).calls := by
  unfold htLayerO layerOn2942
  dsimp only
  obtain ⟨hse, hsc⟩ := wotsScanO_spec h i l treeIdx sig.ctr.toNat cur (wotsMaxOff l) 0
  rw [evalWithAnswerFn_bind, Table.calls_bind, hse, hsc]
  set scan := wotsScanOn (fun _ => h) i l treeIdx sig.ctr.toNat cur (wotsMaxOff l) 0
  cases hsf : scan.found with
  | none =>
    simp [evalWithAnswerFn_pure, Table.calls_pure]
  | some p =>
    rcases p with ⟨off, d⟩
    unfold layerAfterDigits2942
    dsimp only
    obtain ⟨hce, hcc⟩ := wotsChainsO_spec h l treeIdx d sig (htL l) le_rfl
    have hends : evalWithAnswerFn h (wotsChainsO l treeIdx d sig (htL l)) =
        chainEndOn (fun _ => h) (i + scan.calls) l treeIdx d.1 d.2 sig := by
      funext c; rw [hce c c.isLt, chainEndOn_const]
    rw [evalWithAnswerFn_bind, Table.calls_bind, hends, hcc]
    rw [evalWithAnswerFn_bind, eval_hashQuery, Table.calls_query_bind]
    let ends := chainEndOn (fun _ => h) (i + scan.calls) l treeIdx d.1 d.2 sig
    let root := loNode (h (reqWotsCompress (htL l) (htL_le_22 l) l.val (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) ends))
    obtain ⟨hxe, hxc⟩ := xmssClimbO_spec h (i + scan.calls + chainCalls l d.1 d.2 (htL l) + 1) l
      (htTreeAddr treeIdx l) (htLeafIdx treeIdx l) root sig.auth (htH l) le_rfl
    have hauthEq : authOn l ⟨fun _ => (0, 0, 0), sig.auth, 0⟩ = authOn l sig := by
      funext j; unfold authOn; split <;> rfl
    rw [hauthEq] at hxe hxc
    rw [evalWithAnswerFn_bind, Table.calls_bind, hxe, hxc, evalWithAnswerFn_pure, Table.calls_pure]
    dsimp only [root, ends]; exact ⟨rfl, by omega⟩

/-! ### 3. Full Single-Pass Recovery (`expandWithRoot`) -/

def expandWithRoot (m : Message) (s : Short) : OracleComp HashSpec (Option (Long × Node)) := do
  let q := compactView s
  if usable q then
    let offF ← ScanFts.scan m (Views.randomizer q.lowNodes) (8 * q.group.toNat) 7 0
    let raw := longView.symm (rebuild q offF)
    let sig := decodeSig raw
    let digest ← HashSpec.query (reqHMsg sig.ctrFts.toNat sig.rand m)
    if !hmsgAccept digest then return none
    let dec := decodeHMsg digest
    let rBgs ← bgsVerifyO dec sig
    let some (o0, r0) ← htLayerO dec.treeIdx.val 0 (sig.ht 0) rBgs | return none
    let some (o1, r1) ← htLayerO dec.treeIdx.val 1 (sig.ht 1) r0 | return none
    let some (o2, r2) ← htLayerO dec.treeIdx.val 2 (sig.ht 2) r1 | return none
    let some (o3, r3) ← htLayerO dec.treeIdx.val 3 (sig.ht 3) r2 | return none
    if h0 : o0 < 4 then
      if h1 : o1 < 4 then
        if h2 : o2 < 4 then
          if h3 : o3 < 8 then
            return some (longView.symm (rebuildWith q offF ⟨o0, h0⟩ ⟨o1, h1⟩ ⟨o2, h2⟩ ⟨o3, h3⟩), r3)
          else return none
        else return none
      else return none
    else return none
  else return none

def expand (m : Message) (s : Short) : OracleComp HashSpec (Option Long) :=
  Option.map Prod.fst <$> expandWithRoot m s

theorem expandWithRoot_inv (h : Hash) (m : Message) (s : Short) (w : Long) (r3 : Node)
    (hw : evalWithAnswerFn h (expandWithRoot m s) = some (w, r3)) : Wire.pack w = some s := by
  unfold expandWithRoot at hw
  dsimp only at hw
  by_cases hu : usable (compactView s)
  · rw [if_pos hu, evalWithAnswerFn_bind, evalWithAnswerFn_bind, eval_hashQuery] at hw
    set offF := evalWithAnswerFn h (ScanFts.scan m (Views.randomizer (compactView s).lowNodes)
      (8 * (compactView s).group.toNat) 7 0)
    set raw := longView.symm (rebuild (compactView s) offF)
    set sig := decodeSig raw
    by_cases hacc : hmsgAccept (h (reqHMsg sig.ctrFts.toNat sig.rand m)) = true
    · simp only [hacc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalWithAnswerFn_bind] at hw
      cases h0 : evalWithAnswerFn h (htLayerO (decodeHMsg (h (reqHMsg sig.ctrFts.toNat sig.rand m))).treeIdx.val 0 (sig.ht 0)
          (evalWithAnswerFn h (bgsVerifyO (decodeHMsg (h (reqHMsg sig.ctrFts.toNat sig.rand m))) sig))) with
      | none => rw [h0] at hw; simp [evalWithAnswerFn_pure] at hw
      | some p0 =>
        rw [h0] at hw; rcases p0 with ⟨o0, r0⟩; simp only [evalWithAnswerFn_bind] at hw
        cases h1 : evalWithAnswerFn h (htLayerO (decodeHMsg (h (reqHMsg sig.ctrFts.toNat sig.rand m))).treeIdx.val 1 (sig.ht 1) r0) with
        | none => rw [h1] at hw; simp [evalWithAnswerFn_pure] at hw
        | some p1 =>
          rw [h1] at hw; rcases p1 with ⟨o1, r1⟩; simp only [evalWithAnswerFn_bind] at hw
          cases h2 : evalWithAnswerFn h (htLayerO (decodeHMsg (h (reqHMsg sig.ctrFts.toNat sig.rand m))).treeIdx.val 2 (sig.ht 2) r1) with
          | none => rw [h2] at hw; simp [evalWithAnswerFn_pure] at hw
          | some p2 =>
            rw [h2] at hw; rcases p2 with ⟨o2, r2⟩; simp only [evalWithAnswerFn_bind] at hw
            cases h3 : evalWithAnswerFn h (htLayerO (decodeHMsg (h (reqHMsg sig.ctrFts.toNat sig.rand m))).treeIdx.val 3 (sig.ht 3) r2) with
            | none => rw [h3] at hw; simp [evalWithAnswerFn_pure] at hw
            | some p3 =>
              rw [h3] at hw; rcases p3 with ⟨o3, r3'⟩; dsimp only at hw
              split_ifs at hw with b0 b1 b2 b3
              · simp only [evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at hw
                have hrest : Wire.restoreWith s offF ⟨o0, b0⟩ ⟨o1, b1⟩ ⟨o2, b2⟩ ⟨o3, b3⟩ = some w := by
                  unfold Wire.restoreWith; rw [if_pos hu, hw.1]
                exact Wire.pack_restoreWith s offF _ _ _ _ w hrest
              all_goals simp [evalWithAnswerFn_pure] at hw
    · have hno : hmsgAccept (h (reqHMsg sig.ctrFts.toNat sig.rand m)) = false := Bool.eq_false_iff.mpr hacc
      simp [hno, evalWithAnswerFn_pure] at hw
  · rw [if_neg hu, evalWithAnswerFn_pure] at hw; cases hw

theorem expand_inv (h : Hash) (m : Message) (s : Short) (w : Long)
    (hw : evalWithAnswerFn h (expand m s) = some w) : Wire.pack w = some s := by
  unfold expand at hw
  rw [evalWithAnswerFn_map] at hw
  cases he : evalWithAnswerFn h (expandWithRoot m s) with
  | none => rw [he] at hw; cases hw
  | some p =>
    rw [he] at hw; injection hw with hw'; subst w
    exact expandWithRoot_inv h m s p.1 p.2 he

/-! ### 4. Structural Equivalence Between `raw` and `w` (Same Non-Counter Fields) -/

open private top02_slice top13_slice topBgs_slice from ShrincsGolfCandidate.V3.Compact2942.Views

private theorem nested_lsb {n : Nat} (x : BitVec n) (a b c d : Nat) (h : c + d ≤ b) :
    (x.extractLsb' a b).extractLsb' c d = x.extractLsb' (a + c) d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, show c + i < b by omega,
    Nat.add_assoc]

private theorem nodeOfBytes_low {w1 w2 : Long} (hlow : (longView w1).lowNodes = (longView w2).lowNodes)
    (off : Nat) (hoff : off + 16 ≤ 2912) : nodeOfBytes w1 off = nodeOfBytes w2 off := by
  have heq : w1.extractLsb' 0 23296 = w2.extractLsb' 0 23296 := hlow
  unfold nodeOfBytes
  have hw (k : Nat) (hk : k + 8 ≤ 2912) : w1.extractLsb' (8 * k) 64 = w2.extractLsb' (8 * k) 64 := by
    have h1 := nested_lsb w1 0 23296 (8 * k) 64 (by omega)
    have h2 := nested_lsb w2 0 23296 (8 * k) 64 (by omega)
    rw [Nat.zero_add] at h1 h2
    rw [← h1, ← h2, heq]
  exact Prod.ext (hw off (by omega)) (hw (off + 8) (by omega))

private theorem node129OfBytes_low {w1 w2 : Long} (hlow : (longView w1).lowNodes = (longView w2).lowNodes)
    (off : Nat) (hoff : off + 16 ≤ 2912) {b1 b2 : BitVec 1} (hb : b1 = b2) :
    node129OfBytes w1 off b1 = node129OfBytes w2 off b2 := by
  have hn := nodeOfBytes_low hlow off hoff
  have h1 : w1.extractLsb' (8 * off) 64 = w2.extractLsb' (8 * off) 64 := congrArg Prod.fst hn
  have h2 : w1.extractLsb' (8 * (off + 8)) 64 = w2.extractLsb' (8 * (off + 8)) 64 := congrArg Prod.snd hn
  unfold node129OfBytes
  rw [h1, h2, hb]

theorem decodeSig_same_nonCtr {w1 w2 : Long}
    (hlow : (longView w1).lowNodes = (longView w2).lowNodes)
    (hw02 : (longView w1).w02 = (longView w2).w02)
    (hw13 : (longView w1).w13 = (longView w2).w13)
    (hbgs : (longView w1).bgs = (longView w2).bgs)
    (hf : (longView w1).f = (longView w2).f) :
    (decodeSig w1).rand = (decodeSig w2).rand ∧
    (decodeSig w1).ctrFts = (decodeSig w2).ctrFts ∧
    (decodeSig w1).uPath = (decodeSig w2).uPath ∧
    (decodeSig w1).bgs6 = (decodeSig w2).bgs6 ∧
    (decodeSig w1).bgs7 = (decodeSig w2).bgs7 ∧
    (∀ l, ((decodeSig w1).ht l).wots = ((decodeSig w2).ht l).wots) ∧
    (∀ l, ((decodeSig w1).ht l).auth = ((decodeSig w2).ht l).auth) := by
  have h02 : (w1.extractLsb' (8 * 2912) 64).extractLsb' 0 41 = (w2.extractLsb' (8 * 2912) 64).extractLsb' 0 41 := by
    change (w1.extractLsb' 23296 64).extractLsb' 0 41 = (w2.extractLsb' 23296 64).extractLsb' 0 41
    rw [← top02_slice w1, ← top02_slice w2, hw02]
  have h13 : (w1.extractLsb' (8 * 2920) 64).extractLsb' 0 44 = (w2.extractLsb' (8 * 2920) 64).extractLsb' 0 44 := by
    change (w1.extractLsb' 23360 64).extractLsb' 0 44 = (w2.extractLsb' 23360 64).extractLsb' 0 44
    rw [← top13_slice w1, ← top13_slice w2, hw13]
  have hft : (w1.extractLsb' (8 * 2936) 64).extractLsb' 0 55 = (w2.extractLsb' (8 * 2936) 64).extractLsb' 0 55 := by
    change (w1.extractLsb' 23488 64).extractLsb' 0 55 = (w2.extractLsb' 23488 64).extractLsb' 0 55
    rw [← topBgs_slice w1, ← topBgs_slice w2, hbgs]
  have hw0 : (w1.extractLsb' (8 * 2912) 64).extractLsb' 0 21 = (w2.extractLsb' (8 * 2912) 64).extractLsb' 0 21 := by
    have a := nested_lsb (w1.extractLsb' (8 * 2912) 64) 0 41 0 21 (by decide)
    have b := nested_lsb (w2.extractLsb' (8 * 2912) 64) 0 41 0 21 (by decide)
    rw [← a, ← b, h02]
  have hw2 : (w1.extractLsb' (8 * 2912) 64).extractLsb' 21 20 = (w2.extractLsb' (8 * 2912) 64).extractLsb' 21 20 := by
    have a := nested_lsb (w1.extractLsb' (8 * 2912) 64) 0 41 21 20 (by decide)
    have b := nested_lsb (w2.extractLsb' (8 * 2912) 64) 0 41 21 20 (by decide)
    rw [Nat.zero_add] at a b; rw [← a, ← b, h02]
  have hw1 : (w1.extractLsb' (8 * 2920) 64).extractLsb' 0 22 = (w2.extractLsb' (8 * 2920) 64).extractLsb' 0 22 := by
    have a := nested_lsb (w1.extractLsb' (8 * 2920) 64) 0 44 0 22 (by decide)
    have b := nested_lsb (w2.extractLsb' (8 * 2920) 64) 0 44 0 22 (by decide)
    rw [← a, ← b, h13]
  have hw3 : (w1.extractLsb' (8 * 2920) 64).extractLsb' 22 22 = (w2.extractLsb' (8 * 2920) 64).extractLsb' 22 22 := by
    have a := nested_lsb (w1.extractLsb' (8 * 2920) 64) 0 44 22 22 (by decide)
    have b := nested_lsb (w2.extractLsb' (8 * 2920) 64) 0 44 22 22 (by decide)
    rw [Nat.zero_add] at a b; rw [← a, ← b, h13]
  refine ⟨nodeOfBytes_low hlow 0 (by decide), by rw [← Views.fts w1, ← Views.fts w2, hf],
    funext fun k => nodeOfBytes_low hlow _ (by have := k.isLt; omega), ?_, ?_, ?_, ?_⟩
  · funext ri; unfold decodeSig; dsimp only
    congr 1
    · exact node129OfBytes_low hlow _ (by have := ri.isLt; omega)
        (congrArg (fun x : BitVec 55 => x.extractLsb' (7 * ri.val) 1) hft)
    · funext j; exact node129OfBytes_low hlow _ (by have := ri.isLt; have := j.isLt; omega)
        (congrArg (fun x : BitVec 55 => x.extractLsb' (7 * ri.val + 1 + j.val) 1) hft)
  · unfold decodeSig; dsimp only
    refine congrArg₂ BgsRound5Sig.mk ?_ ?_
    · exact node129OfBytes_low hlow 864 (by decide)
        (congrArg (fun x : BitVec 55 => x.extractLsb' 49 1) hft)
    · funext j; exact node129OfBytes_low hlow (864 + 16 + 16 * j.val) (by have := j.isLt; omega)
        (congrArg (fun x : BitVec 55 => x.extractLsb' (50 + j.val) 1) hft)
  · intro l; fin_cases l
    · funext c; exact node129OfBytes_low hlow _ (by have hc : c.val < 21 := c.isLt; change 960 + 16 * c.val + 16 ≤ 2912; omega) (congrArg (fun x : BitVec 21 => x.extractLsb' c.val 1) hw0)
    · funext c; exact node129OfBytes_low hlow _ (by have hc : c.val < 22 := c.isLt; change 1440 + 16 * c.val + 16 ≤ 2912; omega) (congrArg (fun x : BitVec 22 => x.extractLsb' c.val 1) hw1)
    · funext c; exact node129OfBytes_low hlow _ (by have hc : c.val < 20 := c.isLt; change 1952 + 16 * c.val + 16 ≤ 2912; omega) (congrArg (fun x : BitVec 20 => x.extractLsb' c.val 1) hw2)
    · funext c; exact node129OfBytes_low hlow _ (by have hc : c.val < 22 := c.isLt; change 2416 + 16 * c.val + 16 ≤ 2912; omega) (congrArg (fun x : BitVec 22 => x.extractLsb' c.val 1) hw3)
  · intro l; funext k
    have hk := k.isLt
    have hrm : htSigOff l + 16 * htL l + 16 * htH l ≤ 2912 := by fin_cases l <;> decide
    exact nodeOfBytes_low hlow _ (by omega)

theorem rebuild_ctrs_mod (q : ShortParts) (hu : usable q) (offF : BitVec 3) :
    ∀ l : Fin 4, ((decodeSig (longView.symm (rebuild q offF))).ht l).ctr.toNat % wotsDiv l = 0 := by
  intro l
  let raw := longView.symm (rebuild q offF)
  obtain ⟨_, hr⟩ := hu
  have hm := Counters.decode_mod q.counters
  have hdec : Counters.decodeWith q.counters ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ =
      Counters.decode q.counters := by
    unfold Counters.decodeWith; cases Counters.decode q.counters; simp
  fin_cases l
  · change ((decodeSig raw).ht 0).ctr.toNat % 4 = 0
    rw [← Views.c0 raw]
    have h0 : (longView raw).c0 = BitVec.ofNat 23 (Counters.decode q.counters).c0 := by
      simp only [raw, Equiv.apply_symm_apply, rebuild, rebuildWith, hdec]
    rw [h0, show (BitVec.ofNat 23 (Counters.decode q.counters).c0).toNat = (Counters.decode q.counters).c0 from Nat.mod_eq_of_lt hr.1]; exact hm.1
  · change ((decodeSig raw).ht 1).ctr.toNat % 4 = 0
    rw [← Views.c1 raw]
    have h1 : (longView raw).c1 = BitVec.ofNat 23 (Counters.decode q.counters).c1 := by
      simp only [raw, Equiv.apply_symm_apply, rebuild, rebuildWith, hdec]
    rw [h1, show (BitVec.ofNat 23 (Counters.decode q.counters).c1).toNat = (Counters.decode q.counters).c1 from Nat.mod_eq_of_lt hr.2.1]; exact hm.2.1
  · change ((decodeSig raw).ht 2).ctr.toNat % 4 = 0
    rw [← Views.c2 raw]
    have h2 : (longView raw).c2 = BitVec.ofNat 23 (Counters.decode q.counters).c2 := by
      simp only [raw, Equiv.apply_symm_apply, rebuild, rebuildWith, hdec]
    rw [h2, show (BitVec.ofNat 23 (Counters.decode q.counters).c2).toNat = (Counters.decode q.counters).c2 from Nat.mod_eq_of_lt hr.2.2.1]; exact hm.2.2.1
  · change ((decodeSig raw).ht 3).ctr.toNat % 8 = 0
    rw [← Views.c3 raw]
    have h3 : (longView raw).c3 = BitVec.ofNat 22 (Counters.decode q.counters).c3 := by
      simp only [raw, Equiv.apply_symm_apply, rebuild, rebuildWith, hdec]
    rw [h3, show (BitVec.ofNat 22 (Counters.decode q.counters).c3).toNat = (Counters.decode q.counters).c3 from Nat.mod_eq_of_lt hr.2.2.2]; exact hm.2.2.2

private theorem rebuildWith_ctrs_add (q : ShortParts) (hu : usable q) (offF : BitVec 3)
    (o0 o1 o2 : Fin 4) (o3 : Fin 8) :
    ((decodeSig (longView.symm (rebuildWith q offF o0 o1 o2 o3))).ht 0).ctr.toNat =
      ((decodeSig (longView.symm (rebuild q offF))).ht 0).ctr.toNat + o0.val ∧
    ((decodeSig (longView.symm (rebuildWith q offF o0 o1 o2 o3))).ht 1).ctr.toNat =
      ((decodeSig (longView.symm (rebuild q offF))).ht 1).ctr.toNat + o1.val ∧
    ((decodeSig (longView.symm (rebuildWith q offF o0 o1 o2 o3))).ht 2).ctr.toNat =
      ((decodeSig (longView.symm (rebuild q offF))).ht 2).ctr.toNat + o2.val ∧
    ((decodeSig (longView.symm (rebuildWith q offF o0 o1 o2 o3))).ht 3).ctr.toNat =
      ((decodeSig (longView.symm (rebuild q offF))).ht 3).ctr.toNat + o3.val := by
  let raw := longView.symm (rebuild q offF)
  let w := longView.symm (rebuildWith q offF o0 o1 o2 o3)
  have hr0 := hu.2
  have hrW := Wire.inRange_decodeWith q.counters hr0 o0 o1 o2 o3
  have hdec0 : Counters.decodeWith q.counters ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ =
      Counters.decode q.counters := by unfold Counters.decodeWith; cases Counters.decode q.counters; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ((decodeSig w).ht 0).ctr.toNat = ((decodeSig raw).ht 0).ctr.toNat + o0.val
    rw [← Views.c0 w, ← Views.c0 raw]
    have hw : (longView w).c0 = BitVec.ofNat 23 ((Counters.decodeWith q.counters o0 o1 o2 o3).c0) := by
      simp only [w, Equiv.apply_symm_apply, rebuildWith]
    have hr : (longView raw).c0 = BitVec.ofNat 23 (Counters.decode q.counters).c0 := by
      simp only [raw, Equiv.apply_symm_apply, rebuild, rebuildWith, hdec0]
    rw [hw, hr, show (BitVec.ofNat 23 (Counters.decodeWith q.counters o0 o1 o2 o3).c0).toNat = (Counters.decodeWith q.counters o0 o1 o2 o3).c0 from Nat.mod_eq_of_lt hrW.1, show (BitVec.ofNat 23 (Counters.decode q.counters).c0).toNat = (Counters.decode q.counters).c0 from Nat.mod_eq_of_lt hr0.1]
    rfl
  · change ((decodeSig w).ht 1).ctr.toNat = ((decodeSig raw).ht 1).ctr.toNat + o1.val
    rw [← Views.c1 w, ← Views.c1 raw]
    have hw : (longView w).c1 = BitVec.ofNat 23 ((Counters.decodeWith q.counters o0 o1 o2 o3).c1) := by
      simp only [w, Equiv.apply_symm_apply, rebuildWith]
    have hr : (longView raw).c1 = BitVec.ofNat 23 (Counters.decode q.counters).c1 := by
      simp only [raw, Equiv.apply_symm_apply, rebuild, rebuildWith, hdec0]
    rw [hw, hr, show (BitVec.ofNat 23 (Counters.decodeWith q.counters o0 o1 o2 o3).c1).toNat = (Counters.decodeWith q.counters o0 o1 o2 o3).c1 from Nat.mod_eq_of_lt hrW.2.1, show (BitVec.ofNat 23 (Counters.decode q.counters).c1).toNat = (Counters.decode q.counters).c1 from Nat.mod_eq_of_lt hr0.2.1]
    rfl
  · change ((decodeSig w).ht 2).ctr.toNat = ((decodeSig raw).ht 2).ctr.toNat + o2.val
    rw [← Views.c2 w, ← Views.c2 raw]
    have hw : (longView w).c2 = BitVec.ofNat 23 ((Counters.decodeWith q.counters o0 o1 o2 o3).c2) := by
      simp only [w, Equiv.apply_symm_apply, rebuildWith]
    have hr : (longView raw).c2 = BitVec.ofNat 23 (Counters.decode q.counters).c2 := by
      simp only [raw, Equiv.apply_symm_apply, rebuild, rebuildWith, hdec0]
    rw [hw, hr, show (BitVec.ofNat 23 (Counters.decodeWith q.counters o0 o1 o2 o3).c2).toNat = (Counters.decodeWith q.counters o0 o1 o2 o3).c2 from Nat.mod_eq_of_lt hrW.2.2.1, show (BitVec.ofNat 23 (Counters.decode q.counters).c2).toNat = (Counters.decode q.counters).c2 from Nat.mod_eq_of_lt hr0.2.2.1]
    rfl
  · change ((decodeSig w).ht 3).ctr.toNat = ((decodeSig raw).ht 3).ctr.toNat + o3.val
    rw [← Views.c3 w, ← Views.c3 raw]
    have hw : (longView w).c3 = BitVec.ofNat 22 ((Counters.decodeWith q.counters o0 o1 o2 o3).c3) := by
      simp only [w, Equiv.apply_symm_apply, rebuildWith]
    have hr : (longView raw).c3 = BitVec.ofNat 22 (Counters.decode q.counters).c3 := by
      simp only [raw, Equiv.apply_symm_apply, rebuild, rebuildWith, hdec0]
    rw [hw, hr, show (BitVec.ofNat 22 (Counters.decodeWith q.counters o0 o1 o2 o3).c3).toNat = (Counters.decodeWith q.counters o0 o1 o2 o3).c3 from Nat.mod_eq_of_lt hrW.2.2.2, show (BitVec.ofNat 22 (Counters.decode q.counters).c3).toNat = (Counters.decode q.counters).c3 from Nat.mod_eq_of_lt hr0.2.2.2]
    rfl

/-! ### 5. Soundness of `expandWithRoot` Against `v3VerifyStructF` -/

private theorem htLayerO_sound (h : Hash) (treeIdx : Nat) (l : Fin 4)
    (sigRaw sigFull : HtLayerSig l) (cur : Node) (off : Nat) (r : Node)
    (hwots : sigFull.wots = sigRaw.wots) (hauth : sigFull.auth = sigRaw.auth)
    (hctr : sigFull.ctr.toNat = sigRaw.ctr.toNat + off)
    (heval : evalWithAnswerFn h (htLayerO treeIdx l sigRaw cur) = some (off, r)) :
    v3VerifyHtLayerF h treeIdx l sigFull cur = some r := by
  rw [(htLayerO_spec h 0 treeIdx l sigRaw cur).1] at heval
  unfold layerOn2942 at heval
  dsimp only at heval
  set scan := wotsScanOn (fun _ => h) 0 l treeIdx sigRaw.ctr.toNat cur (wotsMaxOff l) 0
  obtain ⟨_, _, hfd⟩ := wotsScanOn_bounds (fun _ => h) 0 l treeIdx sigRaw.ctr.toNat cur (wotsMaxOff l) 0
  cases hsf : scan.found with
  | none => rw [hsf] at heval; cases heval
  | some p =>
    rcases p with ⟨off', d⟩
    rw [hsf] at heval
    unfold layerAfterDigits2942 at heval
    dsimp only at heval
    cases hx : (xmssOn (fun _ => h) (0 + scan.calls + chainCalls l d.1 d.2 (htL l) + 1) l
        (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) (authOn l sigRaw)
        (loNode (h (reqWotsCompress (htL l) (htL_le_22 l) l.val (htLeafIdx treeIdx l)
          (htTreeAddr treeIdx l) (chainEndOn (fun _ => h) (0 + scan.calls) l treeIdx d.1 d.2 sigRaw))))
        (htH l)).node with
    | none => rw [hx] at heval; cases heval
    | some r' =>
      rw [hx] at heval; injection heval with hpair; injection hpair with hoff hr; subst off' r'
      obtain ⟨_, _, hacc, _, hd⟩ := hfd off d hsf
      subst d
      set d0 := loNode (h (reqWotsDigest l.val (htLeafIdx treeIdx l) (sigRaw.ctr.toNat + off) (htTreeAddr treeIdx l) cur))
      unfold v3VerifyHtLayerF
      dsimp only
      rw [hctr]
      change (if !wotsAccept l d0.1 d0.2 then none else
        xmssClimbOptF h l (htTreeAddr treeIdx l) (htLeafIdx treeIdx l)
          (loNode (h (reqWotsCompress (htL l) (htL_le_22 l) l.val (htLeafIdx treeIdx l) (htTreeAddr treeIdx l)
            (fun c => wotsChainF h l (htLeafIdx treeIdx l) c.val (htTreeAddr treeIdx l) (sigFull.wots c)
              (extractDigit l d0.1 d0.2 c) (htW l - 1 - extractDigit l d0.1 d0.2 c)))))
          sigFull.auth (htH l)) = some r
      rw [hacc]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hends : (fun c : Fin (htL l) => wotsChainF h l (htLeafIdx treeIdx l) c.val (htTreeAddr treeIdx l)
            (sigFull.wots c) (extractDigit l d0.1 d0.2 c) (htW l - 1 - extractDigit l d0.1 d0.2 c)) =
          chainEndOn (fun _ => h) (0 + scan.calls) l treeIdx d0.1 d0.2 sigRaw := by
        funext c; rw [hwots, chainEndOn_const]
      rw [hends, hauth]
      have hxmss := xmssOn_const h (0 + scan.calls + chainCalls l d0.1 d0.2 (htL l) + 1) l
        (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) sigRaw.auth
        (loNode (h (reqWotsCompress (htL l) (htL_le_22 l) l.val (htLeafIdx treeIdx l)
          (htTreeAddr treeIdx l) (chainEndOn (fun _ => h) (0 + scan.calls) l treeIdx d0.1 d0.2 sigRaw))))
        (htH l) le_rfl
      rw [← hxmss]
      exact hx

theorem expandWithRoot_root (h : Hash) (m : Message) (pk : PublicKey) (s : Short) (w : Long) (r3 : Node)
    (hw : evalWithAnswerFn h (expandWithRoot m s) = some (w, r3)) :
    v3VerifyStructF h m pk (decodeSig w) = decide (r3 = unpackNode16 pk) := by
  unfold expandWithRoot at hw
  dsimp only at hw
  by_cases hu : usable (compactView s)
  · rw [if_pos hu, evalWithAnswerFn_bind, evalWithAnswerFn_bind, eval_hashQuery] at hw
    set offF := evalWithAnswerFn h (ScanFts.scan m (Views.randomizer (compactView s).lowNodes)
      (8 * (compactView s).group.toNat) 7 0)
    set raw := longView.symm (rebuild (compactView s) offF)
    set sig := decodeSig raw
    by_cases hmsgOk : hmsgAccept (h (reqHMsg sig.ctrFts.toNat sig.rand m)) = true
    · simp only [hmsgOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalWithAnswerFn_bind] at hw
      cases h0 : evalWithAnswerFn h (htLayerO (decodeHMsg (h (reqHMsg sig.ctrFts.toNat sig.rand m))).treeIdx.val 0 (sig.ht 0)
          (evalWithAnswerFn h (bgsVerifyO (decodeHMsg (h (reqHMsg sig.ctrFts.toNat sig.rand m))) sig))) with
      | none => rw [h0] at hw; simp [evalWithAnswerFn_pure] at hw
      | some p0 =>
        rw [h0] at hw; rcases p0 with ⟨o0, r0⟩; simp only [evalWithAnswerFn_bind] at hw
        cases h1 : evalWithAnswerFn h (htLayerO (decodeHMsg (h (reqHMsg sig.ctrFts.toNat sig.rand m))).treeIdx.val 1 (sig.ht 1) r0) with
        | none => rw [h1] at hw; simp [evalWithAnswerFn_pure] at hw
        | some p1 =>
          rw [h1] at hw; rcases p1 with ⟨o1, r1⟩; simp only [evalWithAnswerFn_bind] at hw
          cases h2 : evalWithAnswerFn h (htLayerO (decodeHMsg (h (reqHMsg sig.ctrFts.toNat sig.rand m))).treeIdx.val 2 (sig.ht 2) r1) with
          | none => rw [h2] at hw; simp [evalWithAnswerFn_pure] at hw
          | some p2 =>
            rw [h2] at hw; rcases p2 with ⟨o2, r2⟩; simp only [evalWithAnswerFn_bind] at hw
            cases h3 : evalWithAnswerFn h (htLayerO (decodeHMsg (h (reqHMsg sig.ctrFts.toNat sig.rand m))).treeIdx.val 3 (sig.ht 3) r2) with
            | none => rw [h3] at hw; simp [evalWithAnswerFn_pure] at hw
            | some p3 =>
              rw [h3] at hw; rcases p3 with ⟨o3, r3'⟩; dsimp only at hw
              split_ifs at hw with b0 b1 b2 b3
              · simp only [evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at hw
                obtain ⟨hwEq, hr3Eq⟩ := hw
                subst w r3'
                have hsame := decodeSig_same_nonCtr
                  (w1 := longView.symm (rebuildWith (compactView s) offF ⟨o0, b0⟩ ⟨o1, b1⟩ ⟨o2, b2⟩ ⟨o3, b3⟩))
                  (w2 := raw) (by simp [raw, rebuild, rebuildWith]) (by simp [raw, rebuild, rebuildWith])
                  (by simp [raw, rebuild, rebuildWith]) (by simp [raw, rebuild, rebuildWith])
                  (by simp [raw, rebuild, rebuildWith])
                have hctrs := rebuildWith_ctrs_add (compactView s) hu offF ⟨o0, b0⟩ ⟨o1, b1⟩ ⟨o2, b2⟩ ⟨o3, b3⟩
                rw [(bgsVerifyO_spec h _ sig).1] at h0
                unfold v3VerifyStructF; dsimp only
                rw [hsame.1, hsame.2.1, hmsgOk]
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                rw [hsame.2.2.1, hsame.2.2.2.1, hsame.2.2.2.2.1]
                have hl0 := htLayerO_sound h _ 0 (sig.ht 0) _ _ o0 r0 (hsame.2.2.2.2.2.1 0) (hsame.2.2.2.2.2.2 0) hctrs.1 h0
                have hl1 := htLayerO_sound h _ 1 (sig.ht 1) _ _ o1 r1 (hsame.2.2.2.2.2.1 1) (hsame.2.2.2.2.2.2 1) hctrs.2.1 h1
                have hl2 := htLayerO_sound h _ 2 (sig.ht 2) _ _ o2 r2 (hsame.2.2.2.2.2.1 2) (hsame.2.2.2.2.2.2 2) hctrs.2.2.1 h2
                have hl3 := htLayerO_sound h _ 3 (sig.ht 3) _ _ o3 r3 (hsame.2.2.2.2.2.1 3) (hsame.2.2.2.2.2.2 3) hctrs.2.2.2 h3
                have hl0' : v3VerifyHtLayerF h (decodeHMsg (h (reqHMsg (decodeSig raw).ctrFts.toNat (decodeSig raw).rand m))).treeIdx.val ⟨0, by decide⟩
                    ((decodeSig (longView.symm (rebuildWith (compactView s) offF ⟨o0, b0⟩ ⟨o1, b1⟩ ⟨o2, b2⟩ ⟨o3, b3⟩))).ht ⟨0, by decide⟩)
                    (bgsVerifyF h (decodeHMsg (h (reqHMsg (decodeSig raw).ctrFts.toNat (decodeSig raw).rand m))) (decodeSig raw).uPath (decodeSig raw).bgs6 (decodeSig raw).bgs7) = some r0 := hl0
                have hl1' : v3VerifyHtLayerF h (decodeHMsg (h (reqHMsg (decodeSig raw).ctrFts.toNat (decodeSig raw).rand m))).treeIdx.val ⟨1, by decide⟩
                    ((decodeSig (longView.symm (rebuildWith (compactView s) offF ⟨o0, b0⟩ ⟨o1, b1⟩ ⟨o2, b2⟩ ⟨o3, b3⟩))).ht ⟨1, by decide⟩) r0 = some r1 := hl1
                have hl2' : v3VerifyHtLayerF h (decodeHMsg (h (reqHMsg (decodeSig raw).ctrFts.toNat (decodeSig raw).rand m))).treeIdx.val ⟨2, by decide⟩
                    ((decodeSig (longView.symm (rebuildWith (compactView s) offF ⟨o0, b0⟩ ⟨o1, b1⟩ ⟨o2, b2⟩ ⟨o3, b3⟩))).ht ⟨2, by decide⟩) r1 = some r2 := hl2
                have hl3' : v3VerifyHtLayerF h (decodeHMsg (h (reqHMsg (decodeSig raw).ctrFts.toNat (decodeSig raw).rand m))).treeIdx.val ⟨3, by decide⟩
                    ((decodeSig (longView.symm (rebuildWith (compactView s) offF ⟨o0, b0⟩ ⟨o1, b1⟩ ⟨o2, b2⟩ ⟨o3, b3⟩))).ht ⟨3, by decide⟩) r2 = some r3 := hl3
                rw [hl0']; dsimp only; rw [hl1']; dsimp only; rw [hl2']; dsimp only; rw [hl3']
              all_goals simp [evalWithAnswerFn_pure] at hw
    · have hno : hmsgAccept (h (reqHMsg sig.ctrFts.toNat sig.rand m)) = false := Bool.eq_false_iff.mpr hmsgOk
      simp [hno, evalWithAnswerFn_pure] at hw
  · rw [if_neg hu, evalWithAnswerFn_pure] at hw; cases hw

/-! ### 6. Exact Equivalence Between `expandWithRoot` and `VerifyTight2942.verifyOn2942` -/

private theorem htLayerO_off_lt (h : Hash) (treeIdx : Nat) (l : Fin 4) (sig : HtLayerSig l) (cur : Node)
    (off : Nat) (r : Node) (heval : evalWithAnswerFn h (htLayerO treeIdx l sig cur) = some (off, r)) :
    off < wotsDiv l := by
  rw [(htLayerO_spec h 0 treeIdx l sig cur).1] at heval
  unfold layerOn2942 at heval; dsimp only at heval
  set scan := wotsScanOn (fun _ => h) 0 l treeIdx sig.ctr.toNat cur (wotsMaxOff l) 0
  obtain ⟨_, _, hfd⟩ := wotsScanOn_bounds (fun _ => h) 0 l treeIdx sig.ctr.toNat cur (wotsMaxOff l) 0
  cases hsf : scan.found with
  | none => rw [hsf] at heval; cases heval
  | some p =>
    rcases p with ⟨off', d⟩; rw [hsf] at heval
    unfold layerAfterDigits2942 at heval; dsimp only at heval
    cases hx : (xmssOn _ _ _ _ _ _ _ _).node with
    | none => rw [hx] at heval; cases heval
    | some r' =>
      rw [hx] at heval; injection heval with hpair; injection hpair with hoff _; subst off'
      obtain ⟨_, hle, _, _, _⟩ := hfd off d hsf
      unfold wotsDiv; omega

private theorem htOn2942_step (answer : Nat → Hash) (sig : Sig) (treeIdx fuel i : Nat) (l : Fin 4)
    (j j' : Nat) (hj : j = l.val) (hj' : j + 1 = j') (cur : Node) :
    htOn2942 answer sig treeIdx (fuel + 1) j i cur =
      let out := layerOn2942 answer i treeIdx l (sig.ht l) cur
      match out.node with
      | none => ⟨none, out.calls, out.comps⟩
      | some (off, mid) =>
        let tail := htOn2942 answer sig treeIdx fuel j' (i + out.calls) mid
        ⟨tail.node.map (fun p => (off :: p.1, p.2)), out.calls + tail.calls, out.comps + tail.comps⟩ := by
  subst hj; subst hj'; rw [htOn2942.eq_def]; dsimp only; exact dif_pos l.isLt

theorem expandWithRoot_verifyOn2942 (h : Hash) (m : Message) (pk : PublicKey) (s : Short) :
    let q := compactView s
    if usable q then
      let offF := evalWithAnswerFn h (ScanFts.scan m (Views.randomizer q.lowNodes) (8 * q.group.toNat) 7 0)
      let raw := longView.symm (rebuild q offF)
      let v := verifyOn2942 (fun _ => h) m pk (decodeSig raw)
      (match evalWithAnswerFn h (expandWithRoot m s) with
        | none => none
        | some (_, r3) => if r3 = unpackNode16 pk then some () else none) =
          (if v.accepted then some () else none) ∧
      Table.calls h (expandWithRoot m s) =
        Table.calls h (ScanFts.scan m (Views.randomizer q.lowNodes) (8 * q.group.toNat) 7 0) + v.calls
    else
      evalWithAnswerFn h (expandWithRoot m s) = none ∧ Table.calls h (expandWithRoot m s) = 0 := by
  intro q
  by_cases hu : usable q
  · unfold expandWithRoot verifyOn2942
    dsimp only [q] at hu ⊢
    rw [if_pos hu, if_pos hu, evalWithAnswerFn_bind, Table.calls_bind]
    set offF := evalWithAnswerFn h (ScanFts.scan m (Views.randomizer (compactView s).lowNodes) (8 * (compactView s).group.toNat) 7 0)
    set raw := longView.symm (rebuild (compactView s) offF)
    set sig := decodeSig raw
    rw [evalWithAnswerFn_bind, eval_hashQuery, Table.calls_query_bind]
    set digest := h (reqHMsg sig.ctrFts.toNat sig.rand m)
    by_cases hacc : hmsgAccept digest = true
    · have hna : (!hmsgAccept digest) = false := by rw [hacc]; rfl
      rw [if_pos hacc, if_neg (by rw [hna]; decide)]
      set dec := decodeHMsg digest
      rw [evalWithAnswerFn_bind, Table.calls_bind, (bgsVerifyO_spec h dec sig).1, (bgsVerifyO_spec h dec sig).2]
      have hbgs : VerifyBgs.topOn (fun _ => h) 487 (BitVec.ofNat 64 dec.treeIdx.val) dec.uIdx.val sig.uPath
          (node129To128 (VerifyBgs.roundsOn (fun _ => h) 1 dec sig 8)) 4 =
          bgsVerifyF h dec sig.uPath sig.bgs6 sig.bgs7 := by
        rw [VerifyBgs.roundsOn_const, VerifyBgs.topOn_const]; rfl
      rw [hbgs]
      set rBgs := bgsVerifyF h dec sig.uPath sig.bgs6 sig.bgs7
      have ht0 := htLayerO_spec h 491 dec.treeIdx.val 0 (sig.ht 0) rBgs
      rw [evalWithAnswerFn_bind, Table.calls_bind, ht0.1, ht0.2]
      rw [htOn2942_step _ _ _ 3 _ 0 0 1 rfl rfl]; dsimp only
      by_cases hl0n : (layerOn2942 (fun _ => h) 491 dec.treeIdx.val 0 (sig.ht 0) rBgs).node = none
      · simp only [hl0n, evalWithAnswerFn_pure, Table.calls_pure, Option.map_none]; exact ⟨rfl, by omega⟩
      · obtain ⟨⟨o0, r0⟩, hl0⟩ := Option.ne_none_iff_exists'.mp hl0n
        simp only [hl0]
        have hb0 : o0 < 4 := htLayerO_off_lt h dec.treeIdx.val 0 (sig.ht 0) rBgs o0 r0 (ht0.1.trans hl0)
        set i1 := 491 + (layerOn2942 (fun _ => h) 491 dec.treeIdx.val 0 (sig.ht 0) rBgs).calls
        have ht1 := htLayerO_spec h i1 dec.treeIdx.val 1 (sig.ht 1) r0
        rw [evalWithAnswerFn_bind, Table.calls_bind, ht1.1, ht1.2]
        rw [htOn2942_step _ _ _ 2 _ 1 1 2 rfl rfl]; dsimp only
        by_cases hl1n : (layerOn2942 (fun _ => h) i1 dec.treeIdx.val 1 (sig.ht 1) r0).node = none
        · simp only [hl1n, evalWithAnswerFn_pure, Table.calls_pure, Option.map_none]; exact ⟨rfl, by omega⟩
        · obtain ⟨⟨o1, r1⟩, hl1⟩ := Option.ne_none_iff_exists'.mp hl1n
          simp only [hl1]
          have hb1 : o1 < 4 := htLayerO_off_lt h dec.treeIdx.val 1 (sig.ht 1) r0 o1 r1 (ht1.1.trans hl1)
          set i2 := i1 + (layerOn2942 (fun _ => h) i1 dec.treeIdx.val 1 (sig.ht 1) r0).calls
          have ht2 := htLayerO_spec h i2 dec.treeIdx.val 2 (sig.ht 2) r1
          rw [evalWithAnswerFn_bind, Table.calls_bind, ht2.1, ht2.2]
          rw [htOn2942_step _ _ _ 1 _ 2 2 3 rfl rfl]; dsimp only
          by_cases hl2n : (layerOn2942 (fun _ => h) i2 dec.treeIdx.val 2 (sig.ht 2) r1).node = none
          · simp only [hl2n, evalWithAnswerFn_pure, Table.calls_pure, Option.map_none]; exact ⟨rfl, by omega⟩
          · obtain ⟨⟨o2, r2⟩, hl2⟩ := Option.ne_none_iff_exists'.mp hl2n
            simp only [hl2]
            have hb2 : o2 < 4 := htLayerO_off_lt h dec.treeIdx.val 2 (sig.ht 2) r1 o2 r2 (ht2.1.trans hl2)
            set i3 := i2 + (layerOn2942 (fun _ => h) i2 dec.treeIdx.val 2 (sig.ht 2) r1).calls
            have ht3 := htLayerO_spec h i3 dec.treeIdx.val 3 (sig.ht 3) r2
            rw [evalWithAnswerFn_bind, Table.calls_bind, ht3.1, ht3.2]
            rw [htOn2942_step _ _ _ 0 _ 3 3 4 rfl rfl]; dsimp only
            by_cases hl3n : (layerOn2942 (fun _ => h) i3 dec.treeIdx.val 3 (sig.ht 3) r2).node = none
            · simp only [hl3n, evalWithAnswerFn_pure, Table.calls_pure, Option.map_none]; exact ⟨rfl, by omega⟩
            · obtain ⟨⟨o3, r3⟩, hl3⟩ := Option.ne_none_iff_exists'.mp hl3n
              simp only [hl3]
              have hb3 : o3 < 8 := htLayerO_off_lt h dec.treeIdx.val 3 (sig.ht 3) r2 o3 r3 (ht3.1.trans hl3)
              rw [htOn2942.eq_def]; dsimp only
              rw [dif_pos hb0, dif_pos hb1, dif_pos hb2, dif_pos hb3, evalWithAnswerFn_pure, Table.calls_pure]
              refine ⟨?_, by omega⟩
              simp only [Option.map_some]
              change (if r3 = unpackNode16 pk then some () else none) =
                (if decide (r3 = unpackNode16 pk) = true then some () else none)
              by_cases hpk : r3 = unpackNode16 pk <;> simp [hpk]
    · have hno : hmsgAccept digest = false := Bool.eq_false_iff.mpr hacc
      have hna : (!hmsgAccept digest) = true := by rw [hno]; rfl
      rw [if_neg hacc, if_pos hna, evalWithAnswerFn_pure, Table.calls_pure]
      refine ⟨?_, rfl⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [if_neg hu]
    unfold expandWithRoot
    dsimp only
    rw [if_neg hu]
    exact ⟨rfl, rfl⟩

/-! ### 7. Honest Completeness of `expandWithRoot` -/

private theorem minimal (p : Nat → Bool) (fuel start x : Nat)
    (found : Spec.findCtrAux p fuel start = some x) :
    p x = true ∧ start ≤ x ∧ x < start + fuel ∧ ∀ i, start ≤ i → i < x → p i = false := by
  induction fuel generalizing start with
  | zero => simp [Spec.findCtrAux] at found
  | succ n ih =>
    rw [Spec.findCtrAux] at found
    split at found
    next hp =>
      injection found with hx; subst x
      exact ⟨hp, le_rfl, by omega, fun _ _ _ => by omega⟩
    next hp =>
      obtain ⟨ok, lo, hi, prev⟩ := ih (start + 1) found
      refine ⟨ok, by omega, by omega, ?_⟩
      intro i h₁ h₂
      by_cases hi' : i = start
      · simpa [hi'] using hp
      · exact prev _ (by omega) h₂

private theorem scanFts_hit (h : Hash) (m : Message) (r : Node) (base fuel j t : Nat)
    (lo : j ≤ t) (hi : t ≤ j + fuel)
    (hit : hmsgAccept (h (reqHMsg (base + t) r m)) = true)
    (miss : ∀ i, j ≤ i → i < t → hmsgAccept (h (reqHMsg (base + i) r m)) = false) :
    evalWithAnswerFn h (ScanFts.scan m r base fuel j) = BitVec.ofNat 3 t := by
  induction fuel generalizing j with
  | zero =>
    have e : j = t := by omega
    simp [ScanFts.scan, e]
  | succ n ih =>
    rw [ScanFts.scan, evalWithAnswerFn_bind]
    change evalWithAnswerFn h (if hmsgAccept (h (reqHMsg (base + j) r m)) then _ else _) = _
    by_cases e : j = t
    · subst j; simp [hit]
    · rw [miss j le_rfl (by omega)]
      exact ih (j + 1) (by omega) (by omega) (fun i a b => miss i (by omega) b)

private theorem scanFts_honest (h : Hash) (m : Message) (r : Node) (c : BitVec 25)
    (hf : Spec.findFtsCtrF h r m = some c.toNat) :
    evalWithAnswerFn h (ScanFts.scan m r (8 * (Wire.cut 3 22 c).2.toNat) 7 0) = (Wire.cut 3 22 c).1 := by
  obtain ⟨hit, _, _, miss⟩ := minimal _ _ _ _ hf
  have group : (Wire.cut 3 22 c).2.toNat = c.toNat / 8 := by
    change (c.extractLsb' 3 22).toNat = _
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by have := c.isLt; omega)
  have off : (Wire.cut 3 22 c).1 = BitVec.ofNat 3 (c.toNat % 8) := by
    apply BitVec.eq_of_toNat_eq; simp [Wire.cut, BitVec.extractLsb'_toNat]
  rw [off, group]
  have splitC : 8 * (c.toNat / 8) + c.toNat % 8 = c.toNat := by omega
  apply scanFts_hit <;> try omega
  · rw [splitC]; exact hit
  · intro i _ hi; exact miss _ (Nat.zero_le _) (by omega)

private theorem wotsScanO_hit (h : Hash) (l : Fin 4) (treeIdx baseCtr : Nat) (cur : Node)
    (fuel off t : Nat) (lo : off ≤ t) (hi : t ≤ off + fuel)
    (hit : wotsAccept l (loNode (h (reqWotsDigest l.val (htLeafIdx treeIdx l) (baseCtr + t) (htTreeAddr treeIdx l) cur))).1
      (loNode (h (reqWotsDigest l.val (htLeafIdx treeIdx l) (baseCtr + t) (htTreeAddr treeIdx l) cur))).2 = true)
    (miss : ∀ i, off ≤ i → i < t → wotsAccept l
      (loNode (h (reqWotsDigest l.val (htLeafIdx treeIdx l) (baseCtr + i) (htTreeAddr treeIdx l) cur))).1
      (loNode (h (reqWotsDigest l.val (htLeafIdx treeIdx l) (baseCtr + i) (htTreeAddr treeIdx l) cur))).2 = false) :
    evalWithAnswerFn h (wotsScanO l treeIdx baseCtr cur fuel off) =
      some (t, loNode (h (reqWotsDigest l.val (htLeafIdx treeIdx l) (baseCtr + t) (htTreeAddr treeIdx l) cur))) := by
  induction fuel generalizing off with
  | zero =>
    have e : off = t := by omega
    subst off; simp [wotsScanO, evalWithAnswerFn_bind, eval_hashQuery, evalWithAnswerFn_pure, hit]
  | succ n ih =>
    rw [wotsScanO, evalWithAnswerFn_bind, eval_hashQuery]
    by_cases e : off = t
    · subst off; simp [hit, evalWithAnswerFn_pure]
    · rw [if_neg (by rw [miss off le_rfl (by omega)]; decide)]
      exact ih (off + 1) (by omega) (by omega) (fun i a b => miss i (by omega) b)

private theorem htLayerO_honest (h : Hash) (treeIdx : Nat) (l : Fin 4)
    (sigRaw sigFull : HtLayerSig l) (cur root : Node) (off : Nat)
    (hwots : sigRaw.wots = sigFull.wots) (hauth : sigRaw.auth = sigFull.auth)
    (hctr : sigRaw.ctr.toNat + off = sigFull.ctr.toNat) (hoff : off ≤ wotsMaxOff l)
    (hfind : findWotsCtrF h l (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) cur = some sigFull.ctr.toNat)
    (hver : v3VerifyHtLayerF h treeIdx l sigFull cur = some root) :
    evalWithAnswerFn h (htLayerO treeIdx l sigRaw cur) = some (off, root) := by
  obtain ⟨hit, _, _, miss⟩ := minimal _ _ _ _ hfind
  set dFull := loNode (h (reqWotsDigest l.val (htLeafIdx treeIdx l) sigFull.ctr.toNat (htTreeAddr treeIdx l) cur))
  have hit' : wotsAccept l dFull.1 dFull.2 = true := hit
  have hscan := wotsScanO_hit h l treeIdx sigRaw.ctr.toNat cur (wotsMaxOff l) 0 off
    (Nat.zero_le _) (by omega) (by rw [hctr]; exact hit')
    (fun i _ hi => miss (sigRaw.ctr.toNat + i) (Nat.zero_le _) (by omega))
  unfold htLayerO
  rw [evalWithAnswerFn_bind, hscan]
  dsimp only
  unfold v3VerifyHtLayerF at hver
  dsimp only at hver
  change (if !wotsAccept l dFull.1 dFull.2 then none else
    xmssClimbOptF h l (htTreeAddr treeIdx l) (htLeafIdx treeIdx l)
      (loNode (h (reqWotsCompress (htL l) (htL_le_22 l) l.val (htLeafIdx treeIdx l) (htTreeAddr treeIdx l)
        (fun c => wotsChainF h l (htLeafIdx treeIdx l) c.val (htTreeAddr treeIdx l) (sigFull.wots c)
          (extractDigit l dFull.1 dFull.2 c) (htW l - 1 - extractDigit l dFull.1 dFull.2 c)))))
      sigFull.auth (htH l)) = some root at hver
  rw [hit'] at hver
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hver
  have hdig : loNode (h (reqWotsDigest l.val (htLeafIdx treeIdx l) (sigRaw.ctr.toNat + off) (htTreeAddr treeIdx l) cur)) = dFull := by
    rw [hctr]
  rw [hdig]
  obtain ⟨hce, _⟩ := wotsChainsO_spec h l treeIdx dFull sigRaw (htL l) le_rfl
  rw [evalWithAnswerFn_bind]
  have hends : evalWithAnswerFn h (wotsChainsO l treeIdx dFull sigRaw (htL l)) =
    fun c => wotsChainF h l (htLeafIdx treeIdx l) c.val (htTreeAddr treeIdx l) (sigFull.wots c)
      (extractDigit l dFull.1 dFull.2 c) (htW l - 1 - extractDigit l dFull.1 dFull.2 c) := by
    funext c; rw [hce c c.isLt, hwots]
  rw [hends, evalWithAnswerFn_bind, eval_hashQuery, evalWithAnswerFn_bind]
  have hxmss : evalWithAnswerFn h (xmssClimbO l (htTreeAddr treeIdx l) (htLeafIdx treeIdx l)
      (loNode (h (reqWotsCompress (htL l) (htL_le_22 l) l.val (htLeafIdx treeIdx l) (htTreeAddr treeIdx l)
        (fun c => wotsChainF h l (htLeafIdx treeIdx l) c.val (htTreeAddr treeIdx l) (sigFull.wots c)
          (extractDigit l dFull.1 dFull.2 c) (htW l - 1 - extractDigit l dFull.1 dFull.2 c)))))
      sigRaw.auth (htH l)) = some root := by
    rw [(xmssClimbO_spec h 0 l (htTreeAddr treeIdx l) (htLeafIdx treeIdx l) _ sigRaw.auth (htH l) le_rfl).1]
    let leafNode := loNode (h (reqWotsCompress (htL l) (htL_le_22 l) l.val (htLeafIdx treeIdx l) (htTreeAddr treeIdx l)
        (fun c => wotsChainF h l (htLeafIdx treeIdx l) c.val (htTreeAddr treeIdx l) (sigFull.wots c)
          (extractDigit l dFull.1 dFull.2 c) (htW l - 1 - extractDigit l dFull.1 dFull.2 c))))
    have hxc := xmssOn_const h 0 l (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) sigRaw.auth leafNode (htH l) le_rfl
    have hae : authOn l ⟨fun _ => (0, 0, 0), sigRaw.auth, 0⟩ =
        fun j => if hj : j < htH l then sigRaw.auth ⟨j, hj⟩ else (0, 0) := by
      funext j; unfold authOn; split <;> rfl
    rw [hae, hxc, hauth]
    exact hver
  rw [hxmss, evalWithAnswerFn_pure]; rfl

open private bgsVerifyTopClimbF_eq v3VerifyHtLayerF_sign from ShrincsGolfCandidate.V3.Spec

private theorem signed_layers {h : Hash} {sk : SecretKey} {msg : Message} {sig : Sig}
    (hs : v3SignStructF h sk msg = some sig) :
    let dec := decodeHMsg (h (reqHMsg sig.ctrFts.toNat sig.rand msg))
    let rBgs := bgsRootF h (skSeedOf sk) (BitVec.ofNat 64 dec.treeIdx.val)
    let r0 := xmssRootF h (skSeedOf sk) 0 (htTreeAddr dec.treeIdx.val 0)
    let r1 := xmssRootF h (skSeedOf sk) 1 (htTreeAddr dec.treeIdx.val 1)
    let r2 := xmssRootF h (skSeedOf sk) 2 (htTreeAddr dec.treeIdx.val 2)
    let r3 := xmssRootF h (skSeedOf sk) 3 (htTreeAddr dec.treeIdx.val 3)
    hmsgAccept (h (reqHMsg sig.ctrFts.toNat sig.rand msg)) = true ∧
    bgsVerifyF h dec sig.uPath sig.bgs6 sig.bgs7 = rBgs ∧
    v3VerifyHtLayerF h dec.treeIdx.val 0 (sig.ht 0) rBgs = some r0 ∧
    v3VerifyHtLayerF h dec.treeIdx.val 1 (sig.ht 1) r0 = some r1 ∧
    v3VerifyHtLayerF h dec.treeIdx.val 2 (sig.ht 2) r1 = some r2 ∧
    v3VerifyHtLayerF h dec.treeIdx.val 3 (sig.ht 3) r2 = some r3 ∧
    r3 = unpackNode16 (v3KeygenF h sk) := by
  unfold v3SignStructF at hs
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
  set skSeed := skSeedOf sk
  set skPrf := skPrfOf sk
  set r := loNode (h (reqPrfMsg skPrf msg))
  cases hfc : findFtsCtrF h r msg with
  | none => rw [hfc] at hs; simp at hs
  | some ctrFts =>
    rw [hfc] at hs; dsimp only at hs
    have hfts_spec := minimal _ (BGS_GM + 1) 0 ctrFts hfc
    have hfts_lt : ctrFts < 2 ^ 25 := by unfold BGS_GM at hfts_spec; omega
    set dec := decodeHMsg (h (reqHMsg ctrFts r msg))
    set tIdx := BitVec.ofNat 64 dec.treeIdx.val
    set rBgs := bgsRootF h skSeed tIdx
    cases h0 : v3SignHtLayerF h skSeed dec.treeIdx.val ⟨0, by decide⟩ rBgs with
    | none => rw [h0] at hs; simp at hs
    | some p0 =>
      rcases p0 with ⟨ls0, r0⟩; rw [h0] at hs; dsimp only at hs
      cases h1 : v3SignHtLayerF h skSeed dec.treeIdx.val ⟨1, by decide⟩ r0 with
      | none => rw [h1] at hs; simp at hs
      | some p1 =>
        rcases p1 with ⟨ls1, r1⟩; rw [h1] at hs; dsimp only at hs
        cases h2 : v3SignHtLayerF h skSeed dec.treeIdx.val ⟨2, by decide⟩ r1 with
        | none => rw [h2] at hs; simp at hs
        | some p2 =>
          rcases p2 with ⟨ls2, r2⟩; rw [h2] at hs; dsimp only at hs
          cases h3 : v3SignHtLayerF h skSeed dec.treeIdx.val ⟨3, by decide⟩ r2 with
          | none => rw [h3] at hs; simp at hs
          | some p3 =>
            rcases p3 with ⟨ls3, r3⟩; rw [h3] at hs; dsimp only at hs
            injection hs with hsig; subst hsig
            have hctreq : (BitVec.ofNat 25 ctrFts).toNat = ctrFts := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfts_lt]
            have hr0 : r0 = xmssRootF h skSeed 0 (htTreeAddr dec.treeIdx.val 0) := by
              unfold v3SignHtLayerF at h0; cases hf : findWotsCtrF h 0 (htLeafIdx dec.treeIdx.val 0) (htTreeAddr dec.treeIdx.val 0) rBgs <;> simp [hf] at h0; exact h0.2.symm
            have hr1 : r1 = xmssRootF h skSeed 1 (htTreeAddr dec.treeIdx.val 1) := by
              unfold v3SignHtLayerF at h1; cases hf : findWotsCtrF h 1 (htLeafIdx dec.treeIdx.val 1) (htTreeAddr dec.treeIdx.val 1) r0 <;> simp [hf] at h1; exact h1.2.symm
            have hr2 : r2 = xmssRootF h skSeed 2 (htTreeAddr dec.treeIdx.val 2) := by
              unfold v3SignHtLayerF at h2; cases hf : findWotsCtrF h 2 (htLeafIdx dec.treeIdx.val 2) (htTreeAddr dec.treeIdx.val 2) r1 <;> simp [hf] at h2; exact h2.2.symm
            have hr3 : r3 = xmssRootF h skSeed 3 (htTreeAddr dec.treeIdx.val 3) := by
              unfold v3SignHtLayerF at h3; cases hf : findWotsCtrF h 3 (htLeafIdx dec.treeIdx.val 3) (htTreeAddr dec.treeIdx.val 3) r2 <;> simp [hf] at h3; exact h3.2.symm
            have hbgs : bgsVerifyF h dec (bgsSignUPathF h skSeed tIdx dec.uIdx.val)
                (fun ri =>
                  let ow := if h0' : ri.val = 0 then dec.uIdx.val else (dec.leaves6 ⟨ri.val - 1, by omega⟩).val
                  bgsSignRound6F h skSeed tIdx ri ow (dec.leaves6 ri).val (dec.cws6 ri))
                (bgsSignRound5F h skSeed tIdx (dec.leaves6 ⟨6, by decide⟩).val dec.leaf7.val dec.cw7) = rBgs := by
              unfold bgsVerifyF
              have hrounds : ∀ k ≤ 8,
                  bgsVerifyRoundsF h dec
                    (fun ri =>
                      let ow := if h0' : ri.val = 0 then dec.uIdx.val else (dec.leaves6 ⟨ri.val - 1, by omega⟩).val
                      bgsSignRound6F h skSeed tIdx ri ow (dec.leaves6 ri).val (dec.cws6 ri))
                    (bgsSignRound5F h skSeed tIdx (dec.leaves6 ⟨6, by decide⟩).val dec.leaf7.val dec.cw7) k =
                  if hk : k = 0 then (0#64, 0#64, 0#1)
                  else bgsRoundRootF h skSeed tIdx (8 - k)
                    (if h8 : 8 - k = 0 then dec.uIdx.val else (dec.leaves6 ⟨8 - k - 1, by omega⟩).val) := by
                intro k; induction k with
                | zero => intro _; simp [bgsVerifyRoundsF]
                | succ k ih =>
                  intro hk; have hk8 : k < 8 := by omega
                  unfold bgsVerifyRoundsF; rw [ih (by omega)]
                  by_cases hk0 : k = 0
                  · subst hk0
                    simp only [↓reduceDIte, show ¬ (1 = 0) by decide, show 8 - 1 = 7 by decide, show ¬ (7 = 0) by decide]
                    exact bgsVerifyRound5F_eq_of_lt h skSeed tIdx (dec.leaves6 ⟨6, by decide⟩).val dec.leaf7.val dec.leaf7.isLt dec.cw7
                  · simp only [hk0, hk8, ↓reduceDIte, show ¬ (k + 1 = 0) by omega, show 8 - (k + 1) = 7 - k by omega]
                    have hnr : bgsRoundRootF h skSeed tIdx (8 - k)
                          (if h8 : 8 - k = 0 then dec.uIdx.val else (dec.leaves6 ⟨8 - k - 1, by omega⟩).val) =
                        bgsNextRootsF h skSeed tIdx (7 - k) (dec.leaves6 ⟨7 - k, by omega⟩).val := by
                      unfold bgsNextRootsF; simp only [show 7 - k < 7 by omega, show ¬ (8 - k = 0) by omega, ↓reduceDIte, ↓reduceIte]
                      rw [show (⟨8 - k - 1, by omega⟩ : Fin 7) = ⟨7 - k, by omega⟩ from Fin.ext (by dsimp; omega),
                        show 8 - k = 7 - k + 1 by omega]
                    rw [hnr]
                    exact bgsVerifyRound6F_eq_of_lt h skSeed tIdx ⟨7 - k, by omega⟩ _ (dec.leaves6 ⟨7 - k, by omega⟩).val (dec.leaves6 _).isLt (dec.cws6 ⟨7 - k, by omega⟩)
              rw [hrounds 8 le_rfl]; simp only [show ¬ (8 = 0) by decide, Nat.sub_self, ↓reduceDIte]
              rw [bgsVerifyTopClimbF_eq h skSeed tIdx dec.uIdx.val dec.uIdx.isLt 4 le_rfl]
              have hdiv16 : dec.uIdx.val / 2 ^ 4 = 0 := Nat.div_eq_of_lt (show dec.uIdx.val < 2 ^ 4 from dec.uIdx.isLt)
              rw [hdiv16, Nat.sub_self]; rfl
            have hpk : xmssRootF h skSeed 3 (htTreeAddr dec.treeIdx.val 3) = unpackNode16 (v3KeygenF h sk) := by
              unfold v3KeygenF; rw [unpackNode16_packNode16]
              have hz : htTreeAddr dec.treeIdx.val 3 = 0#64 := by
                unfold htTreeAddr layerShift htH
                have hlt := dec.treeIdx.isLt
                have hd : dec.treeIdx.val / 2 ^ (28 + 9) = 0 := Nat.div_eq_of_lt (by unfold HT_TOTAL_TREES at hlt; omega)
                rw [hd]
              rw [hz]; rfl
            dsimp only
            rw [hctreq]
            refine ⟨hfts_spec.1, hbgs, ?_, ?_, ?_, ?_, hpk⟩
            · rw [← hr0]; exact v3VerifyHtLayerF_sign h skSeed dec.treeIdx ⟨0, by decide⟩ rBgs ls0 r0 h0
            · rw [← hr0, ← hr1]; exact v3VerifyHtLayerF_sign h skSeed dec.treeIdx ⟨1, by decide⟩ r0 ls1 r1 h1
            · rw [← hr1, ← hr2]; exact v3VerifyHtLayerF_sign h skSeed dec.treeIdx ⟨2, by decide⟩ r1 ls2 r2 h2
            · rw [← hr2, ← hr3]; exact v3VerifyHtLayerF_sign h skSeed dec.treeIdx ⟨3, by decide⟩ r2 ls3 r3 h3

theorem honest (h : Hash) (sk : SecretKey) (m : Message) (sig : Sig)
    (hs : v3SignStructF h sk m = some sig) (fit : CompactLifetime.Fits sig) :
    ∃ s, Wire.pack (encodeSig sig) = some s ∧
      evalWithAnswerFn h (expandWithRoot m s) = some (encodeSig sig, unpackNode16 (v3KeygenF h sk)) := by
  let w := encodeSig sig
  have packable : Counters.packable (longView w).raw := Lifetime.packable_of_fits sig fit
  obtain ⟨s, hpack, hrest⟩ := Wire.restoreWith_pack w packable
  refine ⟨s, hpack, ?_⟩
  have hparts : compactView s = Wire.packed (longView w) := by
    simp only [Wire.pack, if_pos packable, Option.some.injEq] at hpack
    rw [← hpack, Equiv.apply_symm_apply]
  have hu : usable (compactView s) := by
    by_contra hn; simp [Wire.restoreWith, hn] at hrest
  have hfts : Spec.findFtsCtrF h (Views.randomizer (longView w).lowNodes) m = some (longView w).f.toNat := by
    simpa only [Views.rand, Views.fts, w, decodeSig_encodeSig] using CompactLifetime.signed_fts hs
  have hscanF : evalWithAnswerFn h (ScanFts.scan m (Views.randomizer (compactView s).lowNodes)
      (8 * (compactView s).group.toNat) 7 0) = (Wire.cut 3 22 (longView w).f).1 := by
    rw [hparts]; exact scanFts_honest h m _ _ hfts
  set offF := (Wire.cut 3 22 (longView w).f).1
  set o0 : Fin 4 := ⟨(longView w).c0.toNat % 4, Nat.mod_lt _ (by decide)⟩
  set o1 : Fin 4 := ⟨(longView w).c1.toNat % 4, Nat.mod_lt _ (by decide)⟩
  set o2 : Fin 4 := ⟨(longView w).c2.toNat % 4, Nat.mod_lt _ (by decide)⟩
  set o3 : Fin 8 := ⟨(longView w).c3.toNat % 8, Nat.mod_lt _ (by decide)⟩
  have hwEq : longView.symm (rebuildWith (compactView s) offF o0 o1 o2 o3) = w := by
    simp only [Wire.restoreWith, if_pos hu, Option.some.injEq] at hrest
    exact hrest
  set raw := longView.symm (rebuild (compactView s) offF)
  have hsame := decodeSig_same_nonCtr (w1 := raw) (w2 := w)
    (by rw [← hwEq]; simp [raw, rebuild, rebuildWith])
    (by rw [← hwEq]; simp [raw, rebuild, rebuildWith])
    (by rw [← hwEq]; simp [raw, rebuild, rebuildWith])
    (by rw [← hwEq]; simp [raw, rebuild, rebuildWith])
    (by rw [← hwEq]; simp [raw, rebuild, rebuildWith])
  have hctrs := rebuildWith_ctrs_add (compactView s) hu offF o0 o1 o2 o3
  rw [hwEq] at hctrs
  have hdw : decodeSig w = sig := decodeSig_encodeSig sig
  rw [hdw] at hsame hctrs
  obtain ⟨hmsgOk, hbgs, hl0, hl1, hl2, hl3, hpk⟩ := signed_layers hs
  obtain ⟨hw0, hw1, hw2, hw3⟩ := CompactLifetime.signed_wots hs
  unfold expandWithRoot
  dsimp only
  rw [if_pos hu, evalWithAnswerFn_bind, hscanF]
  rw [evalWithAnswerFn_bind, eval_hashQuery, hsame.1, hsame.2.1, hmsgOk]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalWithAnswerFn_bind, (bgsVerifyO_spec h _ _).1]
  rw [hsame.2.2.1, hsame.2.2.2.1, hsame.2.2.2.2.1, hbgs]
  have e0 := htLayerO_honest h _ 0 ((decodeSig raw).ht 0) (sig.ht 0) _ _ o0.val
    (hsame.2.2.2.2.2.1 0) (hsame.2.2.2.2.2.2 0) hctrs.1.symm (by have := o0.isLt; simp [wotsMaxOff]; omega) hw0 hl0
  have e1 := htLayerO_honest h _ 1 ((decodeSig raw).ht 1) (sig.ht 1) _ _ o1.val
    (hsame.2.2.2.2.2.1 1) (hsame.2.2.2.2.2.2 1) hctrs.2.1.symm (by have := o1.isLt; simp [wotsMaxOff]; omega) hw1 hl1
  have e2 := htLayerO_honest h _ 2 ((decodeSig raw).ht 2) (sig.ht 2) _ _ o2.val
    (hsame.2.2.2.2.2.1 2) (hsame.2.2.2.2.2.2 2) hctrs.2.2.1.symm (by have := o2.isLt; simp [wotsMaxOff]; omega) hw2 hl2
  have e3 := htLayerO_honest h _ 3 ((decodeSig raw).ht 3) (sig.ht 3) _ _ o3.val
    (hsame.2.2.2.2.2.1 3) (hsame.2.2.2.2.2.2 3) hctrs.2.2.2.symm (by have := o3.isLt; simp [wotsMaxOff]; omega) hw3 hl3
  rw [e0]; dsimp only
  rw [evalWithAnswerFn_bind, e1]; dsimp only
  rw [evalWithAnswerFn_bind, e2]; dsimp only
  rw [evalWithAnswerFn_bind, e3]; dsimp only
  rw [dif_pos o0.isLt, dif_pos o1.isLt, dif_pos o2.isLt, dif_pos o3.isLt, evalWithAnswerFn_pure, hwEq, hpk]

end ShrincsGolfCandidate.V3.Compact2942.Recover
#print axioms ShrincsGolfCandidate.V3.Compact2942.Recover.expandWithRoot_inv
#print axioms ShrincsGolfCandidate.V3.Compact2942.Recover.expandWithRoot_root
#print axioms ShrincsGolfCandidate.V3.Compact2942.Recover.honest

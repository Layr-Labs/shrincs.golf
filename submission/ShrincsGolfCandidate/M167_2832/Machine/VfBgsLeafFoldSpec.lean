import ShrincsGolfCandidate.M167_2832.Scheme

/-!
# `M167_2832` Leaf fold: verification rounds in machine order (`VfBgsLeafFoldSpec.lean`)

With the leaf fold, `bgs_verify` re-associates the BGS rounds: machine iteration `ri` runs the
climb of round `ri` (leaf node given in `s2..s4`; round `11` computes its own leaf), the depth-0
guards, and then, instead of a root merge, the kind-4 leaf hash of round `ri - 1` from the end
pair (`pr_tweak` stub); round `0` keeps its root merge (`merkleNodeOf`). This file defines that
order (`lfClimbM`, `lfRoundM`, `lfRoundsM`) and proves it equal to the specification
(`bgsVerifyRoundsM` followed by the round-0 merge of `bgsVerifyFtsM`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfBgsLeafFoldSpec

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.Scheme

/-- Kind-4 leaf of round `r ≤ 10` from the child end pair `e`. -/
def lfLeafM (gd : GoodDigest) (r : Nat) (e : Node × Node) : OracleComp HashSpec Node := do
  let ans ← hQuery (wireBgsLeafGL gd.posNat r (gd.owner r) (gd.leaf r) e.1 e.2)
  pure (chainNodeOf ans)

/-- Round-0 root merge of `bgsVerifyFtsM`. -/
def lfRoot0M (gd : GoodDigest) (e : Node × Node) : OracleComp HashSpec Node := do
  let r0 ← hQuery (wireBgsNode gd.posNat 0 (gd.owner 0) 0 0 e.1 e.2)
  pure (merkleNodeOf r0)

/-- Owner-tree climb of round `ri` as the machine runs it: identical to `bgsVerifyOwnerClimbM`
    except that at depth `0` of a round `ri ≠ 0` the merge is replaced by the leaf of round `ri - 1`. -/
def lfClimbM (gd : GoodDigest) (ri L : Nat) (eds : List Node) (ds : List Nat) :
    Nat → Nat → Nat → Node → OracleComp HashSpec Node
  | 0, _, _, cur => pure cur
  | rem + 1, k, idx, cur => do
      let d := L - 1 - k
      let cap := bgsRoundCap ri d
      let ed := ds.getD d 0
      let gCur ← bgsGuardChainM gd.posNat ri (gd.owner ri) d idx 0 cap cur
      let gSib ← bgsGuardChainM gd.posNat ri (gd.owner ri) d (idx ^^^ 1) (cap - ed) ed (eds.getD d 0)
      let left := if idx % 2 = 0 then gCur else gSib
      let right := if idx % 2 = 0 then gSib else gCur
      let nxt ← if ri ≠ 0 ∧ d = 0 then lfLeafM gd (ri - 1) (left, right) else do
        let mh ← hQuery (wireBgsNode gd.posNat ri (gd.owner ri) d (idx / 2) left right)
        pure (if ri = 0 ∧ d = 0 then merkleNodeOf mh else chainNodeOf mh)
      lfClimbM gd ri L eds ds rem (k + 1) (idx / 2) nxt

/-- Machine iteration `ri`: leaf (round `11`: guard chain from `step1`; else the carried node `cur`),
    then `lfClimbM` over all `L` levels. -/
def lfRoundM (gd : GoodDigest) (p : ParsedSig) (ri : Nat) (cur : Node) : OracleComp HashSpec Node := do
  let L := bgsRoundL ri
  let ds := gd.roundDigits ri
  let lf := gd.leaf ri
  let eds := sliceChains p (bgsRoundEdgeOff ri) L
  let leafNd ←
    if ri = 11 then
      bgsGuardChainM gd.posNat 11 (gd.owner ri) 2 lf (capL 2 - ds.getD 2 0) (ds.getD 2 0) (p.step1 ⟨0, by decide⟩)
    else pure cur
  lfClimbM gd ri L eds ds L 0 lf leafNd

/-- Machine iterations `rem - 1` down to `0`. -/
def lfRoundsM (gd : GoodDigest) (p : ParsedSig) : Nat → Node → OracleComp HashSpec Node
  | 0, cur => pure cur
  | rem + 1, cur => do
      let nxt ← lfRoundM gd p rem cur
      lfRoundsM gd p rem nxt

/-- Spec round `ri` after its leaf: climb `L - 1` levels, then the depth-0 guards (end pair). -/
def lfTailM (gd : GoodDigest) (p : ParsedSig) (ri : Nat) (x : Node) : OracleComp HashSpec (Node × Node) := do
  let L := bgsRoundL ri
  let ds := gd.roundDigits ri
  let lf := gd.leaf ri
  let eds := sliceChains p (bgsRoundEdgeOff ri) L
  let top1 ← bgsVerifyOwnerClimbM gd.posNat ri (gd.owner ri) L eds ds (L - 1) 0 lf x
  bgsVerifyTopM gd.posNat ri (gd.owner ri) eds ds (lf / 2 ^ (L - 1)) top1

/-- What closes machine iteration `ri`. -/
def lfCloseM (gd : GoodDigest) (ri : Nat) (e : Node × Node) : OracleComp HashSpec Node :=
  if ri = 0 then lfRoot0M gd e else lfLeafM gd (ri - 1) e

/-- The climb in machine form = spec climb of `rem` levels, depth-0 guards, then the closing hash
    (generic in the node index; the round-0 merge still carries `idx / 2 ^ rem / 2`). -/
theorem lfClimbM_split (gd : GoodDigest) (ri L : Nat) (eds : List Node) (ds : List Nat) :
    ∀ rem k idx (cur : Node), k + rem + 1 = L →
      lfClimbM gd ri L eds ds (rem + 1) k idx cur =
        (do
          let t ← bgsVerifyOwnerClimbM gd.posNat ri (gd.owner ri) L eds ds rem k idx cur
          let e ← bgsVerifyTopM gd.posNat ri (gd.owner ri) eds ds (idx / 2 ^ rem) t
          if ri = 0 then do
            let mh ← hQuery (wireBgsNode gd.posNat 0 (gd.owner 0) 0 (idx / 2 ^ rem / 2) e.1 e.2)
            pure (merkleNodeOf mh)
          else lfLeafM gd (ri - 1) e) := by
  intro rem
  induction rem with
  | zero =>
    intro k idx cur hk
    have hd : L - 1 - k = 0 := by omega
    simp only [lfClimbM, bgsVerifyOwnerClimbM, bgsVerifyTopM, hd, pure_bind, bind_assoc, Nat.pow_zero,
      Nat.div_one]
    refine congrArg (fun f => _ >>= f) (funext fun gCur => ?_)
    refine congrArg (fun f => _ >>= f) (funext fun gSib => ?_)
    by_cases h0 : ri = 0
    · subst h0
      by_cases hev : idx % 2 = 0 <;> simp [hev, bind_assoc]
    · by_cases hev : idx % 2 = 0 <;> simp [h0, hev, bind_assoc]
  | succ rem ih =>
    intro k idx cur hk
    have hd : L - 1 - k ≠ 0 := by omega
    have hdiv : idx / 2 / 2 ^ rem = idx / 2 ^ (rem + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    have ih' := ih (k + 1) (idx / 2)
    simp only [hdiv] at ih'
    simp only [lfClimbM, bgsVerifyOwnerClimbM, hd, and_false, if_false, bind_assoc, pure_bind]
    refine congrArg (fun f => _ >>= f) (funext fun gCur => ?_)
    refine congrArg (fun f => _ >>= f) (funext fun gSib => ?_)
    refine congrArg (fun f => _ >>= f) (funext fun mh => ?_)
    exact ih' _ (by omega)

/-- Machine iteration `ri ≤ 10` = spec tail of round `ri`, then its closing hash. -/
theorem lfRoundM_eq (gd : GoodDigest) (p : ParsedSig) (ri : Nat) (hri : ri ≠ 11)
    (h0 : ri = 0 → gd.leaf 0 < 16) (cur : Node) :
    lfRoundM gd p ri cur = (do let e ← lfTailM gd p ri cur; lfCloseM gd ri e) := by
  have hL : bgsRoundL ri = 4 := by simp [bgsRoundL, hri]
  simp only [lfRoundM, hri, if_false, pure_bind, lfTailM, hL]
  rw [show (4 : Nat) = 0 + 3 + 1 from rfl, lfClimbM_split gd ri _ _ _ 3 0 (gd.leaf ri) cur rfl]
  simp only [bind_assoc]
  refine congrArg (fun f => _ >>= f) (funext fun t => ?_)
  refine congrArg (fun f => _ >>= f) (funext fun e => ?_)
  by_cases hz : ri = 0
  · subst hz
    have hq : gd.leaf 0 / 2 ^ 3 / 2 = 0 := by have := h0 rfl; omega
    have hq8 : gd.leaf 0 / 8 / 2 = 0 := by have := h0 rfl; omega
    simp [lfCloseM, lfRoot0M, hq, hq8]
  · simp [lfCloseM, hz]

/-- Machine iteration `11` = its leaf, the spec tail of round `11`, then the leaf of round `10`. -/
theorem lfRoundM_eq_11 (gd : GoodDigest) (p : ParsedSig) (cur : Node) :
    lfRoundM gd p 11 cur =
      (do
        let leafNd ← bgsGuardChainM gd.posNat 11 (gd.owner 11) 2 (gd.leaf 11)
          (capL 2 - (gd.roundDigits 11).getD 2 0) ((gd.roundDigits 11).getD 2 0) (p.step1 ⟨0, by decide⟩)
        let e ← lfTailM gd p 11 leafNd
        lfLeafM gd 10 e) := by
  have hL : bgsRoundL 11 = 2 := rfl
  simp only [lfRoundM, if_true, lfTailM, hL]
  refine congrArg (fun f => _ >>= f) (funext fun leafNd => ?_)
  rw [show (2 : Nat) = 0 + 1 + 1 from rfl, lfClimbM_split gd 11 _ _ _ 1 0 (gd.leaf 11) leafNd rfl]
  simp [bind_assoc]

/-- Spec round `ri ≤ 10` = its leaf from the child pair, then its tail. -/
theorem bgsVerifyRoundM_eq (gd : GoodDigest) (p : ParsedSig) (ri : Nat) (hri : ri ≠ 11) (child : Node × Node) :
    bgsVerifyRoundM gd p ri child = (do let x ← lfLeafM gd ri child; lfTailM gd p ri x) := by
  simp [bgsVerifyRoundM, lfLeafM, lfTailM, hri, bind_assoc]

/-- Rounds `k..0` in spec order, closed by the round-0 merge, = machine iterations `k..0`. -/
theorem lfRounds_eq (gd : GoodDigest) (p : ParsedSig) (h0 : gd.leaf 0 < 16) :
    ∀ k, k ≤ 10 → ∀ x : Node,
      (do let e ← lfTailM gd p k x
          let e' ← bgsVerifyRoundsM gd p k e
          lfRoot0M gd e') = lfRoundsM gd p (k + 1) x := by
  intro k
  induction k with
  | zero =>
    intro _ x
    simp only [bgsVerifyRoundsM, pure_bind, lfRoundsM, bind_pure]
    rw [lfRoundM_eq gd p 0 (by decide) (fun _ => h0)]
    simp [lfCloseM]
  | succ k ih =>
    intro hk x
    have ih' := ih (by omega)
    simp only [bgsVerifyRoundsM, bind_assoc]
    conv => rhs; rw [lfRoundsM, lfRoundM_eq gd p (k + 1) (by omega) (fun h => absurd h (by omega))]
    simp only [bind_assoc, lfCloseM, Nat.add_sub_cancel, Nat.succ_ne_zero, if_false]
    refine congrArg (fun f => _ >>= f) (funext fun e => ?_)
    rw [bgsVerifyRoundM_eq gd p k (by omega)]
    simp only [bind_assoc]
    refine congrArg (fun f => _ >>= f) (funext fun l => ?_)
    rw [← ih' l]

/-- Spec round `11` = its guard-chain leaf, then its tail. -/
theorem bgsVerifyRoundM_11 (gd : GoodDigest) (p : ParsedSig) (child : Node × Node) :
    bgsVerifyRoundM gd p 11 child =
      (do
        let leafNd ← bgsGuardChainM gd.posNat 11 (gd.owner 11) 2 (gd.leaf 11)
          (capL 2 - (gd.roundDigits 11).getD 2 0) ((gd.roundDigits 11).getD 2 0) (p.step1 ⟨0, by decide⟩)
        lfTailM gd p 11 leafNd) := by
  first
    | rfl
    | simp [bgsVerifyRoundM, lfTailM]

/-- Main equation: all 12 spec rounds plus the round-0 merge = the 12 machine iterations. -/
theorem bgsVerifyRounds_root0_eq (gd : GoodDigest) (p : ParsedSig) (h0 : gd.leaf 0 < 16) :
    (do let e ← bgsVerifyRoundsM gd p 12 (0, 0); lfRoot0M gd e) = lfRoundsM gd p 12 0 := by
  have h10 := lfRounds_eq gd p h0 10 le_rfl
  have h12 : bgsVerifyRoundsM gd p 12 (0, 0) =
      bgsVerifyRoundM gd p 11 (0, 0) >>= bgsVerifyRoundsM gd p 11 := rfl
  have h11 : ∀ c, bgsVerifyRoundsM gd p 11 c = bgsVerifyRoundM gd p 10 c >>= bgsVerifyRoundsM gd p 10 :=
    fun _ => rfl
  have hl12 : lfRoundsM gd p 12 0 = lfRoundM gd p 11 0 >>= lfRoundsM gd p 11 := rfl
  rw [h12, hl12, lfRoundM_eq_11, bgsVerifyRoundM_11]
  simp only [bind_assoc]
  refine congrArg (fun f => _ >>= f) (funext fun leafNd => ?_)
  refine congrArg (fun f => _ >>= f) (funext fun e => ?_)
  rw [h11, bgsVerifyRoundM_eq gd p 10 (by decide)]
  simp only [bind_assoc]
  refine congrArg (fun f => _ >>= f) (funext fun l => ?_)
  rw [← h10 l]

/-- `bgsVerifyFtsM` with its 12 rounds and round-0 merge in machine order. -/
theorem bgsVerifyFtsM_eq_lf (gd : GoodDigest) (p : ParsedSig) (h0 : gd.leaf 0 < 16) :
    bgsVerifyFtsM gd p =
      (do
        let owner0Root ← lfRoundsM gd p 12 0
        let curM ← bgsVerifyMerkleM gd.posNat 0 gd.uInit.val (sliceMerkle p 0 (BGS_U_LOG - 1)) owner0Root
        let topSib := p.merkle ⟨BGS_U_LOG - 1, by decide⟩
        let uTopBit := (gd.uInit.val / 2 ^ (BGS_U_LOG - 1)) % 2
        pure (if uTopBit = 0 then (curM, topSib) else (topSib, curM))) := by
  rw [← bgsVerifyRounds_root0_eq gd p h0]
  simp [bgsVerifyFtsM, lfRoot0M, bind_assoc]

end ShrincsGolfCandidate.M167_2832.Machine.VfBgsLeafFoldSpec

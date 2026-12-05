import ShrincsGolf
import ShrincsGolfCandidate.R2a.Digits
import ShrincsGolfCandidate.R2a.DigitsCarry
import ShrincsGolfCandidate.R2a.BgsCode
import ShrincsGolfCandidate.R2a.Requests

/-!
# R2a functional specification (S = 2,921 B: radix-5 nodes, raw 256-bit internal roots, B1 carry, N3 = 448, 112-bit salt)

Pure deterministic specification (`v3KeygenF`, `v3SignStructF`, `v3VerifyStructF`),
exact 2,944-byte wire bijection (`Sig ≃ Bytes 2944`), compression budget bound function
(`signCompBoundF`), and deterministic correctness (`v3_correct_det`).
-/

namespace ShrincsGolfCandidate.R2a.Spec

open ShrincsGolf OracleComp BigOperators
open ShrincsGolfCandidate.R2a.Digits ShrincsGolfCandidate.R2a.BgsCode ShrincsGolfCandidate.R2a.Requests

/-! ### R2a signature structure (the 2,923-byte wire codec lives in its own file) -/

/-- One `L = 6` BGS-CC round signature (rounds `0..6`): leaf guard + 6 edge siblings (`d = 5..0`), 129-bit. -/
structure BgsRound6Sig where
  guard : Node129
  edges : Fin 6 → Node129
  deriving DecidableEq

/-- Round 7 (`L = 5`) BGS-CC signature: leaf guard + 5 edge siblings (`d = 4..0`), 129-bit. -/
structure BgsRound5Sig where
  guard : Node129
  edges : Fin 5 → Node129
  deriving DecidableEq

/-- One hypertree layer signature (layer `l ∈ Fin 4`): 129-bit WOTS chains + 128-bit XMSS auth + counter. -/
structure HtLayerSig (l : Fin 4) where
  wots : Fin (htL l) → Node129
  auth : Fin (htH l) → Node
  ctr  : BitVec (htCtrBits l)
  deriving DecidableEq

/-- Structured representation of an R2a signature (`R`, 4 u-path nodes, 55 BGS chain nodes, 85 WOTS chain
nodes, 37 auth nodes, 4 hypertree counters and the 17 salt bits of the counter field). -/
structure Sig where
  rand   : Node
  uPath  : Fin 4 → Node
  bgs6   : Fin 7 → BgsRound6Sig
  bgs7   : BgsRound5Sig
  ht     : (l : Fin 4) → HtLayerSig l
  ctrFts : BitVec 17
  deriving DecidableEq

/-- Pack `k` 1-bit flags into a `BitVec k` (`bit i = f i`). -/
def packBits (k : Nat) (f : Fin k → BitVec 1) : BitVec k :=
  BitVec.ofNat k (∑ i : Fin k, (f i).toNat * 2 ^ i.val)

private theorem sum_bit1_lt (k : Nat) (f : Fin k → BitVec 1) :
    (∑ i : Fin k, (f i).toNat * 2 ^ i.val) < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 := ih (fun i => f i.castSucc)
    have h2 : (f (Fin.last k)).toNat ≤ 1 := Nat.lt_succ_iff.mp (f (Fin.last k)).isLt
    have h3 : (f (Fin.last k)).toNat * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ h2
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega

theorem extractBit_packBits {k : Nat} (f : Fin k → BitVec 1) (j : Fin k) :
    (packBits k f).extractLsb' j.val 1 = f j := by
  apply BitVec.eq_of_toNat_eq
  simp only [packBits, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (sum_bit1_lt k f)]
  have hsplit :
      (∑ i : Fin k, (f i).toNat * 2 ^ i.val) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), (f i).toNat * 2 ^ i.val) +
      (f j).toNat * 2 ^ j.val +
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), (f i).toNat * 2 ^ i.val) := by
    have hdisj1 : Disjoint (Finset.univ.filter (fun i : Fin k => i.val < j.val)) {j} := by
      simp [Finset.disjoint_singleton_right]
    have hdisj2 : Disjoint ((Finset.univ.filter (fun i : Fin k => i.val < j.val)) ∪ {j})
        (Finset.univ.filter (fun i : Fin k => j.val < i.val)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hx1 hx2
      rcases hx1 with hlt' | rfl <;> omega
    have hunion :
        ((Finset.univ.filter (fun i : Fin k => i.val < j.val)) ∪ {j}) ∪
        (Finset.univ.filter (fun i : Fin k => j.val < i.val)) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, iff_true]
      rcases lt_trichotomy x.val j.val with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Fin.ext h))
      · exact Or.inr h
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
  have hlow :
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), (f i).toNat * 2 ^ i.val) <
      2 ^ j.val := by
    have hbij :
        (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), (f i).toNat * 2 ^ i.val) =
        ∑ i : Fin j.val, (f ⟨i.val, by omega⟩).toNat * 2 ^ i.val := by
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin j.val => x.val) h)
      · intro i _
        exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij]
    exact sum_bit1_lt j.val (fun i => f ⟨i.val, by omega⟩)
  have hhigh :
      ∃ q, (∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), (f i).toNat * 2 ^ i.val) =
        q * 2 ^ (j.val + 1) := by
    refine ⟨∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val),
      (f i).toNat * 2 ^ (i.val - (j.val + 1)), ?_⟩
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : j.val + 1 ≤ i.val := (Finset.mem_filter.mp hi).2
    rw [mul_assoc, ← pow_add]
    congr 2; omega
  obtain ⟨q, hq⟩ := hhigh
  rw [hsplit, hq]
  set lo := ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), (f i).toNat * 2 ^ i.val
  have hpow1 : 2 ^ (j.val + 1) = 2 * 2 ^ j.val := by rw [pow_succ, mul_comm]
  rw [hpow1]
  have hrew : lo + (f j).toNat * 2 ^ j.val + q * (2 * 2 ^ j.val) =
      lo + ((f j).toNat + q * 2) * 2 ^ j.val := by ring
  rw [hrew, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt hlow, Nat.zero_add, pow_one, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (f j).isLt]

theorem packBits_extractBit {k : Nat} (v : BitVec k) :
    packBits k (fun i : Fin k => v.extractLsb' i.val 1) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h1 := extractBit_packBits (fun i : Fin k => v.extractLsb' i.val 1) ⟨j, hj⟩
  have h2 := congrArg (fun x : BitVec 1 => x.getLsbD 0) h1
  simpa only [BitVec.getLsbD_extractLsb', Nat.zero_lt_one, decide_true, Bool.true_and,
    Nat.add_zero] using h2

/-! ### Pure Functional 129-bit BGS-CC Specification (`6c × 7 + 5e × 1`, `u = 4, g = 0`) -/

def bgsGuardChainF (h : Hash) (ri ow lf : Nat) (treeIdx : BitVec 64)
    (node : Node129) (start : Nat) : Nat → Node129
  | 0 => node
  | steps + 1 =>
    let nxt := loNode129 (h (reqBgsGuard ri ow lf start treeIdx node))
    bgsGuardChainF h ri ow lf treeIdx nxt (start + 1) steps

theorem bgsGuardChainF_add (h : Hash) (ri ow lf : Nat) (treeIdx : BitVec 64)
    (node : Node129) (start a b : Nat) :
    bgsGuardChainF h ri ow lf treeIdx (bgsGuardChainF h ri ow lf treeIdx node start a) (start + a) b =
    bgsGuardChainF h ri ow lf treeIdx node start (a + b) := by
  induction a generalizing node start with
  | zero => simp [bgsGuardChainF]
  | succ a ih =>
    simp only [bgsGuardChainF, Nat.succ_add]
    have heq : start + (a + 1) = (start + 1) + a := by omega
    rw [heq]; exact ih _ (start + 1)

def bgsEdgeChainF (h : Hash) (ri ow d idx : Nat) (treeIdx : BitVec 64)
    (node : Node129) (start : Nat) : Nat → Node129
  | 0 => node
  | steps + 1 =>
    let nxt := loNode129 (h (reqBgsEdge ri ow d idx start treeIdx node))
    bgsEdgeChainF h ri ow d idx treeIdx nxt (start + 1) steps

theorem bgsEdgeChainF_add (h : Hash) (ri ow d idx : Nat) (treeIdx : BitVec 64)
    (node : Node129) (start a b : Nat) :
    bgsEdgeChainF h ri ow d idx treeIdx (bgsEdgeChainF h ri ow d idx treeIdx node start a) (start + a) b =
    bgsEdgeChainF h ri ow d idx treeIdx node start (a + b) := by
  induction a generalizing node start with
  | zero => simp [bgsEdgeChainF]
  | succ a ih =>
    simp only [bgsEdgeChainF, Nat.succ_add]
    have heq : start + (a + 1) = (start + 1) + a := by omega
    rw [heq]; exact ih _ (start + 1)

/-- 129-bit BGS secret leaf (1 `PRF_BGS` per leaf!). -/
def bgsSkLeafF (h : Hash) (skSeed : Node) (treeIdx : BitVec 64) (ri ow lf : Nat) : Node129 :=
  loNode129 (h (reqPrfBgs ri ow lf treeIdx skSeed))

/-- Round depth `L(ri)`: `6` for `ri < 7`, `5` for `ri = 7`. -/
def bgsDepth (ri : Nat) : Nat := if ri = 7 then 5 else 6

/-- Round edge/guard chain length `c(ri, d)`. -/
def bgsCAt (ri d : Nat) : Nat :=
  if ri = 7 then
    if h : d < 6 then bgsC5 ⟨d, h⟩ else 0
  else
    if h : d < 7 then bgsC6 ⟨d, h⟩ else 0

/-- 129-bit node in owner tree `(ri, ow)` at depth `d` (`d = bgsDepth ri` is leaves, `d = 0` is owner root). -/
def bgsOwnerNodeF (h : Hash) (skSeed : Node) (treeIdx : BitVec 64)
    (ri ow : Nat) (nextRoots : Nat → Node129) : (d : Nat) → (idx : Nat) → Node129
  | d, p =>
    let L := bgsDepth ri
    if _heq : d = L then
      let sk := bgsSkLeafF h skSeed treeIdx ri ow p
      let gEnd := bgsGuardChainF h ri ow p treeIdx sk 0 (bgsCAt ri L)
      loNode129 (h (reqBgsLeaf ri ow p treeIdx gEnd (nextRoots p)))
    else if hd : d < L then
      let cd := bgsCAt ri d
      let leftRaw := bgsOwnerNodeF h skSeed treeIdx ri ow nextRoots (d + 1) (2 * p)
      let rightRaw := bgsOwnerNodeF h skSeed treeIdx ri ow nextRoots (d + 1) (2 * p + 1)
      let leftEnd := bgsEdgeChainF h ri ow d (2 * p) treeIdx leftRaw 0 cd
      let rightEnd := bgsEdgeChainF h ri ow d (2 * p + 1) treeIdx rightRaw 0 cd
      loNode129 (h (reqBgsMerge ri ow d p treeIdx leftEnd rightEnd))
    else (0#64, 0#64, 0#1)
termination_by d => bgsDepth ri - d

/-- 129-bit owner roots of round `ri` (`ri = 7` down to `0`). -/
def bgsRoundRootF (h : Hash) (skSeed : Node) (treeIdx : BitVec 64) : (ri : Nat) → (ow : Nat) → Node129
  | ri, ow =>
    let nextRoots : Nat → Node129 :=
      if _hlt : ri < 7 then fun lf => bgsRoundRootF h skSeed treeIdx (ri + 1) lf
      else fun _ => (0#64, 0#64, 0#1)
    bgsOwnerNodeF h skSeed treeIdx ri ow nextRoots 0 0
termination_by ri => 7 - ri

def bgsNextRootsF (h : Hash) (skSeed : Node) (treeIdx : BitVec 64) (ri : Nat) : Nat → Node129 :=
  if ri < 7 then fun lf => bgsRoundRootF h skSeed treeIdx (ri + 1) lf
  else fun _ => (0#64, 0#64, 0#1)

theorem bgsRoundRootF_eq (h : Hash) (skSeed : Node) (treeIdx : BitVec 64) (ri ow : Nat) :
    bgsRoundRootF h skSeed treeIdx ri ow =
      bgsOwnerNodeF h skSeed treeIdx ri ow (bgsNextRootsF h skSeed treeIdx ri) 0 0 := by
  unfold bgsNextRootsF
  rw [bgsRoundRootF]
  simp only [dite_eq_ite]

/-- BGS top 4-level binary Merkle tree over the 16 round-0 owner roots (`lvl = 4` leaves = low 128b, `lvl = 0` root). -/
def bgsTopNodeF (h : Hash) (skSeed : Node) (treeIdx : BitVec 64) : (lvl : Nat) → (idx : Nat) → Node
  | 4, ow => chainToMerkle (bgsRoundRootF h skSeed treeIdx 0 ow)
  | lvl, p =>
    if lvl < 4 then
      let l := bgsTopNodeF h skSeed treeIdx (lvl + 1) (2 * p)
      let r := bgsTopNodeF h skSeed treeIdx (lvl + 1) (2 * p + 1)
      loNode (h (reqBgsTopMerge lvl p treeIdx l r))
    else (0#64, 0#64)
termination_by lvl => 4 - lvl

/-- R2a: the BGS root is the raw 256-bit answer of the u-tree's top merge. -/
def bgsRootF (h : Hash) (skSeed : Node) (treeIdx : BitVec 64) : BitVec 256 :=
  h (reqBgsTopMerge 0 0 treeIdx (bgsTopNodeF h skSeed treeIdx 1 0) (bgsTopNodeF h skSeed treeIdx 1 1))

def bgsSignRound6F (h : Hash) (skSeed : Node) (treeIdx : BitVec 64)
    (ri : Fin 7) (ow lf : Nat) (cw : Fin 7640) : BgsRound6Sig :=
  let e := unrankCw6 cw
  let nr := bgsNextRootsF h skSeed treeIdx ri.val
  let sk := bgsSkLeafF h skSeed treeIdx ri.val ow lf
  { guard := bgsGuardChainF h ri.val ow lf treeIdx sk 0 (11 - e ⟨6, by decide⟩)
    edges := fun j =>
      let d := 5 - j.val
      let cd := bgsC6 ⟨d, by omega⟩
      let sibIdx := (lf / 2 ^ (5 - d)) ^^^ 1
      let sibRaw := bgsOwnerNodeF h skSeed treeIdx ri.val ow nr (d + 1) sibIdx
      bgsEdgeChainF h ri.val ow d sibIdx treeIdx sibRaw 0 (cd - e ⟨d, by omega⟩) }

def bgsSignRound5F (h : Hash) (skSeed : Node) (treeIdx : BitVec 64)
    (ow lf : Nat) (cw : Fin 3150) : BgsRound5Sig :=
  let e := unrankCw5 cw
  let nr := bgsNextRootsF h skSeed treeIdx 7
  let sk := bgsSkLeafF h skSeed treeIdx 7 ow lf
  { guard := bgsGuardChainF h 7 ow lf treeIdx sk 0 (13 - e ⟨5, by decide⟩)
    edges := fun j =>
      let d := 4 - j.val
      let cd := bgsC5 ⟨d, by omega⟩
      let sibIdx := (lf / 2 ^ (4 - d)) ^^^ 1
      let sibRaw := bgsOwnerNodeF h skSeed treeIdx 7 ow nr (d + 1) sibIdx
      bgsEdgeChainF h 7 ow d sibIdx treeIdx sibRaw 0 (cd - e ⟨d, by omega⟩) }

def bgsSignUPathF (h : Hash) (skSeed : Node) (treeIdx : BitVec 64) (uIdx : Nat) : Fin 4 → Node :=
  fun k =>
    let lvl := 3 - k.val
    bgsTopNodeF h skSeed treeIdx (lvl + 1) ((uIdx / 2 ^ k.val) ^^^ 1)

/-- BGS verify climb for a round `ri < 7` (`L = 6`). -/
def bgsVerifyClimbEdge6F (h : Hash) (treeIdx : BitVec 64) (ri : Fin 7) (ow lf : Nat)
    (e : Fin 7 → Nat) (rsig : BgsRound6Sig) (leafNode : Node129) : (k : Nat) → Node129
  | 0 => leafNode
  | k + 1 =>
    let cur := bgsVerifyClimbEdge6F h treeIdx ri ow lf e rsig leafNode k
    if hk : k < 6 then
      let d := 5 - k
      let cd := bgsC6 ⟨d, by omega⟩
      let myIdx := lf / 2 ^ k
      let sibIdx := myIdx ^^^ 1
      let pathEnd := bgsEdgeChainF h ri.val ow d myIdx treeIdx cur 0 cd
      let sibNode := rsig.edges ⟨k, hk⟩
      let ed := e ⟨d, by omega⟩
      let sibEnd := bgsEdgeChainF h ri.val ow d sibIdx treeIdx sibNode (cd - ed) ed
      let left := if myIdx % 2 = 0 then pathEnd else sibEnd
      let right := if myIdx % 2 = 0 then sibEnd else pathEnd
      loNode129 (h (reqBgsMerge ri.val ow d (myIdx / 2) treeIdx left right))
    else cur

def bgsVerifyRound6F (h : Hash) (treeIdx : BitVec 64) (ri : Fin 7) (ow lf : Nat)
    (cw : Fin 7640) (rsig : BgsRound6Sig) (childRoot : Node129) : Node129 :=
  let e := unrankCw6 cw
  let e6 := e ⟨6, by decide⟩
  let g11 := bgsGuardChainF h ri.val ow lf treeIdx rsig.guard (11 - e6) e6
  let leafNode := loNode129 (h (reqBgsLeaf ri.val ow lf treeIdx g11 childRoot))
  bgsVerifyClimbEdge6F h treeIdx ri ow lf e rsig leafNode 6

/-- BGS verify climb for round `7` (`L = 5`). -/
def bgsVerifyClimbEdge5F (h : Hash) (treeIdx : BitVec 64) (ow lf : Nat)
    (e : Fin 6 → Nat) (rsig : BgsRound5Sig) (leafNode : Node129) : (k : Nat) → Node129
  | 0 => leafNode
  | k + 1 =>
    let cur := bgsVerifyClimbEdge5F h treeIdx ow lf e rsig leafNode k
    if hk : k < 5 then
      let d := 4 - k
      let cd := bgsC5 ⟨d, by omega⟩
      let myIdx := lf / 2 ^ k
      let sibIdx := myIdx ^^^ 1
      let pathEnd := bgsEdgeChainF h 7 ow d myIdx treeIdx cur 0 cd
      let sibNode := rsig.edges ⟨k, hk⟩
      let ed := e ⟨d, by omega⟩
      let sibEnd := bgsEdgeChainF h 7 ow d sibIdx treeIdx sibNode (cd - ed) ed
      let left := if myIdx % 2 = 0 then pathEnd else sibEnd
      let right := if myIdx % 2 = 0 then sibEnd else pathEnd
      loNode129 (h (reqBgsMerge 7 ow d (myIdx / 2) treeIdx left right))
    else cur

def bgsVerifyRound5F (h : Hash) (treeIdx : BitVec 64) (ow lf : Nat)
    (cw : Fin 3150) (rsig : BgsRound5Sig) (childRoot : Node129) : Node129 :=
  let e := unrankCw5 cw
  let e5 := e ⟨5, by decide⟩
  let g13 := bgsGuardChainF h 7 ow lf treeIdx rsig.guard (13 - e5) e5
  let leafNode := loNode129 (h (reqBgsLeaf 7 ow lf treeIdx g13 childRoot))
  bgsVerifyClimbEdge5F h treeIdx ow lf e rsig leafNode 5

def bgsVerifyRoundsF (h : Hash) (dec : HMsgDecoded)
    (bgs6 : Fin 7 → BgsRound6Sig) (bgs7 : BgsRound5Sig) : (k : Nat) → Node129
  | 0 => (0#64, 0#64, 0#1)
  | k + 1 =>
    let child := bgsVerifyRoundsF h dec bgs6 bgs7 k
    if hk0 : k = 0 then
      bgsVerifyRound5F h (BitVec.ofNat 64 dec.treeIdx.val) (dec.leaves6 ⟨6, by decide⟩).val
        dec.leaf7.val dec.cw7 bgs7 child
    else if hk : k < 8 then
      let ri : Fin 7 := ⟨7 - k, by omega⟩
      let ow := if h0 : ri.val = 0 then dec.uIdx.val else (dec.leaves6 ⟨ri.val - 1, by omega⟩).val
      bgsVerifyRound6F h (BitVec.ofNat 64 dec.treeIdx.val) ri ow
        (dec.leaves6 ri).val (dec.cws6 ri) (bgs6 ri) child
    else child

def bgsVerifyTopClimbF (h : Hash) (treeIdx : BitVec 64) (uIdx : Nat)
    (uPath : Fin 4 → Node) (r0Root : Node) : (k : Nat) → Node
  | 0 => r0Root
  | k + 1 =>
    let cur := bgsVerifyTopClimbF h treeIdx uIdx uPath r0Root k
    if hk : k < 4 then
      let lvl := 3 - k
      let idx := uIdx / 2 ^ k
      let sib := uPath ⟨k, hk⟩
      let left := if idx % 2 = 0 then cur else sib
      let right := if idx % 2 = 0 then sib else cur
      loNode (h (reqBgsTopMerge lvl (idx / 2) treeIdx left right))
    else cur

/-- R2a BGS verification: three Merkle levels of the u-path, then the raw top merge. -/
def bgsVerifyF (h : Hash) (dec : HMsgDecoded) (uPath : Fin 4 → Node)
    (bgs6 : Fin 7 → BgsRound6Sig) (bgs7 : BgsRound5Sig) : BitVec 256 :=
  let r0Root := chainToMerkle (bgsVerifyRoundsF h dec bgs6 bgs7 8)
  let tIdx := BitVec.ofNat 64 dec.treeIdx.val
  let cur := bgsVerifyTopClimbF h tIdx dec.uIdx.val uPath r0Root 3
  let idx := dec.uIdx.val / 2 ^ 3
  let sib := uPath ⟨3, by decide⟩
  let left := if idx % 2 = 0 then cur else sib
  let right := if idx % 2 = 0 then sib else cur
  h (reqBgsTopMerge 0 (idx / 2) tIdx left right)

/-! ### Pure Functional 4-Layer WOTS+C + Partial-Tree XMSS Hypertree (`N = [512, 1024, 512, 448]`) -/

def wotsChainF (h : Hash) (layer : Fin 4) (lf ch : Nat) (htTree : BitVec 64)
    (node : Node129) (start : Nat) : Nat → Node129
  | 0 => node
  | steps + 1 =>
    let nxt := loNode129 (h (reqWotsStep layer.val lf ch start htTree node))
    wotsChainF h layer lf ch htTree nxt (start + 1) steps

theorem wotsChainF_add (h : Hash) (layer : Fin 4) (lf ch : Nat) (htTree : BitVec 64)
    (node : Node129) (start a b : Nat) :
    wotsChainF h layer lf ch htTree (wotsChainF h layer lf ch htTree node start a) (start + a) b =
    wotsChainF h layer lf ch htTree node start (a + b) := by
  induction a generalizing node start with
  | zero => simp [wotsChainF]
  | succ a ih =>
    simp only [wotsChainF, Nat.succ_add]
    have heq : start + (a + 1) = (start + 1) + a := by omega
    rw [heq]; exact ih _ (start + 1)

/-- 129-bit WOTS secret seed (1 `PRF_WOTS` per chain!). -/
def wotsSkF (h : Hash) (skSeed : Node) (layer : Fin 4) (htTree : BitVec 64) (lf ch : Nat) : Node129 :=
  loNode129 (h (reqPrfWots layer.val lf ch htTree skSeed))

def wotsLeafRootF (h : Hash) (skSeed : Node) (layer : Fin 4) (htTree : BitVec 64) (lf : Nat) : Node :=
  let ends : Fin (htL layer) → Node129 := fun c =>
    wotsChainF h layer lf c.val htTree (wotsSkF h skSeed layer htTree lf c.val) 0 (htW layer - 1)
  loNode (h (reqWotsCompress (htL layer) (htL_le_23 layer) layer.val lf htTree ends))

/-- Active node count at height `ht` of an `N`-leaf left-balanced bottom-up Merkle tree.
    For `N = 448`: `448, 224, 112, 56, 28, 14, 7, 4, 2, 1`. -/
def xmssLevelCount : Nat → Nat → Nat
  | cnt, 0 => cnt
  | cnt, ht + 1 => xmssLevelCount ((cnt + 1) / 2) ht

theorem xmssLevelCount_succ_right (cnt ht : Nat) :
    xmssLevelCount cnt (ht + 1) = (xmssLevelCount cnt ht + 1) / 2 := by
  induction ht generalizing cnt with
  | zero => rfl
  | succ ht ih => exact ih ((cnt + 1) / 2)

theorem xmssLevelCount_top (layer : Fin 4) : xmssLevelCount (htN layer) (htH layer) = 1 := by
  fin_cases layer <;> decide

/-- Left-balanced Merkle tree node at `(ht, idx)` (promotes odd trailing node unchanged!). -/
def xmssNodeF (h : Hash) (skSeed : Node) (layer : Fin 4) (htTree : BitVec 64) :
    (ht : Nat) → (idx : Nat) → Node
  | 0, lf => wotsLeafRootF h skSeed layer htTree lf
  | ht + 1, p =>
    let prevCnt := xmssLevelCount (htN layer) ht
    if 2 * p + 1 < prevCnt then
      let l := xmssNodeF h skSeed layer htTree ht (2 * p)
      let r := xmssNodeF h skSeed layer htTree ht (2 * p + 1)
      loNode (h (reqXmssNode layer.val (ht + 1) p htTree l r))
    else
      xmssNodeF h skSeed layer htTree ht (2 * p)

/-- Every R2a tree has exactly two nodes just below its top. -/
theorem xmssLevelCount_pre_top (layer : Fin 4) : xmssLevelCount (htN layer) (htH layer - 1) = 2 := by
  fin_cases layer <;> decide

theorem htH_pos (layer : Fin 4) : 0 < htH layer := by fin_cases layer <;> decide

/-- R2a: the root of a hypertree tree is the raw 256-bit answer of its top merge. -/
def xmssRootF (h : Hash) (skSeed : Node) (layer : Fin 4) (htTree : BitVec 64) : BitVec 256 :=
  h (reqXmssNode layer.val (htH layer) 0 htTree
    (xmssNodeF h skSeed layer htTree (htH layer - 1) 0) (xmssNodeF h skSeed layer htTree (htH layer - 1) 1))

def xmssAuthF (h : Hash) (skSeed : Node) (layer : Fin 4) (htTree : BitVec 64) (lf : Nat) :
    Fin (htH layer) → Node :=
  fun k =>
    let sib := (lf / 2 ^ k.val) ^^^ 1
    if sib < xmssLevelCount (htN layer) k.val then
      xmssNodeF h skSeed layer htTree k.val sib
    else (0#64, 0#64)

/-- Partial-tree XMSS verification climb with canonical zero check on promoted odd levels. -/
def xmssClimbOptF (h : Hash) (layer : Fin 4) (htTree : BitVec 64) (lf : Nat)
    (leafVal : Node) (auth : Fin (htH layer) → Node) : (k : Nat) → Option Node
  | 0 => some leafVal
  | k + 1 => do
    let cur ← xmssClimbOptF h layer htTree lf leafVal auth k
    if hk : k < htH layer then
      let idx := lf / 2 ^ k
      let sibIdx := idx ^^^ 1
      let sib := auth ⟨k, hk⟩
      if sibIdx < xmssLevelCount (htN layer) k then
        let left := if idx % 2 = 0 then cur else sib
        let right := if idx % 2 = 0 then sib else cur
        some (loNode (h (reqXmssNode layer.val (k + 1) (idx / 2) htTree left right)))
      else
        if sib = (0#64, 0#64) then some cur else none
    else some cur

/-- R2a layer climb: the Merkle levels below the top, then the raw top merge. -/
def xmssClimbRootF (h : Hash) (layer : Fin 4) (htTree : BitVec 64) (lf : Nat)
    (leafVal : Node) (auth : Fin (htH layer) → Node) : Option (BitVec 256) := do
  let cur ← xmssClimbOptF h layer htTree lf leafVal auth (htH layer - 1)
  let idx := lf / 2 ^ (htH layer - 1)
  let sib := auth ⟨htH layer - 1, by have := htH_pos layer; omega⟩
  let left := if idx % 2 = 0 then cur else sib
  let right := if idx % 2 = 0 then sib else cur
  some (h (reqXmssNode layer.val (htH layer) (idx / 2) htTree left right))

/-- Split `treeIdx ∈ [0, 448 * 2^28)` into `(leaf_i, htTree_i)` for layer `i ∈ Fin 4`. -/
def layerShift : Fin 4 → Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 9
  | ⟨2, _⟩ => 19
  | ⟨3, _⟩ => 28

def htLeafIdx (treeIdx : Nat) (l : Fin 4) : Nat :=
  (treeIdx / 2 ^ layerShift l) % 2 ^ htH l

def htTreeAddr (treeIdx : Nat) (l : Fin 4) : BitVec 64 :=
  BitVec.ofNat 64 (treeIdx / 2 ^ (layerShift l + htH l))

theorem htLeafIdx_lt_htN (treeIdx : Fin HT_TOTAL_TREES) (l : Fin 4) :
    htLeafIdx treeIdx.val l < htN l := by
  have hlt : treeIdx.val < 448 * 2 ^ 28 := treeIdx.isLt
  fin_cases l
  · exact Nat.mod_lt _ (by decide)
  · exact Nat.mod_lt _ (by decide)
  · exact Nat.mod_lt _ (by decide)
  · unfold htLeafIdx layerShift htH htN
    have hdiv : treeIdx.val / 2 ^ 28 < 448 := by omega
    rw [Nat.mod_eq_of_lt (by omega : treeIdx.val / 2 ^ 28 < 2 ^ 9)]
    exact hdiv

/-! ### B1 carry: the WOTS digest carries the low `htP l` bits of the level-0 auth node -/

/-- Index of the level-0 authentication node of layer `l`. -/
def authZero (l : Fin 4) : Fin (htH l) := ⟨0, by fin_cases l <;> decide⟩

/-- Carried bits of a level-0 authentication node. -/
def carryTarget (l : Fin 4) (n : Node) : Nat := n.1.toNat % 2 ^ htP l

/-- The node as stored on the wire: carried bits cleared. -/
def carryClear (l : Fin 4) (n : Node) : Node :=
  (BitVec.ofNat 64 (n.1.toNat / 2 ^ htP l * 2 ^ htP l), n.2)

/-- The verifier's reconstruction: carried bits replaced by the payload. -/
def carrySplice (l : Fin 4) (n : Node) (p : Nat) : Node :=
  (BitVec.ofNat 64 (n.1.toNat / 2 ^ htP l * 2 ^ htP l + p % 2 ^ htP l), n.2)

/-- The carry target of the honest layer-`l` leaf `lf` in tree `htTree`. -/
def htTargetF (h : Hash) (skSeed : Node) (l : Fin 4) (htTree : BitVec 64) (lf : Nat) : Nat :=
  carryTarget l (xmssAuthF h skSeed l htTree lf (authZero l))

theorem htP_pos (l : Fin 4) : 0 < 2 ^ htP l := Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))

theorem carrySplice_clear (l : Fin 4) (n : Node) :
    carrySplice l (carryClear l n) (carryTarget l n) = n := by
  have hP := htP_pos l
  have hlt : n.1.toNat / 2 ^ htP l * 2 ^ htP l < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.div_mul_le_self _ _) n.1.isLt
  apply Prod.ext
  · apply BitVec.eq_of_toNat_eq
    simp only [carrySplice, carryClear, carryTarget, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
      Nat.mul_div_cancel _ hP, Nat.mod_mod]
    have hsum : n.1.toNat / 2 ^ htP l * 2 ^ htP l + n.1.toNat % 2 ^ htP l = n.1.toNat := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    rw [hsum, Nat.mod_eq_of_lt n.1.isLt]
  · rfl

/-! ### Bounded Grinding Loops & Top-Level `v3KeygenF`, `v3SignStructF`, `v3VerifyStructF` -/

def findCtrAux (pred : Nat → Bool) : (fuel ctr : Nat) → Option Nat
  | 0, _ => none
  | fuel + 1, ctr => if pred ctr then some ctr else findCtrAux pred fuel (ctr + 1)

/-- The signer's digest search. Position `i` asks `H_MSG` under the salt `foldSalt r i`; the counter
field `f` (17 more salt bits) is the same at every position. -/
def findFtsCtrF (h : Hash) (r : Node) (f : Nat) (msg : Message) : Option Nat :=
  findCtrAux (fun i => hmsgAccept (h (reqHMsg f (foldSalt r i) msg))) (BGS_GM + 1) 0

/-- B1 signer counter search on the radix-5 Merkle form of the digest, for the target `t`. -/
def findWotsCtrF (h : Hash) (layer : Fin 4) (lf : Nat) (htTree : BitVec 64) (cur : BitVec 256) (t : Nat) :
    Option Nat :=
  findCtrAux (fun ctr =>
    let d := loNode (h (reqWotsDigest layer.val lf ctr htTree cur))
    wotsAcceptC layer d.1 d.2 t) (htGm layer + 1) 0

def skSeedOf (sk : SecretKey) : Node := (sk.extractLsb' 0 64, sk.extractLsb' 64 64)
def skPrfOf (sk : SecretKey) : Node := (sk.extractLsb' 128 64, sk.extractLsb' 192 64)

def packNode16 (n : Node) : PublicKey :=
  n.2 ++ n.1

def unpackNode16 (pk : PublicKey) : Node :=
  (pk.extractLsb' 0 64, pk.extractLsb' 64 64)

theorem unpackNode16_packNode16 (n : Node) : unpackNode16 (packNode16 n) = n := by
  refine Prod.ext ?_ ?_
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [unpackNode16, packNode16, BitVec.getLsbD_extractLsb']
    simp only [hi, decide_true, Bool.true_and, Nat.zero_add]
    rw [BitVec.getLsbD_append, if_pos hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [unpackNode16, packNode16, BitVec.getLsbD_extractLsb']
    simp only [hi, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append, if_neg (by omega : ¬ (64 + i < 64)), Nat.add_sub_cancel_left]

/-- R2a public key: the raw low 128 bits of the layer-3 root. -/
def v3KeygenF (h : Hash) (sk : SecretKey) : PublicKey :=
  packNode16 (rawNode (xmssRootF h (skSeedOf sk) ⟨3, by decide⟩ 0#64))

/-- R2a layer signer (B1): authentication path first, grind for a digest carrying the low `htP l`
bits of `auth 0`, store `auth 0` with those bits cleared. The returned root is raw 256-bit. -/
def v3SignHtLayerF (h : Hash) (skSeed : Node) (treeIdx : Nat) (l : Fin 4) (cur : BitVec 256) :
    Option (HtLayerSig l × BitVec 256) := do
  let lf := htLeafIdx treeIdx l
  let ta := htTreeAddr treeIdx l
  let auth := xmssAuthF h skSeed l ta lf
  let ctr ← findWotsCtrF h l lf ta cur (carryTarget l (auth (authZero l)))
  let dig := loNode (h (reqWotsDigest l.val lf ctr ta cur))
  let wots : Fin (htL l) → Node129 := fun c =>
    wotsChainF h l lf c.val ta (wotsSkF h skSeed l ta lf c.val) 0 (extractDigitC l dig.1 dig.2 c)
  let root := xmssRootF h skSeed l ta
  return ({ wots := wots, auth := Function.update auth (authZero l) (carryClear l (auth (authZero l))),
            ctr := BitVec.ofNat (htCtrBits l) ctr }, root)

def v3SignStructF (h : Hash) (sk : SecretKey) (msg : Message) : Option Sig := do
  let skSeed := skSeedOf sk
  let skPrf := skPrfOf sk
  let r := saltNode (h (reqPrfMsg skPrf msg))
  let f := saltCtr (h (reqPrfMsg skPrf msg))
  let pos ← findFtsCtrF h r f msg
  let dec := decodeHMsg (h (reqHMsg f (foldSalt r pos) msg))
  let tIdx := BitVec.ofNat 64 dec.treeIdx.val
  let uPath := bgsSignUPathF h skSeed tIdx dec.uIdx.val
  let bgs6 : Fin 7 → BgsRound6Sig := fun ri =>
    let ow := if h0 : ri.val = 0 then dec.uIdx.val else (dec.leaves6 ⟨ri.val - 1, by omega⟩).val
    bgsSignRound6F h skSeed tIdx ri ow (dec.leaves6 ri).val (dec.cws6 ri)
  let bgs7 := bgsSignRound5F h skSeed tIdx (dec.leaves6 ⟨6, by decide⟩).val dec.leaf7.val dec.cw7
  let rBgs := bgsRootF h skSeed tIdx
  let (ls0, r0) ← v3SignHtLayerF h skSeed dec.treeIdx.val ⟨0, by decide⟩ rBgs
  let (ls1, r1) ← v3SignHtLayerF h skSeed dec.treeIdx.val ⟨1, by decide⟩ r0
  let (ls2, r2) ← v3SignHtLayerF h skSeed dec.treeIdx.val ⟨2, by decide⟩ r1
  let (ls3, _r3) ← v3SignHtLayerF h skSeed dec.treeIdx.val ⟨3, by decide⟩ r2
  return {
    rand := foldSalt r pos
    uPath := uPath
    bgs6 := bgs6
    bgs7 := bgs7
    ht := fun l => match l with
      | ⟨0, _⟩ => ls0
      | ⟨1, _⟩ => ls1
      | ⟨2, _⟩ => ls2
      | ⟨3, _⟩ => ls3
    ctrFts := BitVec.ofNat 17 f }

/-- R2a layer verifier (B1): structural digest check on the radix-5 Merkle form, chains to the
leaf, the payload spliced into `auth 0`, Merkle climb and the raw top merge. -/
def v3VerifyHtLayerF (h : Hash) (treeIdx : Nat) (l : Fin 4) (lsig : HtLayerSig l) (cur : BitVec 256) :
    Option (BitVec 256) := do
  let lf := htLeafIdx treeIdx l
  let ta := htTreeAddr treeIdx l
  let dig := loNode (h (reqWotsDigest l.val lf lsig.ctr.toNat ta cur))
  if !wotsValidC l dig.1 dig.2 then none
  else
    let ends : Fin (htL l) → Node129 := fun c =>
      let d := extractDigitC l dig.1 dig.2 c
      wotsChainF h l lf c.val ta (lsig.wots c) d (htW l - 1 - d)
    let leafRoot := loNode (h (reqWotsCompress (htL l) (htL_le_23 l) l.val lf ta ends))
    let auth := Function.update lsig.auth (authZero l)
      (carrySplice l (lsig.auth (authZero l)) (payloadC l dig.1 dig.2))
    xmssClimbRootF h l ta lf leafRoot auth

def v3VerifyStructF (h : Hash) (msg : Message) (pk : PublicKey) (sig : Sig) : Bool :=
  let ans := h (reqHMsg sig.ctrFts.toNat sig.rand msg)
  if !hmsgAccept ans then false
  else
    let dec := decodeHMsg ans
    let rBgs := bgsVerifyF h dec sig.uPath sig.bgs6 sig.bgs7
    match v3VerifyHtLayerF h dec.treeIdx.val ⟨0, by decide⟩ (sig.ht ⟨0, by decide⟩) rBgs with
    | none => false
    | some r0 =>
      match v3VerifyHtLayerF h dec.treeIdx.val ⟨1, by decide⟩ (sig.ht ⟨1, by decide⟩) r0 with
      | none => false
      | some r1 =>
        match v3VerifyHtLayerF h dec.treeIdx.val ⟨2, by decide⟩ (sig.ht ⟨2, by decide⟩) r1 with
        | none => false
        | some r2 =>
          match v3VerifyHtLayerF h dec.treeIdx.val ⟨3, by decide⟩ (sig.ht ⟨3, by decide⟩) r2 with
          | none => false
          | some r3 => decide (rawNode r3 = unpackNode16 pk)

/-! ### Compression Bound Function & Bounded Query Predicate -/

/-- Deterministic compression count for R2a signing (all non-grinding work):
    `1 (PRF_MSG) + 759,551 (BGS) + 669,183 (L0) + 975,871 (L1) + 669,183 (L2) + 395,135 (L3) = 3,468,924`. -/
def SIGN_DET_COMPS : Nat := 3468924

/-- Keygen compressions (`L3: N = 448, w = 38, l = 23`, 7-block leaf compress): `448 (23*38 + 8) - 1`. -/
def KEYGEN_COMPS : Nat := 395135

/-- Keygen raw hash calls: `448 (23*38 + 2) - 1 = 392,447`. -/
def KEYGEN_CALLS : Nat := 392447

def findCtrSteps (pred : Nat → Bool) : (fuel ctr : Nat) → Nat
  | 0, _ => 0
  | fuel + 1, ctr => if pred ctr then 1 else 1 + findCtrSteps pred fuel (ctr + 1)

/-- The R2a grinding predicate of layer `l` (carry target from the honest level-0 sibling). -/
def wotsGrindF (h : Hash) (skSeed : Node) (tIdx : Nat) (l : Fin 4) (cur : BitVec 256) (ctr : Nat) : Bool :=
  let d := loNode (h (reqWotsDigest l.val (htLeafIdx tIdx l) ctr (htTreeAddr tIdx l) cur))
  wotsAcceptC l d.1 d.2 (htTargetF h skSeed l (htTreeAddr tIdx l) (htLeafIdx tIdx l))

theorem findWotsCtrF_grind (h : Hash) (skSeed : Node) (tIdx : Nat) (l : Fin 4) (cur : BitVec 256) :
    findWotsCtrF h l (htLeafIdx tIdx l) (htTreeAddr tIdx l) cur
        (htTargetF h skSeed l (htTreeAddr tIdx l) (htLeafIdx tIdx l)) =
      findCtrAux (wotsGrindF h skSeed tIdx l cur) (htGm l + 1) 0 := rfl

def signCompBoundF (h : Hash) (sk : SecretKey) (msg : Message) : Nat :=
  let skSeed := skSeedOf sk
  let skPrf := skPrfOf sk
  let r := saltNode (h (reqPrfMsg skPrf msg))
  let f := saltCtr (h (reqPrfMsg skPrf msg))
  let sFts := findCtrSteps (fun i => hmsgAccept (h (reqHMsg f (foldSalt r i) msg))) (BGS_GM + 1) 0
  match findFtsCtrF h r f msg with
  | none => 1 + sFts
  | some pos =>
    let dec := decodeHMsg (h (reqHMsg f (foldSalt r pos) msg))
    let tIdx := dec.treeIdx.val
    let rBgs := bgsRootF h skSeed (BitVec.ofNat 64 tIdx)
    let r0 := xmssRootF h skSeed ⟨0, by decide⟩ (htTreeAddr tIdx ⟨0, by decide⟩)
    let r1 := xmssRootF h skSeed ⟨1, by decide⟩ (htTreeAddr tIdx ⟨1, by decide⟩)
    let r2 := xmssRootF h skSeed ⟨2, by decide⟩ (htTreeAddr tIdx ⟨2, by decide⟩)
    let s0 := findCtrSteps (wotsGrindF h skSeed tIdx ⟨0, by decide⟩ rBgs) (htGm ⟨0, by decide⟩ + 1) 0
    let s1 := findCtrSteps (wotsGrindF h skSeed tIdx ⟨1, by decide⟩ r0) (htGm ⟨1, by decide⟩ + 1) 0
    let s2 := findCtrSteps (wotsGrindF h skSeed tIdx ⟨2, by decide⟩ r1) (htGm ⟨2, by decide⟩ + 1) 0
    let s3 := findCtrSteps (wotsGrindF h skSeed tIdx ⟨3, by decide⟩ r2) (htGm ⟨3, by decide⟩ + 1) 0
    SIGN_DET_COMPS + sFts + s0 + s1 + s2 + s3

/-- Oracle query helper in `OracleComp HashSpec`. -/
def queryH (q : Query) : OracleComp HashSpec (BitVec 256) :=
  liftM (HashSpec.query q)

/-- Exact number of raw `HashSpec` calls made along the `evalWithAnswerFn h` execution path. -/
def hashCalls {α : Type} (h : Hash) (p : OracleComp HashSpec α) : Nat :=
  OracleComp.construct (fun _ => 0) (fun q _ next => 1 + next (h q)) p

theorem hashCalls_pure {α : Type} (h : Hash) (a : α) :
    hashCalls h (pure a : OracleComp HashSpec α) = 0 := rfl

theorem hashCalls_queryH (h : Hash) (q : Query) :
    hashCalls h (queryH q) = 1 := rfl

theorem hashCalls_bind {α β : Type} (h : Hash) (p : OracleComp HashSpec α)
    (k : α → OracleComp HashSpec β) :
    hashCalls h (p >>= k) = hashCalls h p + hashCalls h (k (evalWithAnswerFn h p)) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [hashCalls]
  | query_bind q f ih =>
    rw [bind_assoc, evalWithAnswerFn_bind]
    change 1 + hashCalls h (f (h q) >>= k) =
      (1 + hashCalls h (f (h q))) + hashCalls h (k (evalWithAnswerFn h (f (h q))))
    rw [ih, Nat.add_assoc]

/-- Every oracle query issued by `program` has block index `< 7` (at most 7 blocks = 448 B; the R2a
layer-3 compress is the only 7-block query). -/
def AllQueriesBounded {α : Type} (p : OracleComp HashSpec α) : Prop :=
  OracleComp.construct (fun _ => True) (fun q _ next => q.1 < 7 ∧ ∀ y, next y) p

theorem allQueriesBounded_pure {α : Type} (a : α) :
    AllQueriesBounded (pure a : OracleComp HashSpec α) := trivial

theorem allQueriesBounded_bind {α β : Type} {p : OracleComp HashSpec α}
    {k : α → OracleComp HashSpec β}
    (hp : AllQueriesBounded p) (hk : ∀ a, AllQueriesBounded (k a)) :
    AllQueriesBounded (p >>= k) := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa using hk a
  | query_bind q f ih =>
    rw [bind_assoc]
    exact ⟨hp.1, fun y => ih y (hp.2 y)⟩

/-- Exact raw hash call count of `v3VerifyStructF` on accepting runs. Per layer:
`L (w - 1) - V` chain steps, the digest, the leaf compress and the climb (`h`, or one less on the
promoted layer-3 leaves `384..447`). -/
def verifyCallsF (h : Hash) (msg : Message) (sig : Sig) : Nat :=
  let ans := h (reqHMsg sig.ctrFts.toNat sig.rand msg)
  if !hmsgAccept ans then 1
  else
    let dec := decodeHMsg ans
    let rBgs := bgsVerifyF h dec sig.uPath sig.bgs6 sig.bgs7
    491 +
    match v3VerifyHtLayerF h dec.treeIdx.val ⟨0, by decide⟩ (sig.ht ⟨0, by decide⟩) rBgs with
    | none => 1
    | some r0 => 545 +
      match v3VerifyHtLayerF h dec.treeIdx.val ⟨1, by decide⟩ (sig.ht ⟨1, by decide⟩) r0 with
      | none => 1
      | some r1 => 423 +
        match v3VerifyHtLayerF h dec.treeIdx.val ⟨2, by decide⟩ (sig.ht ⟨2, by decide⟩) r1 with
        | none => 1
        | some r2 => 545 +
          match v3VerifyHtLayerF h dec.treeIdx.val ⟨3, by decide⟩ (sig.ht ⟨3, by decide⟩) r2 with
          | none => 1
          | some _ => if htLeafIdx dec.treeIdx.val ⟨3, by decide⟩ < 384 then 364 else 363

/-- Exact raw hash call count of `v3SignStructF` (stops on the first failed grind loop). Tree
segments are `N (L w + 2) - 1` calls: `666,623`, `970,751`, `666,623`, `392,447`. -/
def signCallsF (h : Hash) (sk : SecretKey) (msg : Message) : Nat :=
  let skSeed := skSeedOf sk
  let skPrf := skPrfOf sk
  let r := saltNode (h (reqPrfMsg skPrf msg))
  let f := saltCtr (h (reqPrfMsg skPrf msg))
  let sFts := findCtrSteps (fun i => hmsgAccept (h (reqHMsg f (foldSalt r i) msg))) (BGS_GM + 1) 0
  1 +
  match findFtsCtrF h r f msg with
  | none => sFts
  | some pos =>
    let dec := decodeHMsg (h (reqHMsg f (foldSalt r pos) msg))
    let tIdx := dec.treeIdx.val
    let rBgs := bgsRootF h skSeed (BitVec.ofNat 64 tIdx)
    let s0 := findCtrSteps (wotsGrindF h skSeed tIdx ⟨0, by decide⟩ rBgs) (htGm ⟨0, by decide⟩ + 1) 0
    sFts + 759551 + s0 +
    match findCtrAux (wotsGrindF h skSeed tIdx ⟨0, by decide⟩ rBgs) (htGm ⟨0, by decide⟩ + 1) 0 with
    | none => 0
    | some _ =>
      let r0 := xmssRootF h skSeed ⟨0, by decide⟩ (htTreeAddr tIdx ⟨0, by decide⟩)
      let s1 := findCtrSteps (wotsGrindF h skSeed tIdx ⟨1, by decide⟩ r0) (htGm ⟨1, by decide⟩ + 1) 0
      666623 + s1 +
      match findCtrAux (wotsGrindF h skSeed tIdx ⟨1, by decide⟩ r0) (htGm ⟨1, by decide⟩ + 1) 0 with
      | none => 0
      | some _ =>
        let r1 := xmssRootF h skSeed ⟨1, by decide⟩ (htTreeAddr tIdx ⟨1, by decide⟩)
        let s2 := findCtrSteps (wotsGrindF h skSeed tIdx ⟨2, by decide⟩ r1) (htGm ⟨2, by decide⟩ + 1) 0
        970751 + s2 +
        match findCtrAux (wotsGrindF h skSeed tIdx ⟨2, by decide⟩ r1) (htGm ⟨2, by decide⟩ + 1) 0 with
        | none => 0
        | some _ =>
          let r2 := xmssRootF h skSeed ⟨2, by decide⟩ (htTreeAddr tIdx ⟨2, by decide⟩)
          let s3 := findCtrSteps (wotsGrindF h skSeed tIdx ⟨3, by decide⟩ r2) (htGm ⟨3, by decide⟩ + 1) 0
          666623 + s3 +
          match findCtrAux (wotsGrindF h skSeed tIdx ⟨3, by decide⟩ r2) (htGm ⟨3, by decide⟩ + 1) 0 with
          | none => 0
          | some _ => 392447

/-! ### Deterministic Correctness (`v3_correct_det`) -/

private theorem findCtrAux_spec (pred : Nat → Bool) :
    ∀ (fuel ctr x : Nat), findCtrAux pred fuel ctr = some x →
      pred x = true ∧ ctr ≤ x ∧ x < ctr + fuel
  | 0, _, _, h => by simp [findCtrAux] at h
  | fuel + 1, ctr, x, h => by
    unfold findCtrAux at h
    split_ifs at h with hp
    · injection h with hx; subst hx; exact ⟨hp, le_refl _, by omega⟩
    · have ih := findCtrAux_spec pred fuel (ctr + 1) x h
      exact ⟨ih.1, by omega, by omega⟩

private theorem nat_xor_one (n : Nat) :
    n ^^^ 1 = if n % 2 = 0 then n + 1 else n - 1 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor]
  by_cases hpar : n % 2 = 0
  · rw [if_pos hpar]
    obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q := ⟨n / 2, by omega⟩
    cases k with
    | zero => simp [Nat.testBit_zero]
    | succ k =>
      have h1 : Nat.testBit 1 (k + 1) = false := by simp [Nat.testBit_succ]
      rw [h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ]
      have hd : (2 * q + 1) / 2 = (2 * q) / 2 := by omega
      rw [hd]
  · rw [if_neg hpar]
    obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 1 := ⟨n / 2, by omega⟩
    cases k with
    | zero => simp [Nat.testBit_zero]
    | succ k =>
      have h1 : Nat.testBit 1 (k + 1) = false := by simp [Nat.testBit_succ]
      rw [h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ]
      have hd : (2 * q + 1 - 1) / 2 = (2 * q + 1) / 2 := by omega
      rw [hd]

private theorem pair_left_eq (idx : Nat) :
    (if idx % 2 = 0 then idx else idx ^^^ 1) = 2 * (idx / 2) := by
  rw [nat_xor_one]; split_ifs <;> omega

private theorem pair_right_eq (idx : Nat) :
    (if idx % 2 = 0 then idx ^^^ 1 else idx) = 2 * (idx / 2) + 1 := by
  rw [nat_xor_one]; split_ifs <;> omega

private theorem bgsVerifyClimbEdge6F_eq (h : Hash) (skSeed : Node) (treeIdx : BitVec 64)
    (ri : Fin 7) (ow lf : Nat) (cw : Fin 7640) :
    ∀ k ≤ 6,
      bgsVerifyClimbEdge6F h treeIdx ri ow lf (unrankCw6 cw)
        (bgsSignRound6F h skSeed treeIdx ri ow lf cw)
        (bgsOwnerNodeF h skSeed treeIdx ri.val ow (bgsNextRootsF h skSeed treeIdx ri.val) 6 lf) k =
      bgsOwnerNodeF h skSeed treeIdx ri.val ow (bgsNextRootsF h skSeed treeIdx ri.val) (6 - k) (lf / 2 ^ k)
  | 0, _ => by simp [bgsVerifyClimbEdge6F]
  | k + 1, hk => by
    have hk6 : k < 6 := by omega
    unfold bgsVerifyClimbEdge6F
    rw [bgsVerifyClimbEdge6F_eq h skSeed treeIdx ri ow lf cw k (by omega), dif_pos hk6]
    dsimp only
    set d := 5 - k
    set cd := bgsC6 ⟨d, by omega⟩
    set myIdx := lf / 2 ^ k
    set sibIdx := myIdx ^^^ 1
    set nr := bgsNextRootsF h skSeed treeIdx ri.val
    have hd6 : 6 - k = d + 1 := by omega
    have hd6' : 6 - (k + 1) = d := by omega
    have hri : ri.val ≠ 7 := by omega
    have hdep : bgsDepth ri.val = 6 := by simp [bgsDepth, hri]
    have hcat : bgsCAt ri.val d = cd := by simp [bgsCAt, hri, show d < 7 by omega, cd]
    have hebd : unrankCw6 cw ⟨d, by omega⟩ ≤ cd := unrankCw6_bounds cw ⟨d, by omega⟩
    have hsib :
        bgsEdgeChainF h ri.val ow d sibIdx treeIdx
          ((bgsSignRound6F h skSeed treeIdx ri ow lf cw).edges ⟨k, hk6⟩)
          (cd - unrankCw6 cw ⟨d, by omega⟩) (unrankCw6 cw ⟨d, by omega⟩) =
        bgsEdgeChainF h ri.val ow d sibIdx treeIdx (bgsOwnerNodeF h skSeed treeIdx ri.val ow nr (d + 1) sibIdx) 0 cd := by
      have hbody :
          (bgsSignRound6F h skSeed treeIdx ri ow lf cw).edges ⟨k, hk6⟩ =
          bgsEdgeChainF h ri.val ow d sibIdx treeIdx
            (bgsOwnerNodeF h skSeed treeIdx ri.val ow nr (d + 1) sibIdx) 0 (cd - unrankCw6 cw ⟨d, by omega⟩) := by
        simp only [bgsSignRound6F, show 5 - (5 - k) = k by omega]; rfl
      rw [hbody]
      simpa only [Nat.zero_add, Nat.sub_add_cancel hebd] using
        bgsEdgeChainF_add h ri.val ow d sibIdx treeIdx
          (bgsOwnerNodeF h skSeed treeIdx ri.val ow nr (d + 1) sibIdx)
          0 (cd - unrankCw6 cw ⟨d, by omega⟩) (unrankCw6 cw ⟨d, by omega⟩)
    rw [hd6, hsib, hd6']
    have hdiv : lf / 2 ^ (k + 1) = myIdx / 2 := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
    rw [hdiv]
    have hrhs : bgsOwnerNodeF h skSeed treeIdx ri.val ow nr d (myIdx / 2) =
        loNode129 (h (reqBgsMerge ri.val ow d (myIdx / 2) treeIdx
          (bgsEdgeChainF h ri.val ow d (2 * (myIdx / 2)) treeIdx
            (bgsOwnerNodeF h skSeed treeIdx ri.val ow nr (d + 1) (2 * (myIdx / 2))) 0 cd)
          (bgsEdgeChainF h ri.val ow d (2 * (myIdx / 2) + 1) treeIdx
            (bgsOwnerNodeF h skSeed treeIdx ri.val ow nr (d + 1) (2 * (myIdx / 2) + 1)) 0 cd))) := by
      rw [bgsOwnerNodeF]
      simp only [hdep, show ¬ (d = 6) by omega, show d < 6 by omega, ↓reduceDIte]
      rw [hcat]
    rw [hrhs]
    have hl : 2 * (myIdx / 2) = if myIdx % 2 = 0 then myIdx else sibIdx := (pair_left_eq myIdx).symm
    have hr : 2 * (myIdx / 2) + 1 = if myIdx % 2 = 0 then sibIdx else myIdx := (pair_right_eq myIdx).symm
    by_cases hm : myIdx % 2 = 0
    · rw [if_pos hm] at hl hr; rw [if_pos hm, if_pos hm, hr, hl]
    · rw [if_neg hm] at hl hr; rw [if_neg hm, if_neg hm, hr, hl]

private theorem bgsVerifyClimbEdge5F_eq (h : Hash) (skSeed : Node) (treeIdx : BitVec 64)
    (ow lf : Nat) (cw : Fin 3150) :
    ∀ k ≤ 5,
      bgsVerifyClimbEdge5F h treeIdx ow lf (unrankCw5 cw)
        (bgsSignRound5F h skSeed treeIdx ow lf cw)
        (bgsOwnerNodeF h skSeed treeIdx 7 ow (bgsNextRootsF h skSeed treeIdx 7) 5 lf) k =
      bgsOwnerNodeF h skSeed treeIdx 7 ow (bgsNextRootsF h skSeed treeIdx 7) (5 - k) (lf / 2 ^ k)
  | 0, _ => by simp [bgsVerifyClimbEdge5F]
  | k + 1, hk => by
    have hk5 : k < 5 := by omega
    unfold bgsVerifyClimbEdge5F
    rw [bgsVerifyClimbEdge5F_eq h skSeed treeIdx ow lf cw k (by omega), dif_pos hk5]
    dsimp only
    set d := 4 - k
    set cd := bgsC5 ⟨d, by omega⟩
    set myIdx := lf / 2 ^ k
    set sibIdx := myIdx ^^^ 1
    set nr := bgsNextRootsF h skSeed treeIdx 7
    have hd5 : 5 - k = d + 1 := by omega
    have hd5' : 5 - (k + 1) = d := by omega
    have hdep : bgsDepth 7 = 5 := rfl
    have hcat : bgsCAt 7 d = cd := by simp [bgsCAt, show d < 6 by omega, cd]
    have hebd : unrankCw5 cw ⟨d, by omega⟩ ≤ cd := unrankCw5_bounds cw ⟨d, by omega⟩
    have hsib :
        bgsEdgeChainF h 7 ow d sibIdx treeIdx
          ((bgsSignRound5F h skSeed treeIdx ow lf cw).edges ⟨k, hk5⟩)
          (cd - unrankCw5 cw ⟨d, by omega⟩) (unrankCw5 cw ⟨d, by omega⟩) =
        bgsEdgeChainF h 7 ow d sibIdx treeIdx (bgsOwnerNodeF h skSeed treeIdx 7 ow nr (d + 1) sibIdx) 0 cd := by
      have hbody :
          (bgsSignRound5F h skSeed treeIdx ow lf cw).edges ⟨k, hk5⟩ =
          bgsEdgeChainF h 7 ow d sibIdx treeIdx
            (bgsOwnerNodeF h skSeed treeIdx 7 ow nr (d + 1) sibIdx) 0 (cd - unrankCw5 cw ⟨d, by omega⟩) := by
        simp only [bgsSignRound5F, show 4 - (4 - k) = k by omega]; rfl
      rw [hbody]
      simpa only [Nat.zero_add, Nat.sub_add_cancel hebd] using
        bgsEdgeChainF_add h 7 ow d sibIdx treeIdx
          (bgsOwnerNodeF h skSeed treeIdx 7 ow nr (d + 1) sibIdx)
          0 (cd - unrankCw5 cw ⟨d, by omega⟩) (unrankCw5 cw ⟨d, by omega⟩)
    rw [hd5, hsib, hd5']
    have hdiv : lf / 2 ^ (k + 1) = myIdx / 2 := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
    rw [hdiv]
    have hrhs : bgsOwnerNodeF h skSeed treeIdx 7 ow nr d (myIdx / 2) =
        loNode129 (h (reqBgsMerge 7 ow d (myIdx / 2) treeIdx
          (bgsEdgeChainF h 7 ow d (2 * (myIdx / 2)) treeIdx
            (bgsOwnerNodeF h skSeed treeIdx 7 ow nr (d + 1) (2 * (myIdx / 2))) 0 cd)
          (bgsEdgeChainF h 7 ow d (2 * (myIdx / 2) + 1) treeIdx
            (bgsOwnerNodeF h skSeed treeIdx 7 ow nr (d + 1) (2 * (myIdx / 2) + 1)) 0 cd))) := by
      rw [bgsOwnerNodeF]
      simp only [hdep, show ¬ (d = 5) by omega, show d < 5 by omega, ↓reduceDIte]
      rw [hcat]
    rw [hrhs]
    have hl : 2 * (myIdx / 2) = if myIdx % 2 = 0 then myIdx else sibIdx := (pair_left_eq myIdx).symm
    have hr : 2 * (myIdx / 2) + 1 = if myIdx % 2 = 0 then sibIdx else myIdx := (pair_right_eq myIdx).symm
    by_cases hm : myIdx % 2 = 0
    · rw [if_pos hm] at hl hr; rw [if_pos hm, if_pos hm, hr, hl]
    · rw [if_neg hm] at hl hr; rw [if_neg hm, if_neg hm, hr, hl]

private theorem bgsCAt_depth6 {r : Nat} (hr : r ≠ 7) : bgsCAt r (bgsDepth r) = 11 := by
  simp [bgsDepth, bgsCAt, hr, bgsC6]

private theorem bgsCAt_depth7 : bgsCAt 7 (bgsDepth 7) = 13 := by decide

theorem bgsVerifyRound6F_eq_of_lt (h : Hash) (skSeed : Node) (treeIdx : BitVec 64)
    (ri : Fin 7) (ow lf : Nat) (hlf : lf < 64) (cw : Fin 7640) :
    bgsVerifyRound6F h treeIdx ri ow lf cw
      (bgsSignRound6F h skSeed treeIdx ri ow lf cw)
      (bgsNextRootsF h skSeed treeIdx ri.val lf) =
    bgsRoundRootF h skSeed treeIdx ri.val ow := by
  unfold bgsVerifyRound6F
  dsimp only
  have he6 : unrankCw6 cw ⟨6, by decide⟩ ≤ 11 := unrankCw6_bounds cw ⟨6, by decide⟩
  have hg11 :
      bgsGuardChainF h ri.val ow lf treeIdx
        (bgsSignRound6F h skSeed treeIdx ri ow lf cw).guard
        (11 - unrankCw6 cw ⟨6, by decide⟩) (unrankCw6 cw ⟨6, by decide⟩) =
      bgsGuardChainF h ri.val ow lf treeIdx (bgsSkLeafF h skSeed treeIdx ri.val ow lf) 0 11 := by
    change bgsGuardChainF h ri.val ow lf treeIdx
      (bgsGuardChainF h ri.val ow lf treeIdx (bgsSkLeafF h skSeed treeIdx ri.val ow lf) 0 (11 - unrankCw6 cw ⟨6, by decide⟩))
      (11 - unrankCw6 cw ⟨6, by decide⟩) (unrankCw6 cw ⟨6, by decide⟩) = _
    simpa only [Nat.zero_add, Nat.sub_add_cancel he6] using
      bgsGuardChainF_add h ri.val ow lf treeIdx (bgsSkLeafF h skSeed treeIdx ri.val ow lf)
        0 (11 - unrankCw6 cw ⟨6, by decide⟩) (unrankCw6 cw ⟨6, by decide⟩)
  rw [hg11]
  have hri : ri.val ≠ 7 := by omega
  have hleaf :
      loNode129 (h (reqBgsLeaf ri.val ow lf treeIdx
        (bgsGuardChainF h ri.val ow lf treeIdx (bgsSkLeafF h skSeed treeIdx ri.val ow lf) 0 11)
        (bgsNextRootsF h skSeed treeIdx ri.val lf))) =
      bgsOwnerNodeF h skSeed treeIdx ri.val ow (bgsNextRootsF h skSeed treeIdx ri.val) 6 lf := by
    rw [bgsOwnerNodeF]
    have hdep : bgsDepth ri.val = 6 := by simp [bgsDepth, hri]
    simp only [hdep, ↓reduceDIte]
    rw [bgsCAt_depth6 hri]
  rw [hleaf, bgsVerifyClimbEdge6F_eq h skSeed treeIdx ri ow lf cw 6 (le_refl _)]
  rw [Nat.div_eq_of_lt (show lf < 2 ^ 6 from hlf), Nat.sub_self, ← bgsRoundRootF_eq]

theorem bgsVerifyRound5F_eq_of_lt (h : Hash) (skSeed : Node) (treeIdx : BitVec 64)
    (ow lf : Nat) (hlf : lf < 32) (cw : Fin 3150) :
    bgsVerifyRound5F h treeIdx ow lf cw
      (bgsSignRound5F h skSeed treeIdx ow lf cw)
      (bgsNextRootsF h skSeed treeIdx 7 lf) =
    bgsRoundRootF h skSeed treeIdx 7 ow := by
  unfold bgsVerifyRound5F
  dsimp only
  have he5 : unrankCw5 cw ⟨5, by decide⟩ ≤ 13 := unrankCw5_bounds cw ⟨5, by decide⟩
  have hg13 :
      bgsGuardChainF h 7 ow lf treeIdx
        (bgsSignRound5F h skSeed treeIdx ow lf cw).guard
        (13 - unrankCw5 cw ⟨5, by decide⟩) (unrankCw5 cw ⟨5, by decide⟩) =
      bgsGuardChainF h 7 ow lf treeIdx (bgsSkLeafF h skSeed treeIdx 7 ow lf) 0 13 := by
    change bgsGuardChainF h 7 ow lf treeIdx
      (bgsGuardChainF h 7 ow lf treeIdx (bgsSkLeafF h skSeed treeIdx 7 ow lf) 0 (13 - unrankCw5 cw ⟨5, by decide⟩))
      (13 - unrankCw5 cw ⟨5, by decide⟩) (unrankCw5 cw ⟨5, by decide⟩) = _
    simpa only [Nat.zero_add, Nat.sub_add_cancel he5] using
      bgsGuardChainF_add h 7 ow lf treeIdx (bgsSkLeafF h skSeed treeIdx 7 ow lf)
        0 (13 - unrankCw5 cw ⟨5, by decide⟩) (unrankCw5 cw ⟨5, by decide⟩)
  rw [hg13]
  have hleaf :
      loNode129 (h (reqBgsLeaf 7 ow lf treeIdx
        (bgsGuardChainF h 7 ow lf treeIdx (bgsSkLeafF h skSeed treeIdx 7 ow lf) 0 13)
        (bgsNextRootsF h skSeed treeIdx 7 lf))) =
      bgsOwnerNodeF h skSeed treeIdx 7 ow (bgsNextRootsF h skSeed treeIdx 7) 5 lf := by
    rw [bgsOwnerNodeF]
    have hdep : bgsDepth 7 = 5 := rfl
    simp only [hdep, ↓reduceDIte]
    rw [bgsCAt_depth7]
  rw [hleaf, bgsVerifyClimbEdge5F_eq h skSeed treeIdx ow lf cw 5 (le_refl _)]
  rw [Nat.div_eq_of_lt (show lf < 2 ^ 5 from hlf), Nat.sub_self, ← bgsRoundRootF_eq]

private theorem bgsVerifyTopClimbF_eq (h : Hash) (skSeed : Node) (treeIdx : BitVec 64)
    (uIdx : Nat) (hu : uIdx < 16) :
    ∀ k ≤ 4,
      bgsVerifyTopClimbF h treeIdx uIdx (bgsSignUPathF h skSeed treeIdx uIdx)
        (chainToMerkle (bgsRoundRootF h skSeed treeIdx 0 uIdx)) k =
      bgsTopNodeF h skSeed treeIdx (4 - k) (uIdx / 2 ^ k)
  | 0, _ => by simp [bgsVerifyTopClimbF, bgsTopNodeF]
  | k + 1, hk => by
    have hk4 : k < 4 := by omega
    unfold bgsVerifyTopClimbF
    rw [bgsVerifyTopClimbF_eq h skSeed treeIdx uIdx hu k (by omega), dif_pos hk4]
    dsimp only
    set lvl := 3 - k
    set idx := uIdx / 2 ^ k
    have h4k : 4 - k = lvl + 1 := by omega
    have h4k' : 4 - (k + 1) = lvl := by omega
    have hlt4 : lvl < 4 := by omega
    have hdiv : uIdx / 2 ^ (k + 1) = idx / 2 := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
    rw [h4k, h4k', hdiv]
    have hrhs : bgsTopNodeF h skSeed treeIdx lvl (idx / 2) =
        loNode (h (reqBgsTopMerge lvl (idx / 2) treeIdx
          (bgsTopNodeF h skSeed treeIdx (lvl + 1) (2 * (idx / 2)))
          (bgsTopNodeF h skSeed treeIdx (lvl + 1) (2 * (idx / 2) + 1)))) := by
      rw [bgsTopNodeF]
      · simp only [hlt4, ↓reduceIte]
      · omega
    rw [hrhs]
    simp only [bgsSignUPathF]
    have hl : 2 * (idx / 2) = if idx % 2 = 0 then idx else idx ^^^ 1 := (pair_left_eq idx).symm
    have hr : 2 * (idx / 2) + 1 = if idx % 2 = 0 then idx ^^^ 1 else idx := (pair_right_eq idx).symm
    by_cases hm : idx % 2 = 0
    · rw [if_pos hm] at hl hr; rw [if_pos hm, if_pos hm, hr, hl]
    · rw [if_neg hm] at hl hr; rw [if_neg hm, if_neg hm, hr, hl]

private theorem div_pow_lt_xmssLevelCount (N lf : Nat) (hlf : lf < N) :
    ∀ k, lf / 2 ^ k < xmssLevelCount N k
  | 0 => by simpa [xmssLevelCount] using hlf
  | k + 1 => by
    have ih := div_pow_lt_xmssLevelCount N lf hlf k
    rw [xmssLevelCount_succ_right, pow_succ, ← Nat.div_div_eq_div_mul]
    omega

private theorem xmssClimbOptF_eq (h : Hash) (skSeed : Node) (layer : Fin 4) (htTree : BitVec 64)
    (lf : Nat) (hlf : lf < htN layer) :
    ∀ k ≤ htH layer,
      xmssClimbOptF h layer htTree lf (wotsLeafRootF h skSeed layer htTree lf)
        (xmssAuthF h skSeed layer htTree lf) k =
      some (xmssNodeF h skSeed layer htTree k (lf / 2 ^ k))
  | 0, _ => by simp [xmssClimbOptF, xmssNodeF]
  | k + 1, hk => by
    have hkl : k < htH layer := by omega
    unfold xmssClimbOptF
    rw [xmssClimbOptF_eq h skSeed layer htTree lf hlf k (by omega)]
    simp only [Bind.bind, Option.bind, dif_pos hkl]
    set idx := lf / 2 ^ k
    set sibIdx := idx ^^^ 1
    set cnt := xmssLevelCount (htN layer) k
    have hidx_lt : idx < cnt := div_pow_lt_xmssLevelCount (htN layer) lf hlf k
    have hdiv : lf / 2 ^ (k + 1) = idx / 2 := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
    rw [hdiv]
    conv_rhs => rw [xmssNodeF]
    dsimp only [xmssAuthF]
    have hxor := nat_xor_one idx
    by_cases hsib : sibIdx < cnt
    · rw [if_pos hsib, if_pos hsib]
      have hpair : 2 * (idx / 2) + 1 < cnt := by
        have hr := pair_right_eq idx
        by_cases hm : idx % 2 = 0 <;> (simp only [hm, ↓reduceIte] at hr; omega)
      rw [if_pos hpair]
      have hl : 2 * (idx / 2) = if idx % 2 = 0 then idx else sibIdx := (pair_left_eq idx).symm
      have hr : 2 * (idx / 2) + 1 = if idx % 2 = 0 then sibIdx else idx := (pair_right_eq idx).symm
      by_cases hm : idx % 2 = 0
      · rw [if_pos hm] at hl hr; rw [if_pos hm, if_pos hm, hr, hl]
      · rw [if_neg hm] at hl hr; rw [if_neg hm, if_neg hm, hr, hl]
    · have hsib' : ¬ (lf / 2 ^ k ^^^ 1 < xmssLevelCount (htN layer) k) := hsib
      simp only [hsib, hsib', ↓reduceIte]
      have hnotpair : ¬ (2 * (idx / 2) + 1 < cnt) := by
        by_cases hm : idx % 2 = 0 <;> (simp only [hm, ↓reduceIte] at hxor; omega)
      have heven : 2 * (idx / 2) = idx := by
        by_cases hm : idx % 2 = 0 <;> (simp only [hm, ↓reduceIte] at hxor; omega)
      rw [if_neg hnotpair, heven]

/-- The honest R2a climb reaches the raw root of its tree. -/
private theorem xmssClimbRootF_eq (h : Hash) (skSeed : Node) (layer : Fin 4) (htTree : BitVec 64)
    (lf : Nat) (hlf : lf < htN layer) :
    xmssClimbRootF h layer htTree lf (wotsLeafRootF h skSeed layer htTree lf)
      (xmssAuthF h skSeed layer htTree lf) = some (xmssRootF h skSeed layer htTree) := by
  have hH := htH_pos layer
  have hlf_pow : lf < 2 ^ htH layer := lt_of_lt_of_le hlf (htN_le_pow layer)
  have hidx : lf / 2 ^ (htH layer - 1) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num)))]
    calc lf < 2 ^ htH layer := hlf_pow
      _ = 2 * 2 ^ (htH layer - 1) := by rw [← pow_succ']; congr 1; omega
  have hcnt := xmssLevelCount_pre_top layer
  unfold xmssClimbRootF
  rw [xmssClimbOptF_eq h skSeed layer htTree lf hlf (htH layer - 1) (by omega)]
  simp only [Bind.bind, Option.bind]
  have h01 : lf / 2 ^ (htH layer - 1) = 0 ∨ lf / 2 ^ (htH layer - 1) = 1 :=
    Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hidx)
  have hx : (lf / 2 ^ (htH layer - 1)) ^^^ 1 < 2 := by
    rcases h01 with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  have hsib : xmssAuthF h skSeed layer htTree lf ⟨htH layer - 1, by omega⟩ =
      xmssNodeF h skSeed layer htTree (htH layer - 1) ((lf / 2 ^ (htH layer - 1)) ^^^ 1) := by
    unfold xmssAuthF
    dsimp only
    rw [if_pos (by rw [hcnt]; exact hx)]
  rw [hsib]
  unfold xmssRootF
  rcases h01 with h0 | h1
  · rw [h0]; rfl
  · rw [h1]; rfl

private theorem v3VerifyHtLayerF_sign (h : Hash) (skSeed : Node) (treeIdx : Fin HT_TOTAL_TREES)
    (l : Fin 4) (cur : BitVec 256) (lsig : HtLayerSig l) (root : BitVec 256)
    (hs : v3SignHtLayerF h skSeed treeIdx.val l cur = some (lsig, root)) :
    v3VerifyHtLayerF h treeIdx.val l lsig cur = some root := by
  unfold v3SignHtLayerF at hs
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
  set lf := htLeafIdx treeIdx.val l
  set ta := htTreeAddr treeIdx.val l
  set auth := xmssAuthF h skSeed l ta lf
  cases hfc : findWotsCtrF h l lf ta cur (carryTarget l (auth (authZero l))) with
  | none => rw [hfc] at hs; simp at hs
  | some ctr =>
    rw [hfc] at hs
    dsimp only at hs
    injection hs with hp
    obtain ⟨hl, hr⟩ := Prod.mk.inj hp
    rw [← hl, ← hr]
    obtain ⟨pass, -, hlt⟩ := findCtrAux_spec _ (htGm l + 1) 0 ctr hfc
    have hctr_lt : ctr < 2 ^ htCtrBits l := by
      have hgm : htGm l + 1 = 2 ^ htCtrBits l := by fin_cases l <;> decide
      omega
    set dig := loNode (h (reqWotsDigest l.val lf ctr ta cur))
    simp only [wotsAcceptC, Bool.and_eq_true, decide_eq_true_eq] at pass
    obtain ⟨valid, payload⟩ := pass
    unfold v3VerifyHtLayerF
    dsimp only
    have hctreq : (BitVec.ofNat (htCtrBits l) ctr).toNat = ctr := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctr_lt]
    rw [hctreq]
    change (if (!wotsValidC l dig.1 dig.2) = true then none else _) = _
    rw [valid]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hends :
        (fun c : Fin (htL l) =>
          let d := extractDigitC l dig.1 dig.2 c
          wotsChainF h l lf c.val ta
            (wotsChainF h l lf c.val ta (wotsSkF h skSeed l ta lf c.val) 0
              (extractDigitC l dig.1 dig.2 c))
            d (htW l - 1 - d)) =
        (fun c : Fin (htL l) =>
          wotsChainF h l lf c.val ta (wotsSkF h skSeed l ta lf c.val) 0 (htW l - 1)) := by
      funext c
      dsimp only
      have hle : extractDigitC l dig.1 dig.2 c ≤ htW l - 1 := by
        have := extractDigitC_lt l _ _ valid c; omega
      simpa only [Nat.zero_add, Nat.add_sub_cancel' hle] using
        wotsChainF_add h l lf c.val ta (wotsSkF h skSeed l ta lf c.val) 0
          (extractDigitC l dig.1 dig.2 c) (htW l - 1 - extractDigitC l dig.1 dig.2 c)
    rw [hends]
    have hauth : Function.update (Function.update auth (authZero l) (carryClear l (auth (authZero l))))
        (authZero l)
        (carrySplice l ((Function.update auth (authZero l) (carryClear l (auth (authZero l)))) (authZero l))
          (payloadC l dig.1 dig.2)) = auth := by
      rw [Function.update_self, payload, carrySplice_clear, Function.update_idem,
        Function.update_eq_self]
    rw [hauth]
    have hlf_lt : lf < htN l := htLeafIdx_lt_htN treeIdx l
    exact xmssClimbRootF_eq h skSeed l ta lf hlf_lt

/-- The root returned by an honest layer signer is the raw root of its tree. -/
theorem v3SignHtLayerF_root (h : Hash) (skSeed : Node) (treeIdx : Nat) (l : Fin 4) (cur : BitVec 256)
    (lsig : HtLayerSig l) (root : BitVec 256)
    (hs : v3SignHtLayerF h skSeed treeIdx l cur = some (lsig, root)) :
    root = xmssRootF h skSeed l (htTreeAddr treeIdx l) := by
  unfold v3SignHtLayerF at hs
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
  cases hfc : findWotsCtrF h l (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) cur
      (carryTarget l (xmssAuthF h skSeed l (htTreeAddr treeIdx l) (htLeafIdx treeIdx l) (authZero l))) with
  | none => rw [hfc] at hs; simp at hs
  | some c =>
    rw [hfc] at hs; dsimp only at hs
    injection hs with hp
    exact ((Prod.mk.inj hp).2).symm

set_option maxRecDepth 8192 in
/-- The honest R2a BGS part verifies to the raw BGS root. -/
private theorem bgsVerifyF_honest (h : Hash) (skSeed : Node) (dec : HMsgDecoded) :
    bgsVerifyF h dec (bgsSignUPathF h skSeed (BitVec.ofNat 64 dec.treeIdx.val) dec.uIdx.val)
      (fun ri =>
        let ow := if _h0 : ri.val = 0 then dec.uIdx.val else (dec.leaves6 ⟨ri.val - 1, by omega⟩).val
        bgsSignRound6F h skSeed (BitVec.ofNat 64 dec.treeIdx.val) ri ow (dec.leaves6 ri).val (dec.cws6 ri))
      (bgsSignRound5F h skSeed (BitVec.ofNat 64 dec.treeIdx.val) (dec.leaves6 ⟨6, by decide⟩).val
        dec.leaf7.val dec.cw7) =
    bgsRootF h skSeed (BitVec.ofNat 64 dec.treeIdx.val) := by
  unfold bgsVerifyF
  set tIdx := BitVec.ofNat 64 dec.treeIdx.val with htIdx
  have hrounds : ∀ k ≤ 8,
      bgsVerifyRoundsF h dec
        (fun ri =>
          bgsSignRound6F h skSeed tIdx ri
            (if _h0 : ri.val = 0 then dec.uIdx.val else (dec.leaves6 ⟨ri.val - 1, by omega⟩).val)
            (dec.leaves6 ri).val (dec.cws6 ri))
        (bgsSignRound5F h skSeed tIdx (dec.leaves6 ⟨6, by decide⟩).val dec.leaf7.val dec.cw7) k =
      if hk : k = 0 then (0#64, 0#64, 0#1)
      else bgsRoundRootF h skSeed tIdx (8 - k)
        (if h8 : 8 - k = 0 then dec.uIdx.val else (dec.leaves6 ⟨8 - k - 1, by omega⟩).val) := by
    intro k
    induction k with
    | zero => intro _; simp [bgsVerifyRoundsF]
    | succ k ih =>
      intro hk
      have hk8 : k < 8 := by omega
      unfold bgsVerifyRoundsF
      rw [ih (by omega)]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceDIte, show ¬ (1 = 0) by decide, show 8 - 1 = 7 by decide,
          show ¬ (7 = 0) by decide]
        exact bgsVerifyRound5F_eq_of_lt h skSeed tIdx
          (dec.leaves6 ⟨6, by decide⟩).val dec.leaf7.val dec.leaf7.isLt dec.cw7
      · simp only [hk0, hk8, ↓reduceDIte, show ¬ (k + 1 = 0) by omega,
          show 8 - (k + 1) = 7 - k by omega]
        have hnr :
            bgsRoundRootF h skSeed tIdx (8 - k)
              (if h8 : 8 - k = 0 then dec.uIdx.val else (dec.leaves6 ⟨8 - k - 1, by omega⟩).val) =
            bgsNextRootsF h skSeed tIdx (7 - k) (dec.leaves6 ⟨7 - k, by omega⟩).val := by
          unfold bgsNextRootsF
          have hlt7 : 7 - k < 7 := by omega
          have hne8 : ¬ (8 - k = 0) := by omega
          simp only [hlt7, hne8, ↓reduceDIte, ↓reduceIte]
          have heq1 : 8 - k = 7 - k + 1 := by omega
          have heq2 : (⟨8 - k - 1, by omega⟩ : Fin 7) = ⟨7 - k, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq2, heq1]
        rw [hnr]
        exact bgsVerifyRound6F_eq_of_lt h skSeed tIdx ⟨7 - k, by omega⟩ _
          (dec.leaves6 ⟨7 - k, by omega⟩).val (dec.leaves6 _).isLt (dec.cws6 ⟨7 - k, by omega⟩)
  have hr8 : bgsVerifyRoundsF h dec
        (fun ri =>
          bgsSignRound6F h skSeed tIdx ri
            (if _h0 : ri.val = 0 then dec.uIdx.val else (dec.leaves6 ⟨ri.val - 1, by omega⟩).val)
            (dec.leaves6 ri).val (dec.cws6 ri))
        (bgsSignRound5F h skSeed tIdx (dec.leaves6 ⟨6, by decide⟩).val dec.leaf7.val dec.cw7) 8 =
      bgsRoundRootF h skSeed tIdx 0 dec.uIdx.val := by
    rw [hrounds 8 (le_refl _), dif_neg (by decide : ¬ (8 = 0)), dif_pos (by decide : 8 - 8 = 0)]
  rw [hr8]
  dsimp only
  rw [bgsVerifyTopClimbF_eq h skSeed tIdx dec.uIdx.val dec.uIdx.isLt 3 (by decide)]
  have hu : dec.uIdx.val / 2 ^ 3 < 2 := by have := dec.uIdx.isLt; omega
  have h01 : dec.uIdx.val / 2 ^ 3 = 0 ∨ dec.uIdx.val / 2 ^ 3 = 1 :=
    Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hu)
  have hsib : bgsSignUPathF h skSeed tIdx dec.uIdx.val ⟨3, by decide⟩ =
      bgsTopNodeF h skSeed tIdx 1 ((dec.uIdx.val / 2 ^ 3) ^^^ 1) := by
    simp only [bgsSignUPathF, Nat.sub_self, Nat.zero_add]
  have e43 : (4 : Nat) - 3 = 1 := rfl
  rw [hsib, e43]
  unfold bgsRootF
  rcases h01 with h0 | h1
  · rw [h0, show (0 : Nat) / 2 = 0 from rfl, show (0 : Nat) ^^^ 1 = 1 by decide,
      if_pos (show (0 : Nat) % 2 = 0 from rfl), if_pos (show (0 : Nat) % 2 = 0 from rfl)]
  · rw [h1, show (1 : Nat) / 2 = 0 from rfl, show (1 : Nat) ^^^ 1 = 0 by decide,
      if_neg (show ¬ ((1 : Nat) % 2 = 0) by decide), if_neg (show ¬ ((1 : Nat) % 2 = 0) by decide)]

/-- Deterministic correctness: whenever `v3SignStructF h sk msg = some sig`,
`v3VerifyStructF h msg (v3KeygenF h sk) sig = true`. -/
theorem v3_correct_det (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig)
    (hs : v3SignStructF h sk msg = some sig) :
    v3VerifyStructF h msg (v3KeygenF h sk) sig = true := by
  unfold v3SignStructF at hs
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
  set skSeed := skSeedOf sk
  set skPrf := skPrfOf sk
  set r := saltNode (h (reqPrfMsg skPrf msg))
  set f := saltCtr (h (reqPrfMsg skPrf msg))
  cases hfc : findFtsCtrF h r f msg with
  | none => rw [hfc] at hs; simp at hs
  | some pos =>
    rw [hfc] at hs; dsimp only at hs
    have hfts_spec := findCtrAux_spec _ (BGS_GM + 1) 0 pos hfc
    have hfts_lt : f < 2 ^ 17 := saltCtr_lt _
    set dec := decodeHMsg (h (reqHMsg f (foldSalt r pos) msg))
    set tIdx := BitVec.ofNat 64 dec.treeIdx.val
    set rBgs := bgsRootF h skSeed tIdx
    cases h0 : v3SignHtLayerF h skSeed dec.treeIdx.val ⟨0, by decide⟩ rBgs with
    | none => rw [h0] at hs; simp at hs
    | some p0 =>
      rcases p0 with ⟨ls0, r0⟩
      rw [h0] at hs; dsimp only at hs
      cases h1 : v3SignHtLayerF h skSeed dec.treeIdx.val ⟨1, by decide⟩ r0 with
      | none => rw [h1] at hs; simp at hs
      | some p1 =>
        rcases p1 with ⟨ls1, r1⟩
        rw [h1] at hs; dsimp only at hs
        cases h2 : v3SignHtLayerF h skSeed dec.treeIdx.val ⟨2, by decide⟩ r1 with
        | none => rw [h2] at hs; simp at hs
        | some p2 =>
          rcases p2 with ⟨ls2, r2⟩
          rw [h2] at hs; dsimp only at hs
          cases h3 : v3SignHtLayerF h skSeed dec.treeIdx.val ⟨3, by decide⟩ r2 with
          | none => rw [h3] at hs; simp at hs
          | some p3 =>
            rcases p3 with ⟨ls3, r3⟩
            rw [h3] at hs; dsimp only at hs
            injection hs with hsig
            subst hsig
            unfold v3VerifyStructF
            dsimp only
            have hctreq : (BitVec.ofNat 17 f).toNat = f := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfts_lt]
            rw [hctreq, hfts_spec.1]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [bgsVerifyF_honest h skSeed dec]
            rw [v3VerifyHtLayerF_sign h skSeed dec.treeIdx ⟨0, by decide⟩ rBgs ls0 r0 h0]; dsimp only
            rw [v3VerifyHtLayerF_sign h skSeed dec.treeIdx ⟨1, by decide⟩ r0 ls1 r1 h1]; dsimp only
            rw [v3VerifyHtLayerF_sign h skSeed dec.treeIdx ⟨2, by decide⟩ r1 ls2 r2 h2]; dsimp only
            rw [v3VerifyHtLayerF_sign h skSeed dec.treeIdx ⟨3, by decide⟩ r2 ls3 r3 h3]; dsimp only
            have hr3 : r3 = xmssRootF h skSeed ⟨3, by decide⟩ 0#64 := by
              rw [v3SignHtLayerF_root h skSeed _ _ _ _ _ h3]
              congr 1
              unfold htTreeAddr layerShift htH
              have hlt37 : dec.treeIdx.val < 2 ^ 37 :=
                lt_of_lt_of_le dec.treeIdx.isLt (by unfold HT_TOTAL_TREES; decide)
              have hdiv0 : dec.treeIdx.val / 2 ^ (28 + 9) = 0 := Nat.div_eq_of_lt hlt37
              rw [hdiv0]
            rw [hr3, v3KeygenF, unpackNode16_packNode16]
            simp [skSeed]

end ShrincsGolfCandidate.R2a.Spec

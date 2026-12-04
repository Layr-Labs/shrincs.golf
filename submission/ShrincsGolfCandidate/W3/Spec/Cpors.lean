import ShrincsGolfCandidate.W3.Spec.Thash
import Mathlib.Data.List.Sort

/-!
# Wave 3 Chained PORS+FP (`B2`: `c = 2`, single tree `a = 17`, `k = 9`, `m_max = 92`)

* Word-aligned `H_msg` digest unpacking: `pos = d[0,43)`, `powVal = d[48,64)`, and
  `f_j = d[64·(1 + j/3) + 18·(j % 3), +18)` for `j < 9`, with `idx_j = f_j >>> 1` (17 bits) and
  `h_j = f_j & 1`.
* Acceptance (`cpAccept`): `powVal < 37500`, the 9 fields sorted ascending (`cpSorted`) have
  strictly ascending indices, and the Octopus auth size is `octSize ≤ 92`.
* One height-17 tree over leaves `g < 2^17`; leaf `g` is `x₂` of the chain `x₀ → x₁ → x₂`
  (`x₀` from the 2-in-1 PRF, `x_{s+1} = H(chain g s, x_s)`).
* `cpSign`: depth-first construction of the whole tree (exact query order) followed by a pure
  harvest (`cpHarvest`) of the revealed chain values `x_{h_j}` (ascending index order) and the
  level-ordered Octopus auth nodes (zero-padded to 92 slots).
* `cpVerify`: chain completion in sorted order, then the level-ordered Octopus climb (levels
  `0..16`, ascending node index, one auth slot consumed per node whose sibling is absent).
* `cpVerifyCompressions`: exact verifier compression count, universally `≤ 171`.
-/

namespace ShrincsGolfCandidate.W3.Spec
open ShrincsGolf OracleComp

/-! ### `H_msg` digest unpacking -/

def hmsgPos (d : BitVec 256) : BitVec 43 := d.extractLsb' 0 43

/-- 16-bit PoW field `d[48, 64)` (top 16 bits of word 0). -/
def powVal (d : BitVec 256) : BitVec 16 := d.extractLsb' 48 16

def powGood (d : BitVec 256) : Bool := decide ((powVal d).toNat < POW_THRESH)

/-- Bit offset of the 18-bit field `f_j`: three fields per 64-bit word in words 1..3. -/
def fieldOff (j : Nat) : Nat := 64 * (1 + j / 3) + 18 * (j % 3)

/-- The 18-bit field `f_j = (idx_j << 1) | h_j`. -/
def hmsgField (d : BitVec 256) (j : Fin 9) : BitVec 18 := d.extractLsb' (fieldOff j.val) 18

/-- The 9 fields sorted ascending (equivalently by index, then height). -/
def cpSorted (d : BitVec 256) : List Nat :=
  (List.ofFn (fun j : Fin 9 => (hmsgField d j).toNat)).insertionSort (· ≤ ·)

/-- Sorted leaf indices (`f >>> 1`). -/
def cpIdxs (d : BitVec 256) : List Nat := (cpSorted d).map (· / CP_C)

/-- Strictly ascending check on a list of naturals. -/
def ascStrict : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x < y) && ascStrict (y :: rest)
termination_by l => l.length

/-! ### Octopus combinatorics (pure) -/

/-- One Octopus level on a strictly ascending list of node indices: the parent list and the
number of auth nodes consumed (one per node whose sibling is absent). -/
def octStep : List Nat → List Nat × Nat
  | [] => ([], 0)
  | [x] => ([x / 2], 1)
  | x :: y :: rest =>
      if x / 2 = y / 2 then
        ((x / 2) :: (octStep rest).1, (octStep rest).2)
      else
        ((x / 2) :: (octStep (y :: rest)).1, (octStep (y :: rest)).2 + 1)
termination_by l => l.length

/-- Octopus auth size over `rem` levels. -/
def octSizeAux : Nat → List Nat → Nat
  | 0, _ => 0
  | rem + 1, l => (octStep l).2 + octSizeAux rem (octStep l).1

/-- Number of internal node hashes over `rem` levels (sum of parent-list lengths). -/
def octNodesAux : Nat → List Nat → Nat
  | 0, _ => 0
  | rem + 1, l => (octStep l).1.length + octNodesAux rem (octStep l).1

/-- Octopus auth size of a sorted leaf index list (levels `0..16`). -/
def octSize (idxs : List Nat) : Nat := octSizeAux CP_A idxs

/-- Number of internal node hashes performed by the verifier. -/
def octNodes (idxs : List Nat) : Nat := octNodesAux CP_A idxs

/-- `H_msg` acceptance: PoW, strictly ascending indices, and Octopus size `≤ 92`. -/
def cpAccept (d : BitVec 256) : Bool :=
  powGood d && ascStrict (cpIdxs d) && decide (octSize (cpIdxs d) ≤ CP_MMAX)

/-! ### Signature structure -/

/-- CPORS signature part (`1,616 B`). -/
structure CpSig where
  chain : Fin 9 → Bytes 16
  oct : Fin 92 → Bytes 16

/-- Unused Octopus slots `m .. 91` must be zero (strong unforgeability). -/
def octPadZero (oct : Fin 92 → Bytes 16) (m : Nat) : Bool :=
  (List.finRange 92).all (fun i => decide (i.val < m) || oct i == 0#128)

/-! ### Addressing -/

/-- Sibling index. -/
def sibIdx (x : Nat) : Nat := if x % 2 = 0 then x + 1 else x - 1

/-! ### Chains -/

/-- Run `steps` chain steps of leaf `g` starting at step `start`. -/
def cpChain (pos : BitVec 43) (g : Nat) : Nat → Nat → Bytes 16 → OracleComp HashSpec (Bytes 16)
  | _, 0, x => pure x
  | start, steps + 1, x => do
      let next ← hashCpChain pos g start x
      cpChain pos g (start + 1) steps next

/-- Full chain of leaf `g` from `x₀`: returns the leaf `x₂` and the table `h ↦ x_h` (`h < 2`). -/
def cpLeaf (pos : BitVec 43) (g : Nat) (x0 : Bytes 16) :
    OracleComp HashSpec (Bytes 16 × (Nat → Bytes 16)) := do
  let x1 ← hashCpChain pos g 0 x0
  let x2 ← hashCpChain pos g 1 x1
  pure (x2, fun h => if h = 0 then x0 else x1)

/-! ### Signing: depth-first tree construction and pure harvest -/

/-- Value tables of a CPORS subtree: `chain g h = x_h` of leaf `g` (`h < 2`) and
`node l n` = node of height `l` and index `n` (`l = 0` is the leaf `x₂`). -/
structure CpTab where
  chain : Nat → Nat → Bytes 16
  node : Nat → Nat → Bytes 16

/-- Subtree of height `t + 1` over leaf pairs `startPair .. startPair + 2^t - 1`
(leaves `2·startPair .. 2·(startPair + 2^t) - 1`), depth-first. -/
def cpTree (pos : BitVec 43) (sk : SecretKey) : (t : Nat) → (startPair : Nat) →
    OracleComp HashSpec (Bytes 16 × CpTab)
  | 0, sp => do
      let (s0, s1) ← hashPrf2Cp pos sp sk
      let (l0, c0) ← cpLeaf pos (2 * sp) s0
      let (l1, c1) ← cpLeaf pos (2 * sp + 1) s1
      let p ← hashCpNode pos 1 sp l0 l1
      pure (p,
        { chain := fun g h => if g = 2 * sp then c0 h else c1 h
          node := fun l n =>
            if l = 0 then (if n = 2 * sp then l0 else l1) else p })
  | t + 1, sp => do
      let (lr, lt) ← cpTree pos sk t sp
      let (rr, rt) ← cpTree pos sk t (sp + 2 ^ t)
      let p ← hashCpNode pos (t + 2) (sp / 2 ^ (t + 1)) lr rr
      pure (p,
        { chain := fun g h => if g < 2 * (sp + 2 ^ t) then lt.chain g h else rt.chain g h
          node := fun l n =>
            if l = t + 2 then p
            else if n * 2 ^ l < 2 * (sp + 2 ^ t) then lt.node l n else rt.node l n })

/-- Root-only depth-first subtree (same query order, no tables). -/
def cpTreeRoot (pos : BitVec 43) (sk : SecretKey) : (t : Nat) → (startPair : Nat) →
    OracleComp HashSpec (Bytes 16)
  | 0, sp => do
      let (s0, s1) ← hashPrf2Cp pos sp sk
      let (l0, _) ← cpLeaf pos (2 * sp) s0
      let (l1, _) ← cpLeaf pos (2 * sp + 1) s1
      hashCpNode pos 1 sp l0 l1
  | t + 1, sp => do
      let lr ← cpTreeRoot pos sk t sp
      let rr ← cpTreeRoot pos sk t (sp + 2 ^ t)
      hashCpNode pos (t + 2) (sp / 2 ^ (t + 1)) lr rr

private theorem bind_map_fst_f {α β γ : Type} (c : OracleComp HashSpec (α × β))
    (f : α → OracleComp HashSpec γ) :
    (c >>= fun p => f p.1) = (Prod.fst <$> c) >>= f := by
  rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_def, pure_bind]

theorem cpTree_fst_eq_root (pos : BitVec 43) (sk : SecretKey) (t : Nat) :
    ∀ (sp : Nat), Prod.fst <$> cpTree pos sk t sp = cpTreeRoot pos sk t sp := by
  induction t with
  | zero =>
      intro sp
      simp only [cpTree, cpTreeRoot, map_bind, map_pure, bind_pure]
  | succ t ih =>
      intro sp
      simp only [cpTree, cpTreeRoot, map_bind, map_pure, bind_pure]
      calc _ = (cpTree pos sk t sp >>= fun l =>
            cpTreeRoot pos sk t (sp + 2 ^ t) >>= fun r =>
              hashCpNode pos (t + 2) (sp / 2 ^ (t + 1)) l.1 r) := by
            refine bind_congr fun l => ?_
            rw [bind_map_fst_f _ (fun r => hashCpNode pos (t + 2) (sp / 2 ^ (t + 1)) l.1 r),
              ih (sp + 2 ^ t)]
        _ = (Prod.fst <$> cpTree pos sk t sp) >>= fun l =>
            cpTreeRoot pos sk t (sp + 2 ^ t) >>= fun r =>
              hashCpNode pos (t + 2) (sp / 2 ^ (t + 1)) l r :=
            bind_map_fst_f _ (fun l => cpTreeRoot pos sk t (sp + 2 ^ t) >>= fun r =>
              hashCpNode pos (t + 2) (sp / 2 ^ (t + 1)) l r)
        _ = _ := by rw [ih sp]

/-- One level of the pure Octopus harvest: parents and the auth values emitted in order. -/
def octHarvestStep (tab : CpTab) (l : Nat) : List Nat → List Nat × List (Bytes 16)
  | [] => ([], [])
  | [x] => ([x / 2], [tab.node l (sibIdx x)])
  | x :: y :: rest =>
      if x / 2 = y / 2 then
        ((x / 2) :: (octHarvestStep tab l rest).1, (octHarvestStep tab l rest).2)
      else
        ((x / 2) :: (octHarvestStep tab l (y :: rest)).1,
          tab.node l (sibIdx x) :: (octHarvestStep tab l (y :: rest)).2)
termination_by l => l.length

/-- Octopus harvest over `rem` levels starting at level `l`. -/
def octHarvestAux (tab : CpTab) : Nat → Nat → List Nat → List (Bytes 16)
  | 0, _, _ => []
  | rem + 1, l, nodes =>
      (octHarvestStep tab l nodes).2 ++ octHarvestAux tab rem (l + 1) (octHarvestStep tab l nodes).1

/-- Pure harvest of the CPORS signature from the full-tree tables. -/
def cpHarvest (tab : CpTab) (sorted : List Nat) : CpSig :=
  let auth := octHarvestAux tab CP_A 0 (sorted.map (· / CP_C))
  { chain := fun j =>
      let f := sorted.getD j.val 0
      tab.chain (f / CP_C) (f % CP_C)
    oct := fun i => auth.getD i.val 0#128 }

/-- CPORS signing (`458,751` compressions): builds the whole height-17 tree depth-first and
harvests the signature for the sorted fields. -/
def cpSign (pos : BitVec 43) (sorted : List Nat) (sk : SecretKey) :
    OracleComp HashSpec (Bytes 16 × CpSig) := do
  let (root, tab) ← cpTree pos sk (CP_HEIGHT - 1) 0
  pure (root, cpHarvest tab sorted)

/-- Pure CPORS root depending only on `(pos, sk)`. -/
def cpRootPure (pos : BitVec 43) (sk : SecretKey) : OracleComp HashSpec (Bytes 16) :=
  cpTreeRoot pos sk (CP_HEIGHT - 1) 0

theorem cpSign_fst_eq_pure (pos : BitVec 43) (sorted : List Nat) (sk : SecretKey) :
    Prod.fst <$> cpSign pos sorted sk = cpRootPure pos sk := by
  simp only [cpSign, cpRootPure, map_bind, map_pure]
  rw [← cpTree_fst_eq_root]
  simp only [map_eq_bind_pure_comp, Function.comp_def]

/-! ### Verification -/

/-- Recover the leaves of the selected chains in sorted order: entry `j` is `(idx_j, x₂)`
computed from the revealed `x_{h_j}`. -/
def cpLeavesV (pos : BitVec 43) (chain : Fin 9 → Bytes 16) :
    List Nat → Nat → OracleComp HashSpec (List (Nat × Bytes 16))
  | [], _ => pure []
  | f :: rest, j => do
      let leaf ← cpChain pos (f / CP_C) (f % CP_C) (CP_C - f % CP_C)
        (chain ⟨j % 9, Nat.mod_lt _ (by decide)⟩)
      let tl ← cpLeavesV pos chain rest (j + 1)
      pure ((f / CP_C, leaf) :: tl)

/-- One verifier Octopus level at height `l` (children) on an ascending `(index, value)` list. -/
def octLevel (pos : BitVec 43) (l : Nat) :
    List (Nat × Bytes 16) → List (Bytes 16) →
    OracleComp HashSpec (List (Nat × Bytes 16) × List (Bytes 16))
  | [], auth => pure ([], auth)
  | [(x, v)], auth => do
      let a := auth.headD 0#128
      let p ← if x % 2 = 0 then hashCpNode pos (l + 1) (x / 2) v a
        else hashCpNode pos (l + 1) (x / 2) a v
      pure ([(x / 2, p)], auth.tail)
  | (x, v) :: (y, w) :: rest, auth =>
      if x / 2 = y / 2 then do
        let p ← hashCpNode pos (l + 1) (x / 2) v w
        let r ← octLevel pos l rest auth
        pure ((x / 2, p) :: r.1, r.2)
      else do
        let a := auth.headD 0#128
        let p ← if x % 2 = 0 then hashCpNode pos (l + 1) (x / 2) v a
          else hashCpNode pos (l + 1) (x / 2) a v
        let r ← octLevel pos l ((y, w) :: rest) auth.tail
        pure ((x / 2, p) :: r.1, r.2)
termination_by nodes _ => nodes.length

/-- Verifier Octopus climb over `rem` levels starting at level `l`. -/
def octClimb (pos : BitVec 43) :
    Nat → Nat → List (Nat × Bytes 16) → List (Bytes 16) →
    OracleComp HashSpec (List (Nat × Bytes 16) × List (Bytes 16))
  | 0, _, nodes, auth => pure (nodes, auth)
  | rem + 1, l, nodes, auth => do
      let (nodes', auth') ← octLevel pos l nodes auth
      octClimb pos rem (l + 1) nodes' auth'

/-- CPORS verification: returns the candidate CPORS root (the value of the single node left
after 17 levels). -/
def cpVerify (pos : BitVec 43) (sorted : List Nat) (sig : CpSig) :
    OracleComp HashSpec (Bytes 16) := do
  let leaves ← cpLeavesV pos sig.chain sorted 0
  let (top, _) ← octClimb pos CP_A 0 leaves (List.ofFn sig.oct)
  pure (top.headD (0, 0#128)).2

/-- Total chain-completion steps `Σ (2 - h_j)`. -/
def cpChainSteps (sorted : List Nat) : Nat :=
  sorted.foldl (fun acc f => acc + (CP_C - f % CP_C)) 0

/-- Exact CPORS verifier compression count. -/
def cpVerifyCompressions (sorted : List Nat) : Nat :=
  cpChainSteps sorted + octNodes (sorted.map (· / CP_C))

/-! ### Universal bounds -/

theorem octStep_length_le : ∀ (l : List Nat), (octStep l).1.length ≤ l.length
  | [] => by rw [octStep]; try simp
  | [x] => by rw [octStep]; try simp
  | x :: y :: rest => by
      rw [octStep]
      split_ifs
      · have := octStep_length_le rest
        simp only [List.length_cons]; omega
      · have := octStep_length_le (y :: rest)
        simp only [List.length_cons] at this ⊢; omega
termination_by l => l.length

theorem octNodesAux_le : ∀ (rem : Nat) (l : List Nat), octNodesAux rem l ≤ rem * l.length
  | 0, _ => by simp [octNodesAux]
  | rem + 1, l => by
      simp only [octNodesAux]
      have h1 := octStep_length_le l
      have h2 := octNodesAux_le rem (octStep l).1
      have h3 : rem * (octStep l).1.length ≤ rem * l.length := Nat.mul_le_mul_left _ h1
      rw [Nat.succ_mul]; omega

private theorem foldl_chain_le : ∀ (l : List Nat) (init : Nat),
    l.foldl (fun acc f => acc + (CP_C - f % CP_C)) init ≤ init + CP_C * l.length
  | [], init => by simp
  | f :: rest, init => by
      simp only [List.foldl_cons, List.length_cons]
      have := foldl_chain_le rest (init + (CP_C - f % CP_C))
      have hle : CP_C - f % CP_C ≤ CP_C := Nat.sub_le _ _
      rw [Nat.mul_succ]; omega

theorem cpSorted_length (d : BitVec 256) : (cpSorted d).length = CP_K := by
  unfold cpSorted
  rw [List.length_insertionSort, List.length_ofFn]
  rfl

theorem cpVerifyCompressions_le (d : BitVec 256) :
    cpVerifyCompressions (cpSorted d) ≤ CP_VERIFY_MAX_COMPRESSIONS := by
  have h1 := foldl_chain_le (cpSorted d) 0
  have h2 := octNodesAux_le CP_A ((cpSorted d).map (· / CP_C))
  rw [List.length_map, cpSorted_length] at h2
  rw [cpSorted_length] at h1
  unfold cpVerifyCompressions cpChainSteps octNodes CP_VERIFY_MAX_COMPRESSIONS
  unfold CP_K CP_A CP_C at *
  omega

end ShrincsGolfCandidate.W3.Spec

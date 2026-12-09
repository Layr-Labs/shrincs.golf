import ShrincsGolfCandidate.M167_2832.Params

/-!
# `M167_2832` Wire Framing & Domain Separation (`Wire.lean`)

Bit-exact framing matching `wave3_ref.c` and `origin/master` `Bgs4/Wire.lean`, with raw 95-bit `RVal`,
6-block `wireWotsLeaf`, guardless `wireBgsMerge`, and merged `wireHWots`.
Proves exact block counts, domain-tag separation, and full injectivity for every constructor.
-/

namespace ShrincsGolfCandidate.M167_2832.Wire

open ShrincsGolf ShrincsGolfCandidate.M167_2832

/-! ### Word packing and extraction -/

def packWords (k : Nat) (w : Nat → BitVec 64) : BitVec (64 * k) :=
  BitVec.ofNat (64 * k) (∑ i ∈ Finset.range k, (w i).toNat * 2 ^ (64 * i))

def unpackWord {n : Nat} (v : BitVec n) (j : Nat) : BitVec 64 :=
  v.extractLsb' (64 * j) 64

private theorem sum_lt_pow (k : Nat) (w : Nat → BitVec 64) :
    (∑ i ∈ Finset.range k, (w i).toNat * 2 ^ (64 * i)) < 2 ^ (64 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_succ, pow_add]
    have hw : (w k).toNat + 1 ≤ 2 ^ 64 := (w k).isLt
    calc
      (∑ i ∈ Finset.range k, (w i).toNat * 2 ^ (64 * i)) + (w k).toNat * 2 ^ (64 * k)
        < 2 ^ (64 * k) + (w k).toNat * 2 ^ (64 * k) := Nat.add_lt_add_right ih _
      _ = ((w k).toNat + 1) * 2 ^ (64 * k) := by ring
      _ ≤ 2 ^ 64 * 2 ^ (64 * k) := Nat.mul_le_mul_right _ hw
      _ = 2 ^ (64 * k) * 2 ^ 64 := Nat.mul_comm _ _

theorem packWords_toNat (k : Nat) (w : Nat → BitVec 64) :
    (packWords k w).toNat = ∑ i ∈ Finset.range k, (w i).toNat * 2 ^ (64 * i) := by
  simp only [packWords, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (sum_lt_pow k w)

theorem unpackWord_packWords (k : Nat) (w : Nat → BitVec 64) {j : Nat} (hj : j < k) :
    unpackWord (packWords k w) j = w j := by
  apply BitVec.eq_of_toNat_eq
  simp only [unpackWord, BitVec.extractLsb'_toNat, packWords_toNat, Nat.shiftRight_eq_div_pow]
  have hsplit : (∑ i ∈ Finset.range k, (w i).toNat * 2 ^ (64 * i)) =
      (∑ i ∈ Finset.range j, (w i).toNat * 2 ^ (64 * i)) +
      (w j).toNat * 2 ^ (64 * j) +
      (∑ i ∈ Finset.range (k - (j + 1)), (w (j + 1 + i)).toNat * 2 ^ (64 * (j + 1 + i))) := by
    have h1 : k = (j + 1) + (k - (j + 1)) := by omega
    conv_lhs => rw [h1, Finset.sum_range_add, Finset.sum_range_succ]
  rw [hsplit]
  have hlo : (∑ i ∈ Finset.range j, (w i).toNat * 2 ^ (64 * i)) < 2 ^ (64 * j) := sum_lt_pow j w
  have hhi : ∃ q, (∑ i ∈ Finset.range (k - (j + 1)), (w (j + 1 + i)).toNat * 2 ^ (64 * (j + 1 + i))) =
      q * 2 ^ 64 * 2 ^ (64 * j) := by
    refine ⟨∑ i ∈ Finset.range (k - (j + 1)), (w (j + 1 + i)).toNat * 2 ^ (64 * i), ?_⟩
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have hexp : 64 * (j + 1 + i) = 64 * i + 64 + 64 * j := by omega
    rw [hexp, pow_add, pow_add]
    ring
  rcases hhi with ⟨q, hq⟩
  rw [hq]
  have hcomb : (∑ i ∈ Finset.range j, (w i).toNat * 2 ^ (64 * i)) +
      (w j).toNat * 2 ^ (64 * j) + q * 2 ^ 64 * 2 ^ (64 * j) =
      (∑ i ∈ Finset.range j, (w i).toNat * 2 ^ (64 * i)) +
      ((w j).toNat + q * 2 ^ 64) * 2 ^ (64 * j) := by ring
  rw [hcomb, Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ (64 * j)),
      Nat.div_eq_of_lt hlo, Nat.zero_add, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (w j).isLt

def mkQuery (b : Nat) (hb : 1 ≤ b) (w : Nat → BitVec 64) : Query :=
  ⟨b - 1, BitVec.cast (by omega) (packWords (8 * b) w)⟩

theorem mkQuery_blocks (b : Nat) (hb : 1 ≤ b) (w : Nat → BitVec 64) :
    (mkQuery b hb w).blocks = b := by
  simp [mkQuery, Query.blocks]; omega

theorem query_word (b : Nat) (hb : 1 ≤ b) (w : Nat → BitVec 64) {j : Nat} (hj : j < 8 * b) :
    unpackWord (mkQuery b hb w).2 j = w j := by
  have hcast : unpackWord (mkQuery b hb w).2 j = unpackWord (packWords (8 * b) w) j := by
    apply BitVec.eq_of_toNat_eq
    simp [mkQuery, unpackWord]
  rw [hcast, unpackWord_packWords (8 * b) w hj]

def queryTag (q : Query) : Nat := (q.2.extractLsb' 0 8).toNat

theorem queryTag_mkQuery (b : Nat) (hb : 1 ≤ b) (w : Nat → BitVec 64) :
    queryTag (mkQuery b hb w) = (w 0).toNat % 256 := by
  have hw0 := query_word b hb w (by omega : 0 < 8 * b)
  have h8 : (mkQuery b hb w).2.extractLsb' 0 8 = (w 0).extractLsb' 0 8 := by
    rw [← hw0]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [unpackWord, hi]
  rw [queryTag, h8]
  simp [BitVec.extractLsb'_toNat]

/-! ### Uniform header word 0 and BGS address word 1 -/

def packHdr0 (tag kind layer idx1 idx2 step hiMask : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (
    (tag % 256) +
    (kind % 16) * 2 ^ 8 +
    (layer % 16) * 2 ^ 12 +
    (idx1 % 4096) * 2 ^ 16 +
    (idx2 % 32) * 2 ^ 28 +
    (step % 128) * 2 ^ 33 +
    (hiMask % 2 ^ 24) * 2 ^ 40)

def bgsWord1 (pos bkt owner : Nat) : Nat :=
  (pos % 2 ^ 40) + (bkt % 2 ^ 8) * 2 ^ 40 + (owner % 2 ^ 16) * 2 ^ 48

theorem bgsWord1_lt (pos bkt owner : Nat) : bgsWord1 pos bkt owner < 2 ^ 64 := by
  unfold bgsWord1
  have h1 : pos % 2 ^ 40 ≤ 2 ^ 40 - 1 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have h2 : bkt % 2 ^ 8 ≤ 2 ^ 8 - 1 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have h3 : owner % 2 ^ 16 ≤ 2 ^ 16 - 1 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have hle : (pos % 2 ^ 40) + (bkt % 2 ^ 8) * 2 ^ 40 + (owner % 2 ^ 16) * 2 ^ 48 ≤
      (2 ^ 40 - 1) + (2 ^ 8 - 1) * 2 ^ 40 + (2 ^ 16 - 1) * 2 ^ 48 := by gcongr
  exact lt_of_le_of_lt hle (by norm_num)

def hiMaskOf (nodes : List Node) : Nat :=
  (nodes.zipIdx).foldl (fun acc (nd, i) => acc + nodeHiBit nd * 2 ^ i) 0

private theorem hiMaskOf_lt (nodes : List Node) :
    hiMaskOf nodes < 2 ^ nodes.length := by
  have aux : ∀ (l : List Node) (base acc : Nat),
      acc < 2 ^ base →
      (l.zipIdx base).foldl (fun a (nd, i) => a + nodeHiBit nd * 2 ^ i) acc < 2 ^ (base + l.length) := by
    intro l
    induction l with
    | nil => intro base acc hacc; simpa using hacc
    | cons x xs ih =>
      intro base acc hacc
      simp only [List.zipIdx_cons, List.foldl_cons, List.length_cons]
      have hb : nodeHiBit x * 2 ^ base ≤ 2 ^ base := by unfold nodeHiBit; split <;> simp
      have hstep : acc + nodeHiBit x * 2 ^ base < 2 ^ (base + 1) := by rw [pow_succ]; omega
      have := ih (base + 1) (acc + nodeHiBit x * 2 ^ base) hstep
      rwa [show base + 1 + xs.length = base + (xs.length + 1) by omega] at this
  unfold hiMaskOf
  simpa using aux nodes 0 0 (by norm_num)

theorem hiMaskOf_bit (nodes : List Node) {i : Nat} (hi : i < nodes.length) :
    (hiMaskOf nodes / 2 ^ i) % 2 = nodeHiBit nodes[i] := by
  have aux : ∀ (l : List Node) (base acc : Nat),
      acc < 2 ^ base →
      ∀ (j : Nat) (hj : j < l.length),
        ((l.zipIdx base).foldl (fun a (nd, idx) => a + nodeHiBit nd * 2 ^ idx) acc / 2 ^ (base + j)) % 2
          = nodeHiBit l[j] := by
    intro l
    induction l with
    | nil => intro _ _ _ _ hj; cases hj
    | cons x xs ih =>
      intro base acc hacc j hj
      simp only [List.zipIdx_cons, List.foldl_cons]
      have hb : nodeHiBit x * 2 ^ base ≤ 2 ^ base := by unfold nodeHiBit; split <;> simp
      have hstep : acc + nodeHiBit x * 2 ^ base < 2 ^ (base + 1) := by rw [pow_succ]; omega
      cases j with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        have htail : ∀ (ys : List Node) (b a : Nat),
            ∃ q, (ys.zipIdx b).foldl (fun r (nd, idx) => r + nodeHiBit nd * 2 ^ idx) a = a + q * 2 ^ b := by
          intro ys
          induction ys with
          | nil => intro b a; exact ⟨0, by simp⟩
          | cons y ys' ihy =>
            intro b a
            simp only [List.zipIdx_cons, List.foldl_cons]
            obtain ⟨q, hq⟩ := ihy (b + 1) (a + nodeHiBit y * 2 ^ b)
            refine ⟨nodeHiBit y + 2 * q, ?_⟩
            rw [hq, pow_succ]; ring
        obtain ⟨q, hq⟩ := htail xs (base + 1) (acc + nodeHiBit x * 2 ^ base)
        rw [hq, pow_succ]
        have hcomb : acc + nodeHiBit x * 2 ^ base + q * (2 ^ base * 2) =
            acc + (nodeHiBit x + 2 * q) * 2 ^ base := by ring
        rw [hcomb, Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ base),
            Nat.div_eq_of_lt hacc, Nat.zero_add, Nat.add_mul_mod_self_left]
        unfold nodeHiBit; split <;> decide
      | succ j' =>
        simp only [List.getElem_cons_succ]
        rw [show base + (j' + 1) = (base + 1) + j' by omega]
        exact ih (base + 1) (acc + nodeHiBit x * 2 ^ base) hstep j' (Nat.lt_of_succ_lt_succ hj)
  unfold hiMaskOf
  simpa using aux nodes 0 0 (by norm_num) i hi

def nodesPayloadWord (nodes : List Node) (j : Nat) : BitVec 64 :=
  match nodes[j / 2]? with
  | none => 0
  | some nd => if j % 2 = 0 then nodeLo0 nd else nodeLo1 nd

/-! ### `M167_2832` Query Constructors (bit-exact with `wave3_ref.c`) -/

def wireCircuit (blocks : Nat) (hb : 1 ≤ blocks)
    (kind layer word1 idx1 idx2 step : Nat) (nodes : List Node) : Query :=
  mkQuery blocks hb fun w =>
    if w = 0 then packHdr0 TAG_CIRCUIT kind layer idx1 idx2 step (hiMaskOf nodes)
    else if w = 1 then BitVec.ofNat 64 word1
    else nodesPayloadWord nodes (w - 2)

def wireF (layer tree leaf chain step : Nat) (nd : Node) : Query :=
  wireCircuit 1 (by decide) KIND_F_HT layer tree leaf chain step [nd]

def wireH (layer tree nodeIdx height : Nat) (left right : Node) : Query :=
  wireCircuit 1 (by decide) KIND_H_HT layer tree nodeIdx height 0 [left, right]

def wireWotsLeaf (layer tree leaf : Nat) (endpoints : List Node) : Query :=
  wireCircuit WOTS_LEAF_BLOCKS (by decide) KIND_WOTS_LEAF layer tree leaf 0 0 endpoints

def wireBgsGuard (pos layer owner depth nodeIdx step : Nat) (nd : Node) : Query :=
  wireCircuit 1 (by decide) KIND_BGS_GUARD layer (bgsWord1 pos 0 owner) nodeIdx depth step [nd]

/-- Guardless BGS leaf (`r = 0..10`), parent-indexed merge: `l, r` are the two depth-0 chain ends of the child owner
    `(owner % 16) * 16 + leaf` in round `layer + 1`. That child has no root call of its own. -/
def wireBgsMerge (pos layer owner leaf : Nat) (l r : Node) : Query :=
  wireCircuit 1 (by decide) KIND_BGS_LEAF layer (bgsWord1 pos 0 owner) leaf 0 0 [l, r]

def wireBgsNode (pos layer owner depth nodeIdx : Nat) (left right : Node) : Query :=
  wireCircuit 1 (by decide) KIND_BGS_NODE layer (bgsWord1 pos 0 owner) nodeIdx depth 0 [left, right]

def wireBgsMerkle (pos height nodeIdx : Nat) (left right : Node) : Query :=
  wireCircuit 1 (by decide) KIND_BGS_MERKLE 0 (bgsWord1 pos 0 0) nodeIdx height 0 [left, right]

/-- Second and later calls of a repeated node: one block holding the first call's address and the previous
    256-bit answer `x`. Kind `kind + KIND_REP`; `j = 0` for the second call, `1` for a third call, and so on. -/
def wireRep (kind layer word1 idx1 idx2 j : Nat) (x : BitVec 256) : Query :=
  mkQuery 1 (by decide) fun w =>
    if w = 0 then packHdr0 TAG_CIRCUIT (kind + KIND_REP) layer idx1 idx2 j 0
    else if w = 1 then BitVec.ofNat 64 word1
    else if w = 2 then x.extractLsb' 0 64
    else if w = 3 then x.extractLsb' 64 64
    else if w = 4 then x.extractLsb' 128 64
    else if w = 5 then x.extractLsb' 192 64
    else 0

def wireHRep (layer tree nodeIdx height j : Nat) (x : BitVec 256) : Query :=
  wireRep KIND_H_HT layer tree nodeIdx height j x

def wireWotsLeafRep (layer tree leaf j : Nat) (x : BitVec 256) : Query :=
  wireRep KIND_WOTS_LEAF layer tree leaf 0 j x

def wireBgsNodeRep (pos layer owner depth nodeIdx j : Nat) (x : BitVec 256) : Query :=
  wireRep KIND_BGS_NODE layer (bgsWord1 pos 0 owner) nodeIdx depth j x

def wireBgsMerkleRep (pos height nodeIdx j : Nat) (x : BitVec 256) : Query :=
  wireRep KIND_BGS_MERKLE 0 (bgsWord1 pos 0 0) nodeIdx height j x

def wirePrf (isBgs : Bool) (layer word1 idx1 idx2 : Nat) (skSeed : BitVec 128) : Query :=
  mkQuery 1 (by decide) fun w =>
    if w = 0 then packHdr0 TAG_PRF (if isBgs then 1 else 0) layer idx1 idx2 0 0
    else if w = 1 then BitVec.ofNat 64 word1
    else if w = 2 then skSeed.extractLsb' 0 64
    else if w = 3 then skSeed.extractLsb' 64 64
    else 0

def wirePrfHt (layer tree leaf pairIdx : Nat) (skSeed : BitVec 128) : Query :=
  wirePrf false layer tree leaf pairIdx skSeed

def wireBgsPrf (pos layer owner pairIdx : Nat) (skSeed : BitVec 128) : Query :=
  wirePrf true layer (bgsWord1 pos 0 owner) pairIdx 0 skSeed

def wirePrfMsg (skPrf : BitVec 128) (msg : Message) : Query :=
  mkQuery 1 (by decide) fun w =>
    if w = 0 then BitVec.ofNat 64 TAG_PRF_MSG
    else if w = 1 then skPrf.extractLsb' 0 64
    else if w = 2 then skPrf.extractLsb' 64 64
    else if w = 3 then msg.extractLsb' 0 64
    else if w = 4 then msg.extractLsb' 64 64
    else if w = 5 then msg.extractLsb' 128 64
    else if w = 6 then msg.extractLsb' 192 64
    else 0

/-- Tag 3: `H_msg` with raw 95-bit `RVal` (`w1 = r[0..64)`, `w2 = r[64..95)`). -/
def wireHMsg (r : RVal) (msg : Message) : Query :=
  mkQuery 1 (by decide) fun w =>
    if w = 0 then BitVec.ofNat 64 TAG_H_MSG
    else if w = 1 then r.extractLsb' 0 64
    else if w = 2 then (r.extractLsb' 64 31).setWidth 64
    else if w = 3 then msg.extractLsb' 0 64
    else if w = 4 then msg.extractLsb' 64 64
    else if w = 5 then msg.extractLsb' 128 64
    else if w = 6 then msg.extractLsb' 192 64
    else 0

/-- Tag 4: merged `H_wots` with `left, right` children of the signed child root. -/
def wireHWots (layer tree leaf ctrL : Nat) (left right : Node) : Query :=
  mkQuery 1 (by decide) fun w =>
    if w = 0 then BitVec.ofNat 64 (
      TAG_H_WOTS +
      (layer % 16) * 2 ^ 8 +
      (leaf % 4096) * 2 ^ 12 +
      (ctrL % 2 ^ 24) * 2 ^ 24 +
      nodeHiBit left * 2 ^ 48 +
      nodeHiBit right * 2 ^ 49)
    else if w = 1 then BitVec.ofNat 64 tree
    else if w = 2 then nodeLo0 left
    else if w = 3 then nodeLo1 left
    else if w = 4 then nodeLo0 right
    else if w = 5 then nodeLo1 right
    else 0

/-! ### Exact block counts & tags -/

@[simp] theorem blocks_wireF (l tr lf ch st : Nat) (nd : Node) :
    (wireF l tr lf ch st nd).blocks = 1 := mkQuery_blocks 1 (by decide) _
@[simp] theorem blocks_wireH (l tr idx h : Nat) (lt rt : Node) :
    (wireH l tr idx h lt rt).blocks = 1 := mkQuery_blocks 1 (by decide) _
@[simp] theorem blocks_wireWotsLeaf (l tr lf : Nat) (es : List Node) :
    (wireWotsLeaf l tr lf es).blocks = WOTS_LEAF_BLOCKS := mkQuery_blocks _ (by decide) _
@[simp] theorem blocks_wireBgsGuard (pos l own d idx st : Nat) (nd : Node) :
    (wireBgsGuard pos l own d idx st nd).blocks = 1 := mkQuery_blocks 1 (by decide) _
@[simp] theorem blocks_wireBgsMerge (pos l own lf : Nat) (lt rt : Node) :
    (wireBgsMerge pos l own lf lt rt).blocks = 1 := mkQuery_blocks 1 (by decide) _
@[simp] theorem blocks_wireBgsNode (pos l own d idx : Nat) (lt rt : Node) :
    (wireBgsNode pos l own d idx lt rt).blocks = 1 := mkQuery_blocks 1 (by decide) _
@[simp] theorem blocks_wireBgsMerkle (pos h idx : Nat) (lt rt : Node) :
    (wireBgsMerkle pos h idx lt rt).blocks = 1 := mkQuery_blocks 1 (by decide) _
@[simp] theorem blocks_wireRep (k l w1 i1 i2 j : Nat) (x : BitVec 256) :
    (wireRep k l w1 i1 i2 j x).blocks = 1 := mkQuery_blocks 1 (by decide) _
@[simp] theorem blocks_wireHRep (l tr idx h j : Nat) (x : BitVec 256) :
    (wireHRep l tr idx h j x).blocks = 1 := mkQuery_blocks 1 (by decide) _
@[simp] theorem blocks_wireWotsLeafRep (l tr lf j : Nat) (x : BitVec 256) :
    (wireWotsLeafRep l tr lf j x).blocks = 1 := mkQuery_blocks 1 (by decide) _
@[simp] theorem blocks_wireBgsNodeRep (pos l own d idx j : Nat) (x : BitVec 256) :
    (wireBgsNodeRep pos l own d idx j x).blocks = 1 := mkQuery_blocks 1 (by decide) _
@[simp] theorem blocks_wireBgsMerkleRep (pos h idx j : Nat) (x : BitVec 256) :
    (wireBgsMerkleRep pos h idx j x).blocks = 1 := mkQuery_blocks 1 (by decide) _
@[simp] theorem blocks_wirePrf (isBgs : Bool) (l w1 i1 i2 : Nat) (sk : BitVec 128) :
    (wirePrf isBgs l w1 i1 i2 sk).blocks = 1 := mkQuery_blocks 1 (by decide) _
@[simp] theorem blocks_wirePrfHt (l tr lf p : Nat) (sk : BitVec 128) :
    (wirePrfHt l tr lf p sk).blocks = 1 := mkQuery_blocks 1 (by decide) _
@[simp] theorem blocks_wireBgsPrf (pos l own p : Nat) (sk : BitVec 128) :
    (wireBgsPrf pos l own p sk).blocks = 1 := mkQuery_blocks 1 (by decide) _
@[simp] theorem blocks_wirePrfMsg (sk : BitVec 128) (m : Message) :
    (wirePrfMsg sk m).blocks = 1 := mkQuery_blocks 1 (by decide) _
@[simp] theorem blocks_wireHMsg (r : RVal) (m : Message) :
    (wireHMsg r m).blocks = 1 := mkQuery_blocks 1 (by decide) _
@[simp] theorem blocks_wireHWots (l tr lf c : Nat) (lt rt : Node) :
    (wireHWots l tr lf c lt rt).blocks = 1 := mkQuery_blocks 1 (by decide) _

private theorem packHdr0_sum_lt (t k l i j s h : Nat) :
    (t % 256) + (k % 16) * 2 ^ 8 + (l % 16) * 2 ^ 12 + (i % 4096) * 2 ^ 16 +
      (j % 32) * 2 ^ 28 + (s % 128) * 2 ^ 33 + (h % 2 ^ 24) * 2 ^ 40 < 2 ^ 64 := by
  have h1 : t % 256 ≤ 255 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have h2 : k % 16 ≤ 15 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have h3 : l % 16 ≤ 15 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have h4 : i % 4096 ≤ 4095 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have h5 : j % 32 ≤ 31 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have h6 : s % 128 ≤ 127 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have h7 : h % 2 ^ 24 ≤ 2 ^ 24 - 1 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have hle : (t % 256) + (k % 16) * 2 ^ 8 + (l % 16) * 2 ^ 12 + (i % 4096) * 2 ^ 16 +
      (j % 32) * 2 ^ 28 + (s % 128) * 2 ^ 33 + (h % 2 ^ 24) * 2 ^ 40 ≤
      255 + 15 * 2 ^ 8 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 + 31 * 2 ^ 28 + 127 * 2 ^ 33 + (2 ^ 24 - 1) * 2 ^ 40 := by
    gcongr
  exact lt_of_le_of_lt hle (by norm_num)

private theorem packHdr0_mod256 (t k l i j s h : Nat) :
    (packHdr0 t k l i j s h).toNat % 256 = t % 256 := by
  simp only [packHdr0, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (packHdr0_sum_lt t k l i j s h)]
  have hre : (t % 256) + (k % 16) * 2 ^ 8 + (l % 16) * 2 ^ 12 + (i % 4096) * 2 ^ 16 +
      (j % 32) * 2 ^ 28 + (s % 128) * 2 ^ 33 + (h % 2 ^ 24) * 2 ^ 40 =
      (t % 256) + ((k % 16) + (l % 16) * 16 + (i % 4096) * 256 + (j % 32) * 2 ^ 20 +
        (s % 128) * 2 ^ 25 + (h % 2 ^ 24) * 2 ^ 32) * 256 := by ring
  rw [hre, Nat.add_mul_mod_self_right, Nat.mod_mod]

theorem queryTag_wireCircuit (b : Nat) (hb : 1 ≤ b) (kind layer w1 idx1 idx2 step : Nat) (ns : List Node) :
    queryTag (wireCircuit b hb kind layer w1 idx1 idx2 step ns) = TAG_CIRCUIT := by
  rw [wireCircuit, queryTag_mkQuery]
  simpa [TAG_CIRCUIT] using packHdr0_mod256 TAG_CIRCUIT kind layer idx1 idx2 step (hiMaskOf ns)

theorem queryTag_wireRep (k l w1 i1 i2 j : Nat) (x : BitVec 256) :
    queryTag (wireRep k l w1 i1 i2 j x) = TAG_CIRCUIT := by
  rw [wireRep, queryTag_mkQuery]
  simpa [TAG_CIRCUIT] using packHdr0_mod256 TAG_CIRCUIT (k + KIND_REP) l i1 i2 j 0

theorem queryTag_wireHRep (l tr idx h j : Nat) (x : BitVec 256) :
    queryTag (wireHRep l tr idx h j x) = TAG_CIRCUIT := queryTag_wireRep _ _ _ _ _ _ _
theorem queryTag_wireWotsLeafRep (l tr lf j : Nat) (x : BitVec 256) :
    queryTag (wireWotsLeafRep l tr lf j x) = TAG_CIRCUIT := queryTag_wireRep _ _ _ _ _ _ _
theorem queryTag_wireBgsNodeRep (pos l own d idx j : Nat) (x : BitVec 256) :
    queryTag (wireBgsNodeRep pos l own d idx j x) = TAG_CIRCUIT := queryTag_wireRep _ _ _ _ _ _ _
theorem queryTag_wireBgsMerkleRep (pos h idx j : Nat) (x : BitVec 256) :
    queryTag (wireBgsMerkleRep pos h idx j x) = TAG_CIRCUIT := queryTag_wireRep _ _ _ _ _ _ _

theorem queryTag_wirePrf (isBgs : Bool) (l w1 i1 i2 : Nat) (sk : BitVec 128) :
    queryTag (wirePrf isBgs l w1 i1 i2 sk) = TAG_PRF := by
  rw [wirePrf, queryTag_mkQuery]
  simpa [TAG_PRF] using packHdr0_mod256 TAG_PRF (if isBgs then 1 else 0) l i1 i2 0 0

theorem queryTag_wirePrfMsg (sk : BitVec 128) (m : Message) :
    queryTag (wirePrfMsg sk m) = TAG_PRF_MSG := by
  rw [wirePrfMsg, queryTag_mkQuery]; simp [TAG_PRF_MSG]

theorem queryTag_wireHMsg (r : RVal) (m : Message) :
    queryTag (wireHMsg r m) = TAG_H_MSG := by
  rw [wireHMsg, queryTag_mkQuery]; simp [TAG_H_MSG]

private theorem nodeHiBit_le_one (x : Node) : nodeHiBit x ≤ 1 := by unfold nodeHiBit; split <;> omega

theorem queryTag_wireHWots (l tr lf c : Nat) (lt rt : Node) :
    queryTag (wireHWots l tr lf c lt rt) = TAG_H_WOTS := by
  rw [wireHWots, queryTag_mkQuery]
  simp only [ite_true, BitVec.toNat_ofNat, TAG_H_WOTS]
  have h1 : l % 16 ≤ 15 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have h2 : lf % 4096 ≤ 4095 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have h3 : c % 2 ^ 24 ≤ 2 ^ 24 - 1 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have h4 := nodeHiBit_le_one lt
  have h5 := nodeHiBit_le_one rt
  have hlt : 4 + l % 16 * 2 ^ 8 + lf % 4096 * 2 ^ 12 + c % 2 ^ 24 * 2 ^ 24 + nodeHiBit lt * 2 ^ 48 +
      nodeHiBit rt * 2 ^ 49 < 2 ^ 64 :=
    lt_of_le_of_lt (by gcongr : 4 + l % 16 * 2 ^ 8 + lf % 4096 * 2 ^ 12 + c % 2 ^ 24 * 2 ^ 24 +
      nodeHiBit lt * 2 ^ 48 + nodeHiBit rt * 2 ^ 49 ≤
      4 + 15 * 2 ^ 8 + 4095 * 2 ^ 12 + (2 ^ 24 - 1) * 2 ^ 24 + 1 * 2 ^ 48 + 1 * 2 ^ 49) (by norm_num)
  rw [Nat.mod_eq_of_lt hlt]
  have hre : 4 + l % 16 * 2 ^ 8 + lf % 4096 * 2 ^ 12 + c % 2 ^ 24 * 2 ^ 24 + nodeHiBit lt * 2 ^ 48 +
      nodeHiBit rt * 2 ^ 49 = 4 + (l % 16 + lf % 4096 * 16 + c % 2 ^ 24 * 2 ^ 16 + nodeHiBit lt * 2 ^ 40 +
        nodeHiBit rt * 2 ^ 41) * 256 := by ring
  rw [hre, Nat.add_mul_mod_self_right]

/-! ### Injectivity lemmas -/

theorem radix_inj {B a1 b1 a2 b2 : Nat} (ha1 : a1 < B) (ha2 : a2 < B)
    (h : a1 + b1 * B = a2 + b2 * B) : a1 = a2 ∧ b1 = b2 := by
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) ha1
  have hmod := congrArg (· % B) h
  have hdiv := congrArg (· / B) h
  simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2,
    Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt ha1, Nat.div_eq_of_lt ha2, Nat.zero_add] at hmod hdiv
  exact ⟨hmod, hdiv⟩

theorem bgsWord1_inj {p1 p2 b1 b2 o1 o2 : Nat}
    (hp1 : p1 < 2 ^ 40) (hp2 : p2 < 2 ^ 40)
    (hb1 : b1 < 2 ^ 8) (hb2 : b2 < 2 ^ 8)
    (ho1 : o1 < 2 ^ 16) (ho2 : o2 < 2 ^ 16)
    (h : bgsWord1 p1 b1 o1 = bgsWord1 p2 b2 o2) :
    p1 = p2 ∧ b1 = b2 ∧ o1 = o2 := by
  simp only [bgsWord1, Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hp2,
    Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2, Nat.mod_eq_of_lt ho1, Nat.mod_eq_of_lt ho2] at h
  have r1 : p1 + (b1 + o1 * 2 ^ 8) * 2 ^ 40 = p2 + (b2 + o2 * 2 ^ 8) * 2 ^ 40 := by linarith
  obtain ⟨ep, r2⟩ := radix_inj hp1 hp2 r1
  obtain ⟨eb, eo⟩ := radix_inj hb1 hb2 r2
  exact ⟨ep, eb, eo⟩

theorem packHdr0_fields {t1 k1 l1 i1 j1 s1 h1 t2 k2 l2 i2 j2 s2 h2 : Nat}
    (ht1 : t1 < 256) (hk1 : k1 < 16) (hl1 : l1 < 16) (hi1 : i1 < 4096)
    (hj1 : j1 < 32) (hs1 : s1 < 128) (hh1 : h1 < 2 ^ 24)
    (ht2 : t2 < 256) (hk2 : k2 < 16) (hl2 : l2 < 16) (hi2 : i2 < 4096)
    (hj2 : j2 < 32) (hs2 : s2 < 128) (hh2 : h2 < 2 ^ 24)
    (heq : packHdr0 t1 k1 l1 i1 j1 s1 h1 = packHdr0 t2 k2 l2 i2 j2 s2 h2) :
    t1 = t2 ∧ k1 = k2 ∧ l1 = l2 ∧ i1 = i2 ∧ j1 = j2 ∧ s1 = s2 ∧ h1 = h2 := by
  have h := congrArg BitVec.toNat heq
  simp only [packHdr0, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ht1, Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt hl1,
    Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1, Nat.mod_eq_of_lt hs1, Nat.mod_eq_of_lt hh1,
    Nat.mod_eq_of_lt ht2, Nat.mod_eq_of_lt hk2, Nat.mod_eq_of_lt hl2,
    Nat.mod_eq_of_lt hi2, Nat.mod_eq_of_lt hj2, Nat.mod_eq_of_lt hs2, Nat.mod_eq_of_lt hh2] at h
  have hlt1 : t1 + k1 * 2 ^ 8 + l1 * 2 ^ 12 + i1 * 2 ^ 16 + j1 * 2 ^ 28 + s1 * 2 ^ 33 + h1 * 2 ^ 40 < 2 ^ 64 := by
    have : t1 + k1 * 2 ^ 8 + l1 * 2 ^ 12 + i1 * 2 ^ 16 + j1 * 2 ^ 28 + s1 * 2 ^ 33 + h1 * 2 ^ 40 ≤
        255 + 15 * 2 ^ 8 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 + 31 * 2 ^ 28 + 127 * 2 ^ 33 + (2 ^ 24 - 1) * 2 ^ 40 := by
      gcongr <;> omega
    exact lt_of_le_of_lt this (by norm_num)
  have hlt2 : t2 + k2 * 2 ^ 8 + l2 * 2 ^ 12 + i2 * 2 ^ 16 + j2 * 2 ^ 28 + s2 * 2 ^ 33 + h2 * 2 ^ 40 < 2 ^ 64 := by
    have : t2 + k2 * 2 ^ 8 + l2 * 2 ^ 12 + i2 * 2 ^ 16 + j2 * 2 ^ 28 + s2 * 2 ^ 33 + h2 * 2 ^ 40 ≤
        255 + 15 * 2 ^ 8 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 + 31 * 2 ^ 28 + 127 * 2 ^ 33 + (2 ^ 24 - 1) * 2 ^ 40 := by
      gcongr <;> omega
    exact lt_of_le_of_lt this (by norm_num)
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h
  have r1 : t1 + (k1 + (l1 + (i1 + (j1 + (s1 + h1 * 128) * 32) * 4096) * 16) * 16) * 256 =
            t2 + (k2 + (l2 + (i2 + (j2 + (s2 + h2 * 128) * 32) * 4096) * 16) * 16) * 256 := by linarith
  obtain ⟨et, r2⟩ := radix_inj ht1 ht2 r1
  obtain ⟨ek, r3⟩ := radix_inj hk1 hk2 r2
  obtain ⟨el, r4⟩ := radix_inj hl1 hl2 r3
  obtain ⟨ei, r5⟩ := radix_inj hi1 hi2 r4
  obtain ⟨ej, r6⟩ := radix_inj hj1 hj2 r5
  obtain ⟨es, eh⟩ := radix_inj hs1 hs2 r6
  exact ⟨et, ek, el, ei, ej, es, eh⟩

private theorem bv128_eq_of_words {a b : BitVec 128}
    (h0 : a.extractLsb' 0 64 = b.extractLsb' 0 64)
    (h1 : a.extractLsb' 64 64 = b.extractLsb' 64 64) : a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases hlt : i < 64
  · have := congrArg (fun v : BitVec 64 => v.getLsbD i) h0
    simpa [hlt] using this
  · have := congrArg (fun v : BitVec 64 => v.getLsbD (i - 64)) h1
    have hsub : 64 + (i - 64) = i := by omega
    simpa [show i - 64 < 64 by omega, hsub] using this

private theorem bv256_eq_of_words {a b : BitVec 256}
    (h0 : a.extractLsb' 0 64 = b.extractLsb' 0 64)
    (h1 : a.extractLsb' 64 64 = b.extractLsb' 64 64)
    (h2 : a.extractLsb' 128 64 = b.extractLsb' 128 64)
    (h3 : a.extractLsb' 192 64 = b.extractLsb' 192 64) : a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases hlt64 : i < 64
  · have := congrArg (fun v : BitVec 64 => v.getLsbD i) h0
    simpa [hlt64] using this
  · by_cases hlt128 : i < 128
    · have := congrArg (fun v : BitVec 64 => v.getLsbD (i - 64)) h1
      have hsub : 64 + (i - 64) = i := by omega
      simpa [show i - 64 < 64 by omega, hsub] using this
    · by_cases hlt192 : i < 192
      · have := congrArg (fun v : BitVec 64 => v.getLsbD (i - 128)) h2
        have hsub : 128 + (i - 128) = i := by omega
        simpa [show i - 128 < 64 by omega, hsub] using this
      · have := congrArg (fun v : BitVec 64 => v.getLsbD (i - 192)) h3
        have hsub : 192 + (i - 192) = i := by omega
        simpa [show i - 192 < 64 by omega, hsub] using this

private theorem bv97_eq_of_words {a b : RVal}
    (h0 : a.extractLsb' 0 64 = b.extractLsb' 0 64)
    (h1 : (a.extractLsb' 64 31).setWidth 64 = (b.extractLsb' 64 31).setWidth 64) : a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi95 : i < 95 := hi
  by_cases hlt : i < 64
  · have := congrArg (fun v : BitVec 64 => v.getLsbD i) h0
    simpa [hlt] using this
  · have := congrArg (fun v : BitVec 64 => v.getLsbD (i - 64)) h1
    have hsub : 64 + (i - 64) = i := by omega
    simpa [show i - 64 < 64 by omega, show i - 64 < 31 by omega, hsub] using this

theorem wireHMsg_inj {r1 r2 : RVal} {m1 m2 : Message}
    (h : wireHMsg r1 m1 = wireHMsg r2 m2) : r1 = r2 ∧ m1 = m2 := by
  have hw := fun j (hj : j < 8) => by
    have := congrArg (fun q : Query => unpackWord q.2 j) h
    simpa only [wireHMsg, query_word 1 (by decide) _ hj] using this
  have hr : r1 = r2 := bv97_eq_of_words (by simpa using hw 1 (by decide)) (by simpa using hw 2 (by decide))
  have hm : m1 = m2 := bv256_eq_of_words
    (by simpa using hw 3 (by decide)) (by simpa using hw 4 (by decide))
    (by simpa using hw 5 (by decide)) (by simpa using hw 6 (by decide))
  exact ⟨hr, hm⟩

theorem wirePrfMsg_inj {sk1 sk2 : BitVec 128} {m1 m2 : Message}
    (h : wirePrfMsg sk1 m1 = wirePrfMsg sk2 m2) : sk1 = sk2 ∧ m1 = m2 := by
  have hw := fun j (hj : j < 8) => by
    have := congrArg (fun q : Query => unpackWord q.2 j) h
    simpa only [wirePrfMsg, query_word 1 (by decide) _ hj] using this
  have hsk : sk1 = sk2 := bv128_eq_of_words (by simpa using hw 1 (by decide)) (by simpa using hw 2 (by decide))
  have hm : m1 = m2 := bv256_eq_of_words
    (by simpa using hw 3 (by decide)) (by simpa using hw 4 (by decide))
    (by simpa using hw 5 (by decide)) (by simpa using hw 6 (by decide))
  exact ⟨hsk, hm⟩

theorem wirePrf_inj {w1 w2 : Bool} {l1 l2 t1 t2 lf1 lf2 p1 p2 : Nat} {sk1 sk2 : BitVec 128}
    (hl1 : l1 < 16) (hl2 : l2 < 16) (ht1 : t1 < 2 ^ 64) (ht2 : t2 < 2 ^ 64)
    (hlf1 : lf1 < 4096) (hlf2 : lf2 < 4096) (hp1 : p1 < 32) (hp2 : p2 < 32)
    (h : wirePrf w1 l1 t1 lf1 p1 sk1 = wirePrf w2 l2 t2 lf2 p2 sk2) :
    w1 = w2 ∧ l1 = l2 ∧ t1 = t2 ∧ lf1 = lf2 ∧ p1 = p2 ∧ sk1 = sk2 := by
  have hw := fun j (hj : j < 8) => by
    have := congrArg (fun q : Query => unpackWord q.2 j) h
    simpa only [wirePrf, query_word 1 (by decide) _ hj] using this
  have h0 : packHdr0 TAG_PRF (if w1 then 1 else 0) l1 lf1 p1 0 0 =
            packHdr0 TAG_PRF (if w2 then 1 else 0) l2 lf2 p2 0 0 := by simpa using hw 0 (by decide)
  have hf := packHdr0_fields (by decide) (by cases w1 <;> decide) hl1 hlf1 hp1 (by decide) (by decide)
    (by decide) (by cases w2 <;> decide) hl2 hlf2 hp2 (by decide) (by decide) h0
  have hweq : w1 = w2 := by
    have h' := hf.2.1; cases w1 <;> cases w2 <;> simp at h' ⊢
  have h1 := congrArg BitVec.toNat (hw 1 (by decide))
  simp only [Nat.one_ne_zero, ite_false, ite_true, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ht1, Nat.mod_eq_of_lt ht2] at h1
  have hsk := bv128_eq_of_words (by simpa using hw 2 (by decide)) (by simpa using hw 3 (by decide))
  exact ⟨hweq, hf.2.2.1, h1, hf.2.2.2.1, hf.2.2.2.2.1, hsk⟩

theorem wireHWots_inj {l1 l2 t1 t2 lf1 lf2 c1 c2 : Nat} {lt1 lt2 rt1 rt2 : Node}
    (hl1 : l1 < 16) (hl2 : l2 < 16) (ht1 : t1 < 2 ^ 64) (ht2 : t2 < 2 ^ 64)
    (hlf1 : lf1 < 4096) (hlf2 : lf2 < 4096) (hc1 : c1 < 2 ^ 24) (hc2 : c2 < 2 ^ 24)
    (h : wireHWots l1 t1 lf1 c1 lt1 rt1 = wireHWots l2 t2 lf2 c2 lt2 rt2) :
    l1 = l2 ∧ t1 = t2 ∧ lf1 = lf2 ∧ c1 = c2 ∧ lt1 = lt2 ∧ rt1 = rt2 := by
  have hw := fun j (hj : j < 8) => by
    have := congrArg (fun q : Query => unpackWord q.2 j) h
    simpa only [wireHWots, query_word 1 (by decide) _ hj] using this
  have h0 := congrArg BitVec.toNat (hw 0 (by decide))
  simp only [ite_true, BitVec.toNat_ofNat, TAG_H_WOTS,
    Nat.mod_eq_of_lt hl1, Nat.mod_eq_of_lt hl2,
    Nat.mod_eq_of_lt hlf1, Nat.mod_eq_of_lt hlf2,
    Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at h0
  have ha1 := nodeHiBit_le_one lt1; have ha2 := nodeHiBit_le_one lt2
  have hb1 := nodeHiBit_le_one rt1; have hb2 := nodeHiBit_le_one rt2
  have hlt1 : 4 + l1 * 2 ^ 8 + lf1 * 2 ^ 12 + c1 * 2 ^ 24 + nodeHiBit lt1 * 2 ^ 48 +
      nodeHiBit rt1 * 2 ^ 49 < 2 ^ 64 := by
    have : 4 + l1 * 2 ^ 8 + lf1 * 2 ^ 12 + c1 * 2 ^ 24 + nodeHiBit lt1 * 2 ^ 48 + nodeHiBit rt1 * 2 ^ 49 ≤
        4 + 15 * 2 ^ 8 + 4095 * 2 ^ 12 + (2 ^ 24 - 1) * 2 ^ 24 + 1 * 2 ^ 48 + 1 * 2 ^ 49 := by
      gcongr <;> omega
    exact lt_of_le_of_lt this (by norm_num)
  have hlt2 : 4 + l2 * 2 ^ 8 + lf2 * 2 ^ 12 + c2 * 2 ^ 24 + nodeHiBit lt2 * 2 ^ 48 +
      nodeHiBit rt2 * 2 ^ 49 < 2 ^ 64 := by
    have : 4 + l2 * 2 ^ 8 + lf2 * 2 ^ 12 + c2 * 2 ^ 24 + nodeHiBit lt2 * 2 ^ 48 + nodeHiBit rt2 * 2 ^ 49 ≤
        4 + 15 * 2 ^ 8 + 4095 * 2 ^ 12 + (2 ^ 24 - 1) * 2 ^ 24 + 1 * 2 ^ 48 + 1 * 2 ^ 49 := by
      gcongr <;> omega
    exact lt_of_le_of_lt this (by norm_num)
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h0
  have r1 : 4 + (l1 + (lf1 + (c1 + (nodeHiBit lt1 + nodeHiBit rt1 * 2) * 2 ^ 24) * 4096) * 16) * 256 =
            4 + (l2 + (lf2 + (c2 + (nodeHiBit lt2 + nodeHiBit rt2 * 2) * 2 ^ 24) * 4096) * 16) * 256 := by linarith
  obtain ⟨_, r2⟩ := radix_inj (by decide : 4 < 256) (by decide : 4 < 256) r1
  obtain ⟨el, r3⟩ := radix_inj hl1 hl2 r2
  obtain ⟨elf, r4⟩ := radix_inj hlf1 hlf2 r3
  obtain ⟨ec, r5⟩ := radix_inj hc1 hc2 r4
  obtain ⟨ehl, ehr⟩ := radix_inj (by omega : nodeHiBit lt1 < 2) (by omega : nodeHiBit lt2 < 2) r5
  have h1 := congrArg BitVec.toNat (hw 1 (by decide))
  simp only [Nat.one_ne_zero, ite_false, ite_true, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ht1, Nat.mod_eq_of_lt ht2] at h1
  have hlt : lt1 = lt2 := node_eq_of_parts (by simpa using hw 2 (by decide)) (by simpa using hw 3 (by decide)) ehl
  have hrt : rt1 = rt2 := node_eq_of_parts (by simpa using hw 4 (by decide)) (by simpa using hw 5 (by decide)) ehr
  exact ⟨el, h1, elf, ec, hlt, hrt⟩

theorem wireCircuit_inj {b1 b2 : Nat} {hb1 : 1 ≤ b1} {hb2 : 1 ≤ b2}
    {k1 k2 l1 l2 t1 t2 i1 i2 j1 j2 s1 s2 : Nat} {ns1 ns2 : List Node}
    (hk1 : k1 < 16) (hk2 : k2 < 16) (hl1 : l1 < 16) (hl2 : l2 < 16)
    (ht1 : t1 < 2 ^ 64) (ht2 : t2 < 2 ^ 64)
    (hi1 : i1 < 4096) (hi2 : i2 < 4096) (hj1 : j1 < 32) (hj2 : j2 < 32)
    (hs1 : s1 < 128) (hs2 : s2 < 128)
    (hnl : ns1.length = ns2.length) (hn24 : ns1.length ≤ 24) (hnb : 2 + 2 * ns1.length ≤ 8 * b1)
    (h : wireCircuit b1 hb1 k1 l1 t1 i1 j1 s1 ns1 = wireCircuit b2 hb2 k2 l2 t2 i2 j2 s2 ns2) :
    b1 = b2 ∧ k1 = k2 ∧ l1 = l2 ∧ t1 = t2 ∧ i1 = i2 ∧ j1 = j2 ∧ s1 = s2 ∧ ns1 = ns2 := by
  have hb_eq : b1 = b2 := by
    have := congrArg Query.blocks h
    simpa only [wireCircuit, mkQuery_blocks] using this
  subst hb_eq
  have hw := fun w (hwl : w < 8 * b1) => by
    have := congrArg (fun q : Query => unpackWord q.2 w) h
    simpa only [wireCircuit, query_word b1 hb1 _ hwl] using this
  have hhm1 : hiMaskOf ns1 < 2 ^ 24 :=
    (hiMaskOf_lt ns1).trans_le (Nat.pow_le_pow_right (by decide) hn24)
  have hhm2 : hiMaskOf ns2 < 2 ^ 24 :=
    (hiMaskOf_lt ns2).trans_le (Nat.pow_le_pow_right (by decide) (hnl ▸ hn24))
  have h0 : packHdr0 TAG_CIRCUIT k1 l1 i1 j1 s1 (hiMaskOf ns1) =
            packHdr0 TAG_CIRCUIT k2 l2 i2 j2 s2 (hiMaskOf ns2) := by
    simpa only [ite_true] using hw 0 (by omega)
  have hf := packHdr0_fields (by decide) hk1 hl1 hi1 hj1 hs1 hhm1
    (by decide) hk2 hl2 hi2 hj2 hs2 hhm2 h0
  have h1 := congrArg BitVec.toNat (hw 1 (by omega))
  simp only [Nat.one_ne_zero, ite_false, ite_true, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ht1, Nat.mod_eq_of_lt ht2] at h1
  have hns : ns1 = ns2 := by
    apply List.ext_getElem hnl
    intro idx hidx1 hidx2
    have hlo0 : nodeLo0 ns1[idx] = nodeLo0 ns2[idx] := by
      have := hw (2 + 2 * idx) (by omega)
      simp only [show 2 + 2 * idx ≠ 0 by omega, show 2 + 2 * idx ≠ 1 by omega, ite_false,
        nodesPayloadWord, show 2 + 2 * idx - 2 = 2 * idx by omega,
        show 2 * idx / 2 = idx by omega, show 2 * idx % 2 = 0 by omega, ite_true,
        List.getElem?_eq_getElem hidx1, List.getElem?_eq_getElem hidx2] at this
      exact this
    have hlo1 : nodeLo1 ns1[idx] = nodeLo1 ns2[idx] := by
      have := hw (2 + 2 * idx + 1) (by omega)
      simp only [show 2 + 2 * idx + 1 ≠ 0 by omega, show 2 + 2 * idx + 1 ≠ 1 by omega, ite_false,
        nodesPayloadWord, show 2 + 2 * idx + 1 - 2 = 2 * idx + 1 by omega,
        show (2 * idx + 1) / 2 = idx by omega, show (2 * idx + 1) % 2 = 1 by omega,
        Nat.one_ne_zero, ite_false,
        List.getElem?_eq_getElem hidx1, List.getElem?_eq_getElem hidx2] at this
      exact this
    have hhi : nodeHiBit ns1[idx] = nodeHiBit ns2[idx] := by
      rw [← hiMaskOf_bit ns1 hidx1, ← hiMaskOf_bit ns2 hidx2, hf.2.2.2.2.2.2]
    exact node_eq_of_parts hlo0 hlo1 hhi
  exact ⟨rfl, hf.2.1, hf.2.2.1, h1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hns⟩

/-- A repeat call determines its address, its call number and the previous answer. -/
theorem wireRep_inj {k1 k2 l1 l2 t1 t2 i1 i2 j1 j2 s1 s2 : Nat} {x1 x2 : BitVec 256}
    (hk1 : k1 < 8) (hk2 : k2 < 8) (hl1 : l1 < 16) (hl2 : l2 < 16)
    (ht1 : t1 < 2 ^ 64) (ht2 : t2 < 2 ^ 64)
    (hi1 : i1 < 4096) (hi2 : i2 < 4096) (hj1 : j1 < 32) (hj2 : j2 < 32)
    (hs1 : s1 < 128) (hs2 : s2 < 128)
    (h : wireRep k1 l1 t1 i1 j1 s1 x1 = wireRep k2 l2 t2 i2 j2 s2 x2) :
    k1 = k2 ∧ l1 = l2 ∧ t1 = t2 ∧ i1 = i2 ∧ j1 = j2 ∧ s1 = s2 ∧ x1 = x2 := by
  have hw := fun j (hj : j < 8) => by
    have := congrArg (fun q : Query => unpackWord q.2 j) h
    simpa only [wireRep, query_word 1 (by decide) _ hj] using this
  have h0 : packHdr0 TAG_CIRCUIT (k1 + KIND_REP) l1 i1 j1 s1 0 =
            packHdr0 TAG_CIRCUIT (k2 + KIND_REP) l2 i2 j2 s2 0 := by simpa only [ite_true] using hw 0 (by decide)
  have hf := packHdr0_fields (by decide) (show k1 + 8 < 16 by omega) hl1 hi1 hj1 hs1 (by decide)
    (by decide) (show k2 + 8 < 16 by omega) hl2 hi2 hj2 hs2 (by decide) h0
  have h1 := congrArg BitVec.toNat (hw 1 (by decide))
  simp only [Nat.one_ne_zero, ite_false, ite_true, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ht1, Nat.mod_eq_of_lt ht2] at h1
  have hx := bv256_eq_of_words
    (by simpa using hw 2 (by decide)) (by simpa using hw 3 (by decide))
    (by simpa using hw 4 (by decide)) (by simpa using hw 5 (by decide))
  exact ⟨Nat.add_right_cancel hf.2.1, hf.2.2.1, h1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hx⟩

/-- A first call (`kind < 8`) is never a repeat call (`kind + 8`). -/
theorem wireCircuit_ne_wireRep {b : Nat} {hb : 1 ≤ b} {k1 k2 l1 l2 t1 t2 i1 i2 j1 j2 s1 s2 : Nat}
    {ns : List Node} {x : BitVec 256} (hk1 : k1 < 8) (hk2 : k2 < 8) :
    wireCircuit b hb k1 l1 t1 i1 j1 s1 ns ≠ wireRep k2 l2 t2 i2 j2 s2 x := by
  intro h
  have h0 : packHdr0 TAG_CIRCUIT k1 l1 i1 j1 s1 (hiMaskOf ns) =
      packHdr0 TAG_CIRCUIT (k2 + KIND_REP) l2 i2 j2 s2 0 := by
    have := congrArg (fun q : Query => unpackWord q.2 0) h
    simpa only [wireCircuit, wireRep, query_word b hb _ (show 0 < 8 * b by omega),
      query_word 1 (by decide) _ (show 0 < 8 * 1 by decide), ite_true] using this
  have hf := congrArg BitVec.toNat h0
  simp only [packHdr0, BitVec.toNat_ofNat, KIND_REP, TAG_CIRCUIT] at hf
  omega

theorem wireHRep_inj {l1 l2 t1 t2 i1 i2 h1 h2 s1 s2 : Nat} {x1 x2 : BitVec 256}
    (hl1 : l1 < 16) (hl2 : l2 < 16) (ht1 : t1 < 2 ^ 64) (ht2 : t2 < 2 ^ 64)
    (hi1 : i1 < 4096) (hi2 : i2 < 4096) (hh1 : h1 < 32) (hh2 : h2 < 32) (hs1 : s1 < 128) (hs2 : s2 < 128)
    (h : wireHRep l1 t1 i1 h1 s1 x1 = wireHRep l2 t2 i2 h2 s2 x2) :
    l1 = l2 ∧ t1 = t2 ∧ i1 = i2 ∧ h1 = h2 ∧ s1 = s2 ∧ x1 = x2 :=
  (wireRep_inj (by decide) (by decide) hl1 hl2 ht1 ht2 hi1 hi2 hh1 hh2 hs1 hs2 h).2

theorem wireWotsLeafRep_inj {l1 l2 t1 t2 lf1 lf2 s1 s2 : Nat} {x1 x2 : BitVec 256}
    (hl1 : l1 < 16) (hl2 : l2 < 16) (ht1 : t1 < 2 ^ 64) (ht2 : t2 < 2 ^ 64)
    (hi1 : lf1 < 4096) (hi2 : lf2 < 4096) (hs1 : s1 < 128) (hs2 : s2 < 128)
    (h : wireWotsLeafRep l1 t1 lf1 s1 x1 = wireWotsLeafRep l2 t2 lf2 s2 x2) :
    l1 = l2 ∧ t1 = t2 ∧ lf1 = lf2 ∧ s1 = s2 ∧ x1 = x2 := by
  obtain ⟨_, hl, ht, hi, _, hs, hx⟩ := wireRep_inj (by decide) (by decide) hl1 hl2 ht1 ht2 hi1 hi2
    (by decide) (by decide) hs1 hs2 h
  exact ⟨hl, ht, hi, hs, hx⟩

theorem wireBgsNodeRep_inj {p1 p2 l1 l2 o1 o2 d1 d2 i1 i2 s1 s2 : Nat} {x1 x2 : BitVec 256}
    (hp1 : p1 < 2 ^ 40) (hp2 : p2 < 2 ^ 40) (hl1 : l1 < 16) (hl2 : l2 < 16)
    (ho1 : o1 < 2 ^ 16) (ho2 : o2 < 2 ^ 16) (hd1 : d1 < 32) (hd2 : d2 < 32)
    (hi1 : i1 < 4096) (hi2 : i2 < 4096) (hs1 : s1 < 128) (hs2 : s2 < 128)
    (h : wireBgsNodeRep p1 l1 o1 d1 i1 s1 x1 = wireBgsNodeRep p2 l2 o2 d2 i2 s2 x2) :
    p1 = p2 ∧ l1 = l2 ∧ o1 = o2 ∧ d1 = d2 ∧ i1 = i2 ∧ s1 = s2 ∧ x1 = x2 := by
  obtain ⟨_, hl, hw, hi, hd, hs, hx⟩ := wireRep_inj (by decide) (by decide) hl1 hl2
    (bgsWord1_lt _ _ _) (bgsWord1_lt _ _ _) hi1 hi2 hd1 hd2 hs1 hs2 h
  obtain ⟨hp, _, ho⟩ := bgsWord1_inj hp1 hp2 (by decide) (by decide) ho1 ho2 hw
  exact ⟨hp, hl, ho, hd, hi, hs, hx⟩

theorem wireBgsMerkleRep_inj {p1 p2 h1 h2 i1 i2 s1 s2 : Nat} {x1 x2 : BitVec 256}
    (hp1 : p1 < 2 ^ 40) (hp2 : p2 < 2 ^ 40) (hh1 : h1 < 32) (hh2 : h2 < 32)
    (hi1 : i1 < 4096) (hi2 : i2 < 4096) (hs1 : s1 < 128) (hs2 : s2 < 128)
    (h : wireBgsMerkleRep p1 h1 i1 s1 x1 = wireBgsMerkleRep p2 h2 i2 s2 x2) :
    p1 = p2 ∧ h1 = h2 ∧ i1 = i2 ∧ s1 = s2 ∧ x1 = x2 := by
  obtain ⟨_, _, hw, hi, hd, hs, hx⟩ := wireRep_inj (by decide) (by decide) (by decide) (by decide)
    (bgsWord1_lt _ _ _) (bgsWord1_lt _ _ _) hi1 hi2 hh1 hh2 hs1 hs2 h
  exact ⟨(bgsWord1_inj hp1 hp2 (by decide) (by decide) (by decide) (by decide) hw).1, hd, hi, hs, hx⟩

end ShrincsGolfCandidate.M167_2832.Wire

import ShrincsGolfCandidate.Bgs4.Scheme

/-!
# Gate carry: ideal-side facts for the machine proofs

New lemmas only (no definition changes), for the sign-image refinement:
- the top table node by node (`topTableM_node`, `canonTop_leaf`, `canonTop_pad`, `canonTop_succ`);
- the gate target as a level-`8` node of the top tree (`gateIdx_eq`, `gateTgt_eq_node`, `gateTgt_canon`);
- the top auth path as a list (`topAuthOf_length`, `topAuthOf_getElem`, `topAuthOf_canon`);
- the slot-`40` strip and splice, field by field (`gcStripSig_*`, `gcSpliceSig_*`, `gcStrip_toNat_lo/hi`).
-/

namespace ShrincsGolfCandidate.Bgs4.Scheme

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook

/-! ### The top table, node by node -/

/-- The table returned by `topTableM` holds node `(k, j)` of the canonical top tree (`k < 9`). -/
theorem topTableM_node (h : Hash) (skSeed : BitVec 128) {k j : Nat} (hk : k < htHeight 3)
    (hj : j < 2 ^ (htHeight 3 - k)) :
    evalWithAnswerFn h (topTableM skSeed) k j = canonTop h skSeed k j :=
  topTable_canon h skSeed k j hk hj

/-- A present top-tree leaf (`j < 416`). -/
theorem canonTop_leaf (h : Hash) (skSeed : BitVec 128) {j : Nat} (hj : j < htN 3) :
    canonTop h skSeed 0 j = (evalWithAnswerFn h (leafM skSeed 3 0 j none)).1 := by
  unfold canonTop treehashM
  simp only [hj, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

/-- A pad leaf of the top tree (`416 ≤ j`). -/
theorem canonTop_pad (h : Hash) (skSeed : BitVec 128) {j : Nat} (hj : htN 3 ≤ j) :
    canonTop h skSeed 0 j = evalWithAnswerFn h (padLeafM skSeed 3 0 j) := by
  have hj' : ¬ j < htN 3 := by omega
  unfold canonTop treehashM
  simp only [hj', ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

/-- An inner node of the top tree: the answer to its `wireH` merge query. -/
theorem canonTop_succ (h : Hash) (skSeed : BitVec 128) (k j : Nat) :
    canonTop h skSeed (k + 1) j =
      h (wireH 3 0 j k (merkleNodeOf (canonTop h skSeed k (2 * j)))
        (merkleNodeOf (canonTop h skSeed k (2 * j + 1)))) := by
  unfold canonTop
  conv_lhs => unfold treehashM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
  try rfl

/-! ### The gate target is a level-`8` node -/

theorem topCanon_level8 {h : Hash} {skSeed : BitVec 128} {tbl : Nat → Nat → BitVec 256}
    (hT : TopCanon h skSeed tbl) {j : Nat} (hj : j < 2) :
    tbl GC_LEVEL j = canonTop h skSeed GC_LEVEL j := by
  have h2 : (2 : Nat) ^ (htHeight 3 - GC_LEVEL) = 2 := by decide
  exact hT GC_LEVEL j (by decide) (by omega)

/-- The gate target's table index: `(pos >> 36) xor 1 = 1 - (pos >> 36)` below `POS_LIMIT`. -/
theorem gateIdx_eq {pos : Nat} (hpos : pos < POS_LIMIT) :
    (pos / 2 ^ htBitOffset 3 / 2 ^ GC_LEVEL) ^^^ 1 = 1 - pos / 2 ^ 36 := by
  have h36 : pos / 2 ^ htBitOffset 3 / 2 ^ GC_LEVEL = pos / 2 ^ 36 := by
    rw [Nat.div_div_eq_div_mul, ← pow_add]; rfl
  rw [h36]
  have hlt : pos / 2 ^ 36 < 2 := by
    apply Nat.div_lt_of_lt_mul
    have hP : POS_LIMIT < 2 ^ 36 * 2 := by decide
    omega
  rcases (show pos / 2 ^ 36 = 0 ∨ pos / 2 ^ 36 = 1 by omega) with h0 | h1
  · rw [h0]; decide
  · rw [h1]; decide

theorem gateTgt_eq_node (tbl : Nat → Nat → BitVec 256) {pos : Nat} (hpos : pos < POS_LIMIT) :
    gateTgt tbl pos = gcLow (merkleNodeOf (tbl GC_LEVEL (1 - pos / 2 ^ 36))) := by
  unfold gateTgt; rw [gateIdx_eq hpos]

theorem gateTgt_canon {h : Hash} {skSeed : BitVec 128} {tbl : Nat → Nat → BitVec 256}
    (hT : TopCanon h skSeed tbl) {pos : Nat} (hpos : pos < POS_LIMIT) :
    gateTgt tbl pos = gcLow (merkleNodeOf (canonTop h skSeed GC_LEVEL (1 - pos / 2 ^ 36))) := by
  rw [gateTgt_eq_node tbl hpos, topCanon_level8 hT (by omega)]

/-! ### The top auth path as a list -/

theorem topAuthOf_length (tbl : Nat → Nat → BitVec 256) (tl : Nat) :
    (topAuthOf tbl tl).length = htHeight 3 := by
  simp [topAuthOf]

theorem topAuthOf_getElem (tbl : Nat → Nat → BitVec 256) (tl : Nat) {k : Nat}
    (hk : k < (topAuthOf tbl tl).length) :
    (topAuthOf tbl tl)[k] = merkleNodeOf (tbl k ((tl / 2 ^ k) ^^^ 1)) := by
  simp [topAuthOf]

theorem topAuthOf_canon {h : Hash} {skSeed : BitVec 128} {tbl : Nat → Nat → BitVec 256}
    (hT : TopCanon h skSeed tbl) {tl : Nat} (htl : tl < 2 ^ htHeight 3) :
    topAuthOf tbl tl =
      (List.range (htHeight 3)).map fun k => merkleNodeOf (canonTop h skSeed k ((tl / 2 ^ k) ^^^ 1)) := by
  unfold topAuthOf
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  have h2 : 2 ≤ 2 ^ (htHeight 3 - k) :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (htHeight 3 - k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hq : tl / 2 ^ k < 2 ^ (htHeight 3 - k) := by
    apply Nat.div_lt_of_lt_mul
    rw [← pow_add, Nat.add_sub_cancel' hk.le]; exact htl
  rw [hT k _ hk (Nat.xor_lt_two_pow hq (by omega))]

/-! ### Slot `40`: strip (signer) and splice (verifier), field by field -/

@[simp] theorem gcStripSig_r (p : ParsedSig) : (gcStripSig p).r = p.r := rfl
@[simp] theorem gcStripSig_ctrsHt (p : ParsedSig) : (gcStripSig p).ctrsHt = p.ctrsHt := rfl
@[simp] theorem gcStripSig_step1 (p : ParsedSig) : (gcStripSig p).step1 = p.step1 := rfl
@[simp] theorem gcStripSig_chains (p : ParsedSig) : (gcStripSig p).chains = p.chains := rfl

theorem gcStripSig_merkle_gc (p : ParsedSig) :
    (gcStripSig p).merkle ⟨GC_SLOT, by decide⟩ = gcStrip (p.merkle ⟨GC_SLOT, by decide⟩) := by
  simp [gcStripSig]

theorem gcStripSig_merkle_ne (p : ParsedSig) {k : Fin MERKLE_SLOTS} (hk : k.val ≠ GC_SLOT) :
    (gcStripSig p).merkle k = p.merkle k := by
  simp [gcStripSig, hk]

@[simp] theorem gcSpliceSig_r (p : ParsedSig) (c : Nat) : (gcSpliceSig p c).r = p.r := rfl
@[simp] theorem gcSpliceSig_ctrsHt (p : ParsedSig) (c : Nat) : (gcSpliceSig p c).ctrsHt = p.ctrsHt := rfl
@[simp] theorem gcSpliceSig_step1 (p : ParsedSig) (c : Nat) : (gcSpliceSig p c).step1 = p.step1 := rfl
@[simp] theorem gcSpliceSig_chains (p : ParsedSig) (c : Nat) : (gcSpliceSig p c).chains = p.chains := rfl

theorem gcSpliceSig_merkle_gc (p : ParsedSig) (c : Nat) :
    (gcSpliceSig p c).merkle ⟨GC_SLOT, by decide⟩ = gcSplice (p.merkle ⟨GC_SLOT, by decide⟩) c := by
  simp [gcSpliceSig]

theorem gcSpliceSig_merkle_ne (p : ParsedSig) (c : Nat) {k : Fin MERKLE_SLOTS} (hk : k.val ≠ GC_SLOT) :
    (gcSpliceSig p c).merkle k = p.merkle k := by
  simp [gcSpliceSig, hk]

/-- The raw (low `105`-bit) part of the stripped slot-`40` value: node bits `16 .. 120`. -/
theorem gcStrip_toNat_lo (x : Node) : (gcStrip x).toNat % 2 ^ MERKLE_GC_LO = x.toNat / 2 ^ 16 % 2 ^ 105 := by
  rw [gcStrip_toNat]; unfold MERKLE_GC_LO; rfl

/-- The high part of the stripped slot-`40` value (its `SMALL` digit) is the unstripped node's `x >> 121`. -/
theorem gcStrip_toNat_hi (x : Node) : (gcStrip x).toNat / 2 ^ MERKLE_GC_LO = x.toNat / 2 ^ 121 := by
  rw [gcStrip_toNat, Nat.div_div_eq_div_mul, ← pow_add]; unfold MERKLE_GC_LO; rfl

end ShrincsGolfCandidate.Bgs4.Scheme

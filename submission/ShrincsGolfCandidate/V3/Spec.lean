import ShrincsGolf
import ShrincsGolfCandidate.V3.Digits
import ShrincsGolfCandidate.V3.BgsCode
import ShrincsGolfCandidate.V3.Requests

/-!
# V3 Functional Specification (`S = 2,935 B`, 129-bit Chain BGS-CC + 4-Layer WOTS+C, `N3 = 384 PART`)

Pure deterministic specification (`v3KeygenF`, `v3SignStructF`, `v3VerifyStructF`),
exact 2,935-byte wire codec (`Sig ≃ Bytes 2935` on `validTrits = true`), compression budget bound
function (`signCompBoundF`), and deterministic correctness (`v3_correct_det`).
-/

namespace ShrincsGolfCandidate.V3.Spec

open ShrincsGolf OracleComp BigOperators
open ShrincsGolfCandidate.V3.Digits ShrincsGolfCandidate.V3.BgsCode ShrincsGolfCandidate.V3.Requests

/-! ### Exact 2,935-byte Signature Structure & Wire Codec -/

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

/-- One hypertree layer signature (layer `l ∈ Fin 4`): 129-bit WOTS chains + 128-bit XMSS auth + grouped counter. -/
structure HtLayerSig (l : Fin 4) where
  wots : Fin (htL l) → Node129
  auth : Fin (htH l) → Node
  ctr  : BitVec (htCtrStoredBits l)
  deriving DecidableEq

/-- Structured representation of a 2,935-byte V3 signature (`182` 16B slots + `23 B` bit-packed tail). -/
structure Sig where
  rand       : Node
  uPath      : Fin 4 → Node
  bgs6       : Fin 7 → BgsRound6Sig
  bgs7       : BgsRound5Sig
  ht         : (l : Fin 4) → HtLayerSig l
  ctrFts     : BitVec BGS_CTR_STORED_BITS
  validTrits : Bool := true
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

/-- Pack `k` base-3 trits into a natural number `< 3^k`. -/
def packTritsNat (k : Nat) (f : Fin k → Fin 3) : Nat :=
  ∑ i : Fin k, (f i).val * 3 ^ i.val

theorem packTritsNat_lt (k : Nat) (f : Fin k → Fin 3) : packTritsNat k f < 3 ^ k := by
  induction k with
  | zero => simp [packTritsNat]
  | succ k ih =>
    unfold packTritsNat
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 : (∑ i : Fin k, (f i.castSucc).val * 3 ^ i.val) < 3 ^ k := ih (fun i => f i.castSucc)
    have h2 : (f (Fin.last k)).val ≤ 2 := Nat.lt_succ_iff.mp (f (Fin.last k)).isLt
    have h3 : (f (Fin.last k)).val * 3 ^ k ≤ 2 * 3 ^ k := Nat.mul_le_mul_right _ h2
    have hpow : 3 ^ (k + 1) = 3 ^ k + 2 * 3 ^ k := by ring
    omega

theorem unpackTrit_packTritsNat (k : Nat) (f : Fin k → Fin 3) (j : Fin k) :
    (packTritsNat k f / 3 ^ j.val) % 3 = (f j).val := by
  have hsplit :
      packTritsNat k f =
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), (f i).val * 3 ^ i.val) +
      (f j).val * 3 ^ j.val +
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), (f i).val * 3 ^ i.val) := by
    unfold packTritsNat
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
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), (f i).val * 3 ^ i.val) <
      3 ^ j.val := by
    have hbij :
        (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), (f i).val * 3 ^ i.val) =
        packTritsNat j.val (fun i => f ⟨i.val, by omega⟩) := by
      unfold packTritsNat
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin j.val => x.val) h)
      · intro i _
        exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij]
    exact packTritsNat_lt j.val (fun i => f ⟨i.val, by omega⟩)
  have hhigh :
      ∃ q, (∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), (f i).val * 3 ^ i.val) =
        q * 3 ^ (j.val + 1) := by
    refine ⟨∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val),
      (f i).val * 3 ^ (i.val - (j.val + 1)), ?_⟩
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : j.val + 1 ≤ i.val := (Finset.mem_filter.mp hi).2
    rw [mul_assoc, ← pow_add]
    congr 2; omega
  obtain ⟨q, hq⟩ := hhigh
  rw [hsplit, hq]
  set lo := ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), (f i).val * 3 ^ i.val
  have hpow1 : 3 ^ (j.val + 1) = 3 * 3 ^ j.val := by rw [pow_succ, mul_comm]
  rw [hpow1]
  have hrew : lo + (f j).val * 3 ^ j.val + q * (3 * 3 ^ j.val) =
      lo + ((f j).val + q * 3) * 3 ^ j.val := by ring
  rw [hrew, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlow, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (f j).isLt]

theorem packTritsNat_unpackTrit (k x : Nat) (hx : x < 3 ^ k) :
    packTritsNat k (fun i => ⟨(x / 3 ^ i.val) % 3, Nat.mod_lt _ (by decide)⟩) = x := by
  induction k generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    subst hx0; simp [packTritsNat]
  | succ k ih =>
    unfold packTritsNat
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ]
    have hx' : x / 3 < 3 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa [pow_succ, mul_comm] using hx
    have htail :
        (∑ i : Fin k, (x / 3 ^ (i.val + 1)) % 3 * 3 ^ (i.val + 1)) =
        3 * packTritsNat k (fun i => ⟨((x / 3) / 3 ^ i.val) % 3, Nat.mod_lt _ (by decide)⟩) := by
      unfold packTritsNat
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      ring
    rw [htail, ih (x / 3) hx']
    omega

/-- Helper: extract 16-byte `Node` from `Bytes 2935` at byte offset `byteOff`. -/
def nodeOfBytes (b : Bytes 2935) (byteOff : Nat) : Node :=
  (b.extractLsb' (8 * byteOff) 64, b.extractLsb' (8 * (byteOff + 8)) 64)

/-- Helper: extract 129-bit `Node129` from `Bytes 2935` at byte offset `byteOff` and `trit : Fin 3`. -/
def node129OfBytes (b : Bytes 2935) (byteOff : Nat) (trit : Fin 3) : Node129 :=
  (b.extractLsb' (8 * byteOff) 64, b.extractLsb' (8 * (byteOff + 8)) 63, trit)

/-- Map chain index `0..139` to its 16-byte node slot index in `0..181`. -/
def chainNodeIdx (j : Fin 140) : Fin 182 :=
  if j.val < 76 then ⟨5 + j.val, by omega⟩
  else if j.val < 98 then ⟨14 + j.val, by omega⟩
  else if j.val < 118 then ⟨24 + j.val, by omega⟩
  else ⟨33 + j.val, by omega⟩

def decodeTw0 (b : Bytes 2935) : BitVec 64 :=
  packBits 64 fun i => b.extractLsb' (128 * (chainNodeIdx ⟨i.val, by omega⟩).val + 127) 1

def decodeTw1 (b : Bytes 2935) : BitVec 64 :=
  packBits 64 fun i => b.extractLsb' (128 * (chainNodeIdx ⟨64 + i.val, by omega⟩).val + 127) 1

def decodeTw2Lo (b : Bytes 2935) : BitVec 12 :=
  packBits 12 fun i => b.extractLsb' (128 * (chainNodeIdx ⟨128 + i.val, by omega⟩).val + 127) 1

def decodeTw2 (b : Bytes 2935) : BitVec 64 :=
  let t2 : BitVec 56 := b.extractLsb' (8 * 2928) 56
  (t2.extractLsb' 4 52 ++ decodeTw2Lo b).cast (by decide)

def decodeTw3 (b : Bytes 2935) : BitVec 32 :=
  (b.extractLsb' (8 * 2912) 64).extractLsb' 0 32

/-- Decode a 2,935-byte V3 signature (`182` 16B slots with 140 carrier bits + `23 B` tail). -/
def decodeSig (b : Bytes 2935) : Sig :=
  let t0 : BitVec 64 := b.extractLsb' (8 * 2912) 64
  let t1 : BitVec 64 := b.extractLsb' (8 * 2920) 64
  let t2 : BitVec 56 := b.extractLsb' (8 * 2928) 56
  let tw0 : BitVec 64 := decodeTw0 b
  let tw1 : BitVec 64 := decodeTw1 b
  let tw2 : BitVec 64 := decodeTw2 b
  let tw3 : BitVec 32 := decodeTw3 b
  let ctrFts : BitVec BGS_CTR_STORED_BITS := (t0.extractLsb' 32 22).cast (by decide)
  let c0 : BitVec (htCtrStoredBits ⟨0, by decide⟩) :=
    ((t1.extractLsb' 0 9) ++ (t0.extractLsb' 54 10)).cast (by decide)
  let c1 : BitVec (htCtrStoredBits ⟨1, by decide⟩) := (t1.extractLsb' 9 20).cast (by decide)
  let c2 : BitVec (htCtrStoredBits ⟨2, by decide⟩) := (t1.extractLsb' 29 20).cast (by decide)
  let c3 : BitVec (htCtrStoredBits ⟨3, by decide⟩) :=
    ((t2.extractLsb' 0 4) ++ (t1.extractLsb' 49 15)).cast (by decide)
  let tritAt (j : Nat) : Fin 3 :=
    if j < 40 then ⟨(tw0.toNat / 3 ^ j) % 3, Nat.mod_lt _ (by decide)⟩
    else if j < 80 then ⟨(tw1.toNat / 3 ^ (j - 40)) % 3, Nat.mod_lt _ (by decide)⟩
    else if j < 120 then ⟨(tw2.toNat / 3 ^ (j - 80)) % 3, Nat.mod_lt _ (by decide)⟩
    else ⟨(tw3.toNat / 3 ^ (j - 120)) % 3, Nat.mod_lt _ (by decide)⟩
  { rand := nodeOfBytes b 0
    uPath := fun k => nodeOfBytes b (16 + 16 * k.val)
    bgs6 := fun ri =>
      let base := 80 + 112 * ri.val
      let jBase := 7 * ri.val
      { guard := node129OfBytes b base (tritAt jBase)
        edges := fun j => node129OfBytes b (base + 16 + 16 * j.val) (tritAt (jBase + 1 + j.val)) }
    bgs7 :=
      { guard := node129OfBytes b 864 (tritAt 49)
        edges := fun j => node129OfBytes b (864 + 16 + 16 * j.val) (tritAt (50 + j.val)) }
    ht := fun l =>
      let base := htSigOff l
      let jBase := match l with
        | ⟨0, _⟩ => 55
        | ⟨1, _⟩ => 76
        | ⟨2, _⟩ => 98
        | ⟨3, _⟩ => 118
      { wots := fun c => node129OfBytes b (base + 16 * c.val) (tritAt (jBase + c.val))
        auth := fun k => nodeOfBytes b (base + 16 * htL l + 16 * k.val)
        ctr := match l with
          | ⟨0, _⟩ => c0
          | ⟨1, _⟩ => c1
          | ⟨2, _⟩ => c2
          | ⟨3, _⟩ => c3 }
    ctrFts := ctrFts
    validTrits := decide (tw0.toNat < 3 ^ 40 ∧ tw1.toNat < 3 ^ 40 ∧
      tw2.toNat < 3 ^ 40 ∧ tw3.toNat < 3 ^ 20) }

/-- Trit of chain `j ∈ Fin 140` in a structured `Sig`. -/
def sigChainTrit (s : Sig) (j : Fin 140) : Fin 3 :=
  if h49 : j.val < 49 then
    let ri : Fin 7 := ⟨j.val / 7, by omega⟩
    let slot := j.val % 7
    if slot = 0 then (s.bgs6 ri).guard.2.2
    else ((s.bgs6 ri).edges ⟨slot - 1, by omega⟩).2.2
  else if _h55 : j.val < 55 then
    let slot := j.val - 49
    if slot = 0 then s.bgs7.guard.2.2
    else (s.bgs7.edges ⟨slot - 1, by omega⟩).2.2
  else if _h76 : j.val < 76 then
    ((s.ht ⟨0, by decide⟩).wots ⟨j.val - 55, by simp [htL, htLLo, htLHi]; omega⟩).2.2
  else if _h98 : j.val < 98 then
    ((s.ht ⟨1, by decide⟩).wots ⟨j.val - 76, by simp [htL, htLLo, htLHi]; omega⟩).2.2
  else if _h118 : j.val < 118 then
    ((s.ht ⟨2, by decide⟩).wots ⟨j.val - 98, by simp [htL, htLLo, htLHi]; omega⟩).2.2
  else
    ((s.ht ⟨3, by decide⟩).wots ⟨j.val - 118, by simp [htL, htLLo, htLHi]; omega⟩).2.2

def sigTw0 (s : Sig) : BitVec 64 :=
  BitVec.ofNat 64 (packTritsNat 40 fun i => sigChainTrit s ⟨i.val, by omega⟩)

def sigTw1 (s : Sig) : BitVec 64 :=
  BitVec.ofNat 64 (packTritsNat 40 fun i => sigChainTrit s ⟨40 + i.val, by omega⟩)

def sigTw2 (s : Sig) : BitVec 64 :=
  BitVec.ofNat 64 (packTritsNat 40 fun i => sigChainTrit s ⟨80 + i.val, by omega⟩)

def sigTw3 (s : Sig) : BitVec 32 :=
  BitVec.ofNat 32 (packTritsNat 20 fun i => sigChainTrit s ⟨120 + i.val, by omega⟩)

def carrierBit (s : Sig) (j : Fin 140) : BitVec 1 :=
  if j.val < 64 then (sigTw0 s).extractLsb' j.val 1
  else if j.val < 128 then (sigTw1 s).extractLsb' (j.val - 64) 1
  else (sigTw2 s).extractLsb' (j.val - 128) 1

/-- Wire 128-bit representation of a 129-bit chain node with trit-carrier bit in bit 63 of `w1`. -/
def chainSlotNode (s : Sig) (j : Fin 140) (n : Node129) : Node :=
  (n.1, (carrierBit s j ++ n.2.1).cast (by decide))

/-- Wire 128-bit node `nodeIdx` (`0..181`) of the 2,912-byte node prefix of a V3 signature. -/
def sigNode (s : Sig) (nodeIdx : Fin 182) : Node :=
  if nodeIdx.val = 0 then s.rand
  else if h1 : nodeIdx.val < 5 then s.uPath ⟨nodeIdx.val - 1, by omega⟩
  else if h2 : nodeIdx.val < 54 then
    let bIdx := nodeIdx.val - 5
    let ri : Fin 7 := ⟨bIdx / 7, by omega⟩
    let slot := bIdx % 7
    let nd := if slot = 0 then (s.bgs6 ri).guard else (s.bgs6 ri).edges ⟨slot - 1, by omega⟩
    chainSlotNode s ⟨bIdx, by omega⟩ nd
  else if h2b : nodeIdx.val < 60 then
    let slot := nodeIdx.val - 54
    let nd := if slot = 0 then s.bgs7.guard else s.bgs7.edges ⟨slot - 1, by omega⟩
    chainSlotNode s ⟨nodeIdx.val - 5, by omega⟩ nd
  else if h3 : nodeIdx.val < 90 then
    let j := nodeIdx.val - 60
    if hj : j < 21 then
      chainSlotNode s ⟨nodeIdx.val - 5, by omega⟩ ((s.ht ⟨0, by decide⟩).wots ⟨j, hj⟩)
    else (s.ht ⟨0, by decide⟩).auth ⟨j - 21, by simp [htH]; omega⟩
  else if h4 : nodeIdx.val < 122 then
    let j := nodeIdx.val - 90
    if hj : j < 22 then
      chainSlotNode s ⟨nodeIdx.val - 14, by omega⟩ ((s.ht ⟨1, by decide⟩).wots ⟨j, hj⟩)
    else (s.ht ⟨1, by decide⟩).auth ⟨j - 22, by simp [htH]; omega⟩
  else if h5 : nodeIdx.val < 151 then
    let j := nodeIdx.val - 122
    if hj : j < 20 then
      chainSlotNode s ⟨nodeIdx.val - 24, by omega⟩ ((s.ht ⟨2, by decide⟩).wots ⟨j, hj⟩)
    else (s.ht ⟨2, by decide⟩).auth ⟨j - 20, by simp [htH]; omega⟩
  else
    let j := nodeIdx.val - 151
    if hj : j < 22 then
      chainSlotNode s ⟨nodeIdx.val - 33, by omega⟩ ((s.ht ⟨3, by decide⟩).wots ⟨j, hj⟩)
    else (s.ht ⟨3, by decide⟩).auth ⟨j - 22, by simp [htH]; omega⟩

def sigTailWord (s : Sig) : Fin 3 → BitVec 64
  | ⟨0, _⟩ =>
    let tw3 : BitVec 32 := sigTw3 s
    let ctrFts : BitVec 22 := s.ctrFts.cast (by decide)
    let c0 : BitVec 19 := (s.ht ⟨0, by decide⟩).ctr.cast (by decide)
    let c0Lo : BitVec 10 := c0.extractLsb' 0 10
    (c0Lo ++ (ctrFts ++ tw3)).cast (by decide)
  | ⟨1, _⟩ =>
    let c0 : BitVec 19 := (s.ht ⟨0, by decide⟩).ctr.cast (by decide)
    let c0Hi : BitVec 9 := c0.extractLsb' 10 9
    let c1 : BitVec 20 := (s.ht ⟨1, by decide⟩).ctr.cast (by decide)
    let c2 : BitVec 20 := (s.ht ⟨2, by decide⟩).ctr.cast (by decide)
    let c3 : BitVec 19 := (s.ht ⟨3, by decide⟩).ctr.cast (by decide)
    let c3Lo : BitVec 15 := c3.extractLsb' 0 15
    (c3Lo ++ (c2 ++ (c1 ++ c0Hi))).cast (by decide)
  | ⟨2, _⟩ =>
    let c3 : BitVec 19 := (s.ht ⟨3, by decide⟩).ctr.cast (by decide)
    let c3Hi : BitVec 4 := c3.extractLsb' 15 4
    let tw2Hi : BitVec 52 := (sigTw2 s).extractLsb' 12 52
    (0#8 ++ (tw2Hi ++ c3Hi)).cast (by decide)

/-- Word `i` (`0..366`) of a 2,935-byte V3 signature (`0..363` = node slots, `364..366` = tail `T0..T2`). -/
def sigWord (s : Sig) (i : Fin 367) : BitVec 64 :=
  if _h : i.val < 364 then
    let nd := sigNode s ⟨i.val / 2, by omega⟩
    if i.val % 2 = 1 then nd.2 else nd.1
  else
    sigTailWord s ⟨i.val - 364, by omega⟩

def encodeSig (s : Sig) : Bytes 2935 :=
  (Requests.packWords 367 (sigWord s)).extractLsb' 0 (8 * 2935)

private theorem extract_encodeSig_of_le (s : Sig) (start len : Nat) (hle : start + len ≤ 8 * 2935) :
    (encodeSig s).extractLsb' start len = (Requests.packWords 367 (sigWord s)).extractLsb' start len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [encodeSig, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
  simp only [show start + i < 8 * 2935 by omega, decide_true, Bool.true_and]

private theorem extract_word_encodeSig (s : Sig) (j : Fin 366) :
    (encodeSig s).extractLsb' (64 * j.val) 64 = sigWord s ⟨j.val, by omega⟩ := by
  rw [extract_encodeSig_of_le s (64 * j.val) 64 (by omega)]
  exact Requests.unpackWord_packWords (sigWord s) ⟨j.val, by omega⟩

private theorem tailWord_encodeSig (s : Sig) (j : Fin 2) :
    (encodeSig s).extractLsb' (8 * (2912 + 8 * j.val)) 64 = sigTailWord s ⟨j.val, by omega⟩ := by
  rw [show 8 * (2912 + 8 * j.val) = 64 * (364 + j.val) by omega,
    extract_word_encodeSig s ⟨364 + j.val, by omega⟩]
  unfold sigWord
  dsimp only
  rw [dif_neg (by omega)]
  have hj : (⟨364 + j.val - 364, by omega⟩ : Fin 3) = ⟨j.val, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hj]

private theorem extract_t2_encodeSig (s : Sig) :
    (encodeSig s).extractLsb' (8 * 2928) 56 = (sigTailWord s ⟨2, by decide⟩).extractLsb' 0 56 := by
  rw [extract_encodeSig_of_le s (8 * 2928) 56 (by decide)]
  have h1 :
      (Requests.packWords 367 (sigWord s)).extractLsb' (8 * 2928) 56 =
      ((Requests.packWords 367 (sigWord s)).extractLsb' (64 * 366) 64).extractLsb' 0 56 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      show i < 64 by omega, Nat.zero_add, show 64 * 366 + i = 8 * 2928 + i by omega]
  rw [h1]
  have h2 := Requests.unpackWord_packWords (sigWord s) ⟨366, by decide⟩
  unfold Requests.unpackWord at h2
  rw [h2]
  rfl

private theorem nodeOfBytes_encodeSig (s : Sig) (k : Fin 182) :
    nodeOfBytes (encodeSig s) (16 * k.val) = sigNode s k := by
  unfold nodeOfBytes
  have h1 : 8 * (16 * k.val) = 64 * (2 * k.val) := by omega
  have h2 : 8 * (16 * k.val + 8) = 64 * (2 * k.val + 1) := by omega
  rw [h1, h2]
  have hw1 := extract_word_encodeSig s ⟨2 * k.val, by omega⟩
  have hw2 := extract_word_encodeSig s ⟨2 * k.val + 1, by omega⟩
  rw [hw1, hw2]
  unfold sigWord
  have hlt1 : 2 * k.val < 364 := by omega
  have hlt2 : 2 * k.val + 1 < 364 := by omega
  have hdiv1 : (2 * k.val) / 2 = k.val := by omega
  have hdiv2 : (2 * k.val + 1) / 2 = k.val := by omega
  have hmod1 : (2 * k.val) % 2 = 0 := by omega
  have hmod2 : (2 * k.val + 1) % 2 = 1 := by omega
  simp only [hlt1, hlt2, ↓reduceDIte, hmod1, hmod2, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
  have hk1 : (⟨(2 * k.val) / 2, by omega⟩ : Fin 182) = k := Fin.ext hdiv1
  have hk2 : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin 182) = k := Fin.ext hdiv2
  rw [hk1, hk2]

private theorem node129OfBytes_eq {b : Bytes 2935} {k : Fin 182} {t : Fin 3} :
    node129OfBytes b (16 * k.val) t =
      ((nodeOfBytes b (16 * k.val)).1, (nodeOfBytes b (16 * k.val)).2.extractLsb' 0 63, t) := by
  unfold node129OfBytes nodeOfBytes
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, show i < 64 by omega, decide_true, Bool.true_and, Nat.zero_add]

private theorem chainSlotNode_extract_lo63 (s : Sig) (j : Fin 140) (n : Node129) :
    (chainSlotNode s j n).2.extractLsb' 0 63 = n.2.1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [chainSlotNode, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    Nat.zero_add, BitVec.getLsbD_cast, BitVec.getLsbD_append, ite_true]

private theorem chainSlotNode_extract_carrier (s : Sig) (j : Fin 140) (n : Node129) :
    (chainSlotNode s j n).2.extractLsb' 63 1 = carrierBit s j := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [chainSlotNode, BitVec.getLsbD_extractLsb', Nat.zero_lt_one, decide_true, Bool.true_and,
    Nat.add_zero, BitVec.getLsbD_cast, BitVec.getLsbD_append, show ¬ (63 < 63) by omega,
    ite_false, Nat.sub_self]

private theorem sigNode_chainNodeIdx_carrier (s : Sig) (j : Fin 140) :
    (sigNode s (chainNodeIdx j)).2.extractLsb' 63 1 = carrierBit s j := by
  unfold chainNodeIdx sigNode
  by_cases h49 : j.val < 49
  · have h76 : j.val < 76 := by omega
    simp only [h76, ↓reduceIte, show ¬ (5 + j.val = 0) by omega, show ¬ (5 + j.val < 5) by omega,
      show 5 + j.val < 54 by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
    exact chainSlotNode_extract_carrier s ⟨j.val, by omega⟩ _
  · by_cases h55 : j.val < 55
    · have h76 : j.val < 76 := by omega
      simp only [h76, ↓reduceIte, show ¬ (5 + j.val = 0) by omega, show ¬ (5 + j.val < 5) by omega,
        show ¬ (5 + j.val < 54) by omega, show 5 + j.val < 60 by omega, ↓reduceDIte]
      have hj : (⟨5 + j.val - 5, by omega⟩ : Fin 140) = j := Fin.ext (by dsimp; omega)
      rw [hj]; exact chainSlotNode_extract_carrier s j _
    · by_cases h76 : j.val < 76
      · simp only [h76, ↓reduceIte, show ¬ (5 + j.val = 0) by omega, show ¬ (5 + j.val < 5) by omega,
          show ¬ (5 + j.val < 54) by omega, show ¬ (5 + j.val < 60) by omega,
          show 5 + j.val < 90 by omega, ↓reduceDIte,
          show 5 + j.val - 60 < 21 by omega]
        have hj : (⟨5 + j.val - 5, by omega⟩ : Fin 140) = j := Fin.ext (by dsimp; omega)
        rw [hj]; exact chainSlotNode_extract_carrier s j _
      · by_cases h98 : j.val < 98
        · simp only [h76, h98, ↓reduceIte, show ¬ (14 + j.val = 0) by omega,
            show ¬ (14 + j.val < 5) by omega, show ¬ (14 + j.val < 54) by omega,
            show ¬ (14 + j.val < 60) by omega, show ¬ (14 + j.val < 90) by omega,
            show 14 + j.val < 122 by omega, ↓reduceDIte,
            show 14 + j.val - 90 < 22 by omega]
          have hj : (⟨14 + j.val - 14, by omega⟩ : Fin 140) = j := Fin.ext (by dsimp; omega)
          rw [hj]; exact chainSlotNode_extract_carrier s j _
        · by_cases h118 : j.val < 118
          · simp only [h76, h98, h118, ↓reduceIte, show ¬ (24 + j.val = 0) by omega,
              show ¬ (24 + j.val < 5) by omega, show ¬ (24 + j.val < 54) by omega,
              show ¬ (24 + j.val < 60) by omega, show ¬ (24 + j.val < 90) by omega,
              show ¬ (24 + j.val < 122) by omega, show 24 + j.val < 151 by omega, ↓reduceDIte,
              show 24 + j.val - 122 < 20 by omega]
            have hj : (⟨24 + j.val - 24, by omega⟩ : Fin 140) = j := Fin.ext (by dsimp; omega)
            rw [hj]; exact chainSlotNode_extract_carrier s j _
          · simp only [h76, h98, h118, ↓reduceIte, show ¬ (33 + j.val = 0) by omega,
              show ¬ (33 + j.val < 5) by omega, show ¬ (33 + j.val < 54) by omega,
              show ¬ (33 + j.val < 60) by omega, show ¬ (33 + j.val < 90) by omega,
              show ¬ (33 + j.val < 122) by omega, show ¬ (33 + j.val < 151) by omega, ↓reduceDIte,
              show 33 + j.val - 151 < 22 by omega]
            have hj : (⟨33 + j.val - 33, by omega⟩ : Fin 140) = j := Fin.ext (by dsimp; omega)
            rw [hj]; exact chainSlotNode_extract_carrier s j _

private theorem extract_carrier_encodeSig (s : Sig) (j : Fin 140) :
    (encodeSig s).extractLsb' (128 * (chainNodeIdx j).val + 127) 1 = carrierBit s j := by
  have h1 : (encodeSig s).extractLsb' (128 * (chainNodeIdx j).val + 127) 1 =
      ((nodeOfBytes (encodeSig s) (16 * (chainNodeIdx j).val)).2).extractLsb' 63 1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    unfold nodeOfBytes
    simp only [BitVec.getLsbD_extractLsb', Nat.zero_lt_one, decide_true, Bool.true_and,
      Nat.add_zero, show 63 < 64 by omega]
    congr 1; omega
  rw [h1, nodeOfBytes_encodeSig]
  exact sigNode_chainNodeIdx_carrier s j

private theorem extract_t0_tw3 (s : Sig) :
    (sigTailWord s ⟨0, by decide⟩).extractLsb' 0 32 = sigTw3 s := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [sigTailWord, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add,
    BitVec.getLsbD_cast, BitVec.getLsbD_append, show i < 54 by omega, ↓reduceIte]

private theorem extract_t0_ctrFts (s : Sig) :
    ((sigTailWord s ⟨0, by decide⟩).extractLsb' 32 22).cast (by decide) = s.ctrFts := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BGS_CTR_STORED_BITS] at hi
  simp only [sigTailWord, BitVec.getLsbD_cast, BitVec.getLsbD_extractLsb', hi, decide_true,
    Bool.true_and, BitVec.getLsbD_append, show 32 + i < 54 by omega,
    show ¬ (32 + i < 32) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem extract_t0_c0lo (s : Sig) :
    (sigTailWord s ⟨0, by decide⟩).extractLsb' 54 10 =
      ((s.ht ⟨0, by decide⟩).ctr.cast (by decide : htCtrStoredBits ⟨0, by decide⟩ = 19)).extractLsb' 0 10 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [sigTailWord, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    BitVec.getLsbD_cast, BitVec.getLsbD_append, show ¬ (54 + i < 54) by omega, ↓reduceIte,
    Nat.add_sub_cancel_left, Nat.zero_add]

private theorem extract_t1_c0hi (s : Sig) :
    (sigTailWord s ⟨1, by decide⟩).extractLsb' 0 9 =
      ((s.ht ⟨0, by decide⟩).ctr.cast (by decide : htCtrStoredBits ⟨0, by decide⟩ = 19)).extractLsb' 10 9 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [sigTailWord, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add,
    BitVec.getLsbD_cast, BitVec.getLsbD_append, show i < 49 by omega, show i < 29 by omega, ↓reduceIte]

private theorem extract_t1_c1 (s : Sig) :
    ((sigTailWord s ⟨1, by decide⟩).extractLsb' 9 20).cast (by decide : 20 = htCtrStoredBits ⟨1, by decide⟩) =
      (s.ht ⟨1, by decide⟩).ctr := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [htCtrStoredBits, htCtrBits, htGrpShift] at hi
  simp only [sigTailWord, BitVec.getLsbD_cast, BitVec.getLsbD_extractLsb', hi, decide_true,
    Bool.true_and, BitVec.getLsbD_append, show 9 + i < 49 by omega, show 9 + i < 29 by omega,
    show ¬ (9 + i < 9) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem extract_t1_c2 (s : Sig) :
    ((sigTailWord s ⟨1, by decide⟩).extractLsb' 29 20).cast (by decide : 20 = htCtrStoredBits ⟨2, by decide⟩) =
      (s.ht ⟨2, by decide⟩).ctr := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [htCtrStoredBits, htCtrBits, htGrpShift] at hi
  simp only [sigTailWord, BitVec.getLsbD_cast, BitVec.getLsbD_extractLsb', hi, decide_true,
    Bool.true_and, BitVec.getLsbD_append, show 29 + i < 49 by omega,
    show ¬ (29 + i < 29) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem extract_t1_c3lo (s : Sig) :
    (sigTailWord s ⟨1, by decide⟩).extractLsb' 49 15 =
      ((s.ht ⟨3, by decide⟩).ctr.cast (by decide : htCtrStoredBits ⟨3, by decide⟩ = 19)).extractLsb' 0 15 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [sigTailWord, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    BitVec.getLsbD_cast, BitVec.getLsbD_append, show ¬ (49 + i < 49) by omega, ↓reduceIte,
    Nat.add_sub_cancel_left, Nat.zero_add]

private theorem extract_t2_c3hi (s : Sig) :
    ((sigTailWord s ⟨2, by decide⟩).extractLsb' 0 56).extractLsb' 0 4 =
      ((s.ht ⟨3, by decide⟩).ctr.cast (by decide : htCtrStoredBits ⟨3, by decide⟩ = 19)).extractLsb' 15 4 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [sigTailWord, BitVec.getLsbD_extractLsb', hi, show i < 56 by omega,
    decide_true, Bool.true_and, Nat.zero_add, BitVec.getLsbD_cast, BitVec.getLsbD_append, ↓reduceIte]

private theorem extract_t2_tw2hi (s : Sig) :
    ((sigTailWord s ⟨2, by decide⟩).extractLsb' 0 56).extractLsb' 4 52 =
      (sigTw2 s).extractLsb' 12 52 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [sigTailWord, BitVec.getLsbD_extractLsb', hi, show 4 + i < 56 by omega,
    decide_true, Bool.true_and, Nat.zero_add, BitVec.getLsbD_cast, BitVec.getLsbD_append,
    show ¬ (4 + i < 4) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem append_split_bv {a b c : Nat} (hc : a + b = c) (hc' : b + a = c) (v : BitVec c) :
    ((v.extractLsb' a b) ++ (v.extractLsb' 0 a)).cast hc' = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_append]
  by_cases h : i < a
  · rw [if_pos h, BitVec.getLsbD_extractLsb']; simp [h]
  · rw [if_neg h, BitVec.getLsbD_extractLsb']
    have h1 : i - a < b := by omega
    have h2 : a + (i - a) = i := by omega
    simp [h1, h2]

private theorem node129_eq_of_parts {a b : Node129}
    (h1 : a.1 = b.1) (h2 : a.2.1 = b.2.1) (h3 : a.2.2 = b.2.2) : a = b := by
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
  simp only at h1 h2 h3; exact Prod.ext h1 (Prod.ext h2 h3)

private theorem bgsRound6Sig_eq {a b : BgsRound6Sig}
    (h1 : a.guard = b.guard) (h2 : a.edges = b.edges) : a = b := by
  cases a; cases b; simp only [BgsRound6Sig.mk.injEq]; exact ⟨h1, h2⟩

private theorem bgsRound5Sig_eq {a b : BgsRound5Sig}
    (h1 : a.guard = b.guard) (h2 : a.edges = b.edges) : a = b := by
  cases a; cases b; simp only [BgsRound5Sig.mk.injEq]; exact ⟨h1, h2⟩

private theorem htLayerSig_eq {l : Fin 4} {a b : HtLayerSig l}
    (h1 : a.wots = b.wots) (h2 : a.auth = b.auth) (h3 : a.ctr = b.ctr) : a = b := by
  cases a; cases b; simp only [HtLayerSig.mk.injEq]; exact ⟨h1, h2, h3⟩

private theorem sig_eq {a b : Sig}
    (h1 : a.rand = b.rand) (h2 : a.uPath = b.uPath) (h3 : a.bgs6 = b.bgs6)
    (h4 : a.bgs7 = b.bgs7) (h5 : a.ht = b.ht) (h6 : a.ctrFts = b.ctrFts)
    (h7 : a.validTrits = b.validTrits) : a = b := by
  cases a; cases b; simp only [Sig.mk.injEq]; exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

private theorem pow3_40_lt_2_64 : 3 ^ 40 < 2 ^ 64 := by decide
private theorem pow3_20_lt_2_32 : 3 ^ 20 < 2 ^ 32 := by decide

theorem decodeSig_encodeSig (s : Sig) (hv : s.validTrits = true) :
    decodeSig (encodeSig s) = s := by
  have ht0 : (encodeSig s).extractLsb' (8 * 2912) 64 = sigTailWord s ⟨0, by decide⟩ :=
    tailWord_encodeSig s ⟨0, by decide⟩
  have ht1 : (encodeSig s).extractLsb' (8 * 2920) 64 = sigTailWord s ⟨1, by decide⟩ :=
    tailWord_encodeSig s ⟨1, by decide⟩
  have ht2 : (encodeSig s).extractLsb' (8 * 2928) 56 = (sigTailWord s ⟨2, by decide⟩).extractLsb' 0 56 :=
    extract_t2_encodeSig s
  have htw0 : decodeTw0 (encodeSig s) = sigTw0 s := by
    unfold decodeTw0
    have hfn : (fun i : Fin 64 =>
        (encodeSig s).extractLsb' (128 * (chainNodeIdx ⟨i.val, by omega⟩).val + 127) 1) =
        (fun i : Fin 64 => (sigTw0 s).extractLsb' i.val 1) := by
      funext i
      rw [extract_carrier_encodeSig s ⟨i.val, by omega⟩]
      simp only [carrierBit, i.isLt, ↓reduceIte]
    rw [hfn, packBits_extractBit]
  have htw1 : decodeTw1 (encodeSig s) = sigTw1 s := by
    unfold decodeTw1
    have hfn : (fun i : Fin 64 =>
        (encodeSig s).extractLsb' (128 * (chainNodeIdx ⟨64 + i.val, by omega⟩).val + 127) 1) =
        (fun i : Fin 64 => (sigTw1 s).extractLsb' i.val 1) := by
      funext i
      rw [extract_carrier_encodeSig s ⟨64 + i.val, by omega⟩]
      simp only [carrierBit, show ¬ (64 + i.val < 64) by omega, show 64 + i.val < 128 by omega,
        ↓reduceIte, Nat.add_sub_cancel_left]
    rw [hfn, packBits_extractBit]
  have htw2lo : decodeTw2Lo (encodeSig s) = (sigTw2 s).extractLsb' 0 12 := by
    unfold decodeTw2Lo
    have hfn : (fun i : Fin 12 =>
        (encodeSig s).extractLsb' (128 * (chainNodeIdx ⟨128 + i.val, by omega⟩).val + 127) 1) =
        (fun i : Fin 12 => ((sigTw2 s).extractLsb' 0 12).extractLsb' i.val 1) := by
      funext i
      rw [extract_carrier_encodeSig s ⟨128 + i.val, by omega⟩]
      simp only [carrierBit, show ¬ (128 + i.val < 64) by omega,
        show ¬ (128 + i.val < 128) by omega, ite_false, Nat.add_sub_cancel_left]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      have hb0 : b = 0 := by omega
      subst hb0
      simp only [BitVec.getLsbD_extractLsb', Nat.zero_lt_one,
        show i.val < 12 by omega, decide_true, Bool.true_and, Nat.add_zero, Nat.zero_add]
    rw [hfn, packBits_extractBit]
  have htw2 : decodeTw2 (encodeSig s) = sigTw2 s := by
    unfold decodeTw2
    dsimp only
    rw [ht2, htw2lo, extract_t2_tw2hi]
    exact append_split_bv (by decide) (by decide) (sigTw2 s)
  have htw3 : decodeTw3 (encodeSig s) = sigTw3 s := by
    unfold decodeTw3
    rw [ht0, extract_t0_tw3]
  have htw0_lt : (sigTw0 s).toNat < 3 ^ 40 := by
    unfold sigTw0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans (packTritsNat_lt _ _) pow3_40_lt_2_64)]
    exact packTritsNat_lt _ _
  have htw1_lt : (sigTw1 s).toNat < 3 ^ 40 := by
    unfold sigTw1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans (packTritsNat_lt _ _) pow3_40_lt_2_64)]
    exact packTritsNat_lt _ _
  have htw2_lt : (sigTw2 s).toNat < 3 ^ 40 := by
    unfold sigTw2
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans (packTritsNat_lt _ _) pow3_40_lt_2_64)]
    exact packTritsNat_lt _ _
  have htw3_lt : (sigTw3 s).toNat < 3 ^ 20 := by
    unfold sigTw3
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans (packTritsNat_lt _ _) pow3_20_lt_2_32)]
    exact packTritsNat_lt _ _
  have htrit (j : Fin 140) :
      (if j.val < 40 then ⟨((sigTw0 s).toNat / 3 ^ j.val) % 3, Nat.mod_lt _ (by decide)⟩
       else if j.val < 80 then ⟨((sigTw1 s).toNat / 3 ^ (j.val - 40)) % 3, Nat.mod_lt _ (by decide)⟩
       else if j.val < 120 then ⟨((sigTw2 s).toNat / 3 ^ (j.val - 80)) % 3, Nat.mod_lt _ (by decide)⟩
       else ⟨((sigTw3 s).toNat / 3 ^ (j.val - 120)) % 3, Nat.mod_lt _ (by decide)⟩) =
      sigChainTrit s j := by
    by_cases h40 : j.val < 40
    · rw [if_pos h40]
      apply Fin.ext
      unfold sigTw0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans (packTritsNat_lt _ _) pow3_40_lt_2_64)]
      exact unpackTrit_packTritsNat 40 _ ⟨j.val, h40⟩
    · by_cases h80 : j.val < 80
      · rw [if_neg h40, if_pos h80]
        apply Fin.ext
        unfold sigTw1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans (packTritsNat_lt _ _) pow3_40_lt_2_64)]
        have hu := unpackTrit_packTritsNat 40 (fun i => sigChainTrit s ⟨40 + i.val, by omega⟩) ⟨j.val - 40, by omega⟩
        dsimp only at hu
        rwa [show (⟨40 + (j.val - 40), by omega⟩ : Fin 140) = j from Fin.ext (by dsimp; omega)] at hu
      · by_cases h120 : j.val < 120
        · rw [if_neg h40, if_neg h80, if_pos h120]
          apply Fin.ext
          unfold sigTw2
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans (packTritsNat_lt _ _) pow3_40_lt_2_64)]
          have hu := unpackTrit_packTritsNat 40 (fun i => sigChainTrit s ⟨80 + i.val, by omega⟩) ⟨j.val - 80, by omega⟩
          dsimp only at hu
          rwa [show (⟨80 + (j.val - 80), by omega⟩ : Fin 140) = j from Fin.ext (by dsimp; omega)] at hu
        · rw [if_neg h40, if_neg h80, if_neg h120]
          apply Fin.ext
          unfold sigTw3
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans (packTritsNat_lt _ _) pow3_20_lt_2_32)]
          have hu := unpackTrit_packTritsNat 20 (fun i => sigChainTrit s ⟨120 + i.val, by omega⟩) ⟨j.val - 120, by omega⟩
          dsimp only at hu
          rwa [show (⟨120 + (j.val - 120), by omega⟩ : Fin 140) = j from Fin.ext (by dsimp; omega)] at hu
  unfold decodeSig
  simp only [ht0, ht1, ht2, htw0, htw1, htw2, htw3, extract_t0_ctrFts,
    extract_t0_c0lo, extract_t1_c0hi, extract_t1_c1, extract_t1_c2, extract_t1_c3lo,
    extract_t2_c3hi]
  refine sig_eq ?_ ?_ ?_ ?_ ?_ rfl ?_
  all_goals dsimp only
  · exact nodeOfBytes_encodeSig s ⟨0, by decide⟩
  · funext k
    have h := nodeOfBytes_encodeSig s ⟨1 + k.val, by omega⟩
    rw [show 16 * (1 + k.val) = 16 + 16 * k.val by omega] at h
    simpa [sigNode, show 1 + k.val < 5 by omega] using h
  · funext ri
    refine bgsRound6Sig_eq ?_ ?_
    · dsimp only
      rw [show 80 + 112 * ri.val = 16 * (5 + 7 * ri.val) by omega,
        node129OfBytes_eq (k := ⟨5 + 7 * ri.val, by omega⟩),
        nodeOfBytes_encodeSig s ⟨5 + 7 * ri.val, by omega⟩]
      unfold sigNode
      simp only [show ¬ (5 + 7 * ri.val = 0) by omega, show ¬ (5 + 7 * ri.val < 5) by omega,
        show 5 + 7 * ri.val < 54 by omega, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left,
        show (7 * ri.val) % 7 = 0 by omega,
        show (⟨(7 * ri.val) / 7, by omega⟩ : Fin 7) = ri from Fin.ext (by dsimp; omega)]
      have htr := htrit ⟨7 * ri.val, by omega⟩
      simp only [sigChainTrit, show 7 * ri.val < 49 by omega, ↓reduceDIte,
        show (7 * ri.val) % 7 = 0 by omega,
        show (⟨(7 * ri.val) / 7, by omega⟩ : Fin 7) = ri from Fin.ext (by dsimp; omega)] at htr
      exact node129_eq_of_parts rfl (chainSlotNode_extract_lo63 _ _ _) htr
    · funext j
      dsimp only
      rw [show 80 + 112 * ri.val + 16 + 16 * j.val = 16 * (6 + 7 * ri.val + j.val) by omega,
        node129OfBytes_eq (k := ⟨6 + 7 * ri.val + j.val, by omega⟩),
        nodeOfBytes_encodeSig s ⟨6 + 7 * ri.val + j.val, by omega⟩]
      unfold sigNode
      have hsub : 6 + 7 * ri.val + j.val - 5 = 7 * ri.val + (j.val + 1) := by omega
      simp only [show ¬ (6 + 7 * ri.val + j.val = 0) by omega,
        show ¬ (6 + 7 * ri.val + j.val < 5) by omega,
        show 6 + 7 * ri.val + j.val < 54 by omega, ↓reduceIte, ↓reduceDIte, hsub,
        show (7 * ri.val + (j.val + 1)) % 7 = j.val + 1 by omega,
        show ¬ (j.val + 1 = 0) by omega,
        show (⟨(7 * ri.val + (j.val + 1)) / 7, by omega⟩ : Fin 7) = ri from Fin.ext (by dsimp; omega),
        show (⟨j.val + 1 - 1, by omega⟩ : Fin 6) = j from Fin.ext rfl]
      have htr := htrit ⟨7 * ri.val + 1 + j.val, by omega⟩
      simp only [sigChainTrit, show 7 * ri.val + 1 + j.val < 49 by omega, ↓reduceDIte,
        show (7 * ri.val + 1 + j.val) % 7 = j.val + 1 by omega, show ¬ (j.val + 1 = 0) by omega,
        show (⟨(7 * ri.val + 1 + j.val) / 7, by omega⟩ : Fin 7) = ri from Fin.ext (by dsimp; omega),
        show (⟨j.val + 1 - 1, by omega⟩ : Fin 6) = j from Fin.ext rfl] at htr
      exact node129_eq_of_parts rfl (chainSlotNode_extract_lo63 _ _ _) htr
  · refine bgsRound5Sig_eq ?_ ?_
    · dsimp only
      rw [show (864 : Nat) = 16 * 54 by decide,
        node129OfBytes_eq (k := ⟨54, by decide⟩),
        nodeOfBytes_encodeSig s ⟨54, by decide⟩]
      unfold sigNode
      simp only [show ¬ (54 = 0) by decide, show ¬ (54 < 5) by decide,
        show ¬ (54 < 54) by decide, show (54 : Nat) < 60 by decide, ↓reduceIte, ↓reduceDIte,
        Nat.sub_self]
      have htr := htrit ⟨49, by decide⟩
      simp only [sigChainTrit, show ¬ (49 < 49) by decide, show (49 : Nat) < 55 by decide,
        ↓reduceDIte, Nat.sub_self, ↓reduceIte] at htr
      exact node129_eq_of_parts rfl (chainSlotNode_extract_lo63 _ _ _) htr
    · funext j
      dsimp only
      rw [show 864 + 16 + 16 * j.val = 16 * (55 + j.val) by omega,
        node129OfBytes_eq (k := ⟨55 + j.val, by omega⟩),
        nodeOfBytes_encodeSig s ⟨55 + j.val, by omega⟩]
      unfold sigNode
      simp only [show ¬ (55 + j.val = 0) by omega, show ¬ (55 + j.val < 5) by omega,
        show ¬ (55 + j.val < 54) by omega, show 55 + j.val < 60 by omega, ↓reduceIte, ↓reduceDIte,
        show 55 + j.val - 54 = j.val + 1 by omega, show ¬ (j.val + 1 = 0) by omega,
        show (⟨j.val + 1 - 1, by omega⟩ : Fin 5) = j from Fin.ext rfl]
      have htr := htrit ⟨50 + j.val, by omega⟩
      simp only [sigChainTrit, show ¬ (50 + j.val < 49) by omega,
        show 50 + j.val < 55 by omega, ↓reduceDIte,
        show 50 + j.val - 49 = j.val + 1 by omega, show ¬ (j.val + 1 = 0) by omega,
        show (⟨j.val + 1 - 1, by omega⟩ : Fin 5) = j from Fin.ext rfl] at htr
      exact node129_eq_of_parts rfl (chainSlotNode_extract_lo63 _ _ _) htr
  · funext l
    fin_cases l
    · refine htLayerSig_eq ?_ ?_ ?_
      · funext c; dsimp only
        have hc : c.val < 21 := c.isLt
        rw [show htSigOff ⟨0, by decide⟩ + 16 * c.val = 16 * (60 + c.val) by
          simp [htSigOff]; omega,
          node129OfBytes_eq (k := ⟨60 + c.val, by omega⟩),
          nodeOfBytes_encodeSig s ⟨60 + c.val, by omega⟩]
        unfold sigNode
        simp only [show ¬ (60 + c.val = 0) by omega, show ¬ (60 + c.val < 5) by omega,
          show ¬ (60 + c.val < 54) by omega, show ¬ (60 + c.val < 60) by omega,
          show 60 + c.val < 90 by omega, Nat.add_sub_cancel_left, hc, ↓reduceIte, ↓reduceDIte]
        have htr := htrit ⟨55 + c.val, by omega⟩
        simp only [sigChainTrit, show ¬ (55 + c.val < 49) by omega,
          show ¬ (55 + c.val < 55) by omega, show 55 + c.val < 76 by omega,
          ↓reduceDIte, Nat.add_sub_cancel_left] at htr
        exact node129_eq_of_parts rfl (chainSlotNode_extract_lo63 _ _ _) htr
      · funext k; dsimp only
        have hk : k.val < 9 := k.isLt
        have h := nodeOfBytes_encodeSig s ⟨81 + k.val, by omega⟩
        rw [show 16 * (81 + k.val) = htSigOff ⟨0, by decide⟩ + 16 * htL ⟨0, by decide⟩ + 16 * k.val by
          simp [htSigOff, htL, htLLo, htLHi]; omega] at h
        rw [h]; unfold sigNode
        simp only [show ¬ (81 + k.val = 0) by omega, show ¬ (81 + k.val < 5) by omega,
          show ¬ (81 + k.val < 54) by omega, show ¬ (81 + k.val < 60) by omega,
          show 81 + k.val < 90 by omega, show ¬ (81 + k.val - 60 < 21) by omega, ↓reduceIte, ↓reduceDIte]
        rw [show (⟨81 + k.val - 60 - 21, by simp [htH]; omega⟩ : Fin (htH ⟨0, by decide⟩)) = k from Fin.ext (by dsimp; omega)]
      · dsimp only
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append]
        simp only [htCtrStoredBits, htCtrBits, htGrpShift] at hi
        by_cases h10 : i < 10
        · simp only [h10, ↓reduceIte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
            decide_true, Bool.true_and, Nat.zero_add]
        · simp only [h10, ↓reduceIte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
            show i - 10 < 9 by omega, show 10 + (i - 10) = i by omega, decide_true, Bool.true_and]
    · refine htLayerSig_eq ?_ ?_ rfl
      · funext c; dsimp only
        have hc : c.val < 22 := c.isLt
        rw [show htSigOff ⟨1, by decide⟩ + 16 * c.val = 16 * (90 + c.val) by
          simp [htSigOff]; omega,
          node129OfBytes_eq (k := ⟨90 + c.val, by omega⟩),
          nodeOfBytes_encodeSig s ⟨90 + c.val, by omega⟩]
        unfold sigNode
        simp only [show ¬ (90 + c.val = 0) by omega, show ¬ (90 + c.val < 5) by omega,
          show ¬ (90 + c.val < 54) by omega, show ¬ (90 + c.val < 60) by omega,
          show ¬ (90 + c.val < 90) by omega, show 90 + c.val < 122 by omega,
          Nat.add_sub_cancel_left, hc, ↓reduceIte, ↓reduceDIte]
        have htr := htrit ⟨76 + c.val, by omega⟩
        simp only [sigChainTrit, show ¬ (76 + c.val < 49) by omega,
          show ¬ (76 + c.val < 55) by omega, show ¬ (76 + c.val < 76) by omega,
          show 76 + c.val < 98 by omega, ↓reduceDIte, Nat.add_sub_cancel_left] at htr
        exact node129_eq_of_parts rfl (chainSlotNode_extract_lo63 _ _ _) htr
      · funext k; dsimp only
        have hk : k.val < 10 := k.isLt
        have h := nodeOfBytes_encodeSig s ⟨112 + k.val, by omega⟩
        rw [show 16 * (112 + k.val) = htSigOff ⟨1, by decide⟩ + 16 * htL ⟨1, by decide⟩ + 16 * k.val by
          simp [htSigOff, htL, htLLo, htLHi]; omega] at h
        rw [h]; unfold sigNode
        simp only [show ¬ (112 + k.val = 0) by omega, show ¬ (112 + k.val < 5) by omega,
          show ¬ (112 + k.val < 54) by omega, show ¬ (112 + k.val < 60) by omega,
          show ¬ (112 + k.val < 90) by omega, show 112 + k.val < 122 by omega,
          show ¬ (112 + k.val - 90 < 22) by omega, ↓reduceIte, ↓reduceDIte]
        rw [show (⟨112 + k.val - 90 - 22, by simp [htH]; omega⟩ : Fin (htH ⟨1, by decide⟩)) = k from Fin.ext (by dsimp; omega)]
    · refine htLayerSig_eq ?_ ?_ rfl
      · funext c; dsimp only
        have hc : c.val < 20 := c.isLt
        rw [show htSigOff ⟨2, by decide⟩ + 16 * c.val = 16 * (122 + c.val) by
          simp [htSigOff]; omega,
          node129OfBytes_eq (k := ⟨122 + c.val, by omega⟩),
          nodeOfBytes_encodeSig s ⟨122 + c.val, by omega⟩]
        unfold sigNode
        simp only [show ¬ (122 + c.val = 0) by omega, show ¬ (122 + c.val < 5) by omega,
          show ¬ (122 + c.val < 54) by omega, show ¬ (122 + c.val < 60) by omega,
          show ¬ (122 + c.val < 90) by omega, show ¬ (122 + c.val < 122) by omega,
          show 122 + c.val < 151 by omega, Nat.add_sub_cancel_left, hc, ↓reduceIte, ↓reduceDIte]
        have htr := htrit ⟨98 + c.val, by omega⟩
        simp only [sigChainTrit, show ¬ (98 + c.val < 49) by omega,
          show ¬ (98 + c.val < 55) by omega, show ¬ (98 + c.val < 76) by omega,
          show ¬ (98 + c.val < 98) by omega, show 98 + c.val < 118 by omega,
          ↓reduceDIte, Nat.add_sub_cancel_left] at htr
        exact node129_eq_of_parts rfl (chainSlotNode_extract_lo63 _ _ _) htr
      · funext k; dsimp only
        have hk : k.val < 9 := k.isLt
        have h := nodeOfBytes_encodeSig s ⟨142 + k.val, by omega⟩
        rw [show 16 * (142 + k.val) = htSigOff ⟨2, by decide⟩ + 16 * htL ⟨2, by decide⟩ + 16 * k.val by
          simp [htSigOff, htL, htLLo, htLHi]; omega] at h
        rw [h]; unfold sigNode
        simp only [show ¬ (142 + k.val = 0) by omega, show ¬ (142 + k.val < 5) by omega,
          show ¬ (142 + k.val < 54) by omega, show ¬ (142 + k.val < 60) by omega,
          show ¬ (142 + k.val < 90) by omega, show ¬ (142 + k.val < 122) by omega,
          show 142 + k.val < 151 by omega, show ¬ (142 + k.val - 122 < 20) by omega, ↓reduceIte, ↓reduceDIte]
        rw [show (⟨142 + k.val - 122 - 20, by simp [htH]; omega⟩ : Fin (htH ⟨2, by decide⟩)) = k from Fin.ext (by dsimp; omega)]
    · refine htLayerSig_eq ?_ ?_ ?_
      · funext c; dsimp only
        have hc : c.val < 22 := c.isLt
        rw [show htSigOff ⟨3, by decide⟩ + 16 * c.val = 16 * (151 + c.val) by
          simp [htSigOff]; omega,
          node129OfBytes_eq (k := ⟨151 + c.val, by omega⟩),
          nodeOfBytes_encodeSig s ⟨151 + c.val, by omega⟩]
        unfold sigNode
        simp only [show ¬ (151 + c.val = 0) by omega, show ¬ (151 + c.val < 5) by omega,
          show ¬ (151 + c.val < 54) by omega, show ¬ (151 + c.val < 60) by omega,
          show ¬ (151 + c.val < 90) by omega, show ¬ (151 + c.val < 122) by omega,
          show ¬ (151 + c.val < 151) by omega, Nat.add_sub_cancel_left, hc, ↓reduceIte, ↓reduceDIte]
        have htr := htrit ⟨118 + c.val, by omega⟩
        simp only [sigChainTrit, show ¬ (118 + c.val < 49) by omega,
          show ¬ (118 + c.val < 55) by omega, show ¬ (118 + c.val < 76) by omega,
          show ¬ (118 + c.val < 98) by omega, show ¬ (118 + c.val < 118) by omega,
          ↓reduceDIte, Nat.add_sub_cancel_left] at htr
        exact node129_eq_of_parts rfl (chainSlotNode_extract_lo63 _ _ _) htr
      · funext k; dsimp only
        have hk : k.val < 9 := k.isLt
        have h := nodeOfBytes_encodeSig s ⟨173 + k.val, by omega⟩
        rw [show 16 * (173 + k.val) = htSigOff ⟨3, by decide⟩ + 16 * htL ⟨3, by decide⟩ + 16 * k.val by
          simp [htSigOff, htL, htLLo, htLHi]; omega] at h
        rw [h]; unfold sigNode
        simp only [show ¬ (173 + k.val = 0) by omega, show ¬ (173 + k.val < 5) by omega,
          show ¬ (173 + k.val < 54) by omega, show ¬ (173 + k.val < 60) by omega,
          show ¬ (173 + k.val < 90) by omega, show ¬ (173 + k.val < 122) by omega,
          show ¬ (173 + k.val < 151) by omega, show ¬ (173 + k.val - 151 < 22) by omega, ↓reduceIte, ↓reduceDIte]
        rw [show (⟨173 + k.val - 151 - 22, by simp [htH]; omega⟩ : Fin (htH ⟨3, by decide⟩)) = k from Fin.ext (by dsimp; omega)]
      · dsimp only
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append]
        simp only [htCtrStoredBits, htCtrBits, htGrpShift] at hi
        by_cases h15 : i < 15
        · simp only [h15, ↓reduceIte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
            decide_true, Bool.true_and, Nat.zero_add]
        · simp only [h15, ↓reduceIte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
            show i - 15 < 4 by omega, show 15 + (i - 15) = i by omega, decide_true, Bool.true_and]
  · rw [hv, decide_eq_true_eq]
    exact ⟨htw0_lt, htw1_lt, htw2_lt, htw3_lt⟩

theorem encodeSig_inj_of_valid {s₁ s₂ : Sig} (h₁ : s₁.validTrits = true) (h₂ : s₂.validTrits = true)
    (heq : encodeSig s₁ = encodeSig s₂) : s₁ = s₂ := by
  have := congrArg decodeSig heq
  rwa [decodeSig_encodeSig s₁ h₁, decodeSig_encodeSig s₂ h₂] at this

private theorem sigChainTrit_decodeSig (b : Bytes 2935) (j : Fin 140) :
    sigChainTrit (decodeSig b) j =
      if j.val < 40 then ⟨((decodeTw0 b).toNat / 3 ^ j.val) % 3, Nat.mod_lt _ (by decide)⟩
      else if j.val < 80 then ⟨((decodeTw1 b).toNat / 3 ^ (j.val - 40)) % 3, Nat.mod_lt _ (by decide)⟩
      else if j.val < 120 then ⟨((decodeTw2 b).toNat / 3 ^ (j.val - 80)) % 3, Nat.mod_lt _ (by decide)⟩
      else ⟨((decodeTw3 b).toNat / 3 ^ (j.val - 120)) % 3, Nat.mod_lt _ (by decide)⟩ := by
  unfold sigChainTrit decodeSig node129OfBytes
  dsimp only
  by_cases h49 : j.val < 49
  · rw [dif_pos h49]
    by_cases h0 : j.val % 7 = 0
    · rw [if_pos h0]
      have hmul : 7 * (j.val / 7) = j.val := by omega
      rw [hmul]
    · rw [if_neg h0]
      have hmul : 7 * (j.val / 7) + 1 + (j.val % 7 - 1) = j.val := by omega
      rw [hmul]
  · rw [dif_neg h49]
    by_cases h55 : j.val < 55
    · rw [dif_pos h55]
      by_cases h0 : j.val - 49 = 0
      · rw [if_pos h0, show j.val = 49 by omega]
      · rw [if_neg h0, show 50 + (j.val - 49 - 1) = j.val by omega]
    · rw [dif_neg h55]
      by_cases h76 : j.val < 76
      · rw [dif_pos h76, show 55 + (j.val - 55) = j.val by omega]
      · rw [dif_neg h76]
        by_cases h98 : j.val < 98
        · rw [dif_pos h98, show 76 + (j.val - 76) = j.val by omega]
        · rw [dif_neg h98]
          by_cases h118 : j.val < 118
          · rw [dif_pos h118, show 98 + (j.val - 98) = j.val by omega]
          · rw [dif_neg h118, show 118 + (j.val - 118) = j.val by omega]

private theorem chainNodeIdx_val (j : Fin 140) :
    (chainNodeIdx j).val =
      if j.val < 76 then 5 + j.val
      else if j.val < 98 then 14 + j.val
      else if j.val < 118 then 24 + j.val
      else 33 + j.val := by
  unfold chainNodeIdx
  by_cases h1 : j.val < 76
  · simp [h1]
  · by_cases h2 : j.val < 98
    · simp [h1, h2]
    · by_cases h3 : j.val < 118
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]

section
attribute [local irreducible] decodeTw0 decodeTw1 decodeTw2 decodeTw3

private theorem sigNode_decodeSig (b : Bytes 2935)
    (hcarrier : ∀ j : Fin 140,
      carrierBit (decodeSig b) j = b.extractLsb' (128 * (chainNodeIdx j).val + 127) 1)
    (m : Fin 182) :
    sigNode (decodeSig b) m = nodeOfBytes b (16 * m.val) := by
  have hslot (j : Fin 140) (k : Nat) (hk : k = (chainNodeIdx j).val) (tr : Fin 3) :
      chainSlotNode (decodeSig b) j (node129OfBytes b (16 * k) tr) =
        nodeOfBytes b (16 * k) := by
    rw [chainSlotNode, hcarrier j, hk]
    unfold node129OfBytes nodeOfBytes
    refine Prod.ext rfl ?_
    apply BitVec.eq_of_getLsbD_eq; intro x hx
    rw [BitVec.getLsbD_cast, BitVec.getLsbD_append]
    by_cases hx63 : x < 63
    · rw [if_pos hx63, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
      simp [hx63, hx]
    · rw [if_neg hx63, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
      have hx63' : x = 63 := by omega
      subst hx63'
      simp [show 128 * (chainNodeIdx j).val + 127 = 8 * (16 * (chainNodeIdx j).val + 8) + 63 by omega]
  unfold sigNode decodeSig
  dsimp only
  by_cases c0 : m.val = 0
  · simp only [c0, ↓reduceIte, Nat.mul_zero]
  · by_cases c1 : m.val < 5
    · simp only [c0, c1, ↓reduceIte, ↓reduceDIte]
      congr 1; omega
    · by_cases c2 : m.val < 54
      · simp only [c0, c1, c2, ↓reduceIte, ↓reduceDIte]
        have hj : (chainNodeIdx ⟨m.val - 5, by omega⟩).val = m.val := by
          rw [chainNodeIdx_val, if_pos (by dsimp only; omega)]; dsimp only; omega
        by_cases cs : (m.val - 5) % 7 = 0
        · simp only [cs, ↓reduceIte]
          have ho : 80 + 112 * ((m.val - 5) / 7) = 16 * m.val := by omega
          rw [ho]; exact hslot ⟨m.val - 5, by omega⟩ m.val hj.symm _
        · simp only [cs, ↓reduceIte]
          have ho : 80 + 112 * ((m.val - 5) / 7) + 16 + 16 * ((m.val - 5) % 7 - 1) = 16 * m.val := by omega
          rw [ho]; exact hslot ⟨m.val - 5, by omega⟩ m.val hj.symm _
      · by_cases c2b : m.val < 60
        · simp only [c0, c1, c2, c2b, ↓reduceIte, ↓reduceDIte]
          have hj : (chainNodeIdx ⟨m.val - 5, by omega⟩).val = m.val := by
            rw [chainNodeIdx_val, if_pos (by dsimp only; omega)]; dsimp only; omega
          by_cases cs : m.val - 54 = 0
          · simp only [cs, ↓reduceIte]
            have ho : (864 : Nat) = 16 * m.val := by omega
            rw [ho]; exact hslot ⟨m.val - 5, by omega⟩ m.val hj.symm _
          · simp only [cs, ↓reduceIte]
            have ho : 864 + 16 + 16 * (m.val - 54 - 1) = 16 * m.val := by omega
            rw [ho]; exact hslot ⟨m.val - 5, by omega⟩ m.val hj.symm _
        · by_cases c3 : m.val < 90
          · simp only [c0, c1, c2, c2b, c3, ↓reduceIte, ↓reduceDIte]
            by_cases cw : m.val - 60 < 21
            · simp only [cw, ↓reduceDIte]
              have hj : (chainNodeIdx ⟨m.val - 5, by omega⟩).val = m.val := by
                rw [chainNodeIdx_val, if_pos (by dsimp only; omega)]; dsimp only; omega
              have ho : htSigOff ⟨0, by decide⟩ + 16 * (m.val - 60) = 16 * m.val := by
                simp only [htSigOff]; omega
              rw [ho]; exact hslot ⟨m.val - 5, by omega⟩ m.val hj.symm _
            · simp only [cw, ↓reduceDIte]
              have h_off : htSigOff ⟨0, by decide⟩ = 960 := by decide
              have h_L : htL ⟨0, by decide⟩ = 21 := by decide
              rw [h_off, h_L, show 960 + 16 * 21 + 16 * (m.val - 60 - 21) = 16 * m.val by omega]
          · by_cases c4 : m.val < 122
            · simp only [c0, c1, c2, c2b, c3, c4, ↓reduceIte, ↓reduceDIte]
              by_cases cw : m.val - 90 < 22
              · simp only [cw, ↓reduceDIte]
                have hj : (chainNodeIdx ⟨m.val - 14, by omega⟩).val = m.val := by
                  rw [chainNodeIdx_val, if_neg (by dsimp only; omega), if_pos (by dsimp only; omega)]
                  dsimp only; omega
                have ho : htSigOff ⟨1, by decide⟩ + 16 * (m.val - 90) = 16 * m.val := by
                  simp only [htSigOff]; omega
                rw [ho]; exact hslot ⟨m.val - 14, by omega⟩ m.val hj.symm _
              · simp only [cw, ↓reduceDIte]
                have h_off : htSigOff ⟨1, by decide⟩ = 1440 := by decide
                have h_L : htL ⟨1, by decide⟩ = 22 := by decide
                rw [h_off, h_L, show 1440 + 16 * 22 + 16 * (m.val - 90 - 22) = 16 * m.val by omega]
            · by_cases c5 : m.val < 151
              · simp only [c0, c1, c2, c2b, c3, c4, c5, ↓reduceIte, ↓reduceDIte]
                by_cases cw : m.val - 122 < 20
                · simp only [cw, ↓reduceDIte]
                  have hj : (chainNodeIdx ⟨m.val - 24, by omega⟩).val = m.val := by
                    rw [chainNodeIdx_val, if_neg (by dsimp only; omega), if_neg (by dsimp only; omega),
                      if_pos (by dsimp only; omega)]
                    dsimp only; omega
                  have ho : htSigOff ⟨2, by decide⟩ + 16 * (m.val - 122) = 16 * m.val := by
                    simp only [htSigOff]; omega
                  rw [ho]; exact hslot ⟨m.val - 24, by omega⟩ m.val hj.symm _
                · simp only [cw, ↓reduceDIte]
                  have h_off : htSigOff ⟨2, by decide⟩ = 1952 := by decide
                  have h_L : htL ⟨2, by decide⟩ = 20 := by decide
                  rw [h_off, h_L, show 1952 + 16 * 20 + 16 * (m.val - 122 - 20) = 16 * m.val by omega]
              · simp only [c0, c1, c2, c2b, c3, c4, c5, ↓reduceIte, ↓reduceDIte]
                by_cases cw : m.val - 151 < 22
                · simp only [cw, ↓reduceDIte]
                  have hj : (chainNodeIdx ⟨m.val - 33, by omega⟩).val = m.val := by
                    rw [chainNodeIdx_val, if_neg (by dsimp only; omega), if_neg (by dsimp only; omega),
                      if_neg (by dsimp only; omega)]
                    dsimp only; omega
                  have ho : htSigOff ⟨3, by decide⟩ + 16 * (m.val - 151) = 16 * m.val := by
                    simp only [htSigOff]; omega
                  rw [ho]; exact hslot ⟨m.val - 33, by omega⟩ m.val hj.symm _
                · simp only [cw, ↓reduceDIte]
                  have h_off : htSigOff ⟨3, by decide⟩ = 2416 := by decide
                  have h_L : htL ⟨3, by decide⟩ = 22 := by decide
                  rw [h_off, h_L, show 2416 + 16 * 22 + 16 * (m.val - 151 - 22) = 16 * m.val by omega]

end

theorem encodeSig_decodeSig (b : Bytes 2935) (hv : (decodeSig b).validTrits = true) :
    encodeSig (decodeSig b) = b := by
  have hval := hv
  unfold decodeSig at hval
  dsimp only at hval
  rw [decide_eq_true_eq] at hval
  rcases hval with ⟨hlt0, hlt1, hlt2, hlt3⟩
  have htw0_eq : sigTw0 (decodeSig b) = decodeTw0 b := by
    apply BitVec.eq_of_toNat_eq
    unfold sigTw0
    have hfn : (fun i : Fin 40 => sigChainTrit (decodeSig b) ⟨i.val, by omega⟩) =
        (fun i : Fin 40 => ⟨((decodeTw0 b).toNat / 3 ^ i.val) % 3, Nat.mod_lt _ (by decide)⟩) := by
      funext i; rw [sigChainTrit_decodeSig b ⟨i.val, by omega⟩]; simp [i.isLt]
    rw [hfn, packTritsNat_unpackTrit 40 (decodeTw0 b).toNat hlt0, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (decodeTw0 b).isLt]
  have htw1_eq : sigTw1 (decodeSig b) = decodeTw1 b := by
    apply BitVec.eq_of_toNat_eq
    unfold sigTw1
    have hfn : (fun i : Fin 40 => sigChainTrit (decodeSig b) ⟨40 + i.val, by omega⟩) =
        (fun i : Fin 40 => ⟨((decodeTw1 b).toNat / 3 ^ i.val) % 3, Nat.mod_lt _ (by decide)⟩) := by
      funext i
      rw [sigChainTrit_decodeSig b ⟨40 + i.val, by omega⟩]
      simp [show ¬ (40 + i.val < 40) by omega, show 40 + i.val < 80 by omega]
    rw [hfn, packTritsNat_unpackTrit 40 (decodeTw1 b).toNat hlt1, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (decodeTw1 b).isLt]
  have htw2_eq : sigTw2 (decodeSig b) = decodeTw2 b := by
    apply BitVec.eq_of_toNat_eq
    unfold sigTw2
    have hfn : (fun i : Fin 40 => sigChainTrit (decodeSig b) ⟨80 + i.val, by omega⟩) =
        (fun i : Fin 40 => ⟨((decodeTw2 b).toNat / 3 ^ i.val) % 3, Nat.mod_lt _ (by decide)⟩) := by
      funext i
      rw [sigChainTrit_decodeSig b ⟨80 + i.val, by omega⟩]
      simp [show ¬ (80 + i.val < 40) by omega, show ¬ (80 + i.val < 80) by omega,
        show 80 + i.val < 120 by omega]
    rw [hfn, packTritsNat_unpackTrit 40 (decodeTw2 b).toNat hlt2, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (decodeTw2 b).isLt]
  have htw3_eq : sigTw3 (decodeSig b) = decodeTw3 b := by
    apply BitVec.eq_of_toNat_eq
    unfold sigTw3
    have hfn : (fun i : Fin 20 => sigChainTrit (decodeSig b) ⟨120 + i.val, by omega⟩) =
        (fun i : Fin 20 => ⟨((decodeTw3 b).toNat / 3 ^ i.val) % 3, Nat.mod_lt _ (by decide)⟩) := by
      funext i
      rw [sigChainTrit_decodeSig b ⟨120 + i.val, by omega⟩]
      simp [show ¬ (120 + i.val < 40) by omega, show ¬ (120 + i.val < 80) by omega,
        show ¬ (120 + i.val < 120) by omega]
    rw [hfn, packTritsNat_unpackTrit 20 (decodeTw3 b).toNat hlt3, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (decodeTw3 b).isLt]
  have hcarrier (j : Fin 140) :
      carrierBit (decodeSig b) j = b.extractLsb' (128 * (chainNodeIdx j).val + 127) 1 := by
    unfold carrierBit
    by_cases h64 : j.val < 64
    · rw [if_pos h64, htw0_eq, decodeTw0]
      exact extractBit_packBits (fun i : Fin 64 =>
        b.extractLsb' (128 * (chainNodeIdx ⟨i.val, by omega⟩).val + 127) 1) ⟨j.val, h64⟩
    · by_cases h128 : j.val < 128
      · rw [if_neg h64, if_pos h128, htw1_eq, decodeTw1]
        have h := extractBit_packBits (fun i : Fin 64 =>
          b.extractLsb' (128 * (chainNodeIdx ⟨64 + i.val, by omega⟩).val + 127) 1) ⟨j.val - 64, by omega⟩
        dsimp only at h
        rwa [show (⟨64 + (j.val - 64), by omega⟩ : Fin 140) = j from Fin.ext (by dsimp; omega)] at h
      · rw [if_neg h64, if_neg h128, htw2_eq]
        have h1 : ((decodeTw2 b).extractLsb' (j.val - 128) 1) = (decodeTw2Lo b).extractLsb' (j.val - 128) 1 := by
          apply BitVec.eq_of_getLsbD_eq; intro x hx
          have hx0 : x = 0 := by omega
          subst hx0
          simp only [decodeTw2, BitVec.getLsbD_extractLsb', Nat.zero_lt_one, decide_true, Bool.true_and,
            Nat.add_zero, BitVec.getLsbD_cast, BitVec.getLsbD_append, show j.val - 128 < 12 by omega, ite_true]
        rw [h1, decodeTw2Lo]
        have h := extractBit_packBits (fun i : Fin 12 =>
          b.extractLsb' (128 * (chainNodeIdx ⟨128 + i.val, by omega⟩).val + 127) 1) ⟨j.val - 128, by omega⟩
        dsimp only at h
        rwa [show (⟨128 + (j.val - 128), by omega⟩ : Fin 140) = j from Fin.ext (by dsimp; omega)] at h
  have hsigNode (m : Fin 182) : sigNode (decodeSig b) m = nodeOfBytes b (16 * m.val) :=
    sigNode_decodeSig b hcarrier m
  have ht0_eq : sigTailWord (decodeSig b) ⟨0, by decide⟩ = b.extractLsb' (8 * 2912) 64 := by
    unfold sigTailWord
    rw [htw3_eq, decodeTw3]
    unfold decodeSig
    dsimp only
    apply BitVec.eq_of_getLsbD_eq; intro x hx
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append]
    by_cases h54 : x < 54
    · by_cases h32 : x < 32
      · simp only [h54, h32, ite_true, BitVec.getLsbD_extractLsb', hx, decide_true, Bool.true_and,
          Nat.zero_add]
      · simp only [h54, h32, ite_true, ite_false, BitVec.getLsbD_cast, BitVec.getLsbD_extractLsb',
          hx, show x - 32 < 22 by omega, decide_true, Bool.true_and, show 32 + (x - 32) = x by omega]
    · simp only [h54, ite_true, ite_false, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
        BitVec.getLsbD_append, show x - 54 < 10 by omega,
        decide_true, Bool.true_and, Nat.zero_add, show 54 + (x - 54) = x by omega, hx]
  have ht1_eq : sigTailWord (decodeSig b) ⟨1, by decide⟩ = b.extractLsb' (8 * 2920) 64 := by
    unfold sigTailWord decodeSig
    dsimp only
    apply BitVec.eq_of_getLsbD_eq; intro x hx
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append]
    by_cases h49 : x < 49
    · by_cases h29 : x < 29
      · by_cases h9 : x < 9
        · simp only [h49, h29, h9, ite_true, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
            BitVec.getLsbD_append, show ¬ (10 + x < 10) by omega,
            ite_false, Nat.add_sub_cancel_left, decide_true, Bool.true_and, Nat.zero_add, hx]
        · simp only [h49, h29, h9, ite_true, ite_false, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
            show x - 9 < 20 by omega, decide_true, Bool.true_and, show 9 + (x - 9) = x by omega, hx]
      · simp only [h49, h29, ite_true, ite_false, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
          show x - 29 < 20 by omega, decide_true, Bool.true_and, show 29 + (x - 29) = x by omega, hx]
    · simp only [h49, ite_true, ite_false, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
        BitVec.getLsbD_append, show x - 49 < 15 by omega,
        decide_true, Bool.true_and, Nat.zero_add, show 49 + (x - 49) = x by omega, hx]
  have ht2_eq : (sigTailWord (decodeSig b) ⟨2, by decide⟩).extractLsb' 0 56 = b.extractLsb' (8 * 2928) 56 := by
    unfold sigTailWord
    rw [htw2_eq, decodeTw2]
    unfold decodeSig
    dsimp only
    apply BitVec.eq_of_getLsbD_eq; intro x hx
    simp only [BitVec.getLsbD_extractLsb', hx, decide_true, Bool.true_and, Nat.zero_add,
      BitVec.getLsbD_cast, BitVec.getLsbD_append, ite_true]
    by_cases h4 : x < 4
    · simp only [h4, ite_true, show ¬ (15 + x < 15) by omega,
        ite_false, Nat.add_sub_cancel_left, decide_true, Bool.true_and, hx]
    · simp only [h4, ite_false, show x - 4 < 52 by omega,
        show ¬ (12 + (x - 4) < 12) by omega, Nat.add_sub_cancel_left,
        decide_true, Bool.true_and, show 4 + (x - 4) = x by omega, hx]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [encodeSig, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
  have hk : i / 64 < 367 := by omega
  have hmod : i % 64 < 64 := Nat.mod_lt _ (by decide)
  have hunpack := Requests.unpackWord_packWords (sigWord (decodeSig b)) ⟨i / 64, hk⟩
  have hword : (Requests.packWords 367 (sigWord (decodeSig b))).getLsbD i =
      (sigWord (decodeSig b) ⟨i / 64, hk⟩).getLsbD (i % 64) := by
    have h1 := congrArg (fun w : BitVec 64 => w.getLsbD (i % 64)) hunpack
    rw [Requests.unpackWord, BitVec.getLsbD_extractLsb'] at h1
    dsimp only at h1
    rw [decide_eq_true hmod, Bool.true_and, show 64 * (i / 64) + i % 64 = i by omega] at h1
    exact h1
  rw [hword]
  unfold sigWord
  by_cases h364 : i / 64 < 364
  · rw [dif_pos h364, hsigNode ⟨i / 64 / 2, by omega⟩]
    unfold nodeOfBytes
    by_cases hodd : (i / 64) % 2 = 1
    · rw [if_pos hodd, BitVec.getLsbD_extractLsb']
      simp only [hmod, decide_true, Bool.true_and]
      rw [show 8 * (16 * (i / 64 / 2) + 8) + i % 64 = i by omega]
    · rw [if_neg hodd, BitVec.getLsbD_extractLsb']
      simp only [hmod, decide_true, Bool.true_and]
      rw [show 8 * (16 * (i / 64 / 2)) + i % 64 = i by omega]
  · rw [dif_neg h364]
    have hcases : i / 64 = 364 ∨ i / 64 = 365 ∨ i / 64 = 366 := by omega
    rcases hcases with hc | hc | hc
    · have hs : (⟨i / 64 - 364, by omega⟩ : Fin 3) = ⟨0, by decide⟩ := Fin.ext (by dsimp; omega)
      rw [hs, ht0_eq, BitVec.getLsbD_extractLsb']
      simp only [hmod, decide_true, Bool.true_and]
      rw [show 8 * 2912 + i % 64 = i by omega]
    · have hs : (⟨i / 64 - 364, by omega⟩ : Fin 3) = ⟨1, by decide⟩ := Fin.ext (by dsimp; omega)
      rw [hs, ht1_eq, BitVec.getLsbD_extractLsb']
      simp only [hmod, decide_true, Bool.true_and]
      rw [show 8 * 2920 + i % 64 = i by omega]
    · have hs : (⟨i / 64 - 364, by omega⟩ : Fin 3) = ⟨2, by decide⟩ := Fin.ext (by dsimp; omega)
      have hlt56 : i % 64 < 56 := by omega
      have hget := congrArg (fun w : BitVec 56 => w.getLsbD (i % 64)) ht2_eq
      simp only [BitVec.getLsbD_extractLsb', hlt56, decide_true, Bool.true_and, Nat.zero_add] at hget
      rw [hs, hget]
      rw [show 8 * 2928 + i % 64 = i by omega]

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
    else (0#64, 0#63, ⟨0, by decide⟩)
termination_by d => bgsDepth ri - d

/-- 129-bit owner roots of round `ri` (`ri = 7` down to `0`). -/
def bgsRoundRootF (h : Hash) (skSeed : Node) (treeIdx : BitVec 64) : (ri : Nat) → (ow : Nat) → Node129
  | ri, ow =>
    let nextRoots : Nat → Node129 :=
      if _hlt : ri < 7 then fun lf => bgsRoundRootF h skSeed treeIdx (ri + 1) lf
      else fun _ => (0#64, 0#63, ⟨0, by decide⟩)
    bgsOwnerNodeF h skSeed treeIdx ri ow nextRoots 0 0
termination_by ri => 7 - ri

def bgsNextRootsF (h : Hash) (skSeed : Node) (treeIdx : BitVec 64) (ri : Nat) : Nat → Node129 :=
  if ri < 7 then fun lf => bgsRoundRootF h skSeed treeIdx (ri + 1) lf
  else fun _ => (0#64, 0#63, ⟨0, by decide⟩)

theorem bgsRoundRootF_eq (h : Hash) (skSeed : Node) (treeIdx : BitVec 64) (ri ow : Nat) :
    bgsRoundRootF h skSeed treeIdx ri ow =
      bgsOwnerNodeF h skSeed treeIdx ri ow (bgsNextRootsF h skSeed treeIdx ri) 0 0 := by
  unfold bgsNextRootsF
  rw [bgsRoundRootF]
  simp only [dite_eq_ite]

/-- BGS top 4-level binary Merkle tree over the 16 round-0 owner roots (`lvl = 4` leaves = `node129RootTo128`, `lvl = 0` root). -/
def bgsTopNodeF (h : Hash) (skSeed : Node) (treeIdx : BitVec 64) : (lvl : Nat) → (idx : Nat) → Node
  | 4, ow => node129RootTo128 (bgsRoundRootF h skSeed treeIdx 0 ow)
  | lvl, p =>
    if lvl < 4 then
      let l := bgsTopNodeF h skSeed treeIdx (lvl + 1) (2 * p)
      let r := bgsTopNodeF h skSeed treeIdx (lvl + 1) (2 * p + 1)
      loNode (h (reqBgsTopMerge lvl p treeIdx l r))
    else (0#64, 0#64)
termination_by lvl => 4 - lvl

def bgsRootF (h : Hash) (skSeed : Node) (treeIdx : BitVec 64) : Node :=
  bgsTopNodeF h skSeed treeIdx 0 0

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
  | 0 => (0#64, 0#63, ⟨0, by decide⟩)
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

def bgsVerifyF (h : Hash) (dec : HMsgDecoded) (uPath : Fin 4 → Node)
    (bgs6 : Fin 7 → BgsRound6Sig) (bgs7 : BgsRound5Sig) : Node :=
  let r0Root := node129RootTo128 (bgsVerifyRoundsF h dec bgs6 bgs7 8)
  bgsVerifyTopClimbF h (BitVec.ofNat 64 dec.treeIdx.val) dec.uIdx.val uPath r0Root 4

/-! ### Pure Functional 4-Layer WOTS+C + Partial-Tree XMSS Hypertree (`N = [512, 1024, 512, 384]`) -/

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
  loNode (h (reqWotsCompress (htL layer) (htL_le_22 layer) layer.val lf htTree ends))

/-- Active node count at height `ht` of an `N`-leaf left-balanced bottom-up Merkle tree.
    For `N = 384`: `384, 192, 96, 48, 24, 12, 6, 3, 2, 1`. -/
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

def xmssRootF (h : Hash) (skSeed : Node) (layer : Fin 4) (htTree : BitVec 64) : Node :=
  xmssNodeF h skSeed layer htTree (htH layer) 0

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

/-- Split `treeIdx ∈ [0, 384 * 2^28)` into `(leaf_i, htTree_i)` for layer `i ∈ Fin 4`. -/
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
  have hlt : treeIdx.val < 384 * 2 ^ 28 := treeIdx.isLt
  fin_cases l
  · exact Nat.mod_lt _ (by decide)
  · exact Nat.mod_lt _ (by decide)
  · exact Nat.mod_lt _ (by decide)
  · unfold htLeafIdx layerShift htH htN
    have hdiv : treeIdx.val / 2 ^ 28 < 384 := by omega
    rw [Nat.mod_eq_of_lt (by omega : treeIdx.val / 2 ^ 28 < 2 ^ 9)]
    exact hdiv

/-! ### Bounded Grinding Loops & Top-Level `v3KeygenF`, `v3SignStructF`, `v3VerifyStructF` -/

def findCtrAux (pred : Nat → Bool) : (fuel ctr : Nat) → Option Nat
  | 0, _ => none
  | fuel + 1, ctr => if pred ctr then some ctr else findCtrAux pred fuel (ctr + 1)

/-- Search a group of 8 counters `[8 * grpHi, 8 * grpHi + 8)` for the first accepting counter. -/
def findGroupCtr (pred : Nat → Bool) (grpHi : Nat) : Option Nat :=
  findCtrAux pred 8 (8 * grpHi)

/-- Full 256-bit WOTS+C digest acceptance helper. -/
def wotsAcceptAns (l : Fin 4) (ans : BitVec 256) : Bool :=
  wotsAccept l (ans.extractLsb' 0 64) (ans.extractLsb' 64 64)
    (ans.extractLsb' 128 64) (ans.extractLsb' 192 64)

def findFtsCtrF (h : Hash) (r : Node) (msg : Message) : Option Nat :=
  findCtrAux (fun ctr => hmsgAccept (h (reqHMsg ctr r msg))) (BGS_GM + 1) 0

def findWotsCtrF (h : Hash) (layer : Fin 4) (lf : Nat) (htTree : BitVec 64) (cur : Node) : Option Nat :=
  findCtrAux (fun ctr =>
    wotsAcceptAns layer (h (reqWotsDigest layer.val lf ctr htTree cur))) (htGm layer + 1) 0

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

def v3KeygenF (h : Hash) (sk : SecretKey) : PublicKey :=
  packNode16 (xmssRootF h (skSeedOf sk) ⟨3, by decide⟩ 0#64)

def v3SignHtLayerF (h : Hash) (skSeed : Node) (treeIdx : Nat) (l : Fin 4) (cur : Node) :
    Option (HtLayerSig l × Node) := do
  let lf := htLeafIdx treeIdx l
  let ta := htTreeAddr treeIdx l
  let ctr ← findWotsCtrF h l lf ta cur
  let ans := h (reqWotsDigest l.val lf ctr ta cur)
  let lo := ans.extractLsb' 0 64
  let hi := ans.extractLsb' 64 64
  let wots : Fin (htL l) → Node129 := fun c =>
    wotsChainF h l lf c.val ta (wotsSkF h skSeed l ta lf c.val) 0 (extractDigit l lo hi c)
  let auth := xmssAuthF h skSeed l ta lf
  let root := xmssRootF h skSeed l ta
  return ({ wots := wots, auth := auth, ctr := BitVec.ofNat (htCtrStoredBits l) (ctr / 8) }, root)

def v3SignStructF (h : Hash) (sk : SecretKey) (msg : Message) : Option Sig := do
  let skSeed := skSeedOf sk
  let skPrf := skPrfOf sk
  let r := saltNode (h (reqPrfMsg skPrf msg))
  let ctrFts ← findFtsCtrF h r msg
  let dec := decodeHMsg (h (reqHMsg ctrFts r msg))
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
    rand := r
    uPath := uPath
    bgs6 := bgs6
    bgs7 := bgs7
    ht := fun l => match l with
      | ⟨0, _⟩ => ls0
      | ⟨1, _⟩ => ls1
      | ⟨2, _⟩ => ls2
      | ⟨3, _⟩ => ls3
    ctrFts := BitVec.ofNat BGS_CTR_STORED_BITS (ctrFts / 8)
    validTrits := true }

theorem v3SignStructF_validTrits (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig)
    (hs : v3SignStructF h sk msg = some sig) : sig.validTrits = true := by
  unfold v3SignStructF at hs
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
  cases hfc : findFtsCtrF h (saltNode (h (reqPrfMsg (skPrfOf sk) msg))) msg with
  | none => rw [hfc] at hs; simp at hs
  | some ctrFts =>
    rw [hfc] at hs; dsimp only at hs
    set dec := decodeHMsg (h (reqHMsg ctrFts (saltNode (h (reqPrfMsg (skPrfOf sk) msg))) msg))
    set rBgs := bgsRootF h (skSeedOf sk) (BitVec.ofNat 64 dec.treeIdx.val)
    cases h0 : v3SignHtLayerF h (skSeedOf sk) dec.treeIdx.val ⟨0, by decide⟩ rBgs with
    | none => rw [h0] at hs; simp at hs
    | some p0 =>
      rw [h0] at hs; dsimp only at hs
      cases h1 : v3SignHtLayerF h (skSeedOf sk) dec.treeIdx.val ⟨1, by decide⟩ p0.2 with
      | none => rw [h1] at hs; simp at hs
      | some p1 =>
        rw [h1] at hs; dsimp only at hs
        cases h2 : v3SignHtLayerF h (skSeedOf sk) dec.treeIdx.val ⟨2, by decide⟩ p1.2 with
        | none => rw [h2] at hs; simp at hs
        | some p2 =>
          rw [h2] at hs; dsimp only at hs
          cases h3 : v3SignHtLayerF h (skSeedOf sk) dec.treeIdx.val ⟨3, by decide⟩ p2.2 with
          | none => rw [h3] at hs; simp at hs
          | some p3 =>
            rw [h3] at hs; dsimp only at hs
            injection hs with hsig
            subst hsig; rfl

def v3VerifyHtLayerF (h : Hash) (treeIdx : Nat) (l : Fin 4) (lsig : HtLayerSig l) (cur : Node) :
    Option Node := do
  let lf := htLeafIdx treeIdx l
  let ta := htTreeAddr treeIdx l
  let ctr ← findGroupCtr (fun c => wotsAcceptAns l (h (reqWotsDigest l.val lf c ta cur))) lsig.ctr.toNat
  let ans := h (reqWotsDigest l.val lf ctr ta cur)
  let lo := ans.extractLsb' 0 64
  let hi := ans.extractLsb' 64 64
  let ends : Fin (htL l) → Node129 := fun c =>
    let d := extractDigit l lo hi c
    wotsChainF h l lf c.val ta (lsig.wots c) d (htW l - 1 - d)
  let leafRoot := loNode (h (reqWotsCompress (htL l) (htL_le_22 l) l.val lf ta ends))
  xmssClimbOptF h l ta lf leafRoot lsig.auth (htH l)

def v3VerifyStructF (h : Hash) (msg : Message) (pk : PublicKey) (sig : Sig) : Bool :=
  if !sig.validTrits then false
  else
    match findGroupCtr (fun c => hmsgAccept (h (reqHMsg c sig.rand msg))) sig.ctrFts.toNat with
    | none => false
    | some ctrFts =>
      let dec := decodeHMsg (h (reqHMsg ctrFts sig.rand msg))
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
            | some r3 => decide (r3 = unpackNode16 pk)

/-! ### Compression Bound Function & Bounded Query Predicate -/

/-- Exact deterministic compression count for signing (all non-grinding queries):
    `1 (PRF_MSG) + 759,551 (BGS) + 594,943 (L0) + 975,871 (L1) + 679,423 (L2) + 391,295 (L3) = 3,401,084`. -/
def SIGN_DET_COMPS : Nat := 3401084

/-- Exact keygen compression count (`L3: N = 384, w = 46, l = 22`). -/
def KEYGEN_COMPS : Nat := 391295

/-- Exact keygen raw hash call count (`L3: 384 * (22*46 + 1) + 383 = 389,375`). -/
def KEYGEN_CALLS : Nat := 389375

def findCtrSteps (pred : Nat → Bool) : (fuel ctr : Nat) → Nat
  | 0, _ => 0
  | fuel + 1, ctr => if pred ctr then 1 else 1 + findCtrSteps pred fuel (ctr + 1)

def signCompBoundF (h : Hash) (sk : SecretKey) (msg : Message) : Nat :=
  let skSeed := skSeedOf sk
  let skPrf := skPrfOf sk
  let r := saltNode (h (reqPrfMsg skPrf msg))
  let sFts := findCtrSteps (fun ctr => hmsgAccept (h (reqHMsg ctr r msg))) (BGS_GM + 1) 0
  match findFtsCtrF h r msg with
  | none => 1 + sFts
  | some ctrFts =>
    let dec := decodeHMsg (h (reqHMsg ctrFts r msg))
    let tIdx := dec.treeIdx.val
    let rBgs := bgsRootF h skSeed (BitVec.ofNat 64 tIdx)
    let r0 := xmssRootF h skSeed ⟨0, by decide⟩ (htTreeAddr tIdx ⟨0, by decide⟩)
    let r1 := xmssRootF h skSeed ⟨1, by decide⟩ (htTreeAddr tIdx ⟨1, by decide⟩)
    let r2 := xmssRootF h skSeed ⟨2, by decide⟩ (htTreeAddr tIdx ⟨2, by decide⟩)
    let s0 := findCtrSteps (fun ctr =>
      wotsAcceptAns ⟨0, by decide⟩ (h (reqWotsDigest 0 (htLeafIdx tIdx ⟨0, by decide⟩) ctr (htTreeAddr tIdx ⟨0, by decide⟩) rBgs)))
      (htGm ⟨0, by decide⟩ + 1) 0
    let s1 := findCtrSteps (fun ctr =>
      wotsAcceptAns ⟨1, by decide⟩ (h (reqWotsDigest 1 (htLeafIdx tIdx ⟨1, by decide⟩) ctr (htTreeAddr tIdx ⟨1, by decide⟩) r0)))
      (htGm ⟨1, by decide⟩ + 1) 0
    let s2 := findCtrSteps (fun ctr =>
      wotsAcceptAns ⟨2, by decide⟩ (h (reqWotsDigest 2 (htLeafIdx tIdx ⟨2, by decide⟩) ctr (htTreeAddr tIdx ⟨2, by decide⟩) r1)))
      (htGm ⟨2, by decide⟩ + 1) 0
    let s3 := findCtrSteps (fun ctr =>
      wotsAcceptAns ⟨3, by decide⟩ (h (reqWotsDigest 3 (htLeafIdx tIdx ⟨3, by decide⟩) ctr (htTreeAddr tIdx ⟨3, by decide⟩) r2)))
      (htGm ⟨3, by decide⟩ + 1) 0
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

/-- Every oracle query issued by `program` has block count `< 6` (i.e. `≤ 6` blocks = 384 B). -/
def AllQueriesBounded {α : Type} (p : OracleComp HashSpec α) : Prop :=
  OracleComp.construct (fun _ => True) (fun q _ next => q.1 < 6 ∧ ∀ y, next y) p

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

/-- Exact raw hash call count of `v3VerifyStructF` (safe lower bound for `V3CallsLowerBound`). -/
def verifyCallsF (h : Hash) (msg : Message) (sig : Sig) : Nat :=
  if !sig.validTrits then 0
  else
    let sFts := findCtrSteps (fun c => hmsgAccept (h (reqHMsg c sig.rand msg))) 8 (8 * sig.ctrFts.toNat)
    match findGroupCtr (fun c => hmsgAccept (h (reqHMsg c sig.rand msg))) sig.ctrFts.toNat with
    | none => sFts
    | some ctrFts =>
      let dec := decodeHMsg (h (reqHMsg ctrFts sig.rand msg))
      let tIdx := dec.treeIdx.val
      let rBgs := bgsVerifyF h dec sig.uPath sig.bgs6 sig.bgs7
      let s0 := findCtrSteps (fun c =>
        wotsAcceptAns ⟨0, by decide⟩ (h (reqWotsDigest 0 (htLeafIdx tIdx ⟨0, by decide⟩) c (htTreeAddr tIdx ⟨0, by decide⟩) rBgs)))
        8 (8 * (sig.ht ⟨0, by decide⟩).ctr.toNat)
      sFts + 490 + s0 +
      match v3VerifyHtLayerF h tIdx ⟨0, by decide⟩ (sig.ht ⟨0, by decide⟩) rBgs with
      | none => 0
      | some r0 =>
        let s1 := findCtrSteps (fun c =>
          wotsAcceptAns ⟨1, by decide⟩ (h (reqWotsDigest 1 (htLeafIdx tIdx ⟨1, by decide⟩) c (htTreeAddr tIdx ⟨1, by decide⟩) r0)))
          8 (8 * (sig.ht ⟨1, by decide⟩).ctr.toNat)
        474 + s1 +
        match v3VerifyHtLayerF h tIdx ⟨1, by decide⟩ (sig.ht ⟨1, by decide⟩) r0 with
        | none => 0
        | some r1 =>
          let s2 := findCtrSteps (fun c =>
            wotsAcceptAns ⟨2, by decide⟩ (h (reqWotsDigest 2 (htLeafIdx tIdx ⟨2, by decide⟩) c (htTreeAddr tIdx ⟨2, by decide⟩) r1)))
            8 (8 * (sig.ht ⟨2, by decide⟩).ctr.toNat)
          428 + s2 +
          match v3VerifyHtLayerF h tIdx ⟨2, by decide⟩ (sig.ht ⟨2, by decide⟩) r1 with
          | none => 0
          | some r2 =>
            let s3 := findCtrSteps (fun c =>
              wotsAcceptAns ⟨3, by decide⟩ (h (reqWotsDigest 3 (htLeafIdx tIdx ⟨3, by decide⟩) c (htTreeAddr tIdx ⟨3, by decide⟩) r2)))
              8 (8 * (sig.ht ⟨3, by decide⟩).ctr.toNat)
            546 + s3 +
            match v3VerifyHtLayerF h tIdx ⟨3, by decide⟩ (sig.ht ⟨3, by decide⟩) r2 with
            | none => 0
            | some _ => if htLeafIdx tIdx ⟨3, by decide⟩ < 256 then 407 else 406

/-- Exact raw hash call count of `v3SignStructF` (stops on first failed grind loop). -/
def signCallsF (h : Hash) (sk : SecretKey) (msg : Message) : Nat :=
  let skSeed := skSeedOf sk
  let skPrf := skPrfOf sk
  let r := saltNode (h (reqPrfMsg skPrf msg))
  let sFts := findCtrSteps (fun ctr => hmsgAccept (h (reqHMsg ctr r msg))) (BGS_GM + 1) 0
  1 +
  match findFtsCtrF h r msg with
  | none => sFts
  | some ctrFts =>
    let dec := decodeHMsg (h (reqHMsg ctrFts r msg))
    let tIdx := dec.treeIdx.val
    let rBgs := bgsRootF h skSeed (BitVec.ofNat 64 tIdx)
    let s0 := findCtrSteps (fun ctr =>
      wotsAcceptAns ⟨0, by decide⟩ (h (reqWotsDigest 0 (htLeafIdx tIdx ⟨0, by decide⟩) ctr (htTreeAddr tIdx ⟨0, by decide⟩) rBgs)))
      (htGm ⟨0, by decide⟩ + 1) 0
    sFts + 759551 + s0 +
    match findWotsCtrF h ⟨0, by decide⟩ (htLeafIdx tIdx ⟨0, by decide⟩) (htTreeAddr tIdx ⟨0, by decide⟩) rBgs with
    | none => 0
    | some _ =>
      let r0 := xmssRootF h skSeed ⟨0, by decide⟩ (htTreeAddr tIdx ⟨0, by decide⟩)
      let s1 := findCtrSteps (fun ctr =>
        wotsAcceptAns ⟨1, by decide⟩ (h (reqWotsDigest 1 (htLeafIdx tIdx ⟨1, by decide⟩) ctr (htTreeAddr tIdx ⟨1, by decide⟩) r0)))
        (htGm ⟨1, by decide⟩ + 1) 0
      592383 + s1 +
      match findWotsCtrF h ⟨1, by decide⟩ (htLeafIdx tIdx ⟨1, by decide⟩) (htTreeAddr tIdx ⟨1, by decide⟩) r0 with
      | none => 0
      | some _ =>
        let r1 := xmssRootF h skSeed ⟨1, by decide⟩ (htTreeAddr tIdx ⟨1, by decide⟩)
        let s2 := findCtrSteps (fun ctr =>
          wotsAcceptAns ⟨2, by decide⟩ (h (reqWotsDigest 2 (htLeafIdx tIdx ⟨2, by decide⟩) ctr (htTreeAddr tIdx ⟨2, by decide⟩) r1)))
          (htGm ⟨2, by decide⟩ + 1) 0
        970751 + s2 +
        match findWotsCtrF h ⟨2, by decide⟩ (htLeafIdx tIdx ⟨2, by decide⟩) (htTreeAddr tIdx ⟨2, by decide⟩) r1 with
        | none => 0
        | some _ =>
          let r2 := xmssRootF h skSeed ⟨2, by decide⟩ (htTreeAddr tIdx ⟨2, by decide⟩)
          let s3 := findCtrSteps (fun ctr =>
            wotsAcceptAns ⟨3, by decide⟩ (h (reqWotsDigest 3 (htLeafIdx tIdx ⟨3, by decide⟩) ctr (htTreeAddr tIdx ⟨3, by decide⟩) r2)))
            (htGm ⟨3, by decide⟩ + 1) 0
          676863 + s3 +
          match findWotsCtrF h ⟨3, by decide⟩ (htLeafIdx tIdx ⟨3, by decide⟩) (htTreeAddr tIdx ⟨3, by decide⟩) r2 with
          | none => 0
          | some _ => 389375

/-! ### Deterministic Correctness (`v3_correct_det`) -/

theorem findCtrAux_spec (pred : Nat → Bool) :
    ∀ (fuel ctr x : Nat), findCtrAux pred fuel ctr = some x →
      pred x = true ∧ ctr ≤ x ∧ x < ctr + fuel ∧ ∀ j, ctr ≤ j → j < x → pred j = false
  | 0, _, _, h => by simp [findCtrAux] at h
  | fuel + 1, ctr, x, h => by
    unfold findCtrAux at h
    split_ifs at h with hp
    · injection h with hx; subst hx
      exact ⟨hp, le_refl _, by omega, fun j hj1 hj2 => by omega⟩
    · have ih := findCtrAux_spec pred fuel (ctr + 1) x h
      refine ⟨ih.1, by omega, by omega, fun j hj1 hj2 => ?_⟩
      by_cases hjc : j = ctr
      · subst hjc; exact Bool.eq_false_iff.mpr hp
      · exact ih.2.2.2 j (by omega) hj2

theorem findCtrAux_eq_some (pred : Nat → Bool) :
    ∀ (fuel ctr x : Nat), ctr ≤ x → x < ctr + fuel → pred x = true →
      (∀ j, ctr ≤ j → j < x → pred j = false) →
      findCtrAux pred fuel ctr = some x
  | 0, ctr, x, h1, h2, _, _ => by omega
  | fuel + 1, ctr, x, h1, h2, hx, hlt => by
    unfold findCtrAux
    by_cases hxc : x = ctr
    · subst hxc; simp [hx]
    · have hfalse : pred ctr = false := hlt ctr (le_refl _) (by omega)
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      exact findCtrAux_eq_some pred fuel (ctr + 1) x (by omega) (by omega) hx
        (fun j hj1 hj2 => hlt j (by omega) hj2)

theorem findGroupCtr_of_findCtrAux (pred : Nat → Bool) (fuel c : Nat)
    (h : findCtrAux pred fuel 0 = some c) :
    findGroupCtr pred (c / 8) = some c := by
  have hspec := findCtrAux_spec pred fuel 0 c h
  unfold findGroupCtr
  exact findCtrAux_eq_some pred 8 (8 * (c / 8)) c (by omega) (by omega) hspec.1
    (fun j _ hj2 => hspec.2.2.2 j (Nat.zero_le _) hj2)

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
        (node129RootTo128 (bgsRoundRootF h skSeed treeIdx 0 uIdx)) k =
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

private theorem v3VerifyHtLayerF_sign (h : Hash) (skSeed : Node) (treeIdx : Fin HT_TOTAL_TREES)
    (l : Fin 4) (cur : Node) (lsig : HtLayerSig l) (root : Node)
    (hs : v3SignHtLayerF h skSeed treeIdx.val l cur = some (lsig, root)) :
    v3VerifyHtLayerF h treeIdx.val l lsig cur = some root := by
  unfold v3SignHtLayerF at hs
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
  cases hfc : findWotsCtrF h l (htLeafIdx treeIdx.val l) (htTreeAddr treeIdx.val l) cur with
  | none => rw [hfc] at hs; simp at hs
  | some ctr =>
    rw [hfc] at hs
    dsimp only at hs
    injection hs with hp
    rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    have hspec := findCtrAux_spec _ (htGm l + 1) 0 ctr hfc
    have hctr_lt : ctr / 8 < 2 ^ htCtrStoredBits l := by
      have hgm : htGm l + 1 = 8 * 2 ^ htCtrStoredBits l := by fin_cases l <;> decide
      omega
    have hgrp : findGroupCtr
        (fun c => wotsAcceptAns l (h (reqWotsDigest l.val (htLeafIdx treeIdx.val l) c (htTreeAddr treeIdx.val l) cur)))
        (BitVec.ofNat (htCtrStoredBits l) (ctr / 8)).toNat = some ctr := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctr_lt]
      exact findGroupCtr_of_findCtrAux _ (htGm l + 1) ctr hfc
    unfold v3VerifyHtLayerF
    dsimp only [Bind.bind, Option.bind, Pure.pure]
    rw [hgrp]
    dsimp only
    have hends :
        (fun c : Fin (htL l) =>
          let ans := h (reqWotsDigest l.val (htLeafIdx treeIdx.val l) ctr (htTreeAddr treeIdx.val l) cur)
          let d := extractDigit l (ans.extractLsb' 0 64) (ans.extractLsb' 64 64) c
          wotsChainF h l (htLeafIdx treeIdx.val l) c.val (htTreeAddr treeIdx.val l)
            (wotsChainF h l (htLeafIdx treeIdx.val l) c.val (htTreeAddr treeIdx.val l)
              (wotsSkF h skSeed l (htTreeAddr treeIdx.val l) (htLeafIdx treeIdx.val l) c.val) 0 d)
            d (htW l - 1 - d)) =
        (fun c : Fin (htL l) =>
          wotsChainF h l (htLeafIdx treeIdx.val l) c.val (htTreeAddr treeIdx.val l)
            (wotsSkF h skSeed l (htTreeAddr treeIdx.val l) (htLeafIdx treeIdx.val l) c.val) 0 (htW l - 1)) := by
      funext c
      dsimp only
      set d := extractDigit l
        ((h (reqWotsDigest l.val (htLeafIdx treeIdx.val l) ctr (htTreeAddr treeIdx.val l) cur)).extractLsb' 0 64)
        ((h (reqWotsDigest l.val (htLeafIdx treeIdx.val l) ctr (htTreeAddr treeIdx.val l) cur)).extractLsb' 64 64) c
      have hle : d ≤ htW l - 1 := extractDigit_le_w_sub_one l _ _ c
      simpa only [Nat.zero_add, Nat.add_sub_cancel' hle] using
        wotsChainF_add h l (htLeafIdx treeIdx.val l) c.val (htTreeAddr treeIdx.val l)
          (wotsSkF h skSeed l (htTreeAddr treeIdx.val l) (htLeafIdx treeIdx.val l) c.val)
          0 d (htW l - 1 - d)
    rw [hends]
    have hlf_lt : htLeafIdx treeIdx.val l < htN l := htLeafIdx_lt_htN treeIdx l
    change xmssClimbOptF h l (htTreeAddr treeIdx.val l) (htLeafIdx treeIdx.val l)
      (wotsLeafRootF h skSeed l (htTreeAddr treeIdx.val l) (htLeafIdx treeIdx.val l))
      (xmssAuthF h skSeed l (htTreeAddr treeIdx.val l) (htLeafIdx treeIdx.val l)) (htH l) =
      some (xmssRootF h skSeed l (htTreeAddr treeIdx.val l))
    rw [xmssClimbOptF_eq h skSeed l (htTreeAddr treeIdx.val l) (htLeafIdx treeIdx.val l) hlf_lt (htH l) (le_refl _)]
    have hlf_pow : htLeafIdx treeIdx.val l < 2 ^ htH l := lt_of_lt_of_le hlf_lt (htN_le_pow l)
    rw [Nat.div_eq_of_lt hlf_pow]
    rfl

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
  cases hfc : findFtsCtrF h r msg with
  | none => rw [hfc] at hs; simp at hs
  | some ctrFts =>
    rw [hfc] at hs; dsimp only at hs
    have hfts_spec := findCtrAux_spec _ (BGS_GM + 1) 0 ctrFts hfc
    have hfts_lt : ctrFts / 8 < 2 ^ BGS_CTR_STORED_BITS := by
      unfold BGS_GM BGS_CTR_STORED_BITS at *; omega
    set dec := decodeHMsg (h (reqHMsg ctrFts r msg))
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
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hgrp : findGroupCtr (fun c => hmsgAccept (h (reqHMsg c r msg)))
                (BitVec.ofNat BGS_CTR_STORED_BITS (ctrFts / 8)).toNat = some ctrFts := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfts_lt]
              exact findGroupCtr_of_findCtrAux _ (BGS_GM + 1) ctrFts hfc
            rw [hgrp]
            dsimp only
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
                  if hk : k = 0 then (0#64, 0#63, ⟨0, by decide⟩)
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
              rw [hrounds 8 (le_refl _)]
              simp only [show ¬ (8 = 0) by decide, Nat.sub_self, ↓reduceDIte]
              rw [bgsVerifyTopClimbF_eq h skSeed tIdx dec.uIdx.val dec.uIdx.isLt 4 (le_refl _)]
              have hdiv16 : dec.uIdx.val / 2 ^ 4 = 0 := Nat.div_eq_of_lt (show dec.uIdx.val < 2 ^ 4 from dec.uIdx.isLt)
              rw [hdiv16, Nat.sub_self]
              rfl
            rw [hbgs]
            rw [v3VerifyHtLayerF_sign h skSeed dec.treeIdx ⟨0, by decide⟩ rBgs ls0 r0 h0]; dsimp only
            rw [v3VerifyHtLayerF_sign h skSeed dec.treeIdx ⟨1, by decide⟩ r0 ls1 r1 h1]; dsimp only
            rw [v3VerifyHtLayerF_sign h skSeed dec.treeIdx ⟨2, by decide⟩ r1 ls2 r2 h2]; dsimp only
            rw [v3VerifyHtLayerF_sign h skSeed dec.treeIdx ⟨3, by decide⟩ r2 ls3 r3 h3]; dsimp only
            have hr3 : r3 = xmssRootF h skSeed ⟨3, by decide⟩ 0#64 := by
              unfold v3SignHtLayerF at h3
              dsimp only [Bind.bind, Option.bind, Pure.pure] at h3
              cases hfc3 : findWotsCtrF h ⟨3, by decide⟩ (htLeafIdx dec.treeIdx.val ⟨3, by decide⟩)
                  (htTreeAddr dec.treeIdx.val ⟨3, by decide⟩) r2 with
              | none => rw [hfc3] at h3; simp at h3
              | some c3 =>
                rw [hfc3] at h3; dsimp only at h3
                injection h3 with hp3
                rw [← (Prod.mk.inj hp3).2]
                congr 1
                unfold htTreeAddr layerShift htH
                have hlt37 : dec.treeIdx.val < 2 ^ 37 :=
                  lt_of_lt_of_le dec.treeIdx.isLt (by unfold HT_TOTAL_TREES; decide)
                have hdiv0 : dec.treeIdx.val / 2 ^ (28 + 9) = 0 := Nat.div_eq_of_lt hlt37
                rw [hdiv0]
            rw [hr3, v3KeygenF, unpackNode16_packNode16]
            simp [skSeed]

end ShrincsGolfCandidate.V3.Spec

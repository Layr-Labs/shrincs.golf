import ShrincsGolfCandidate.F5_2871.Spec

/-!
# F5_2871 Exact 2,843-Byte Canonical Wire Codec (`WireCodec` instance, `U=32 + M=35 + Pow2 Box4`, dense labels)

Derived from submission ecf9306b's file of the same name. Changed for the dense layer labels (as in 8e750bc8): the
four carried slots `4, 14, 24, 33` omit their low `htP = 15` bits each (were `13, 13, 13, 11`) and still send the 96
bits just above; their middle widths become `11` each (were `13, 13, 13, 15`), so the Merkle middle is `414` bits
(was `424`), all middle bits `822` (was `832`), `800` of them in region 2 (was `808`) and `22` in the tail (was
`24`). The gate-carried slot 40 (`GC_BITS = 16`) is unchanged. Changed for the simplex counters: the four WOTS
counters travel as one counter field below `CTR_LIMIT` (`ctrField`: the four remainders `ctr_l % step l` and the
simplex rank of the buckets `ctr_l / step l`), so the tail is `139` bytes (`1,112` bits, was `140`). Every public
name and every statement shape is kept.

Bit-exact canonical 2,843-byte wire layout (`M = 35`):
- Region 0 (`chainLo`, bytes `0..2039`, `16,320` bits): `136 × 120b` low bits of `NodeC`
  (`bgs0[4], bgsHi[16], bgs5[1+4], bgsLo[20], bgsL[1+3], ht[0..3].wots[23+22+21+20], uPath0[1]`)
- Region 1 (`merkleLo`, bytes `2040..2603`, `4,512` bits): `36 × 112b` uncarried `NodeM`
  interleaved with `4 × 96b` WOTS-carried `auth[l][0]` (`v122 >>> P[l]`, `P = [15,15,15,15]`)
  and `1 × 96b` gate-carried `auth[3][7]` (slot 40, `v122 >>> 16`, low 16 bits ride in `H_MSG` gate)
- Region 2 (`midLo`, bytes `2604..2703`, `800` bits): low `800` bits of `allMid` (`822` bits:
  `408`b `cMid = 136 × 3b` + `414`b `mMid = 36 × 10b + 4 × 11b + 10b`)
- Region 3 (`tail1112`, bytes `2704..2842`, `1,112` bits):
  `pack5Nat 177 digits + 35^177 * (ctrField + CTR_LIMIT * (salt ++ remMid).toNat)`;
  a tail `≥ 35^177 * 2^119 * CTR_LIMIT` (`TAIL_LIMIT`) decodes with `validTail = false`. The decoder reads the top
  field `tail / 35^177` digit by digit (`step 0 .. step 3`, `simplexCard`, then `2^119`), so its counters always lie
  in the simplex.

Merkle middle offsets (`mMid`, 414 bits): uncarried `0..39`, slot 4 at `40` (11b), `51..140`, slot 14 at `141`
(11b), `152..241`, slot 24 at `242` (11b), `253..332`, slot 33 at `333` (11b), `344..403`, slot 40 at `404` (10b).

Proves `decode_cleared`, `decode_ctr`, `decode_gc`, `decode_encode`, and `encode_decode` (canonical bijection)
and installs the global `WireCodec` instance for `F5_2871`.
-/

namespace ShrincsGolfCandidate.F5_2871.Wire

open ShrincsGolf BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.Spec

set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-! ### Base-35 Packing (`Fin k → Fin 35`) -/

def pack5Nat (k : Nat) (f : Fin k → Fin 35) : Nat :=
  ∑ i : Fin k, (f i).val * 35 ^ i.val

abbrev pack35Nat := pack5Nat

theorem pack5Nat_lt (k : Nat) (f : Fin k → Fin 35) : pack5Nat k f < 35 ^ k := by
  induction k with
  | zero => simp [pack5Nat]
  | succ k ih =>
    unfold pack5Nat
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 := ih (fun i => f i.castSucc)
    unfold pack5Nat at h1; dsimp only at h1
    have h2 : (f (Fin.last k)).val + 1 ≤ 35 := (f (Fin.last k)).isLt
    have h3 : ((f (Fin.last k)).val + 1) * 35 ^ k ≤ 35 * 35 ^ k := Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, one_mul] at h3
    rw [pow_succ, mul_comm (35 ^ k) 35]
    omega

theorem unpack5_pack5Nat (k : Nat) (f : Fin k → Fin 35) (j : Fin k) :
    (pack5Nat k f / 35 ^ j.val) % 35 = (f j).val := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    unfold pack5Nat
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    have htail : (∑ i : Fin k, (f i.succ).val * 35 ^ (i.val + 1)) =
        35 * pack5Nat k (fun i => f i.succ) := by
      unfold pack5Nat
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ']; ring
    rw [htail]
    refine Fin.cases ?_ ?_ j
    · simp only [Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (f 0).isLt
    · intro j'
      simp only [Fin.val_succ]
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (f 0).isLt, Nat.zero_add]
      exact ih (fun i => f i.succ) j'

theorem pack5Nat_unpack5 (k : Nat) (x : Nat) (hx : x < 35 ^ k) :
    pack5Nat k (fun i => ⟨(x / 35 ^ i.val) % 35, Nat.mod_lt _ (by decide)⟩) = x := by
  induction k generalizing x with
  | zero => simp only [pow_zero] at hx; simp [pack5Nat]; omega
  | succ k ih =>
    unfold pack5Nat
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ]
    have hdiv : x / 35 < 35 ^ k := by
      rw [pow_succ, mul_comm] at hx
      exact Nat.div_lt_of_lt_mul hx
    have htail : (∑ i : Fin k, ((x / 35 ^ (i.val + 1)) % 35) * 35 ^ (i.val + 1)) =
        35 * pack5Nat k (fun i => ⟨((x / 35) / 35 ^ i.val) % 35, Nat.mod_lt _ (by decide)⟩) := by
      unfold pack5Nat
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ', ← Nat.div_div_eq_div_mul]; ring
    rw [htail, ih (x / 35) hdiv, add_comm, Nat.div_add_mod]

/-! ### Fixed-Width Chunk Packing (`k` chunks of `w` bits) -/

def packChunks (w k : Nat) (f : Fin k → BitVec w) : BitVec (w * k) :=
  BitVec.ofNat (w * k) (∑ i : Fin k, (f i).toNat * 2 ^ (w * i.val))

private theorem sum_chunks_lt (w k : Nat) (f : Fin k → BitVec w) :
    (∑ i : Fin k, (f i).toNat * 2 ^ (w * i.val)) < 2 ^ (w * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 := ih (fun i => f i.castSucc)
    have h2 : (f (Fin.last k)).toNat + 1 ≤ 2 ^ w := (f (Fin.last k)).isLt
    have h3 : ((f (Fin.last k)).toNat + 1) * 2 ^ (w * k) ≤ 2 ^ w * 2 ^ (w * k) :=
      Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, one_mul] at h3
    have hpow : 2 ^ w * 2 ^ (w * k) = 2 ^ (w * (k + 1)) := by rw [← pow_add]; congr 1; ring
    omega

theorem extractChunk_packChunks {w k : Nat} (f : Fin k → BitVec w) (j : Fin k) :
    (packChunks w k f).extractLsb' (w * j.val) w = f j := by
  apply BitVec.eq_of_toNat_eq
  simp only [packChunks, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (sum_chunks_lt w k f)]
  have hsplit :
      (∑ i : Fin k, (f i).toNat * 2 ^ (w * i.val)) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), (f i).toNat * 2 ^ (w * i.val)) +
      (f j).toNat * 2 ^ (w * j.val) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), (f i).toNat * 2 ^ (w * i.val)) := by
    have hdisj1 : Disjoint (Finset.univ.filter (fun i : Fin k => i.val < j.val)) {j} := by
      simp [Finset.disjoint_singleton_right]
    have hdisj2 : Disjoint ((Finset.univ.filter (fun i : Fin k => i.val < j.val)) ∪ {j})
        (Finset.univ.filter (fun i : Fin k => j.val < i.val)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hx1 hx2
      rcases hx1 with hlt' | rfl <;> omega
    have hunion :
        ((Finset.univ.filter (fun i : Fin k => i.val < j.val)) ∪ {j}) ∪
        (Finset.univ.filter (fun i : Fin k => j.val < i.val)) = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, iff_true]
      rcases lt_trichotomy x.val j.val with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Fin.ext h))
      · exact Or.inr h
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
  have hlow :
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), (f i).toNat * 2 ^ (w * i.val)) <
      2 ^ (w * j.val) := by
    have hbij :
        (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), (f i).toNat * 2 ^ (w * i.val)) =
        ∑ i : Fin j.val, (f ⟨i.val, by omega⟩).toNat * 2 ^ (w * i.val) := by
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
      · intro i _; exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij]; exact sum_chunks_lt w j.val (fun i => f ⟨i.val, by omega⟩)
  have hhigh :
      ∃ q, (∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), (f i).toNat * 2 ^ (w * i.val)) =
        q * 2 ^ (w * (j.val + 1)) := by
    refine ⟨∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val),
      (f i).toNat * 2 ^ (w * (i.val - (j.val + 1))), ?_⟩
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : j.val + 1 ≤ i.val := (Finset.mem_filter.mp hi).2
    rw [mul_assoc, ← pow_add]; congr 2
    rw [← Nat.mul_add, Nat.sub_add_cancel hij]
  obtain ⟨q, hq⟩ := hhigh
  rw [hsplit, hq]
  set lo := ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), (f i).toNat * 2 ^ (w * i.val)
  have hpow1 : 2 ^ (w * (j.val + 1)) = 2 ^ w * 2 ^ (w * j.val) := by rw [← pow_add]; congr 1; ring
  rw [hpow1, show lo + (f j).toNat * 2 ^ (w * j.val) + q * (2 ^ w * 2 ^ (w * j.val)) =
      lo + ((f j).toNat + q * 2 ^ w) * 2 ^ (w * j.val) by ring]
  rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt hlow, Nat.zero_add, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (f j).isLt]

theorem packChunks_extractChunk {w k : Nat} (hw : 0 < w) (b : BitVec (w * k)) :
    packChunks w k (fun i : Fin k => b.extractLsb' (w * i.val) w) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro idx hidx
  let j : Fin k := ⟨idx / w, Nat.div_lt_of_lt_mul hidx⟩
  let r := idx % w
  have hr : r < w := Nat.mod_lt _ hw
  have hdm : w * j.val + r = idx := Nat.div_add_mod idx w
  have h1 := extractChunk_packChunks (fun i : Fin k => b.extractLsb' (w * i.val) w) j
  have h2 := congrArg (fun v : BitVec w => v.getLsbD r) h1
  simpa only [BitVec.getLsbD_extractLsb', hr, decide_true, Bool.true_and, hdm] using h2

/-! ### Chain, Uncarried Merkle, and Carried Merkle Low/Mid Node Splitting -/

def chainLo120 (n : NodeC) : BitVec 120 := n.2.1.extractLsb' 0 56 ++ n.1
def chainMid3 (n : NodeC) : BitVec 3 := n.2.1.extractLsb' 56 3
def mkNodeC (lo120 : BitVec 120) (mid3 : BitVec 3) (q : Fin 35) : NodeC :=
  (lo120.extractLsb' 0 64, mid3 ++ lo120.extractLsb' 64 56, q)

theorem mkNodeC_parts (n : NodeC) : mkNodeC (chainLo120 n) (chainMid3 n) n.2.2 = n := by
  rcases n with ⟨w0, w1, q⟩
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [mkNodeC, chainLo120, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      Nat.zero_add, BitVec.getLsbD_append, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [mkNodeC, chainLo120, chainMid3, BitVec.getLsbD_append]
    by_cases h56 : i < 56
    · simp only [h56, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and,
        BitVec.getLsbD_append, show ¬ (64 + i < 64) by omega, Nat.add_sub_cancel_left, Nat.zero_add]
    · simp only [h56, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 56 < 3 by omega,
        decide_true, Bool.true_and, show 56 + (i - 56) = i by omega]

theorem chainLo120_mkNodeC (lo120 : BitVec 120) (mid3 : BitVec 3) (q : Fin 35) :
    chainLo120 (mkNodeC lo120 mid3 q) = lo120 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [chainLo120, mkNodeC, BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · simp only [h64, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and, Nat.zero_add]
  · simp only [h64, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 64 < 56 by omega,
      decide_true, Bool.true_and, Nat.zero_add, BitVec.getLsbD_append,
      show 64 + (i - 64) = i by omega]

theorem chainMid3_mkNodeC (lo120 : BitVec 120) (mid3 : BitVec 3) (q : Fin 35) :
    chainMid3 (mkNodeC lo120 mid3 q) = mid3 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [chainMid3, mkNodeC, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    BitVec.getLsbD_append, show ¬ (56 + i < 56) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

def merkleLo112 (n : NodeM) : BitVec 112 := n.2.1.extractLsb' 0 48 ++ n.1
def merkleMid10 (n : NodeM) : BitVec 10 := n.2.1.extractLsb' 48 10
def mkNodeM (lo112 : BitVec 112) (mid10 : BitVec 10) (q : Fin 35) : NodeM :=
  (lo112.extractLsb' 0 64, mid10 ++ lo112.extractLsb' 64 48, q)

theorem mkNodeM_parts (n : NodeM) : mkNodeM (merkleLo112 n) (merkleMid10 n) n.2.2 = n := by
  rcases n with ⟨w0, w1, q⟩
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [mkNodeM, merkleLo112, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      Nat.zero_add, BitVec.getLsbD_append, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [mkNodeM, merkleLo112, merkleMid10, BitVec.getLsbD_append]
    by_cases h48 : i < 48
    · simp only [h48, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and,
        BitVec.getLsbD_append, show ¬ (64 + i < 64) by omega, Nat.add_sub_cancel_left, Nat.zero_add]
    · simp only [h48, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 48 < 10 by omega,
        decide_true, Bool.true_and, show 48 + (i - 48) = i by omega]

theorem merkleLo112_mkNodeM (lo112 : BitVec 112) (mid10 : BitVec 10) (q : Fin 35) :
    merkleLo112 (mkNodeM lo112 mid10 q) = lo112 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [merkleLo112, mkNodeM, BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · simp only [h64, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and, Nat.zero_add]
  · simp only [h64, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 64 < 48 by omega,
      decide_true, Bool.true_and, Nat.zero_add, BitVec.getLsbD_append,
      show 64 + (i - 64) = i by omega]

theorem merkleMid10_mkNodeM (lo112 : BitVec 112) (mid10 : BitVec 10) (q : Fin 35) :
    merkleMid10 (mkNodeM lo112 mid10 q) = mid10 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [merkleMid10, mkNodeM, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    BitVec.getLsbD_append, show ¬ (48 + i < 48) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

/-- Non-digit 122-bit value of a `NodeM`: `hi58 ++ lo64`. -/
def nodeM122 (n : NodeM) : BitVec 122 := n.2.1 ++ n.1

/-- Low 96 bits of `v122 >>> P` for a carried `auth[l][0]` or `auth[3][7]` (`P ≤ 16`). -/
def carriedLo96 (P : Nat) (n : NodeM) : BitVec 96 :=
  (nodeM122 n).extractLsb' P 96

/-- Upper `26 - P` bits of `v122 >>> P` for a carried `auth[l][0]` or `auth[3][7]`. -/
def carriedMid (P : Nat) (n : NodeM) : BitVec (26 - P) :=
  (nodeM122 n).extractLsb' (P + 96) (26 - P)

/-- Reconstruct a canonically cleared carried `NodeM` from `(lo96, mid_{26-P}, q)` by shifting left by `P`. -/
def mkCarriedNodeM (P : Nat) (lo96 : BitVec 96) (mid : BitVec (26 - P)) (q : Fin 35) : NodeM :=
  let v122 : BitVec 122 := BitVec.ofNat 122 (((mid ++ lo96).toNat) * 2 ^ P)
  (v122.extractLsb' 0 64, v122.extractLsb' 64 58, q)

theorem nodeM122_mkCarriedNodeM (P : Nat) (_hP : P ≤ 16) (lo96 : BitVec 96)
    (mid : BitVec (26 - P)) (q : Fin 35) :
    nodeM122 (mkCarriedNodeM P lo96 mid q) = BitVec.ofNat 122 ((mid ++ lo96).toNat * 2 ^ P) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [nodeM122, mkCarriedNodeM, BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · simp only [h64, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and, Nat.zero_add]
  · simp only [h64, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 64 < 58 by omega,
      decide_true, Bool.true_and, show 64 + (i - 64) = i by omega]

theorem carryTarget_mkCarriedNodeM (l : Fin 4) (lo96 : BitVec 96)
    (mid : BitVec (26 - htP l)) (q : Fin 35) :
    carryTarget l (mkCarriedNodeM (htP l) lo96 mid q) = 0 := by
  have hP := htP_le_16 l
  have hlt : (mid ++ lo96).toNat * 2 ^ htP l < 2 ^ 122 := by
    have hm : (mid ++ lo96).toNat < 2 ^ (26 - htP l + 96) := (mid ++ lo96).isLt
    have heq : 26 - htP l + 96 + htP l = 122 := by omega
    calc (mid ++ lo96).toNat * 2 ^ htP l
        < 2 ^ (26 - htP l + 96) * 2 ^ htP l := Nat.mul_lt_mul_of_pos_right hm (by positivity)
      _ = 2 ^ 122 := by rw [← pow_add, heq]
  unfold carryTarget mkCarriedNodeM
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hdvd : 2 ^ htP l ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
  rw [Nat.mod_mod_of_dvd _ hdvd]
  exact Nat.mul_mod_left _ _

theorem carriedLo96_mkCarriedNodeM (P : Nat) (hP : P ≤ 16) (lo96 : BitVec 96)
    (mid : BitVec (26 - P)) (q : Fin 35) :
    carriedLo96 P (mkCarriedNodeM P lo96 mid q) = lo96 := by
  unfold carriedLo96
  rw [nodeM122_mkCarriedNodeM P hP]
  have hlt : (mid ++ lo96).toNat * 2 ^ P < 2 ^ 122 := by
    have hm : (mid ++ lo96).toNat < 2 ^ (26 - P + 96) := (mid ++ lo96).isLt
    calc (mid ++ lo96).toNat * 2 ^ P
        < 2 ^ (26 - P + 96) * 2 ^ P := Nat.mul_lt_mul_of_pos_right hm (by positivity)
      _ = 2 ^ 122 := by rw [← pow_add]; congr 1; omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (by positivity : 0 < 2 ^ P)]
  have h96 : (mid ++ lo96).extractLsb' 0 96 = lo96 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add,
      BitVec.getLsbD_append, ↓reduceIte]
  have := congrArg BitVec.toNat h96
  simpa only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero] using this

theorem carriedMid_mkCarriedNodeM (P : Nat) (hP : P ≤ 16) (lo96 : BitVec 96)
    (mid : BitVec (26 - P)) (q : Fin 35) :
    carriedMid P (mkCarriedNodeM P lo96 mid q) = mid := by
  unfold carriedMid
  rw [nodeM122_mkCarriedNodeM P hP]
  have hlt : (mid ++ lo96).toNat * 2 ^ P < 2 ^ 122 := by
    have hm : (mid ++ lo96).toNat < 2 ^ (26 - P + 96) := (mid ++ lo96).isLt
    calc (mid ++ lo96).toNat * 2 ^ P
        < 2 ^ (26 - P + 96) * 2 ^ P := Nat.mul_lt_mul_of_pos_right hm (by positivity)
      _ = 2 ^ 122 := by rw [← pow_add]; congr 1; omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel _ (by positivity : 0 < 2 ^ P)]
  have hm : (mid ++ lo96).extractLsb' 96 (26 - P) = mid := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_append, show ¬ (96 + i < 96) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  have := congrArg BitVec.toNat hm
  simpa only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] using this

theorem mkCarriedNodeM_parts_P (P : Nat) (hP : P ≤ 16) (n : NodeM) (hcl : n.1.toNat % 2 ^ P = 0) :
    mkCarriedNodeM P (carriedLo96 P n) (carriedMid P n) n.2.2 = n := by
  have h122 : (carriedMid P n ++ carriedLo96 P n).toNat * 2 ^ P =
      (nodeM122 n).toNat := by
    have hrem : (nodeM122 n).toNat % 2 ^ P = 0 := by
      have hlo : (nodeM122 n).extractLsb' 0 64 = n.1 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [nodeM122, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
          Nat.zero_add, BitVec.getLsbD_append, ↓reduceIte]
      have hmod64 : (nodeM122 n).toNat % 2 ^ 64 = n.1.toNat := by
        have := congrArg BitVec.toNat hlo
        simpa only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero] using this
      have hdvd : 2 ^ P ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
      rw [← Nat.mod_mod_of_dvd (nodeM122 n).toNat hdvd, hmod64]
      exact hcl
    have happ : (carriedMid P n ++ carriedLo96 P n).toNat =
        (nodeM122 n).toNat / 2 ^ P := by
      have hbv : (carriedMid P n ++ carriedLo96 P n) =
          (nodeM122 n).extractLsb' P (26 - P + 96) := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [carriedMid, carriedLo96, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
          hi, decide_true, Bool.true_and]
        by_cases h96 : i < 96
        · simp only [h96, ↓reduceIte, decide_true, Bool.true_and]
        · simp only [h96, ↓reduceIte, show i - 96 < 26 - P by omega, decide_true, Bool.true_and]
          congr 1; omega
      have hto := congrArg BitVec.toNat hbv
      rw [hto, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      have hlt : (nodeM122 n).toNat / 2 ^ P < 2 ^ (26 - P + 96) := by
        apply Nat.div_lt_of_lt_mul
        rw [← pow_add, show P + (26 - P + 96) = 122 by omega]
        exact (nodeM122 n).isLt
      exact Nat.mod_eq_of_lt hlt
    rw [happ, mul_comm]
    have hdm := Nat.div_add_mod (nodeM122 n).toNat (2 ^ P)
    omega
  rcases n with ⟨w0, w1, q⟩
  unfold mkCarriedNodeM
  rw [h122]
  have hself : BitVec.ofNat 122 (nodeM122 (w0, w1, q)).toNat = nodeM122 (w0, w1, q) :=
    BitVec.eq_of_toNat_eq (by simp)
  rw [hself]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [nodeM122, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      Nat.zero_add, BitVec.getLsbD_append, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [nodeM122, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_append, show ¬ (64 + i < 64) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

theorem mkCarriedNodeM_parts (l : Fin 4) (n : NodeM) (hcl : carryTarget l n = 0) :
    mkCarriedNodeM (htP l) (carriedLo96 (htP l) n) (carriedMid (htP l) n) n.2.2 = n :=
  mkCarriedNodeM_parts_P (htP l) (by have := htP_le_16 l; omega) n hcl

/-- The gate-carried slot (`P = 16`): reconstruction of a cleared `auth[3][7]`. -/
theorem mkCarriedNodeM_parts_gc (n : NodeM) (hcl : gcTarget n = 0) :
    mkCarriedNodeM GC_BITS (carriedLo96 GC_BITS n) (carriedMid GC_BITS n) n.2.2 = n :=
  mkCarriedNodeM_parts_P GC_BITS (by decide) n hcl

theorem gcTarget_mkCarriedNodeM (lo96 : BitVec 96) (mid : BitVec (26 - GC_BITS)) (q : Fin 35) :
    gcTarget (mkCarriedNodeM GC_BITS lo96 mid q) = 0 := by
  have hlt : (mid ++ lo96).toNat * 2 ^ GC_BITS < 2 ^ 122 := by
    have hm : (mid ++ lo96).toNat < 2 ^ (26 - GC_BITS + 96) := (mid ++ lo96).isLt
    calc (mid ++ lo96).toNat * 2 ^ GC_BITS
        < 2 ^ (26 - GC_BITS + 96) * 2 ^ GC_BITS := Nat.mul_lt_mul_of_pos_right hm (by positivity)
      _ = 2 ^ 122 := by rw [← pow_add]; unfold GC_BITS; norm_num
  unfold gcTarget mkCarriedNodeM
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hdvd : 2 ^ GC_BITS ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by decide)
  rw [Nat.mod_mod_of_dvd _ hdvd]
  exact Nat.mul_mod_left _ _

/-! ### Flat Node Indexing (`136` Chain + `41` Merkle = `177` Base-35 Digits) -/

def sigChainNode (s : Sig) (i : Fin N_CHAIN) : NodeC :=
  if h0 : i.val < 4 then s.bgs0 ⟨i.val, h0⟩
  else if h1 : i.val < 20 then s.bgsHi ⟨(i.val - 4) / 4, by omega⟩ ⟨(i.val - 4) % 4, Nat.mod_lt _ (by decide)⟩
  else if h2 : i.val = 20 then s.bgs5.guard
  else if h3 : i.val < 25 then s.bgs5.edges ⟨i.val - 21, by omega⟩
  else if h4 : i.val < 45 then s.bgsLo ⟨(i.val - 25) / 4, by omega⟩ ⟨(i.val - 25) % 4, Nat.mod_lt _ (by decide)⟩
  else if h5 : i.val = 45 then s.bgsL.guard
  else if h6 : i.val < 49 then s.bgsL.edges ⟨i.val - 46, by omega⟩
  else if h7 : i.val < 72 then (s.ht ⟨0, by decide⟩).wots ⟨i.val - 49, by change i.val - 49 < 23; omega⟩
  else if h8 : i.val < 94 then (s.ht ⟨1, by decide⟩).wots ⟨i.val - 72, by change i.val - 72 < 22; omega⟩
  else if h9 : i.val < 115 then (s.ht ⟨2, by decide⟩).wots ⟨i.val - 94, by change i.val - 94 < 21; omega⟩
  else if h10 : i.val < 135 then (s.ht ⟨3, by decide⟩).wots ⟨i.val - 115, by change i.val - 115 < 20; omega⟩
  else s.uPath0

def sigMerkleNode (s : Sig) (j : Fin N_MERKLE) : NodeM :=
  if h0 : j.val < 4 then s.uPath ⟨j.val, h0⟩
  else if h1 : j.val < 14 then (s.ht ⟨0, by decide⟩).auth ⟨j.val - 4, by change j.val - 4 < 10; omega⟩
  else if h2 : j.val < 24 then (s.ht ⟨1, by decide⟩).auth ⟨j.val - 14, by change j.val - 14 < 10; omega⟩
  else if h3 : j.val < 33 then (s.ht ⟨2, by decide⟩).auth ⟨j.val - 24, by change j.val - 24 < 9; omega⟩
  else (s.ht ⟨3, by decide⟩).auth ⟨j.val - 33, by have := j.isLt; unfold N_MERKLE at this; change j.val - 33 < 8; omega⟩

def sigQuint (s : Sig) (k : Fin N_QUINTS) : Fin 35 :=
  if h : k.val < N_CHAIN then (sigChainNode s ⟨k.val, h⟩).2.2
  else
    (sigMerkleNode s ⟨k.val - N_CHAIN, by have := k.isLt; unfold N_QUINTS N_CHAIN N_MERKLE at *; omega⟩).2.2

def sigFromNodes (getC : Fin N_CHAIN → NodeC) (getM : Fin N_MERKLE → NodeM)
    (salt : Salt) (c0 : BitVec 23) (c1 : BitVec 23) (c2 : BitVec 23) (c3 : BitVec 23)
    (valid : Bool) : Sig :=
  { salt := salt
    uPath0 := getC ⟨135, by decide⟩
    uPath := fun i => getM ⟨i.val, by unfold N_MERKLE; omega⟩
    bgs0 := fun d => getC ⟨d.val, by unfold N_CHAIN; omega⟩
    bgsHi := fun r d => getC ⟨4 + 4 * r.val + d.val, by unfold N_CHAIN; omega⟩
    bgs5 := { guard := getC ⟨20, by decide⟩, edges := fun d => getC ⟨21 + d.val, by unfold N_CHAIN; omega⟩ }
    bgsLo := fun r d => getC ⟨25 + 4 * r.val + d.val, by unfold N_CHAIN; omega⟩
    bgsL := { guard := getC ⟨45, by decide⟩, edges := fun d => getC ⟨46 + d.val, by unfold N_CHAIN; omega⟩ }
    ht := fun l =>
      match l with
      | ⟨0, _⟩ => { wots := fun c => getC ⟨49 + c.val, by have h := c.isLt; change c.val < 23 at h; unfold N_CHAIN; omega⟩
                    auth := fun h => getM ⟨4 + h.val, by have hh := h.isLt; change h.val < 10 at hh; unfold N_MERKLE; omega⟩
                    ctr := c0 }
      | ⟨1, _⟩ => { wots := fun c => getC ⟨72 + c.val, by have h := c.isLt; change c.val < 22 at h; unfold N_CHAIN; omega⟩
                    auth := fun h => getM ⟨14 + h.val, by have hh := h.isLt; change h.val < 10 at hh; unfold N_MERKLE; omega⟩
                    ctr := c1 }
      | ⟨2, _⟩ => { wots := fun c => getC ⟨94 + c.val, by have h := c.isLt; change c.val < 21 at h; unfold N_CHAIN; omega⟩
                    auth := fun h => getM ⟨24 + h.val, by have hh := h.isLt; change h.val < 9 at hh; unfold N_MERKLE; omega⟩
                    ctr := c2 }
      | ⟨3, _⟩ => { wots := fun c => getC ⟨115 + c.val, by have h := c.isLt; change c.val < 20 at h; unfold N_CHAIN; omega⟩
                    auth := fun h => getM ⟨33 + h.val, by have hh := h.isLt; change h.val < 8 at hh; unfold N_MERKLE; omega⟩
                    ctr := c3 }
    validTail := valid }

theorem sigChainNode_sigFromNodes (getC : Fin N_CHAIN → NodeC) (getM : Fin N_MERKLE → NodeM)
    (salt : Salt) (c0 : BitVec 23) (c1 : BitVec 23) (c2 : BitVec 23) (c3 : BitVec 23) (v : Bool)
    (i : Fin N_CHAIN) :
    sigChainNode (sigFromNodes getC getM salt c0 c1 c2 c3 v) i = getC i := by
  unfold sigChainNode sigFromNodes; dsimp only
  by_cases h0 : i.val < 4
  · rw [dif_pos h0]
  · rw [dif_neg h0]
    by_cases h1 : i.val < 20
    · rw [dif_pos h1]; exact congrArg getC (Fin.ext (by dsimp; have := Nat.div_add_mod (i.val - 4) 4; omega))
    · rw [dif_neg h1]
      by_cases h2 : i.val = 20
      · rw [dif_pos h2]; exact congrArg getC (Fin.ext h2.symm)
      · rw [dif_neg h2]
        by_cases h3 : i.val < 25
        · rw [dif_pos h3]; exact congrArg getC (Fin.ext (by dsimp; omega))
        · rw [dif_neg h3]
          by_cases h4 : i.val < 45
          · rw [dif_pos h4]; exact congrArg getC (Fin.ext (by dsimp; have := Nat.div_add_mod (i.val - 25) 4; omega))
          · rw [dif_neg h4]
            by_cases h5 : i.val = 45
            · rw [dif_pos h5]; exact congrArg getC (Fin.ext h5.symm)
            · rw [dif_neg h5]
              by_cases h6 : i.val < 49
              · rw [dif_pos h6]; exact congrArg getC (Fin.ext (by dsimp; omega))
              · rw [dif_neg h6]
                by_cases h7 : i.val < 72
                · rw [dif_pos h7]; exact congrArg getC (Fin.ext (by dsimp; omega))
                · rw [dif_neg h7]
                  by_cases h8 : i.val < 94
                  · rw [dif_pos h8]; exact congrArg getC (Fin.ext (by dsimp; omega))
                  · rw [dif_neg h8]
                    by_cases h9 : i.val < 115
                    · rw [dif_pos h9]; exact congrArg getC (Fin.ext (by dsimp; omega))
                    · rw [dif_neg h9]
                      by_cases h10 : i.val < 135
                      · rw [dif_pos h10]; exact congrArg getC (Fin.ext (by dsimp; omega))
                      · rw [dif_neg h10]
                        exact congrArg getC (Fin.ext (by have := i.isLt; unfold N_CHAIN at this; dsimp; omega))

theorem sigMerkleNode_sigFromNodes (getC : Fin N_CHAIN → NodeC) (getM : Fin N_MERKLE → NodeM)
    (salt : Salt) (c0 : BitVec 23) (c1 : BitVec 23) (c2 : BitVec 23) (c3 : BitVec 23) (v : Bool)
    (j : Fin N_MERKLE) :
    sigMerkleNode (sigFromNodes getC getM salt c0 c1 c2 c3 v) j = getM j := by
  unfold sigMerkleNode sigFromNodes; dsimp only
  by_cases h0 : j.val < 4
  · rw [dif_pos h0]
  · rw [dif_neg h0]
    by_cases h1 : j.val < 14
    · rw [dif_pos h1]; exact congrArg getM (Fin.ext (by dsimp; omega))
    · rw [dif_neg h1]
      by_cases h2 : j.val < 24
      · rw [dif_pos h2]; exact congrArg getM (Fin.ext (by dsimp; omega))
      · rw [dif_neg h2]
        by_cases h3 : j.val < 33
        · rw [dif_pos h3]; exact congrArg getM (Fin.ext (by dsimp; omega))
        · rw [dif_neg h3]; exact congrArg getM (Fin.ext (by dsimp; omega))

theorem sigFromNodes_self (s : Sig) :
    sigFromNodes (sigChainNode s) (sigMerkleNode s) s.salt
      (s.ht ⟨0, by decide⟩).ctr (s.ht ⟨1, by decide⟩).ctr
      (s.ht ⟨2, by decide⟩).ctr (s.ht ⟨3, by decide⟩).ctr s.validTail = s := by
  cases s with
  | mk salt uPath0 uPath bgs0 bgsHi bgs5 bgsLo bgsL ht validTail =>
    unfold sigFromNodes
    congr 1
    · funext i; simp [sigMerkleNode, i.isLt]
    · funext d; simp [sigChainNode, d.isLt]
    · funext r d
      have hr := r.isLt; have hd := d.isLt
      unfold sigChainNode
      rw [dif_neg (by dsimp; omega), dif_pos (by dsimp; omega)]
      dsimp only
      have hsub : 4 + 4 * r.val + d.val - 4 = 4 * r.val + d.val := by omega
      have hdiv : (4 * r.val + d.val) / 4 = r.val := by
        rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hd, Nat.add_zero]
      have hmod : (4 * r.val + d.val) % 4 = d.val := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
      simp only [hsub, hdiv, hmod, Fin.eta]
    · cases bgs5 with
      | mk g e =>
        congr 1
        funext d
        simp [sigChainNode, show ¬ (21 + d.val < 4) by omega,
          show ¬ (21 + d.val < 20) by omega, show 21 + d.val ≠ 20 by omega,
          show 21 + d.val < 25 by omega]
    · funext r d
      have hr := r.isLt; have hd := d.isLt
      unfold sigChainNode
      rw [dif_neg (by dsimp; omega), dif_neg (by dsimp; omega), dif_neg (by dsimp; omega),
        dif_neg (by dsimp; omega), dif_pos (by dsimp; omega)]
      dsimp only
      have hsub : 25 + 4 * r.val + d.val - 25 = 4 * r.val + d.val := by omega
      have hdiv : (4 * r.val + d.val) / 4 = r.val := by
        rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hd, Nat.add_zero]
      have hmod : (4 * r.val + d.val) % 4 = d.val := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
      simp only [hsub, hdiv, hmod, Fin.eta]
    · cases bgsL with
      | mk g e =>
        congr 1
        funext d
        simp [sigChainNode, show ¬ (46 + d.val < 4) by omega,
          show ¬ (46 + d.val < 20) by omega, show 46 + d.val ≠ 20 by omega,
          show ¬ (46 + d.val < 25) by omega, show ¬ (46 + d.val < 45) by omega,
          show 46 + d.val ≠ 45 by omega, show 46 + d.val < 49 by omega]
    · funext l
      fin_cases l <;> dsimp only
      · cases h0 : ht ⟨0, by decide⟩ with
        | mk w a c =>
          congr 1
          · funext i
            have hi := i.isLt; change i.val < 23 at hi
            simp only [sigChainNode, show ¬ (49 + i.val < 4) by omega, show ¬ (49 + i.val < 20) by omega,
              show 49 + i.val ≠ 20 by omega, show ¬ (49 + i.val < 25) by omega,
              show ¬ (49 + i.val < 45) by omega, show 49 + i.val ≠ 45 by omega,
              show ¬ (49 + i.val < 49) by omega, show 49 + i.val < 72 by omega, ↓reduceDIte,
              Nat.add_sub_cancel_left, Fin.eta, h0]
          · funext i
            have hi := i.isLt; change i.val < 10 at hi
            simp only [sigMerkleNode, show ¬ (4 + i.val < 4) by omega, show 4 + i.val < 14 by omega,
              ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, h0]
      · cases h1 : ht ⟨1, by decide⟩ with
        | mk w a c =>
          congr 1
          · funext i
            have hi := i.isLt; change i.val < 22 at hi
            simp only [sigChainNode, show ¬ (72 + i.val < 4) by omega, show ¬ (72 + i.val < 20) by omega,
              show 72 + i.val ≠ 20 by omega, show ¬ (72 + i.val < 25) by omega,
              show ¬ (72 + i.val < 45) by omega, show 72 + i.val ≠ 45 by omega,
              show ¬ (72 + i.val < 49) by omega, show ¬ (72 + i.val < 72) by omega,
              show 72 + i.val < 94 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, h1]
          · funext i
            have hi := i.isLt; change i.val < 10 at hi
            simp only [sigMerkleNode, show ¬ (14 + i.val < 4) by omega, show ¬ (14 + i.val < 14) by omega,
              show 14 + i.val < 24 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, h1]
      · cases h2 : ht ⟨2, by decide⟩ with
        | mk w a c =>
          congr 1
          · funext i
            have hi := i.isLt; change i.val < 21 at hi
            simp only [sigChainNode, show ¬ (94 + i.val < 4) by omega, show ¬ (94 + i.val < 20) by omega,
              show 94 + i.val ≠ 20 by omega, show ¬ (94 + i.val < 25) by omega,
              show ¬ (94 + i.val < 45) by omega, show 94 + i.val ≠ 45 by omega,
              show ¬ (94 + i.val < 49) by omega, show ¬ (94 + i.val < 72) by omega,
              show ¬ (94 + i.val < 94) by omega, show 94 + i.val < 115 by omega, ↓reduceDIte,
              Nat.add_sub_cancel_left, Fin.eta, h2]
          · funext i
            have hi := i.isLt; change i.val < 9 at hi
            simp only [sigMerkleNode, show ¬ (24 + i.val < 4) by omega, show ¬ (24 + i.val < 14) by omega,
              show ¬ (24 + i.val < 24) by omega, show 24 + i.val < 33 by omega, ↓reduceDIte,
              Nat.add_sub_cancel_left, Fin.eta, h2]
      · cases h3 : ht ⟨3, by decide⟩ with
        | mk w a c =>
          congr 1
          · funext i
            have hi := i.isLt; change i.val < 20 at hi
            simp only [sigChainNode, show ¬ (115 + i.val < 4) by omega, show ¬ (115 + i.val < 20) by omega,
              show 115 + i.val ≠ 20 by omega, show ¬ (115 + i.val < 25) by omega,
              show ¬ (115 + i.val < 45) by omega, show 115 + i.val ≠ 45 by omega,
              show ¬ (115 + i.val < 49) by omega, show ¬ (115 + i.val < 72) by omega,
              show ¬ (115 + i.val < 94) by omega, show ¬ (115 + i.val < 115) by omega,
              show 115 + i.val < 135 by omega, ↓reduceDIte,
              Nat.add_sub_cancel_left, Fin.eta, h3]
          · funext i
            simp only [sigMerkleNode, show ¬ (33 + i.val < 4) by omega, show ¬ (33 + i.val < 14) by omega,
              show ¬ (33 + i.val < 24) by omega, show ¬ (33 + i.val < 33) by omega, ↓reduceDIte,
              Nat.add_sub_cancel_left, Fin.eta, h3]

/-! ### Counter Field: Simplex Rank of the Buckets and Mixed-Radix Remainders

The four counters travel as one number below `CTR_LIMIT = step 0 * step 1 * step 2 * step 3 * simplexCard`:
`ctrField = rem0 + U0 * (rem1 + U1 * (rem2 + U2 * (rem3 + U3 * rank)))`, where `rem_l = ctr_l % step l` and `rank`
is `Simplex.rankTotal` of the buckets `ctr_l / step l` (their simplex rank when `∑ ≤ Kq`, else `0`). The top field is
`ctrField + CTR_LIMIT * up`, with `up = (salt ++ remMid).toNat < 2^119`. The decoder peels the digits in the same
order (`topRem`, `topRank`, `topUp`), so every top field decodes to counters inside the simplex. -/

open ShrincsGolfCandidate.F5_2871.Simplex

theorem step_0 : step 0 = 65056 := rfl
theorem step_1 : step 1 = 86838 := rfl
theorem step_2 : step 2 = 69178 := rfl
theorem step_3 : step 3 = 65757 := rfl

/-- Coordinate `l` of a simplex point. -/
def bucketAt (q : Simplex4) : Fin 4 → Nat
  | ⟨0, _⟩ => q.q0
  | ⟨1, _⟩ => q.q1
  | ⟨2, _⟩ => q.q2
  | ⟨3, _⟩ => q.q3

theorem bucketAt_sum (q : Simplex4) :
    bucketAt q ⟨0, by decide⟩ + bucketAt q ⟨1, by decide⟩ + bucketAt q ⟨2, by decide⟩ +
      bucketAt q ⟨3, by decide⟩ ≤ Kq := q.bound

theorem bucketAt_le (q : Simplex4) (l : Fin 4) : bucketAt q l ≤ Kq := by
  have h := q.bound
  fin_cases l <;> simp only [bucketAt] <;> omega

/-- Counter field `rem0 + U0 * (rem1 + U1 * (rem2 + U2 * (rem3 + U3 * rank)))`, `rank = rankTotal` of the buckets. -/
def ctrField (c0 c1 c2 c3 : Nat) : Nat :=
  c0 % step 0 + step 0 * (c1 % step 1 + step 1 * (c2 % step 2 + step 2 *
    (c3 % step 3 + step 3 * rankTotal (c0 / step 0) (c1 / step 1) (c2 / step 2) (c3 / step 3))))

/-- Remainder `l` of a top field (successive division by `step 0 .. step 3`). -/
def topRem (top : Nat) : Fin 4 → Nat
  | ⟨0, _⟩ => top % step 0
  | ⟨1, _⟩ => top / step 0 % step 1
  | ⟨2, _⟩ => top / step 0 / step 1 % step 2
  | ⟨3, _⟩ => top / step 0 / step 1 / step 2 % step 3

/-- Rank digit of a top field (modulo `simplexCard`). -/
def topRank (top : Nat) : Fin simplexCard :=
  ⟨top / step 0 / step 1 / step 2 / step 3 % simplexCard, Nat.mod_lt _ (by decide)⟩

/-- Decoded counter `l` of a top field: `bucket_l * step l + rem_l`. -/
def topCtr (top : Nat) (l : Fin 4) : Nat :=
  bucketAt (unrankSimplex4 (topRank top)) l * step l + topRem top l

/-- `salt ++ remMid` part of a top field. -/
def topUp (top : Nat) : Nat := top / step 0 / step 1 / step 2 / step 3 / simplexCard

theorem topRem_lt (top : Nat) (l : Fin 4) : topRem top l < step l := by
  fin_cases l <;> exact Nat.mod_lt _ (step_pos _)

theorem topCtr_div (top : Nat) (l : Fin 4) :
    topCtr top l / step l = bucketAt (unrankSimplex4 (topRank top)) l := by
  unfold topCtr
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (step_pos l), Nat.div_eq_of_lt (topRem_lt top l), Nat.zero_add]

theorem topCtr_mod (top : Nat) (l : Fin 4) : topCtr top l % step l = topRem top l := by
  unfold topCtr
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (topRem_lt top l)]

theorem topCtr_lt (top : Nat) (l : Fin 4) : topCtr top l < 2 ^ 23 := by
  have hb := bucketAt_le (unrankSimplex4 (topRank top)) l
  have hr := topRem_lt top l
  unfold topCtr
  have hle : bucketAt (unrankSimplex4 (topRank top)) l * step l ≤ Kq * step l := Nat.mul_le_mul_right _ hb
  have hst : step l ≤ 86838 := by fin_cases l <;> decide
  have hk : Kq * step l ≤ 72 * 86838 := Nat.mul_le_mul (le_refl _) hst
  have : (72 : Nat) * 86838 + 86838 ≤ 2 ^ 23 := by decide
  omega

theorem topCtr_sum (top : Nat) :
    topCtr top ⟨0, by decide⟩ / step 0 + topCtr top ⟨1, by decide⟩ / step 1 +
      topCtr top ⟨2, by decide⟩ / step 2 + topCtr top ⟨3, by decide⟩ / step 3 ≤ Kq := by
  have h0 := topCtr_div top ⟨0, by decide⟩
  have h1 := topCtr_div top ⟨1, by decide⟩
  have h2 := topCtr_div top ⟨2, by decide⟩
  have h3 := topCtr_div top ⟨3, by decide⟩
  have hs := bucketAt_sum (unrankSimplex4 (topRank top))
  change topCtr top ⟨0, by decide⟩ / step ⟨0, by decide⟩ + topCtr top ⟨1, by decide⟩ / step ⟨1, by decide⟩ +
    topCtr top ⟨2, by decide⟩ / step ⟨2, by decide⟩ + topCtr top ⟨3, by decide⟩ / step ⟨3, by decide⟩ ≤ Kq
  rw [h0, h1, h2, h3]; exact hs

private theorem rankTotal_topCtr (top : Nat) :
    rankTotal (topCtr top ⟨0, by decide⟩ / step 0) (topCtr top ⟨1, by decide⟩ / step 1)
      (topCtr top ⟨2, by decide⟩ / step 2) (topCtr top ⟨3, by decide⟩ / step 3) = (topRank top).val := by
  rw [rankTotal_of_le (topCtr_sum top)]
  have h0 := topCtr_div top ⟨0, by decide⟩
  have h1 := topCtr_div top ⟨1, by decide⟩
  have h2 := topCtr_div top ⟨2, by decide⟩
  have h3 := topCtr_div top ⟨3, by decide⟩
  have hq : (⟨topCtr top ⟨0, by decide⟩ / step 0, topCtr top ⟨1, by decide⟩ / step 1,
      topCtr top ⟨2, by decide⟩ / step 2, topCtr top ⟨3, by decide⟩ / step 3, topCtr_sum top⟩ : Simplex4) =
      unrankSimplex4 (topRank top) := by
    generalize hu : unrankSimplex4 (topRank top) = q at h0 h1 h2 h3
    cases q with
    | mk a b c d hb =>
      simp only [bucketAt] at h0 h1 h2 h3
      simp only [Simplex4.mk.injEq]
      exact ⟨h0, h1, h2, h3⟩
  rw [hq, rank_unrankSimplex4]

/-- Re-encoding the decoded counters gives back the top field. -/
theorem ctrField_topCtr (top : Nat) :
    ctrField (topCtr top ⟨0, by decide⟩) (topCtr top ⟨1, by decide⟩) (topCtr top ⟨2, by decide⟩)
      (topCtr top ⟨3, by decide⟩) + CTR_LIMIT * topUp top = top := by
  unfold ctrField
  rw [rankTotal_topCtr]
  have m0 := topCtr_mod top ⟨0, by decide⟩
  have m1 := topCtr_mod top ⟨1, by decide⟩
  have m2 := topCtr_mod top ⟨2, by decide⟩
  have m3 := topCtr_mod top ⟨3, by decide⟩
  change topCtr top ⟨0, by decide⟩ % step ⟨0, by decide⟩ + step ⟨0, by decide⟩ *
      (topCtr top ⟨1, by decide⟩ % step ⟨1, by decide⟩ + step ⟨1, by decide⟩ *
      (topCtr top ⟨2, by decide⟩ % step ⟨2, by decide⟩ + step ⟨2, by decide⟩ *
      (topCtr top ⟨3, by decide⟩ % step ⟨3, by decide⟩ + step ⟨3, by decide⟩ * (topRank top).val))) +
      CTR_LIMIT * topUp top = top
  rw [m0, m1, m2, m3]
  show top % 65056 + 65056 * (top / 65056 % 86838 + 86838 * (top / 65056 / 86838 % 69178 + 69178 *
      (top / 65056 / 86838 / 69178 % 65757 + 65757 * (top / 65056 / 86838 / 69178 / 65757 % 1282975)))) +
      32970486588544674571996800 * (top / 65056 / 86838 / 69178 / 65757 / 1282975) = top
  omega

theorem ctrField_lt (c0 c1 c2 c3 : Nat) : ctrField c0 c1 c2 c3 < CTR_LIMIT := by
  unfold ctrField
  have hr := rankTotal_lt (c0 / step 0) (c1 / step 1) (c2 / step 2) (c3 / step 3)
  generalize rankTotal (c0 / step 0) (c1 / step 1) (c2 / step 2) (c3 / step 3) = r at hr ⊢
  change r < 1282975 at hr
  show c0 % 65056 + 65056 * (c1 % 86838 + 86838 * (c2 % 69178 + 69178 * (c3 % 65757 + 65757 * r))) <
    32970486588544674571996800
  omega

/-- Decoding an encoded counter field (inside the simplex) gives back the counters and the upper part. -/
theorem topCtr_ctrField (c0 c1 c2 c3 x : Nat)
    (hb : c0 / step 0 + c1 / step 1 + c2 / step 2 + c3 / step 3 ≤ Kq) :
    topCtr (ctrField c0 c1 c2 c3 + CTR_LIMIT * x) ⟨0, by decide⟩ = c0 ∧
    topCtr (ctrField c0 c1 c2 c3 + CTR_LIMIT * x) ⟨1, by decide⟩ = c1 ∧
    topCtr (ctrField c0 c1 c2 c3 + CTR_LIMIT * x) ⟨2, by decide⟩ = c2 ∧
    topCtr (ctrField c0 c1 c2 c3 + CTR_LIMIT * x) ⟨3, by decide⟩ = c3 ∧
    topUp (ctrField c0 c1 c2 c3 + CTR_LIMIT * x) = x := by
  have hR : rankTotal (c0 / step 0) (c1 / step 1) (c2 / step 2) (c3 / step 3) =
      (rankSimplex4 ⟨c0 / step 0, c1 / step 1, c2 / step 2, c3 / step 3, hb⟩).val := rankTotal_of_le hb
  obtain ⟨r, hr, hRr⟩ : ∃ r, r < 1282975 ∧
      (rankSimplex4 ⟨c0 / step 0, c1 / step 1, c2 / step 2, c3 / step 3, hb⟩).val = r :=
    ⟨_, (rankSimplex4 ⟨c0 / step 0, c1 / step 1, c2 / step 2, c3 / step 3, hb⟩).isLt, rfl⟩
  have hF : ctrField c0 c1 c2 c3 = c0 % 65056 + 65056 * (c1 % 86838 + 86838 * (c2 % 69178 + 69178 *
      (c3 % 65757 + 65757 * r))) := by
    unfold ctrField; rw [hR, hRr]; rfl
  have hrank : topRank (ctrField c0 c1 c2 c3 + CTR_LIMIT * x) =
      rankSimplex4 ⟨c0 / step 0, c1 / step 1, c2 / step 2, c3 / step 3, hb⟩ := by
    apply Fin.ext
    show (ctrField c0 c1 c2 c3 + 32970486588544674571996800 * x) / 65056 / 86838 / 69178 / 65757 % 1282975 = _
    rw [hRr, hF]; omega
  have hq : unrankSimplex4 (topRank (ctrField c0 c1 c2 c3 + CTR_LIMIT * x)) =
      ⟨c0 / step 0, c1 / step 1, c2 / step 2, c3 / step 3, hb⟩ := by
    rw [hrank, unrank_rankSimplex4]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show bucketAt (unrankSimplex4 (topRank (ctrField c0 c1 c2 c3 + CTR_LIMIT * x))) ⟨0, by decide⟩ *
        step ⟨0, by decide⟩ + topRem (ctrField c0 c1 c2 c3 + CTR_LIMIT * x) ⟨0, by decide⟩ = c0
    rw [hq]
    show c0 / 65056 * 65056 + (ctrField c0 c1 c2 c3 + 32970486588544674571996800 * x) % 65056 = c0
    rw [hF]; omega
  · show bucketAt (unrankSimplex4 (topRank (ctrField c0 c1 c2 c3 + CTR_LIMIT * x))) ⟨1, by decide⟩ *
        step ⟨1, by decide⟩ + topRem (ctrField c0 c1 c2 c3 + CTR_LIMIT * x) ⟨1, by decide⟩ = c1
    rw [hq]
    show c1 / 86838 * 86838 + (ctrField c0 c1 c2 c3 + 32970486588544674571996800 * x) / 65056 % 86838 = c1
    rw [hF]; omega
  · show bucketAt (unrankSimplex4 (topRank (ctrField c0 c1 c2 c3 + CTR_LIMIT * x))) ⟨2, by decide⟩ *
        step ⟨2, by decide⟩ + topRem (ctrField c0 c1 c2 c3 + CTR_LIMIT * x) ⟨2, by decide⟩ = c2
    rw [hq]
    show c2 / 69178 * 69178 + (ctrField c0 c1 c2 c3 + 32970486588544674571996800 * x) / 65056 / 86838 % 69178 = c2
    rw [hF]; omega
  · show bucketAt (unrankSimplex4 (topRank (ctrField c0 c1 c2 c3 + CTR_LIMIT * x))) ⟨3, by decide⟩ *
        step ⟨3, by decide⟩ + topRem (ctrField c0 c1 c2 c3 + CTR_LIMIT * x) ⟨3, by decide⟩ = c3
    rw [hq]
    show c3 / 65757 * 65757 +
      (ctrField c0 c1 c2 c3 + 32970486588544674571996800 * x) / 65056 / 86838 / 69178 % 65757 = c3
    rw [hF]; omega
  · show (ctrField c0 c1 c2 c3 + 32970486588544674571996800 * x) / 65056 / 86838 / 69178 / 65757 / 1282975 = x
    rw [hF]; omega

/-- The counter field is injective on counters inside the simplex. -/
theorem ctrField_inj {c0 c1 c2 c3 d0 d1 d2 d3 : Nat}
    (hc : c0 / step 0 + c1 / step 1 + c2 / step 2 + c3 / step 3 ≤ Kq)
    (hd : d0 / step 0 + d1 / step 1 + d2 / step 2 + d3 / step 3 ≤ Kq)
    (h : ctrField c0 c1 c2 c3 = ctrField d0 d1 d2 d3) :
    c0 = d0 ∧ c1 = d1 ∧ c2 = d2 ∧ c3 = d3 := by
  obtain ⟨hc0, hc1, hc2, hc3, -⟩ := topCtr_ctrField c0 c1 c2 c3 0 hc
  obtain ⟨hd0, hd1, hd2, hd3, -⟩ := topCtr_ctrField d0 d1 d2 d3 0 hd
  rw [h] at hc0 hc1 hc2 hc3
  exact ⟨hc0.symm.trans hd0, hc1.symm.trans hd1, hc2.symm.trans hd2, hc3.symm.trans hd3⟩

/-! ### Exact 2,843-Byte Wire Encoder & Decoder (10 Fixed-Width Merkle Regions) -/

def encodeMerkleLo (getM : Fin N_MERKLE → NodeM) : BitVec 4512 :=
  let mU  : BitVec 448  := packChunks 112 4 (fun k => merkleLo112 (getM ⟨k.val, by unfold N_MERKLE; omega⟩))
  let m0c : BitVec 96   := carriedLo96 15 (getM ⟨4, by decide⟩)
  let m0u : BitVec 1008 := packChunks 112 9 (fun k => merkleLo112 (getM ⟨5 + k.val, by unfold N_MERKLE; omega⟩))
  let m1c : BitVec 96   := carriedLo96 15 (getM ⟨14, by decide⟩)
  let m1u : BitVec 1008 := packChunks 112 9 (fun k => merkleLo112 (getM ⟨15 + k.val, by unfold N_MERKLE; omega⟩))
  let m2c : BitVec 96   := carriedLo96 15 (getM ⟨24, by decide⟩)
  let m2u : BitVec 896  := packChunks 112 8 (fun k => merkleLo112 (getM ⟨25 + k.val, by unfold N_MERKLE; omega⟩))
  let m3c : BitVec 96   := carriedLo96 15 (getM ⟨33, by decide⟩)
  let m3u : BitVec 672  := packChunks 112 6 (fun k => merkleLo112 (getM ⟨34 + k.val, by unfold N_MERKLE; omega⟩))
  let m4c : BitVec 96   := carriedLo96 GC_BITS (getM ⟨40, by decide⟩)
  ((((((((m4c ++ m3u) ++ m3c) ++ m2u) ++ m2c) ++ m1u) ++ m1c) ++ m0u) ++ m0c) ++ mU

def encodeMerkleMid (getM : Fin N_MERKLE → NodeM) : BitVec 414 :=
  let mmU  : BitVec 40 := packChunks 10 4 (fun k => merkleMid10 (getM ⟨k.val, by unfold N_MERKLE; omega⟩))
  let mm0c : BitVec 11 := carriedMid 15 (getM ⟨4, by decide⟩)
  let mm0u : BitVec 90 := packChunks 10 9 (fun k => merkleMid10 (getM ⟨5 + k.val, by unfold N_MERKLE; omega⟩))
  let mm1c : BitVec 11 := carriedMid 15 (getM ⟨14, by decide⟩)
  let mm1u : BitVec 90 := packChunks 10 9 (fun k => merkleMid10 (getM ⟨15 + k.val, by unfold N_MERKLE; omega⟩))
  let mm2c : BitVec 11 := carriedMid 15 (getM ⟨24, by decide⟩)
  let mm2u : BitVec 80 := packChunks 10 8 (fun k => merkleMid10 (getM ⟨25 + k.val, by unfold N_MERKLE; omega⟩))
  let mm3c : BitVec 11 := carriedMid 15 (getM ⟨33, by decide⟩)
  let mm3u : BitVec 60 := packChunks 10 6 (fun k => merkleMid10 (getM ⟨34 + k.val, by unfold N_MERKLE; omega⟩))
  let mm4c : BitVec 10 := carriedMid GC_BITS (getM ⟨40, by decide⟩)
  ((((((((mm4c ++ mm3u) ++ mm3c) ++ mm2u) ++ mm2c) ++ mm1u) ++ mm1c) ++ mm0u) ++ mm0c) ++ mmU

def decodeMerkleNode (merkleLo : BitVec 4512) (mMid : BitVec 414) (q : Fin N_MERKLE → Fin 35)
    (j : Fin N_MERKLE) : NodeM :=
  if _h0 : j.val < 4 then
    mkNodeM ((merkleLo.extractLsb' 0 448).extractLsb' (112 * j.val) 112)
            ((mMid.extractLsb' 0 40).extractLsb' (10 * j.val) 10) (q j)
  else if _h1 : j.val = 4 then
    mkCarriedNodeM 15 (merkleLo.extractLsb' 448 96) (mMid.extractLsb' 40 11) (q j)
  else if _h2 : j.val < 14 then
    mkNodeM ((merkleLo.extractLsb' 544 1008).extractLsb' (112 * (j.val - 5)) 112)
            ((mMid.extractLsb' 51 90).extractLsb' (10 * (j.val - 5)) 10) (q j)
  else if _h3 : j.val = 14 then
    mkCarriedNodeM 15 (merkleLo.extractLsb' 1552 96) (mMid.extractLsb' 141 11) (q j)
  else if _h4 : j.val < 24 then
    mkNodeM ((merkleLo.extractLsb' 1648 1008).extractLsb' (112 * (j.val - 15)) 112)
            ((mMid.extractLsb' 152 90).extractLsb' (10 * (j.val - 15)) 10) (q j)
  else if _h5 : j.val = 24 then
    mkCarriedNodeM 15 (merkleLo.extractLsb' 2656 96) (mMid.extractLsb' 242 11) (q j)
  else if _h6 : j.val < 33 then
    mkNodeM ((merkleLo.extractLsb' 2752 896).extractLsb' (112 * (j.val - 25)) 112)
            ((mMid.extractLsb' 253 80).extractLsb' (10 * (j.val - 25)) 10) (q j)
  else if _h7 : j.val = 33 then
    mkCarriedNodeM 15 (merkleLo.extractLsb' 3648 96) (mMid.extractLsb' 333 11) (q j)
  else if _h8 : j.val < 40 then
    mkNodeM ((merkleLo.extractLsb' 3744 672).extractLsb' (112 * (j.val - 34)) 112)
            ((mMid.extractLsb' 344 60).extractLsb' (10 * (j.val - 34)) 10) (q j)
  else
    mkCarriedNodeM GC_BITS (merkleLo.extractLsb' 4416 96) (mMid.extractLsb' 404 10) (q j)

def encodeSig (s : Sig) : Bytes SIG_BYTES :=
  let chainLo : BitVec 16320 := packChunks 120 N_CHAIN (fun i => chainLo120 (sigChainNode s i))
  let merkleLo : BitVec 4512 := encodeMerkleLo (sigMerkleNode s)
  let allMid : BitVec 822 :=
    encodeMerkleMid (sigMerkleNode s) ++ packChunks 3 N_CHAIN (fun i => chainMid3 (sigChainNode s i))
  let midLo : BitVec 800 := allMid.extractLsb' 0 800
  let remMid : BitVec 22 := allMid.extractLsb' 800 22
  let topNat : Nat :=
    ctrField (s.ht ⟨0, by decide⟩).ctr.toNat (s.ht ⟨1, by decide⟩).ctr.toNat (s.ht ⟨2, by decide⟩).ctr.toNat
      (s.ht ⟨3, by decide⟩).ctr.toNat + CTR_LIMIT * (s.salt ++ remMid).toNat
  let tail1112 : BitVec 1112 := BitVec.ofNat 1112 (pack5Nat N_QUINTS (sigQuint s) + 35 ^ N_QUINTS * topNat)
  ((tail1112 ++ midLo) ++ merkleLo) ++ chainLo

private def decodeSigParts (chainLo : BitVec 16320) (merkleLo : BitVec 4512)
    (midLo : BitVec 800) (tail1112 : BitVec 1112) : Sig :=
  let tailNat : Nat := tail1112.toNat
  let valid : Bool := decide (tailNat < TAIL_LIMIT)
  let qNat : Nat := tailNat % 35 ^ N_QUINTS
  let topNat : Nat := tailNat / 35 ^ N_QUINTS
  let upBits : BitVec 119 := BitVec.ofNat 119 (topUp topNat)
  let remMid : BitVec 22 := upBits.extractLsb' 0 22
  let salt : Salt := upBits.extractLsb' 22 97
  let allMid : BitVec 822 := remMid ++ midLo
  let cMid : BitVec 408 := allMid.extractLsb' 0 408
  let mMid : BitVec 414 := allMid.extractLsb' 408 414
  let getC (i : Fin N_CHAIN) : NodeC :=
    mkNodeC (chainLo.extractLsb' (120 * i.val) 120)
            (cMid.extractLsb' (3 * i.val) 3)
            ⟨(qNat / 35 ^ i.val) % 35, Nat.mod_lt _ (by decide)⟩
  let getM : Fin N_MERKLE → NodeM :=
    decodeMerkleNode merkleLo mMid (fun j => ⟨(qNat / 35 ^ (N_CHAIN + j.val)) % 35, Nat.mod_lt _ (by decide)⟩)
  sigFromNodes getC getM salt
    (BitVec.ofNat 23 (topCtr topNat ⟨0, by decide⟩)) (BitVec.ofNat 23 (topCtr topNat ⟨1, by decide⟩))
    (BitVec.ofNat 23 (topCtr topNat ⟨2, by decide⟩)) (BitVec.ofNat 23 (topCtr topNat ⟨3, by decide⟩)) valid

def decodeSig (raw : Bytes SIG_BYTES) : Sig :=
  decodeSigParts (raw.extractLsb' 0 16320) (raw.extractLsb' 16320 4512)
    (raw.extractLsb' 20832 800) (raw.extractLsb' 21632 1112)

/-! ### Helper Slice Lemmas for Clean Round-Trip Proofs -/

private theorem extract_append_lo {a b : Nat} (hi : BitVec b) (lo : BitVec a) :
    (hi ++ lo).extractLsb' 0 a = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_extractLsb', hi', decide_true, Bool.true_and, Nat.zero_add,
    BitVec.getLsbD_append, ↓reduceIte]

private theorem extract_append_hi {a b : Nat} (hi : BitVec b) (lo : BitVec a) :
    (hi ++ lo).extractLsb' a b = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_extractLsb', hi', decide_true, Bool.true_and,
    BitVec.getLsbD_append, show ¬ (a + i < a) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem extract_append_shift {a b s w : Nat} (hi : BitVec b) (lo : BitVec a) (hs : a ≤ s) :
    (hi ++ lo).extractLsb' s w = hi.extractLsb' (s - a) w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_extractLsb', hi', decide_true, Bool.true_and,
    BitVec.getLsbD_append, show ¬ (s + i < a) by omega, ↓reduceIte]
  congr 1; omega

private theorem append_extract_split (a b : Nat) (x : BitVec (b + a)) :
    x.extractLsb' a b ++ x.extractLsb' 0 a = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append]
  by_cases ha : i < a
  · simp only [ha, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and, Nat.zero_add]
  · simp only [ha, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - a < b by omega,
      decide_true, Bool.true_and, show a + (i - a) = i by omega]

private theorem append_extract_cat {n : Nat} (a b c : Nat) (x : BitVec n) :
    x.extractLsb' (a + b) c ++ x.extractLsb' a b = x.extractLsb' a (c + b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append]
  by_cases hb : i < b
  · simp only [hb, ↓reduceIte, BitVec.getLsbD_extractLsb', show i < c + b by omega,
      decide_true, Bool.true_and]
  · simp only [hb, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - b < c by omega,
      show i < c + b by omega, decide_true, Bool.true_and, show a + b + (i - b) = a + i by omega]

private theorem extractLsb'_self {n : Nat} (x : BitVec n) : x.extractLsb' 0 n = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]

/-! ### Merkle Region Round-Trip Lemmas -/

private theorem decodeMerkleNode_encode (getM : Fin N_MERKLE → NodeM)
    (hc0 : carryTarget ⟨0, by decide⟩ (getM ⟨4, by decide⟩) = 0)
    (hc1 : carryTarget ⟨1, by decide⟩ (getM ⟨14, by decide⟩) = 0)
    (hc2 : carryTarget ⟨2, by decide⟩ (getM ⟨24, by decide⟩) = 0)
    (hc3 : carryTarget ⟨3, by decide⟩ (getM ⟨33, by decide⟩) = 0)
    (hc4 : gcTarget (getM ⟨40, by decide⟩) = 0)
    (j : Fin N_MERKLE) :
    decodeMerkleNode (encodeMerkleLo getM) (encodeMerkleMid getM) (fun k => (getM k).2.2) j = getM j := by
  unfold decodeMerkleNode encodeMerkleLo encodeMerkleMid
  dsimp only
  by_cases h0 : j.val < 4
  · rw [dif_pos h0, extract_append_lo, extract_append_lo]
    rw [extractChunk_packChunks (w := 112) (k := 4) _ ⟨j.val, h0⟩,
        extractChunk_packChunks (w := 10) (k := 4) _ ⟨j.val, h0⟩, mkNodeM_parts]
  · rw [dif_neg h0]
    by_cases h1 : j.val = 4
    · rw [dif_pos h1, extract_append_shift _ _ (by decide), extract_append_lo,
          extract_append_shift _ _ (by decide), extract_append_lo]
      have hj : j = ⟨4, by decide⟩ := Fin.ext h1
      subst hj; exact mkCarriedNodeM_parts ⟨0, by decide⟩ _ hc0
    · rw [dif_neg h1]
      by_cases h2 : j.val < 14
      · rw [dif_pos h2]
        rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
        rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
        rw [extractChunk_packChunks (w := 112) (k := 9) _ ⟨j.val - 5, by omega⟩,
            extractChunk_packChunks (w := 10) (k := 9) _ ⟨j.val - 5, by omega⟩]
        have hj : (⟨5 + (j.val - 5), by omega⟩ : Fin N_MERKLE) = j := Fin.ext (by dsimp; omega)
        rw [hj, mkNodeM_parts]
      · rw [dif_neg h2]
        by_cases h3 : j.val = 14
        · rw [dif_pos h3]
          rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
              extract_append_shift _ _ (by decide), extract_append_lo]
          rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
              extract_append_shift _ _ (by decide), extract_append_lo]
          have hj : j = ⟨14, by decide⟩ := Fin.ext h3
          subst hj; exact mkCarriedNodeM_parts ⟨1, by decide⟩ _ hc1
        · rw [dif_neg h3]
          by_cases h4 : j.val < 24
          · rw [dif_pos h4]
            rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
            rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
            rw [extractChunk_packChunks (w := 112) (k := 9) _ ⟨j.val - 15, by omega⟩,
                extractChunk_packChunks (w := 10) (k := 9) _ ⟨j.val - 15, by omega⟩]
            have hj : (⟨15 + (j.val - 15), by omega⟩ : Fin N_MERKLE) = j := Fin.ext (by dsimp; omega)
            rw [hj, mkNodeM_parts]
          · rw [dif_neg h4]
            by_cases h5 : j.val = 24
            · rw [dif_pos h5]
              rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                  extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                  extract_append_shift _ _ (by decide), extract_append_lo]
              rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                  extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                  extract_append_shift _ _ (by decide), extract_append_lo]
              have hj : j = ⟨24, by decide⟩ := Fin.ext h5
              subst hj; exact mkCarriedNodeM_parts ⟨2, by decide⟩ _ hc2
            · rw [dif_neg h5]
              by_cases h6 : j.val < 33
              · rw [dif_pos h6]
                rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                    extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                    extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
                rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                    extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                    extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
                rw [extractChunk_packChunks (w := 112) (k := 8) _ ⟨j.val - 25, by omega⟩,
                    extractChunk_packChunks (w := 10) (k := 8) _ ⟨j.val - 25, by omega⟩]
                have hj : (⟨25 + (j.val - 25), by omega⟩ : Fin N_MERKLE) = j := Fin.ext (by dsimp; omega)
                rw [hj, mkNodeM_parts]
              · rw [dif_neg h6]
                by_cases h7 : j.val = 33
                · rw [dif_pos h7]
                  rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                      extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                      extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                      extract_append_shift _ _ (by decide), extract_append_lo]
                  rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                      extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                      extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                      extract_append_shift _ _ (by decide), extract_append_lo]
                  have hj : j = ⟨33, by decide⟩ := Fin.ext h7
                  subst hj; exact mkCarriedNodeM_parts ⟨3, by decide⟩ _ hc3
                · rw [dif_neg h7]
                  by_cases h8 : j.val < 40
                  · rw [dif_pos h8]
                    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_lo]
                    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_lo]
                    have hlt6 : j.val - 34 < 6 := by omega
                    rw [extractChunk_packChunks (w := 112) (k := 6) _ ⟨j.val - 34, hlt6⟩,
                        extractChunk_packChunks (w := 10) (k := 6) _ ⟨j.val - 34, hlt6⟩]
                    have hj : (⟨34 + (j.val - 34), by omega⟩ : Fin N_MERKLE) = j := Fin.ext (by dsimp; omega)
                    rw [hj, mkNodeM_parts]
                  · rw [dif_neg h8]
                    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_hi]
                    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_hi]
                    have hj : j = ⟨40, by decide⟩ :=
                      Fin.ext (by show j.val = 40; have := j.isLt; unfold N_MERKLE at this; omega)
                    subst hj; exact mkCarriedNodeM_parts_gc _ hc4

private theorem encodeMerkleLo_decode (merkleLo : BitVec 4512) (mMid : BitVec 414) (q : Fin N_MERKLE → Fin 35) :
    encodeMerkleLo (decodeMerkleNode merkleLo mMid q) = merkleLo := by
  unfold encodeMerkleLo
  have hU : packChunks 112 4 (fun k => merkleLo112 (decodeMerkleNode merkleLo mMid q ⟨k.val, by unfold N_MERKLE; omega⟩)) =
      merkleLo.extractLsb' 0 448 := by
    have hf : (fun k : Fin 4 => merkleLo112 (decodeMerkleNode merkleLo mMid q ⟨k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 4 => (merkleLo.extractLsb' 0 448).extractLsb' (112 * k.val) 112) := by
      funext k; simp only [decodeMerkleNode, k.isLt, ↓reduceDIte, merkleLo112_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h0c : carriedLo96 15 (decodeMerkleNode merkleLo mMid q ⟨4, by decide⟩) =
      merkleLo.extractLsb' 448 96 := by
    simp only [decodeMerkleNode, show ¬ (4 < 4) by decide, ↓reduceDIte]
    exact carriedLo96_mkCarriedNodeM 15 (by decide) _ _ _
  have h0u : packChunks 112 9 (fun k => merkleLo112 (decodeMerkleNode merkleLo mMid q ⟨5 + k.val, by unfold N_MERKLE; omega⟩)) =
      merkleLo.extractLsb' 544 1008 := by
    have hf : (fun k : Fin 9 => merkleLo112 (decodeMerkleNode merkleLo mMid q ⟨5 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 9 => (merkleLo.extractLsb' 544 1008).extractLsb' (112 * k.val) 112) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (5 + k.val < 4) by omega, show 5 + k.val ≠ 4 by omega,
        show 5 + k.val < 14 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleLo112_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h1c : carriedLo96 15 (decodeMerkleNode merkleLo mMid q ⟨14, by decide⟩) =
      merkleLo.extractLsb' 1552 96 := by
    simp only [decodeMerkleNode, show ¬ (14 < 4) by decide, show (14 : Nat) ≠ 4 by decide,
      show ¬ (14 < 14) by decide, ↓reduceDIte]
    exact carriedLo96_mkCarriedNodeM 15 (by decide) _ _ _
  have h1u : packChunks 112 9 (fun k => merkleLo112 (decodeMerkleNode merkleLo mMid q ⟨15 + k.val, by unfold N_MERKLE; omega⟩)) =
      merkleLo.extractLsb' 1648 1008 := by
    have hf : (fun k : Fin 9 => merkleLo112 (decodeMerkleNode merkleLo mMid q ⟨15 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 9 => (merkleLo.extractLsb' 1648 1008).extractLsb' (112 * k.val) 112) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (15 + k.val < 4) by omega, show 15 + k.val ≠ 4 by omega,
        show ¬ (15 + k.val < 14) by omega, show 15 + k.val ≠ 14 by omega,
        show 15 + k.val < 24 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleLo112_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h2c : carriedLo96 15 (decodeMerkleNode merkleLo mMid q ⟨24, by decide⟩) =
      merkleLo.extractLsb' 2656 96 := by
    simp only [decodeMerkleNode, show ¬ (24 < 4) by decide, show (24 : Nat) ≠ 4 by decide,
      show ¬ (24 < 14) by decide, show (24 : Nat) ≠ 14 by decide, show ¬ (24 < 24) by decide, ↓reduceDIte]
    exact carriedLo96_mkCarriedNodeM 15 (by decide) _ _ _
  have h2u : packChunks 112 8 (fun k => merkleLo112 (decodeMerkleNode merkleLo mMid q ⟨25 + k.val, by unfold N_MERKLE; omega⟩)) =
      merkleLo.extractLsb' 2752 896 := by
    have hf : (fun k : Fin 8 => merkleLo112 (decodeMerkleNode merkleLo mMid q ⟨25 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 8 => (merkleLo.extractLsb' 2752 896).extractLsb' (112 * k.val) 112) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (25 + k.val < 4) by omega, show 25 + k.val ≠ 4 by omega,
        show ¬ (25 + k.val < 14) by omega, show 25 + k.val ≠ 14 by omega,
        show ¬ (25 + k.val < 24) by omega, show 25 + k.val ≠ 24 by omega,
        show 25 + k.val < 33 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleLo112_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h3c : carriedLo96 15 (decodeMerkleNode merkleLo mMid q ⟨33, by decide⟩) =
      merkleLo.extractLsb' 3648 96 := by
    simp only [decodeMerkleNode, show ¬ (33 < 4) by decide, show (33 : Nat) ≠ 4 by decide,
      show ¬ (33 < 14) by decide, show (33 : Nat) ≠ 14 by decide, show ¬ (33 < 24) by decide,
      show (33 : Nat) ≠ 24 by decide, show ¬ (33 < 33) by decide, ↓reduceDIte]
    exact carriedLo96_mkCarriedNodeM 15 (by decide) _ _ _
  have h3u : packChunks 112 6 (fun k => merkleLo112 (decodeMerkleNode merkleLo mMid q ⟨34 + k.val, by unfold N_MERKLE; omega⟩)) =
      merkleLo.extractLsb' 3744 672 := by
    have hf : (fun k : Fin 6 => merkleLo112 (decodeMerkleNode merkleLo mMid q ⟨34 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 6 => (merkleLo.extractLsb' 3744 672).extractLsb' (112 * k.val) 112) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (34 + k.val < 4) by omega, show 34 + k.val ≠ 4 by omega,
        show ¬ (34 + k.val < 14) by omega, show 34 + k.val ≠ 14 by omega,
        show ¬ (34 + k.val < 24) by omega, show 34 + k.val ≠ 24 by omega,
        show ¬ (34 + k.val < 33) by omega, show 34 + k.val ≠ 33 by omega,
        show 34 + k.val < 40 by omega,
        ↓reduceDIte, Nat.add_sub_cancel_left, merkleLo112_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h4c : carriedLo96 GC_BITS (decodeMerkleNode merkleLo mMid q ⟨40, by decide⟩) =
      merkleLo.extractLsb' 4416 96 := by
    simp only [decodeMerkleNode, show ¬ (40 < 4) by decide, show (40 : Nat) ≠ 4 by decide,
      show ¬ (40 < 14) by decide, show (40 : Nat) ≠ 14 by decide, show ¬ (40 < 24) by decide,
      show (40 : Nat) ≠ 24 by decide, show ¬ (40 < 33) by decide, show (40 : Nat) ≠ 33 by decide,
      show ¬ (40 < 40) by decide, ↓reduceDIte]
    exact carriedLo96_mkCarriedNodeM GC_BITS (by decide) _ _ _
  dsimp only
  rw [hU, h0c, h0u, h1c, h1u, h2c, h2u, h3c, h3u, h4c]
  rw [append_extract_cat 3744 672 96 merkleLo,
      append_extract_cat 3648 96 (96 + 672) merkleLo,
      append_extract_cat 2752 896 (96 + 672 + 96) merkleLo,
      append_extract_cat 2656 96 (96 + 672 + 96 + 896) merkleLo,
      append_extract_cat 1648 1008 (96 + 672 + 96 + 896 + 96) merkleLo,
      append_extract_cat 1552 96 (96 + 672 + 96 + 896 + 96 + 1008) merkleLo,
      append_extract_cat 544 1008 (96 + 672 + 96 + 896 + 96 + 1008 + 96) merkleLo,
      append_extract_cat 448 96 (96 + 672 + 96 + 896 + 96 + 1008 + 96 + 1008) merkleLo,
      append_extract_cat 0 448 (96 + 672 + 96 + 896 + 96 + 1008 + 96 + 1008 + 96) merkleLo]
  exact extractLsb'_self merkleLo

private theorem encodeMerkleMid_decode (merkleLo : BitVec 4512) (mMid : BitVec 414) (q : Fin N_MERKLE → Fin 35) :
    encodeMerkleMid (decodeMerkleNode merkleLo mMid q) = mMid := by
  unfold encodeMerkleMid
  have hU : packChunks 10 4 (fun k => merkleMid10 (decodeMerkleNode merkleLo mMid q ⟨k.val, by unfold N_MERKLE; omega⟩)) =
      mMid.extractLsb' 0 40 := by
    have hf : (fun k : Fin 4 => merkleMid10 (decodeMerkleNode merkleLo mMid q ⟨k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 4 => (mMid.extractLsb' 0 40).extractLsb' (10 * k.val) 10) := by
      funext k; simp only [decodeMerkleNode, k.isLt, ↓reduceDIte, merkleMid10_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h0c : carriedMid 15 (decodeMerkleNode merkleLo mMid q ⟨4, by decide⟩) =
      mMid.extractLsb' 40 11 := by
    simp only [decodeMerkleNode, show ¬ (4 < 4) by decide, ↓reduceDIte]
    exact carriedMid_mkCarriedNodeM 15 (by decide) _ _ _
  have h0u : packChunks 10 9 (fun k => merkleMid10 (decodeMerkleNode merkleLo mMid q ⟨5 + k.val, by unfold N_MERKLE; omega⟩)) =
      mMid.extractLsb' 51 90 := by
    have hf : (fun k : Fin 9 => merkleMid10 (decodeMerkleNode merkleLo mMid q ⟨5 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 9 => (mMid.extractLsb' 51 90).extractLsb' (10 * k.val) 10) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (5 + k.val < 4) by omega, show 5 + k.val ≠ 4 by omega,
        show 5 + k.val < 14 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleMid10_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h1c : carriedMid 15 (decodeMerkleNode merkleLo mMid q ⟨14, by decide⟩) =
      mMid.extractLsb' 141 11 := by
    simp only [decodeMerkleNode, show ¬ (14 < 4) by decide, show (14 : Nat) ≠ 4 by decide,
      show ¬ (14 < 14) by decide, ↓reduceDIte]
    exact carriedMid_mkCarriedNodeM 15 (by decide) _ _ _
  have h1u : packChunks 10 9 (fun k => merkleMid10 (decodeMerkleNode merkleLo mMid q ⟨15 + k.val, by unfold N_MERKLE; omega⟩)) =
      mMid.extractLsb' 152 90 := by
    have hf : (fun k : Fin 9 => merkleMid10 (decodeMerkleNode merkleLo mMid q ⟨15 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 9 => (mMid.extractLsb' 152 90).extractLsb' (10 * k.val) 10) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (15 + k.val < 4) by omega, show 15 + k.val ≠ 4 by omega,
        show ¬ (15 + k.val < 14) by omega, show 15 + k.val ≠ 14 by omega,
        show 15 + k.val < 24 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleMid10_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h2c : carriedMid 15 (decodeMerkleNode merkleLo mMid q ⟨24, by decide⟩) =
      mMid.extractLsb' 242 11 := by
    simp only [decodeMerkleNode, show ¬ (24 < 4) by decide, show (24 : Nat) ≠ 4 by decide,
      show ¬ (24 < 14) by decide, show (24 : Nat) ≠ 14 by decide, show ¬ (24 < 24) by decide, ↓reduceDIte]
    exact carriedMid_mkCarriedNodeM 15 (by decide) _ _ _
  have h2u : packChunks 10 8 (fun k => merkleMid10 (decodeMerkleNode merkleLo mMid q ⟨25 + k.val, by unfold N_MERKLE; omega⟩)) =
      mMid.extractLsb' 253 80 := by
    have hf : (fun k : Fin 8 => merkleMid10 (decodeMerkleNode merkleLo mMid q ⟨25 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 8 => (mMid.extractLsb' 253 80).extractLsb' (10 * k.val) 10) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (25 + k.val < 4) by omega, show 25 + k.val ≠ 4 by omega,
        show ¬ (25 + k.val < 14) by omega, show 25 + k.val ≠ 14 by omega,
        show ¬ (25 + k.val < 24) by omega, show 25 + k.val ≠ 24 by omega,
        show 25 + k.val < 33 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleMid10_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h3c : carriedMid 15 (decodeMerkleNode merkleLo mMid q ⟨33, by decide⟩) =
      mMid.extractLsb' 333 11 := by
    simp only [decodeMerkleNode, show ¬ (33 < 4) by decide, show (33 : Nat) ≠ 4 by decide,
      show ¬ (33 < 14) by decide, show (33 : Nat) ≠ 14 by decide, show ¬ (33 < 24) by decide,
      show (33 : Nat) ≠ 24 by decide, show ¬ (33 < 33) by decide, ↓reduceDIte]
    exact carriedMid_mkCarriedNodeM 15 (by decide) _ _ _
  have h3u : packChunks 10 6 (fun k => merkleMid10 (decodeMerkleNode merkleLo mMid q ⟨34 + k.val, by unfold N_MERKLE; omega⟩)) =
      mMid.extractLsb' 344 60 := by
    have hf : (fun k : Fin 6 => merkleMid10 (decodeMerkleNode merkleLo mMid q ⟨34 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 6 => (mMid.extractLsb' 344 60).extractLsb' (10 * k.val) 10) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (34 + k.val < 4) by omega, show 34 + k.val ≠ 4 by omega,
        show ¬ (34 + k.val < 14) by omega, show 34 + k.val ≠ 14 by omega,
        show ¬ (34 + k.val < 24) by omega, show 34 + k.val ≠ 24 by omega,
        show ¬ (34 + k.val < 33) by omega, show 34 + k.val ≠ 33 by omega,
        show 34 + k.val < 40 by omega,
        ↓reduceDIte, Nat.add_sub_cancel_left, merkleMid10_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h4c : carriedMid GC_BITS (decodeMerkleNode merkleLo mMid q ⟨40, by decide⟩) =
      mMid.extractLsb' 404 10 := by
    simp only [decodeMerkleNode, show ¬ (40 < 4) by decide, show (40 : Nat) ≠ 4 by decide,
      show ¬ (40 < 14) by decide, show (40 : Nat) ≠ 14 by decide, show ¬ (40 < 24) by decide,
      show (40 : Nat) ≠ 24 by decide, show ¬ (40 < 33) by decide, show (40 : Nat) ≠ 33 by decide,
      show ¬ (40 < 40) by decide, ↓reduceDIte]
    exact carriedMid_mkCarriedNodeM GC_BITS (by decide) _ _ _
  dsimp only
  rw [hU, h0c, h0u, h1c, h1u, h2c, h2u, h3c, h3u, h4c]
  rw [append_extract_cat 344 60 10 mMid,
      append_extract_cat 333 11 (10 + 60) mMid,
      append_extract_cat 253 80 (10 + 60 + 11) mMid,
      append_extract_cat 242 11 (10 + 60 + 11 + 80) mMid,
      append_extract_cat 152 90 (10 + 60 + 11 + 80 + 11) mMid,
      append_extract_cat 141 11 (10 + 60 + 11 + 80 + 11 + 90) mMid,
      append_extract_cat 51 90 (10 + 60 + 11 + 80 + 11 + 90 + 11) mMid,
      append_extract_cat 40 11 (10 + 60 + 11 + 80 + 11 + 90 + 11 + 90) mMid,
      append_extract_cat 0 40 (10 + 60 + 11 + 80 + 11 + 90 + 11 + 90 + 11) mMid]
  exact extractLsb'_self mMid

private theorem decodeMerkleNode_quint (merkleLo : BitVec 4512) (mMid : BitVec 414)
    (q : Fin N_MERKLE → Fin 35) (j : Fin N_MERKLE) :
    (decodeMerkleNode merkleLo mMid q j).2.2 = q j := by
  unfold decodeMerkleNode
  repeat' (split_ifs <;> try rfl)

/-! ### Main Wire Codec Theorems & Global `WireCodec` Instance -/

theorem decode_cleared (raw : Bytes SIG_BYTES) : CarryCleared (decodeSig raw) := by
  intro l
  unfold decodeSig decodeSigParts sigFromNodes authZero
  fin_cases l <;> dsimp only
  · simp only [decodeMerkleNode, show ¬ (4 < 4) by decide, ↓reduceDIte]
    exact carryTarget_mkCarriedNodeM ⟨0, by decide⟩ _ _ _
  · simp only [decodeMerkleNode, show ¬ (14 < 4) by decide, show (14 : Nat) ≠ 4 by decide,
      show ¬ (14 < 14) by decide, ↓reduceDIte]
    exact carryTarget_mkCarriedNodeM ⟨1, by decide⟩ _ _ _
  · simp only [decodeMerkleNode, show ¬ (24 < 4) by decide, show (24 : Nat) ≠ 4 by decide,
      show ¬ (24 < 14) by decide, show (24 : Nat) ≠ 14 by decide, show ¬ (24 < 24) by decide, ↓reduceDIte]
    exact carryTarget_mkCarriedNodeM ⟨2, by decide⟩ _ _ _
  · simp only [decodeMerkleNode, show ¬ (33 < 4) by decide, show (33 : Nat) ≠ 4 by decide,
      show ¬ (33 < 14) by decide, show (33 : Nat) ≠ 14 by decide, show ¬ (33 < 24) by decide,
      show (33 : Nat) ≠ 24 by decide, show ¬ (33 < 33) by decide, ↓reduceDIte]
    exact carryTarget_mkCarriedNodeM ⟨3, by decide⟩ _ _ _

theorem decode_gc (raw : Bytes SIG_BYTES) : GcCleared (decodeSig raw) := by
  unfold GcCleared decodeSig decodeSigParts sigFromNodes gcIdx
  dsimp only
  simp only [decodeMerkleNode, show ¬ (40 < 4) by decide, show (40 : Nat) ≠ 4 by decide,
    show ¬ (40 < 14) by decide, show (40 : Nat) ≠ 14 by decide, show ¬ (40 < 24) by decide,
    show (40 : Nat) ≠ 24 by decide, show ¬ (40 < 33) by decide, show (40 : Nat) ≠ 33 by decide,
    show ¬ (40 < 40) by decide, ↓reduceDIte]
  exact gcTarget_mkCarriedNodeM _ _ _

theorem decode_ctr (raw : Bytes SIG_BYTES) : CtrInBounds (decodeSig raw) := by
  have key : ∀ top : Nat,
      (BitVec.ofNat 23 (topCtr top ⟨0, by decide⟩)).toNat / step 0 +
        (BitVec.ofNat 23 (topCtr top ⟨1, by decide⟩)).toNat / step 1 +
        (BitVec.ofNat 23 (topCtr top ⟨2, by decide⟩)).toNat / step 2 +
        (BitVec.ofNat 23 (topCtr top ⟨3, by decide⟩)).toNat / step 3 ≤ Kq := by
    intro top
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (topCtr_lt top _), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (topCtr_lt top _), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (topCtr_lt top _),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (topCtr_lt top _)]
    exact topCtr_sum top
  exact key ((raw.extractLsb' 21632 1112).toNat / 35 ^ N_QUINTS)

private theorem decodeSigParts_of (chainLo : BitVec 16320) (merkleLo : BitVec 4512)
    (midLo : BitVec 800) (tail1112 : BitVec 1112)
    (qNat topNat : Nat) (allMid : BitVec 822)
    (hlt : tail1112.toNat < TAIL_LIMIT)
    (hq : tail1112.toNat % 35 ^ N_QUINTS = qNat)
    (htop : tail1112.toNat / 35 ^ N_QUINTS = topNat)
    (hall : (BitVec.ofNat 119 (topUp topNat)).extractLsb' 0 22 ++ midLo = allMid) :
    decodeSigParts chainLo merkleLo midLo tail1112 =
      sigFromNodes
        (fun i => mkNodeC (chainLo.extractLsb' (120 * i.val) 120)
            ((allMid.extractLsb' 0 408).extractLsb' (3 * i.val) 3)
            ⟨(qNat / 35 ^ i.val) % 35, Nat.mod_lt _ (by decide)⟩)
        (decodeMerkleNode merkleLo (allMid.extractLsb' 408 414)
            (fun j => ⟨(qNat / 35 ^ (N_CHAIN + j.val)) % 35, Nat.mod_lt _ (by decide)⟩))
        ((BitVec.ofNat 119 (topUp topNat)).extractLsb' 22 97)
        (BitVec.ofNat 23 (topCtr topNat ⟨0, by decide⟩)) (BitVec.ofNat 23 (topCtr topNat ⟨1, by decide⟩))
        (BitVec.ofNat 23 (topCtr topNat ⟨2, by decide⟩)) (BitVec.ofNat 23 (topCtr topNat ⟨3, by decide⟩))
        true := by
  unfold decodeSigParts; dsimp only
  simp only [decide_eq_true hlt, hq, htop, hall]

theorem decode_encode (s : Sig) (hv : s.validTail = true) (hcl : CarryCleared s)
    (hctr : CtrInBounds s) (hgc : GcCleared s) :
    decodeSig (encodeSig s) = s := by
  let chainLo : BitVec 16320 := packChunks 120 N_CHAIN (fun i => chainLo120 (sigChainNode s i))
  let merkleLo : BitVec 4512 := encodeMerkleLo (sigMerkleNode s)
  let cMid : BitVec 408 := packChunks 3 N_CHAIN (fun i => chainMid3 (sigChainNode s i))
  let mMid : BitVec 414 := encodeMerkleMid (sigMerkleNode s)
  let allMid : BitVec 822 := mMid ++ cMid
  let midLo : BitVec 800 := allMid.extractLsb' 0 800
  let remMid : BitVec 22 := allMid.extractLsb' 800 22
  let c0 : Nat := (s.ht ⟨0, by decide⟩).ctr.toNat
  let c1 : Nat := (s.ht ⟨1, by decide⟩).ctr.toNat
  let c2 : Nat := (s.ht ⟨2, by decide⟩).ctr.toNat
  let c3 : Nat := (s.ht ⟨3, by decide⟩).ctr.toNat
  let up : Nat := (s.salt ++ remMid).toNat
  let topNat : Nat := ctrField c0 c1 c2 c3 + CTR_LIMIT * up
  let tailNat := pack5Nat N_QUINTS (sigQuint s) + 35 ^ N_QUINTS * topNat
  have hqlt : pack5Nat N_QUINTS (sigQuint s) < 35 ^ N_QUINTS := pack5Nat_lt _ _
  have hup : up < 2 ^ 119 := (s.salt ++ remMid).isLt
  have htop_lt : topNat < TOP_LIMIT := by
    have hf := ctrField_lt c0 c1 c2 c3
    have h1 : CTR_LIMIT * (up + 1) ≤ CTR_LIMIT * 2 ^ 119 := Nat.mul_le_mul_left _ hup
    rw [Nat.mul_add, Nat.mul_one] at h1
    show ctrField c0 c1 c2 c3 + CTR_LIMIT * up < 2 ^ 119 * CTR_LIMIT
    rw [Nat.mul_comm (2 ^ 119)]
    omega
  have htail_lt : tailNat < TAIL_LIMIT := by
    have hmul : 35 ^ N_QUINTS * (topNat + 1) ≤ 35 ^ N_QUINTS * TOP_LIMIT := Nat.mul_le_mul_left _ htop_lt
    rw [Nat.mul_add, Nat.mul_one] at hmul
    show tailNat < 35 ^ N_QUINTS * TOP_LIMIT
    dsimp only [tailNat]; omega
  have htail1112 : tailNat < 2 ^ 1112 := lt_trans htail_lt tail_limit_lt
  have hraw : encodeSig s = ((BitVec.ofNat 1112 tailNat ++ midLo) ++ merkleLo) ++ chainLo := rfl
  have hex_chain : (encodeSig s).extractLsb' 0 16320 = chainLo := by rw [hraw]; exact extract_append_lo _ _
  have hex_merkle : (encodeSig s).extractLsb' 16320 4512 = merkleLo := by
    rw [hraw, extract_append_shift _ _ (by decide), extract_append_lo]
  have hex_mid : (encodeSig s).extractLsb' 20832 800 = midLo := by
    rw [hraw, extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
  have hex_tail : (encodeSig s).extractLsb' 21632 1112 = BitVec.ofNat 1112 tailNat := by
    rw [hraw, extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_hi]
  have htn : (BitVec.ofNat 1112 tailNat).toNat = tailNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htail1112]
  have hqmod : tailNat % 35 ^ N_QUINTS = pack5Nat N_QUINTS (sigQuint s) := by
    dsimp only [tailNat]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hqlt]
  have htopdiv : tailNat / 35 ^ N_QUINTS = topNat := by
    dsimp only [tailNat]; rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hqlt, Nat.zero_add]
  obtain ⟨hd0, hd1, hd2, hd3, hdup⟩ := topCtr_ctrField c0 c1 c2 c3 up hctr
  have hupBits : BitVec.ofNat 119 (topUp topNat) = s.salt ++ remMid := by
    rw [hdup]; exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hup])
  have hrem : (BitVec.ofNat 119 (topUp topNat)).extractLsb' 0 22 = remMid := by
    rw [hupBits]; exact extract_append_lo _ _
  have hsalt : (BitVec.ofNat 119 (topUp topNat)).extractLsb' 22 97 = s.salt := by
    rw [hupBits]; exact extract_append_hi _ _
  have hc0 : BitVec.ofNat 23 (topCtr topNat ⟨0, by decide⟩) = (s.ht ⟨0, by decide⟩).ctr := by
    have hlt : (s.ht ⟨0, by decide⟩).ctr.toNat < 2 ^ 23 := (s.ht ⟨0, by decide⟩).ctr.isLt
    rw [hd0]; exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact rfl)
  have hc1 : BitVec.ofNat 23 (topCtr topNat ⟨1, by decide⟩) = (s.ht ⟨1, by decide⟩).ctr := by
    have hlt : (s.ht ⟨1, by decide⟩).ctr.toNat < 2 ^ 23 := (s.ht ⟨1, by decide⟩).ctr.isLt
    rw [hd1]; exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact rfl)
  have hc2 : BitVec.ofNat 23 (topCtr topNat ⟨2, by decide⟩) = (s.ht ⟨2, by decide⟩).ctr := by
    have hlt : (s.ht ⟨2, by decide⟩).ctr.toNat < 2 ^ 23 := (s.ht ⟨2, by decide⟩).ctr.isLt
    rw [hd2]; exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact rfl)
  have hc3 : BitVec.ofNat 23 (topCtr topNat ⟨3, by decide⟩) = (s.ht ⟨3, by decide⟩).ctr := by
    have hlt : (s.ht ⟨3, by decide⟩).ctr.toNat < 2 ^ 23 := (s.ht ⟨3, by decide⟩).ctr.isLt
    rw [hd3]; exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact rfl)
  have hallMid : remMid ++ midLo = allMid := append_extract_split 800 22 allMid
  have hcMid_eq : allMid.extractLsb' 0 408 = cMid := extract_append_lo _ _
  have hmMid_eq : allMid.extractLsb' 408 414 = mMid := extract_append_hi _ _
  have hgetC :
      (fun i : Fin N_CHAIN =>
        mkNodeC (chainLo.extractLsb' (120 * i.val) 120)
                (cMid.extractLsb' (3 * i.val) 3)
                ⟨(pack5Nat N_QUINTS (sigQuint s) / 35 ^ i.val) % 35, Nat.mod_lt _ (by decide)⟩) =
      sigChainNode s := by
    funext i
    rw [extractChunk_packChunks (w := 120) (k := N_CHAIN) _ i,
        extractChunk_packChunks (w := 3) (k := N_CHAIN) _ i]
    have hq := unpack5_pack5Nat N_QUINTS (sigQuint s) ⟨i.val, by have := i.isLt; unfold N_CHAIN N_QUINTS at *; omega⟩
    have hq' : (⟨(pack5Nat N_QUINTS (sigQuint s) / 35 ^ i.val) % 35, Nat.mod_lt _ (by decide)⟩ : Fin 35) =
        (sigChainNode s i).2.2 := by
      apply Fin.ext; dsimp; rw [hq]; simp [sigQuint, i.isLt]
    rw [hq', mkNodeC_parts]
  have hqM : (fun j : Fin N_MERKLE =>
      (⟨(pack5Nat N_QUINTS (sigQuint s) / 35 ^ (N_CHAIN + j.val)) % 35, Nat.mod_lt _ (by decide)⟩ : Fin 35)) =
      fun j => (sigMerkleNode s j).2.2 := by
    funext j
    have hq := unpack5_pack5Nat N_QUINTS (sigQuint s) ⟨N_CHAIN + j.val, by have := j.isLt; unfold N_MERKLE N_CHAIN N_QUINTS at *; omega⟩
    apply Fin.ext; dsimp; rw [hq]
    have hjlt := j.isLt; unfold N_MERKLE at hjlt
    simp [sigQuint, show ¬ (N_CHAIN + j.val < N_CHAIN) by omega]
  have hgetM :
      decodeMerkleNode merkleLo mMid (fun j => ⟨(pack5Nat N_QUINTS (sigQuint s) / 35 ^ (N_CHAIN + j.val)) % 35, Nat.mod_lt _ (by decide)⟩) =
      sigMerkleNode s := by
    funext j
    rw [hqM]
    have hc4 : gcTarget (sigMerkleNode s ⟨40, by decide⟩) = 0 := by
      have hm : sigMerkleNode s ⟨40, by decide⟩ = (s.ht ⟨3, by decide⟩).auth gcIdx := by
        simp only [sigMerkleNode, show ¬ (40 < 4) by decide, show ¬ (40 < 14) by decide,
          show ¬ (40 < 24) by decide, show ¬ (40 < 33) by decide, ↓reduceDIte]
        rfl
      rw [hm]; exact hgc
    exact decodeMerkleNode_encode (sigMerkleNode s) (hcl ⟨0, by decide⟩) (hcl ⟨1, by decide⟩)
      (hcl ⟨2, by decide⟩) (hcl ⟨3, by decide⟩) hc4 j
  unfold decodeSig
  rw [hex_chain, hex_merkle, hex_mid, hex_tail]
  rw [decodeSigParts_of chainLo merkleLo midLo (BitVec.ofNat 1112 tailNat)
        (pack5Nat N_QUINTS (sigQuint s)) topNat allMid
        (by rw [htn]; exact htail_lt)
        (by rw [htn]; exact hqmod)
        (by rw [htn]; exact htopdiv)
        (by rw [hrem]; exact hallMid)]
  rw [hcMid_eq, hmMid_eq, hsalt, hc0, hc1, hc2, hc3, hgetC, hgetM]
  exact (congrArg (sigFromNodes (sigChainNode s) (sigMerkleNode s) s.salt (s.ht ⟨0, by decide⟩).ctr
    (s.ht ⟨1, by decide⟩).ctr (s.ht ⟨2, by decide⟩).ctr (s.ht ⟨3, by decide⟩).ctr) hv.symm).trans
    (sigFromNodes_self s)

theorem encode_decode (raw : Bytes SIG_BYTES) (hv : (decodeSig raw).validTail = true) :
    encodeSig (decodeSig raw) = raw := by
  let chainLo : BitVec 16320 := raw.extractLsb' 0 16320
  let merkleLo : BitVec 4512 := raw.extractLsb' 16320 4512
  let midLo : BitVec 800 := raw.extractLsb' 20832 800
  let tail1112 : BitVec 1112 := raw.extractLsb' 21632 1112
  let tailNat : Nat := tail1112.toNat
  have hlt : tailNat < TAIL_LIMIT := by
    unfold decodeSig decodeSigParts sigFromNodes at hv; dsimp only at hv
    exact of_decide_eq_true hv
  let qNat := tailNat % 35 ^ N_QUINTS
  let topNat := tailNat / 35 ^ N_QUINTS
  have htop_lt : topNat < TOP_LIMIT := Nat.div_lt_of_lt_mul hlt
  have hup_lt : topUp topNat < 2 ^ 119 := by
    have e : topUp topNat = topNat / CTR_LIMIT := by
      show topNat / 65056 / 86838 / 69178 / 65757 / 1282975 = topNat / 32970486588544674571996800
      simp only [Nat.div_div_eq_div_mul, Nat.reduceMul]
    rw [e]
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact htop_lt)
  let upBits : BitVec 119 := BitVec.ofNat 119 (topUp topNat)
  let remMid : BitVec 22 := upBits.extractLsb' 0 22
  let salt : Salt := upBits.extractLsb' 22 97
  let ctr0 : BitVec 23 := BitVec.ofNat 23 (topCtr topNat ⟨0, by decide⟩)
  let ctr1 : BitVec 23 := BitVec.ofNat 23 (topCtr topNat ⟨1, by decide⟩)
  let ctr2 : BitVec 23 := BitVec.ofNat 23 (topCtr topNat ⟨2, by decide⟩)
  let ctr3 : BitVec 23 := BitVec.ofNat 23 (topCtr topNat ⟨3, by decide⟩)
  let allMid : BitVec 822 := remMid ++ midLo
  let cMid : BitVec 408 := allMid.extractLsb' 0 408
  let mMid : BitVec 414 := allMid.extractLsb' 408 414
  let getC (i : Fin N_CHAIN) : NodeC :=
    mkNodeC (chainLo.extractLsb' (120 * i.val) 120)
            (cMid.extractLsb' (3 * i.val) 3)
            ⟨(qNat / 35 ^ i.val) % 35, Nat.mod_lt _ (by decide)⟩
  let getM : Fin N_MERKLE → NodeM :=
    decodeMerkleNode merkleLo mMid (fun j => ⟨(qNat / 35 ^ (N_CHAIN + j.val)) % 35, Nat.mod_lt _ (by decide)⟩)
  have hdec : decodeSig raw = sigFromNodes getC getM salt ctr0 ctr1 ctr2 ctr3 true := by
    unfold decodeSig decodeSigParts; dsimp only; rw [decide_eq_true hlt]
  have hchain : ∀ i : Fin N_CHAIN, sigChainNode (decodeSig raw) i = getC i := by
    intro i; rw [hdec]; exact sigChainNode_sigFromNodes ..
  have hmerkle : sigMerkleNode (decodeSig raw) = getM := by
    funext j; rw [hdec]; exact sigMerkleNode_sigFromNodes ..
  have hchainLo : packChunks 120 N_CHAIN (fun i => chainLo120 (sigChainNode (decodeSig raw) i)) = chainLo := by
    have hf : (fun i : Fin N_CHAIN => chainLo120 (sigChainNode (decodeSig raw) i)) =
        (fun i => chainLo.extractLsb' (120 * i.val) 120) := by
      funext i; rw [hchain i]; exact chainLo120_mkNodeC ..
    rw [hf]; exact packChunks_extractChunk (w := 120) (k := N_CHAIN) (by decide) chainLo
  have hmerkleLo : encodeMerkleLo (sigMerkleNode (decodeSig raw)) = merkleLo := by
    rw [hmerkle]
    exact encodeMerkleLo_decode merkleLo mMid _
  have hcMid : packChunks 3 N_CHAIN (fun i => chainMid3 (sigChainNode (decodeSig raw) i)) = cMid := by
    have hf : (fun i : Fin N_CHAIN => chainMid3 (sigChainNode (decodeSig raw) i)) =
        (fun i => cMid.extractLsb' (3 * i.val) 3) := by
      funext i; rw [hchain i]; exact chainMid3_mkNodeC ..
    rw [hf]; exact packChunks_extractChunk (w := 3) (k := N_CHAIN) (by decide) cMid
  have hmMid : encodeMerkleMid (sigMerkleNode (decodeSig raw)) = mMid := by
    rw [hmerkle]
    exact encodeMerkleMid_decode merkleLo mMid _
  have hallMid : mMid ++ cMid = allMid := append_extract_split 408 414 allMid
  have hmidLo : allMid.extractLsb' 0 800 = midLo := extract_append_lo _ _
  have hremMid : allMid.extractLsb' 800 22 = remMid := extract_append_hi _ _
  have hupRe : (salt ++ remMid).toNat = topUp topNat := by
    have hsplit : salt ++ remMid = upBits := append_extract_split 22 97 upBits
    rw [hsplit]
    simp only [upBits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hup_lt]
  have hctrN : ∀ l : Fin 4, (BitVec.ofNat 23 (topCtr topNat l)).toNat = topCtr topNat l := fun l => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (topCtr_lt topNat l)]
  have htopRe : ctrField ctr0.toNat ctr1.toNat ctr2.toNat ctr3.toNat + CTR_LIMIT * (salt ++ remMid).toNat = topNat := by
    rw [hctrN, hctrN, hctrN, hctrN, hupRe]
    exact ctrField_topCtr topNat
  have hqPack : pack5Nat N_QUINTS (sigQuint (decodeSig raw)) = qNat := by
    have hq : sigQuint (decodeSig raw) = fun k : Fin N_QUINTS =>
        ⟨(qNat / 35 ^ k.val) % 35, Nat.mod_lt _ (by decide)⟩ := by
      funext k; unfold sigQuint
      by_cases hk : k.val < N_CHAIN
      · rw [dif_pos hk, hchain]; rfl
      · rw [dif_neg hk, hmerkle]
        dsimp only [getM]; rw [decodeMerkleNode_quint]
        apply Fin.ext; dsimp; rw [Nat.add_sub_of_le (by omega)]
    rw [hq]
    exact pack5Nat_unpack5 N_QUINTS qNat (Nat.mod_lt _ (by positivity))
  have htailRe : BitVec.ofNat 1112 (qNat + 35 ^ N_QUINTS * topNat) = tail1112 := by
    rw [add_comm, Nat.div_add_mod]
    exact BitVec.eq_of_toNat_eq (by simp [tailNat])
  unfold encodeSig
  dsimp only
  rw [hchainLo, hmerkleLo, hcMid, hmMid, hallMid, hmidLo, hremMid]
  have hT : ctrField ((decodeSig raw).ht ⟨0, by decide⟩).ctr.toNat ((decodeSig raw).ht ⟨1, by decide⟩).ctr.toNat
      ((decodeSig raw).ht ⟨2, by decide⟩).ctr.toNat ((decodeSig raw).ht ⟨3, by decide⟩).ctr.toNat +
      CTR_LIMIT * ((decodeSig raw).salt ++ remMid).toNat = topNat := by
    rw [hdec]; exact htopRe
  rw [hT, hqPack, htailRe]
  dsimp only [tail1112, midLo, merkleLo, chainLo]
  rw [append_extract_cat 20832 800 1112 raw,
      append_extract_cat 16320 4512 (1112 + 800) raw,
      append_extract_cat 0 16320 (1112 + 800 + 4512) raw]
  exact extractLsb'_self raw

instance : WireCodec where
  encodeSig := encodeSig
  decodeSig := decodeSig
  decode_cleared := decode_cleared
  decode_ctr := decode_ctr
  decode_gc := decode_gc
  decode_encode := decode_encode
  encode_decode := encode_decode

end ShrincsGolfCandidate.F5_2871.Wire

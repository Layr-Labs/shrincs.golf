import ShrincsGolfCandidate.F5_2871.Spec

/-!
# W11A-M19-2867 v2 Exact 2,867-Byte Canonical Wire Codec (`WireCodec` instance)

Bit-exact canonical 2,867-byte wire layout (`M = 19`, `100%` byte-aligned):
- Region 0 (`chainLo`, bytes `0..2039`, `16,320` bits): `136 × 120b` low bits of `NodeC`
  (`bgs0, bgsHi, bgs5, bgsLo, bgsL, ht[0..3].wots, uPath0`)
- Region 1 (`merkleLo`, bytes `2040..2617`, `4,624` bits): `37 × 112b` uncarried `NodeM`
  interleaved with `4 × 96b` WOTS-carried `auth[l][0]` (`v123 >>> P[l]`, `P = [13,13,13,12]`)
  and `1 × 96b` `H_MSG`-carried `auth[3][7]` (`hi59 ++ qMsgLo43`, low `96b`)
- Region 2 (`midLo`, bytes `2618..2738`, `968` bits): low `968` bits of `allMid` (`1,014` bits)
- Region 3 (`tail1024`, bytes `2739..2866`, `1,024` bits = `16 × u64` limbs):
  `pack5Nat 178 digits + 19^178 * (qMsgHi + 18 * (ctr0Hi + 21 * (ctr1Hi + 18 * (ctr2Hi + 17 * (ctr3Hi + 14 * topBits)))))`
  where `qMsgHi < 18`, `ctr0Hi < 21`, `ctr1Hi < 18`, `ctr2Hi < 17`, `ctr3Hi < 14`, and
  `topBits : BitVec 247 = ctr3Lo (18b) ++ ctr2Lo (18b) ++ ctr1Lo (18b) ++ ctr0Lo (18b) ++ salt (129b) ++ remMid (46b)`.

Proves `decode_cleared`, `decode_ctr`, `decode_encode`, and `encode_decode` (canonical bijection)
and installs the global `WireCodec` instance.
-/

namespace ShrincsGolfCandidate.F5_2871.Wire

open ShrincsGolf BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.Spec

set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
set_option exponentiation.threshold 1000

/-! ### Base-19 Packing (`Fin k → Fin 19`) -/

def pack5Nat (k : Nat) (f : Fin k → Fin 19) : Nat :=
  ∑ i : Fin k, (f i).val * 19 ^ i.val

theorem pack5Nat_lt (k : Nat) (f : Fin k → Fin 19) : pack5Nat k f < 19 ^ k := by
  induction k with
  | zero => simp [pack5Nat]
  | succ k ih =>
    unfold pack5Nat
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 := ih (fun i => f i.castSucc)
    unfold pack5Nat at h1; dsimp only at h1
    have h2 : (f (Fin.last k)).val + 1 ≤ 19 := (f (Fin.last k)).isLt
    have h3 : ((f (Fin.last k)).val + 1) * 19 ^ k ≤ 19 * 19 ^ k := Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, one_mul] at h3
    rw [pow_succ, mul_comm (19 ^ k) 19]
    omega

theorem unpack5_pack5Nat (k : Nat) (f : Fin k → Fin 19) (j : Fin k) :
    (pack5Nat k f / 19 ^ j.val) % 19 = (f j).val := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    unfold pack5Nat
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    have htail : (∑ i : Fin k, (f i.succ).val * 19 ^ (i.val + 1)) =
        19 * pack5Nat k (fun i => f i.succ) := by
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

theorem pack5Nat_unpack5 (k : Nat) (x : Nat) (hx : x < 19 ^ k) :
    pack5Nat k (fun i => ⟨(x / 19 ^ i.val) % 19, Nat.mod_lt _ (by decide)⟩) = x := by
  induction k generalizing x with
  | zero => simp only [pow_zero] at hx; simp [pack5Nat]; omega
  | succ k ih =>
    unfold pack5Nat
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ]
    have hdiv : x / 19 < 19 ^ k := by
      rw [pow_succ, mul_comm] at hx
      exact Nat.div_lt_of_lt_mul hx
    have htail : (∑ i : Fin k, ((x / 19 ^ (i.val + 1)) % 19) * 19 ^ (i.val + 1)) =
        19 * pack5Nat k (fun i => ⟨((x / 19) / 19 ^ i.val) % 19, Nat.mod_lt _ (by decide)⟩) := by
      unfold pack5Nat
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ', ← Nat.div_div_eq_div_mul]; ring
    rw [htail, ih (x / 19) hdiv, add_comm, Nat.div_add_mod]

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

/-! ### Chain, Uncarried Merkle, WOTS-Carried Merkle, and `H_MSG`-Carried Merkle Splitting -/

def chainLo120 (n : NodeC) : BitVec 120 := n.2.1.extractLsb' 0 56 ++ n.1
def chainMid4 (n : NodeC) : BitVec 4 := n.2.1.extractLsb' 56 4
def mkNodeC (lo120 : BitVec 120) (mid4 : BitVec 4) (q : Fin 19) : NodeC :=
  (lo120.extractLsb' 0 64, mid4 ++ lo120.extractLsb' 64 56, q)

theorem mkNodeC_parts (n : NodeC) : mkNodeC (chainLo120 n) (chainMid4 n) n.2.2 = n := by
  rcases n with ⟨w0, w1, q⟩
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [mkNodeC, chainLo120, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      Nat.zero_add, BitVec.getLsbD_append, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [mkNodeC, chainLo120, chainMid4, BitVec.getLsbD_append]
    by_cases h56 : i < 56
    · simp only [h56, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and,
        BitVec.getLsbD_append, show ¬ (64 + i < 64) by omega, Nat.add_sub_cancel_left, Nat.zero_add]
    · simp only [h56, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 56 < 4 by omega,
        decide_true, Bool.true_and, show 56 + (i - 56) = i by omega]

theorem chainLo120_mkNodeC (lo120 : BitVec 120) (mid4 : BitVec 4) (q : Fin 19) :
    chainLo120 (mkNodeC lo120 mid4 q) = lo120 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [chainLo120, mkNodeC, BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · simp only [h64, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and, Nat.zero_add]
  · simp only [h64, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 64 < 56 by omega,
      decide_true, Bool.true_and, Nat.zero_add, BitVec.getLsbD_append,
      show 64 + (i - 64) = i by omega]

theorem chainMid4_mkNodeC (lo120 : BitVec 120) (mid4 : BitVec 4) (q : Fin 19) :
    chainMid4 (mkNodeC lo120 mid4 q) = mid4 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [chainMid4, mkNodeC, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    BitVec.getLsbD_append, show ¬ (56 + i < 56) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

def merkleLo112 (n : NodeM) : BitVec 112 := n.2.1.extractLsb' 0 48 ++ n.1
def merkleMid11 (n : NodeM) : BitVec 11 := n.2.1.extractLsb' 48 11
def mkNodeM (lo112 : BitVec 112) (mid11 : BitVec 11) (q : Fin 19) : NodeM :=
  (lo112.extractLsb' 0 64, mid11 ++ lo112.extractLsb' 64 48, q)

theorem mkNodeM_parts (n : NodeM) : mkNodeM (merkleLo112 n) (merkleMid11 n) n.2.2 = n := by
  rcases n with ⟨w0, w1, q⟩
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [mkNodeM, merkleLo112, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      Nat.zero_add, BitVec.getLsbD_append, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [mkNodeM, merkleLo112, merkleMid11, BitVec.getLsbD_append]
    by_cases h48 : i < 48
    · simp only [h48, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and,
        BitVec.getLsbD_append, show ¬ (64 + i < 64) by omega, Nat.add_sub_cancel_left, Nat.zero_add]
    · simp only [h48, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 48 < 11 by omega,
        decide_true, Bool.true_and, show 48 + (i - 48) = i by omega]

theorem merkleLo112_mkNodeM (lo112 : BitVec 112) (mid11 : BitVec 11) (q : Fin 19) :
    merkleLo112 (mkNodeM lo112 mid11 q) = lo112 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [merkleLo112, mkNodeM, BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · simp only [h64, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and, Nat.zero_add]
  · simp only [h64, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 64 < 48 by omega,
      decide_true, Bool.true_and, Nat.zero_add, BitVec.getLsbD_append,
      show 64 + (i - 64) = i by omega]

theorem merkleMid11_mkNodeM (lo112 : BitVec 112) (mid11 : BitVec 11) (q : Fin 19) :
    merkleMid11 (mkNodeM lo112 mid11 q) = mid11 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [merkleMid11, mkNodeM, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    BitVec.getLsbD_append, show ¬ (48 + i < 48) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

/-- Non-digit 123-bit value of a `NodeM`: `hi59 ++ lo64`. -/
def nodeM123 (n : NodeM) : BitVec 123 := n.2.1 ++ n.1

/-- Low 96 bits of `v123 >>> P` for a WOTS-carried `auth[l][0]` (`P ≤ 14`). -/
def carriedLo96 (P : Nat) (n : NodeM) : BitVec 96 :=
  (nodeM123 n).extractLsb' P 96

/-- Upper `27 - P` bits of `v123 >>> P` for a WOTS-carried `auth[l][0]`. -/
def carriedMid (P : Nat) (n : NodeM) : BitVec (27 - P) :=
  (nodeM123 n).extractLsb' (P + 96) (27 - P)

/-- Reconstruct a canonically cleared WOTS-carried `NodeM` from `(lo96, mid_{27-P}, q)`. -/
def mkCarriedNodeM (P : Nat) (lo96 : BitVec 96) (mid : BitVec (27 - P)) (q : Fin 19) : NodeM :=
  let v123 : BitVec 123 := BitVec.ofNat 123 (((mid ++ lo96).toNat) * 2 ^ P)
  (v123.extractLsb' 0 64, v123.extractLsb' 64 59, q)

theorem nodeM123_mkCarriedNodeM (P : Nat) (_hP : P ≤ 14) (lo96 : BitVec 96)
    (mid : BitVec (27 - P)) (q : Fin 19) :
    nodeM123 (mkCarriedNodeM P lo96 mid q) = BitVec.ofNat 123 ((mid ++ lo96).toNat * 2 ^ P) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [nodeM123, mkCarriedNodeM, BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · simp only [h64, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and, Nat.zero_add]
  · simp only [h64, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 64 < 59 by omega,
      decide_true, Bool.true_and, show 64 + (i - 64) = i by omega]

theorem carryTarget_mkCarriedNodeM (l : Fin 4) (lo96 : BitVec 96)
    (mid : BitVec (27 - htP l)) (q : Fin 19) :
    carryTarget l (mkCarriedNodeM (htP l) lo96 mid q) = 0 := by
  have hP := htP_le_14 l
  have hlt : (mid ++ lo96).toNat * 2 ^ htP l < 2 ^ 123 := by
    have hm : (mid ++ lo96).toNat < 2 ^ (27 - htP l + 96) := (mid ++ lo96).isLt
    have heq : 27 - htP l + 96 + htP l = 123 := by omega
    calc (mid ++ lo96).toNat * 2 ^ htP l
        < 2 ^ (27 - htP l + 96) * 2 ^ htP l := Nat.mul_lt_mul_of_pos_right hm (by positivity)
      _ = 2 ^ 123 := by rw [← pow_add, heq]
  unfold carryTarget mkCarriedNodeM
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hdvd : 2 ^ htP l ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
  rw [Nat.mod_mod_of_dvd _ hdvd]
  exact Nat.mul_mod_left _ _

theorem carriedLo96_mkCarriedNodeM (P : Nat) (hP : P ≤ 14) (lo96 : BitVec 96)
    (mid : BitVec (27 - P)) (q : Fin 19) :
    carriedLo96 P (mkCarriedNodeM P lo96 mid q) = lo96 := by
  unfold carriedLo96
  rw [nodeM123_mkCarriedNodeM P hP]
  have hlt : (mid ++ lo96).toNat * 2 ^ P < 2 ^ 123 := by
    have hm : (mid ++ lo96).toNat < 2 ^ (27 - P + 96) := (mid ++ lo96).isLt
    calc (mid ++ lo96).toNat * 2 ^ P
        < 2 ^ (27 - P + 96) * 2 ^ P := Nat.mul_lt_mul_of_pos_right hm (by positivity)
      _ = 2 ^ 123 := by rw [← pow_add]; congr 1; omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (by positivity : 0 < 2 ^ P)]
  have h96 : (mid ++ lo96).extractLsb' 0 96 = lo96 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add,
      BitVec.getLsbD_append, ↓reduceIte]
  have htn := congrArg BitVec.toNat h96
  simpa only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero] using htn

theorem carriedMid_mkCarriedNodeM (P : Nat) (hP : P ≤ 14) (lo96 : BitVec 96)
    (mid : BitVec (27 - P)) (q : Fin 19) :
    carriedMid P (mkCarriedNodeM P lo96 mid q) = mid := by
  unfold carriedMid
  rw [nodeM123_mkCarriedNodeM P hP]
  have hlt : (mid ++ lo96).toNat * 2 ^ P < 2 ^ 123 := by
    have hm : (mid ++ lo96).toNat < 2 ^ (27 - P + 96) := (mid ++ lo96).isLt
    calc (mid ++ lo96).toNat * 2 ^ P
        < 2 ^ (27 - P + 96) * 2 ^ P := Nat.mul_lt_mul_of_pos_right hm (by positivity)
      _ = 2 ^ 123 := by rw [← pow_add]; congr 1; omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    Nat.shiftRight_eq_div_pow]
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity : 0 < 2 ^ P)]
  have hhi : (mid ++ lo96).extractLsb' 96 (27 - P) = mid := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_append, show ¬ (96 + i < 96) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  have htn := congrArg BitVec.toNat hhi
  simpa only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] using htn

theorem mkCarriedNodeM_parts (l : Fin 4) (n : NodeM) (hcl : carryTarget l n = 0) :
    mkCarriedNodeM (htP l) (carriedLo96 (htP l) n) (carriedMid (htP l) n) n.2.2 = n := by
  have hP := htP_le_14 l
  have hcat : (carriedMid (htP l) n ++ carriedLo96 (htP l) n).toNat = (nodeM123 n).toNat / 2 ^ htP l := by
    have hbv : carriedMid (htP l) n ++ carriedLo96 (htP l) n = (nodeM123 n).extractLsb' (htP l) (27 - htP l + 96) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [carriedMid, carriedLo96, BitVec.getLsbD_append]
      by_cases h96 : i < 96
      · simp only [h96, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and,
          show i < 27 - htP l + 96 by omega]
      · simp only [h96, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 96 < 27 - htP l by omega,
          show i < 27 - htP l + 96 by omega, decide_true, Bool.true_and,
          show htP l + 96 + (i - 96) = htP l + i by omega]
    rw [hbv, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have hlt : (nodeM123 n).toNat / 2 ^ htP l < 2 ^ (27 - htP l + 96) := by
      have h123 : (nodeM123 n).toNat < 2 ^ 123 := (nodeM123 n).isLt
      have heq : 2 ^ (27 - htP l + 96) * 2 ^ htP l = 2 ^ 123 := by rw [← pow_add]; congr 1; omega
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm, heq]; exact h123)
    exact Nat.mod_eq_of_lt hlt
  have hmod : (nodeM123 n).toNat % 2 ^ htP l = 0 := by
    have hlow : (nodeM123 n).toNat % 2 ^ 64 = n.1.toNat := by
      have h64 : (nodeM123 n).extractLsb' 0 64 = n.1 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [nodeM123, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
          Nat.zero_add, BitVec.getLsbD_append, ↓reduceIte]
      have h := congrArg BitVec.toNat h64
      simpa only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero] using h
    have hdvd : 2 ^ htP l ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
    rw [← Nat.mod_mod_of_dvd _ hdvd, hlow]
    exact hcl
  have hv123 : BitVec.ofNat 123 (((carriedMid (htP l) n ++ carriedLo96 (htP l) n).toNat) * 2 ^ htP l) =
      nodeM123 n := by
    rw [hcat]
    apply BitVec.eq_of_toNat_eq
    have hdm := Nat.div_add_mod (nodeM123 n).toNat (2 ^ htP l)
    rw [hmod, Nat.add_zero, Nat.mul_comm] at hdm
    rw [BitVec.toNat_ofNat, hdm, Nat.mod_eq_of_lt (nodeM123 n).isLt]
  rcases n with ⟨w0, w1, q⟩
  unfold mkCarriedNodeM
  dsimp only at hv123 ⊢
  rw [hv123]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [nodeM123, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      Nat.zero_add, BitVec.getLsbD_append, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [nodeM123, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_append, show ¬ (64 + i < 64) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

/-! ### `H_MSG`-Carried `auth[3][7]` Splitting (`lo64 < 18 * 2^43`, `v102 = hi59 ++ qMsgLo43`) -/

/-- 102-bit binary part of an `H_MSG`-cleared `auth[3][7]`: `hi59 ++ lo[0..42]`. -/
def hmsgNode102 (n : NodeM) : BitVec 102 := n.2.1 ++ n.1.extractLsb' 0 43

def hmsgLo96 (n : NodeM) : BitVec 96 := (hmsgNode102 n).extractLsb' 0 96
def hmsgMid6 (n : NodeM) : BitVec 6 := (hmsgNode102 n).extractLsb' 96 6
def hmsgQHi (n : NodeM) : Nat := (n.1.toNat / 2 ^ 43) % 18

/-- Reconstruct `auth[3][7]` from `(lo96, mid6, qHi < 18, dig19)`. -/
def mkHMsgNodeM (lo96 : BitVec 96) (mid6 : BitVec 6) (qHi : Nat) (q : Fin 19) : NodeM :=
  let v102 : BitVec 102 := mid6 ++ lo96
  let qLo : BitVec 43 := v102.extractLsb' 0 43
  let hi59 : BitVec 59 := v102.extractLsb' 43 59
  (BitVec.ofNat 64 (qLo.toNat + 2 ^ 43 * (qHi % 18)), hi59, q)

theorem mkHMsgNodeM_lo_lt (lo96 : BitVec 96) (mid6 : BitVec 6) (qHi : Nat) (q : Fin 19) :
    (mkHMsgNodeM lo96 mid6 qHi q).1.toNat < HMSG_Q_MSG_CAP := by
  unfold mkHMsgNodeM HMSG_Q_MSG_CAP
  dsimp only
  have hlo : ((mid6 ++ lo96).extractLsb' 0 43).toNat < 2 ^ 43 := ((mid6 ++ lo96).extractLsb' 0 43).isLt
  have hhi : qHi % 18 < 18 := Nat.mod_lt _ (by decide)
  have hsum : ((mid6 ++ lo96).extractLsb' 0 43).toNat + 2 ^ 43 * (qHi % 18) < 18 * 2 ^ 43 := by omega
  have h64 : ((mid6 ++ lo96).extractLsb' 0 43).toNat + 2 ^ 43 * (qHi % 18) < 2 ^ 64 :=
    lt_trans hsum (by decide)
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64] using hsum

theorem hmsgNode102_mkHMsgNodeM (lo96 : BitVec 96) (mid6 : BitVec 6) (qHi : Nat) (q : Fin 19) :
    hmsgNode102 (mkHMsgNodeM lo96 mid6 qHi q) = mid6 ++ lo96 := by
  unfold hmsgNode102 mkHMsgNodeM
  dsimp only
  set v102 : BitVec 102 := mid6 ++ lo96
  have hqLo_lt : (v102.extractLsb' 0 43).toNat < 2 ^ 43 := (v102.extractLsb' 0 43).isLt
  have hhi_lt : qHi % 18 < 18 := Nat.mod_lt _ (by decide)
  have h64 : (v102.extractLsb' 0 43).toNat + 2 ^ 43 * (qHi % 18) < 2 ^ 64 := by omega
  have hlo43 : (BitVec.ofNat 64 ((v102.extractLsb' 0 43).toNat + 2 ^ 43 * (qHi % 18))).extractLsb' 0 43 =
      v102.extractLsb' 0 43 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h64, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hqLo_lt]
  rw [hlo43]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append]
  by_cases h43 : i < 43
  · simp only [h43, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and, Nat.zero_add]
  · simp only [h43, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 43 < 59 by omega,
      decide_true, Bool.true_and, show 43 + (i - 43) = i by omega]

theorem hmsgLo96_mkHMsgNodeM (lo96 : BitVec 96) (mid6 : BitVec 6) (qHi : Nat) (q : Fin 19) :
    hmsgLo96 (mkHMsgNodeM lo96 mid6 qHi q) = lo96 := by
  unfold hmsgLo96
  rw [hmsgNode102_mkHMsgNodeM]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add,
    BitVec.getLsbD_append, ↓reduceIte]

theorem hmsgMid6_mkHMsgNodeM (lo96 : BitVec 96) (mid6 : BitVec 6) (qHi : Nat) (q : Fin 19) :
    hmsgMid6 (mkHMsgNodeM lo96 mid6 qHi q) = mid6 := by
  unfold hmsgMid6
  rw [hmsgNode102_mkHMsgNodeM]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    BitVec.getLsbD_append, show ¬ (96 + i < 96) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

theorem hmsgQHi_mkHMsgNodeM (lo96 : BitVec 96) (mid6 : BitVec 6) (qHi : Nat) (q : Fin 19) :
    hmsgQHi (mkHMsgNodeM lo96 mid6 qHi q) = qHi % 18 := by
  unfold hmsgQHi mkHMsgNodeM
  dsimp only
  set v102 : BitVec 102 := mid6 ++ lo96
  have hlo : (v102.extractLsb' 0 43).toNat < 2 ^ 43 := (v102.extractLsb' 0 43).isLt
  have hhi : qHi % 18 < 18 := Nat.mod_lt _ (by decide)
  have h64 : (v102.extractLsb' 0 43).toNat + 2 ^ 43 * (qHi % 18) < 2 ^ 64 := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlo, Nat.zero_add,
    Nat.mod_eq_of_lt hhi]

theorem mkHMsgNodeM_parts (n : NodeM) (hlt : n.1.toNat < HMSG_Q_MSG_CAP) :
    mkHMsgNodeM (hmsgLo96 n) (hmsgMid6 n) (hmsgQHi n) n.2.2 = n := by
  rcases n with ⟨lo, hi, q⟩
  unfold mkHMsgNodeM hmsgLo96 hmsgMid6 hmsgQHi
  dsimp only at hlt ⊢
  have hcat : (hmsgNode102 (lo, hi, q)).extractLsb' 96 6 ++ (hmsgNode102 (lo, hi, q)).extractLsb' 0 96 =
      hmsgNode102 (lo, hi, q) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    simp only [BitVec.getLsbD_append]
    by_cases h96 : i < 96
    · simp only [h96, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and, Nat.zero_add]
    · simp only [h96, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 96 < 6 by omega,
        decide_true, Bool.true_and, show 96 + (i - 96) = i by omega]
  rw [hcat]
  have hqLo : (hmsgNode102 (lo, hi, q)).extractLsb' 0 43 = lo.extractLsb' 0 43 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    simp only [hmsgNode102, BitVec.getLsbD_extractLsb', hi', decide_true, Bool.true_and,
      Nat.zero_add, BitVec.getLsbD_append, ↓reduceIte]
  have hhi59 : (hmsgNode102 (lo, hi, q)).extractLsb' 43 59 = hi := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    simp only [hmsgNode102, BitVec.getLsbD_extractLsb', hi', decide_true, Bool.true_and,
      BitVec.getLsbD_append, show ¬ (43 + i < 43) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [hqLo, hhi59]
  refine Prod.ext ?_ (Prod.ext rfl rfl)
  apply BitVec.eq_of_toNat_eq
  have hdiv : lo.toNat / 2 ^ 43 < 18 := by unfold HMSG_Q_MSG_CAP at hlt; omega
  have hloN : (lo.extractLsb' 0 43).toNat = lo.toNat % 2 ^ 43 := by
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  rw [hloN, Nat.mod_mod, Nat.mod_eq_of_lt hdiv, add_comm, Nat.div_add_mod,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt lo.isLt]

/-! ### BitVec Concatenation Extraction Helpers -/

private theorem extract_append_lo {a b : Nat} (hi : BitVec a) (lo : BitVec b) :
    (hi ++ lo).extractLsb' 0 b = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i h
  simp only [BitVec.getLsbD_extractLsb', h, decide_true, Bool.true_and, Nat.zero_add,
    BitVec.getLsbD_append, ↓reduceIte]

private theorem extract_append_hi {a b : Nat} (hi : BitVec a) (lo : BitVec b) :
    (hi ++ lo).extractLsb' b a = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i h
  simp only [BitVec.getLsbD_extractLsb', h, decide_true, Bool.true_and,
    BitVec.getLsbD_append, show ¬ (b + i < b) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem extract_append_shift {a b s len : Nat} (hi : BitVec a) (lo : BitVec b) (hs : b ≤ s) :
    (hi ++ lo).extractLsb' s len = hi.extractLsb' (s - b) len := by
  apply BitVec.eq_of_getLsbD_eq; intro i h
  simp only [BitVec.getLsbD_extractLsb', h, decide_true, Bool.true_and,
    BitVec.getLsbD_append, show ¬ (s + i < b) by omega, ↓reduceIte,
    show s + i - b = s - b + i by omega]

private theorem append_extract_cat {n : Nat} (s w1 w2 : Nat) (x : BitVec n) :
    x.extractLsb' (s + w1) w2 ++ x.extractLsb' s w1 = x.extractLsb' s (w2 + w1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append]
  by_cases h1 : i < w1
  · simp only [h1, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and,
      show i < w2 + w1 by omega]
  · simp only [h1, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - w1 < w2 by omega,
      show i < w2 + w1 by omega, decide_true, Bool.true_and, show s + w1 + (i - w1) = s + i by omega]

private theorem extractLsb'_self {n : Nat} (x : BitVec n) : x.extractLsb' 0 n = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]

private theorem append_extract_split {n : Nat} (w1 w2 : Nat) (x : BitVec n) (h : w2 + w1 = n) :
    x.extractLsb' w1 w2 ++ x.extractLsb' 0 w1 = h ▸ x := by
  subst h
  rw [show x.extractLsb' w1 w2 = x.extractLsb' (0 + w1) w2 by simp, append_extract_cat,
    extractLsb'_self]

/-! ### Canonical Node Indexing (`136` Chain Nodes, `42` Merkle Nodes, `178` Base-19 Digits) -/

def sigChainNode (s : Sig) (i : Fin N_CHAIN) : NodeC :=
  if h0 : i.val < 4 then s.bgs0 ⟨i.val, h0⟩
  else if h1 : i.val < 20 then s.bgsHi ⟨(i.val - 4) / 4, by omega⟩ ⟨(i.val - 4) % 4, Nat.mod_lt _ (by decide)⟩
  else if _h2 : i.val = 20 then s.bgs5.guard
  else if h3 : i.val < 25 then s.bgs5.edges ⟨i.val - 21, by omega⟩
  else if h4 : i.val < 45 then s.bgsLo ⟨(i.val - 25) / 4, by omega⟩ ⟨(i.val - 25) % 4, Nat.mod_lt _ (by decide)⟩
  else if _h5 : i.val = 45 then s.bgsL.guard
  else if h6 : i.val < 49 then s.bgsL.edges ⟨i.val - 46, by omega⟩
  else if h7 : i.val < 72 then (s.ht ⟨0, by decide⟩).wots ⟨i.val - 49, by change i.val - 49 < 23; omega⟩
  else if h8 : i.val < 94 then (s.ht ⟨1, by decide⟩).wots ⟨i.val - 72, by change i.val - 72 < 22; omega⟩
  else if h9 : i.val < 115 then (s.ht ⟨2, by decide⟩).wots ⟨i.val - 94, by change i.val - 94 < 21; omega⟩
  else if h10 : i.val < 135 then (s.ht ⟨3, by decide⟩).wots ⟨i.val - 115, by change i.val - 115 < 20; omega⟩
  else s.uPath0

def sigMerkleNode (s : Sig) (j : Fin N_MERKLE) : NodeM :=
  if h0 : j.val < 5 then s.uPath ⟨j.val, h0⟩
  else if h1 : j.val < 15 then (s.ht ⟨0, by decide⟩).auth ⟨j.val - 5, by change j.val - 5 < 10; omega⟩
  else if h2 : j.val < 25 then (s.ht ⟨1, by decide⟩).auth ⟨j.val - 15, by change j.val - 15 < 10; omega⟩
  else if h3 : j.val < 34 then (s.ht ⟨2, by decide⟩).auth ⟨j.val - 25, by change j.val - 25 < 9; omega⟩
  else (s.ht ⟨3, by decide⟩).auth ⟨j.val - 34, by have := j.isLt; unfold N_MERKLE at this; change j.val - 34 < 8; omega⟩

def sigQuint (s : Sig) (k : Fin N_QUINTS) : Fin 19 :=
  if h : k.val < N_CHAIN then (sigChainNode s ⟨k.val, h⟩).2.2
  else (sigMerkleNode s ⟨k.val - N_CHAIN, by have := k.isLt; unfold N_QUINTS N_CHAIN N_MERKLE at *; omega⟩).2.2

def sigFromNodes (getC : Fin N_CHAIN → NodeC) (getM : Fin N_MERKLE → NodeM)
    (salt : Salt) (c0 c1 c2 c3 : BitVec 23) (valid : Bool) : Sig :=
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
                    auth := fun h => getM ⟨5 + h.val, by have hh := h.isLt; change h.val < 10 at hh; unfold N_MERKLE; omega⟩
                    ctr := c0 }
      | ⟨1, _⟩ => { wots := fun c => getC ⟨72 + c.val, by have h := c.isLt; change c.val < 22 at h; unfold N_CHAIN; omega⟩
                    auth := fun h => getM ⟨15 + h.val, by have hh := h.isLt; change h.val < 10 at hh; unfold N_MERKLE; omega⟩
                    ctr := c1 }
      | ⟨2, _⟩ => { wots := fun c => getC ⟨94 + c.val, by have h := c.isLt; change c.val < 21 at h; unfold N_CHAIN; omega⟩
                    auth := fun h => getM ⟨25 + h.val, by have hh := h.isLt; change h.val < 9 at hh; unfold N_MERKLE; omega⟩
                    ctr := c2 }
      | ⟨3, _⟩ => { wots := fun c => getC ⟨115 + c.val, by have h := c.isLt; change c.val < 20 at h; unfold N_CHAIN; omega⟩
                    auth := fun h => getM ⟨34 + h.val, by have hh := h.isLt; change h.val < 8 at hh; unfold N_MERKLE; omega⟩
                    ctr := c3 }
    validTail := valid }

theorem sigChainNode_sigFromNodes (getC : Fin N_CHAIN → NodeC) (getM : Fin N_MERKLE → NodeM)
    (salt : Salt) (c0 c1 c2 c3 : BitVec 23) (v : Bool) (i : Fin N_CHAIN) :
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
                        have hi : i.val = 135 := by have := i.isLt; unfold N_CHAIN at this; omega
                        exact congrArg getC (Fin.ext hi.symm)

theorem sigMerkleNode_sigFromNodes (getC : Fin N_CHAIN → NodeC) (getM : Fin N_MERKLE → NodeM)
    (salt : Salt) (c0 c1 c2 c3 : BitVec 23) (v : Bool) (j : Fin N_MERKLE) :
    sigMerkleNode (sigFromNodes getC getM salt c0 c1 c2 c3 v) j = getM j := by
  unfold sigMerkleNode sigFromNodes; dsimp only
  by_cases h0 : j.val < 5
  · rw [dif_pos h0]
  · rw [dif_neg h0]
    by_cases h1 : j.val < 15
    · rw [dif_pos h1]; exact congrArg getM (Fin.ext (by dsimp; omega))
    · rw [dif_neg h1]
      by_cases h2 : j.val < 25
      · rw [dif_pos h2]; exact congrArg getM (Fin.ext (by dsimp; omega))
      · rw [dif_neg h2]
        by_cases h3 : j.val < 34
        · rw [dif_pos h3]; exact congrArg getM (Fin.ext (by dsimp; omega))
        · rw [dif_neg h3]; exact congrArg getM (Fin.ext (by dsimp; omega))

theorem sigFromNodes_sig (s : Sig) :
    sigFromNodes (sigChainNode s) (sigMerkleNode s) s.salt
      (s.ht ⟨0, by decide⟩).ctr (s.ht ⟨1, by decide⟩).ctr
      (s.ht ⟨2, by decide⟩).ctr (s.ht ⟨3, by decide⟩).ctr s.validTail = s := by
  cases s with
  | mk salt uP0 uP b0 bHi b5 bLo bL ht val =>
    rcases b5 with ⟨g5, e5⟩; rcases bL with ⟨gL, eL⟩
    unfold sigFromNodes; dsimp only
    rw [Sig.mk.injEq]
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · simp [sigChainNode]
    · funext i; simp [sigMerkleNode, i.isLt]
    · funext d; simp [sigChainNode, d.isLt]
    · funext r d
      have hr := r.isLt; have hd := d.isLt
      simp only [sigChainNode, show ¬ (4 + 4 * r.val + d.val < 4) by omega,
        show 4 + 4 * r.val + d.val < 20 by omega, ↓reduceDIte]
      have hdiv : (4 + 4 * r.val + d.val - 4) / 4 = r.val := by omega
      have hmod : (4 + 4 * r.val + d.val - 4) % 4 = d.val := by omega
      congr 1; exact Fin.ext hdiv; exact Fin.ext hmod
    · congr 1
      funext d; have hd := d.isLt
      simp only [sigChainNode, show ¬ (21 + d.val < 4) by omega, show ¬ (21 + d.val < 20) by omega,
        show 21 + d.val ≠ 20 by omega, show 21 + d.val < 25 by omega, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)
    · funext r d
      have hr := r.isLt; have hd := d.isLt
      simp only [sigChainNode, show ¬ (25 + 4 * r.val + d.val < 4) by omega,
        show ¬ (25 + 4 * r.val + d.val < 20) by omega, show 25 + 4 * r.val + d.val ≠ 20 by omega,
        show ¬ (25 + 4 * r.val + d.val < 25) by omega, show 25 + 4 * r.val + d.val < 45 by omega,
        ↓reduceDIte]
      have hdiv : (25 + 4 * r.val + d.val - 25) / 4 = r.val := by omega
      have hmod : (25 + 4 * r.val + d.val - 25) % 4 = d.val := by omega
      congr 1; exact Fin.ext hdiv; exact Fin.ext hmod
    · congr 1
      funext d; have hd := d.isLt
      simp only [sigChainNode, show ¬ (46 + d.val < 4) by omega, show ¬ (46 + d.val < 20) by omega,
        show 46 + d.val ≠ 20 by omega, show ¬ (46 + d.val < 25) by omega,
        show ¬ (46 + d.val < 45) by omega, show 46 + d.val ≠ 45 by omega,
        show 46 + d.val < 49 by omega, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)
    · funext l; fin_cases l
      · cases h : ht ⟨0, by decide⟩ with
        | mk w a c =>
          dsimp only; congr 1
          · funext k; have hk : k.val < 23 := k.isLt
            simp only [sigChainNode, h, show ¬ (49 + k.val < 4) by omega, show ¬ (49 + k.val < 20) by omega,
              show 49 + k.val ≠ 20 by omega, show ¬ (49 + k.val < 25) by omega,
              show ¬ (49 + k.val < 45) by omega, show 49 + k.val ≠ 45 by omega,
              show ¬ (49 + k.val < 49) by omega, show 49 + k.val < 72 by omega, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp; omega)
          · funext k; have hk : k.val < 10 := k.isLt
            simp only [sigMerkleNode, h, show ¬ (5 + k.val < 5) by omega, show 5 + k.val < 15 by omega, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp; omega)
      · cases h : ht ⟨1, by decide⟩ with
        | mk w a c =>
          dsimp only; congr 1
          · funext k; have hk : k.val < 22 := k.isLt
            simp only [sigChainNode, h, show ¬ (72 + k.val < 4) by omega, show ¬ (72 + k.val < 20) by omega,
              show 72 + k.val ≠ 20 by omega, show ¬ (72 + k.val < 25) by omega,
              show ¬ (72 + k.val < 45) by omega, show 72 + k.val ≠ 45 by omega,
              show ¬ (72 + k.val < 49) by omega, show ¬ (72 + k.val < 72) by omega,
              show 72 + k.val < 94 by omega, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp; omega)
          · funext k; have hk : k.val < 10 := k.isLt
            simp only [sigMerkleNode, h, show ¬ (15 + k.val < 5) by omega, show ¬ (15 + k.val < 15) by omega,
              show 15 + k.val < 25 by omega, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp; omega)
      · cases h : ht ⟨2, by decide⟩ with
        | mk w a c =>
          dsimp only; congr 1
          · funext k; have hk : k.val < 21 := k.isLt
            simp only [sigChainNode, h, show ¬ (94 + k.val < 4) by omega, show ¬ (94 + k.val < 20) by omega,
              show 94 + k.val ≠ 20 by omega, show ¬ (94 + k.val < 25) by omega,
              show ¬ (94 + k.val < 45) by omega, show 94 + k.val ≠ 45 by omega,
              show ¬ (94 + k.val < 49) by omega, show ¬ (94 + k.val < 72) by omega,
              show ¬ (94 + k.val < 94) by omega, show 94 + k.val < 115 by omega, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp; omega)
          · funext k; have hk : k.val < 9 := k.isLt
            simp only [sigMerkleNode, h, show ¬ (25 + k.val < 5) by omega, show ¬ (25 + k.val < 15) by omega,
              show ¬ (25 + k.val < 25) by omega, show 25 + k.val < 34 by omega, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp; omega)
      · cases h : ht ⟨3, by decide⟩ with
        | mk w a c =>
          dsimp only; congr 1
          · funext k; have hk : k.val < 20 := k.isLt
            simp only [sigChainNode, h, show ¬ (115 + k.val < 4) by omega, show ¬ (115 + k.val < 20) by omega,
              show 115 + k.val ≠ 20 by omega, show ¬ (115 + k.val < 25) by omega,
              show ¬ (115 + k.val < 45) by omega, show 115 + k.val ≠ 45 by omega,
              show ¬ (115 + k.val < 49) by omega, show ¬ (115 + k.val < 72) by omega,
              show ¬ (115 + k.val < 94) by omega, show ¬ (115 + k.val < 115) by omega,
              show 115 + k.val < 135 by omega, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp; omega)
          · funext k; have hk : k.val < 8 := k.isLt
            simp only [sigMerkleNode, h, show ¬ (34 + k.val < 5) by omega, show ¬ (34 + k.val < 15) by omega,
              show ¬ (34 + k.val < 25) by omega, show ¬ (34 + k.val < 34) by omega, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp; omega)

/-! ### Merkle Low (`4,624` b = `578` B) and Merkle Mid (`470` b) Packing & Unpacking -/

def encodeMerkleLo (getM : Fin N_MERKLE → NodeM) : BitVec 4624 :=
  let mU  : BitVec 560  := packChunks 112 5 (fun k => merkleLo112 (getM ⟨k.val, by unfold N_MERKLE; omega⟩))
  let m0c : BitVec 96   := carriedLo96 13 (getM ⟨5, by decide⟩)
  let m0u : BitVec 1008 := packChunks 112 9 (fun k => merkleLo112 (getM ⟨6 + k.val, by unfold N_MERKLE; omega⟩))
  let m1c : BitVec 96   := carriedLo96 13 (getM ⟨15, by decide⟩)
  let m1u : BitVec 1008 := packChunks 112 9 (fun k => merkleLo112 (getM ⟨16 + k.val, by unfold N_MERKLE; omega⟩))
  let m2c : BitVec 96   := carriedLo96 13 (getM ⟨25, by decide⟩)
  let m2u : BitVec 896  := packChunks 112 8 (fun k => merkleLo112 (getM ⟨26 + k.val, by unfold N_MERKLE; omega⟩))
  let m3c : BitVec 96   := carriedLo96 12 (getM ⟨34, by decide⟩)
  let m3u : BitVec 672  := packChunks 112 6 (fun k => merkleLo112 (getM ⟨35 + k.val, by unfold N_MERKLE; omega⟩))
  let m3h : BitVec 96   := hmsgLo96 (getM ⟨41, by decide⟩)
  ((((((((m3h ++ m3u) ++ m3c) ++ m2u) ++ m2c) ++ m1u) ++ m1c) ++ m0u) ++ m0c) ++ mU

def encodeMerkleMid (getM : Fin N_MERKLE → NodeM) : BitVec 470 :=
  let mmU  : BitVec 55 := packChunks 11 5 (fun k => merkleMid11 (getM ⟨k.val, by unfold N_MERKLE; omega⟩))
  let mm0c : BitVec 14 := carriedMid 13 (getM ⟨5, by decide⟩)
  let mm0u : BitVec 99 := packChunks 11 9 (fun k => merkleMid11 (getM ⟨6 + k.val, by unfold N_MERKLE; omega⟩))
  let mm1c : BitVec 14 := carriedMid 13 (getM ⟨15, by decide⟩)
  let mm1u : BitVec 99 := packChunks 11 9 (fun k => merkleMid11 (getM ⟨16 + k.val, by unfold N_MERKLE; omega⟩))
  let mm2c : BitVec 14 := carriedMid 13 (getM ⟨25, by decide⟩)
  let mm2u : BitVec 88 := packChunks 11 8 (fun k => merkleMid11 (getM ⟨26 + k.val, by unfold N_MERKLE; omega⟩))
  let mm3c : BitVec 15 := carriedMid 12 (getM ⟨34, by decide⟩)
  let mm3u : BitVec 66 := packChunks 11 6 (fun k => merkleMid11 (getM ⟨35 + k.val, by unfold N_MERKLE; omega⟩))
  let mm3h : BitVec 6  := hmsgMid6 (getM ⟨41, by decide⟩)
  ((((((((mm3h ++ mm3u) ++ mm3c) ++ mm2u) ++ mm2c) ++ mm1u) ++ mm1c) ++ mm0u) ++ mm0c) ++ mmU

def decodeMerkleNode (merkleLo : BitVec 4624) (mMid : BitVec 470) (qMsgHi : Nat)
    (q : Fin N_MERKLE → Fin 19) (j : Fin N_MERKLE) : NodeM :=
  if _h0 : j.val < 5 then
    mkNodeM ((merkleLo.extractLsb' 0 560).extractLsb' (112 * j.val) 112)
            ((mMid.extractLsb' 0 55).extractLsb' (11 * j.val) 11) (q j)
  else if _h1 : j.val = 5 then
    mkCarriedNodeM 13 (merkleLo.extractLsb' 560 96) (mMid.extractLsb' 55 14) (q j)
  else if _h2 : j.val < 15 then
    mkNodeM ((merkleLo.extractLsb' 656 1008).extractLsb' (112 * (j.val - 6)) 112)
            ((mMid.extractLsb' 69 99).extractLsb' (11 * (j.val - 6)) 11) (q j)
  else if _h3 : j.val = 15 then
    mkCarriedNodeM 13 (merkleLo.extractLsb' 1664 96) (mMid.extractLsb' 168 14) (q j)
  else if _h4 : j.val < 25 then
    mkNodeM ((merkleLo.extractLsb' 1760 1008).extractLsb' (112 * (j.val - 16)) 112)
            ((mMid.extractLsb' 182 99).extractLsb' (11 * (j.val - 16)) 11) (q j)
  else if _h5 : j.val = 25 then
    mkCarriedNodeM 13 (merkleLo.extractLsb' 2768 96) (mMid.extractLsb' 281 14) (q j)
  else if _h6 : j.val < 34 then
    mkNodeM ((merkleLo.extractLsb' 2864 896).extractLsb' (112 * (j.val - 26)) 112)
            ((mMid.extractLsb' 295 88).extractLsb' (11 * (j.val - 26)) 11) (q j)
  else if _h7 : j.val = 34 then
    mkCarriedNodeM 12 (merkleLo.extractLsb' 3760 96) (mMid.extractLsb' 383 15) (q j)
  else if _h8 : j.val < 41 then
    mkNodeM ((merkleLo.extractLsb' 3856 672).extractLsb' (112 * (j.val - 35)) 112)
            ((mMid.extractLsb' 398 66).extractLsb' (11 * (j.val - 35)) 11) (q j)
  else
    mkHMsgNodeM (merkleLo.extractLsb' 4528 96) (mMid.extractLsb' 464 6) qMsgHi (q j)

private theorem decodeMerkleNode_quint (merkleLo : BitVec 4624) (mMid : BitVec 470) (qMsgHi : Nat)
    (q : Fin N_MERKLE → Fin 19) (j : Fin N_MERKLE) :
    (decodeMerkleNode merkleLo mMid qMsgHi q j).2.2 = q j := by
  unfold decodeMerkleNode
  split_ifs <;> rfl

private theorem decodeMerkleNode_encode (getM : Fin N_MERKLE → NodeM)
    (hc0 : carryTarget ⟨0, by decide⟩ (getM ⟨5, by decide⟩) = 0)
    (hc1 : carryTarget ⟨1, by decide⟩ (getM ⟨15, by decide⟩) = 0)
    (hc2 : carryTarget ⟨2, by decide⟩ (getM ⟨25, by decide⟩) = 0)
    (hc3 : carryTarget ⟨3, by decide⟩ (getM ⟨34, by decide⟩) = 0)
    (hh3 : (getM ⟨41, by decide⟩).1.toNat < HMSG_Q_MSG_CAP)
    (j : Fin N_MERKLE) :
    decodeMerkleNode (encodeMerkleLo getM) (encodeMerkleMid getM) (hmsgQHi (getM ⟨41, by decide⟩))
      (fun k => (getM k).2.2) j = getM j := by
  unfold decodeMerkleNode encodeMerkleLo encodeMerkleMid
  by_cases h0 : j.val < 5
  · rw [dif_pos h0, extract_append_lo, extract_append_lo]
    rw [extractChunk_packChunks (w := 112) (k := 5) _ ⟨j.val, h0⟩,
        extractChunk_packChunks (w := 11) (k := 5) _ ⟨j.val, h0⟩]
    exact mkNodeM_parts (getM j)
  · rw [dif_neg h0]
    by_cases h1 : j.val = 5
    · rw [dif_pos h1, extract_append_shift _ _ (by decide), extract_append_lo,
          extract_append_shift _ _ (by decide), extract_append_lo]
      have hj : j = ⟨5, by decide⟩ := Fin.ext h1
      subst hj; exact mkCarriedNodeM_parts ⟨0, by decide⟩ _ hc0
    · rw [dif_neg h1]
      by_cases h2 : j.val < 15
      · rw [dif_pos h2]
        rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
        rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
        rw [extractChunk_packChunks (w := 112) (k := 9) _ ⟨j.val - 6, by omega⟩,
            extractChunk_packChunks (w := 11) (k := 9) _ ⟨j.val - 6, by omega⟩]
        have hj : (⟨6 + (j.val - 6), by omega⟩ : Fin N_MERKLE) = j := Fin.ext (by dsimp; omega)
        rw [hj, mkNodeM_parts]
      · rw [dif_neg h2]
        by_cases h3 : j.val = 15
        · rw [dif_pos h3]
          rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
              extract_append_shift _ _ (by decide), extract_append_lo]
          rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
              extract_append_shift _ _ (by decide), extract_append_lo]
          have hj : j = ⟨15, by decide⟩ := Fin.ext h3
          subst hj; exact mkCarriedNodeM_parts ⟨1, by decide⟩ _ hc1
        · rw [dif_neg h3]
          by_cases h4 : j.val < 25
          · rw [dif_pos h4]
            rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
            rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
            rw [extractChunk_packChunks (w := 112) (k := 9) _ ⟨j.val - 16, by omega⟩,
                extractChunk_packChunks (w := 11) (k := 9) _ ⟨j.val - 16, by omega⟩]
            have hj : (⟨16 + (j.val - 16), by omega⟩ : Fin N_MERKLE) = j := Fin.ext (by dsimp; omega)
            rw [hj, mkNodeM_parts]
          · rw [dif_neg h4]
            by_cases h5 : j.val = 25
            · rw [dif_pos h5]
              rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                  extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                  extract_append_shift _ _ (by decide), extract_append_lo]
              rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                  extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                  extract_append_shift _ _ (by decide), extract_append_lo]
              have hj : j = ⟨25, by decide⟩ := Fin.ext h5
              subst hj; exact mkCarriedNodeM_parts ⟨2, by decide⟩ _ hc2
            · rw [dif_neg h5]
              by_cases h6 : j.val < 34
              · rw [dif_pos h6]
                rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                    extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                    extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
                rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                    extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                    extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
                rw [extractChunk_packChunks (w := 112) (k := 8) _ ⟨j.val - 26, by omega⟩,
                    extractChunk_packChunks (w := 11) (k := 8) _ ⟨j.val - 26, by omega⟩]
                have hj : (⟨26 + (j.val - 26), by omega⟩ : Fin N_MERKLE) = j := Fin.ext (by dsimp; omega)
                rw [hj, mkNodeM_parts]
              · rw [dif_neg h6]
                by_cases h7 : j.val = 34
                · rw [dif_pos h7]
                  rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                      extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                      extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                      extract_append_shift _ _ (by decide), extract_append_lo]
                  rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                      extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                      extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                      extract_append_shift _ _ (by decide), extract_append_lo]
                  have hj : j = ⟨34, by decide⟩ := Fin.ext h7
                  subst hj; exact mkCarriedNodeM_parts ⟨3, by decide⟩ _ hc3
                · rw [dif_neg h7]
                  by_cases h8 : j.val < 41
                  · rw [dif_pos h8]
                    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
                    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
                    rw [extractChunk_packChunks (w := 112) (k := 6) _ ⟨j.val - 35, by omega⟩,
                        extractChunk_packChunks (w := 11) (k := 6) _ ⟨j.val - 35, by omega⟩]
                    have hj : (⟨35 + (j.val - 35), by omega⟩ : Fin N_MERKLE) = j := Fin.ext (by dsimp; omega)
                    rw [hj, mkNodeM_parts]
                  · rw [dif_neg h8]
                    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_hi]
                    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_hi]
                    have hj : j = ⟨41, by decide⟩ := by
                      apply Fin.ext; dsimp; have := j.isLt; unfold N_MERKLE at this; omega
                    subst hj; exact mkHMsgNodeM_parts _ hh3

private theorem encodeMerkleLo_decode (merkleLo : BitVec 4624) (mMid : BitVec 470)
    (qMsgHi : Nat) (q : Fin N_MERKLE → Fin 19) :
    encodeMerkleLo (decodeMerkleNode merkleLo mMid qMsgHi q) = merkleLo := by
  unfold encodeMerkleLo
  have hU : packChunks 112 5 (fun k => merkleLo112 (decodeMerkleNode merkleLo mMid qMsgHi q ⟨k.val, by unfold N_MERKLE; omega⟩)) =
      merkleLo.extractLsb' 0 560 := by
    have hf : (fun k : Fin 5 => merkleLo112 (decodeMerkleNode merkleLo mMid qMsgHi q ⟨k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 5 => (merkleLo.extractLsb' 0 560).extractLsb' (112 * k.val) 112) := by
      funext k; simp only [decodeMerkleNode, k.isLt, ↓reduceDIte, merkleLo112_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h0c : carriedLo96 13 (decodeMerkleNode merkleLo mMid qMsgHi q ⟨5, by decide⟩) =
      merkleLo.extractLsb' 560 96 := by
    simp only [decodeMerkleNode, show ¬ (5 < 5) by decide, ↓reduceDIte]
    exact carriedLo96_mkCarriedNodeM 13 (by decide) _ _ _
  have h0u : packChunks 112 9 (fun k => merkleLo112 (decodeMerkleNode merkleLo mMid qMsgHi q ⟨6 + k.val, by unfold N_MERKLE; omega⟩)) =
      merkleLo.extractLsb' 656 1008 := by
    have hf : (fun k : Fin 9 => merkleLo112 (decodeMerkleNode merkleLo mMid qMsgHi q ⟨6 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 9 => (merkleLo.extractLsb' 656 1008).extractLsb' (112 * k.val) 112) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (6 + k.val < 5) by omega, show 6 + k.val ≠ 5 by omega,
        show 6 + k.val < 15 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleLo112_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h1c : carriedLo96 13 (decodeMerkleNode merkleLo mMid qMsgHi q ⟨15, by decide⟩) =
      merkleLo.extractLsb' 1664 96 := by
    simp only [decodeMerkleNode, show ¬ (15 < 5) by decide, show (15 : Nat) ≠ 5 by decide,
      show ¬ (15 < 15) by decide, ↓reduceDIte]
    exact carriedLo96_mkCarriedNodeM 13 (by decide) _ _ _
  have h1u : packChunks 112 9 (fun k => merkleLo112 (decodeMerkleNode merkleLo mMid qMsgHi q ⟨16 + k.val, by unfold N_MERKLE; omega⟩)) =
      merkleLo.extractLsb' 1760 1008 := by
    have hf : (fun k : Fin 9 => merkleLo112 (decodeMerkleNode merkleLo mMid qMsgHi q ⟨16 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 9 => (merkleLo.extractLsb' 1760 1008).extractLsb' (112 * k.val) 112) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (16 + k.val < 5) by omega, show 16 + k.val ≠ 5 by omega,
        show ¬ (16 + k.val < 15) by omega, show 16 + k.val ≠ 15 by omega,
        show 16 + k.val < 25 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleLo112_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h2c : carriedLo96 13 (decodeMerkleNode merkleLo mMid qMsgHi q ⟨25, by decide⟩) =
      merkleLo.extractLsb' 2768 96 := by
    simp only [decodeMerkleNode, show ¬ (25 < 5) by decide, show (25 : Nat) ≠ 5 by decide,
      show ¬ (25 < 15) by decide, show (25 : Nat) ≠ 15 by decide, show ¬ (25 < 25) by decide, ↓reduceDIte]
    exact carriedLo96_mkCarriedNodeM 13 (by decide) _ _ _
  have h2u : packChunks 112 8 (fun k => merkleLo112 (decodeMerkleNode merkleLo mMid qMsgHi q ⟨26 + k.val, by unfold N_MERKLE; omega⟩)) =
      merkleLo.extractLsb' 2864 896 := by
    have hf : (fun k : Fin 8 => merkleLo112 (decodeMerkleNode merkleLo mMid qMsgHi q ⟨26 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 8 => (merkleLo.extractLsb' 2864 896).extractLsb' (112 * k.val) 112) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (26 + k.val < 5) by omega, show 26 + k.val ≠ 5 by omega,
        show ¬ (26 + k.val < 15) by omega, show 26 + k.val ≠ 15 by omega,
        show ¬ (26 + k.val < 25) by omega, show 26 + k.val ≠ 25 by omega,
        show 26 + k.val < 34 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleLo112_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h3c : carriedLo96 12 (decodeMerkleNode merkleLo mMid qMsgHi q ⟨34, by decide⟩) =
      merkleLo.extractLsb' 3760 96 := by
    simp only [decodeMerkleNode, show ¬ (34 < 5) by decide, show (34 : Nat) ≠ 5 by decide,
      show ¬ (34 < 15) by decide, show (34 : Nat) ≠ 15 by decide, show ¬ (34 < 25) by decide,
      show (34 : Nat) ≠ 25 by decide, show ¬ (34 < 34) by decide, ↓reduceDIte]
    exact carriedLo96_mkCarriedNodeM 12 (by decide) _ _ _
  have h3u : packChunks 112 6 (fun k => merkleLo112 (decodeMerkleNode merkleLo mMid qMsgHi q ⟨35 + k.val, by unfold N_MERKLE; omega⟩)) =
      merkleLo.extractLsb' 3856 672 := by
    have hf : (fun k : Fin 6 => merkleLo112 (decodeMerkleNode merkleLo mMid qMsgHi q ⟨35 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 6 => (merkleLo.extractLsb' 3856 672).extractLsb' (112 * k.val) 112) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (35 + k.val < 5) by omega, show 35 + k.val ≠ 5 by omega,
        show ¬ (35 + k.val < 15) by omega, show 35 + k.val ≠ 15 by omega,
        show ¬ (35 + k.val < 25) by omega, show 35 + k.val ≠ 25 by omega,
        show ¬ (35 + k.val < 34) by omega, show 35 + k.val ≠ 34 by omega,
        show 35 + k.val < 41 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleLo112_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h3h : hmsgLo96 (decodeMerkleNode merkleLo mMid qMsgHi q ⟨41, by decide⟩) =
      merkleLo.extractLsb' 4528 96 := by
    simp only [decodeMerkleNode, show ¬ (41 < 5) by decide, show (41 : Nat) ≠ 5 by decide,
      show ¬ (41 < 15) by decide, show (41 : Nat) ≠ 15 by decide, show ¬ (41 < 25) by decide,
      show (41 : Nat) ≠ 25 by decide, show ¬ (41 < 34) by decide, show (41 : Nat) ≠ 34 by decide,
      show ¬ (41 < 41) by decide, ↓reduceDIte]
    exact hmsgLo96_mkHMsgNodeM _ _ _ _
  dsimp only
  rw [hU, h0c, h0u, h1c, h1u, h2c, h2u, h3c, h3u, h3h]
  rw [append_extract_cat 3856 672 96 merkleLo,
      append_extract_cat 3760 96 (96 + 672) merkleLo,
      append_extract_cat 2864 896 (96 + 672 + 96) merkleLo,
      append_extract_cat 2768 96 (96 + 672 + 96 + 896) merkleLo,
      append_extract_cat 1760 1008 (96 + 672 + 96 + 896 + 96) merkleLo,
      append_extract_cat 1664 96 (96 + 672 + 96 + 896 + 96 + 1008) merkleLo,
      append_extract_cat 656 1008 (96 + 672 + 96 + 896 + 96 + 1008 + 96) merkleLo,
      append_extract_cat 560 96 (96 + 672 + 96 + 896 + 96 + 1008 + 96 + 1008) merkleLo,
      append_extract_cat 0 560 (96 + 672 + 96 + 896 + 96 + 1008 + 96 + 1008 + 96) merkleLo]
  exact extractLsb'_self merkleLo

private theorem encodeMerkleMid_decode (merkleLo : BitVec 4624) (mMid : BitVec 470)
    (qMsgHi : Nat) (q : Fin N_MERKLE → Fin 19) :
    encodeMerkleMid (decodeMerkleNode merkleLo mMid qMsgHi q) = mMid := by
  unfold encodeMerkleMid
  have hU : packChunks 11 5 (fun k => merkleMid11 (decodeMerkleNode merkleLo mMid qMsgHi q ⟨k.val, by unfold N_MERKLE; omega⟩)) =
      mMid.extractLsb' 0 55 := by
    have hf : (fun k : Fin 5 => merkleMid11 (decodeMerkleNode merkleLo mMid qMsgHi q ⟨k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 5 => (mMid.extractLsb' 0 55).extractLsb' (11 * k.val) 11) := by
      funext k; simp only [decodeMerkleNode, k.isLt, ↓reduceDIte, merkleMid11_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h0c : carriedMid 13 (decodeMerkleNode merkleLo mMid qMsgHi q ⟨5, by decide⟩) =
      mMid.extractLsb' 55 14 := by
    simp only [decodeMerkleNode, show ¬ (5 < 5) by decide, ↓reduceDIte]
    exact carriedMid_mkCarriedNodeM 13 (by decide) _ _ _
  have h0u : packChunks 11 9 (fun k => merkleMid11 (decodeMerkleNode merkleLo mMid qMsgHi q ⟨6 + k.val, by unfold N_MERKLE; omega⟩)) =
      mMid.extractLsb' 69 99 := by
    have hf : (fun k : Fin 9 => merkleMid11 (decodeMerkleNode merkleLo mMid qMsgHi q ⟨6 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 9 => (mMid.extractLsb' 69 99).extractLsb' (11 * k.val) 11) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (6 + k.val < 5) by omega, show 6 + k.val ≠ 5 by omega,
        show 6 + k.val < 15 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleMid11_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h1c : carriedMid 13 (decodeMerkleNode merkleLo mMid qMsgHi q ⟨15, by decide⟩) =
      mMid.extractLsb' 168 14 := by
    simp only [decodeMerkleNode, show ¬ (15 < 5) by decide, show (15 : Nat) ≠ 5 by decide,
      show ¬ (15 < 15) by decide, ↓reduceDIte]
    exact carriedMid_mkCarriedNodeM 13 (by decide) _ _ _
  have h1u : packChunks 11 9 (fun k => merkleMid11 (decodeMerkleNode merkleLo mMid qMsgHi q ⟨16 + k.val, by unfold N_MERKLE; omega⟩)) =
      mMid.extractLsb' 182 99 := by
    have hf : (fun k : Fin 9 => merkleMid11 (decodeMerkleNode merkleLo mMid qMsgHi q ⟨16 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 9 => (mMid.extractLsb' 182 99).extractLsb' (11 * k.val) 11) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (16 + k.val < 5) by omega, show 16 + k.val ≠ 5 by omega,
        show ¬ (16 + k.val < 15) by omega, show 16 + k.val ≠ 15 by omega,
        show 16 + k.val < 25 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleMid11_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h2c : carriedMid 13 (decodeMerkleNode merkleLo mMid qMsgHi q ⟨25, by decide⟩) =
      mMid.extractLsb' 281 14 := by
    simp only [decodeMerkleNode, show ¬ (25 < 5) by decide, show (25 : Nat) ≠ 5 by decide,
      show ¬ (25 < 15) by decide, show (25 : Nat) ≠ 15 by decide, show ¬ (25 < 25) by decide, ↓reduceDIte]
    exact carriedMid_mkCarriedNodeM 13 (by decide) _ _ _
  have h2u : packChunks 11 8 (fun k => merkleMid11 (decodeMerkleNode merkleLo mMid qMsgHi q ⟨26 + k.val, by unfold N_MERKLE; omega⟩)) =
      mMid.extractLsb' 295 88 := by
    have hf : (fun k : Fin 8 => merkleMid11 (decodeMerkleNode merkleLo mMid qMsgHi q ⟨26 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 8 => (mMid.extractLsb' 295 88).extractLsb' (11 * k.val) 11) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (26 + k.val < 5) by omega, show 26 + k.val ≠ 5 by omega,
        show ¬ (26 + k.val < 15) by omega, show 26 + k.val ≠ 15 by omega,
        show ¬ (26 + k.val < 25) by omega, show 26 + k.val ≠ 25 by omega,
        show 26 + k.val < 34 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleMid11_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h3c : carriedMid 12 (decodeMerkleNode merkleLo mMid qMsgHi q ⟨34, by decide⟩) =
      mMid.extractLsb' 383 15 := by
    simp only [decodeMerkleNode, show ¬ (34 < 5) by decide, show (34 : Nat) ≠ 5 by decide,
      show ¬ (34 < 15) by decide, show (34 : Nat) ≠ 15 by decide, show ¬ (34 < 25) by decide,
      show (34 : Nat) ≠ 25 by decide, show ¬ (34 < 34) by decide, ↓reduceDIte]
    exact carriedMid_mkCarriedNodeM 12 (by decide) _ _ _
  have h3u : packChunks 11 6 (fun k => merkleMid11 (decodeMerkleNode merkleLo mMid qMsgHi q ⟨35 + k.val, by unfold N_MERKLE; omega⟩)) =
      mMid.extractLsb' 398 66 := by
    have hf : (fun k : Fin 6 => merkleMid11 (decodeMerkleNode merkleLo mMid qMsgHi q ⟨35 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 6 => (mMid.extractLsb' 398 66).extractLsb' (11 * k.val) 11) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (35 + k.val < 5) by omega, show 35 + k.val ≠ 5 by omega,
        show ¬ (35 + k.val < 15) by omega, show 35 + k.val ≠ 15 by omega,
        show ¬ (35 + k.val < 25) by omega, show 35 + k.val ≠ 25 by omega,
        show ¬ (35 + k.val < 34) by omega, show 35 + k.val ≠ 34 by omega,
        show 35 + k.val < 41 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleMid11_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h3h : hmsgMid6 (decodeMerkleNode merkleLo mMid qMsgHi q ⟨41, by decide⟩) =
      mMid.extractLsb' 464 6 := by
    simp only [decodeMerkleNode, show ¬ (41 < 5) by decide, show (41 : Nat) ≠ 5 by decide,
      show ¬ (41 < 15) by decide, show (41 : Nat) ≠ 15 by decide, show ¬ (41 < 25) by decide,
      show (41 : Nat) ≠ 25 by decide, show ¬ (41 < 34) by decide, show (41 : Nat) ≠ 34 by decide,
      show ¬ (41 < 41) by decide, ↓reduceDIte]
    exact hmsgMid6_mkHMsgNodeM _ _ _ _
  dsimp only
  rw [hU, h0c, h0u, h1c, h1u, h2c, h2u, h3c, h3u, h3h]
  rw [append_extract_cat 398 66 6 mMid,
      append_extract_cat 383 15 (6 + 66) mMid,
      append_extract_cat 295 88 (6 + 66 + 15) mMid,
      append_extract_cat 281 14 (6 + 66 + 15 + 88) mMid,
      append_extract_cat 182 99 (6 + 66 + 15 + 88 + 14) mMid,
      append_extract_cat 168 14 (6 + 66 + 15 + 88 + 14 + 99) mMid,
      append_extract_cat 69 99 (6 + 66 + 15 + 88 + 14 + 99 + 14) mMid,
      append_extract_cat 55 14 (6 + 66 + 15 + 88 + 14 + 99 + 14 + 99) mMid,
      append_extract_cat 0 55 (6 + 66 + 15 + 88 + 14 + 99 + 14 + 99 + 14) mMid]
  exact extractLsb'_self mMid

/-! ### Top-Level `encodeSig` & `decodeSig` (`2,867 B` = `22,936` bits) -/

def encodeSig (s : Sig) : Bytes SIG_BYTES :=
  let chainLo : BitVec 16320 := packChunks 120 N_CHAIN (fun i => chainLo120 (sigChainNode s i))
  let merkleLo : BitVec 4624 := encodeMerkleLo (sigMerkleNode s)
  let allMid : BitVec 1014 :=
    encodeMerkleMid (sigMerkleNode s) ++ packChunks 4 N_CHAIN (fun i => chainMid4 (sigChainNode s i))
  let midLo : BitVec 968 := allMid.extractLsb' 0 968
  let remMid : BitVec 46 := allMid.extractLsb' 968 46
  let c0 : BitVec 23 := (s.ht ⟨0, by decide⟩).ctr
  let c1 : BitVec 23 := (s.ht ⟨1, by decide⟩).ctr
  let c2 : BitVec 23 := (s.ht ⟨2, by decide⟩).ctr
  let c3 : BitVec 23 := (s.ht ⟨3, by decide⟩).ctr
  let c0Lo : BitVec 18 := c0.extractLsb' 0 18
  let c1Lo : BitVec 18 := c1.extractLsb' 0 18
  let c2Lo : BitVec 18 := c2.extractLsb' 0 18
  let c3Lo : BitVec 18 := c3.extractLsb' 0 18
  let qMsgHi : Nat := hmsgQHi ((s.ht ⟨3, by decide⟩).auth authTop7)
  let c0Hi : Nat := (c0.toNat / 2 ^ 18) % 21
  let c1Hi : Nat := (c1.toNat / 2 ^ 18) % 18
  let c2Hi : Nat := (c2.toNat / 2 ^ 18) % 17
  let c3Hi : Nat := (c3.toNat / 2 ^ 18) % 14
  let topBits : BitVec TOP_BITS := ((((c3Lo ++ c2Lo) ++ c1Lo) ++ c0Lo) ++ s.salt) ++ remMid
  let mixNat : Nat := qMsgHi + 18 * (c0Hi + 21 * (c1Hi + 18 * (c2Hi + 17 * (c3Hi + 14 * topBits.toNat))))
  let tail1024 : BitVec 1024 := BitVec.ofNat 1024 (pack5Nat N_QUINTS (sigQuint s) + 19 ^ N_QUINTS * mixNat)
  ((tail1024 ++ midLo) ++ merkleLo) ++ chainLo

private def decodeSigParts (chainLo : BitVec 16320) (merkleLo : BitVec 4624)
    (midLo : BitVec 968) (tail1024 : BitVec 1024) : Sig :=
  let tailNat : Nat := tail1024.toNat
  let valid : Bool := decide (tailNat < TAIL_LIMIT)
  let qNat : Nat := tailNat % 19 ^ N_QUINTS
  let r0 : Nat := tailNat / 19 ^ N_QUINTS
  let qMsgHi : Nat := r0 % 18
  let r1 : Nat := r0 / 18
  let ctr0Hi : Nat := r1 % 21
  let r2 : Nat := r1 / 21
  let ctr1Hi : Nat := r2 % 18
  let r3 : Nat := r2 / 18
  let ctr2Hi : Nat := r3 % 17
  let r4 : Nat := r3 / 17
  let ctr3Hi : Nat := r4 % 14
  let topNat : Nat := r4 / 14
  let topBits : BitVec TOP_BITS := BitVec.ofNat TOP_BITS topNat
  let remMid : BitVec 46 := topBits.extractLsb' 0 46
  let salt : Salt := topBits.extractLsb' 46 129
  let ctr0Lo : BitVec 18 := topBits.extractLsb' 175 18
  let ctr1Lo : BitVec 18 := topBits.extractLsb' 193 18
  let ctr2Lo : BitVec 18 := topBits.extractLsb' 211 18
  let ctr3Lo : BitVec 18 := topBits.extractLsb' 229 18
  let ctr0 : BitVec 23 := BitVec.ofNat 23 (ctr0Lo.toNat + 2 ^ 18 * ctr0Hi)
  let ctr1 : BitVec 23 := BitVec.ofNat 23 (ctr1Lo.toNat + 2 ^ 18 * ctr1Hi)
  let ctr2 : BitVec 23 := BitVec.ofNat 23 (ctr2Lo.toNat + 2 ^ 18 * ctr2Hi)
  let ctr3 : BitVec 23 := BitVec.ofNat 23 (ctr3Lo.toNat + 2 ^ 18 * ctr3Hi)
  let allMid : BitVec 1014 := remMid ++ midLo
  let cMid : BitVec 544 := allMid.extractLsb' 0 544
  let mMid : BitVec 470 := allMid.extractLsb' 544 470
  let getC : Fin N_CHAIN → NodeC := fun i =>
    mkNodeC (chainLo.extractLsb' (120 * i.val) 120)
            (cMid.extractLsb' (4 * i.val) 4)
            ⟨(qNat / 19 ^ i.val) % 19, Nat.mod_lt _ (by decide)⟩
  let getM : Fin N_MERKLE → NodeM :=
    decodeMerkleNode merkleLo mMid qMsgHi
      (fun j => ⟨(qNat / 19 ^ (N_CHAIN + j.val)) % 19, Nat.mod_lt _ (by decide)⟩)
  sigFromNodes getC getM salt ctr0 ctr1 ctr2 ctr3 valid

def decodeSig (raw : Bytes SIG_BYTES) : Sig :=
  decodeSigParts (raw.extractLsb' 0 16320) (raw.extractLsb' 16320 4624)
    (raw.extractLsb' 20944 968) (raw.extractLsb' 21912 1024)

/-! ### Canonical Bijection Theorems (`decode_cleared`, `decode_ctr`, `decode_encode`, `encode_decode`) -/

theorem decode_cleared (raw : Bytes SIG_BYTES) : CarryCleared (decodeSig raw) := by
  unfold CarryCleared decodeSig decodeSigParts sigFromNodes
  refine ⟨fun l => ?_, ?_⟩
  · fin_cases l
    · dsimp only [authZero, decodeMerkleNode]
      simp only [show ¬ (5 < 5) by decide, ↓reduceDIte]
      exact carryTarget_mkCarriedNodeM ⟨0, by decide⟩ _ _ _
    · dsimp only [authZero, decodeMerkleNode]
      simp only [show ¬ (15 < 5) by decide, show (15 : Nat) ≠ 5 by decide,
        show ¬ (15 < 15) by decide, ↓reduceDIte]
      exact carryTarget_mkCarriedNodeM ⟨1, by decide⟩ _ _ _
    · dsimp only [authZero, decodeMerkleNode]
      simp only [show ¬ (25 < 5) by decide, show (25 : Nat) ≠ 5 by decide,
        show ¬ (25 < 15) by decide, show (25 : Nat) ≠ 15 by decide,
        show ¬ (25 < 25) by decide, ↓reduceDIte]
      exact carryTarget_mkCarriedNodeM ⟨2, by decide⟩ _ _ _
    · dsimp only [authZero, decodeMerkleNode]
      simp only [show ¬ (34 < 5) by decide, show (34 : Nat) ≠ 5 by decide,
        show ¬ (34 < 15) by decide, show (34 : Nat) ≠ 15 by decide,
        show ¬ (34 < 25) by decide, show (34 : Nat) ≠ 25 by decide,
        show ¬ (34 < 34) by decide, ↓reduceDIte]
      exact carryTarget_mkCarriedNodeM ⟨3, by decide⟩ _ _ _
  · dsimp only [authTop7, decodeMerkleNode]
    simp only [show ¬ (41 < 5) by decide, show (41 : Nat) ≠ 5 by decide,
      show ¬ (41 < 15) by decide, show (41 : Nat) ≠ 15 by decide,
      show ¬ (41 < 25) by decide, show (41 : Nat) ≠ 25 by decide,
      show ¬ (41 < 34) by decide, show (41 : Nat) ≠ 34 by decide,
      show ¬ (41 < 41) by decide, ↓reduceDIte]
    exact mkHMsgNodeM_lo_lt _ _ _ _

theorem decode_ctr (raw : Bytes SIG_BYTES) : CtrInBounds (decodeSig raw) := by
  intro l
  unfold decodeSig decodeSigParts sigFromNodes
  let r0 := (raw.extractLsb' 21912 1024).toNat / 19 ^ N_QUINTS
  let r1 := r0 / 18
  let r2 := r1 / 21
  let r3 := r2 / 18
  let r4 := r3 / 17
  let topBits := BitVec.ofNat TOP_BITS (r4 / 14)
  fin_cases l
  · dsimp only [htCtrCap]
    change (BitVec.ofNat 23 ((topBits.extractLsb' 175 18).toNat + 2 ^ 18 * (r1 % 21))).toNat < 21 * 2 ^ 18
    have hlo : (topBits.extractLsb' 175 18).toNat < 2 ^ 18 := BitVec.isLt _
    have hhi : r1 % 21 < 21 := Nat.mod_lt _ (by decide)
    have h23 : (topBits.extractLsb' 175 18).toNat + 2 ^ 18 * (r1 % 21) < 2 ^ 23 := by omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h23]; omega
  · dsimp only [htCtrCap]
    change (BitVec.ofNat 23 ((topBits.extractLsb' 193 18).toNat + 2 ^ 18 * (r2 % 18))).toNat < 18 * 2 ^ 18
    have hlo : (topBits.extractLsb' 193 18).toNat < 2 ^ 18 := BitVec.isLt _
    have hhi : r2 % 18 < 18 := Nat.mod_lt _ (by decide)
    have h23 : (topBits.extractLsb' 193 18).toNat + 2 ^ 18 * (r2 % 18) < 2 ^ 23 := by omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h23]; omega
  · dsimp only [htCtrCap]
    change (BitVec.ofNat 23 ((topBits.extractLsb' 211 18).toNat + 2 ^ 18 * (r3 % 17))).toNat < 17 * 2 ^ 18
    have hlo : (topBits.extractLsb' 211 18).toNat < 2 ^ 18 := BitVec.isLt _
    have hhi : r3 % 17 < 17 := Nat.mod_lt _ (by decide)
    have h23 : (topBits.extractLsb' 211 18).toNat + 2 ^ 18 * (r3 % 17) < 2 ^ 23 := by omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h23]; omega
  · dsimp only [htCtrCap]
    change (BitVec.ofNat 23 ((topBits.extractLsb' 229 18).toNat + 2 ^ 18 * (r4 % 14))).toNat < 14 * 2 ^ 18
    have hlo : (topBits.extractLsb' 229 18).toNat < 2 ^ 18 := BitVec.isLt _
    have hhi : r4 % 14 < 14 := Nat.mod_lt _ (by decide)
    have h23 : (topBits.extractLsb' 229 18).toNat + 2 ^ 18 * (r4 % 14) < 2 ^ 23 := by omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h23]; omega

private theorem decodeSigParts_rewrite (chainLo : BitVec 16320) (merkleLo : BitVec 4624)
    (midLo : BitVec 968) (tail1024 : BitVec 1024)
    (qNat r0 qMsgHi r1 ctr0Hi r2 ctr1Hi r3 ctr2Hi r4 ctr3Hi topNat : Nat)
    (topBits : BitVec TOP_BITS) (allMid : BitVec 1014)
    (hlt : tail1024.toNat < TAIL_LIMIT)
    (hq : tail1024.toNat % 19 ^ N_QUINTS = qNat)
    (hr0 : tail1024.toNat / 19 ^ N_QUINTS = r0)
    (hqm : r0 % 18 = qMsgHi)
    (hr1 : r0 / 18 = r1)
    (hc0h : r1 % 21 = ctr0Hi)
    (hr2 : r1 / 21 = r2)
    (hc1h : r2 % 18 = ctr1Hi)
    (hr3 : r2 / 18 = r3)
    (hc2h : r3 % 17 = ctr2Hi)
    (hr4 : r3 / 17 = r4)
    (hc3h : r4 % 14 = ctr3Hi)
    (htopN : r4 / 14 = topNat)
    (htop : BitVec.ofNat TOP_BITS topNat = topBits)
    (hall : topBits.extractLsb' 0 46 ++ midLo = allMid) :
    decodeSigParts chainLo merkleLo midLo tail1024 =
    sigFromNodes
      (fun i => mkNodeC (chainLo.extractLsb' (120 * i.val) 120)
        ((allMid.extractLsb' 0 544).extractLsb' (4 * i.val) 4)
        ⟨(qNat / 19 ^ i.val) % 19, Nat.mod_lt _ (by decide)⟩)
      (decodeMerkleNode merkleLo (allMid.extractLsb' 544 470) qMsgHi
        (fun j => ⟨(qNat / 19 ^ (N_CHAIN + j.val)) % 19, Nat.mod_lt _ (by decide)⟩))
      (topBits.extractLsb' 46 129)
      (BitVec.ofNat 23 ((topBits.extractLsb' 175 18).toNat + 2 ^ 18 * ctr0Hi))
      (BitVec.ofNat 23 ((topBits.extractLsb' 193 18).toNat + 2 ^ 18 * ctr1Hi))
      (BitVec.ofNat 23 ((topBits.extractLsb' 211 18).toNat + 2 ^ 18 * ctr2Hi))
      (BitVec.ofNat 23 ((topBits.extractLsb' 229 18).toNat + 2 ^ 18 * ctr3Hi))
      true := by
  unfold decodeSigParts; dsimp only
  simp only [decide_eq_true hlt, hq, hr0, hqm, hr1, hc0h, hr2, hc1h, hr3, hc2h, hr4, hc3h, htopN, htop, hall]

set_option exponentiation.threshold 2048 in
theorem decode_encode (s : Sig) (hv : s.validTail = true) (hcl : CarryCleared s)
    (hctr : CtrInBounds s) :
    decodeSig (encodeSig s) = s := by
  let chainLo : BitVec 16320 := packChunks 120 N_CHAIN (fun i => chainLo120 (sigChainNode s i))
  let merkleLo : BitVec 4624 := encodeMerkleLo (sigMerkleNode s)
  let cMid : BitVec 544 := packChunks 4 N_CHAIN (fun i => chainMid4 (sigChainNode s i))
  let mMid : BitVec 470 := encodeMerkleMid (sigMerkleNode s)
  let allMid : BitVec 1014 := mMid ++ cMid
  let midLo : BitVec 968 := allMid.extractLsb' 0 968
  let remMid : BitVec 46 := allMid.extractLsb' 968 46
  let c0 : BitVec 23 := (s.ht ⟨0, by decide⟩).ctr
  let c1 : BitVec 23 := (s.ht ⟨1, by decide⟩).ctr
  let c2 : BitVec 23 := (s.ht ⟨2, by decide⟩).ctr
  let c3 : BitVec 23 := (s.ht ⟨3, by decide⟩).ctr
  let c0Lo : BitVec 18 := c0.extractLsb' 0 18
  let c1Lo : BitVec 18 := c1.extractLsb' 0 18
  let c2Lo : BitVec 18 := c2.extractLsb' 0 18
  let c3Lo : BitVec 18 := c3.extractLsb' 0 18
  let qMsgHi : Nat := hmsgQHi ((s.ht ⟨3, by decide⟩).auth authTop7)
  let c0Hi : Nat := (c0.toNat / 2 ^ 18) % 21
  let c1Hi : Nat := (c1.toNat / 2 ^ 18) % 18
  let c2Hi : Nat := (c2.toNat / 2 ^ 18) % 17
  let c3Hi : Nat := (c3.toNat / 2 ^ 18) % 14
  let topBits : BitVec TOP_BITS := ((((c3Lo ++ c2Lo) ++ c1Lo) ++ c0Lo) ++ s.salt) ++ remMid
  let mixNat : Nat := qMsgHi + 18 * (c0Hi + 21 * (c1Hi + 18 * (c2Hi + 17 * (c3Hi + 14 * topBits.toNat))))
  let tailNat : Nat := pack5Nat N_QUINTS (sigQuint s) + 19 ^ N_QUINTS * mixNat
  have hqlt : pack5Nat N_QUINTS (sigQuint s) < 19 ^ N_QUINTS := pack5Nat_lt _ _
  have hqm_lt : qMsgHi < 18 := Nat.mod_lt _ (by decide)
  have hc0h_lt : c0Hi < 21 := Nat.mod_lt _ (by decide)
  have hc1h_lt : c1Hi < 18 := Nat.mod_lt _ (by decide)
  have hc2h_lt : c2Hi < 17 := Nat.mod_lt _ (by decide)
  have hc3h_lt : c3Hi < 14 := Nat.mod_lt _ (by decide)
  have hmix_lt : mixNat < TAIL_MIX_RADIX * 2 ^ TOP_BITS := by
    have ht : topBits.toNat < 2 ^ TOP_BITS := topBits.isLt
    dsimp only [mixNat]; unfold TAIL_MIX_RADIX; omega
  have htail_lt : tailNat < TAIL_LIMIT := by
    have hm1 : mixNat + 1 ≤ TAIL_MIX_RADIX * 2 ^ TOP_BITS := hmix_lt
    have hmul : 19 ^ N_QUINTS * (mixNat + 1) ≤ 19 ^ N_QUINTS * (TAIL_MIX_RADIX * 2 ^ TOP_BITS) :=
      Nat.mul_le_mul_left _ hm1
    rw [Nat.mul_add, mul_one, ← mul_assoc] at hmul
    dsimp only [tailNat]; unfold TAIL_LIMIT; omega
  have htail1024 : tailNat < 2 ^ 1024 := lt_trans htail_lt tail_limit_lt
  have hraw : encodeSig s = ((BitVec.ofNat 1024 tailNat ++ midLo) ++ merkleLo) ++ chainLo := rfl
  have hex_chain : (encodeSig s).extractLsb' 0 16320 = chainLo := by rw [hraw]; exact extract_append_lo _ _
  have hex_merkle : (encodeSig s).extractLsb' 16320 4624 = merkleLo := by
    rw [hraw, extract_append_shift _ _ (by decide), extract_append_lo]
  have hex_mid : (encodeSig s).extractLsb' 20944 968 = midLo := by
    rw [hraw, extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
  have hex_tail : (encodeSig s).extractLsb' 21912 1024 = BitVec.ofNat 1024 tailNat := by
    rw [hraw, extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_hi]
  have htn : (BitVec.ofNat 1024 tailNat).toNat = tailNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htail1024]
  have hqmod : tailNat % 19 ^ N_QUINTS = pack5Nat N_QUINTS (sigQuint s) := by
    dsimp only [tailNat]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hqlt]
  have hr0 : tailNat / 19 ^ N_QUINTS = mixNat := by
    dsimp only [tailNat]; rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hqlt, Nat.zero_add]
  have hqm_eq : mixNat % 18 = qMsgHi := by
    dsimp only [mixNat]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hqm_lt]
  have hr1 : mixNat / 18 = c0Hi + 21 * (c1Hi + 18 * (c2Hi + 17 * (c3Hi + 14 * topBits.toNat))) := by
    dsimp only [mixNat]; rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hqm_lt, Nat.zero_add]
  have hc0h_eq : (c0Hi + 21 * (c1Hi + 18 * (c2Hi + 17 * (c3Hi + 14 * topBits.toNat)))) % 21 = c0Hi := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc0h_lt]
  have hr2 : (c0Hi + 21 * (c1Hi + 18 * (c2Hi + 17 * (c3Hi + 14 * topBits.toNat)))) / 21 =
      c1Hi + 18 * (c2Hi + 17 * (c3Hi + 14 * topBits.toNat)) := by
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hc0h_lt, Nat.zero_add]
  have hc1h_eq : (c1Hi + 18 * (c2Hi + 17 * (c3Hi + 14 * topBits.toNat))) % 18 = c1Hi := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc1h_lt]
  have hr3 : (c1Hi + 18 * (c2Hi + 17 * (c3Hi + 14 * topBits.toNat))) / 18 =
      c2Hi + 17 * (c3Hi + 14 * topBits.toNat) := by
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hc1h_lt, Nat.zero_add]
  have hc2h_eq : (c2Hi + 17 * (c3Hi + 14 * topBits.toNat)) % 17 = c2Hi := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc2h_lt]
  have hr4 : (c2Hi + 17 * (c3Hi + 14 * topBits.toNat)) / 17 = c3Hi + 14 * topBits.toNat := by
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hc2h_lt, Nat.zero_add]
  have hc3h_eq : (c3Hi + 14 * topBits.toNat) % 14 = c3Hi := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc3h_lt]
  have htopN : (c3Hi + 14 * topBits.toNat) / 14 = topBits.toNat := by
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hc3h_lt, Nat.zero_add]
  have htop_bv : BitVec.ofNat TOP_BITS topBits.toNat = topBits := BitVec.eq_of_toNat_eq (by simp)
  have hrem : topBits.extractLsb' 0 46 = remMid := extract_append_lo _ _
  have hsalt : topBits.extractLsb' 46 129 = s.salt := by
    dsimp only [topBits]; rw [extract_append_shift _ _ (by decide), extract_append_lo]
  have hc0Lo : topBits.extractLsb' 175 18 = c0Lo := by
    dsimp only [topBits]; rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
  have hc1Lo : topBits.extractLsb' 193 18 = c1Lo := by
    dsimp only [topBits]; rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
      extract_append_shift _ _ (by decide), extract_append_lo]
  have hc2Lo : topBits.extractLsb' 211 18 = c2Lo := by
    dsimp only [topBits]; rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
      extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
  have hc3Lo : topBits.extractLsb' 229 18 = c3Lo := by
    dsimp only [topBits]; rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
      extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_hi]
  have hc0Re : BitVec.ofNat 23 (c0Lo.toNat + 2 ^ 18 * c0Hi) = c0 := by
    have hcap : c0.toNat < 21 * 2 ^ 18 := hctr ⟨0, by decide⟩
    have hdiv : c0.toNat / 2 ^ 18 < 21 := by omega
    have hloN : c0Lo.toNat = c0.toNat % 2 ^ 18 := by simp only [c0Lo, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    apply BitVec.eq_of_toNat_eq
    dsimp only [c0Hi]; rw [Nat.mod_eq_of_lt hdiv, hloN, add_comm, Nat.div_add_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt c0.isLt]
  have hc1Re : BitVec.ofNat 23 (c1Lo.toNat + 2 ^ 18 * c1Hi) = c1 := by
    have hcap : c1.toNat < 18 * 2 ^ 18 := hctr ⟨1, by decide⟩
    have hdiv : c1.toNat / 2 ^ 18 < 18 := by omega
    have hloN : c1Lo.toNat = c1.toNat % 2 ^ 18 := by simp only [c1Lo, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    apply BitVec.eq_of_toNat_eq
    dsimp only [c1Hi]; rw [Nat.mod_eq_of_lt hdiv, hloN, add_comm, Nat.div_add_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt c1.isLt]
  have hc2Re : BitVec.ofNat 23 (c2Lo.toNat + 2 ^ 18 * c2Hi) = c2 := by
    have hcap : c2.toNat < 17 * 2 ^ 18 := hctr ⟨2, by decide⟩
    have hdiv : c2.toNat / 2 ^ 18 < 17 := by omega
    have hloN : c2Lo.toNat = c2.toNat % 2 ^ 18 := by simp only [c2Lo, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    apply BitVec.eq_of_toNat_eq
    dsimp only [c2Hi]; rw [Nat.mod_eq_of_lt hdiv, hloN, add_comm, Nat.div_add_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt c2.isLt]
  have hc3Re : BitVec.ofNat 23 (c3Lo.toNat + 2 ^ 18 * c3Hi) = c3 := by
    have hcap : c3.toNat < 14 * 2 ^ 18 := hctr ⟨3, by decide⟩
    have hdiv : c3.toNat / 2 ^ 18 < 14 := by omega
    have hloN : c3Lo.toNat = c3.toNat % 2 ^ 18 := by simp only [c3Lo, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    apply BitVec.eq_of_toNat_eq
    dsimp only [c3Hi]; rw [Nat.mod_eq_of_lt hdiv, hloN, add_comm, Nat.div_add_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt c3.isLt]
  have hallMid : remMid ++ midLo = allMid := append_extract_split 968 46 allMid (by decide)
  have hcMid_eq : allMid.extractLsb' 0 544 = cMid := extract_append_lo _ _
  have hmMid_eq : allMid.extractLsb' 544 470 = mMid := extract_append_hi _ _
  have hgetC :
      (fun i : Fin N_CHAIN =>
        mkNodeC (chainLo.extractLsb' (120 * i.val) 120)
                ((allMid.extractLsb' 0 544).extractLsb' (4 * i.val) 4)
                ⟨(pack5Nat N_QUINTS (sigQuint s) / 19 ^ i.val) % 19, Nat.mod_lt _ (by decide)⟩) =
      sigChainNode s := by
    funext i
    rw [hcMid_eq]
    have h1 := extractChunk_packChunks (fun k => chainLo120 (sigChainNode s k)) i
    have h2 := extractChunk_packChunks (fun k => chainMid4 (sigChainNode s k)) i
    have h3 : (⟨(pack5Nat N_QUINTS (sigQuint s) / 19 ^ i.val) % 19, Nat.mod_lt _ (by decide)⟩ : Fin 19) =
        (sigChainNode s i).2.2 := by
      have hu := unpack5_pack5Nat N_QUINTS (sigQuint s) ⟨i.val, by have := i.isLt; unfold N_CHAIN N_QUINTS at *; omega⟩
      apply Fin.ext; dsimp only; rw [hu]; simp [sigQuint, i.isLt]
    rw [h1, h2, h3]; exact mkNodeC_parts _
  have hgetM :
      decodeMerkleNode merkleLo (allMid.extractLsb' 544 470) qMsgHi
        (fun j => ⟨(pack5Nat N_QUINTS (sigQuint s) / 19 ^ (N_CHAIN + j.val)) % 19, Nat.mod_lt _ (by decide)⟩) =
      sigMerkleNode s := by
    funext j
    rw [hmMid_eq]
    have hqM : (fun k : Fin N_MERKLE =>
        (⟨(pack5Nat N_QUINTS (sigQuint s) / 19 ^ (N_CHAIN + k.val)) % 19, Nat.mod_lt _ (by decide)⟩ : Fin 19)) =
        (fun k => (sigMerkleNode s k).2.2) := by
      funext k
      have hk := k.isLt
      have hu := unpack5_pack5Nat N_QUINTS (sigQuint s)
        ⟨N_CHAIN + k.val, by unfold N_QUINTS N_CHAIN N_MERKLE at *; omega⟩
      apply Fin.ext; dsimp only; rw [hu]
      unfold sigQuint
      rw [dif_neg (by dsimp; unfold N_CHAIN; omega)]
      simp only [Nat.add_sub_cancel_left]
    rw [hqM]
    have hqMsgEq : qMsgHi = hmsgQHi (sigMerkleNode s ⟨41, by decide⟩) := by
      dsimp only [qMsgHi]; unfold sigMerkleNode authTop7; simp
    rw [hqMsgEq]
    refine decodeMerkleNode_encode (sigMerkleNode s) ?_ ?_ ?_ ?_ ?_ j
    · simpa [sigMerkleNode, authZero] using hcl.1 ⟨0, by decide⟩
    · simpa [sigMerkleNode, authZero] using hcl.1 ⟨1, by decide⟩
    · simpa [sigMerkleNode, authZero] using hcl.1 ⟨2, by decide⟩
    · simpa [sigMerkleNode, authZero] using hcl.1 ⟨3, by decide⟩
    · simpa [sigMerkleNode, authTop7] using hcl.2
  unfold decodeSig
  rw [hex_chain, hex_merkle, hex_mid, hex_tail]
  rw [decodeSigParts_rewrite chainLo merkleLo midLo (BitVec.ofNat 1024 tailNat)
    (pack5Nat N_QUINTS (sigQuint s)) mixNat qMsgHi
    (c0Hi + 21 * (c1Hi + 18 * (c2Hi + 17 * (c3Hi + 14 * topBits.toNat)))) c0Hi
    (c1Hi + 18 * (c2Hi + 17 * (c3Hi + 14 * topBits.toNat))) c1Hi
    (c2Hi + 17 * (c3Hi + 14 * topBits.toNat)) c2Hi
    (c3Hi + 14 * topBits.toNat) c3Hi topBits.toNat topBits allMid
    (by rw [htn]; exact htail_lt) (by rw [htn]; exact hqmod) (by rw [htn]; exact hr0)
    hqm_eq hr1 hc0h_eq hr2 hc1h_eq hr3 hc2h_eq hr4 hc3h_eq htopN htop_bv (by rw [hrem]; exact hallMid)]
  rw [hgetC, hgetM, hsalt, hc0Lo, hc1Lo, hc2Lo, hc3Lo, hc0Re, hc1Re, hc2Re, hc3Re, ← hv]
  exact sigFromNodes_sig s

theorem encode_decode (raw : Bytes SIG_BYTES) (hv : (decodeSig raw).validTail = true) :
    encodeSig (decodeSig raw) = raw := by
  let chainLo : BitVec 16320 := raw.extractLsb' 0 16320
  let merkleLo : BitVec 4624 := raw.extractLsb' 16320 4624
  let midLo : BitVec 968 := raw.extractLsb' 20944 968
  let tail1024 : BitVec 1024 := raw.extractLsb' 21912 1024
  let tailNat : Nat := tail1024.toNat
  have hlt : tailNat < TAIL_LIMIT := by
    have hv' : decide (tailNat < TAIL_LIMIT) = true := hv
    exact decide_eq_true_eq.mp hv'
  let qNat : Nat := tailNat % 19 ^ N_QUINTS
  let r0 : Nat := tailNat / 19 ^ N_QUINTS
  let qMsgHi : Nat := r0 % 18
  let r1 : Nat := r0 / 18
  let ctr0Hi : Nat := r1 % 21
  let r2 : Nat := r1 / 21
  let ctr1Hi : Nat := r2 % 18
  let r3 : Nat := r2 / 18
  let ctr2Hi : Nat := r3 % 17
  let r4 : Nat := r3 / 17
  let ctr3Hi : Nat := r4 % 14
  let topNat : Nat := r4 / 14
  have hr0_lt : r0 < TAIL_MIX_RADIX * 2 ^ TOP_BITS := by
    dsimp only [r0]
    have : tailNat < 19 ^ N_QUINTS * (TAIL_MIX_RADIX * 2 ^ TOP_BITS) := by
      unfold TAIL_LIMIT at hlt; rw [← mul_assoc]; exact hlt
    exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact this)
  have htop_lt : topNat < 2 ^ TOP_BITS := by
    dsimp only [topNat, r4, r3, r2, r1]
    unfold TAIL_MIX_RADIX at hr0_lt
    omega
  let topBits : BitVec TOP_BITS := BitVec.ofNat TOP_BITS topNat
  let remMid : BitVec 46 := topBits.extractLsb' 0 46
  let salt : Salt := topBits.extractLsb' 46 129
  let ctr0Lo : BitVec 18 := topBits.extractLsb' 175 18
  let ctr1Lo : BitVec 18 := topBits.extractLsb' 193 18
  let ctr2Lo : BitVec 18 := topBits.extractLsb' 211 18
  let ctr3Lo : BitVec 18 := topBits.extractLsb' 229 18
  let ctr0 : BitVec 23 := BitVec.ofNat 23 (ctr0Lo.toNat + 2 ^ 18 * ctr0Hi)
  let ctr1 : BitVec 23 := BitVec.ofNat 23 (ctr1Lo.toNat + 2 ^ 18 * ctr1Hi)
  let ctr2 : BitVec 23 := BitVec.ofNat 23 (ctr2Lo.toNat + 2 ^ 18 * ctr2Hi)
  let ctr3 : BitVec 23 := BitVec.ofNat 23 (ctr3Lo.toNat + 2 ^ 18 * ctr3Hi)
  let allMid : BitVec 1014 := remMid ++ midLo
  let cMid : BitVec 544 := allMid.extractLsb' 0 544
  let mMid : BitVec 470 := allMid.extractLsb' 544 470
  let getC : Fin N_CHAIN → NodeC := fun i =>
    mkNodeC (chainLo.extractLsb' (120 * i.val) 120) (cMid.extractLsb' (4 * i.val) 4)
      ⟨(qNat / 19 ^ i.val) % 19, Nat.mod_lt _ (by decide)⟩
  let getM : Fin N_MERKLE → NodeM :=
    decodeMerkleNode merkleLo mMid qMsgHi
      (fun j => ⟨(qNat / 19 ^ (N_CHAIN + j.val)) % 19, Nat.mod_lt _ (by decide)⟩)
  have hdec : decodeSig raw = sigFromNodes getC getM salt ctr0 ctr1 ctr2 ctr3 true := by
    unfold decodeSig
    exact decodeSigParts_rewrite chainLo merkleLo midLo tail1024
      qNat r0 qMsgHi r1 ctr0Hi r2 ctr1Hi r3 ctr2Hi r4 ctr3Hi topNat topBits allMid
      hlt rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hchain : ∀ i, sigChainNode (decodeSig raw) i = getC i := fun i => by
    rw [hdec]; exact sigChainNode_sigFromNodes ..
  have hmerkle : ∀ j, sigMerkleNode (decodeSig raw) j = getM j := fun j => by
    rw [hdec]; exact sigMerkleNode_sigFromNodes ..
  have hchainLo : packChunks 120 N_CHAIN (fun i => chainLo120 (sigChainNode (decodeSig raw) i)) = chainLo := by
    have hf : (fun i : Fin N_CHAIN => chainLo120 (sigChainNode (decodeSig raw) i)) =
        (fun i => chainLo.extractLsb' (120 * i.val) 120) := by
      funext i; rw [hchain i]; exact chainLo120_mkNodeC ..
    rw [hf]; exact packChunks_extractChunk (w := 120) (k := N_CHAIN) (by decide) chainLo
  have hmerkleLo : encodeMerkleLo (sigMerkleNode (decodeSig raw)) = merkleLo := by
    have hf : sigMerkleNode (decodeSig raw) = getM := funext hmerkle
    rw [hf]; exact encodeMerkleLo_decode merkleLo mMid qMsgHi _
  have hcMid : packChunks 4 N_CHAIN (fun i => chainMid4 (sigChainNode (decodeSig raw) i)) = cMid := by
    have hf : (fun i : Fin N_CHAIN => chainMid4 (sigChainNode (decodeSig raw) i)) =
        (fun i => cMid.extractLsb' (4 * i.val) 4) := by
      funext i; rw [hchain i]; exact chainMid4_mkNodeC ..
    rw [hf]; exact packChunks_extractChunk (w := 4) (k := N_CHAIN) (by decide) cMid
  have hmMid : encodeMerkleMid (sigMerkleNode (decodeSig raw)) = mMid := by
    have hf : sigMerkleNode (decodeSig raw) = getM := funext hmerkle
    rw [hf]; exact encodeMerkleMid_decode merkleLo mMid qMsgHi _
  have hallMid : mMid ++ cMid = allMid := append_extract_split 544 470 allMid (by decide)
  have hmidLo : allMid.extractLsb' 0 968 = midLo := extract_append_lo _ _
  have hremMid : allMid.extractLsb' 968 46 = remMid := extract_append_hi _ _
  have hc0Nat : ctr0.toNat = ctr0Lo.toNat + 2 ^ 18 * ctr0Hi := by
    have hlo := ctr0Lo.isLt; have hhi : ctr0Hi < 21 := Nat.mod_lt _ (by decide)
    have hsum : ctr0Lo.toNat + 2 ^ 18 * ctr0Hi < 2 ^ 23 := by omega
    simp only [ctr0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
  have hc1Nat : ctr1.toNat = ctr1Lo.toNat + 2 ^ 18 * ctr1Hi := by
    have hlo := ctr1Lo.isLt; have hhi : ctr1Hi < 18 := Nat.mod_lt _ (by decide)
    have hsum : ctr1Lo.toNat + 2 ^ 18 * ctr1Hi < 2 ^ 23 := by omega
    simp only [ctr1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
  have hc2Nat : ctr2.toNat = ctr2Lo.toNat + 2 ^ 18 * ctr2Hi := by
    have hlo := ctr2Lo.isLt; have hhi : ctr2Hi < 17 := Nat.mod_lt _ (by decide)
    have hsum : ctr2Lo.toNat + 2 ^ 18 * ctr2Hi < 2 ^ 23 := by omega
    simp only [ctr2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
  have hc3Nat : ctr3.toNat = ctr3Lo.toNat + 2 ^ 18 * ctr3Hi := by
    have hlo := ctr3Lo.isLt; have hhi : ctr3Hi < 14 := Nat.mod_lt _ (by decide)
    have hsum : ctr3Lo.toNat + 2 ^ 18 * ctr3Hi < 2 ^ 23 := by omega
    simp only [ctr3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
  have hc0LoRe : ctr0.extractLsb' 0 18 = ctr0Lo := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hc0Nat, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ctr0Lo.isLt]
  have hc1LoRe : ctr1.extractLsb' 0 18 = ctr1Lo := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hc1Nat, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ctr1Lo.isLt]
  have hc2LoRe : ctr2.extractLsb' 0 18 = ctr2Lo := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hc2Nat, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ctr2Lo.isLt]
  have hc3LoRe : ctr3.extractLsb' 0 18 = ctr3Lo := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hc3Nat, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ctr3Lo.isLt]
  have hc0HiRe : (ctr0.toNat / 2 ^ 18) % 21 = ctr0Hi := by
    rw [hc0Nat, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ctr0Lo.isLt, Nat.zero_add]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  have hc1HiRe : (ctr1.toNat / 2 ^ 18) % 18 = ctr1Hi := by
    rw [hc1Nat, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ctr1Lo.isLt, Nat.zero_add]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  have hc2HiRe : (ctr2.toNat / 2 ^ 18) % 17 = ctr2Hi := by
    rw [hc2Nat, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ctr2Lo.isLt, Nat.zero_add]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  have hc3HiRe : (ctr3.toNat / 2 ^ 18) % 14 = ctr3Hi := by
    rw [hc3Nat, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ctr3Lo.isLt, Nat.zero_add]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  have hqmHiRe : hmsgQHi (((decodeSig raw).ht ⟨3, by decide⟩).auth authTop7) = qMsgHi := by
    have h41 : ((decodeSig raw).ht ⟨3, by decide⟩).auth authTop7 = getM ⟨41, by decide⟩ := by
      rw [hdec]; rfl
    rw [h41]; dsimp only [getM, decodeMerkleNode]
    simp only [show ¬ (41 < 5) by decide, show (41 : Nat) ≠ 5 by decide,
      show ¬ (41 < 15) by decide, show (41 : Nat) ≠ 15 by decide,
      show ¬ (41 < 25) by decide, show (41 : Nat) ≠ 25 by decide,
      show ¬ (41 < 34) by decide, show (41 : Nat) ≠ 34 by decide,
      show ¬ (41 < 41) by decide, ↓reduceDIte]
    rw [hmsgQHi_mkHMsgNodeM]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  have htopRe : ((((ctr3Lo ++ ctr2Lo) ++ ctr1Lo) ++ ctr0Lo) ++ salt) ++ remMid = topBits := by
    dsimp only [ctr3Lo, ctr2Lo, ctr1Lo, ctr0Lo, salt, remMid]
    rw [append_extract_cat 211 18 18 topBits,
        append_extract_cat 193 18 (18 + 18) topBits,
        append_extract_cat 175 18 (18 + 18 + 18) topBits,
        append_extract_cat 46 129 (18 + 18 + 18 + 18) topBits,
        append_extract_cat 0 46 (18 + 18 + 18 + 18 + 129) topBits]
    exact extractLsb'_self topBits
  have hqPack : pack5Nat N_QUINTS (sigQuint (decodeSig raw)) = qNat := by
    have hq : sigQuint (decodeSig raw) = fun k : Fin N_QUINTS =>
        ⟨(qNat / 19 ^ k.val) % 19, Nat.mod_lt _ (by decide)⟩ := by
      funext k; unfold sigQuint
      by_cases hk : k.val < N_CHAIN
      · rw [dif_pos hk, hchain]; rfl
      · rw [dif_neg hk, hmerkle]
        dsimp only [getM]; rw [decodeMerkleNode_quint]
        apply Fin.ext; dsimp; rw [Nat.add_sub_of_le (by omega)]
    rw [hq]
    exact pack5Nat_unpack5 N_QUINTS qNat (Nat.mod_lt _ (by positivity))
  have hmixRe : qMsgHi + 18 * (ctr0Hi + 21 * (ctr1Hi + 18 * (ctr2Hi + 17 * (ctr3Hi + 14 * topBits.toNat)))) = r0 := by
    have htopN : topBits.toNat = topNat := by
      simp only [topBits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htop_lt]
    rw [htopN]
    dsimp only [qMsgHi, ctr0Hi, ctr1Hi, ctr2Hi, ctr3Hi, topNat, r4, r3, r2, r1]
    have e4 : r3 / 17 % 14 + 14 * (r3 / 17 / 14) = r3 / 17 := by rw [add_comm]; exact Nat.div_add_mod _ 14
    have e3 : r2 / 18 % 17 + 17 * (r2 / 18 / 17) = r2 / 18 := by rw [add_comm]; exact Nat.div_add_mod _ 17
    have e2 : r1 / 21 % 18 + 18 * (r1 / 21 / 18) = r1 / 21 := by rw [add_comm]; exact Nat.div_add_mod _ 18
    have e1 : r0 / 18 % 21 + 21 * (r0 / 18 / 21) = r0 / 18 := by rw [add_comm]; exact Nat.div_add_mod _ 21
    have e0 : r0 % 18 + 18 * (r0 / 18) = r0 := by rw [add_comm]; exact Nat.div_add_mod _ 18
    rw [e4, e3, e2, e1, e0]
  have htailRe : BitVec.ofNat 1024 (qNat + 19 ^ N_QUINTS * r0) = tail1024 := by
    dsimp only [qNat, r0]
    rw [add_comm, Nat.div_add_mod]
    exact BitVec.eq_of_toNat_eq (by simp [tailNat])
  unfold encodeSig
  dsimp only
  rw [hchainLo, hmerkleLo, hcMid, hmMid, hallMid, hmidLo, hremMid]
  have hs0 : (decodeSig raw).salt = salt := by rw [hdec]; rfl
  have hc0' : ((decodeSig raw).ht ⟨0, by decide⟩).ctr = ctr0 := by rw [hdec]; rfl
  have hc1' : ((decodeSig raw).ht ⟨1, by decide⟩).ctr = ctr1 := by rw [hdec]; rfl
  have hc2' : ((decodeSig raw).ht ⟨2, by decide⟩).ctr = ctr2 := by rw [hdec]; rfl
  have hc3' : ((decodeSig raw).ht ⟨3, by decide⟩).ctr = ctr3 := by rw [hdec]; rfl
  rw [hs0, hc0', hc1', hc2', hc3', hc0LoRe, hc1LoRe, hc2LoRe, hc3LoRe, hc0HiRe, hc1HiRe, hc2HiRe, hc3HiRe,
    hqmHiRe, htopRe, hqPack, hmixRe, htailRe]
  dsimp only [tail1024, midLo, merkleLo, chainLo]
  rw [append_extract_cat 20944 968 1024 raw,
      append_extract_cat 16320 4624 (1024 + 968) raw,
      append_extract_cat 0 16320 (1024 + 968 + 4624) raw]
  exact extractLsb'_self raw

instance : WireCodec where
  encodeSig := encodeSig
  decodeSig := decodeSig
  decode_cleared := decode_cleared
  decode_ctr := decode_ctr
  decode_encode := decode_encode
  encode_decode := encode_decode

end ShrincsGolfCandidate.F5_2871.Wire

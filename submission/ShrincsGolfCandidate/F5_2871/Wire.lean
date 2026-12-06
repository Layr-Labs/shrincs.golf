import ShrincsGolfCandidate.F5_2871.Spec

/-!
# F5_2871 Exact 2,850-Byte Canonical Wire Codec (`WireCodec` instance, n2850 Radix-19 layout)

Bit-exact canonical 2,850-byte wire layout (`NodeC = 19·2^124`, `NodeM = 19·2^123`):
- Region 0 (`chainLo`, bytes `0..2024`, `16,200` bits): `135 × 120b` low bits of `NodeC`
  (`bgs0, bgsHi, bgs5, bgsLo, bgsL, ht[0..3].wots, uPath0`)
- Region 1 (`merkleLo`, bytes `2025..2602`, `4,624` bits): `37 × 112b` uncarried `NodeM`
  interleaved with the four rank-carried `auth[l][0]` (`j = 5, 15, 25, 34`: the low 96 bits of `v123`,
  `rankLo96`; the top 27 bits `X = T_l · d_l` of a cleared node become the tail digit `d_l`) and the
  gate-carried `auth[3][7]` (slot 41, `v123 >>> 16`, `96b`; its low 16 bits ride in the `H_MSG` gate)
- Region 2 (`midLo`, bytes `2603..2721`, `952` bits): the low `952` bits of `allMid` (`958` bits = merkle `418`
  + chain `540`; the four rank slots have no mid bits); the top `6` bits (`remMid`) ride in the tail
- Region 3 (`tail1024`, bytes `2722..2849`, `1,024` bits):
  `pack5Nat 177 digits + 19^177 * (ctrPack ctr + CTR_PROD * digitPack d topBits)`, where
  `digitPack d topBits = d0 + M0·(d1 + M1·(d2 + M2·(d3 + M3·topBits)))` (`CtrMix`, `M = 2880/2880/3323/4056`; n2850: rank form on all four layers)
  and `topBits : BitVec 135 = salt (129b) ++ remMid (6b)`.

Proves `decode_cleared`, `decode_ctr`, `decode_gc`, `decode_encode`, and `encode_decode` (canonical bijection)
and installs the global `WireCodec` instance for `F5_2871`.

Radix-19 node form adapted from dadon's promoted submission b2fc7259 (`pack5Nat` in base 19, the node splits).
-/

namespace ShrincsGolfCandidate.F5_2871.Wire

open ShrincsGolf BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.CtrMix

set_option maxRecDepth 8192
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

/-! ### Chain, Uncarried Merkle, and Carried Merkle Low/Mid Node Splitting -/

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

/-- Non-quint 123-bit value of a `NodeM`: `hi59 ++ lo64`. -/
def nodeM123 (n : NodeM) : BitVec 123 := n.2.1 ++ n.1

/-- Low 96 bits of `v123 >>> P` for a carried `auth[l][0]` (`P ≤ 14`). -/
def carriedLo96 (P : Nat) (n : NodeM) : BitVec 96 :=
  (nodeM123 n).extractLsb' P 96

/-- Upper `27 - P` bits of `v123 >>> P` for a carried `auth[l][0]`. -/
def carriedMid (P : Nat) (n : NodeM) : BitVec (27 - P) :=
  (nodeM123 n).extractLsb' (P + 96) (27 - P)

/-- Reconstruct a canonically cleared carried `NodeM` from `(lo96, mid_{27-P}, q)` by shifting left by `P`. -/
def mkCarriedNodeM (P : Nat) (lo96 : BitVec 96) (mid : BitVec (27 - P)) (q : Fin 19) : NodeM :=
  let v123 : BitVec 123 := BitVec.ofNat 123 (((mid ++ lo96).toNat) * 2 ^ P)
  (v123.extractLsb' 0 64, v123.extractLsb' 64 59, q)

theorem nodeM123_mkCarriedNodeM (P : Nat) (_hP : P ≤ 16) (lo96 : BitVec 96)
    (mid : BitVec (27 - P)) (q : Fin 19) :
    nodeM123 (mkCarriedNodeM P lo96 mid q) = BitVec.ofNat 123 ((mid ++ lo96).toNat * 2 ^ P) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [nodeM123, mkCarriedNodeM, BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · simp only [h64, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and, Nat.zero_add]
  · simp only [h64, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 64 < 59 by omega,
      decide_true, Bool.true_and, show 64 + (i - 64) = i by omega]

theorem carriedLo96_mkCarriedNodeM (P : Nat) (hP : P ≤ 16) (lo96 : BitVec 96)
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
  have := congrArg BitVec.toNat h96
  simpa only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero] using this

theorem carriedMid_mkCarriedNodeM (P : Nat) (hP : P ≤ 16) (lo96 : BitVec 96)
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
    Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel _ (by positivity : 0 < 2 ^ P)]
  have hm : (mid ++ lo96).extractLsb' 96 (27 - P) = mid := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_append, show ¬ (96 + i < 96) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  have := congrArg BitVec.toNat hm
  simpa only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] using this

theorem mkCarriedNodeM_parts_P (P : Nat) (hP : P ≤ 16) (n : NodeM) (hcl : n.1.toNat % 2 ^ P = 0) :
    mkCarriedNodeM P (carriedLo96 P n) (carriedMid P n) n.2.2 = n := by
  have h125 : (carriedMid (P) n ++ carriedLo96 (P) n).toNat * 2 ^ P =
      (nodeM123 n).toNat := by
    have hrem : (nodeM123 n).toNat % 2 ^ P = 0 := by
      have hlo : (nodeM123 n).extractLsb' 0 64 = n.1 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [nodeM123, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
          Nat.zero_add, BitVec.getLsbD_append, ↓reduceIte]
      have hmod64 : (nodeM123 n).toNat % 2 ^ 64 = n.1.toNat := by
        have := congrArg BitVec.toNat hlo
        simpa only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero] using this
      have hdvd : 2 ^ P ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
      rw [← Nat.mod_mod_of_dvd (nodeM123 n).toNat hdvd, hmod64]
      exact hcl
    have happ : (carriedMid (P) n ++ carriedLo96 (P) n).toNat =
        (nodeM123 n).toNat / 2 ^ P := by
      have hbv : (carriedMid (P) n ++ carriedLo96 (P) n) =
          (nodeM123 n).extractLsb' (P) (27 - P + 96) := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [carriedMid, carriedLo96, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
          hi, decide_true, Bool.true_and]
        by_cases h96 : i < 96
        · simp only [h96, ↓reduceIte, decide_true, Bool.true_and]
        · simp only [h96, ↓reduceIte, show i - 96 < 27 - P by omega, decide_true, Bool.true_and]
          congr 1; omega
      have hto := congrArg BitVec.toNat hbv
      rw [hto, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      have hlt : (nodeM123 n).toNat / 2 ^ P < 2 ^ (27 - P + 96) := by
        apply Nat.div_lt_of_lt_mul
        rw [← pow_add, show P + (27 - P + 96) = 123 by omega]
        exact (nodeM123 n).isLt
      exact Nat.mod_eq_of_lt hlt
    rw [happ, mul_comm]
    have hdm := Nat.div_add_mod (nodeM123 n).toNat (2 ^ P)
    omega
  rcases n with ⟨w0, w1, q⟩
  unfold mkCarriedNodeM
  rw [h125]
  have hself : BitVec.ofNat 123 (nodeM123 (w0, w1, q)).toNat = nodeM123 (w0, w1, q) :=
    BitVec.eq_of_toNat_eq (by simp)
  rw [hself]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [nodeM123, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      Nat.zero_add, BitVec.getLsbD_append, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [nodeM123, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_append, show ¬ (64 + i < 64) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

/-- The gate-carried slot (`P = 16`): reconstruction of a cleared `auth[3][7]`. -/
theorem mkCarriedNodeM_parts_gc (n : NodeM) (hcl : gcTarget n = 0) :
    mkCarriedNodeM GC_BITS (carriedLo96 GC_BITS n) (carriedMid GC_BITS n) n.2.2 = n :=
  mkCarriedNodeM_parts_P GC_BITS (by decide) n hcl

theorem gcTarget_mkCarriedNodeM (lo96 : BitVec 96) (mid : BitVec (27 - GC_BITS)) (q : Fin 19) :
    gcTarget (mkCarriedNodeM GC_BITS lo96 mid q) = 0 := by
  have hlt : (mid ++ lo96).toNat * 2 ^ GC_BITS < 2 ^ 123 := by
    have hm : (mid ++ lo96).toNat < 2 ^ (27 - GC_BITS + 96) := (mid ++ lo96).isLt
    calc (mid ++ lo96).toNat * 2 ^ GC_BITS
        < 2 ^ (27 - GC_BITS + 96) * 2 ^ GC_BITS := Nat.mul_lt_mul_of_pos_right hm (by positivity)
      _ = 2 ^ 123 := by rw [← pow_add]; unfold GC_BITS; norm_num
  unfold gcTarget mkCarriedNodeM
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hdvd : 2 ^ GC_BITS ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by decide)
  rw [Nat.mod_mod_of_dvd _ hdvd]
  exact Nat.mul_mod_left _ _

/-! ### n2852: rank-carried `auth[l][0]` on all four layers (`j = 5, 15, 25, 34`)

The slot keeps the low 96 bits of `v123 = hi59 ++ lo64`; the top 27 bits `X = carryX n` of a cleared node are
`T_l · d` with `d = X div T_l < M_l` (`CtrMix.rankM`), and `d` goes to the tail. -/

theorem rankM_bound (l : Fin 4) : htT l * (rankM l - 1) < 2 ^ 27 ∧ 2 ^ 27 ≤ htT l * rankM l := by
  fin_cases l <;> decide

/-- Low 96 bits of `v123` (the merkleLo slot of a rank-carried node). -/
def rankLo96 (n : NodeM) : BitVec 96 := (nodeM123 n).extractLsb' 0 96

/-- Tail digit of a rank-carried node: `carryX n div T_l`. -/
def rankDigit (l : Fin 4) (n : NodeM) : Nat := carryX n / htT l

/-- Rebuild a cleared rank-carried node: `v123 = lo96 + 2^96 · (T_l · d)`. -/
def mkRankNodeM (l : Fin 4) (lo96 : BitVec 96) (d : Nat) (q : Fin 19) : NodeM :=
  let v123 : BitVec 123 := BitVec.ofNat 123 (lo96.toNat + 2 ^ 96 * (htT l * d))
  (v123.extractLsb' 0 64, v123.extractLsb' 64 59, q)

theorem nodeM123_div96 (n : NodeM) : (nodeM123 n).toNat / 2 ^ 96 = carryX n := by
  have hbv : (nodeM123 n).extractLsb' 96 27 = n.2.1.extractLsb' 32 27 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [nodeM123, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_append, show ¬ (96 + i < 64) by omega, ↓reduceIte, show 96 + i - 64 = 32 + i by omega]
  have h1 := congrArg BitVec.toNat hbv
  rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow] at h1
  have hlt1 : (nodeM123 n).toNat / 2 ^ 96 < 2 ^ 27 :=
    Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact (nodeM123 n).isLt)
  have hlt2 : n.2.1.toNat / 2 ^ 32 < 2 ^ 27 :=
    Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact n.2.1.isLt)
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
  unfold carryX; exact h1

theorem wire_carryX_lt (n : NodeM) : carryX n < 2 ^ 27 := by
  rw [← nodeM123_div96]; exact Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact (nodeM123 n).isLt)

theorem nodeM123_mkRankNodeM (l : Fin 4) (lo96 : BitVec 96) (d : Nat) (q : Fin 19) :
    nodeM123 (mkRankNodeM l lo96 d q) = BitVec.ofNat 123 (lo96.toNat + 2 ^ 96 * (htT l * d)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [nodeM123, mkRankNodeM, BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · simp only [h64, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and, Nat.zero_add]
  · simp only [h64, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 64 < 59 by omega,
      decide_true, Bool.true_and, show 64 + (i - 64) = i by omega]

private theorem rank_val_lt (l : Fin 4) (lo96 : BitVec 96) (d : Nat) (hd : htT l * d < 2 ^ 27) :
    lo96.toNat + 2 ^ 96 * (htT l * d) < 2 ^ 123 :=
  calc lo96.toNat + 2 ^ 96 * (htT l * d) < 2 ^ 96 + 2 ^ 96 * (htT l * d) :=
        Nat.add_lt_add_right lo96.isLt _
    _ = 2 ^ 96 * (htT l * d + 1) := by ring
    _ ≤ 2 ^ 96 * 2 ^ 27 := Nat.mul_le_mul_left _ hd
    _ = 2 ^ 123 := by rw [← pow_add]

theorem rankLo96_mkRankNodeM (l : Fin 4) (lo96 : BitVec 96) (d : Nat) (q : Fin 19) (hd : htT l * d < 2 ^ 27) :
    rankLo96 (mkRankNodeM l lo96 d q) = lo96 := by
  unfold rankLo96
  rw [nodeM123_mkRankNodeM]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (rank_val_lt l lo96 d hd),
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lo96.isLt]

theorem carryX_mkRankNodeM (l : Fin 4) (lo96 : BitVec 96) (d : Nat) (q : Fin 19) (hd : htT l * d < 2 ^ 27) :
    carryX (mkRankNodeM l lo96 d q) = htT l * d := by
  rw [← nodeM123_div96, nodeM123_mkRankNodeM, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (rank_val_lt l lo96 d hd),
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt lo96.isLt, Nat.zero_add]

theorem rankDigit_mkRankNodeM (l : Fin 4) (lo96 : BitVec 96) (d : Nat) (q : Fin 19) (hd : htT l * d < 2 ^ 27) :
    rankDigit l (mkRankNodeM l lo96 d q) = d := by
  unfold rankDigit
  rw [carryX_mkRankNodeM l lo96 d q hd]
  exact Nat.mul_div_cancel_left d (htT_pos l)

theorem carryTarget_mkRankNodeM (l : Fin 4) (lo96 : BitVec 96) (d : Nat) (q : Fin 19)
    (hd : htT l * d < 2 ^ 27) : carryTarget l (mkRankNodeM l lo96 d q) = 0 := by
  unfold carryTarget
  rw [carryX_mkRankNodeM l lo96 d q hd]
  exact Nat.mul_mod_right _ _

theorem mkRankNodeM_parts (l : Fin 4) (n : NodeM) (hcl : carryTarget l n = 0) :
    mkRankNodeM l (rankLo96 n) (rankDigit l n) n.2.2 = n := by
  have hX : htT l * rankDigit l n = carryX n := by
    unfold carryTarget at hcl
    unfold rankDigit
    have h := Nat.div_add_mod (carryX n) (htT l)
    rw [hcl, Nat.add_zero] at h
    exact h
  have hval : (rankLo96 n).toNat + 2 ^ 96 * (htT l * rankDigit l n) = (nodeM123 n).toNat := by
    rw [hX, ← nodeM123_div96]
    have hlo : (rankLo96 n).toNat = (nodeM123 n).toNat % 2 ^ 96 := by
      unfold rankLo96; rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    rw [hlo]; exact Nat.mod_add_div _ _
  rcases n with ⟨w0, w1, q⟩
  unfold mkRankNodeM
  rw [hval]
  have hself : BitVec.ofNat 123 (nodeM123 (w0, w1, q)).toNat = nodeM123 (w0, w1, q) :=
    BitVec.eq_of_toNat_eq (by simp)
  rw [hself]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [nodeM123, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      Nat.zero_add, BitVec.getLsbD_append, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [nodeM123, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_append, show ¬ (64 + i < 64) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

theorem rankDigit_lt (l : Fin 4) (n : NodeM) : rankDigit l n < rankM l :=
  Nat.div_lt_of_lt_mul (lt_of_lt_of_le (wire_carryX_lt n) (rankM_bound l).2)

theorem rank_hd (l : Fin 4) {d : Nat} (hd : d < rankM l) : htT l * d < 2 ^ 27 :=
  lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega : d ≤ rankM l - 1)) (rankM_bound l).1

/-! ### Flat Node Indexing (`135` Chain + `42` Merkle + 178th L2-Counter Quint) -/

def sigChainNode (s : Sig) (i : Fin N_CHAIN) : NodeC :=
  if h0 : i.val < 4 then s.bgs0 ⟨i.val, h0⟩
  else if h1 : i.val < 20 then s.bgsHi ⟨(i.val - 4) / 4, by omega⟩ ⟨(i.val - 4) % 4, Nat.mod_lt _ (by decide)⟩
  else if h2 : i.val = 20 then s.bgs5.guard
  else if h3 : i.val < 25 then s.bgs5.edges ⟨i.val - 21, by omega⟩
  else if h4 : i.val < 45 then s.bgsLo ⟨(i.val - 25) / 4, by omega⟩ ⟨(i.val - 25) % 4, Nat.mod_lt _ (by decide)⟩
  else if h5 : i.val = 45 then s.bgsL.guard
  else if h6 : i.val < 49 then s.bgsL.edges ⟨i.val - 46, by omega⟩
  else if h7 : i.val < 71 then (s.ht ⟨0, by decide⟩).wots ⟨i.val - 49, by change i.val - 49 < 22; omega⟩
  else if h8 : i.val < 93 then (s.ht ⟨1, by decide⟩).wots ⟨i.val - 71, by change i.val - 71 < 22; omega⟩
  else if h9 : i.val < 114 then (s.ht ⟨2, by decide⟩).wots ⟨i.val - 93, by change i.val - 93 < 21; omega⟩
  else if h10 : i.val < 134 then (s.ht ⟨3, by decide⟩).wots ⟨i.val - 114, by change i.val - 114 < 20; omega⟩
  else s.uPath0

def sigMerkleNode (s : Sig) (j : Fin N_MERKLE) : NodeM :=
  if h0 : j.val < 5 then s.uPath ⟨j.val, h0⟩
  else if h1 : j.val < 15 then (s.ht ⟨0, by decide⟩).auth ⟨j.val - 5, by change j.val - 5 < 10; omega⟩
  else if h2 : j.val < 25 then (s.ht ⟨1, by decide⟩).auth ⟨j.val - 15, by change j.val - 15 < 10; omega⟩
  else if h3 : j.val < 34 then (s.ht ⟨2, by decide⟩).auth ⟨j.val - 25, by change j.val - 25 < 9; omega⟩
  else (s.ht ⟨3, by decide⟩).auth ⟨j.val - 34, by have := j.isLt; unfold N_MERKLE at this; change j.val - 34 < 8; omega⟩

def sigQuint (s : Sig) (k : Fin N_QUINTS) : Fin 19 :=
  if h : k.val < N_CHAIN then (sigChainNode s ⟨k.val, h⟩).2.2
  else if h2 : k.val < N_NODES then
    (sigMerkleNode s ⟨k.val - N_CHAIN, by unfold N_NODES N_CHAIN N_MERKLE at *; omega⟩).2.2
  else ⟨0, by decide⟩   -- unreachable: `N_QUINTS = N_NODES` (a2 moved the ctr2 digit into `CtrMix`)

/-- The four HT counters as naturals (packed by `CtrMix.ctrPack` in the tail). -/
def sigCtrNat (s : Sig) (l : Fin 4) : Nat := (s.ht l).ctr.toNat

/-- Merkle slot of `auth[l][0]` (`j = 5, 15, 25, 34`). -/
def rankSlot : Fin 4 → Fin N_MERKLE
  | ⟨0, _⟩ => ⟨5, by decide⟩
  | ⟨1, _⟩ => ⟨15, by decide⟩
  | ⟨2, _⟩ => ⟨25, by decide⟩
  | ⟨3, _⟩ => ⟨34, by decide⟩

/-- The four rank digits `carryX (auth[l][0]) div T_l` (packed by `CtrMix.digitPack` in the tail). -/
def sigRankNat (s : Sig) (l : Fin 4) : Nat := rankDigit l (sigMerkleNode s (rankSlot l))

def sigFromNodes (getC : Fin N_CHAIN → NodeC) (getM : Fin N_MERKLE → NodeM)
    (salt : Salt) (c0 : BitVec 23) (c1 : BitVec 23) (c2 : BitVec 23) (c3 : BitVec 22)
    (valid : Bool) : Sig :=
  { salt := salt
    uPath0 := getC ⟨134, by decide⟩
    uPath := fun i => getM ⟨i.val, by unfold N_MERKLE; omega⟩
    bgs0 := fun d => getC ⟨d.val, by unfold N_CHAIN; omega⟩
    bgsHi := fun r d => getC ⟨4 + 4 * r.val + d.val, by unfold N_CHAIN; omega⟩
    bgs5 := { guard := getC ⟨20, by decide⟩, edges := fun d => getC ⟨21 + d.val, by unfold N_CHAIN; omega⟩ }
    bgsLo := fun r d => getC ⟨25 + 4 * r.val + d.val, by unfold N_CHAIN; omega⟩
    bgsL := { guard := getC ⟨45, by decide⟩, edges := fun d => getC ⟨46 + d.val, by unfold N_CHAIN; omega⟩ }
    ht := fun l =>
      match l with
      | ⟨0, _⟩ => { wots := fun c => getC ⟨49 + c.val, by have h := c.isLt; change c.val < 22 at h; unfold N_CHAIN; omega⟩
                    auth := fun h => getM ⟨5 + h.val, by have hh := h.isLt; change h.val < 10 at hh; unfold N_MERKLE; omega⟩
                    ctr := c0 }
      | ⟨1, _⟩ => { wots := fun c => getC ⟨71 + c.val, by have h := c.isLt; change c.val < 22 at h; unfold N_CHAIN; omega⟩
                    auth := fun h => getM ⟨15 + h.val, by have hh := h.isLt; change h.val < 10 at hh; unfold N_MERKLE; omega⟩
                    ctr := c1 }
      | ⟨2, _⟩ => { wots := fun c => getC ⟨93 + c.val, by have h := c.isLt; change c.val < 21 at h; unfold N_CHAIN; omega⟩
                    auth := fun h => getM ⟨25 + h.val, by have hh := h.isLt; change h.val < 9 at hh; unfold N_MERKLE; omega⟩
                    ctr := c2 }
      | ⟨3, _⟩ => { wots := fun c => getC ⟨114 + c.val, by have h := c.isLt; change c.val < 20 at h; unfold N_CHAIN; omega⟩
                    auth := fun h => getM ⟨34 + h.val, by have hh := h.isLt; change h.val < 8 at hh; unfold N_MERKLE; omega⟩
                    ctr := c3 }
    validTail := valid }

theorem sigChainNode_sigFromNodes (getC : Fin N_CHAIN → NodeC) (getM : Fin N_MERKLE → NodeM)
    (salt : Salt) (c0 : BitVec 23) (c1 : BitVec 23) (c2 : BitVec 23) (c3 : BitVec 22) (v : Bool)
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
                by_cases h7 : i.val < 71
                · rw [dif_pos h7]; exact congrArg getC (Fin.ext (by dsimp; omega))
                · rw [dif_neg h7]
                  by_cases h8 : i.val < 93
                  · rw [dif_pos h8]; exact congrArg getC (Fin.ext (by dsimp; omega))
                  · rw [dif_neg h8]
                    by_cases h9 : i.val < 114
                    · rw [dif_pos h9]; exact congrArg getC (Fin.ext (by dsimp; omega))
                    · rw [dif_neg h9]
                      by_cases h10 : i.val < 134
                      · rw [dif_pos h10]; exact congrArg getC (Fin.ext (by dsimp; omega))
                      · rw [dif_neg h10]
                        exact congrArg getC (Fin.ext (by have := i.isLt; unfold N_CHAIN at this; dsimp; omega))

theorem sigMerkleNode_sigFromNodes (getC : Fin N_CHAIN → NodeC) (getM : Fin N_MERKLE → NodeM)
    (salt : Salt) (c0 : BitVec 23) (c1 : BitVec 23) (c2 : BitVec 23) (c3 : BitVec 22) (v : Bool)
    (j : Fin N_MERKLE) :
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
            have hi := i.isLt; change i.val < 22 at hi
            simp only [sigChainNode, show ¬ (49 + i.val < 4) by omega, show ¬ (49 + i.val < 20) by omega,
              show 49 + i.val ≠ 20 by omega, show ¬ (49 + i.val < 25) by omega,
              show ¬ (49 + i.val < 45) by omega, show 49 + i.val ≠ 45 by omega,
              show ¬ (49 + i.val < 49) by omega, show 49 + i.val < 71 by omega, ↓reduceDIte,
              Nat.add_sub_cancel_left, Fin.eta, h0]
          · funext i
            have hi := i.isLt; change i.val < 10 at hi
            simp only [sigMerkleNode, show ¬ (5 + i.val < 5) by omega, show 5 + i.val < 15 by omega,
              ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, h0]
      · cases h1 : ht ⟨1, by decide⟩ with
        | mk w a c =>
          congr 1
          · funext i
            have hi := i.isLt; change i.val < 22 at hi
            simp only [sigChainNode, show ¬ (71 + i.val < 4) by omega, show ¬ (71 + i.val < 20) by omega,
              show 71 + i.val ≠ 20 by omega, show ¬ (71 + i.val < 25) by omega,
              show ¬ (71 + i.val < 45) by omega, show 71 + i.val ≠ 45 by omega,
              show ¬ (71 + i.val < 49) by omega, show ¬ (71 + i.val < 71) by omega,
              show 71 + i.val < 93 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, h1]
          · funext i
            have hi := i.isLt; change i.val < 10 at hi
            simp only [sigMerkleNode, show ¬ (15 + i.val < 5) by omega, show ¬ (15 + i.val < 15) by omega,
              show 15 + i.val < 25 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, h1]
      · cases h2 : ht ⟨2, by decide⟩ with
        | mk w a c =>
          congr 1
          · funext i
            have hi := i.isLt; change i.val < 21 at hi
            simp only [sigChainNode, show ¬ (93 + i.val < 4) by omega, show ¬ (93 + i.val < 20) by omega,
              show 93 + i.val ≠ 20 by omega, show ¬ (93 + i.val < 25) by omega,
              show ¬ (93 + i.val < 45) by omega, show 93 + i.val ≠ 45 by omega,
              show ¬ (93 + i.val < 49) by omega, show ¬ (93 + i.val < 71) by omega,
              show ¬ (93 + i.val < 93) by omega, show 93 + i.val < 114 by omega, ↓reduceDIte,
              Nat.add_sub_cancel_left, Fin.eta, h2]
          · funext i
            have hi := i.isLt; change i.val < 9 at hi
            simp only [sigMerkleNode, show ¬ (25 + i.val < 5) by omega, show ¬ (25 + i.val < 15) by omega,
              show ¬ (25 + i.val < 25) by omega, show 25 + i.val < 34 by omega, ↓reduceDIte,
              Nat.add_sub_cancel_left, Fin.eta, h2]
      · cases h3 : ht ⟨3, by decide⟩ with
        | mk w a c =>
          congr 1
          · funext i
            have hi := i.isLt; change i.val < 20 at hi
            simp only [sigChainNode, show ¬ (114 + i.val < 4) by omega, show ¬ (114 + i.val < 20) by omega,
              show 114 + i.val ≠ 20 by omega, show ¬ (114 + i.val < 25) by omega,
              show ¬ (114 + i.val < 45) by omega, show 114 + i.val ≠ 45 by omega,
              show ¬ (114 + i.val < 49) by omega, show ¬ (114 + i.val < 71) by omega,
              show ¬ (114 + i.val < 93) by omega, show ¬ (114 + i.val < 114) by omega,
              show 114 + i.val < 134 by omega, ↓reduceDIte,
              Nat.add_sub_cancel_left, Fin.eta, h3]
          · funext i
            simp only [sigMerkleNode, show ¬ (34 + i.val < 5) by omega, show ¬ (34 + i.val < 15) by omega,
              show ¬ (34 + i.val < 25) by omega, show ¬ (34 + i.val < 34) by omega, ↓reduceDIte,
              Nat.add_sub_cancel_left, Fin.eta, h3]

/-! ### Exact 2,850-Byte Wire Encoder & Decoder (10 Fixed-Width Merkle Regions) -/

def encodeMerkleLo (getM : Fin N_MERKLE → NodeM) : BitVec 4624 :=
  let mU  : BitVec 560  := packChunks 112 5 (fun k => merkleLo112 (getM ⟨k.val, by unfold N_MERKLE; omega⟩))
  let m0c : BitVec 96   := rankLo96 (getM ⟨5, by decide⟩)
  let m0u : BitVec 1008 := packChunks 112 9 (fun k => merkleLo112 (getM ⟨6 + k.val, by unfold N_MERKLE; omega⟩))
  let m1c : BitVec 96   := rankLo96 (getM ⟨15, by decide⟩)
  let m1u : BitVec 1008 := packChunks 112 9 (fun k => merkleLo112 (getM ⟨16 + k.val, by unfold N_MERKLE; omega⟩))
  let m2c : BitVec 96   := rankLo96 (getM ⟨25, by decide⟩)
  let m2u : BitVec 896  := packChunks 112 8 (fun k => merkleLo112 (getM ⟨26 + k.val, by unfold N_MERKLE; omega⟩))
  let m3c : BitVec 96   := rankLo96 (getM ⟨34, by decide⟩)
  let m3u : BitVec 672  := packChunks 112 6 (fun k => merkleLo112 (getM ⟨35 + k.val, by unfold N_MERKLE; omega⟩))
  let m4c : BitVec 96   := carriedLo96 GC_BITS (getM ⟨41, by decide⟩)
  ((((((((m4c ++ m3u) ++ m3c) ++ m2u) ++ m2c) ++ m1u) ++ m1c) ++ m0u) ++ m0c) ++ mU

def encodeMerkleMid (getM : Fin N_MERKLE → NodeM) : BitVec 418 :=
  let mmU  : BitVec 55  := packChunks 11 5 (fun k => merkleMid11 (getM ⟨k.val, by unfold N_MERKLE; omega⟩))
  let mm0u : BitVec 99  := packChunks 11 9 (fun k => merkleMid11 (getM ⟨6 + k.val, by unfold N_MERKLE; omega⟩))
  let mm1u : BitVec 99  := packChunks 11 9 (fun k => merkleMid11 (getM ⟨16 + k.val, by unfold N_MERKLE; omega⟩))
  let mm2u : BitVec 88  := packChunks 11 8 (fun k => merkleMid11 (getM ⟨26 + k.val, by unfold N_MERKLE; omega⟩))
  let mm3u : BitVec 66  := packChunks 11 6 (fun k => merkleMid11 (getM ⟨35 + k.val, by unfold N_MERKLE; omega⟩))
  let mm4c : BitVec 11  := carriedMid GC_BITS (getM ⟨41, by decide⟩)
  ((((mm4c ++ mm3u) ++ mm2u) ++ mm1u) ++ mm0u) ++ mmU

def decodeMerkleNode (merkleLo : BitVec 4624) (mMid : BitVec 418) (d : Fin 4 → Nat) (q : Fin N_MERKLE → Fin 19)
    (j : Fin N_MERKLE) : NodeM :=
  if _h0 : j.val < 5 then
    mkNodeM ((merkleLo.extractLsb' 0 560).extractLsb' (112 * j.val) 112)
            ((mMid.extractLsb' 0 55).extractLsb' (11 * j.val) 11) (q j)
  else if _h1 : j.val = 5 then
    mkRankNodeM ⟨0, by decide⟩ (merkleLo.extractLsb' 560 96) (d ⟨0, by decide⟩) (q j)
  else if _h2 : j.val < 15 then
    mkNodeM ((merkleLo.extractLsb' 656 1008).extractLsb' (112 * (j.val - 6)) 112)
            ((mMid.extractLsb' 55 99).extractLsb' (11 * (j.val - 6)) 11) (q j)
  else if _h3 : j.val = 15 then
    mkRankNodeM ⟨1, by decide⟩ (merkleLo.extractLsb' 1664 96) (d ⟨1, by decide⟩) (q j)
  else if _h4 : j.val < 25 then
    mkNodeM ((merkleLo.extractLsb' 1760 1008).extractLsb' (112 * (j.val - 16)) 112)
            ((mMid.extractLsb' 154 99).extractLsb' (11 * (j.val - 16)) 11) (q j)
  else if _h5 : j.val = 25 then
    mkRankNodeM ⟨2, by decide⟩ (merkleLo.extractLsb' 2768 96) (d ⟨2, by decide⟩) (q j)
  else if _h6 : j.val < 34 then
    mkNodeM ((merkleLo.extractLsb' 2864 896).extractLsb' (112 * (j.val - 26)) 112)
            ((mMid.extractLsb' 253 88).extractLsb' (11 * (j.val - 26)) 11) (q j)
  else if _h7 : j.val = 34 then
    mkRankNodeM ⟨3, by decide⟩ (merkleLo.extractLsb' 3760 96) (d ⟨3, by decide⟩) (q j)
  else if _h8 : j.val < 41 then
    mkNodeM ((merkleLo.extractLsb' 3856 672).extractLsb' (112 * (j.val - 35)) 112)
            ((mMid.extractLsb' 341 66).extractLsb' (11 * (j.val - 35)) 11) (q j)
  else
    mkCarriedNodeM GC_BITS (merkleLo.extractLsb' 4528 96) (mMid.extractLsb' 407 11) (q j)

theorem decodeMerkleNode_5 (merkleLo : BitVec 4624) (mMid : BitVec 418) (d : Fin 4 → Nat)
    (q : Fin N_MERKLE → Fin 19) :
    decodeMerkleNode merkleLo mMid d q ⟨5, by decide⟩ =
      mkRankNodeM ⟨0, by decide⟩ (merkleLo.extractLsb' 560 96) (d ⟨0, by decide⟩) (q ⟨5, by decide⟩) := by
  simp only [decodeMerkleNode, show ¬ (5 < 5) by decide, ↓reduceDIte]

theorem decodeMerkleNode_15 (merkleLo : BitVec 4624) (mMid : BitVec 418) (d : Fin 4 → Nat)
    (q : Fin N_MERKLE → Fin 19) :
    decodeMerkleNode merkleLo mMid d q ⟨15, by decide⟩ =
      mkRankNodeM ⟨1, by decide⟩ (merkleLo.extractLsb' 1664 96) (d ⟨1, by decide⟩) (q ⟨15, by decide⟩) := by
  simp only [decodeMerkleNode, show ¬ (15 < 5) by decide, show (15 : Nat) ≠ 5 by decide,
    show ¬ (15 < 15) by decide, ↓reduceDIte]

theorem decodeMerkleNode_25 (merkleLo : BitVec 4624) (mMid : BitVec 418) (d : Fin 4 → Nat)
    (q : Fin N_MERKLE → Fin 19) :
    decodeMerkleNode merkleLo mMid d q ⟨25, by decide⟩ =
      mkRankNodeM ⟨2, by decide⟩ (merkleLo.extractLsb' 2768 96) (d ⟨2, by decide⟩) (q ⟨25, by decide⟩) := by
  simp only [decodeMerkleNode, show ¬ (25 < 5) by decide, show (25 : Nat) ≠ 5 by decide,
    show ¬ (25 < 15) by decide, show (25 : Nat) ≠ 15 by decide, show ¬ (25 < 25) by decide, ↓reduceDIte]

theorem decodeMerkleNode_34 (merkleLo : BitVec 4624) (mMid : BitVec 418) (d : Fin 4 → Nat)
    (q : Fin N_MERKLE → Fin 19) :
    decodeMerkleNode merkleLo mMid d q ⟨34, by decide⟩ =
      mkRankNodeM ⟨3, by decide⟩ (merkleLo.extractLsb' 3760 96) (d ⟨3, by decide⟩) (q ⟨34, by decide⟩) := by
  simp only [decodeMerkleNode, show ¬ (34 < 5) by decide, show (34 : Nat) ≠ 5 by decide,
    show ¬ (34 < 15) by decide, show (34 : Nat) ≠ 15 by decide, show ¬ (34 < 25) by decide,
    show (34 : Nat) ≠ 25 by decide, show ¬ (34 < 34) by decide, ↓reduceDIte]

def encodeSig (s : Sig) : Bytes SIG_BYTES :=
  let chainLo : BitVec 16200 := packChunks 120 N_CHAIN (fun i => chainLo120 (sigChainNode s i))
  let merkleLo : BitVec 4624 := encodeMerkleLo (sigMerkleNode s)
  let allMid : BitVec 958 :=
    encodeMerkleMid (sigMerkleNode s) ++ packChunks 4 N_CHAIN (fun i => chainMid4 (sigChainNode s i))
  let midLo : BitVec 952 := allMid.extractLsb' 0 952
  let remMid : BitVec 6 := allMid.extractLsb' 952 6
  let topBits : BitVec TOP_BITS := s.salt ++ remMid
  let cm : Nat := ctrPack (sigCtrNat s)
  let U : Nat := digitPack (sigRankNat s) topBits.toNat
  let tail : BitVec 1024 := BitVec.ofNat 1024
    (pack5Nat N_QUINTS (sigQuint s) + 19 ^ N_QUINTS * (cm + CTR_PROD * U))
  ((tail ++ midLo) ++ merkleLo) ++ chainLo

private def decodeSigParts (chainLo : BitVec 16200) (merkleLo : BitVec 4624)
    (midLo : BitVec 952) (tail : BitVec 1024) : Sig :=
  let tailNat : Nat := tail.toNat
  let valid : Bool := decide (tailNat < TAIL_LIMIT)
  let qNat : Nat := tailNat % 19 ^ N_QUINTS
  let topNat : Nat := tailNat / 19 ^ N_QUINTS
  let cm : Nat := topNat % CTR_PROD
  let uNat : Nat := topNat / CTR_PROD
  let dm : Nat := uNat % RANK_PROD
  let topBits : BitVec TOP_BITS := BitVec.ofNat TOP_BITS (uNat / RANK_PROD)
  let remMid : BitVec 6 := topBits.extractLsb' 0 6
  let salt : Salt := topBits.extractLsb' 6 129
  let ctr0 : BitVec 23 := BitVec.ofNat 23 (ctrUnpack cm ⟨0, by decide⟩)
  let ctr1 : BitVec 23 := BitVec.ofNat 23 (ctrUnpack cm ⟨1, by decide⟩)
  let ctr2 : BitVec 23 := BitVec.ofNat 23 (ctrUnpack cm ⟨2, by decide⟩)
  let ctr3 : BitVec 22 := BitVec.ofNat 22 (ctrUnpack cm ⟨3, by decide⟩)
  let allMid : BitVec 958 := remMid ++ midLo
  let cMid : BitVec 540 := allMid.extractLsb' 0 540
  let mMid : BitVec 418 := allMid.extractLsb' 540 418
  let getC (i : Fin N_CHAIN) : NodeC :=
    mkNodeC (chainLo.extractLsb' (120 * i.val) 120)
            (cMid.extractLsb' (4 * i.val) 4)
            ⟨(qNat / 19 ^ i.val) % 19, Nat.mod_lt _ (by decide)⟩
  let getM : Fin N_MERKLE → NodeM :=
    decodeMerkleNode merkleLo mMid (rankUnpack dm)
      (fun j => ⟨(qNat / 19 ^ (N_CHAIN + j.val)) % 19, Nat.mod_lt _ (by decide)⟩)
  sigFromNodes getC getM salt ctr0 ctr1 ctr2 ctr3 valid

def decodeSig (raw : Bytes SIG_BYTES) : Sig :=
  decodeSigParts (raw.extractLsb' 0 16200) (raw.extractLsb' 16200 4624)
    (raw.extractLsb' 20824 952) (raw.extractLsb' 21776 1024)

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

private theorem decodeMerkleNode_encode (getM : Fin N_MERKLE → NodeM) (d : Fin 4 → Nat)
    (hd0 : d ⟨0, by decide⟩ = rankDigit ⟨0, by decide⟩ (getM ⟨5, by decide⟩))
    (hd1 : d ⟨1, by decide⟩ = rankDigit ⟨1, by decide⟩ (getM ⟨15, by decide⟩))
    (hd2 : d ⟨2, by decide⟩ = rankDigit ⟨2, by decide⟩ (getM ⟨25, by decide⟩))
    (hd3 : d ⟨3, by decide⟩ = rankDigit ⟨3, by decide⟩ (getM ⟨34, by decide⟩))
    (hc0 : carryTarget ⟨0, by decide⟩ (getM ⟨5, by decide⟩) = 0)
    (hc1 : carryTarget ⟨1, by decide⟩ (getM ⟨15, by decide⟩) = 0)
    (hc2 : carryTarget ⟨2, by decide⟩ (getM ⟨25, by decide⟩) = 0)
    (hc3 : carryTarget ⟨3, by decide⟩ (getM ⟨34, by decide⟩) = 0)
    (hc4 : gcTarget (getM ⟨41, by decide⟩) = 0)
    (j : Fin N_MERKLE) :
    decodeMerkleNode (encodeMerkleLo getM) (encodeMerkleMid getM) d (fun k => (getM k).2.2) j = getM j := by
  unfold decodeMerkleNode encodeMerkleLo encodeMerkleMid
  dsimp only
  by_cases h0 : j.val < 5
  · rw [dif_pos h0, extract_append_lo, extract_append_lo]
    rw [extractChunk_packChunks (w := 112) (k := 5) _ ⟨j.val, h0⟩,
        extractChunk_packChunks (w := 11) (k := 5) _ ⟨j.val, h0⟩, mkNodeM_parts]
  rw [dif_neg h0]
  by_cases h1 : j.val = 5
  · rw [dif_pos h1]
    rw [extract_append_shift _ _ (by decide), extract_append_lo]
    have hj : j = ⟨5, by decide⟩ := Fin.ext h1
    subst hj; rw [hd0]; exact mkRankNodeM_parts ⟨0, by decide⟩ _ hc0
  rw [dif_neg h1]
  by_cases h2 : j.val < 15
  · rw [dif_pos h2]
    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
    rw [extract_append_shift _ _ (by decide), extract_append_lo]
    rw [extractChunk_packChunks (w := 112) (k := 9) _ ⟨j.val - 6, by omega⟩,
        extractChunk_packChunks (w := 11) (k := 9) _ ⟨j.val - 6, by omega⟩]
    have hj : (⟨6 + (j.val - 6), by omega⟩ : Fin N_MERKLE) = j := Fin.ext (by dsimp; omega)
    rw [hj, mkNodeM_parts]
  rw [dif_neg h2]
  by_cases h3 : j.val = 15
  · rw [dif_pos h3]
    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
        extract_append_shift _ _ (by decide), extract_append_lo]
    have hj : j = ⟨15, by decide⟩ := Fin.ext h3
    subst hj; rw [hd1]; exact mkRankNodeM_parts ⟨1, by decide⟩ _ hc1
  rw [dif_neg h3]
  by_cases h4 : j.val < 25
  · rw [dif_pos h4]
    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
    rw [extractChunk_packChunks (w := 112) (k := 9) _ ⟨j.val - 16, by omega⟩,
        extractChunk_packChunks (w := 11) (k := 9) _ ⟨j.val - 16, by omega⟩]
    have hj : (⟨16 + (j.val - 16), by omega⟩ : Fin N_MERKLE) = j := Fin.ext (by dsimp; omega)
    rw [hj, mkNodeM_parts]
  rw [dif_neg h4]
  by_cases h5 : j.val = 25
  · rw [dif_pos h5]
    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
        extract_append_shift _ _ (by decide), extract_append_lo]
    have hj : j = ⟨25, by decide⟩ := Fin.ext h5
    subst hj; rw [hd2]; exact mkRankNodeM_parts ⟨2, by decide⟩ _ hc2
  rw [dif_neg h5]
  by_cases h6 : j.val < 34
  · rw [dif_pos h6]
    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
        extract_append_shift _ _ (by decide), extract_append_lo]
    rw [extractChunk_packChunks (w := 112) (k := 8) _ ⟨j.val - 26, by omega⟩,
        extractChunk_packChunks (w := 11) (k := 8) _ ⟨j.val - 26, by omega⟩]
    have hj : (⟨26 + (j.val - 26), by omega⟩ : Fin N_MERKLE) = j := Fin.ext (by dsimp; omega)
    rw [hj, mkNodeM_parts]
  rw [dif_neg h6]
  by_cases h7 : j.val = 34
  · rw [dif_pos h7]
    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
        extract_append_shift _ _ (by decide), extract_append_lo]
    have hj : j = ⟨34, by decide⟩ := Fin.ext h7
    subst hj; rw [hd3]; exact mkRankNodeM_parts ⟨3, by decide⟩ _ hc3
  rw [dif_neg h7]
  by_cases h8 : j.val < 41
  · rw [dif_pos h8]
    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
    have hlt6 : j.val - 35 < 6 := by omega
    rw [extractChunk_packChunks (w := 112) (k := 6) _ ⟨j.val - 35, hlt6⟩,
        extractChunk_packChunks (w := 11) (k := 6) _ ⟨j.val - 35, hlt6⟩]
    have hj : (⟨35 + (j.val - 35), by omega⟩ : Fin N_MERKLE) = j := Fin.ext (by dsimp; omega)
    rw [hj, mkNodeM_parts]
  rw [dif_neg h8]
  rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
      extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
      extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
      extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_hi]
  rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
      extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_hi]
  have hj : j = ⟨41, by decide⟩ :=
    Fin.ext (by show j.val = 41; have := j.isLt; unfold N_MERKLE at this; omega)
  subst hj; exact mkCarriedNodeM_parts_gc _ hc4

private theorem encodeMerkleLo_decode (merkleLo : BitVec 4624) (mMid : BitVec 418) (d : Fin 4 → Nat)
    (hd : ∀ l, d l < rankM l) (q : Fin N_MERKLE → Fin 19) :
    encodeMerkleLo (decodeMerkleNode merkleLo mMid d q) = merkleLo := by
  unfold encodeMerkleLo
  have hU : packChunks 112 5 (fun k => merkleLo112 (decodeMerkleNode merkleLo mMid d q ⟨k.val, by unfold N_MERKLE; omega⟩)) =
      merkleLo.extractLsb' 0 560 := by
    have hf : (fun k : Fin 5 => merkleLo112 (decodeMerkleNode merkleLo mMid d q ⟨k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 5 => (merkleLo.extractLsb' 0 560).extractLsb' (112 * k.val) 112) := by
      funext k; simp only [decodeMerkleNode, k.isLt, ↓reduceDIte, merkleLo112_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h0c : rankLo96 (decodeMerkleNode merkleLo mMid d q ⟨5, by decide⟩) = merkleLo.extractLsb' 560 96 := by
    rw [decodeMerkleNode_5]; exact rankLo96_mkRankNodeM _ _ _ _ (rank_hd _ (hd _))
  have h0u : packChunks 112 9 (fun k => merkleLo112 (decodeMerkleNode merkleLo mMid d q ⟨6 + k.val, by unfold N_MERKLE; omega⟩)) =
      merkleLo.extractLsb' 656 1008 := by
    have hf : (fun k : Fin 9 => merkleLo112 (decodeMerkleNode merkleLo mMid d q ⟨6 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 9 => (merkleLo.extractLsb' 656 1008).extractLsb' (112 * k.val) 112) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (6 + k.val < 5) by omega, show 6 + k.val ≠ 5 by omega,
        show 6 + k.val < 15 by omega,
        ↓reduceDIte, Nat.add_sub_cancel_left, merkleLo112_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h1c : rankLo96 (decodeMerkleNode merkleLo mMid d q ⟨15, by decide⟩) = merkleLo.extractLsb' 1664 96 := by
    rw [decodeMerkleNode_15]; exact rankLo96_mkRankNodeM _ _ _ _ (rank_hd _ (hd _))
  have h1u : packChunks 112 9 (fun k => merkleLo112 (decodeMerkleNode merkleLo mMid d q ⟨16 + k.val, by unfold N_MERKLE; omega⟩)) =
      merkleLo.extractLsb' 1760 1008 := by
    have hf : (fun k : Fin 9 => merkleLo112 (decodeMerkleNode merkleLo mMid d q ⟨16 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 9 => (merkleLo.extractLsb' 1760 1008).extractLsb' (112 * k.val) 112) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (16 + k.val < 5) by omega, show 16 + k.val ≠ 5 by omega,
        show ¬ (16 + k.val < 15) by omega, show 16 + k.val ≠ 15 by omega,
        show 16 + k.val < 25 by omega,
        ↓reduceDIte, Nat.add_sub_cancel_left, merkleLo112_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h2c : rankLo96 (decodeMerkleNode merkleLo mMid d q ⟨25, by decide⟩) = merkleLo.extractLsb' 2768 96 := by
    rw [decodeMerkleNode_25]; exact rankLo96_mkRankNodeM _ _ _ _ (rank_hd _ (hd _))
  have h2u : packChunks 112 8 (fun k => merkleLo112 (decodeMerkleNode merkleLo mMid d q ⟨26 + k.val, by unfold N_MERKLE; omega⟩)) =
      merkleLo.extractLsb' 2864 896 := by
    have hf : (fun k : Fin 8 => merkleLo112 (decodeMerkleNode merkleLo mMid d q ⟨26 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 8 => (merkleLo.extractLsb' 2864 896).extractLsb' (112 * k.val) 112) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (26 + k.val < 5) by omega, show 26 + k.val ≠ 5 by omega,
        show ¬ (26 + k.val < 15) by omega, show 26 + k.val ≠ 15 by omega,
        show ¬ (26 + k.val < 25) by omega, show 26 + k.val ≠ 25 by omega,
        show 26 + k.val < 34 by omega,
        ↓reduceDIte, Nat.add_sub_cancel_left, merkleLo112_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h3c : rankLo96 (decodeMerkleNode merkleLo mMid d q ⟨34, by decide⟩) = merkleLo.extractLsb' 3760 96 := by
    rw [decodeMerkleNode_34]; exact rankLo96_mkRankNodeM _ _ _ _ (rank_hd _ (hd _))
  have h3u : packChunks 112 6 (fun k => merkleLo112 (decodeMerkleNode merkleLo mMid d q ⟨35 + k.val, by unfold N_MERKLE; omega⟩)) =
      merkleLo.extractLsb' 3856 672 := by
    have hf : (fun k : Fin 6 => merkleLo112 (decodeMerkleNode merkleLo mMid d q ⟨35 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 6 => (merkleLo.extractLsb' 3856 672).extractLsb' (112 * k.val) 112) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (35 + k.val < 5) by omega, show 35 + k.val ≠ 5 by omega,
        show ¬ (35 + k.val < 15) by omega, show 35 + k.val ≠ 15 by omega,
        show ¬ (35 + k.val < 25) by omega, show 35 + k.val ≠ 25 by omega,
        show ¬ (35 + k.val < 34) by omega, show 35 + k.val ≠ 34 by omega,
        show 35 + k.val < 41 by omega,
        ↓reduceDIte, Nat.add_sub_cancel_left, merkleLo112_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h4c : carriedLo96 GC_BITS (decodeMerkleNode merkleLo mMid d q ⟨41, by decide⟩) =
      merkleLo.extractLsb' 4528 96 := by
    simp only [decodeMerkleNode, show ¬ (41 < 5) by decide, show (41 : Nat) ≠ 5 by decide,
      show ¬ (41 < 15) by decide, show (41 : Nat) ≠ 15 by decide, show ¬ (41 < 25) by decide,
      show (41 : Nat) ≠ 25 by decide, show ¬ (41 < 34) by decide, show (41 : Nat) ≠ 34 by decide,
      show ¬ (41 < 41) by decide, ↓reduceDIte]
    exact carriedLo96_mkCarriedNodeM GC_BITS (by decide) _ _ _
  dsimp only
  rw [hU, h0c, h0u, h1c, h1u, h2c, h2u, h3c, h3u, h4c]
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

private theorem encodeMerkleMid_decode (merkleLo : BitVec 4624) (mMid : BitVec 418) (d : Fin 4 → Nat)
    (q : Fin N_MERKLE → Fin 19) :
    encodeMerkleMid (decodeMerkleNode merkleLo mMid d q) = mMid := by
  unfold encodeMerkleMid
  have hU : packChunks 11 5 (fun k => merkleMid11 (decodeMerkleNode merkleLo mMid d q ⟨k.val, by unfold N_MERKLE; omega⟩)) =
      mMid.extractLsb' 0 55 := by
    have hf : (fun k : Fin 5 => merkleMid11 (decodeMerkleNode merkleLo mMid d q ⟨k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 5 => (mMid.extractLsb' 0 55).extractLsb' (11 * k.val) 11) := by
      funext k; simp only [decodeMerkleNode, k.isLt, ↓reduceDIte, merkleMid11_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h0u : packChunks 11 9 (fun k => merkleMid11 (decodeMerkleNode merkleLo mMid d q ⟨6 + k.val, by unfold N_MERKLE; omega⟩)) =
      mMid.extractLsb' 55 99 := by
    have hf : (fun k : Fin 9 => merkleMid11 (decodeMerkleNode merkleLo mMid d q ⟨6 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 9 => (mMid.extractLsb' 55 99).extractLsb' (11 * k.val) 11) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (6 + k.val < 5) by omega, show 6 + k.val ≠ 5 by omega,
        show 6 + k.val < 15 by omega,
        ↓reduceDIte, Nat.add_sub_cancel_left, merkleMid11_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h1u : packChunks 11 9 (fun k => merkleMid11 (decodeMerkleNode merkleLo mMid d q ⟨16 + k.val, by unfold N_MERKLE; omega⟩)) =
      mMid.extractLsb' 154 99 := by
    have hf : (fun k : Fin 9 => merkleMid11 (decodeMerkleNode merkleLo mMid d q ⟨16 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 9 => (mMid.extractLsb' 154 99).extractLsb' (11 * k.val) 11) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (16 + k.val < 5) by omega, show 16 + k.val ≠ 5 by omega,
        show ¬ (16 + k.val < 15) by omega, show 16 + k.val ≠ 15 by omega,
        show 16 + k.val < 25 by omega,
        ↓reduceDIte, Nat.add_sub_cancel_left, merkleMid11_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h2u : packChunks 11 8 (fun k => merkleMid11 (decodeMerkleNode merkleLo mMid d q ⟨26 + k.val, by unfold N_MERKLE; omega⟩)) =
      mMid.extractLsb' 253 88 := by
    have hf : (fun k : Fin 8 => merkleMid11 (decodeMerkleNode merkleLo mMid d q ⟨26 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 8 => (mMid.extractLsb' 253 88).extractLsb' (11 * k.val) 11) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (26 + k.val < 5) by omega, show 26 + k.val ≠ 5 by omega,
        show ¬ (26 + k.val < 15) by omega, show 26 + k.val ≠ 15 by omega,
        show ¬ (26 + k.val < 25) by omega, show 26 + k.val ≠ 25 by omega,
        show 26 + k.val < 34 by omega,
        ↓reduceDIte, Nat.add_sub_cancel_left, merkleMid11_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h3u : packChunks 11 6 (fun k => merkleMid11 (decodeMerkleNode merkleLo mMid d q ⟨35 + k.val, by unfold N_MERKLE; omega⟩)) =
      mMid.extractLsb' 341 66 := by
    have hf : (fun k : Fin 6 => merkleMid11 (decodeMerkleNode merkleLo mMid d q ⟨35 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 6 => (mMid.extractLsb' 341 66).extractLsb' (11 * k.val) 11) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (35 + k.val < 5) by omega, show 35 + k.val ≠ 5 by omega,
        show ¬ (35 + k.val < 15) by omega, show 35 + k.val ≠ 15 by omega,
        show ¬ (35 + k.val < 25) by omega, show 35 + k.val ≠ 25 by omega,
        show ¬ (35 + k.val < 34) by omega, show 35 + k.val ≠ 34 by omega,
        show 35 + k.val < 41 by omega,
        ↓reduceDIte, Nat.add_sub_cancel_left, merkleMid11_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h4c : carriedMid GC_BITS (decodeMerkleNode merkleLo mMid d q ⟨41, by decide⟩) =
      mMid.extractLsb' 407 11 := by
    simp only [decodeMerkleNode, show ¬ (41 < 5) by decide, show (41 : Nat) ≠ 5 by decide,
      show ¬ (41 < 15) by decide, show (41 : Nat) ≠ 15 by decide, show ¬ (41 < 25) by decide,
      show (41 : Nat) ≠ 25 by decide, show ¬ (41 < 34) by decide, show (41 : Nat) ≠ 34 by decide,
      show ¬ (41 < 41) by decide, ↓reduceDIte]
    exact carriedMid_mkCarriedNodeM GC_BITS (by decide) _ _ _
  dsimp only
  rw [hU, h0u, h1u, h2u, h3u, h4c]
  rw [append_extract_cat 341 66 11 mMid,
      append_extract_cat 253 88 (11 + 66) mMid,
      append_extract_cat 154 99 (11 + 66 + 88) mMid,
      append_extract_cat 55 99 (11 + 66 + 88 + 99) mMid,
      append_extract_cat 0 55 (11 + 66 + 88 + 99 + 99) mMid]
  exact extractLsb'_self mMid

private theorem decodeMerkleNode_quint (merkleLo : BitVec 4624) (mMid : BitVec 418) (d : Fin 4 → Nat)
    (q : Fin N_MERKLE → Fin 19) (j : Fin N_MERKLE) :
    (decodeMerkleNode merkleLo mMid d q j).2.2 = q j := by
  unfold decodeMerkleNode
  repeat' (split_ifs <;> try rfl)

/-! ### Main Wire Codec Theorems & Global `WireCodec` Instance -/

theorem decode_cleared (raw : Bytes SIG_BYTES) : CarryCleared (decodeSig raw) := by
  intro l
  unfold decodeSig decodeSigParts sigFromNodes authZero
  fin_cases l <;> dsimp only
  · rw [decodeMerkleNode_5]
    exact carryTarget_mkRankNodeM _ _ _ _ (rank_hd _ (rankUnpack_lt _ _))
  · rw [decodeMerkleNode_15]
    exact carryTarget_mkRankNodeM _ _ _ _ (rank_hd _ (rankUnpack_lt _ _))
  · rw [decodeMerkleNode_25]
    exact carryTarget_mkRankNodeM _ _ _ _ (rank_hd _ (rankUnpack_lt _ _))
  · rw [decodeMerkleNode_34]
    exact carryTarget_mkRankNodeM _ _ _ _ (rank_hd _ (rankUnpack_lt _ _))

theorem decode_gc (raw : Bytes SIG_BYTES) : GcCleared (decodeSig raw) := by
  unfold GcCleared decodeSig decodeSigParts sigFromNodes gcIdx
  dsimp only
  simp only [decodeMerkleNode, show ¬ (41 < 5) by decide, show (41 : Nat) ≠ 5 by decide,
    show ¬ (41 < 15) by decide, show (41 : Nat) ≠ 15 by decide, show ¬ (41 < 25) by decide,
    show (41 : Nat) ≠ 25 by decide, show ¬ (41 < 34) by decide, show (41 : Nat) ≠ 34 by decide,
    show ¬ (41 < 41) by decide, ↓reduceDIte]
  exact gcTarget_mkCarriedNodeM _ _ _

/-- A counter decoded as `BitVec.ofNat w (ctrUnpack n l)` is below its cap. -/
private theorem ctr_ofNat_lt (w : Nat) (l : Fin 4) (n : Nat) (hw : htCtrCap l ≤ 2 ^ w) :
    (BitVec.ofNat w (ctrUnpack n l)).toNat < htCtrCap l := by
  have h := ctrUnpack_lt n l
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le h hw)]
  exact h

private theorem ctr_ofNat_toNat (w : Nat) (l : Fin 4) (n : Nat) (hw : htCtrCap l ≤ 2 ^ w) :
    (BitVec.ofNat w (ctrUnpack n l)).toNat = ctrUnpack n l := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le (ctrUnpack_lt n l) hw)]

theorem decode_ctr (raw : Bytes SIG_BYTES) : CtrInBounds (decodeSig raw) := by
  intro l
  unfold decodeSig decodeSigParts sigFromNodes
  fin_cases l
  · exact ctr_ofNat_lt 23 ⟨0, by decide⟩ _ (by decide)
  · exact ctr_ofNat_lt 23 ⟨1, by decide⟩ _ (by decide)
  · exact ctr_ofNat_lt 23 ⟨2, by decide⟩ _ (by decide)
  · exact ctr_ofNat_lt 22 ⟨3, by decide⟩ _ (by decide)

/-- The decoded counter is the mixed-radix digit of the tail's top part (a2; the machine's `divmod_u32` chain). -/
theorem decodeSig_ctr_toNat (raw : Bytes SIG_BYTES) (l : Fin 4) :
    ((decodeSig raw).ht l).ctr.toNat = ctrUnpack ((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS) l := by
  rw [← ctrUnpack_mod]
  unfold decodeSig decodeSigParts sigFromNodes
  fin_cases l
  · exact ctr_ofNat_toNat 23 ⟨0, by decide⟩ _ (by decide)
  · exact ctr_ofNat_toNat 23 ⟨1, by decide⟩ _ (by decide)
  · exact ctr_ofNat_toNat 23 ⟨2, by decide⟩ _ (by decide)
  · exact ctr_ofNat_toNat 22 ⟨3, by decide⟩ _ (by decide)

/-- The decoded rank digit of `auth[l][0]` is digit `l` of the tail part above the counters (the machine's
`divmod_u32` chain over `M_l`). -/
theorem decodeSig_rank (raw : Bytes SIG_BYTES) (l : Fin 4) :
    sigRankNat (decodeSig raw) l =
      rankUnpack ((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD) l := by
  rw [← rankUnpack_mod]
  unfold sigRankNat decodeSig decodeSigParts
  dsimp only
  rw [sigMerkleNode_sigFromNodes]
  fin_cases l
  · show rankDigit ⟨0, by decide⟩ (decodeMerkleNode _ _ _ _ ⟨5, by decide⟩) = _
    rw [decodeMerkleNode_5]
    exact rankDigit_mkRankNodeM _ _ _ _ (rank_hd _ (rankUnpack_lt _ _))
  · show rankDigit ⟨1, by decide⟩ (decodeMerkleNode _ _ _ _ ⟨15, by decide⟩) = _
    rw [decodeMerkleNode_15]
    exact rankDigit_mkRankNodeM _ _ _ _ (rank_hd _ (rankUnpack_lt _ _))
  · show rankDigit ⟨2, by decide⟩ (decodeMerkleNode _ _ _ _ ⟨25, by decide⟩) = _
    rw [decodeMerkleNode_25]
    exact rankDigit_mkRankNodeM _ _ _ _ (rank_hd _ (rankUnpack_lt _ _))
  · show rankDigit ⟨3, by decide⟩ (decodeMerkleNode _ _ _ _ ⟨34, by decide⟩) = _
    rw [decodeMerkleNode_34]
    exact rankDigit_mkRankNodeM _ _ _ _ (rank_hd _ (rankUnpack_lt _ _))

/-- The decoded salt is bits `6..134` of the tail part above the counters and the rank digits (`remMid` is the
low `6` bits). -/
theorem decodeSig_salt (raw : Bytes SIG_BYTES) :
    (decodeSig raw).salt =
      (BitVec.ofNat TOP_BITS ((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD / RANK_PROD)).extractLsb' 6 129 :=
  rfl

/-- The six top mid bits are the low `6` bits of the same top part. -/
theorem decodeSig_remMid (raw : Bytes SIG_BYTES) :
    (decodeSig raw).salt ++
        (BitVec.ofNat TOP_BITS ((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD / RANK_PROD)).extractLsb' 0 6 =
      BitVec.ofNat TOP_BITS ((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD / RANK_PROD) := by
  rw [decodeSig_salt]; exact append_extract_split 6 129 _

private theorem decodeSigParts_of (chainLo : BitVec 16200) (merkleLo : BitVec 4624)
    (midLo : BitVec 952) (tail : BitVec 1024)
    (qNat : Nat) (topBits : BitVec TOP_BITS) (allMid : BitVec 958)
    (hlt : tail.toNat < TAIL_LIMIT)
    (hq : tail.toNat % 19 ^ N_QUINTS = qNat)
    (htop : BitVec.ofNat TOP_BITS (tail.toNat / 19 ^ N_QUINTS / CTR_PROD / RANK_PROD) = topBits)
    (cm : Nat) (hcm : tail.toNat / 19 ^ N_QUINTS % CTR_PROD = cm)
    (dm : Nat) (hdm : tail.toNat / 19 ^ N_QUINTS / CTR_PROD % RANK_PROD = dm)
    (hall : topBits.extractLsb' 0 6 ++ midLo = allMid) :
    decodeSigParts chainLo merkleLo midLo tail =
      sigFromNodes
        (fun i => mkNodeC (chainLo.extractLsb' (120 * i.val) 120)
            ((allMid.extractLsb' 0 540).extractLsb' (4 * i.val) 4)
            ⟨(qNat / 19 ^ i.val) % 19, Nat.mod_lt _ (by decide)⟩)
        (decodeMerkleNode merkleLo (allMid.extractLsb' 540 418) (rankUnpack dm)
            (fun j => ⟨(qNat / 19 ^ (N_CHAIN + j.val)) % 19, Nat.mod_lt _ (by decide)⟩))
        (topBits.extractLsb' 6 129)
        (BitVec.ofNat 23 (ctrUnpack cm ⟨0, by decide⟩)) (BitVec.ofNat 23 (ctrUnpack cm ⟨1, by decide⟩))
        (BitVec.ofNat 23 (ctrUnpack cm ⟨2, by decide⟩)) (BitVec.ofNat 22 (ctrUnpack cm ⟨3, by decide⟩))
        true := by
  unfold decodeSigParts; dsimp only
  simp only [decide_eq_true hlt, hq, htop, hcm, hdm, hall]

theorem decode_encode (s : Sig) (hv : s.validTail = true) (hcl : CarryCleared s)
    (hctr : CtrInBounds s) (hgc : GcCleared s) :
    decodeSig (encodeSig s) = s := by
  let chainLo : BitVec 16200 := packChunks 120 N_CHAIN (fun i => chainLo120 (sigChainNode s i))
  let merkleLo : BitVec 4624 := encodeMerkleLo (sigMerkleNode s)
  let cMid : BitVec 540 := packChunks 4 N_CHAIN (fun i => chainMid4 (sigChainNode s i))
  let mMid : BitVec 418 := encodeMerkleMid (sigMerkleNode s)
  let allMid : BitVec 958 := mMid ++ cMid
  let midLo : BitVec 952 := allMid.extractLsb' 0 952
  let remMid : BitVec 6 := allMid.extractLsb' 952 6
  let topBits : BitVec TOP_BITS := s.salt ++ remMid
  let cm : Nat := ctrPack (sigCtrNat s)
  have hcb : ∀ l, sigCtrNat s l < htCtrCap l := fun l => hctr l
  have hcm_lt : cm < CTR_PROD := ctrPack_lt _ hcb
  let dm : Nat := rankPack (sigRankNat s)
  have hrb : ∀ l, sigRankNat s l < rankM l := fun l => rankDigit_lt l _
  have hdm_lt : dm < RANK_PROD := rankPack_lt _ hrb
  let U : Nat := digitPack (sigRankNat s) topBits.toNat
  have hU_eq : U = dm + RANK_PROD * topBits.toNat := digitPack_eq _ _
  have hU_lt : U < RANK_PROD * 2 ^ TOP_BITS := by rw [hU_eq]; exact mix_lt hdm_lt topBits.isLt
  let topNat : Nat := cm + CTR_PROD * U
  have htopNat_lt : topNat < CTR_PROD * (RANK_PROD * 2 ^ TOP_BITS) := mix_lt hcm_lt hU_lt
  let tailNat := pack5Nat N_QUINTS (sigQuint s) + 19 ^ N_QUINTS * topNat
  have hqlt : pack5Nat N_QUINTS (sigQuint s) < 19 ^ N_QUINTS := pack5Nat_lt _ _
  have htail_lt : tailNat < TAIL_LIMIT := mix_lt hqlt htopNat_lt
  have htail1024 : tailNat < 2 ^ 1024 := lt_trans htail_lt tail_limit_lt
  have hraw : encodeSig s = ((BitVec.ofNat 1024 tailNat ++ midLo) ++ merkleLo) ++ chainLo := rfl
  have hex_chain : (encodeSig s).extractLsb' 0 16200 = chainLo := by rw [hraw]; exact extract_append_lo _ _
  have hex_merkle : (encodeSig s).extractLsb' 16200 4624 = merkleLo := by
    rw [hraw, extract_append_shift _ _ (by decide), extract_append_lo]
  have hex_mid : (encodeSig s).extractLsb' 20824 952 = midLo := by
    rw [hraw, extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
  have hex_tail : (encodeSig s).extractLsb' 21776 1024 = BitVec.ofNat 1024 tailNat := by
    rw [hraw, extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_hi]
  have htn : (BitVec.ofNat 1024 tailNat).toNat = tailNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htail1024]
  have hqmod : tailNat % 19 ^ N_QUINTS = pack5Nat N_QUINTS (sigQuint s) := mix_mod hqlt
  have htopdiv : tailNat / 19 ^ N_QUINTS = topNat := mix_div hqlt
  have hUdiv : topNat / CTR_PROD = U := mix_div hcm_lt
  have hcmdiv : topNat % CTR_PROD = cm := mix_mod hcm_lt
  have hdmdiv : topNat / CTR_PROD % RANK_PROD = dm := by rw [hUdiv, hU_eq]; exact mix_mod hdm_lt
  have htop_bv : BitVec.ofNat TOP_BITS (topNat / CTR_PROD / RANK_PROD) = topBits := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, hUdiv, hU_eq, mix_div hdm_lt]
    exact Nat.mod_eq_of_lt topBits.isLt
  have hrem : topBits.extractLsb' 0 6 = remMid := extract_append_lo _ _
  have hsalt : topBits.extractLsb' 6 129 = s.salt := extract_append_hi _ _
  have hallMid : remMid ++ midLo = allMid := append_extract_split 952 6 allMid
  have hunpack : ctrUnpack cm = sigCtrNat s := ctrUnpack_ctrPack _ hcb
  have hc0 : BitVec.ofNat 23 (ctrUnpack cm ⟨0, by decide⟩) = (s.ht ⟨0, by decide⟩).ctr := by
    rw [hunpack]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (BitVec.isLt _)
  have hc1 : BitVec.ofNat 23 (ctrUnpack cm ⟨1, by decide⟩) = (s.ht ⟨1, by decide⟩).ctr := by
    rw [hunpack]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (BitVec.isLt _)
  have hc2 : BitVec.ofNat 23 (ctrUnpack cm ⟨2, by decide⟩) = (s.ht ⟨2, by decide⟩).ctr := by
    rw [hunpack]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (BitVec.isLt _)
  have hc3 : BitVec.ofNat 22 (ctrUnpack cm ⟨3, by decide⟩) = (s.ht ⟨3, by decide⟩).ctr := by
    rw [hunpack]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (BitVec.isLt _)
  have hrunpack : rankUnpack dm = sigRankNat s := rankUnpack_rankPack _ hrb
  have hcMid_eq : allMid.extractLsb' 0 540 = cMid := extract_append_lo _ _
  have hmMid_eq : allMid.extractLsb' 540 418 = mMid := extract_append_hi _ _
  have hgetC :
      (fun i : Fin N_CHAIN =>
        mkNodeC (chainLo.extractLsb' (120 * i.val) 120)
                (cMid.extractLsb' (4 * i.val) 4)
                ⟨(pack5Nat N_QUINTS (sigQuint s) / 19 ^ i.val) % 19, Nat.mod_lt _ (by decide)⟩) =
      sigChainNode s := by
    funext i
    rw [extractChunk_packChunks (w := 120) (k := N_CHAIN) _ i,
        extractChunk_packChunks (w := 4) (k := N_CHAIN) _ i]
    have hq := unpack5_pack5Nat N_QUINTS (sigQuint s) ⟨i.val, by have := i.isLt; unfold N_CHAIN N_QUINTS at *; omega⟩
    have hq' : (⟨(pack5Nat N_QUINTS (sigQuint s) / 19 ^ i.val) % 19, Nat.mod_lt _ (by decide)⟩ : Fin 19) =
        (sigChainNode s i).2.2 := by
      apply Fin.ext; dsimp; rw [hq]; simp [sigQuint, i.isLt]
    rw [hq', mkNodeC_parts]
  have hqM : (fun j : Fin N_MERKLE =>
      (⟨(pack5Nat N_QUINTS (sigQuint s) / 19 ^ (N_CHAIN + j.val)) % 19, Nat.mod_lt _ (by decide)⟩ : Fin 19)) =
      fun j => (sigMerkleNode s j).2.2 := by
    funext j
    have hq := unpack5_pack5Nat N_QUINTS (sigQuint s) ⟨N_CHAIN + j.val, by have := j.isLt; unfold N_MERKLE N_CHAIN N_QUINTS at *; omega⟩
    apply Fin.ext; dsimp; rw [hq]
    have hjlt := j.isLt; unfold N_MERKLE at hjlt
    simp [sigQuint, show ¬ (N_CHAIN + j.val < N_CHAIN) by omega, show N_CHAIN + j.val < N_NODES by unfold N_CHAIN N_NODES; omega]
  have hgetM :
      decodeMerkleNode merkleLo mMid (rankUnpack dm)
        (fun j => ⟨(pack5Nat N_QUINTS (sigQuint s) / 19 ^ (N_CHAIN + j.val)) % 19, Nat.mod_lt _ (by decide)⟩) =
      sigMerkleNode s := by
    funext j
    rw [hqM]
    have hc4 : gcTarget (sigMerkleNode s ⟨41, by decide⟩) = 0 := by
      have hm : sigMerkleNode s ⟨41, by decide⟩ = (s.ht ⟨3, by decide⟩).auth gcIdx := by
        simp only [sigMerkleNode, show ¬ (41 < 5) by decide, show ¬ (41 < 15) by decide,
          show ¬ (41 < 25) by decide, show ¬ (41 < 34) by decide, ↓reduceDIte]
        rfl
      rw [hm]; exact hgc
    exact decodeMerkleNode_encode (sigMerkleNode s) (rankUnpack dm)
      (by rw [hrunpack]; rfl) (by rw [hrunpack]; rfl) (by rw [hrunpack]; rfl) (by rw [hrunpack]; rfl)
      (hcl ⟨0, by decide⟩) (hcl ⟨1, by decide⟩) (hcl ⟨2, by decide⟩) (hcl ⟨3, by decide⟩) hc4 j
  unfold decodeSig
  rw [hex_chain, hex_merkle, hex_mid, hex_tail]
  rw [decodeSigParts_of chainLo merkleLo midLo (BitVec.ofNat 1024 tailNat)
        (pack5Nat N_QUINTS (sigQuint s)) topBits allMid
        (by rw [htn]; exact htail_lt)
        (by rw [htn]; exact hqmod)
        (by rw [htn, htopdiv]; exact htop_bv)
        cm (by rw [htn, htopdiv]; exact hcmdiv)
        dm (by rw [htn, htopdiv]; exact hdmdiv)
        (by rw [hrem]; exact hallMid)]
  rw [hcMid_eq, hmMid_eq, hsalt, hc0, hc1, hc2, hc3, hgetC, hgetM]
  have hself := sigFromNodes_self s
  rw [hv] at hself
  exact hself

theorem encode_decode (raw : Bytes SIG_BYTES) (hv : (decodeSig raw).validTail = true) :
    encodeSig (decodeSig raw) = raw := by
  let chainLo : BitVec 16200 := raw.extractLsb' 0 16200
  let merkleLo : BitVec 4624 := raw.extractLsb' 16200 4624
  let midLo : BitVec 952 := raw.extractLsb' 20824 952
  let tail1024 : BitVec 1024 := raw.extractLsb' 21776 1024
  let tailNat : Nat := tail1024.toNat
  have hlt : tailNat < TAIL_LIMIT := by
    unfold decodeSig decodeSigParts sigFromNodes at hv; dsimp only at hv
    exact of_decide_eq_true hv
  let qNat := tailNat % 19 ^ N_QUINTS
  let topNat := tailNat / 19 ^ N_QUINTS
  have htop_lt : topNat < CTR_PROD * (RANK_PROD * 2 ^ TOP_BITS) := Nat.div_lt_of_lt_mul hlt
  have hprod_pos : 0 < CTR_PROD := by decide
  have hrprod_pos : 0 < RANK_PROD := by decide
  let cm : Nat := topNat % CTR_PROD
  have hcm_lt : cm < CTR_PROD := Nat.mod_lt _ hprod_pos
  let uNat : Nat := topNat / CTR_PROD
  have huNat_lt : uNat < RANK_PROD * 2 ^ TOP_BITS := Nat.div_lt_of_lt_mul htop_lt
  let dm : Nat := uNat % RANK_PROD
  have hdm_lt : dm < RANK_PROD := Nat.mod_lt _ hrprod_pos
  have hraw_lt : uNat / RANK_PROD < 2 ^ TOP_BITS := Nat.div_lt_of_lt_mul huNat_lt
  let topBits : BitVec TOP_BITS := BitVec.ofNat TOP_BITS (uNat / RANK_PROD)
  let remMid : BitVec 6 := topBits.extractLsb' 0 6
  let salt : Salt := topBits.extractLsb' 6 129
  let ctr0 : BitVec 23 := BitVec.ofNat 23 (ctrUnpack cm ⟨0, by decide⟩)
  let ctr1 : BitVec 23 := BitVec.ofNat 23 (ctrUnpack cm ⟨1, by decide⟩)
  let ctr2 : BitVec 23 := BitVec.ofNat 23 (ctrUnpack cm ⟨2, by decide⟩)
  let ctr3 : BitVec 22 := BitVec.ofNat 22 (ctrUnpack cm ⟨3, by decide⟩)
  let allMid : BitVec 958 := remMid ++ midLo
  let cMid : BitVec 540 := allMid.extractLsb' 0 540
  let mMid : BitVec 418 := allMid.extractLsb' 540 418
  let getC (i : Fin N_CHAIN) : NodeC :=
    mkNodeC (chainLo.extractLsb' (120 * i.val) 120)
            (cMid.extractLsb' (4 * i.val) 4)
            ⟨(qNat / 19 ^ i.val) % 19, Nat.mod_lt _ (by decide)⟩
  let getM : Fin N_MERKLE → NodeM :=
    decodeMerkleNode merkleLo mMid (rankUnpack dm) (fun j => ⟨(qNat / 19 ^ (N_CHAIN + j.val)) % 19, Nat.mod_lt _ (by decide)⟩)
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
    exact encodeMerkleLo_decode merkleLo mMid (rankUnpack dm) (rankUnpack_lt dm) _
  have hcMid : packChunks 4 N_CHAIN (fun i => chainMid4 (sigChainNode (decodeSig raw) i)) = cMid := by
    have hf : (fun i : Fin N_CHAIN => chainMid4 (sigChainNode (decodeSig raw) i)) =
        (fun i => cMid.extractLsb' (4 * i.val) 4) := by
      funext i; rw [hchain i]; exact chainMid4_mkNodeC ..
    rw [hf]; exact packChunks_extractChunk (w := 4) (k := N_CHAIN) (by decide) cMid
  have hmMid : encodeMerkleMid (sigMerkleNode (decodeSig raw)) = mMid := by
    rw [hmerkle]
    exact encodeMerkleMid_decode merkleLo mMid (rankUnpack dm) _
  have hallMid : mMid ++ cMid = allMid := append_extract_split 540 418 allMid
  have hmidLo : allMid.extractLsb' 0 952 = midLo := extract_append_lo _ _
  have hremMid : allMid.extractLsb' 952 6 = remMid := extract_append_hi _ _
  have htopRe : salt ++ remMid = topBits := append_extract_split 6 129 topBits
  have hR0 : rankDigit ⟨0, by decide⟩ (sigMerkleNode (decodeSig raw) ⟨5, by decide⟩) = rankUnpack dm ⟨0, by decide⟩ := by
    rw [hmerkle]; dsimp only [getM]; rw [decodeMerkleNode_5]
    exact rankDigit_mkRankNodeM _ _ _ _ (rank_hd _ (rankUnpack_lt _ _))
  have hR1 : rankDigit ⟨1, by decide⟩ (sigMerkleNode (decodeSig raw) ⟨15, by decide⟩) = rankUnpack dm ⟨1, by decide⟩ := by
    rw [hmerkle]; dsimp only [getM]; rw [decodeMerkleNode_15]
    exact rankDigit_mkRankNodeM _ _ _ _ (rank_hd _ (rankUnpack_lt _ _))
  have hR2 : rankDigit ⟨2, by decide⟩ (sigMerkleNode (decodeSig raw) ⟨25, by decide⟩) = rankUnpack dm ⟨2, by decide⟩ := by
    rw [hmerkle]; dsimp only [getM]; rw [decodeMerkleNode_25]
    exact rankDigit_mkRankNodeM _ _ _ _ (rank_hd _ (rankUnpack_lt _ _))
  have hR3 : rankDigit ⟨3, by decide⟩ (sigMerkleNode (decodeSig raw) ⟨34, by decide⟩) = rankUnpack dm ⟨3, by decide⟩ := by
    rw [hmerkle]; dsimp only [getM]; rw [decodeMerkleNode_34]
    exact rankDigit_mkRankNodeM _ _ _ _ (rank_hd _ (rankUnpack_lt _ _))
  have hrankNat : sigRankNat (decodeSig raw) = rankUnpack dm := by
    funext l
    fin_cases l
    · exact hR0
    · exact hR1
    · exact hR2
    · exact hR3
  have hctrNat : sigCtrNat (decodeSig raw) = ctrUnpack cm := by
    funext l
    rw [hdec]
    fin_cases l
    · exact ctr_ofNat_toNat 23 ⟨0, by decide⟩ cm (by decide)
    · exact ctr_ofNat_toNat 23 ⟨1, by decide⟩ cm (by decide)
    · exact ctr_ofNat_toNat 23 ⟨2, by decide⟩ cm (by decide)
    · exact ctr_ofNat_toNat 22 ⟨3, by decide⟩ cm (by decide)
  have hcmRe : ctrPack (sigCtrNat (decodeSig raw)) = cm := by
    rw [hctrNat]; exact ctrPack_ctrUnpack cm hcm_lt
  have hURe : digitPack (sigRankNat (decodeSig raw)) topBits.toNat = uNat := by
    rw [digitPack_eq, hrankNat, rankPack_rankUnpack dm hdm_lt]
    simp only [topBits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hraw_lt]
    exact Nat.mod_add_div uNat RANK_PROD
  have hqPack : pack5Nat N_QUINTS (sigQuint (decodeSig raw)) = qNat := by
    have hq : sigQuint (decodeSig raw) = fun k : Fin N_QUINTS =>
        ⟨(qNat / 19 ^ k.val) % 19, Nat.mod_lt _ (by decide)⟩ := by
      funext k; unfold sigQuint
      by_cases hk : k.val < N_CHAIN
      · rw [dif_pos hk, hchain]; rfl
      · rw [dif_neg hk]
        by_cases hk2 : k.val < N_NODES
        · rw [dif_pos hk2, hmerkle]
          dsimp only [getM]; rw [decodeMerkleNode_quint]
          apply Fin.ext; dsimp; rw [Nat.add_sub_of_le (by omega)]
        · exact (hk2 k.isLt).elim
    rw [hq]
    exact pack5Nat_unpack5 N_QUINTS qNat (Nat.mod_lt _ (by positivity))
  have htailRe : BitVec.ofNat 1024 (qNat + 19 ^ N_QUINTS *
      (cm + CTR_PROD * digitPack (sigRankNat (decodeSig raw)) topBits.toNat)) = tail1024 := by
    have htopN : cm + CTR_PROD * digitPack (sigRankNat (decodeSig raw)) topBits.toNat = topNat := by
      rw [hURe]; exact Nat.mod_add_div topNat CTR_PROD
    rw [htopN, add_comm, Nat.div_add_mod]
    exact BitVec.eq_of_toNat_eq (by simp [tailNat])
  unfold encodeSig
  dsimp only
  rw [hchainLo, hmerkleLo, hcMid, hmMid, hallMid, hmidLo, hremMid]
  have hs0 : (decodeSig raw).salt = salt := by rw [hdec]; rfl
  rw [hs0, htopRe, hcmRe, hqPack, htailRe]
  dsimp only [tail1024, midLo, merkleLo, chainLo]
  rw [append_extract_cat 20824 952 1024 raw,
      append_extract_cat 16200 4624 (1024 + 952) raw,
      append_extract_cat 0 16200 (1024 + 952 + 4624) raw]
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

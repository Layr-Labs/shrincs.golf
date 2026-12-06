import ShrincsGolfCandidate.F5_2871.Spec
import ShrincsGolfCandidate.F5_2871.JointCode

/-!
# F5_2871 Exact 2,843-Byte Canonical Wire Codec (`WireCodec` instance, mixed-radix labels, joint counter code)

Derived from the S 2844 file of the same name (rival ecd2db1d). Changes for S 2843 (`DESIGN.md` sections 2, 3, 5):
- The four label-carried slots `4, 14, 24, 33` send `lo96 = v122 >>> 26` (no middle bits). The low 26-bit field
  of a cleared node is `q_l * T_l` (`T = [52640, 48960, 52751, 43224]`); the digit `q_l < M_l`
  (`M = [1275, 1371, 1273, 1553]`) travels in the tail. `mkLabelNodeM` rebuilds the cleared node.
- The Merkle middle is `370` bits (no carried middles), all middle bits `778`, `768` of them in region 2.
- The counters are `c_l = k_l * 2^18 + r_l`; the four `r_l` sit in `top`, and `k` is sent as one joint index
  `j < 15290` (`JointCode`).

Bit-exact canonical 2,843-byte wire layout:
- Region 0 (`chainLo`, bits `0..16319`): `136 × 120b` low bits of `NodeC`.
- Region 1 (`merkleLo`, bits `16320..20831`, `4,512` bits): `36 × 112b` uncarried `NodeM`, the four `96b`
  label-carried `lo96` at `448, 1552, 2656, 3648`, and the gate-carried slot 40 (`v122 >>> 16`) at `4416`.
- Region 2 (`midLo`, bits `20832..21599`, `768` bits): low `768` bits of `allMid = mMid (370b) ++ cMid (408b)`.
- Region 3 (`tail`, bits `21600..22743`, `1,144` bits):
  `pack5Nat 177 quints + 35^177 * (r01 + D01 * (r23 + D23 * (j + 15290 * top)))`, with
  `r01 = q0 + 1275 q1 < D01 = 1275*1371`, `r23 = q2 + 1273 q3 < D23 = 1273*1553`, and
  `top : BitVec 179 = r3 ++ r2 ++ r1 ++ r0 (18b each) ++ salt (97b) ++ remMid (10b)` (low first: `remMid` at `0`,
  `salt` at `10`, `r0..r3` at `107, 125, 143, 161`). A tail `≥ TAIL_LIMIT` decodes with `validTail = false`.

Merkle middle offsets (`mMid`, 370 bits): slots `0..3` at `0`, `5..13` at `40`, `15..23` at `130`, `25..32` at `220`,
`34..39` at `300`, slot 40 at `360` (10b).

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

theorem nodeM122_mkCarriedNodeM (P : Nat) (_hP : P ≤ 26) (lo96 : BitVec 96)
    (mid : BitVec (26 - P)) (q : Fin 35) :
    nodeM122 (mkCarriedNodeM P lo96 mid q) = BitVec.ofNat 122 ((mid ++ lo96).toNat * 2 ^ P) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [nodeM122, mkCarriedNodeM, BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · simp only [h64, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and, Nat.zero_add]
  · simp only [h64, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 64 < 58 by omega,
      decide_true, Bool.true_and, show 64 + (i - 64) = i by omega]

theorem carriedLo96_mkCarriedNodeM (P : Nat) (hP : P ≤ 26) (lo96 : BitVec 96)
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

theorem carriedMid_mkCarriedNodeM (P : Nat) (hP : P ≤ 26) (lo96 : BitVec 96)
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

theorem mkCarriedNodeM_parts_P (P : Nat) (hP : P ≤ 26) (n : NodeM) (hcl : n.1.toNat % 2 ^ P = 0) :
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

/-! ### S 2843 label-carried nodes (`v122 = lo96 * 2^26 + q * T + t`, the label `t` cleared) -/

/-- Label digit `q = F / T` of a carried node (`F = n.1 mod 2^26`). -/
def labelDigit (l : Fin 4) (n : NodeM) : Nat := (n.1.toNat % 2 ^ 26) / htT l

/-- Cleared carried node from `lo96 = v122 >>> 26`, the label digit `qd` and the quint:
`v122 = lo96 * 2^26 + qd * T`. -/
def mkLabelNodeM (l : Fin 4) (lo96 : BitVec 96) (qd : Nat) (q : Fin 35) : NodeM :=
  carrySplice l (mkCarriedNodeM 26 lo96 0#0 q) (qd * htT l)

theorem mkLabelNodeM_quint (l : Fin 4) (lo96 : BitVec 96) (qd : Nat) (q : Fin 35) :
    (mkLabelNodeM l lo96 qd q).2.2 = q := rfl

private theorem mkCarried26_low (lo96 : BitVec 96) (q : Fin 35) :
    (mkCarriedNodeM 26 lo96 0#0 q).1.toNat % 2 ^ 26 = 0 := by
  have hlt : ((0#0 : BitVec (26 - 26)) ++ lo96).toNat * 2 ^ 26 < 2 ^ 122 := by
    have hm : ((0#0 : BitVec (26 - 26)) ++ lo96).toNat < 2 ^ 96 := ((0#0 : BitVec (26 - 26)) ++ lo96).isLt
    calc ((0#0 : BitVec (26 - 26)) ++ lo96).toNat * 2 ^ 26 < 2 ^ 96 * 2 ^ 26 :=
          Nat.mul_lt_mul_of_pos_right hm (by positivity)
      _ = 2 ^ 122 := by rw [← pow_add]
  show ((BitVec.ofNat 122 (((0#0 : BitVec (26 - 26)) ++ lo96).toNat * 2 ^ 26)).extractLsb' 0 64).toNat % 2 ^ 26 = 0
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hdvd : 2 ^ 26 ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by decide)
  rw [Nat.mod_mod_of_dvd _ hdvd]
  exact Nat.mul_mod_left _ _

private theorem labelDigit_fit (l : Fin 4) (lo96 : BitVec 96) (qd : Nat) (q : Fin 35) (hqd : qd < labelRadix l) :
    spliceOK l (mkCarriedNodeM 26 lo96 0#0 q) (qd * htT l) = true := by
  have hM := (labelRadix_mul l).2
  have hle : qd * htT l ≤ (labelRadix l - 1) * htT l := Nat.mul_le_mul_right _ (by omega)
  unfold spliceOK
  rw [mkCarried26_low]
  exact decide_eq_true (by omega)

theorem mkLabelNodeM_field (l : Fin 4) (lo96 : BitVec 96) (qd : Nat) (q : Fin 35) (hqd : qd < labelRadix l) :
    (mkLabelNodeM l lo96 qd q).1.toNat % 2 ^ 26 = qd * htT l := by
  have hM := (labelRadix_mul l).2
  have hle : qd * htT l ≤ (labelRadix l - 1) * htT l := Nat.mul_le_mul_right _ (by omega)
  unfold mkLabelNodeM
  rw [carrySplice_toNat l _ _ (labelDigit_fit l lo96 qd q hqd), Nat.add_mod, mkCarried26_low, Nat.zero_add,
    Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

theorem carryTarget_mkLabelNodeM (l : Fin 4) (lo96 : BitVec 96) (qd : Nat) (q : Fin 35)
    (hqd : qd < labelRadix l) : carryTarget l (mkLabelNodeM l lo96 qd q) = 0 := by
  unfold carryTarget
  rw [mkLabelNodeM_field l lo96 qd q hqd]
  exact Nat.mul_mod_left _ _

theorem labelDigit_mkLabelNodeM (l : Fin 4) (lo96 : BitVec 96) (qd : Nat) (q : Fin 35)
    (hqd : qd < labelRadix l) : labelDigit l (mkLabelNodeM l lo96 qd q) = qd := by
  unfold labelDigit
  rw [mkLabelNodeM_field l lo96 qd q hqd]
  exact Nat.mul_div_cancel _ (htT_pos l)

theorem labelDigit_lt (l : Fin 4) (n : NodeM) : labelDigit l n < labelRadix l := by
  have hM := (labelRadix_mul l).1
  have hF := Nat.mod_lt n.1.toNat (show 0 < 2 ^ 26 by decide)
  unfold labelDigit
  rw [Nat.div_lt_iff_lt_mul (htT_pos l)]
  omega

theorem nodeM122_toNat (n : NodeM) : (nodeM122 n).toNat = n.2.1.toNat * 2 ^ 64 + n.1.toNat := by
  unfold nodeM122
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt n.1.isLt, Nat.shiftLeft_eq]

private theorem nodeM122_mod26 (n : NodeM) : (nodeM122 n).toNat % 2 ^ 26 = n.1.toNat % 2 ^ 26 := by
  rw [nodeM122_toNat]
  have h : (2 : Nat) ^ 64 = 2 ^ 26 * 2 ^ 38 := by rw [← pow_add]
  rw [h, Nat.add_mod, show n.2.1.toNat * (2 ^ 26 * 2 ^ 38) = 2 ^ 26 * (n.2.1.toNat * 2 ^ 38) by ring,
    Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]

private theorem carriedLo96_26_toNat (n : NodeM) :
    (carriedLo96 26 n).toNat = (nodeM122 n).toNat / 2 ^ 26 := by
  unfold carriedLo96
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  apply Nat.mod_eq_of_lt
  apply Nat.div_lt_of_lt_mul
  rw [← pow_add]
  exact (nodeM122 n).isLt

private theorem nodeM122_carrySplice (l : Fin 4) (n : NodeM) (t : Nat) (hfit : spliceOK l n t = true) :
    (nodeM122 (carrySplice l n t)).toNat = (nodeM122 n).toNat + t := by
  rw [nodeM122_toNat, nodeM122_toNat, carrySplice_toNat l n t hfit]
  unfold carrySplice
  dsimp only
  omega

private theorem nodeM_ext_122 (a b : NodeM) (h : (nodeM122 a).toNat = (nodeM122 b).toNat)
    (hq : a.2.2 = b.2.2) : a = b := by
  rw [nodeM122_toNat, nodeM122_toNat] at h
  have ha := a.1.isLt
  have hb := b.1.isLt
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  rw [h64] at h ha hb
  have e1 : a.1.toNat = b.1.toNat := by omega
  have e2 : a.2.1.toNat = b.2.1.toNat := by omega
  rcases a with ⟨a1, a2, a3⟩
  rcases b with ⟨b1, b2, b3⟩
  simp only at e1 e2 hq
  rw [BitVec.eq_of_toNat_eq e1, BitVec.eq_of_toNat_eq e2, hq]

/-- The splice changes only the low 26 bits: `lo96` is unchanged. -/
theorem carriedLo96_carrySplice (l : Fin 4) (n : NodeM) (t : Nat) (hfit : spliceOK l n t = true) :
    carriedLo96 26 (carrySplice l n t) = carriedLo96 26 n := by
  apply BitVec.eq_of_toNat_eq
  rw [carriedLo96_26_toNat, carriedLo96_26_toNat, nodeM122_carrySplice l n t hfit]
  have hf := of_decide_eq_true (show decide (n.1.toNat % 2 ^ 26 + t < 2 ^ 26) = true from hfit)
  rw [← nodeM122_mod26] at hf
  have h26 : (2 : Nat) ^ 26 = 67108864 := by norm_num
  rw [h26] at hf ⊢
  omega

theorem carriedLo96_mkLabelNodeM (l : Fin 4) (lo96 : BitVec 96) (qd : Nat) (q : Fin 35)
    (hqd : qd < labelRadix l) : carriedLo96 26 (mkLabelNodeM l lo96 qd q) = lo96 := by
  unfold mkLabelNodeM
  rw [carriedLo96_carrySplice l _ _ (labelDigit_fit l lo96 qd q hqd)]
  exact carriedLo96_mkCarriedNodeM 26 (le_refl _) lo96 0#0 q

theorem mkLabelNodeM_parts (l : Fin 4) (n : NodeM) (hcl : carryTarget l n = 0) :
    mkLabelNodeM l (carriedLo96 26 n) (labelDigit l n) n.2.2 = n := by
  have hF : labelDigit l n * htT l = n.1.toNat % 2 ^ 26 := by
    unfold labelDigit
    unfold carryTarget at hcl
    exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hcl)
  have hFlt : n.1.toNat % 2 ^ 26 < 2 ^ 26 := Nat.mod_lt _ (by positivity)
  have hm0 := mkCarried26_low (carriedLo96 26 n) n.2.2
  have hfit : spliceOK l (mkCarriedNodeM 26 (carriedLo96 26 n) 0#0 n.2.2) (labelDigit l n * htT l) = true := by
    unfold spliceOK
    rw [hm0, hF, Nat.zero_add]
    exact decide_eq_true hFlt
  have happ : ((0#0 : BitVec (26 - 26)) ++ carriedLo96 26 n).toNat = (carriedLo96 26 n).toNat := by
    rw [BitVec.toNat_append]
    simp
  have hm : (nodeM122 (mkCarriedNodeM 26 (carriedLo96 26 n) 0#0 n.2.2)).toNat =
      (nodeM122 n).toNat / 2 ^ 26 * 2 ^ 26 := by
    rw [nodeM122_mkCarriedNodeM 26 (le_refl _), BitVec.toNat_ofNat, happ, carriedLo96_26_toNat]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_mul_le_self _ _) (nodeM122 n).isLt)
  apply nodeM_ext_122
  · unfold mkLabelNodeM
    rw [nodeM122_carrySplice l _ _ hfit, hm, hF, ← nodeM122_mod26]
    exact Nat.div_add_mod' _ _
  · exact mkLabelNodeM_quint l _ _ _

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
    (salt : Salt) (c0 : BitVec 23) (c1 : BitVec 23) (c2 : BitVec 23) (c3 : BitVec 22)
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
    (salt : Salt) (c0 : BitVec 23) (c1 : BitVec 23) (c2 : BitVec 23) (c3 : BitVec 22) (v : Bool)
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

/-! ### Exact 2,843-Byte Wire Encoder & Decoder (S 2843) -/

/-- Mixed radix of the label digits `q0, q1` and `q2, q3` in the tail. -/
abbrev LABEL_D01 : Nat := 1275 * 1371
abbrev LABEL_D23 : Nat := 1273 * 1553

def encodeMerkleLo (getM : Fin N_MERKLE → NodeM) : BitVec 4512 :=
  let mU  : BitVec 448  := packChunks 112 4 (fun k => merkleLo112 (getM ⟨k.val, by unfold N_MERKLE; omega⟩))
  let m0c : BitVec 96   := carriedLo96 26 (getM ⟨4, by decide⟩)
  let m0u : BitVec 1008 := packChunks 112 9 (fun k => merkleLo112 (getM ⟨5 + k.val, by unfold N_MERKLE; omega⟩))
  let m1c : BitVec 96   := carriedLo96 26 (getM ⟨14, by decide⟩)
  let m1u : BitVec 1008 := packChunks 112 9 (fun k => merkleLo112 (getM ⟨15 + k.val, by unfold N_MERKLE; omega⟩))
  let m2c : BitVec 96   := carriedLo96 26 (getM ⟨24, by decide⟩)
  let m2u : BitVec 896  := packChunks 112 8 (fun k => merkleLo112 (getM ⟨25 + k.val, by unfold N_MERKLE; omega⟩))
  let m3c : BitVec 96   := carriedLo96 26 (getM ⟨33, by decide⟩)
  let m3u : BitVec 672  := packChunks 112 6 (fun k => merkleLo112 (getM ⟨34 + k.val, by unfold N_MERKLE; omega⟩))
  let m4c : BitVec 96   := carriedLo96 GC_BITS (getM ⟨40, by decide⟩)
  ((((((((m4c ++ m3u) ++ m3c) ++ m2u) ++ m2c) ++ m1u) ++ m1c) ++ m0u) ++ m0c) ++ mU

/-- Merkle middle bits (370): the four label-carried slots send no middle bits. -/
def encodeMerkleMid (getM : Fin N_MERKLE → NodeM) : BitVec 370 :=
  let mmU  : BitVec 40 := packChunks 10 4 (fun k => merkleMid10 (getM ⟨k.val, by unfold N_MERKLE; omega⟩))
  let mm0u : BitVec 90 := packChunks 10 9 (fun k => merkleMid10 (getM ⟨5 + k.val, by unfold N_MERKLE; omega⟩))
  let mm1u : BitVec 90 := packChunks 10 9 (fun k => merkleMid10 (getM ⟨15 + k.val, by unfold N_MERKLE; omega⟩))
  let mm2u : BitVec 80 := packChunks 10 8 (fun k => merkleMid10 (getM ⟨25 + k.val, by unfold N_MERKLE; omega⟩))
  let mm3u : BitVec 60 := packChunks 10 6 (fun k => merkleMid10 (getM ⟨34 + k.val, by unfold N_MERKLE; omega⟩))
  let mm4c : BitVec 10 := carriedMid GC_BITS (getM ⟨40, by decide⟩)
  ((((mm4c ++ mm3u) ++ mm2u) ++ mm1u) ++ mm0u) ++ mmU

def decodeMerkleNode (merkleLo : BitVec 4512) (mMid : BitVec 370) (qd : Fin 4 → Nat)
    (q : Fin N_MERKLE → Fin 35) (j : Fin N_MERKLE) : NodeM :=
  if _h0 : j.val < 4 then
    mkNodeM ((merkleLo.extractLsb' 0 448).extractLsb' (112 * j.val) 112)
            ((mMid.extractLsb' 0 40).extractLsb' (10 * j.val) 10) (q j)
  else if _h1 : j.val = 4 then
    mkLabelNodeM ⟨0, by decide⟩ (merkleLo.extractLsb' 448 96) (qd ⟨0, by decide⟩) (q j)
  else if _h2 : j.val < 14 then
    mkNodeM ((merkleLo.extractLsb' 544 1008).extractLsb' (112 * (j.val - 5)) 112)
            ((mMid.extractLsb' 40 90).extractLsb' (10 * (j.val - 5)) 10) (q j)
  else if _h3 : j.val = 14 then
    mkLabelNodeM ⟨1, by decide⟩ (merkleLo.extractLsb' 1552 96) (qd ⟨1, by decide⟩) (q j)
  else if _h4 : j.val < 24 then
    mkNodeM ((merkleLo.extractLsb' 1648 1008).extractLsb' (112 * (j.val - 15)) 112)
            ((mMid.extractLsb' 130 90).extractLsb' (10 * (j.val - 15)) 10) (q j)
  else if _h5 : j.val = 24 then
    mkLabelNodeM ⟨2, by decide⟩ (merkleLo.extractLsb' 2656 96) (qd ⟨2, by decide⟩) (q j)
  else if _h6 : j.val < 33 then
    mkNodeM ((merkleLo.extractLsb' 2752 896).extractLsb' (112 * (j.val - 25)) 112)
            ((mMid.extractLsb' 220 80).extractLsb' (10 * (j.val - 25)) 10) (q j)
  else if _h7 : j.val = 33 then
    mkLabelNodeM ⟨3, by decide⟩ (merkleLo.extractLsb' 3648 96) (qd ⟨3, by decide⟩) (q j)
  else if _h8 : j.val < 40 then
    mkNodeM ((merkleLo.extractLsb' 3744 672).extractLsb' (112 * (j.val - 34)) 112)
            ((mMid.extractLsb' 300 60).extractLsb' (10 * (j.val - 34)) 10) (q j)
  else
    mkCarriedNodeM GC_BITS (merkleLo.extractLsb' 4416 96) (mMid.extractLsb' 360 10) (q j)

/-- The tail's middle number (above the 177 quints): `r01 + D01 * (r23 + D23 * (j + NA * top))`. -/
def tailMidNat (r01 r23 j top : Nat) : Nat :=
  r01 + LABEL_D01 * (r23 + LABEL_D23 * (j + JOINT_NA * top))

def encodeSig (s : Sig) : Bytes SIG_BYTES :=
  let chainLo : BitVec 16320 := packChunks 120 N_CHAIN (fun i => chainLo120 (sigChainNode s i))
  let merkleLo : BitVec 4512 := encodeMerkleLo (sigMerkleNode s)
  let allMid : BitVec 778 :=
    encodeMerkleMid (sigMerkleNode s) ++ packChunks 3 N_CHAIN (fun i => chainMid3 (sigChainNode s i))
  let midLo : BitVec 768 := allMid.extractLsb' 0 768
  let remMid : BitVec 10 := allMid.extractLsb' 768 10
  let c0 : Nat := (s.ht ⟨0, by decide⟩).ctr.toNat
  let c1 : Nat := (s.ht ⟨1, by decide⟩).ctr.toNat
  let c2 : Nat := (s.ht ⟨2, by decide⟩).ctr.toNat
  let c3 : Nat := (s.ht ⟨3, by decide⟩).ctr.toNat
  let topBits : BitVec TOP_BITS :=
    ((((BitVec.ofNat 18 c3 ++ BitVec.ofNat 18 c2) ++ BitVec.ofNat 18 c1) ++ BitVec.ofNat 18 c0) ++ s.salt) ++ remMid
  let j : Nat := JointCode.jointRank (JointCode.jointK c0 c1 c2 c3)
  let r01 : Nat := labelDigit ⟨0, by decide⟩ (sigMerkleNode s ⟨4, by decide⟩) +
    1275 * labelDigit ⟨1, by decide⟩ (sigMerkleNode s ⟨14, by decide⟩)
  let r23 : Nat := labelDigit ⟨2, by decide⟩ (sigMerkleNode s ⟨24, by decide⟩) +
    1273 * labelDigit ⟨3, by decide⟩ (sigMerkleNode s ⟨33, by decide⟩)
  let tail : BitVec 1144 := BitVec.ofNat 1144
    (pack5Nat N_QUINTS (sigQuint s) + 35 ^ N_QUINTS * tailMidNat r01 r23 j topBits.toNat)
  ((tail ++ midLo) ++ merkleLo) ++ chainLo

/-- Label digits from the tail's two mixed-radix remainders. -/
def tailLabelDigits (r01 r23 : Nat) : Fin 4 → Nat
  | ⟨0, _⟩ => r01 % 1275
  | ⟨1, _⟩ => r01 / 1275
  | ⟨2, _⟩ => r23 % 1273
  | _ => r23 / 1273

private def decodeSigParts (chainLo : BitVec 16320) (merkleLo : BitVec 4512)
    (midLo : BitVec 768) (tail : BitVec 1144) : Sig :=
  let tailNat : Nat := tail.toNat
  let valid : Bool := decide (tailNat < TAIL_LIMIT)
  let qNat : Nat := tailNat % 35 ^ N_QUINTS
  let midNat : Nat := tailNat / 35 ^ N_QUINTS
  let r01 : Nat := midNat % LABEL_D01
  let r23 : Nat := midNat / LABEL_D01 % LABEL_D23
  let jNat : Nat := midNat / LABEL_D01 / LABEL_D23 % JOINT_NA
  let topNat : Nat := midNat / LABEL_D01 / LABEL_D23 / JOINT_NA
  let topBits : BitVec TOP_BITS := BitVec.ofNat TOP_BITS topNat
  let remMid : BitVec 10 := topBits.extractLsb' 0 10
  let salt : Salt := topBits.extractLsb' 10 97
  let k := JointCode.jointUnrank jNat
  let ctr0 : BitVec 23 := BitVec.ofNat 23 (k.1 * 2 ^ 18 + (topBits.extractLsb' 107 18).toNat)
  let ctr1 : BitVec 23 := BitVec.ofNat 23 (k.2.1 * 2 ^ 18 + (topBits.extractLsb' 125 18).toNat)
  let ctr2 : BitVec 23 := BitVec.ofNat 23 (k.2.2.1 * 2 ^ 18 + (topBits.extractLsb' 143 18).toNat)
  let ctr3 : BitVec 22 := BitVec.ofNat 22 (k.2.2.2 * 2 ^ 18 + (topBits.extractLsb' 161 18).toNat)
  let allMid : BitVec 778 := remMid ++ midLo
  let cMid : BitVec 408 := allMid.extractLsb' 0 408
  let mMid : BitVec 370 := allMid.extractLsb' 408 370
  let getC (i : Fin N_CHAIN) : NodeC :=
    mkNodeC (chainLo.extractLsb' (120 * i.val) 120)
            (cMid.extractLsb' (3 * i.val) 3)
            ⟨(qNat / 35 ^ i.val) % 35, Nat.mod_lt _ (by decide)⟩
  let getM : Fin N_MERKLE → NodeM :=
    decodeMerkleNode merkleLo mMid (tailLabelDigits r01 r23)
      (fun j => ⟨(qNat / 35 ^ (N_CHAIN + j.val)) % 35, Nat.mod_lt _ (by decide)⟩)
  sigFromNodes getC getM salt ctr0 ctr1 ctr2 ctr3 valid

def decodeSig (raw : Bytes SIG_BYTES) : Sig :=
  decodeSigParts (raw.extractLsb' 0 16320) (raw.extractLsb' 16320 4512)
    (raw.extractLsb' 20832 768) (raw.extractLsb' 21600 1144)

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

/-! ### Merkle Round Trips -/

private def labelSlot : Fin 4 → Fin N_MERKLE
  | ⟨0, _⟩ => ⟨4, by decide⟩
  | ⟨1, _⟩ => ⟨14, by decide⟩
  | ⟨2, _⟩ => ⟨24, by decide⟩
  | ⟨3, _⟩ => ⟨33, by decide⟩

private theorem decodeMerkleNode_encode (getM : Fin N_MERKLE → NodeM)
    (hc0 : carryTarget ⟨0, by decide⟩ (getM ⟨4, by decide⟩) = 0)
    (hc1 : carryTarget ⟨1, by decide⟩ (getM ⟨14, by decide⟩) = 0)
    (hc2 : carryTarget ⟨2, by decide⟩ (getM ⟨24, by decide⟩) = 0)
    (hc3 : carryTarget ⟨3, by decide⟩ (getM ⟨33, by decide⟩) = 0)
    (hc4 : gcTarget (getM ⟨40, by decide⟩) = 0)
    (j : Fin N_MERKLE) :
    decodeMerkleNode (encodeMerkleLo getM) (encodeMerkleMid getM) (fun l => labelDigit l (getM (labelSlot l)))
      (fun k => (getM k).2.2) j = getM j := by
  unfold decodeMerkleNode encodeMerkleLo encodeMerkleMid
  dsimp only
  by_cases h0 : j.val < 4
  · rw [dif_pos h0]
    rw [extract_append_lo]
    rw [extract_append_lo]
    rw [extractChunk_packChunks (w := 112) (k := 4) _ ⟨j.val, h0⟩,
        extractChunk_packChunks (w := 10) (k := 4) _ ⟨j.val, h0⟩, mkNodeM_parts]
  · rw [dif_neg h0]
    by_cases h1 : j.val = 4
    · rw [dif_pos h1]
      rw [extract_append_shift _ _ (by decide), extract_append_lo]
      have hj : j = ⟨4, by decide⟩ := Fin.ext h1
      subst hj; exact mkLabelNodeM_parts ⟨0, by decide⟩ _ hc0
    · rw [dif_neg h1]
      by_cases h2 : j.val < 14
      · rw [dif_pos h2]
        rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
        rw [extract_append_shift _ _ (by decide), extract_append_lo]
        have hlt : j.val - 5 < 9 := by omega
        rw [extractChunk_packChunks (w := 112) (k := 9) _ ⟨j.val - 5, hlt⟩,
            extractChunk_packChunks (w := 10) (k := 9) _ ⟨j.val - 5, hlt⟩]
        have hj : (⟨5 + (j.val - 5), by omega⟩ : Fin N_MERKLE) = j := Fin.ext (by dsimp; omega)
        rw [hj, mkNodeM_parts]
      · rw [dif_neg h2]
        by_cases h3 : j.val = 14
        · rw [dif_pos h3]
          rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
          have hj : j = ⟨14, by decide⟩ := Fin.ext h3
          subst hj; exact mkLabelNodeM_parts ⟨1, by decide⟩ _ hc1
        · rw [dif_neg h3]
          by_cases h4 : j.val < 24
          · rw [dif_pos h4]
            rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
            rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
            have hlt : j.val - 15 < 9 := by omega
            rw [extractChunk_packChunks (w := 112) (k := 9) _ ⟨j.val - 15, hlt⟩,
                extractChunk_packChunks (w := 10) (k := 9) _ ⟨j.val - 15, hlt⟩]
            have hj : (⟨15 + (j.val - 15), by omega⟩ : Fin N_MERKLE) = j := Fin.ext (by dsimp; omega)
            rw [hj, mkNodeM_parts]
          · rw [dif_neg h4]
            by_cases h5 : j.val = 24
            · rw [dif_pos h5]
              rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
              have hj : j = ⟨24, by decide⟩ := Fin.ext h5
              subst hj; exact mkLabelNodeM_parts ⟨2, by decide⟩ _ hc2
            · rw [dif_neg h5]
              by_cases h6 : j.val < 33
              · rw [dif_pos h6]
                rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
                rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
                have hlt : j.val - 25 < 8 := by omega
                rw [extractChunk_packChunks (w := 112) (k := 8) _ ⟨j.val - 25, hlt⟩,
                    extractChunk_packChunks (w := 10) (k := 8) _ ⟨j.val - 25, hlt⟩]
                have hj : (⟨25 + (j.val - 25), by omega⟩ : Fin N_MERKLE) = j := Fin.ext (by dsimp; omega)
                rw [hj, mkNodeM_parts]
              · rw [dif_neg h6]
                by_cases h7 : j.val = 33
                · rw [dif_pos h7]
                  rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
                  have hj : j = ⟨33, by decide⟩ := Fin.ext h7
                  subst hj; exact mkLabelNodeM_parts ⟨3, by decide⟩ _ hc3
                · rw [dif_neg h7]
                  by_cases h8 : j.val < 40
                  · rw [dif_pos h8]
                    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
                    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
                    have hlt : j.val - 34 < 6 := by omega
                    rw [extractChunk_packChunks (w := 112) (k := 6) _ ⟨j.val - 34, hlt⟩,
                        extractChunk_packChunks (w := 10) (k := 6) _ ⟨j.val - 34, hlt⟩]
                    have hj : (⟨34 + (j.val - 34), by omega⟩ : Fin N_MERKLE) = j := Fin.ext (by dsimp; omega)
                    rw [hj, mkNodeM_parts]
                  · rw [dif_neg h8]
                    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_hi]
                    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_hi]
                    have hj : j = ⟨40, by decide⟩ :=
                      Fin.ext (by show j.val = 40; have := j.isLt; unfold N_MERKLE at this; omega)
                    subst hj; exact mkCarriedNodeM_parts_gc _ hc4

private theorem encodeMerkleLo_decode (merkleLo : BitVec 4512) (mMid : BitVec 370) (qd : Fin 4 → Nat)
    (q : Fin N_MERKLE → Fin 35)
    (hqd : ∀ l, qd l < labelRadix l) :
    encodeMerkleLo (decodeMerkleNode merkleLo mMid qd q) = merkleLo := by
  unfold encodeMerkleLo
  have hU : packChunks 112 4 (fun k => merkleLo112 (decodeMerkleNode merkleLo mMid qd q ⟨k.val, by unfold N_MERKLE; omega⟩)) =
      merkleLo.extractLsb' 0 448 := by
    have hf : (fun k : Fin 4 => merkleLo112 (decodeMerkleNode merkleLo mMid qd q ⟨k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 4 => (merkleLo.extractLsb' 0 448).extractLsb' (112 * k.val) 112) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, k.isLt, ↓reduceDIte, merkleLo112_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h0u : packChunks 112 9 (fun k => merkleLo112 (decodeMerkleNode merkleLo mMid qd q ⟨5 + k.val, by unfold N_MERKLE; omega⟩)) =
      merkleLo.extractLsb' 544 1008 := by
    have hf : (fun k : Fin 9 => merkleLo112 (decodeMerkleNode merkleLo mMid qd q ⟨5 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 9 => (merkleLo.extractLsb' 544 1008).extractLsb' (112 * k.val) 112) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (5 + k.val < 4) by omega, show 5 + k.val ≠ 4 by omega, show 5 + k.val < 14 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleLo112_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h1u : packChunks 112 9 (fun k => merkleLo112 (decodeMerkleNode merkleLo mMid qd q ⟨15 + k.val, by unfold N_MERKLE; omega⟩)) =
      merkleLo.extractLsb' 1648 1008 := by
    have hf : (fun k : Fin 9 => merkleLo112 (decodeMerkleNode merkleLo mMid qd q ⟨15 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 9 => (merkleLo.extractLsb' 1648 1008).extractLsb' (112 * k.val) 112) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (15 + k.val < 4) by omega, show 15 + k.val ≠ 4 by omega, show ¬ (15 + k.val < 14) by omega, show 15 + k.val ≠ 14 by omega, show 15 + k.val < 24 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleLo112_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h2u : packChunks 112 8 (fun k => merkleLo112 (decodeMerkleNode merkleLo mMid qd q ⟨25 + k.val, by unfold N_MERKLE; omega⟩)) =
      merkleLo.extractLsb' 2752 896 := by
    have hf : (fun k : Fin 8 => merkleLo112 (decodeMerkleNode merkleLo mMid qd q ⟨25 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 8 => (merkleLo.extractLsb' 2752 896).extractLsb' (112 * k.val) 112) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (25 + k.val < 4) by omega, show 25 + k.val ≠ 4 by omega, show ¬ (25 + k.val < 14) by omega, show 25 + k.val ≠ 14 by omega, show ¬ (25 + k.val < 24) by omega, show 25 + k.val ≠ 24 by omega, show 25 + k.val < 33 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleLo112_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h3u : packChunks 112 6 (fun k => merkleLo112 (decodeMerkleNode merkleLo mMid qd q ⟨34 + k.val, by unfold N_MERKLE; omega⟩)) =
      merkleLo.extractLsb' 3744 672 := by
    have hf : (fun k : Fin 6 => merkleLo112 (decodeMerkleNode merkleLo mMid qd q ⟨34 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 6 => (merkleLo.extractLsb' 3744 672).extractLsb' (112 * k.val) 112) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (34 + k.val < 4) by omega, show 34 + k.val ≠ 4 by omega, show ¬ (34 + k.val < 14) by omega, show 34 + k.val ≠ 14 by omega, show ¬ (34 + k.val < 24) by omega, show 34 + k.val ≠ 24 by omega, show ¬ (34 + k.val < 33) by omega, show 34 + k.val ≠ 33 by omega, show 34 + k.val < 40 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleLo112_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h0c : carriedLo96 26 (decodeMerkleNode merkleLo mMid qd q ⟨4, by decide⟩) =
      merkleLo.extractLsb' 448 96 := by
    simp only [decodeMerkleNode, show ¬ (4 < 4) by decide, ↓reduceDIte]
    exact carriedLo96_mkLabelNodeM ⟨0, by decide⟩ _ _ _ (hqd _)
  have h1c : carriedLo96 26 (decodeMerkleNode merkleLo mMid qd q ⟨14, by decide⟩) =
      merkleLo.extractLsb' 1552 96 := by
    simp only [decodeMerkleNode, show ¬ (14 < 4) by decide, show (14 : Nat) ≠ 4 by decide, show ¬ (14 < 14) by decide, ↓reduceDIte]
    exact carriedLo96_mkLabelNodeM ⟨1, by decide⟩ _ _ _ (hqd _)
  have h2c : carriedLo96 26 (decodeMerkleNode merkleLo mMid qd q ⟨24, by decide⟩) =
      merkleLo.extractLsb' 2656 96 := by
    simp only [decodeMerkleNode, show ¬ (24 < 4) by decide, show (24 : Nat) ≠ 4 by decide, show ¬ (24 < 14) by decide, show (24 : Nat) ≠ 14 by decide, show ¬ (24 < 24) by decide, ↓reduceDIte]
    exact carriedLo96_mkLabelNodeM ⟨2, by decide⟩ _ _ _ (hqd _)
  have h3c : carriedLo96 26 (decodeMerkleNode merkleLo mMid qd q ⟨33, by decide⟩) =
      merkleLo.extractLsb' 3648 96 := by
    simp only [decodeMerkleNode, show ¬ (33 < 4) by decide, show (33 : Nat) ≠ 4 by decide, show ¬ (33 < 14) by decide, show (33 : Nat) ≠ 14 by decide, show ¬ (33 < 24) by decide, show (33 : Nat) ≠ 24 by decide, show ¬ (33 < 33) by decide, ↓reduceDIte]
    exact carriedLo96_mkLabelNodeM ⟨3, by decide⟩ _ _ _ (hqd _)
  have h4c : carriedLo96 GC_BITS (decodeMerkleNode merkleLo mMid qd q ⟨40, by decide⟩) =
      merkleLo.extractLsb' 4416 96 := by
    simp only [decodeMerkleNode, show ¬ (40 < 4) by decide, show (40 : Nat) ≠ 4 by decide, show ¬ (40 < 14) by decide, show (40 : Nat) ≠ 14 by decide, show ¬ (40 < 24) by decide, show (40 : Nat) ≠ 24 by decide, show ¬ (40 < 33) by decide, show (40 : Nat) ≠ 33 by decide, show ¬ (40 < 40) by decide, ↓reduceDIte]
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

private theorem encodeMerkleMid_decode (merkleLo : BitVec 4512) (mMid : BitVec 370) (qd : Fin 4 → Nat)
    (q : Fin N_MERKLE → Fin 35) :
    encodeMerkleMid (decodeMerkleNode merkleLo mMid qd q) = mMid := by
  unfold encodeMerkleMid
  have hU : packChunks 10 4 (fun k => merkleMid10 (decodeMerkleNode merkleLo mMid qd q ⟨k.val, by unfold N_MERKLE; omega⟩)) =
      mMid.extractLsb' 0 40 := by
    have hf : (fun k : Fin 4 => merkleMid10 (decodeMerkleNode merkleLo mMid qd q ⟨k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 4 => (mMid.extractLsb' 0 40).extractLsb' (10 * k.val) 10) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, k.isLt, ↓reduceDIte, merkleMid10_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h0u : packChunks 10 9 (fun k => merkleMid10 (decodeMerkleNode merkleLo mMid qd q ⟨5 + k.val, by unfold N_MERKLE; omega⟩)) =
      mMid.extractLsb' 40 90 := by
    have hf : (fun k : Fin 9 => merkleMid10 (decodeMerkleNode merkleLo mMid qd q ⟨5 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 9 => (mMid.extractLsb' 40 90).extractLsb' (10 * k.val) 10) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (5 + k.val < 4) by omega, show 5 + k.val ≠ 4 by omega, show 5 + k.val < 14 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleMid10_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h1u : packChunks 10 9 (fun k => merkleMid10 (decodeMerkleNode merkleLo mMid qd q ⟨15 + k.val, by unfold N_MERKLE; omega⟩)) =
      mMid.extractLsb' 130 90 := by
    have hf : (fun k : Fin 9 => merkleMid10 (decodeMerkleNode merkleLo mMid qd q ⟨15 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 9 => (mMid.extractLsb' 130 90).extractLsb' (10 * k.val) 10) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (15 + k.val < 4) by omega, show 15 + k.val ≠ 4 by omega, show ¬ (15 + k.val < 14) by omega, show 15 + k.val ≠ 14 by omega, show 15 + k.val < 24 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleMid10_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h2u : packChunks 10 8 (fun k => merkleMid10 (decodeMerkleNode merkleLo mMid qd q ⟨25 + k.val, by unfold N_MERKLE; omega⟩)) =
      mMid.extractLsb' 220 80 := by
    have hf : (fun k : Fin 8 => merkleMid10 (decodeMerkleNode merkleLo mMid qd q ⟨25 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 8 => (mMid.extractLsb' 220 80).extractLsb' (10 * k.val) 10) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (25 + k.val < 4) by omega, show 25 + k.val ≠ 4 by omega, show ¬ (25 + k.val < 14) by omega, show 25 + k.val ≠ 14 by omega, show ¬ (25 + k.val < 24) by omega, show 25 + k.val ≠ 24 by omega, show 25 + k.val < 33 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleMid10_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h3u : packChunks 10 6 (fun k => merkleMid10 (decodeMerkleNode merkleLo mMid qd q ⟨34 + k.val, by unfold N_MERKLE; omega⟩)) =
      mMid.extractLsb' 300 60 := by
    have hf : (fun k : Fin 6 => merkleMid10 (decodeMerkleNode merkleLo mMid qd q ⟨34 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 6 => (mMid.extractLsb' 300 60).extractLsb' (10 * k.val) 10) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (34 + k.val < 4) by omega, show 34 + k.val ≠ 4 by omega, show ¬ (34 + k.val < 14) by omega, show 34 + k.val ≠ 14 by omega, show ¬ (34 + k.val < 24) by omega, show 34 + k.val ≠ 24 by omega, show ¬ (34 + k.val < 33) by omega, show 34 + k.val ≠ 33 by omega, show 34 + k.val < 40 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleMid10_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h4c : carriedMid GC_BITS (decodeMerkleNode merkleLo mMid qd q ⟨40, by decide⟩) =
      mMid.extractLsb' 360 10 := by
    simp only [decodeMerkleNode, show ¬ (40 < 4) by decide, show (40 : Nat) ≠ 4 by decide, show ¬ (40 < 14) by decide, show (40 : Nat) ≠ 14 by decide, show ¬ (40 < 24) by decide, show (40 : Nat) ≠ 24 by decide, show ¬ (40 < 33) by decide, show (40 : Nat) ≠ 33 by decide, show ¬ (40 < 40) by decide, ↓reduceDIte]
    exact carriedMid_mkCarriedNodeM GC_BITS (by decide) _ _ _
  dsimp only
  rw [hU, h0u, h1u, h2u, h3u, h4c]
  rw [append_extract_cat 300 60 10 mMid,
      append_extract_cat 220 80 (10 + 60) mMid,
      append_extract_cat 130 90 (10 + 60 + 80) mMid,
      append_extract_cat 40 90 (10 + 60 + 80 + 90) mMid,
      append_extract_cat 0 40 (10 + 60 + 80 + 90 + 90) mMid]
  exact extractLsb'_self mMid

private theorem decodeMerkleNode_quint (merkleLo : BitVec 4512) (mMid : BitVec 370) (qd : Fin 4 → Nat)
    (q : Fin N_MERKLE → Fin 35) (j : Fin N_MERKLE) :
    (decodeMerkleNode merkleLo mMid qd q j).2.2 = q j := by
  unfold decodeMerkleNode
  repeat' (split_ifs <;> try rfl)

private theorem decodeMerkleNode_label (merkleLo : BitVec 4512) (mMid : BitVec 370) (qd : Fin 4 → Nat)
    (q : Fin N_MERKLE → Fin 35)
    (hqd : ∀ l, qd l < labelRadix l) (l : Fin 4) :
    labelDigit l (decodeMerkleNode merkleLo mMid qd q (labelSlot l)) = qd l := by
  fin_cases l
  · show labelDigit ⟨0, by decide⟩ (decodeMerkleNode merkleLo mMid qd q ⟨4, by decide⟩) = qd ⟨0, by decide⟩
    simp only [decodeMerkleNode, show ¬ (4 < 4) by decide, ↓reduceDIte]
    exact labelDigit_mkLabelNodeM _ _ _ _ (hqd _)
  · show labelDigit ⟨1, by decide⟩ (decodeMerkleNode merkleLo mMid qd q ⟨14, by decide⟩) = qd ⟨1, by decide⟩
    simp only [decodeMerkleNode, show ¬ (14 < 4) by decide, show (14 : Nat) ≠ 4 by decide,
      show ¬ (14 < 14) by decide, ↓reduceDIte]
    exact labelDigit_mkLabelNodeM _ _ _ _ (hqd _)
  · show labelDigit ⟨2, by decide⟩ (decodeMerkleNode merkleLo mMid qd q ⟨24, by decide⟩) = qd ⟨2, by decide⟩
    simp only [decodeMerkleNode, show ¬ (24 < 4) by decide, show (24 : Nat) ≠ 4 by decide,
      show ¬ (24 < 14) by decide, show (24 : Nat) ≠ 14 by decide, show ¬ (24 < 24) by decide, ↓reduceDIte]
    exact labelDigit_mkLabelNodeM _ _ _ _ (hqd _)
  · show labelDigit ⟨3, by decide⟩ (decodeMerkleNode merkleLo mMid qd q ⟨33, by decide⟩) = qd ⟨3, by decide⟩
    simp only [decodeMerkleNode, show ¬ (33 < 4) by decide, show (33 : Nat) ≠ 4 by decide,
      show ¬ (33 < 14) by decide, show (33 : Nat) ≠ 14 by decide, show ¬ (33 < 24) by decide,
      show (33 : Nat) ≠ 24 by decide, show ¬ (33 < 33) by decide, ↓reduceDIte]
    exact labelDigit_mkLabelNodeM _ _ _ _ (hqd _)

/-! ### Main Wire Codec Theorems & Global `WireCodec` Instance -/

theorem tailLabelDigits_lt (r01 r23 : Nat) (h01 : r01 < LABEL_D01) (h23 : r23 < LABEL_D23) (l : Fin 4) :
    tailLabelDigits r01 r23 l < labelRadix l := by
  unfold LABEL_D01 at h01; unfold LABEL_D23 at h23
  fin_cases l <;> simp only [tailLabelDigits, labelRadix] <;> omega

theorem decode_cleared (raw : Bytes SIG_BYTES) : CarryCleared (decodeSig raw) := by
  intro l
  unfold decodeSig decodeSigParts sigFromNodes authZero
  have h01 := Nat.mod_lt ((raw.extractLsb' 21600 1144).toNat / 35 ^ N_QUINTS) (show 0 < LABEL_D01 by decide)
  have h23 := Nat.mod_lt ((raw.extractLsb' 21600 1144).toNat / 35 ^ N_QUINTS / LABEL_D01)
    (show 0 < LABEL_D23 by decide)
  fin_cases l <;> dsimp only
  · simp only [decodeMerkleNode, show ¬ (4 < 4) by decide, ↓reduceDIte]
    exact carryTarget_mkLabelNodeM ⟨0, by decide⟩ _ _ _ (tailLabelDigits_lt _ _ h01 h23 _)
  · simp only [decodeMerkleNode, show ¬ (14 < 4) by decide, show (14 : Nat) ≠ 4 by decide,
      show ¬ (14 < 14) by decide, ↓reduceDIte]
    exact carryTarget_mkLabelNodeM ⟨1, by decide⟩ _ _ _ (tailLabelDigits_lt _ _ h01 h23 _)
  · simp only [decodeMerkleNode, show ¬ (24 < 4) by decide, show (24 : Nat) ≠ 4 by decide,
      show ¬ (24 < 14) by decide, show (24 : Nat) ≠ 14 by decide, show ¬ (24 < 24) by decide, ↓reduceDIte]
    exact carryTarget_mkLabelNodeM ⟨2, by decide⟩ _ _ _ (tailLabelDigits_lt _ _ h01 h23 _)
  · simp only [decodeMerkleNode, show ¬ (33 < 4) by decide, show (33 : Nat) ≠ 4 by decide,
      show ¬ (33 < 14) by decide, show (33 : Nat) ≠ 14 by decide, show ¬ (33 < 24) by decide,
      show (33 : Nat) ≠ 24 by decide, show ¬ (33 < 33) by decide, ↓reduceDIte]
    exact carryTarget_mkLabelNodeM ⟨3, by decide⟩ _ _ _ (tailLabelDigits_lt _ _ h01 h23 _)

theorem decode_gc (raw : Bytes SIG_BYTES) : GcCleared (decodeSig raw) := by
  unfold GcCleared decodeSig decodeSigParts sigFromNodes gcIdx
  dsimp only
  simp only [decodeMerkleNode, show ¬ (40 < 4) by decide, show (40 : Nat) ≠ 4 by decide,
    show ¬ (40 < 14) by decide, show (40 : Nat) ≠ 14 by decide, show ¬ (40 < 24) by decide,
    show (40 : Nat) ≠ 24 by decide, show ¬ (40 < 33) by decide, show (40 : Nat) ≠ 33 by decide,
    show ¬ (40 < 40) by decide, ↓reduceDIte]
  exact gcTarget_mkCarriedNodeM _ _ _

/-- A decoded counter: `k * 2^18 + r` with `k` from the joint list and `r < 2^18`. -/
private theorem ctr_parts (w k : Nat) (r : BitVec 18) (hw : 18 ≤ w) (hk : k < 2 ^ (w - 18)) :
    (BitVec.ofNat w (k * 2 ^ 18 + r.toNat)).toNat = k * 2 ^ 18 + r.toNat ∧
      (k * 2 ^ 18 + r.toNat) / 2 ^ 18 = k := by
  have hr := r.isLt
  have hpow : 2 ^ w = 2 ^ (w - 18) * 2 ^ 18 := by rw [← pow_add, Nat.sub_add_cancel hw]
  have hlt : k * 2 ^ 18 + r.toNat < 2 ^ w := by
    rw [hpow]
    have : (k + 1) * 2 ^ 18 ≤ 2 ^ (w - 18) * 2 ^ 18 := Nat.mul_le_mul_right _ hk
    rw [Nat.add_mul, one_mul] at this
    omega
  refine ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt], ?_⟩
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hr, Nat.zero_add]

theorem decode_ctr (raw : Bytes SIG_BYTES) : CtrInBounds (decodeSig raw) := by
  unfold decodeSig decodeSigParts sigFromNodes
  dsimp only
  generalize hj : (raw.extractLsb' 21600 1144).toNat / 35 ^ N_QUINTS / LABEL_D01 / LABEL_D23 % JOINT_NA = j
  generalize htop : BitVec.ofNat TOP_BITS
    ((raw.extractLsb' 21600 1144).toNat / 35 ^ N_QUINTS / LABEL_D01 / LABEL_D23 / JOINT_NA) = top
  have hjlt : j < JOINT_NA := by rw [← hj]; exact Nat.mod_lt _ (by decide)
  have hmem := (JointCode.mem_jointList_iff _).1 (JointCode.jointUnrank_mem j hjlt)
  obtain ⟨hk0, hk1, hk2, hk3, hw⟩ := hmem
  have e0 := ctr_parts 23 _ (top.extractLsb' 107 18) (by decide) (by simpa using hk0)
  have e1 := ctr_parts 23 _ (top.extractLsb' 125 18) (by decide) (by simpa using hk1)
  have e2 := ctr_parts 23 _ (top.extractLsb' 143 18) (by decide) (by simpa using hk2)
  have e3 := ctr_parts 22 _ (top.extractLsb' 161 18) (by decide) (by simpa using hk3)
  refine ⟨fun l => ?_, ?_⟩
  · fin_cases l
    · exact BitVec.isLt _
    · exact BitVec.isLt _
    · exact BitVec.isLt _
    · exact BitVec.isLt _
  · change JointOK (BitVec.ofNat 23 _).toNat (BitVec.ofNat 23 _).toNat (BitVec.ofNat 23 _).toNat
      (BitVec.ofNat 22 _).toNat = true
    rw [e0.1, e1.1, e2.1, e3.1]
    unfold JointOK JOINT_LOW_BITS
    rw [e0.2, e1.2, e2.2, e3.2]
    exact decide_eq_true hw

private theorem mr_mod (a b m : Nat) (ha : a < m) : (a + m * b) % m = a := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

private theorem mr_div (a b m : Nat) (ha : a < m) : (a + m * b) / m = b := by
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem mr_lt (a b m B : Nat) (ha : a < m) (hb : b < B) : a + m * b < m * B := by
  have h : m * (b + 1) ≤ m * B := Nat.mul_le_mul_left _ hb
  rw [Nat.mul_add, mul_one] at h
  omega

private theorem ctr_recompose (w : Nat) (x : BitVec w) :
    BitVec.ofNat w (x.toNat / 2 ^ 18 * 2 ^ 18 + (BitVec.ofNat 18 x.toNat).toNat) = x := by
  apply BitVec.eq_of_toNat_eq
  have h := Nat.div_add_mod' x.toNat (2 ^ 18)
  simp only [BitVec.toNat_ofNat]
  rw [h, Nat.mod_eq_of_lt x.isLt]

private theorem decodeSigParts_of (chainLo : BitVec 16320) (merkleLo : BitVec 4512)
    (midLo : BitVec 768) (tail : BitVec 1144)
    (qNat r01 r23 jj : Nat) (topBits : BitVec TOP_BITS) (allMid : BitVec 778)
    (hlt : tail.toNat < TAIL_LIMIT)
    (hq : tail.toNat % 35 ^ N_QUINTS = qNat)
    (h01 : tail.toNat / 35 ^ N_QUINTS % LABEL_D01 = r01)
    (h23 : tail.toNat / 35 ^ N_QUINTS / LABEL_D01 % LABEL_D23 = r23)
    (hj : tail.toNat / 35 ^ N_QUINTS / LABEL_D01 / LABEL_D23 % JOINT_NA = jj)
    (htop : BitVec.ofNat TOP_BITS (tail.toNat / 35 ^ N_QUINTS / LABEL_D01 / LABEL_D23 / JOINT_NA) = topBits)
    (hall : topBits.extractLsb' 0 10 ++ midLo = allMid) :
    decodeSigParts chainLo merkleLo midLo tail =
      sigFromNodes
        (fun i => mkNodeC (chainLo.extractLsb' (120 * i.val) 120)
            ((allMid.extractLsb' 0 408).extractLsb' (3 * i.val) 3)
            ⟨(qNat / 35 ^ i.val) % 35, Nat.mod_lt _ (by decide)⟩)
        (decodeMerkleNode merkleLo (allMid.extractLsb' 408 370) (tailLabelDigits r01 r23)
            (fun j => ⟨(qNat / 35 ^ (N_CHAIN + j.val)) % 35, Nat.mod_lt _ (by decide)⟩))
        (topBits.extractLsb' 10 97)
        (BitVec.ofNat 23 ((JointCode.jointUnrank jj).1 * 2 ^ 18 + (topBits.extractLsb' 107 18).toNat))
        (BitVec.ofNat 23 ((JointCode.jointUnrank jj).2.1 * 2 ^ 18 + (topBits.extractLsb' 125 18).toNat))
        (BitVec.ofNat 23 ((JointCode.jointUnrank jj).2.2.1 * 2 ^ 18 + (topBits.extractLsb' 143 18).toNat))
        (BitVec.ofNat 22 ((JointCode.jointUnrank jj).2.2.2 * 2 ^ 18 + (topBits.extractLsb' 161 18).toNat))
        true := by
  unfold decodeSigParts; dsimp only
  simp only [decide_eq_true hlt, hq, h01, h23, hj, htop, hall]

theorem decode_encode (s : Sig) (hv : s.validTail = true) (hcl : CarryCleared s)
    (hctr : CtrInBounds s) (hgc : GcCleared s) :
    decodeSig (encodeSig s) = s := by
  let chainLo : BitVec 16320 := packChunks 120 N_CHAIN (fun i => chainLo120 (sigChainNode s i))
  let merkleLo : BitVec 4512 := encodeMerkleLo (sigMerkleNode s)
  let cMid : BitVec 408 := packChunks 3 N_CHAIN (fun i => chainMid3 (sigChainNode s i))
  let mMid : BitVec 370 := encodeMerkleMid (sigMerkleNode s)
  let allMid : BitVec 778 := mMid ++ cMid
  let midLo : BitVec 768 := allMid.extractLsb' 0 768
  let remMid : BitVec 10 := allMid.extractLsb' 768 10
  let c0b : BitVec 23 := (s.ht ⟨0, by decide⟩).ctr
  let c1b : BitVec 23 := (s.ht ⟨1, by decide⟩).ctr
  let c2b : BitVec 23 := (s.ht ⟨2, by decide⟩).ctr
  let c3b : BitVec 22 := (s.ht ⟨3, by decide⟩).ctr
  let topBits : BitVec TOP_BITS :=
    ((((BitVec.ofNat 18 c3b.toNat ++ BitVec.ofNat 18 c2b.toNat) ++ BitVec.ofNat 18 c1b.toNat) ++
      BitVec.ofNat 18 c0b.toNat) ++ s.salt) ++ remMid
  let d : Fin 4 → Nat := fun l => labelDigit l (sigMerkleNode s (labelSlot l))
  have hd (l : Fin 4) : d l < labelRadix l := labelDigit_lt l _
  have e0 : d ⟨0, by decide⟩ < 1275 := hd ⟨0, by decide⟩
  have e1 : d ⟨1, by decide⟩ < 1371 := hd ⟨1, by decide⟩
  have e2 : d ⟨2, by decide⟩ < 1273 := hd ⟨2, by decide⟩
  have e3 : d ⟨3, by decide⟩ < 1553 := hd ⟨3, by decide⟩
  let r01 : Nat := d ⟨0, by decide⟩ + 1275 * d ⟨1, by decide⟩
  let r23 : Nat := d ⟨2, by decide⟩ + 1273 * d ⟨3, by decide⟩
  have h01 : r01 < LABEL_D01 := by unfold LABEL_D01; exact mr_lt _ _ _ _ e0 e1
  have h23 : r23 < LABEL_D23 := by unfold LABEL_D23; exact mr_lt _ _ _ _ e2 e3
  have hmem : JointCode.jointK c0b.toNat c1b.toNat c2b.toNat c3b.toNat ∈ JointCode.jointList :=
    (JointCode.jointK_mem_iff _ _ _ _ c0b.isLt c1b.isLt c2b.isLt c3b.isLt).2 hctr.2
  let jj : Nat := JointCode.jointRank (JointCode.jointK c0b.toNat c1b.toNat c2b.toNat c3b.toNat)
  have hjlt : jj < JOINT_NA := JointCode.jointRank_lt _ hmem
  have hk : JointCode.jointUnrank jj = JointCode.jointK c0b.toNat c1b.toNat c2b.toNat c3b.toNat :=
    JointCode.jointUnrank_jointRank _ hmem
  let T : Nat := topBits.toNat
  have hT : T < 2 ^ TOP_BITS := topBits.isLt
  let mid : Nat := tailMidNat r01 r23 jj T
  have hm3 : jj + JOINT_NA * T < JOINT_NA * 2 ^ TOP_BITS := mr_lt _ _ _ _ hjlt hT
  have hm2 : r23 + LABEL_D23 * (jj + JOINT_NA * T) < LABEL_D23 * (JOINT_NA * 2 ^ TOP_BITS) :=
    mr_lt _ _ _ _ h23 hm3
  have hm1 : mid < LABEL_D01 * (LABEL_D23 * (JOINT_NA * 2 ^ TOP_BITS)) := mr_lt _ _ _ _ h01 hm2
  have hqlt : pack5Nat N_QUINTS (sigQuint s) < 35 ^ N_QUINTS := pack5Nat_lt _ _
  let tailNat := pack5Nat N_QUINTS (sigQuint s) + 35 ^ N_QUINTS * mid
  have htail_lt : tailNat < TAIL_LIMIT := by
    have h := mr_lt _ _ _ _ hqlt hm1
    have e : 35 ^ N_QUINTS * (LABEL_D01 * (LABEL_D23 * (JOINT_NA * 2 ^ TOP_BITS))) = TAIL_LIMIT := by
      unfold TAIL_LIMIT LABEL_D01 LABEL_D23; ring
    rw [e] at h; exact h
  have htail1144 : tailNat < 2 ^ 1144 := lt_trans htail_lt tail_limit_lt
  have hraw : encodeSig s = ((BitVec.ofNat 1144 tailNat ++ midLo) ++ merkleLo) ++ chainLo := rfl
  have hex_chain : (encodeSig s).extractLsb' 0 16320 = chainLo := by rw [hraw]; exact extract_append_lo _ _
  have hex_merkle : (encodeSig s).extractLsb' 16320 4512 = merkleLo := by
    rw [hraw, extract_append_shift _ _ (by decide), extract_append_lo]
  have hex_mid : (encodeSig s).extractLsb' 20832 768 = midLo := by
    rw [hraw, extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
  have hex_tail : (encodeSig s).extractLsb' 21600 1144 = BitVec.ofNat 1144 tailNat := by
    rw [hraw, extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_hi]
  have htn : (BitVec.ofNat 1144 tailNat).toNat = tailNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htail1144]
  have hqmod : tailNat % 35 ^ N_QUINTS = pack5Nat N_QUINTS (sigQuint s) := mr_mod _ _ _ hqlt
  have hmid : tailNat / 35 ^ N_QUINTS = mid := mr_div _ _ _ hqlt
  have hmidD : mid / LABEL_D01 = r23 + LABEL_D23 * (jj + JOINT_NA * T) := mr_div _ _ _ h01
  have hmidDD : mid / LABEL_D01 / LABEL_D23 = jj + JOINT_NA * T := by rw [hmidD]; exact mr_div _ _ _ h23
  have hmidDDD : mid / LABEL_D01 / LABEL_D23 / JOINT_NA = T := by rw [hmidDD]; exact mr_div _ _ _ hjlt
  have htop_bv : BitVec.ofNat TOP_BITS T = topBits := BitVec.eq_of_toNat_eq (by simp [T])
  have hrem : topBits.extractLsb' 0 10 = remMid := extract_append_lo _ _
  have hsalt : topBits.extractLsb' 10 97 = s.salt := by
    dsimp only [topBits]; rw [extract_append_shift _ _ (by decide), extract_append_lo]
  have hr0 : topBits.extractLsb' 107 18 = BitVec.ofNat 18 c0b.toNat := by
    dsimp only [topBits]
    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
  have hr1 : topBits.extractLsb' 125 18 = BitVec.ofNat 18 c1b.toNat := by
    dsimp only [topBits]
    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
      extract_append_shift _ _ (by decide), extract_append_lo]
  have hr2 : topBits.extractLsb' 143 18 = BitVec.ofNat 18 c2b.toNat := by
    dsimp only [topBits]
    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
      extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
  have hr3 : topBits.extractLsb' 161 18 = BitVec.ofNat 18 c3b.toNat := by
    dsimp only [topBits]
    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
      extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_hi]
  have hctr0 : BitVec.ofNat 23 ((JointCode.jointUnrank jj).1 * 2 ^ 18 + (topBits.extractLsb' 107 18).toNat) = c0b := by
    rw [hr0, hk]; exact ctr_recompose 23 c0b
  have hctr1 : BitVec.ofNat 23 ((JointCode.jointUnrank jj).2.1 * 2 ^ 18 + (topBits.extractLsb' 125 18).toNat) = c1b := by
    rw [hr1, hk]; exact ctr_recompose 23 c1b
  have hctr2 : BitVec.ofNat 23 ((JointCode.jointUnrank jj).2.2.1 * 2 ^ 18 + (topBits.extractLsb' 143 18).toNat) = c2b := by
    rw [hr2, hk]; exact ctr_recompose 23 c2b
  have hctr3 : BitVec.ofNat 22 ((JointCode.jointUnrank jj).2.2.2 * 2 ^ 18 + (topBits.extractLsb' 161 18).toNat) = c3b := by
    rw [hr3, hk]; exact ctr_recompose 22 c3b
  have hallMid : remMid ++ midLo = allMid := append_extract_split 768 10 allMid
  have hcMid_eq : allMid.extractLsb' 0 408 = cMid := extract_append_lo _ _
  have hmMid_eq : allMid.extractLsb' 408 370 = mMid := extract_append_hi _ _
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
  have htl : tailLabelDigits r01 r23 = fun l => labelDigit l (sigMerkleNode s (labelSlot l)) := by
    funext l
    fin_cases l
    · exact mr_mod _ _ _ e0
    · exact mr_div _ _ _ e0
    · exact mr_mod _ _ _ e2
    · exact mr_div _ _ _ e2
  have hgetM :
      decodeMerkleNode merkleLo mMid (tailLabelDigits r01 r23)
        (fun j => ⟨(pack5Nat N_QUINTS (sigQuint s) / 35 ^ (N_CHAIN + j.val)) % 35, Nat.mod_lt _ (by decide)⟩) =
      sigMerkleNode s := by
    funext j
    rw [hqM, htl]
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
  rw [decodeSigParts_of chainLo merkleLo midLo (BitVec.ofNat 1144 tailNat)
        (pack5Nat N_QUINTS (sigQuint s)) r01 r23 jj topBits allMid
        (by rw [htn]; exact htail_lt)
        (by rw [htn]; exact hqmod)
        (by rw [htn, hmid]; exact mr_mod _ _ _ h01)
        (by rw [htn, hmid, hmidD]; exact mr_mod _ _ _ h23)
        (by rw [htn, hmid, hmidDD]; exact mr_mod _ _ _ hjlt)
        (by rw [htn, hmid, hmidDDD]; exact htop_bv)
        (by rw [hrem]; exact hallMid)]
  rw [hcMid_eq, hmMid_eq, hsalt, hctr0, hctr1, hctr2, hctr3, hgetC, hgetM, ← hv]
  exact sigFromNodes_self s

theorem encode_decode (raw : Bytes SIG_BYTES) (hv : (decodeSig raw).validTail = true) :
    encodeSig (decodeSig raw) = raw := by
  let chainLo : BitVec 16320 := raw.extractLsb' 0 16320
  let merkleLo : BitVec 4512 := raw.extractLsb' 16320 4512
  let midLo : BitVec 768 := raw.extractLsb' 20832 768
  let tail : BitVec 1144 := raw.extractLsb' 21600 1144
  let tailNat : Nat := tail.toNat
  have hlt : tailNat < TAIL_LIMIT := by
    unfold decodeSig decodeSigParts sigFromNodes at hv; dsimp only at hv
    exact of_decide_eq_true hv
  let qNat := tailNat % 35 ^ N_QUINTS
  let midNat := tailNat / 35 ^ N_QUINTS
  let r01 := midNat % LABEL_D01
  let r23 := midNat / LABEL_D01 % LABEL_D23
  let jj := midNat / LABEL_D01 / LABEL_D23 % JOINT_NA
  let topNat := midNat / LABEL_D01 / LABEL_D23 / JOINT_NA
  have htop_lt : topNat < 2 ^ TOP_BITS := by
    have h1 : midNat < LABEL_D01 * LABEL_D23 * JOINT_NA * 2 ^ TOP_BITS := by
      apply Nat.div_lt_of_lt_mul
      have e : 35 ^ N_QUINTS * (LABEL_D01 * LABEL_D23 * JOINT_NA * 2 ^ TOP_BITS) = TAIL_LIMIT := by
        unfold TAIL_LIMIT LABEL_D01 LABEL_D23; ring
      rw [e]; exact hlt
    show midNat / LABEL_D01 / LABEL_D23 / JOINT_NA < 2 ^ TOP_BITS
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    exact Nat.div_lt_of_lt_mul h1
  let topBits : BitVec TOP_BITS := BitVec.ofNat TOP_BITS topNat
  have htopN : topBits.toNat = topNat := by
    simp only [topBits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htop_lt]
  let remMid : BitVec 10 := topBits.extractLsb' 0 10
  let salt : Salt := topBits.extractLsb' 10 97
  have hjlt : jj < JOINT_NA := Nat.mod_lt _ (by decide)
  let k := JointCode.jointUnrank jj
  obtain ⟨hk0, hk1, hk2, hk3, _⟩ := (JointCode.mem_jointList_iff _).1 (JointCode.jointUnrank_mem jj hjlt)
  let ctr0 : BitVec 23 := BitVec.ofNat 23 (k.1 * 2 ^ 18 + (topBits.extractLsb' 107 18).toNat)
  let ctr1 : BitVec 23 := BitVec.ofNat 23 (k.2.1 * 2 ^ 18 + (topBits.extractLsb' 125 18).toNat)
  let ctr2 : BitVec 23 := BitVec.ofNat 23 (k.2.2.1 * 2 ^ 18 + (topBits.extractLsb' 143 18).toNat)
  let ctr3 : BitVec 22 := BitVec.ofNat 22 (k.2.2.2 * 2 ^ 18 + (topBits.extractLsb' 161 18).toNat)
  let allMid : BitVec 778 := remMid ++ midLo
  let cMid : BitVec 408 := allMid.extractLsb' 0 408
  let mMid : BitVec 370 := allMid.extractLsb' 408 370
  let getC (i : Fin N_CHAIN) : NodeC :=
    mkNodeC (chainLo.extractLsb' (120 * i.val) 120)
            (cMid.extractLsb' (3 * i.val) 3)
            ⟨(qNat / 35 ^ i.val) % 35, Nat.mod_lt _ (by decide)⟩
  let getM : Fin N_MERKLE → NodeM :=
    decodeMerkleNode merkleLo mMid (tailLabelDigits r01 r23)
      (fun j => ⟨(qNat / 35 ^ (N_CHAIN + j.val)) % 35, Nat.mod_lt _ (by decide)⟩)
  have hdec : decodeSig raw = sigFromNodes getC getM salt ctr0 ctr1 ctr2 ctr3 true := by
    unfold decodeSig decodeSigParts; dsimp only; rw [decide_eq_true hlt]
  have hchain : ∀ i : Fin N_CHAIN, sigChainNode (decodeSig raw) i = getC i := by
    intro i; rw [hdec]; exact sigChainNode_sigFromNodes ..
  have hmerkle : sigMerkleNode (decodeSig raw) = getM := by
    funext j; rw [hdec]; exact sigMerkleNode_sigFromNodes ..
  have hqd : ∀ l, tailLabelDigits r01 r23 l < labelRadix l :=
    tailLabelDigits_lt _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have hchainLo : packChunks 120 N_CHAIN (fun i => chainLo120 (sigChainNode (decodeSig raw) i)) = chainLo := by
    have hf : (fun i : Fin N_CHAIN => chainLo120 (sigChainNode (decodeSig raw) i)) =
        (fun i => chainLo.extractLsb' (120 * i.val) 120) := by
      funext i; rw [hchain i]; exact chainLo120_mkNodeC ..
    rw [hf]; exact packChunks_extractChunk (w := 120) (k := N_CHAIN) (by decide) chainLo
  have hmerkleLo : encodeMerkleLo (sigMerkleNode (decodeSig raw)) = merkleLo := by
    rw [hmerkle]
    exact encodeMerkleLo_decode merkleLo mMid _ _ hqd
  have hcMid : packChunks 3 N_CHAIN (fun i => chainMid3 (sigChainNode (decodeSig raw) i)) = cMid := by
    have hf : (fun i : Fin N_CHAIN => chainMid3 (sigChainNode (decodeSig raw) i)) =
        (fun i => cMid.extractLsb' (3 * i.val) 3) := by
      funext i; rw [hchain i]; exact chainMid3_mkNodeC ..
    rw [hf]; exact packChunks_extractChunk (w := 3) (k := N_CHAIN) (by decide) cMid
  have hmMid : encodeMerkleMid (sigMerkleNode (decodeSig raw)) = mMid := by
    rw [hmerkle]
    exact encodeMerkleMid_decode merkleLo mMid _ _
  have hallMid : mMid ++ cMid = allMid := append_extract_split 408 370 allMid
  have hmidLo : allMid.extractLsb' 0 768 = midLo := extract_append_lo _ _
  have hremMid : allMid.extractLsb' 768 10 = remMid := extract_append_hi _ _
  have e0 := ctr_parts 23 k.1 (topBits.extractLsb' 107 18) (by decide) (by simpa using hk0)
  have e1 := ctr_parts 23 k.2.1 (topBits.extractLsb' 125 18) (by decide) (by simpa using hk1)
  have e2 := ctr_parts 23 k.2.2.1 (topBits.extractLsb' 143 18) (by decide) (by simpa using hk2)
  have e3 := ctr_parts 22 k.2.2.2 (topBits.extractLsb' 161 18) (by decide) (by simpa using hk3)
  have hc0 : ((decodeSig raw).ht ⟨0, by decide⟩).ctr.toNat = k.1 * 2 ^ 18 + (topBits.extractLsb' 107 18).toNat := by
    rw [hdec]; exact e0.1
  have hc1 : ((decodeSig raw).ht ⟨1, by decide⟩).ctr.toNat = k.2.1 * 2 ^ 18 + (topBits.extractLsb' 125 18).toNat := by
    rw [hdec]; exact e1.1
  have hc2 : ((decodeSig raw).ht ⟨2, by decide⟩).ctr.toNat = k.2.2.1 * 2 ^ 18 + (topBits.extractLsb' 143 18).toNat := by
    rw [hdec]; exact e2.1
  have hc3 : ((decodeSig raw).ht ⟨3, by decide⟩).ctr.toNat = k.2.2.2 * 2 ^ 18 + (topBits.extractLsb' 161 18).toNat := by
    rw [hdec]; exact e3.1
  have low18 (a : Nat) (r : BitVec 18) : BitVec.ofNat 18 (a * 2 ^ 18 + r.toNat) = r := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  have hK : JointCode.jointK ((decodeSig raw).ht ⟨0, by decide⟩).ctr.toNat ((decodeSig raw).ht ⟨1, by decide⟩).ctr.toNat
      ((decodeSig raw).ht ⟨2, by decide⟩).ctr.toNat ((decodeSig raw).ht ⟨3, by decide⟩).ctr.toNat = k := by
    unfold JointCode.jointK
    rw [hc0, hc1, hc2, hc3]
    unfold JOINT_LOW_BITS
    rw [e0.2, e1.2, e2.2, e3.2]
  have hJ : JointCode.jointRank (JointCode.jointK ((decodeSig raw).ht ⟨0, by decide⟩).ctr.toNat
      ((decodeSig raw).ht ⟨1, by decide⟩).ctr.toNat ((decodeSig raw).ht ⟨2, by decide⟩).ctr.toNat
      ((decodeSig raw).ht ⟨3, by decide⟩).ctr.toNat) = jj := by
    rw [hK]; exact JointCode.jointRank_jointUnrank jj hjlt
  have hlabel (l : Fin 4) :
      labelDigit l (sigMerkleNode (decodeSig raw) (labelSlot l)) = tailLabelDigits r01 r23 l := by
    rw [hmerkle]; exact decodeMerkleNode_label merkleLo mMid _ _ hqd l
  have a0 : labelDigit ⟨0, by decide⟩ (sigMerkleNode (decodeSig raw) ⟨4, by decide⟩) = r01 % 1275 :=
    hlabel ⟨0, by decide⟩
  have a1 : labelDigit ⟨1, by decide⟩ (sigMerkleNode (decodeSig raw) ⟨14, by decide⟩) = r01 / 1275 :=
    hlabel ⟨1, by decide⟩
  have a2 : labelDigit ⟨2, by decide⟩ (sigMerkleNode (decodeSig raw) ⟨24, by decide⟩) = r23 % 1273 :=
    hlabel ⟨2, by decide⟩
  have a3 : labelDigit ⟨3, by decide⟩ (sigMerkleNode (decodeSig raw) ⟨33, by decide⟩) = r23 / 1273 :=
    hlabel ⟨3, by decide⟩
  have hmidRe : tailMidNat r01 r23 jj topBits.toNat = midNat := by
    rw [htopN]; unfold tailMidNat
    show midNat % LABEL_D01 + LABEL_D01 * (midNat / LABEL_D01 % LABEL_D23 + LABEL_D23 *
      (midNat / LABEL_D01 / LABEL_D23 % JOINT_NA + JOINT_NA * (midNat / LABEL_D01 / LABEL_D23 / JOINT_NA))) = midNat
    rw [Nat.mod_add_div (midNat / LABEL_D01 / LABEL_D23) JOINT_NA, Nat.mod_add_div (midNat / LABEL_D01) LABEL_D23,
      Nat.mod_add_div midNat LABEL_D01]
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
  have htailRe : BitVec.ofNat 1144 (qNat + 35 ^ N_QUINTS * midNat) = tail := by
    rw [Nat.mod_add_div]
    exact BitVec.eq_of_toNat_eq (by simp [tailNat])
  have htopRe : ((((topBits.extractLsb' 161 18 ++ topBits.extractLsb' 143 18) ++ topBits.extractLsb' 125 18) ++
      topBits.extractLsb' 107 18) ++ salt) ++ remMid = topBits := by
    dsimp only [salt, remMid]
    rw [append_extract_cat 143 18 18 topBits,
        append_extract_cat 125 18 (18 + 18) topBits,
        append_extract_cat 107 18 (18 + 18 + 18) topBits,
        append_extract_cat 10 97 (18 + 18 + 18 + 18) topBits,
        append_extract_cat 0 10 (18 + 18 + 18 + 18 + 97) topBits]
    exact extractLsb'_self topBits
  have hs0 : (decodeSig raw).salt = salt := by rw [hdec]; rfl
  unfold encodeSig
  dsimp only
  rw [hchainLo, hmerkleLo, hcMid, hmMid, hallMid, hmidLo, hremMid]
  rw [hJ, a0, a1, a2, a3, Nat.mod_add_div r01 1275, Nat.mod_add_div r23 1273]
  rw [hc0, hc1, hc2, hc3, low18, low18, low18, low18, hs0, htopRe, hmidRe, hqPack, htailRe]
  dsimp only [tail, midLo, merkleLo, chainLo]
  rw [append_extract_cat 20832 768 1144 raw,
      append_extract_cat 16320 4512 (1144 + 768) raw,
      append_extract_cat 0 16320 (1144 + 768 + 4512) raw]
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

#print axioms ShrincsGolfCandidate.F5_2871.Wire.decode_encode
#print axioms ShrincsGolfCandidate.F5_2871.Wire.encode_decode
#print axioms ShrincsGolfCandidate.F5_2871.Wire.decode_ctr
#print axioms ShrincsGolfCandidate.F5_2871.Wire.decode_cleared

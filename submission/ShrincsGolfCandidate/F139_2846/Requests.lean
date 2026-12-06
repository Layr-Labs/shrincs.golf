import ShrincsGolf
import Mathlib.Data.BitVec
import Mathlib.Tactic

/-! Oracle request framing for the radix-139 signature scheme. -/

namespace ShrincsGolfCandidate.F139_2846.Requests

open ShrincsGolf BigOperators

abbrev Node := BitVec 64 × BitVec 64
abbrev NodeC := BitVec 64 × BitVec 57 × Fin 139
abbrev NodeM := BitVec 64 × BitVec 56 × Fin 139
abbrev Salt := NodeC

def zeroNodeC : NodeC := (0#64, 0#57, 0)
def zeroNodeM : NodeM := (0#64, 0#56, 0)

def digit139 (x : BitVec 256) : Fin 139 :=
  ⟨((x.extractLsb' 128 64).toNat % 139 +
    13 * ((x.extractLsb' 192 64).toNat % 139)) % 139, Nat.mod_lt _ (by decide)⟩

def loNode (x : BitVec 256) : Node :=
  (x.extractLsb' 0 64, x.extractLsb' 64 64)

def loNodeC (x : BitVec 256) : NodeC :=
  (x.extractLsb' 0 64, x.extractLsb' 64 57, digit139 x)

def loNodeM (x : BitVec 256) : NodeM :=
  (x.extractLsb' 0 64, x.extractLsb' 64 56, digit139 x)

def seedNodeC (h : BitVec 128) : NodeC :=
  (h.extractLsb' 0 64, h.extractLsb' 64 57,
    ⟨(h.extractLsb' 121 7).toNat, by have := (h.extractLsb' 121 7).isLt; omega⟩)

def seedNodeCFromPair (x : BitVec 256) (chain : Nat) : NodeC :=
  seedNodeC (x.extractLsb' (128 * (chain % 2)) 128)

/-- Six 10-bit slices per word, with four unused bits at the top of each word. -/
def seedExt10 (ext : BitVec 256) (c : Nat) : BitVec 10 :=
  ext.extractLsb' (64 * (c / 6) + 10 * (c % 6)) 10

/-- A WOTS seed uses 121 payload bits and a 17-bit radix-139 input. -/
def seedNodeCExt (h : BitVec 128) (e : BitVec 10) : NodeC :=
  let u17 := (h.extractLsb' 121 7).toNat + 128 * e.toNat
  (h.extractLsb' 0 64, h.extractLsb' 64 57, ⟨u17 % 139, Nat.mod_lt _ (by decide)⟩)

def seedNodeCFromPairExt (pairAns extAns : BitVec 256) (c : Nat) : NodeC :=
  seedNodeCExt (if c % 2 = 0 then pairAns.extractLsb' 0 128 else pairAns.extractLsb' 128 128)
    (seedExt10 extAns c)

/-- Interpret the low 138 bits of an independent planted seed label. -/
def seedLabelNode (x : BitVec 256) : NodeC :=
  seedNodeCExt (x.extractLsb' 0 128) (x.extractLsb' 128 10)

abbrev saltOf : BitVec 256 → Salt := loNodeC

def foldSalt (s : Salt) (i : Nat) : Salt :=
  (s.1 ^^^ BitVec.ofNat 64 i, s.2)

theorem foldSalt_injective_salt (i : Nat) :
    Function.Injective (fun s : Salt => foldSalt s i) := by
  intro a b h
  have hhi := congrArg (fun z : Salt => z.2) h
  change a.2 = b.2 at hhi
  have hlo : a.1 ^^^ BitVec.ofNat 64 i = b.1 ^^^ BitVec.ofNat 64 i := congrArg Prod.fst h
  have hcancel := congrArg (fun z => z ^^^ BitVec.ofNat 64 i) hlo
  exact Prod.ext (by simpa only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] using hcancel) hhi

theorem foldSalt_injective_step (s : Salt) {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64)
    (h : foldSalt s i = foldSalt s j) : i = j := by
  have hlo : s.1 ^^^ BitVec.ofNat 64 i = s.1 ^^^ BitVec.ofNat 64 j := congrArg Prod.fst h
  have hbv : BitVec.ofNat 64 i = BitVec.ofNat 64 j := by
    have := congrArg (fun z => s.1 ^^^ z) hlo
    simpa only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] using this
  have hn := congrArg BitVec.toNat hbv
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hn

def nodeCToNat (n : NodeC) : Nat :=
  n.1.toNat + 2 ^ 64 * n.2.1.toNat + 2 ^ 121 * n.2.2.val

def nodeMToNat (n : NodeM) : Nat :=
  n.1.toNat + 2 ^ 64 * n.2.1.toNat + 2 ^ 120 * n.2.2.val

theorem nodeCToNat_lt (n : NodeC) : nodeCToNat n < 139 * 2 ^ 121 := by
  unfold nodeCToNat
  have := n.1.isLt
  have := n.2.1.isLt
  have := n.2.2.isLt
  omega

theorem nodeMToNat_lt (n : NodeM) : nodeMToNat n < 139 * 2 ^ 120 := by
  unfold nodeMToNat
  have := n.1.isLt
  have := n.2.1.isLt
  have := n.2.2.isLt
  omega

def nodeCOfNat (x : Nat) : NodeC :=
  (BitVec.ofNat 64 x, BitVec.ofNat 57 (x / 2 ^ 64),
   ⟨x / 2 ^ 121 % 139, Nat.mod_lt _ (by decide)⟩)

def nodeMOfNat (x : Nat) : NodeM :=
  (BitVec.ofNat 64 x, BitVec.ofNat 56 (x / 2 ^ 64),
   ⟨x / 2 ^ 120 % 139, Nat.mod_lt _ (by decide)⟩)

theorem nodeCOfNat_toNat (n : NodeC) : nodeCOfNat (nodeCToNat n) = n := by
  have h0 := n.1.isLt
  have h1 := n.2.1.isLt
  have h2 := n.2.2.isLt
  refine Prod.ext (BitVec.eq_of_toNat_eq ?_)
    (Prod.ext (BitVec.eq_of_toNat_eq ?_) (Fin.ext ?_))
  all_goals simp only [nodeCOfNat, nodeCToNat, BitVec.toNat_ofNat]; omega

theorem nodeMOfNat_toNat (n : NodeM) : nodeMOfNat (nodeMToNat n) = n := by
  have h0 := n.1.isLt
  have h1 := n.2.1.isLt
  have h2 := n.2.2.isLt
  refine Prod.ext (BitVec.eq_of_toNat_eq ?_)
    (Prod.ext (BitVec.eq_of_toNat_eq ?_) (Fin.ext ?_))
  all_goals simp only [nodeMOfNat, nodeMToNat, BitVec.toNat_ofNat]; omega

theorem nodeCToNat_ofNat (x : Nat) (hx : x < 139 * 2 ^ 121) :
    nodeCToNat (nodeCOfNat x) = x := by
  simp only [nodeCOfNat, nodeCToNat, BitVec.toNat_ofNat]
  omega

theorem nodeMToNat_ofNat (x : Nat) (hx : x < 139 * 2 ^ 120) :
    nodeMToNat (nodeMOfNat x) = x := by
  simp only [nodeMOfNat, nodeMToNat, BitVec.toNat_ofNat]
  omega

def packNodeM (n : NodeM) : Node :=
  (n.1, BitVec.ofNat 64 (n.2.1.toNat + n.2.2.val * 2 ^ 56))

abbrev merkleWords (x : BitVec 256) : Node := packNodeM (loNodeM x)

theorem packNodeM_snd_toNat (n : NodeM) :
    (packNodeM n).2.toNat = n.2.1.toNat + n.2.2.val * 2 ^ 56 := by
  simp only [packNodeM, BitVec.toNat_ofNat]
  have := n.2.1.isLt
  have := n.2.2.isLt
  omega

theorem packNodeM_snd_lt (n : NodeM) : (packNodeM n).2.toNat < 139 * 2 ^ 56 := by
  rw [packNodeM_snd_toNat]
  have := n.2.1.isLt
  have := n.2.2.isLt
  omega

theorem packNodeM_injective : Function.Injective packNodeM := by
  intro a b h
  have hh := congrArg (fun p : Node => p.2.toNat) h
  simp only [packNodeM_snd_toNat] at hh
  have ha := a.2.1.isLt
  have hb := b.2.1.isLt
  exact Prod.ext (congrArg (fun z : Node => z.1) h)
    (Prod.ext (BitVec.eq_of_toNat_eq (by omega)) (Fin.ext (by omega)))

/-- The extra high bit of a chain node stored outside its two payload words. -/
def nodeCBit120 (n : NodeC) : Nat := n.2.1.toNat / 2 ^ 56

theorem nodeCBit120_lt (n : NodeC) : nodeCBit120 n < 2 := by
  unfold nodeCBit120
  have := n.2.1.isLt
  omega

def nodeCWords (n : NodeC) : Node :=
  packNodeM (n.1, n.2.1.extractLsb' 0 56, n.2.2)

abbrev saltLo (s : Salt) : BitVec 64 := s.1
abbrev saltHi (s : Salt) : BitVec 64 := (nodeCWords s).2
abbrev saltTop1 : Salt → Nat := nodeCBit120
theorem saltTop1_lt : ∀ s : Salt, saltTop1 s < 2 := nodeCBit120_lt

theorem nodeCWords_bit120_injective {a b : NodeC}
    (hwords : nodeCWords a = nodeCWords b) (hbit : nodeCBit120 a = nodeCBit120 b) : a = b := by
  have h := packNodeM_injective hwords
  have hhi := congrArg (fun z : NodeM => z.2.1.toNat) h
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero] at hhi
  unfold nodeCBit120 at hbit
  exact Prod.ext (congrArg (fun z : NodeM => z.1) h)
    (Prod.ext (BitVec.eq_of_toNat_eq (by omega)) (congrArg (fun z : NodeM => z.2.2) h))

theorem salt_eq_of_parts {a b : Salt}
    (hlo : saltLo a = saltLo b) (hhi : saltHi a = saltHi b)
    (ht : saltTop1 a = saltTop1 b) : a = b :=
  nodeCWords_bit120_injective (Prod.ext hlo hhi) ht

abbrev wotsSlotWords := nodeCWords

/-- Pack the extra high bit of every WOTS endpoint into word 47. -/
def wotsOverflowMask {l : Nat} (ends : Fin l → NodeC) : BitVec 64 :=
  BitVec.ofNat 64 (∑ c : Fin l, nodeCBit120 (ends c) * 2 ^ c.val)

private theorem sum_bits_lt (k : Nat) (f : Fin k → Nat) (hf : ∀ i, f i < 2) :
    (∑ i : Fin k, f i * 2 ^ i.val) < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have h2 : f (Fin.last k) ≤ 1 := Nat.lt_succ_iff.mp (hf (Fin.last k))
    have h3 : f (Fin.last k) * 2 ^ k ≤ 2 ^ k := by
      simpa using Nat.mul_le_mul_right (2 ^ k) h2
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega

theorem wotsOverflowMask_bit {l : Nat} (hl : l ≤ 23) (ends : Fin l → NodeC) (c : Fin l) :
    ((wotsOverflowMask ends).toNat / 2 ^ c.val) % 2 = nodeCBit120 (ends c) := by
  have hlt : (∑ i : Fin l, nodeCBit120 (ends i) * 2 ^ i.val) < 2 ^ l :=
    sum_bits_lt l (fun i => nodeCBit120 (ends i)) (fun i => nodeCBit120_lt (ends i))
  have hlt64 : (∑ i : Fin l, nodeCBit120 (ends i) * 2 ^ i.val) < 2 ^ 64 :=
    lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
  have hsplit :
      (∑ i : Fin l, nodeCBit120 (ends i) * 2 ^ i.val) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin l => i.val < c.val), nodeCBit120 (ends i) * 2 ^ i.val) +
      nodeCBit120 (ends c) * 2 ^ c.val +
      (∑ i ∈ Finset.univ.filter (fun i : Fin l => c.val < i.val), nodeCBit120 (ends i) * 2 ^ i.val) := by
    have hd1 : Disjoint (Finset.univ.filter (fun i : Fin l => i.val < c.val)) {c} := by
      simp [Finset.disjoint_singleton_right]
    have hd2 : Disjoint ((Finset.univ.filter (fun i : Fin l => i.val < c.val)) ∪ {c})
        (Finset.univ.filter (fun i : Fin l => c.val < i.val)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with hlt' | rfl <;> omega
    have hu : ((Finset.univ.filter (fun i : Fin l => i.val < c.val)) ∪ {c}) ∪
        (Finset.univ.filter (fun i : Fin l => c.val < i.val)) = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, iff_true]
      rcases lt_trichotomy x.val c.val with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Fin.ext h))
      · exact Or.inr h
    conv_lhs => rw [← hu]
    rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
  have hlow : (∑ i ∈ Finset.univ.filter (fun i : Fin l => i.val < c.val),
      nodeCBit120 (ends i) * 2 ^ i.val) < 2 ^ c.val := by
    have hbij : (∑ i ∈ Finset.univ.filter (fun i : Fin l => i.val < c.val),
        nodeCBit120 (ends i) * 2 ^ i.val) =
        ∑ i : Fin c.val, nodeCBit120 (ends ⟨i.val, by omega⟩) * 2 ^ i.val := by
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin c.val => x.val) h)
      · intro i _; exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij]
    exact sum_bits_lt c.val (fun i => nodeCBit120 (ends ⟨i.val, by omega⟩))
      (fun i => nodeCBit120_lt _)
  have hhi_dvd : (2 ^ (c.val + 1)) ∣
      (∑ i ∈ Finset.univ.filter (fun i : Fin l => c.val < i.val), nodeCBit120 (ends i) * 2 ^ i.val) := by
    refine Finset.dvd_sum fun i hi => ?_
    have hgt : c.val + 1 ≤ i.val := (Finset.mem_filter.mp hi).2
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hgt) _
  obtain ⟨qhi, hqhi⟩ := hhi_dvd
  rw [wotsOverflowMask, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, hsplit, hqhi]
  have hpos : 0 < 2 ^ c.val := Nat.pow_pos (by decide)
  have hpow : 2 ^ (c.val + 1) = 2 * 2 ^ c.val := by rw [pow_succ, mul_comm]
  rw [hpow, show (∑ i ∈ Finset.univ.filter (fun i : Fin l => i.val < c.val),
        nodeCBit120 (ends i) * 2 ^ i.val) + nodeCBit120 (ends c) * 2 ^ c.val +
        2 * 2 ^ c.val * qhi =
      (∑ i ∈ Finset.univ.filter (fun i : Fin l => i.val < c.val),
        nodeCBit120 (ends i) * 2 ^ i.val) + (nodeCBit120 (ends c) + 2 * qhi) * 2 ^ c.val by ring]
  rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlow, Nat.zero_add, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (nodeCBit120_lt (ends c))

/-! ### Little-endian 64-bit word packing into `Bytes (8 * m)` (`BitVec (64 * m)`) -/

def packWords (m : Nat) (f : Fin m → BitVec 64) : Bytes (8 * m) :=
  BitVec.ofNat (8 * (8 * m)) (∑ i : Fin m, (f i).toNat * 2 ^ (64 * i.val))

def unpackWord {m : Nat} (b : Bytes (8 * m)) (j : Fin m) : BitVec 64 :=
  b.extractLsb' (64 * j.val) 64

private theorem sum_words_lt (m : Nat) (f : Fin m → BitVec 64) :
    (∑ i : Fin m, (f i).toNat * 2 ^ (64 * i.val)) < 2 ^ (64 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun i => f i.castSucc)
    have h2 : (f (Fin.last m)).toNat < 2 ^ 64 := (f (Fin.last m)).isLt
    have hpow : 2 ^ (64 * (m + 1)) = 2 ^ 64 * 2 ^ (64 * m) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    have hle : (f (Fin.last m)).toNat + 1 ≤ 2 ^ 64 := h2
    calc (∑ i : Fin m, (f i.castSucc).toNat * 2 ^ (64 * i.val)) +
          (f (Fin.last m)).toNat * 2 ^ (64 * m)
        < 2 ^ (64 * m) + (f (Fin.last m)).toNat * 2 ^ (64 * m) := Nat.add_lt_add_right h1 _
      _ = ((f (Fin.last m)).toNat + 1) * 2 ^ (64 * m) := by ring
      _ ≤ 2 ^ 64 * 2 ^ (64 * m) := Nat.mul_le_mul_right _ hle

theorem unpackWord_packWords {m : Nat} (f : Fin m → BitVec 64) (j : Fin m) :
    unpackWord (packWords m f) j = f j := by
  apply BitVec.eq_of_toNat_eq
  simp only [unpackWord, packWords, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat]
  have hlt := sum_words_lt m f
  have h8 : 8 * (8 * m) = 64 * m := by omega
  rw [h8, Nat.mod_eq_of_lt hlt]
  have hsplit :
      (∑ i : Fin m, (f i).toNat * 2 ^ (64 * i.val)) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j.val), (f i).toNat * 2 ^ (64 * i.val)) +
      (f j).toNat * 2 ^ (64 * j.val) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => j.val < i.val), (f i).toNat * 2 ^ (64 * i.val)) := by
    have hdisj1 : Disjoint (Finset.univ.filter (fun i : Fin m => i.val < j.val)) {j} := by
      simp [Finset.disjoint_singleton_right]
    have hdisj2 : Disjoint ((Finset.univ.filter (fun i : Fin m => i.val < j.val)) ∪ {j})
        (Finset.univ.filter (fun i : Fin m => j.val < i.val)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with hlt' | rfl <;> omega
    have hunion :
        ((Finset.univ.filter (fun i : Fin m => i.val < j.val)) ∪ {j}) ∪
        (Finset.univ.filter (fun i : Fin m => j.val < i.val)) = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, iff_true]
      rcases lt_trichotomy x.val j.val with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Fin.ext h))
      · exact Or.inr h
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
  have hlow :
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j.val), (f i).toNat * 2 ^ (64 * i.val)) <
      2 ^ (64 * j.val) := by
    have hbij :
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j.val), (f i).toNat * 2 ^ (64 * i.val)) =
        ∑ i : Fin j.val, (f ⟨i.val, by omega⟩).toNat * 2 ^ (64 * i.val) := by
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin j.val => x.val) h)
      · intro i _; exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij]; exact sum_words_lt j.val (fun i => f ⟨i.val, by omega⟩)
  have hhigh :
      ∃ q, (∑ i ∈ Finset.univ.filter (fun i : Fin m => j.val < i.val), (f i).toNat * 2 ^ (64 * i.val)) =
        q * 2 ^ (64 * (j.val + 1)) := by
    refine ⟨∑ i ∈ Finset.univ.filter (fun i : Fin m => j.val < i.val),
      (f i).toNat * 2 ^ (64 * (i.val - (j.val + 1))), ?_⟩
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : j.val + 1 ≤ i.val := (Finset.mem_filter.mp hi).2
    rw [mul_assoc, ← pow_add]; congr 2; omega
  obtain ⟨q, hq⟩ := hhigh
  rw [hsplit, hq]
  set lo := ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j.val), (f i).toNat * 2 ^ (64 * i.val)
  have hpow1 : 2 ^ (64 * (j.val + 1)) = 2 ^ 64 * 2 ^ (64 * j.val) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow1]
  have hrew : lo + (f j).toNat * 2 ^ (64 * j.val) + q * (2 ^ 64 * 2 ^ (64 * j.val)) =
      lo + ((f j).toNat + q * 2 ^ 64) * 2 ^ (64 * j.val) := by ring
  rw [hrew, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt hlow, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (f j).isLt]

theorem packWords_injective {m : Nat} {f g : Fin m → BitVec 64}
    (h : packWords m f = packWords m g) : f = g := by
  funext j
  have := congrArg (fun b => unpackWord b j) h
  simpa only [unpackWord_packWords] using this

/-- Construct a 1-block (64-byte) `Query` from 8 64-bit words. -/
def qBlock1 (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) : Query :=
  ⟨0, packWords 8 ![w0, w1, w2, w3, w4, w5, w6, w7]⟩

/-- Construct an 8B-header 6-block (384-byte) `Query` for `WOTS_COMPRESS` with `l ≤ 23`
    radix-139 endpoints: `w0` holds `(28, layer, lf, htTree % 2^40)`, `w1..w(2l)` hold the
    `l` chain endpoints, `w47` holds `wotsOverflowMask ends`, unused slots are zero. -/
def qBlock6 (l : Nat) (_hl : l ≤ 23) (w0 : BitVec 64) (ends : Fin l → NodeC) : Query :=
  ⟨5, packWords 48 fun i =>
    if _h0 : i.val = 0 then w0
    else if h : i.val < 1 + 2 * l then
      let c : Fin l := ⟨(i.val - 1) / 2, by omega⟩
      let sw := wotsSlotWords (ends c)
      if (i.val - 1) % 2 = 0 then sw.1 else sw.2
    else if i.val = 47 then wotsOverflowMask ends
    else 0#64⟩

/-- Extract `word0` of any `Query`. -/
def word0Of (q : Query) : BitVec 64 :=
  q.2.extractLsb' 0 64

/-- Domain tag (bits 0..1 of word0): 0=public, 1=PRF_SECRET, 2=PRF_MSG, 3=H_MSG. -/
def tagOf (q : Query) : Nat := (word0Of q).toNat % 4

/-- Sub-kind (bits 2..7 of word0). -/
def kindOf (q : Query) : Nat := ((word0Of q).toNat / 4) % 64

theorem word0Of_qBlock1 (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    word0Of (qBlock1 w0 w1 w2 w3 w4 w5 w6 w7) = w0 := by
  have h := unpackWord_packWords ![w0, w1, w2, w3, w4, w5, w6, w7] ⟨0, by decide⟩
  simpa [word0Of, qBlock1, unpackWord] using h

theorem word0Of_qBlock6 (l : Nat) (hl : l ≤ 23) (w0 : BitVec 64) (ends : Fin l → NodeC) :
    word0Of (qBlock6 l hl w0 ends) = w0 := by
  have h := unpackWord_packWords (m := 48) (fun i =>
    if _h0 : i.val = 0 then w0
    else if h : i.val < 1 + 2 * l then
      let c : Fin l := ⟨(i.val - 1) / 2, by omega⟩
      let sw := wotsSlotWords (ends c)
      if (i.val - 1) % 2 = 0 then sw.1 else sw.2
    else if i.val = 47 then wotsOverflowMask ends
    else 0#64) ⟨0, by decide⟩
  simpa [word0Of, qBlock6, unpackWord] using h

/-! ### The 13 F139_2846 Request Constructors -/

def w0BgsGuard (ri ow lf st : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (4 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 256) + 2 ^ 20 * (lf % 16) + 2 ^ 24 * (st % 32))

def w0BgsLeaf (ri ow lf : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (8 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 256) + 2 ^ 20 * (lf % 16))

def w0BgsEdge (ri ow d idx st : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (12 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 256) + 2 ^ 20 * (d % 8) + 2 ^ 23 * (idx % 32) + 2 ^ 28 * (st % 32))

def w0BgsMerge (ri ow d p : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (16 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 256) + 2 ^ 20 * (d % 8) + 2 ^ 23 * (p % 16))

def w0BgsTopMerge (lvl p : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (20 + 2 ^ 8 * (lvl % 16) + 2 ^ 12 * (p % 64))

def w0WotsStep (layer lf ch st : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (24 + 2 ^ 8 * (layer % 16) + 2 ^ 12 * (lf % 4096) + 2 ^ 24 * (ch % 256) + 2 ^ 32 * (st % 256))

/-- 8B-header `WOTS_COMPRESS` word 0 packing `(28, layer[8..11], lf[12..23], htTree[24..63])`. -/
def w0WotsCompress (layer lf : Nat) (htTree : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (28 + 2 ^ 8 * (layer % 16) + 2 ^ 12 * (lf % 4096) + 2 ^ 24 * (htTree.toNat % 2 ^ 40))

def w0XmssNode (layer ht p : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (32 + 2 ^ 8 * (layer % 16) + 2 ^ 12 * (ht % 16) + 2 ^ 16 * (p % 4096))

def w0WotsDigest (layer lf ctr : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (36 + 2 ^ 8 * (layer % 16) + 2 ^ 12 * (lf % 4096) + 2 ^ 24 * (ctr % 2 ^ 24))

def w0PrfBgs (ri ow lf : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (1 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 256) + 2 ^ 20 * (lf % 16))

def w0PrfWotsPair (layer lf ch : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (5 + 2 ^ 8 * (layer % 16) + 2 ^ 12 * (lf % 4096) + 2 ^ 24 * (ch % 256))

/-- WOTS leaf seed-extension PRF header (`tag = 1`, `kind = 2`). -/
def w0PrfWotsExt (layer lf : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (9 + 2 ^ 8 * (layer % 16) + 2 ^ 12 * (lf % 4096))

/-- Internal address of one independently planted WOTS seed. -/
def w0WotsSeed (layer lf chain : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (13 + 2 ^ 8 * (layer % 16) + 2 ^ 12 * (lf % 4096) + 2 ^ 24 * (chain % 256))

/-- Folded radix-139 salt `H_MSG` word 0 (`3 | (top1 << 8)`). -/
def w0HMsgFolded (top1 : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (3 + 2 ^ 8 * (top1 % 2))

/-- Bits 60 and 61 carry the extra high bits of the two chain-node slots. -/
def chainHeader (header : BitVec 64) (left right : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (header.toNat + 2 ^ 60 * left + 2 ^ 61 * right)

def reqBgsGuard (ri ow lf st : Nat) (treeIdx : BitVec 64) (node : NodeC) : Query :=
  let n := nodeCWords node
  qBlock1 (chainHeader (w0BgsGuard ri ow lf st) (nodeCBit120 node) 0)
    treeIdx n.1 n.2 0#64 0#64 0#64 0#64

def reqBgsLeaf (ri ow lf : Nat) (treeIdx : BitVec 64) (guard child : NodeC) : Query :=
  let g := nodeCWords guard
  let c := nodeCWords child
  qBlock1 (chainHeader (w0BgsLeaf ri ow lf) (nodeCBit120 guard) (nodeCBit120 child))
    treeIdx g.1 g.2 c.1 c.2 0#64 0#64

def reqBgsEdge (ri ow d idx st : Nat) (treeIdx : BitVec 64) (node : NodeC) : Query :=
  let n := nodeCWords node
  qBlock1 (chainHeader (w0BgsEdge ri ow d idx st) (nodeCBit120 node) 0)
    treeIdx n.1 n.2 0#64 0#64 0#64 0#64

def reqBgsMerge (ri ow d p : Nat) (treeIdx : BitVec 64) (left right : NodeC) : Query :=
  let l := nodeCWords left
  let r := nodeCWords right
  qBlock1 (chainHeader (w0BgsMerge ri ow d p) (nodeCBit120 left) (nodeCBit120 right))
    treeIdx l.1 l.2 r.1 r.2 0#64 0#64

def reqBgsTopMerge (lvl p : Nat) (treeIdx : BitVec 64) (left right : NodeM) : Query :=
  let l := packNodeM left
  let r := packNodeM right
  qBlock1 (w0BgsTopMerge lvl p) treeIdx l.1 l.2 r.1 r.2 0#64 0#64

/-- Bottom merge of the five-level top tree, consuming two owner roots. -/
def reqBgsTopMerge4 (p : Nat) (treeIdx : BitVec 64) (left right : NodeC) : Query :=
  let l := nodeCWords left
  let r := nodeCWords right
  qBlock1 (chainHeader (w0BgsTopMerge 4 p) (nodeCBit120 left) (nodeCBit120 right))
    treeIdx l.1 l.2 r.1 r.2 0#64 0#64

def reqWotsStep (layer lf ch st : Nat) (htTree : BitVec 64) (node : NodeC) : Query :=
  let n := nodeCWords node
  qBlock1 (chainHeader (w0WotsStep layer lf ch st) (nodeCBit120 node) 0)
    htTree n.1 n.2 0#64 0#64 0#64 0#64

def reqWotsCompress (l : Nat) (hl : l ≤ 23) (layer lf : Nat) (htTree : BitVec 64) (ends : Fin l → NodeC) : Query :=
  qBlock6 l hl (w0WotsCompress layer lf htTree) ends

def reqXmssNode (layer ht p : Nat) (htTree : BitVec 64) (left right : NodeM) : Query :=
  let l := packNodeM left
  let r := packNodeM right
  qBlock1 (w0XmssNode layer ht p) htTree l.1 l.2 r.1 r.2 0#64 0#64

/-- Full 256-bit child root in `w2..w5` (1 block, exact `2^-256` input-guess risk). -/
def reqWotsDigest (layer lf ctr : Nat) (htTree : BitVec 64) (childRoot : BitVec 256) : Query :=
  qBlock1 (w0WotsDigest layer lf ctr) htTree
    (childRoot.extractLsb' 0 64) (childRoot.extractLsb' 64 64)
    (childRoot.extractLsb' 128 64) (childRoot.extractLsb' 192 64) 0#64 0#64

def reqPrfBgs (ri ow lf : Nat) (treeIdx : BitVec 64) (skSeed : Node) : Query :=
  qBlock1 (w0PrfBgs ri ow lf) treeIdx skSeed.1 skSeed.2 0#64 0#64 0#64 0#64

def reqPrfWotsPair (layer lf ch : Nat) (htTree : BitVec 64) (skSeed : Node) : Query :=
  qBlock1 (w0PrfWotsPair layer lf ch) htTree skSeed.1 skSeed.2 0#64 0#64 0#64 0#64

def reqPrfWotsExt (layer lf : Nat) (htTree : BitVec 64) (skSeed : Node) : Query :=
  qBlock1 (w0PrfWotsExt layer lf) htTree skSeed.1 skSeed.2 0#64 0#64 0#64 0#64

def reqPrfMsg (skPrf : Node) (msg : Message) : Query :=
  qBlock1 2#64 0#64 skPrf.1 skPrf.2
    (msg.extractLsb' 0 64) (msg.extractLsb' 64 64)
    (msg.extractLsb' 128 64) (msg.extractLsb' 192 64)

/-- PR #301 folded radix-139 salt `H_MSG` request (zero transmitted counter). -/
def reqHMsgFolded (salt : Salt) (msg : Message) : Query :=
  qBlock1 (w0HMsgFolded (saltTop1 salt)) 0#64 (saltLo salt) (saltHi salt)
    (msg.extractLsb' 0 64) (msg.extractLsb' 64 64)
    (msg.extractLsb' 128 64) (msg.extractLsb' 192 64)

/-! ### Tag and Kind lemmas (immediate domain separation) -/

theorem tagOf_reqBgsGuard (ri ow lf st : Nat) (ta : BitVec 64) (n : NodeC) :
    tagOf (reqBgsGuard ri ow lf st ta n) = 0 := by
  simp only [tagOf, reqBgsGuard, word0Of_qBlock1, chainHeader, w0BgsGuard, BitVec.toNat_ofNat]; omega

theorem tagOf_reqBgsLeaf (ri ow lf : Nat) (ta : BitVec 64) (g c : NodeC) :
    tagOf (reqBgsLeaf ri ow lf ta g c) = 0 := by
  simp only [tagOf, reqBgsLeaf, word0Of_qBlock1, chainHeader, w0BgsLeaf, BitVec.toNat_ofNat]; omega

theorem tagOf_reqBgsEdge (ri ow d idx st : Nat) (ta : BitVec 64) (n : NodeC) :
    tagOf (reqBgsEdge ri ow d idx st ta n) = 0 := by
  simp only [tagOf, reqBgsEdge, word0Of_qBlock1, chainHeader, w0BgsEdge, BitVec.toNat_ofNat]; omega

theorem tagOf_reqBgsMerge (ri ow d p : Nat) (ta : BitVec 64) (a b : NodeC) :
    tagOf (reqBgsMerge ri ow d p ta a b) = 0 := by
  simp only [tagOf, reqBgsMerge, word0Of_qBlock1, chainHeader, w0BgsMerge, BitVec.toNat_ofNat]; omega

theorem tagOf_reqBgsTopMerge (lvl p : Nat) (ta : BitVec 64) (a b : NodeM) :
    tagOf (reqBgsTopMerge lvl p ta a b) = 0 := by
  simp only [tagOf, reqBgsTopMerge, word0Of_qBlock1, w0BgsTopMerge, BitVec.toNat_ofNat]; omega

theorem tagOf_reqBgsTopMerge4 (p : Nat) (ta : BitVec 64) (a b : NodeC) :
    tagOf (reqBgsTopMerge4 p ta a b) = 0 := by
  simp only [tagOf, reqBgsTopMerge4, word0Of_qBlock1, chainHeader, w0BgsTopMerge, BitVec.toNat_ofNat]; omega

theorem tagOf_reqWotsStep (ly lf ch st : Nat) (ta : BitVec 64) (n : NodeC) :
    tagOf (reqWotsStep ly lf ch st ta n) = 0 := by
  simp only [tagOf, reqWotsStep, word0Of_qBlock1, chainHeader, w0WotsStep, BitVec.toNat_ofNat]; omega

theorem tagOf_reqWotsCompress (l : Nat) (hl : l ≤ 23) (ly lf : Nat) (ta : BitVec 64) (e : Fin l → NodeC) :
    tagOf (reqWotsCompress l hl ly lf ta e) = 0 := by
  simp only [tagOf, reqWotsCompress, word0Of_qBlock6, w0WotsCompress, BitVec.toNat_ofNat]; omega

theorem tagOf_reqXmssNode (ly ht p : Nat) (ta : BitVec 64) (a b : NodeM) :
    tagOf (reqXmssNode ly ht p ta a b) = 0 := by
  simp only [tagOf, reqXmssNode, word0Of_qBlock1, w0XmssNode, BitVec.toNat_ofNat]; omega

theorem tagOf_reqWotsDigest (ly lf ctr : Nat) (ta : BitVec 64) (r : BitVec 256) :
    tagOf (reqWotsDigest ly lf ctr ta r) = 0 := by
  simp only [tagOf, reqWotsDigest, word0Of_qBlock1, w0WotsDigest, BitVec.toNat_ofNat]; omega

theorem tagOf_reqPrfBgs (ri ow lf : Nat) (ta : BitVec 64) (s : Node) :
    tagOf (reqPrfBgs ri ow lf ta s) = 1 := by
  simp only [tagOf, reqPrfBgs, word0Of_qBlock1, w0PrfBgs, BitVec.toNat_ofNat]; omega

theorem tagOf_reqPrfWotsExt (ly lf : Nat) (ta : BitVec 64) (s : Node) :
    tagOf (reqPrfWotsExt ly lf ta s) = 1 := by
  simp only [tagOf, reqPrfWotsExt, word0Of_qBlock1, w0PrfWotsExt, BitVec.toNat_ofNat]; omega

theorem tagOf_reqPrfWotsPair (ly lf ch : Nat) (ta : BitVec 64) (s : Node) :
    tagOf (reqPrfWotsPair ly lf ch ta s) = 1 := by
  simp only [tagOf, reqPrfWotsPair, word0Of_qBlock1, w0PrfWotsPair, BitVec.toNat_ofNat]; omega

theorem tagOf_reqPrfMsg (sp : Node) (m : Message) :
    tagOf (reqPrfMsg sp m) = 2 := by
  simp [tagOf, reqPrfMsg, word0Of_qBlock1]

theorem tagOf_reqHMsgFolded (s : Salt) (m : Message) :
    tagOf (reqHMsgFolded s m) = 3 := by
  simp only [tagOf, reqHMsgFolded, word0Of_qBlock1, w0HMsgFolded, BitVec.toNat_ofNat]; omega

theorem kindOf_reqBgsGuard (ri ow lf st : Nat) (ta : BitVec 64) (n : NodeC) :
    kindOf (reqBgsGuard ri ow lf st ta n) = 1 := by
  simp only [kindOf, reqBgsGuard, word0Of_qBlock1, chainHeader, w0BgsGuard, BitVec.toNat_ofNat]; omega

theorem kindOf_reqBgsLeaf (ri ow lf : Nat) (ta : BitVec 64) (g c : NodeC) :
    kindOf (reqBgsLeaf ri ow lf ta g c) = 2 := by
  simp only [kindOf, reqBgsLeaf, word0Of_qBlock1, chainHeader, w0BgsLeaf, BitVec.toNat_ofNat]; omega

theorem kindOf_reqBgsEdge (ri ow d idx st : Nat) (ta : BitVec 64) (n : NodeC) :
    kindOf (reqBgsEdge ri ow d idx st ta n) = 3 := by
  simp only [kindOf, reqBgsEdge, word0Of_qBlock1, chainHeader, w0BgsEdge, BitVec.toNat_ofNat]; omega

theorem kindOf_reqBgsMerge (ri ow d p : Nat) (ta : BitVec 64) (a b : NodeC) :
    kindOf (reqBgsMerge ri ow d p ta a b) = 4 := by
  simp only [kindOf, reqBgsMerge, word0Of_qBlock1, chainHeader, w0BgsMerge, BitVec.toNat_ofNat]; omega

theorem kindOf_reqBgsTopMerge (lvl p : Nat) (ta : BitVec 64) (a b : NodeM) :
    kindOf (reqBgsTopMerge lvl p ta a b) = 5 := by
  simp only [kindOf, reqBgsTopMerge, word0Of_qBlock1, w0BgsTopMerge, BitVec.toNat_ofNat]; omega

theorem kindOf_reqBgsTopMerge4 (p : Nat) (ta : BitVec 64) (a b : NodeC) :
    kindOf (reqBgsTopMerge4 p ta a b) = 5 := by
  simp only [kindOf, reqBgsTopMerge4, word0Of_qBlock1, chainHeader, w0BgsTopMerge, BitVec.toNat_ofNat]; omega

theorem kindOf_reqWotsStep (ly lf ch st : Nat) (ta : BitVec 64) (n : NodeC) :
    kindOf (reqWotsStep ly lf ch st ta n) = 6 := by
  simp only [kindOf, reqWotsStep, word0Of_qBlock1, chainHeader, w0WotsStep, BitVec.toNat_ofNat]; omega

theorem kindOf_reqWotsCompress (l : Nat) (hl : l ≤ 23) (ly lf : Nat) (ta : BitVec 64) (e : Fin l → NodeC) :
    kindOf (reqWotsCompress l hl ly lf ta e) = 7 := by
  simp only [kindOf, reqWotsCompress, word0Of_qBlock6, w0WotsCompress, BitVec.toNat_ofNat]; omega

theorem kindOf_reqXmssNode (ly ht p : Nat) (ta : BitVec 64) (a b : NodeM) :
    kindOf (reqXmssNode ly ht p ta a b) = 8 := by
  simp only [kindOf, reqXmssNode, word0Of_qBlock1, w0XmssNode, BitVec.toNat_ofNat]; omega

theorem kindOf_reqWotsDigest (ly lf ctr : Nat) (ta : BitVec 64) (r : BitVec 256) :
    kindOf (reqWotsDigest ly lf ctr ta r) = 9 := by
  simp only [kindOf, reqWotsDigest, word0Of_qBlock1, w0WotsDigest, BitVec.toNat_ofNat]; omega

theorem kindOf_reqPrfBgs (ri ow lf : Nat) (ta : BitVec 64) (s : Node) :
    kindOf (reqPrfBgs ri ow lf ta s) = 0 := by
  simp only [kindOf, reqPrfBgs, word0Of_qBlock1, w0PrfBgs, BitVec.toNat_ofNat]; omega

theorem kindOf_reqPrfWotsExt (ly lf : Nat) (ta : BitVec 64) (s : Node) :
    kindOf (reqPrfWotsExt ly lf ta s) = 2 := by
  simp only [kindOf, reqPrfWotsExt, word0Of_qBlock1, w0PrfWotsExt, BitVec.toNat_ofNat]; omega

theorem kindOf_reqPrfWotsPair (ly lf ch : Nat) (ta : BitVec 64) (s : Node) :
    kindOf (reqPrfWotsPair ly lf ch ta s) = 1 := by
  simp only [kindOf, reqPrfWotsPair, word0Of_qBlock1, w0PrfWotsPair, BitVec.toNat_ofNat]; omega

/-! ### Injectivity on the encodable request fields -/

/-- Recover any 64-bit word `j` of a query. -/
def queryWord (q : Query) (j : Nat) : BitVec 64 :=
  q.2.extractLsb' (64 * j) 64

/-- Recover any 64-bit word of a one-block request. -/
def firstBlockWord (q : Query) (j : Fin 8) : BitVec 64 :=
  q.2.extractLsb' (64 * j.val) 64

theorem firstBlockWord_qBlock1 (a b c d e f g h : BitVec 64) (j : Fin 8) :
    firstBlockWord (qBlock1 a b c d e f g h) j = ![a, b, c, d, e, f, g, h] j := by
  exact unpackWord_packWords _ j

theorem qBlock1_words {a b c d e f g h a' b' c' d' e' f' g' h' : BitVec 64}
    (eq : qBlock1 a b c d e f g h = qBlock1 a' b' c' d' e' f' g' h') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' ∧ g = g' ∧ h = h' := by
  have atWord (j : Fin 8) := congrArg (fun q => firstBlockWord q j) eq
  simp only [firstBlockWord_qBlock1] at atWord
  exact ⟨atWord 0, atWord 1, atWord 2, atWord 3, atWord 4, atWord 5, atWord 6, atWord 7⟩

def queryNode (q : Query) (j : Nat) : Node :=
  (q.2.extractLsb' (64 * j) 64, q.2.extractLsb' (64 * (j + 1)) 64)

theorem queryNode_qBlock1_2 (a b : BitVec 64) (x y z : Node) :
    queryNode (qBlock1 a b x.1 x.2 y.1 y.2 z.1 z.2) 2 = x := by
  change (firstBlockWord _ 2, firstBlockWord _ 3) = x
  rw [firstBlockWord_qBlock1, firstBlockWord_qBlock1]
  rfl

theorem message_eq_of_words {m n : Message}
    (h₀ : m.extractLsb' 0 64 = n.extractLsb' 0 64)
    (h₁ : m.extractLsb' 64 64 = n.extractLsb' 64 64)
    (h₂ : m.extractLsb' 128 64 = n.extractLsb' 128 64)
    (h₃ : m.extractLsb' 192 64 = n.extractLsb' 192 64) : m = n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases a : i < 64
  · have h := congrArg (fun w : BitVec 64 => w.getLsbD i) h₀
    simpa [BitVec.getLsbD_extractLsb', a] using h
  · by_cases b : i < 128
    · have h := congrArg (fun w : BitVec 64 => w.getLsbD (i - 64)) h₁
      simpa only [BitVec.getLsbD_extractLsb', show i - 64 < 64 by omega, decide_true,
        Bool.true_and, show 64 + (i - 64) = i by omega] using h
    · by_cases c : i < 192
      · have h := congrArg (fun w : BitVec 64 => w.getLsbD (i - 128)) h₂
        simpa only [BitVec.getLsbD_extractLsb', show i - 128 < 64 by omega, decide_true,
          Bool.true_and, show 128 + (i - 128) = i by omega] using h
      · have h := congrArg (fun w : BitVec 64 => w.getLsbD (i - 192)) h₃
        simpa only [BitVec.getLsbD_extractLsb', show i - 192 < 64 by omega, decide_true,
          Bool.true_and, show 192 + (i - 192) = i by omega] using h

theorem qBlock6_slot (l : Nat) (hl : l ≤ 23) (w0 : BitVec 64)
    (ends : Fin l → NodeC) (c : Fin l) :
    queryNode (qBlock6 l hl w0 ends) (1 + 2 * c.val) = wotsSlotWords (ends c) := by
  let words (i : Fin 48) : BitVec 64 :=
    if _h0 : i.val = 0 then w0
    else if h : i.val < 1 + 2 * l then
      let k : Fin l := ⟨(i.val - 1) / 2, by omega⟩
      let sw := wotsSlotWords (ends k)
      if (i.val - 1) % 2 = 0 then sw.1 else sw.2
    else if i.val = 47 then wotsOverflowMask ends
    else 0#64
  change (unpackWord (packWords 48 words) ⟨1 + 2 * c.val, by omega⟩,
    unpackWord (packWords 48 words) ⟨1 + 2 * c.val + 1, by omega⟩) = wotsSlotWords (ends c)
  have idx : (⟨1 + 2 * c.val + 1, by omega⟩ : Fin 48) = ⟨2 + 2 * c.val, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [idx, unpackWord_packWords, unpackWord_packWords]
  have ha : 1 + 2 * c.val < 1 + 2 * l := by omega
  have hb : 2 + 2 * c.val < 1 + 2 * l := by omega
  have ca : (⟨(1 + 2 * c.val - 1) / 2, by omega⟩ : Fin l) = c := Fin.ext (by dsimp only; omega)
  have cb : (⟨(2 + 2 * c.val - 1) / 2, by omega⟩ : Fin l) = c := Fin.ext (by dsimp only; omega)
  simp only [words, show 1 + 2 * c.val ≠ 0 by omega, show 2 + 2 * c.val ≠ 0 by omega,
    ha, hb, ↓reduceDIte, show (1 + 2 * c.val - 1) % 2 = 0 by omega,
    show (2 + 2 * c.val - 1) % 2 ≠ 0 by omega, ↓reduceIte, ca, cb]

theorem qBlock6_overflow (l : Nat) (hl : l ≤ 23) (w0 : BitVec 64) (ends : Fin l → NodeC) :
    queryWord (qBlock6 l hl w0 ends) 47 = wotsOverflowMask ends := by
  unfold queryWord qBlock6
  change unpackWord _ (47 : Fin 48) = _
  rw [unpackWord_packWords]
  have hbound : ¬ 47 < 1 + 2 * l := by omega
  simp [hbound]

theorem qBlock6_payload_injective (l : Nat) (hl : l ≤ 23) (w0 : BitVec 64) :
    Function.Injective (qBlock6 l hl w0) := by
  intro xs ys he
  funext c
  have hslot := congrArg (fun q => queryNode q (1 + 2 * c.val)) he
  simp only [qBlock6_slot] at hslot
  have hmask := congrArg (fun q => queryWord q 47) he
  simp only [qBlock6_overflow] at hmask
  have hbit : nodeCBit120 (xs c) = nodeCBit120 (ys c) := by
    rw [← wotsOverflowMask_bit hl xs c, ← wotsOverflowMask_bit hl ys c, hmask]
  exact nodeCWords_bit120_injective hslot hbit

theorem reqBgsGuard_injective {ri ri' ow ow' lf lf' st st' : Nat}
    (h_ri : ri < 16) (h_ri' : ri' < 16)
    (h_ow : ow < 256) (h_ow' : ow' < 256)
    (h_lf : lf < 16) (h_lf' : lf' < 16)
    (h_st : st < 32) (h_st' : st' < 32)
    {tree tree' : BitVec 64} {n n' : NodeC}
    (h : reqBgsGuard ri ow lf st tree n = reqBgsGuard ri' ow' lf' st' tree' n') :
    ri = ri' ∧ ow = ow' ∧ lf = lf' ∧ st = st' ∧ tree = tree' ∧ n = n' := by
  have hw := qBlock1_words h
  have hHeader := congrArg BitVec.toNat hw.1
  simp only [chainHeader, w0BgsGuard, BitVec.toNat_ofNat] at hHeader
  have := nodeCBit120_lt n
  have := nodeCBit120_lt n'
  exact ⟨by omega,
    by omega,
    by omega,
    by omega,
    hw.2.1,
    nodeCWords_bit120_injective (Prod.ext hw.2.2.1 hw.2.2.2.1) (by omega)⟩

theorem reqBgsLeaf_injective {ri ri' ow ow' lf lf' : Nat}
    (h_ri : ri < 16) (h_ri' : ri' < 16)
    (h_ow : ow < 256) (h_ow' : ow' < 256)
    (h_lf : lf < 16) (h_lf' : lf' < 16)
    {tree tree' : BitVec 64} {left left' right right' : NodeC}
    (h : reqBgsLeaf ri ow lf tree left right = reqBgsLeaf ri' ow' lf' tree' left' right') :
    ri = ri' ∧ ow = ow' ∧ lf = lf' ∧ tree = tree' ∧ left = left' ∧ right = right' := by
  have hw := qBlock1_words h
  have hHeader := congrArg BitVec.toNat hw.1
  simp only [chainHeader, w0BgsLeaf, BitVec.toNat_ofNat] at hHeader
  have := nodeCBit120_lt left
  have := nodeCBit120_lt left'
  have := nodeCBit120_lt right
  have := nodeCBit120_lt right'
  exact ⟨by omega,
    by omega,
    by omega,
    hw.2.1,
    nodeCWords_bit120_injective (Prod.ext hw.2.2.1 hw.2.2.2.1) (by omega),
    nodeCWords_bit120_injective (Prod.ext hw.2.2.2.2.1 hw.2.2.2.2.2.1) (by omega)⟩

set_option maxHeartbeats 1500000 in
theorem reqBgsEdge_injective {ri ri' ow ow' d d' idx idx' st st' : Nat}
    (h_ri : ri < 16) (h_ri' : ri' < 16)
    (h_ow : ow < 256) (h_ow' : ow' < 256)
    (h_d : d < 8) (h_d' : d' < 8)
    (h_idx : idx < 32) (h_idx' : idx' < 32)
    (h_st : st < 32) (h_st' : st' < 32)
    {tree tree' : BitVec 64} {n n' : NodeC}
    (h : reqBgsEdge ri ow d idx st tree n = reqBgsEdge ri' ow' d' idx' st' tree' n') :
    ri = ri' ∧ ow = ow' ∧ d = d' ∧ idx = idx' ∧ st = st' ∧ tree = tree' ∧ n = n' := by
  have hw := qBlock1_words h
  have hHeader := congrArg BitVec.toNat hw.1
  simp only [chainHeader, w0BgsEdge, BitVec.toNat_ofNat] at hHeader
  have := nodeCBit120_lt n
  have := nodeCBit120_lt n'
  exact ⟨by omega,
    by omega,
    by omega,
    by omega,
    by omega,
    hw.2.1,
    nodeCWords_bit120_injective (Prod.ext hw.2.2.1 hw.2.2.2.1) (by omega)⟩

theorem reqBgsMerge_injective {ri ri' ow ow' d d' p p' : Nat}
    (h_ri : ri < 16) (h_ri' : ri' < 16)
    (h_ow : ow < 256) (h_ow' : ow' < 256)
    (h_d : d < 8) (h_d' : d' < 8)
    (h_p : p < 16) (h_p' : p' < 16)
    {tree tree' : BitVec 64} {left left' right right' : NodeC}
    (h : reqBgsMerge ri ow d p tree left right = reqBgsMerge ri' ow' d' p' tree' left' right') :
    ri = ri' ∧ ow = ow' ∧ d = d' ∧ p = p' ∧ tree = tree' ∧ left = left' ∧ right = right' := by
  have hw := qBlock1_words h
  have hHeader := congrArg BitVec.toNat hw.1
  simp only [chainHeader, w0BgsMerge, BitVec.toNat_ofNat] at hHeader
  have := nodeCBit120_lt left
  have := nodeCBit120_lt left'
  have := nodeCBit120_lt right
  have := nodeCBit120_lt right'
  exact ⟨by omega,
    by omega,
    by omega,
    by omega,
    hw.2.1,
    nodeCWords_bit120_injective (Prod.ext hw.2.2.1 hw.2.2.2.1) (by omega),
    nodeCWords_bit120_injective (Prod.ext hw.2.2.2.2.1 hw.2.2.2.2.2.1) (by omega)⟩

theorem reqBgsTopMerge_injective {lvl lvl' p p' : Nat}
    (h_lvl : lvl < 4) (h_lvl' : lvl' < 4)
    (h_p : p < 64) (h_p' : p' < 64)
    {tree tree' : BitVec 64} {left left' right right' : NodeM}
    (h : reqBgsTopMerge lvl p tree left right = reqBgsTopMerge lvl' p' tree' left' right') :
    lvl = lvl' ∧ p = p' ∧ tree = tree' ∧ left = left' ∧ right = right' := by
  have hw := qBlock1_words h
  have hHeader := congrArg BitVec.toNat hw.1
  simp only [w0BgsTopMerge, BitVec.toNat_ofNat] at hHeader
  exact ⟨by omega,
    by omega,
    hw.2.1,
    packNodeM_injective (Prod.ext hw.2.2.1 hw.2.2.2.1),
    packNodeM_injective (Prod.ext hw.2.2.2.2.1 hw.2.2.2.2.2.1)⟩

theorem reqBgsTopMerge4_injective {p p' : Nat}
    (h_p : p < 64) (h_p' : p' < 64)
    {tree tree' : BitVec 64} {left left' right right' : NodeC}
    (h : reqBgsTopMerge4 p tree left right = reqBgsTopMerge4 p' tree' left' right') :
    p = p' ∧ tree = tree' ∧ left = left' ∧ right = right' := by
  have hw := qBlock1_words h
  have hHeader := congrArg BitVec.toNat hw.1
  simp only [chainHeader, w0BgsTopMerge, BitVec.toNat_ofNat] at hHeader
  have := nodeCBit120_lt left
  have := nodeCBit120_lt left'
  have := nodeCBit120_lt right
  have := nodeCBit120_lt right'
  exact ⟨by omega,
    hw.2.1,
    nodeCWords_bit120_injective (Prod.ext hw.2.2.1 hw.2.2.2.1) (by omega),
    nodeCWords_bit120_injective (Prod.ext hw.2.2.2.2.1 hw.2.2.2.2.2.1) (by omega)⟩

set_option maxHeartbeats 1500000 in
theorem reqWotsStep_injective {layer layer' lf lf' ch ch' st st' : Nat}
    (h_layer : layer < 16) (h_layer' : layer' < 16)
    (h_lf : lf < 4096) (h_lf' : lf' < 4096)
    (h_ch : ch < 256) (h_ch' : ch' < 256)
    (h_st : st < 256) (h_st' : st' < 256)
    {tree tree' : BitVec 64} {n n' : NodeC}
    (h : reqWotsStep layer lf ch st tree n = reqWotsStep layer' lf' ch' st' tree' n') :
    layer = layer' ∧ lf = lf' ∧ ch = ch' ∧ st = st' ∧ tree = tree' ∧ n = n' := by
  have hw := qBlock1_words h
  have hHeader := congrArg BitVec.toNat hw.1
  simp only [chainHeader, w0WotsStep, BitVec.toNat_ofNat] at hHeader
  have := nodeCBit120_lt n
  have := nodeCBit120_lt n'
  exact ⟨by omega,
    by omega,
    by omega,
    by omega,
    hw.2.1,
    nodeCWords_bit120_injective (Prod.ext hw.2.2.1 hw.2.2.2.1) (by omega)⟩

theorem reqXmssNode_injective {layer layer' ht ht' p p' : Nat}
    (h_layer : layer < 16) (h_layer' : layer' < 16)
    (h_ht : ht < 16) (h_ht' : ht' < 16)
    (h_p : p < 4096) (h_p' : p' < 4096)
    {tree tree' : BitVec 64} {left left' right right' : NodeM}
    (h : reqXmssNode layer ht p tree left right = reqXmssNode layer' ht' p' tree' left' right') :
    layer = layer' ∧ ht = ht' ∧ p = p' ∧ tree = tree' ∧ left = left' ∧ right = right' := by
  have hw := qBlock1_words h
  have hHeader := congrArg BitVec.toNat hw.1
  simp only [w0XmssNode, BitVec.toNat_ofNat] at hHeader
  exact ⟨by omega,
    by omega,
    by omega,
    hw.2.1,
    packNodeM_injective (Prod.ext hw.2.2.1 hw.2.2.2.1),
    packNodeM_injective (Prod.ext hw.2.2.2.2.1 hw.2.2.2.2.2.1)⟩

theorem reqWotsDigest_injective {layer layer' lf lf' ctr ctr' : Nat}
    (h_layer : layer < 16) (h_layer' : layer' < 16)
    (h_lf : lf < 4096) (h_lf' : lf' < 4096)
    (h_ctr : ctr < 16777216) (h_ctr' : ctr' < 16777216)
    {tree tree' : BitVec 64} {root root' : BitVec 256}
    (h : reqWotsDigest layer lf ctr tree root = reqWotsDigest layer' lf' ctr' tree' root') :
    layer = layer' ∧ lf = lf' ∧ ctr = ctr' ∧ tree = tree' ∧ root = root' := by
  have hw := qBlock1_words h
  have hHeader := congrArg BitVec.toNat hw.1
  simp only [w0WotsDigest, BitVec.toNat_ofNat] at hHeader
  exact ⟨by omega,
    by omega,
    by omega,
    hw.2.1,
    message_eq_of_words hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2.1⟩

theorem reqPrfBgs_injective {ri ri' ow ow' lf lf' : Nat}
    (h_ri : ri < 16) (h_ri' : ri' < 16)
    (h_ow : ow < 256) (h_ow' : ow' < 256)
    (h_lf : lf < 16) (h_lf' : lf' < 16)
    {tree tree' : BitVec 64} {seed seed' : Node}
    (h : reqPrfBgs ri ow lf tree seed = reqPrfBgs ri' ow' lf' tree' seed') :
    ri = ri' ∧ ow = ow' ∧ lf = lf' ∧ tree = tree' ∧ seed = seed' := by
  have hw := qBlock1_words h
  have hHeader := congrArg BitVec.toNat hw.1
  simp only [w0PrfBgs, BitVec.toNat_ofNat] at hHeader
  exact ⟨by omega,
    by omega,
    by omega,
    hw.2.1,
    Prod.ext hw.2.2.1 hw.2.2.2.1⟩

theorem reqPrfWotsPair_injective {layer layer' lf lf' pairIdx pairIdx' : Nat}
    (h_layer : layer < 16) (h_layer' : layer' < 16)
    (h_lf : lf < 4096) (h_lf' : lf' < 4096)
    (h_pairIdx : pairIdx < 256) (h_pairIdx' : pairIdx' < 256)
    {tree tree' : BitVec 64} {seed seed' : Node}
    (h : reqPrfWotsPair layer lf pairIdx tree seed = reqPrfWotsPair layer' lf' pairIdx' tree' seed') :
    layer = layer' ∧ lf = lf' ∧ pairIdx = pairIdx' ∧ tree = tree' ∧ seed = seed' := by
  have hw := qBlock1_words h
  have hHeader := congrArg BitVec.toNat hw.1
  simp only [w0PrfWotsPair, BitVec.toNat_ofNat] at hHeader
  exact ⟨by omega,
    by omega,
    by omega,
    hw.2.1,
    Prod.ext hw.2.2.1 hw.2.2.2.1⟩

theorem reqPrfWotsExt_injective {layer layer' lf lf' : Nat}
    (h_layer : layer < 16) (h_layer' : layer' < 16)
    (h_lf : lf < 4096) (h_lf' : lf' < 4096)
    {tree tree' : BitVec 64} {seed seed' : Node}
    (h : reqPrfWotsExt layer lf tree seed = reqPrfWotsExt layer' lf' tree' seed') :
    layer = layer' ∧ lf = lf' ∧ tree = tree' ∧ seed = seed' := by
  have hw := qBlock1_words h
  have hHeader := congrArg BitVec.toNat hw.1
  simp only [w0PrfWotsExt, BitVec.toNat_ofNat] at hHeader
  exact ⟨by omega, by omega, hw.2.1, Prod.ext hw.2.2.1 hw.2.2.2.1⟩

theorem reqPrfMsg_injective {s s' : Node} {m m' : Message}
    (h : reqPrfMsg s m = reqPrfMsg s' m') : s = s' ∧ m = m' := by
  have hw := qBlock1_words h
  exact ⟨Prod.ext hw.2.2.1 hw.2.2.2.1,
    message_eq_of_words hw.2.2.2.2.1 hw.2.2.2.2.2.1 hw.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2⟩

theorem reqHMsgFolded_injective {s s' : Salt} {m m' : Message}
    (h : reqHMsgFolded s m = reqHMsgFolded s' m') : s = s' ∧ m = m' := by
  have hw := qBlock1_words h
  have hHeader := congrArg BitVec.toNat hw.1
  simp only [w0HMsgFolded, BitVec.toNat_ofNat] at hHeader
  have := saltTop1_lt s
  have := saltTop1_lt s'
  exact ⟨salt_eq_of_parts hw.2.2.1 hw.2.2.2.1 (by omega),
    message_eq_of_words hw.2.2.2.2.1 hw.2.2.2.2.2.1 hw.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2⟩

set_option maxHeartbeats 1500000 in
/-- Injective for a fixed endpoint count. In the hypertree the layer determines the count. -/
theorem reqWotsCompress_injective (l : Nat) (hl : l ≤ 23)
    {layer layer' lf lf' : Nat} {tree tree' : BitVec 64} {xs ys : Fin l → NodeC}
    (ha : layer < 16) (hb : layer' < 16) (hc : lf < 4096) (hd : lf' < 4096)
    (ht : tree.toNat < 2 ^ 40) (ht' : tree'.toNat < 2 ^ 40)
    (h : reqWotsCompress l hl layer lf tree xs = reqWotsCompress l hl layer' lf' tree' ys) :
    layer = layer' ∧ lf = lf' ∧ tree = tree' ∧ xs = ys := by
  have hHeader := congrArg word0Of h
  simp only [reqWotsCompress, word0Of_qBlock6] at hHeader
  have hNat := congrArg BitVec.toNat hHeader
  simp only [w0WotsCompress, BitVec.toNat_ofNat] at hNat
  have eLayer : layer = layer' := by omega
  have eLeaf : lf = lf' := by omega
  have eTree : tree = tree' := BitVec.eq_of_toNat_eq (by omega)
  subst layer' lf' tree'
  exact ⟨rfl, rfl, rfl, qBlock6_payload_injective l hl _ h⟩

end ShrincsGolfCandidate.F139_2846.Requests

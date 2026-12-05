import ShrincsGolf
import Mathlib.Data.BitVec
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# V3 64-byte Random Oracle request framing, alternating 128/129-bit nodes, and domain separation

Every oracle query in V3 (`S = 2,932 B`, alternating 128/129-bit Chain BGS-CC + 4-layer WOTS+C,
`two_seeds` PRF packing, `1.5×` WOTS digest acceptance, `N3 = 419 PART`) is either a 1-block
(64 B, `n = 0`) or 6-block (384 B, `n = 5`) query.
Word 0 encodes `(tag, kind, metadata)`:
- `tag = word0.toNat % 4`:
  - `0`: public hash (`kind ∈ {1..9}`)
    - `1`: `BGS_GUARD`     (1 block, alternating 128/129b, `w6 = in.top`)
    - `2`: `BGS_LEAF`      (1 block, 129b×2 in, 128b out, `w6 = g.top, w7 = c.top`)
    - `3`: `BGS_EDGE`      (1 block, alternating 128/129b, `w6 = in.top`)
    - `4`: `BGS_MERGE`     (1 block, 129b×2 in, 128b out, `w6 = l.top, w7 = r.top`)
    - `5`: `BGS_TOP_MERGE` (1 block, 128b×2 in, 128b out)
    - `6`: `WOTS_STEP`     (1 block, alternating 128/129b, `w6 = in.top`)
    - `7`: `WOTS_COMPRESS` (6 blocks, `l ∈ {20, 21, 22}`, 129b×l in with `w46 = topMask`, 128b out)
    - `8`: `XMSS_NODE`     (1 block, 128b×2 in, 128b out)
    - `9`: `WOTS_DIGEST`   (1 block, 128b in, `ctr` in bits `[24..48]`)
  - `1`: `PRF_SECRET` (1 block, `kind ∈ {0 = BGS (2 leaves/call), 1 = WOTS (2 chains/call)}`, 2×128b out)
  - `2`: `PRF_MSG`    (1 block, `kind = 0`, 112b salt out)
  - `3`: `H_MSG`      (1 block, `kind = 0`, `ctr_fts` in bits `[8..33]`)
-/

namespace ShrincsGolfCandidate.V3.Requests

open ShrincsGolf BigOperators

/-- A 16-byte (128-bit) node represented as two 64-bit little-endian words `(lo, hi)`. -/
abbrev Node := BitVec 64 × BitVec 64

/-- A 129-bit chain node represented as `(lo64, hi64, top1)`. -/
abbrev Node129 := BitVec 64 × BitVec 64 × BitVec 1

/-- Project a 129-bit node to its low 128 bits. -/
def node129To128 (n : Node129) : Node := (n.1, n.2.1)

/-- Lift a 128-bit node to a 129-bit node with zero top bit. -/
def node128To129 (n : Node) : Node129 := (n.1, n.2, 0#1)

/-- Embed a 1-bit top flag as a 64-bit little-endian word (`0#64` or `1#64`). -/
def topBit64 (b : BitVec 1) : BitVec 64 := BitVec.ofNat 64 b.toNat

theorem topBit64_toNat (b : BitVec 1) : (topBit64 b).toNat = b.toNat := by
  simp only [topBit64, BitVec.toNat_ofNat]
  have hb : b.toNat < 2 := b.isLt
  omega

theorem topBit64_injective : Function.Injective topBit64 := by
  intro a b h
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat h
  simpa only [topBit64_toNat] using this

/-- Pack `l ≤ 22` 1-bit top flags into a 64-bit bitmask word (`w46` of `WOTS_COMPRESS`). -/
def wotsTopMask {l : Nat} (ends : Fin l → Node129) : BitVec 64 :=
  BitVec.ofNat 64 (∑ c : Fin l, (ends c).2.2.toNat * 2 ^ c.val)

private theorem sum_bits_lt (k : Nat) (f : Fin k → Nat) (hf : ∀ i, f i < 2) :
    (∑ i : Fin k, f i * 2 ^ i.val) < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have h2 : f (Fin.last k) ≤ 1 := Nat.lt_succ_iff.mp (hf (Fin.last k))
    have h3 : f (Fin.last k) * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ h2
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega

theorem wotsTopMask_getLsbD {l : Nat} (hl : l ≤ 22) (ends : Fin l → Node129) (c : Fin l) :
    (wotsTopMask ends).getLsbD c.val = (ends c).2.2.getLsbD 0 := by
  have hc64 : c.val < 64 := by omega
  have hlt : (∑ i : Fin l, (ends i).2.2.toNat * 2 ^ i.val) < 2 ^ l :=
    sum_bits_lt l (fun i => (ends i).2.2.toNat) (fun i => (ends i).2.2.isLt)
  have hlt64 : (∑ i : Fin l, (ends i).2.2.toNat * 2 ^ i.val) < 2 ^ 64 :=
    lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
  have hsplit :
      (∑ i : Fin l, (ends i).2.2.toNat * 2 ^ i.val) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin l => i.val < c.val), (ends i).2.2.toNat * 2 ^ i.val) +
      (ends c).2.2.toNat * 2 ^ c.val +
      (∑ i ∈ Finset.univ.filter (fun i : Fin l => c.val < i.val), (ends i).2.2.toNat * 2 ^ i.val) := by
    have hdisj1 : Disjoint (Finset.univ.filter (fun i : Fin l => i.val < c.val)) {c} := by
      simp [Finset.disjoint_singleton_right]
    have hdisj2 : Disjoint ((Finset.univ.filter (fun i : Fin l => i.val < c.val)) ∪ {c})
        (Finset.univ.filter (fun i : Fin l => c.val < i.val)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hx1 hx2
      rcases hx1 with hlt' | rfl <;> omega
    have hunion :
        ((Finset.univ.filter (fun i : Fin l => i.val < c.val)) ∪ {c}) ∪
        (Finset.univ.filter (fun i : Fin l => c.val < i.val)) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, iff_true]
      rcases lt_trichotomy x.val c.val with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Fin.ext h))
      · exact Or.inr h
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
  have hlow :
      (∑ i ∈ Finset.univ.filter (fun i : Fin l => i.val < c.val), (ends i).2.2.toNat * 2 ^ i.val) <
      2 ^ c.val := by
    have hbij :
        (∑ i ∈ Finset.univ.filter (fun i : Fin l => i.val < c.val), (ends i).2.2.toNat * 2 ^ i.val) =
        ∑ i : Fin c.val, (ends ⟨i.val, by omega⟩).2.2.toNat * 2 ^ i.val := by
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin c.val => x.val) h)
      · intro i _
        exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij]
    exact sum_bits_lt c.val (fun i => (ends ⟨i.val, by omega⟩).2.2.toNat) (fun i => (ends _).2.2.isLt)
  have hhigh :
      ∃ q, (∑ i ∈ Finset.univ.filter (fun i : Fin l => c.val < i.val), (ends i).2.2.toNat * 2 ^ i.val) =
        q * 2 ^ (c.val + 1) := by
    refine ⟨∑ i ∈ Finset.univ.filter (fun i : Fin l => c.val < i.val),
      (ends i).2.2.toNat * 2 ^ (i.val - (c.val + 1)), ?_⟩
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : c.val + 1 ≤ i.val := (Finset.mem_filter.mp hi).2
    rw [mul_assoc, ← pow_add]
    congr 2; omega
  obtain ⟨q, hq⟩ := hhigh
  rw [wotsTopMask, BitVec.getLsbD_ofNat, decide_eq_true hc64, Bool.true_and, Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [hsplit, hq]
  set lo := ∑ i ∈ Finset.univ.filter (fun i : Fin l => i.val < c.val), (ends i).2.2.toNat * 2 ^ i.val
  have hpow1 : 2 ^ (c.val + 1) = 2 * 2 ^ c.val := by rw [pow_succ, mul_comm]
  rw [hpow1]
  have hrew : lo + (ends c).2.2.toNat * 2 ^ c.val + q * (2 * 2 ^ c.val) =
      lo + ((ends c).2.2.toNat + q * 2) * 2 ^ c.val := by ring
  rw [hrew, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlow, Nat.zero_add]
  have hmod : ((ends c).2.2.toNat + q * 2) % 2 = (ends c).2.2.toNat % 2 := Nat.add_mul_mod_self_right _ _ _
  have hmod2 : (ends c).2.2.toNat % 2 = (ends c).2.2.toNat := Nat.mod_eq_of_lt (ends c).2.2.isLt
  have hbit : (ends c).2.2.getLsbD 0 = decide ((ends c).2.2.toNat = 1) := by
    rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    have hlt2 := (ends c).2.2.isLt
    have h01 : (ends c).2.2.toNat = 0 ∨ (ends c).2.2.toNat = 1 := by omega
    rcases h01 with h | h <;> simp [h]
  rw [hbit, Nat.and_comm, Nat.and_one_is_mod, hmod, hmod2]
  have hlt2 := (ends c).2.2.isLt
  have h01 : (ends c).2.2.toNat = 0 ∨ (ends c).2.2.toNat = 1 := by omega
  rcases h01 with h | h <;> simp [h]

/-- Pack a sequence of `m` 64-bit words into a `Bytes (8 * m)` little-endian bitvector. -/
def packWords (m : Nat) (f : Fin m → BitVec 64) : Bytes (8 * m) :=
  BitVec.ofNat (8 * (8 * m)) (∑ i : Fin m, (f i).toNat * 2 ^ (64 * i.val))

/-- Extract the `j`-th 64-bit little-endian word from `Bytes (8 * m)`. -/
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
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hx1 hx2
      rcases hx1 with hlt' | rfl <;> omega
    have hunion :
        ((Finset.univ.filter (fun i : Fin m => i.val < j.val)) ∪ {j}) ∪
        (Finset.univ.filter (fun i : Fin m => j.val < i.val)) = Finset.univ := by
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
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j.val), (f i).toNat * 2 ^ (64 * i.val)) <
      2 ^ (64 * j.val) := by
    have hbij :
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j.val), (f i).toNat * 2 ^ (64 * i.val)) =
        ∑ i : Fin j.val, (f ⟨i.val, by omega⟩).toNat * 2 ^ (64 * i.val) := by
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin j.val => x.val) h)
      · intro i _
        exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij]
    exact sum_words_lt j.val (fun i => f ⟨i.val, by omega⟩)
  have hhigh :
      ∃ q, (∑ i ∈ Finset.univ.filter (fun i : Fin m => j.val < i.val), (f i).toNat * 2 ^ (64 * i.val)) =
        q * 2 ^ (64 * (j.val + 1)) := by
    refine ⟨∑ i ∈ Finset.univ.filter (fun i : Fin m => j.val < i.val),
      (f i).toNat * 2 ^ (64 * (i.val - (j.val + 1))), ?_⟩
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : j.val + 1 ≤ i.val := (Finset.mem_filter.mp hi).2
    rw [mul_assoc, ← pow_add]
    congr 2; omega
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

/-- Construct a 6-block (384-byte) `Query` for `WOTS_COMPRESS` with `l ≤ 22` 129-bit endpoints (`w46 = topMask`). -/
def qBlock6 (l : Nat) (_hl : l ≤ 22) (w0 w1 : BitVec 64) (ends : Fin l → Node129) : Query :=
  ⟨5, packWords 48 fun i =>
    if _h0 : i.val = 0 then w0
    else if _h1 : i.val = 1 then w1
    else if h : i.val < 2 + 2 * l then
      let c : Fin l := ⟨(i.val - 2) / 2, by omega⟩
      if (i.val - 2) % 2 = 0 then (ends c).1 else (ends c).2.1
    else if i.val = 46 then wotsTopMask ends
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

theorem word0Of_qBlock6 (l : Nat) (hl : l ≤ 22) (w0 w1 : BitVec 64) (ends : Fin l → Node129) :
    word0Of (qBlock6 l hl w0 w1 ends) = w0 := by
  have h := unpackWord_packWords (m := 48) (fun i =>
    if _h0 : i.val = 0 then w0 else if _h1 : i.val = 1 then w1
    else if h : i.val < 2 + 2 * l then
      let c : Fin l := ⟨(i.val - 2) / 2, by omega⟩
      if (i.val - 2) % 2 = 0 then (ends c).1 else (ends c).2.1
    else if i.val = 46 then wotsTopMask ends
    else 0#64) ⟨0, by decide⟩
  simpa [word0Of, qBlock6, unpackWord] using h

/-! ### The 13 V3 Request Constructors -/

def w0BgsGuard (ri ow lf st : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (4 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (lf % 64) + 2 ^ 24 * (st % 16))

def w0BgsLeaf (ri ow lf : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (8 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (lf % 64))

def w0BgsEdge (ri ow d idx st : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (12 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (d % 8) + 2 ^ 21 * (idx % 128) + 2 ^ 28 * (st % 16))

def w0BgsMerge (ri ow d p : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (16 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (d % 8) + 2 ^ 21 * (p % 64))

def w0BgsTopMerge (lvl p : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (20 + 2 ^ 8 * (lvl % 16) + 2 ^ 12 * (p % 64))

def w0WotsStep (layer lf ch st : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (24 + 2 ^ 8 * (layer % 16) + 2 ^ 12 * (lf % 4096) + 2 ^ 24 * (ch % 256) + 2 ^ 32 * (st % 256))

def w0WotsCompress (layer lf : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (28 + 2 ^ 8 * (layer % 16) + 2 ^ 12 * (lf % 4096))

def w0XmssNode (layer ht p : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (32 + 2 ^ 8 * (layer % 16) + 2 ^ 12 * (ht % 16) + 2 ^ 16 * (p % 4096))

def w0WotsDigest (layer lf ctr : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (36 + 2 ^ 8 * (layer % 16) + 2 ^ 12 * (lf % 4096) + 2 ^ 24 * (ctr % 2 ^ 25))

def w0PrfBgs (ri ow lf : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (1 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (lf % 64))

def w0PrfWots (layer lf ch : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (5 + 2 ^ 8 * (layer % 16) + 2 ^ 12 * (lf % 4096) + 2 ^ 24 * (ch % 256))

def w0HMsg (ctrFts : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (3 + 2 ^ 8 * (ctrFts % 2 ^ 26))

def reqBgsGuard (ri ow lf st : Nat) (treeIdx : BitVec 64) (node : Node129) : Query :=
  qBlock1 (w0BgsGuard ri ow lf st) treeIdx node.1 node.2.1 0#64 0#64 (topBit64 node.2.2) 0#64

def reqBgsLeaf (ri ow lf : Nat) (treeIdx : BitVec 64) (guard child : Node129) : Query :=
  qBlock1 (w0BgsLeaf ri ow lf) treeIdx guard.1 guard.2.1 child.1 child.2.1
    (topBit64 guard.2.2) (topBit64 child.2.2)

def reqBgsEdge (ri ow d idx st : Nat) (treeIdx : BitVec 64) (node : Node129) : Query :=
  qBlock1 (w0BgsEdge ri ow d idx st) treeIdx node.1 node.2.1 0#64 0#64 (topBit64 node.2.2) 0#64

def reqBgsMerge (ri ow d p : Nat) (treeIdx : BitVec 64) (left right : Node129) : Query :=
  qBlock1 (w0BgsMerge ri ow d p) treeIdx left.1 left.2.1 right.1 right.2.1
    (topBit64 left.2.2) (topBit64 right.2.2)

def reqBgsTopMerge (lvl p : Nat) (treeIdx : BitVec 64) (left right : Node) : Query :=
  qBlock1 (w0BgsTopMerge lvl p) treeIdx left.1 left.2 right.1 right.2 0#64 0#64

def reqWotsStep (layer lf ch st : Nat) (htTree : BitVec 64) (node : Node129) : Query :=
  qBlock1 (w0WotsStep layer lf ch st) htTree node.1 node.2.1 0#64 0#64 (topBit64 node.2.2) 0#64

def reqWotsCompress (l : Nat) (hl : l ≤ 22) (layer lf : Nat) (htTree : BitVec 64) (ends : Fin l → Node129) : Query :=
  qBlock6 l hl (w0WotsCompress layer lf) htTree ends

def reqXmssNode (layer ht p : Nat) (htTree : BitVec 64) (left right : Node) : Query :=
  qBlock1 (w0XmssNode layer ht p) htTree left.1 left.2 right.1 right.2 0#64 0#64

def reqWotsDigest (layer lf ctr : Nat) (htTree : BitVec 64) (root : Node) : Query :=
  qBlock1 (w0WotsDigest layer lf ctr) htTree root.1 root.2 0#64 0#64 0#64 0#64

def reqPrfBgs (ri ow lf : Nat) (treeIdx : BitVec 64) (skSeed : Node) : Query :=
  qBlock1 (w0PrfBgs ri ow lf) treeIdx skSeed.1 skSeed.2 0#64 0#64 0#64 0#64

def reqPrfWots (layer lf ch : Nat) (htTree : BitVec 64) (skSeed : Node) : Query :=
  qBlock1 (w0PrfWots layer lf ch) htTree skSeed.1 skSeed.2 0#64 0#64 0#64 0#64

def reqPrfMsg (skPrf : Node) (msg : Message) : Query :=
  qBlock1 2#64 0#64 skPrf.1 skPrf.2
    (msg.extractLsb' 0 64) (msg.extractLsb' 64 64)
    (msg.extractLsb' 128 64) (msg.extractLsb' 192 64)

def reqHMsg (ctrFts : Nat) (r : Node) (msg : Message) : Query :=
  qBlock1 (w0HMsg ctrFts) 0#64 r.1 r.2
    (msg.extractLsb' 0 64) (msg.extractLsb' 64 64)
    (msg.extractLsb' 128 64) (msg.extractLsb' 192 64)

/-! ### Tag and Kind lemmas (immediate domain separation) -/

theorem tagOf_reqBgsGuard (ri ow lf st : Nat) (ta : BitVec 64) (n : Node129) :
    tagOf (reqBgsGuard ri ow lf st ta n) = 0 := by
  simp only [tagOf, reqBgsGuard, word0Of_qBlock1, w0BgsGuard, BitVec.toNat_ofNat]; omega

theorem tagOf_reqBgsLeaf (ri ow lf : Nat) (ta : BitVec 64) (g c : Node129) :
    tagOf (reqBgsLeaf ri ow lf ta g c) = 0 := by
  simp only [tagOf, reqBgsLeaf, word0Of_qBlock1, w0BgsLeaf, BitVec.toNat_ofNat]; omega

theorem tagOf_reqBgsEdge (ri ow d idx st : Nat) (ta : BitVec 64) (n : Node129) :
    tagOf (reqBgsEdge ri ow d idx st ta n) = 0 := by
  simp only [tagOf, reqBgsEdge, word0Of_qBlock1, w0BgsEdge, BitVec.toNat_ofNat]; omega

theorem tagOf_reqBgsMerge (ri ow d p : Nat) (ta : BitVec 64) (a b : Node129) :
    tagOf (reqBgsMerge ri ow d p ta a b) = 0 := by
  simp only [tagOf, reqBgsMerge, word0Of_qBlock1, w0BgsMerge, BitVec.toNat_ofNat]; omega

theorem tagOf_reqBgsTopMerge (lvl p : Nat) (ta : BitVec 64) (a b : Node) :
    tagOf (reqBgsTopMerge lvl p ta a b) = 0 := by
  simp only [tagOf, reqBgsTopMerge, word0Of_qBlock1, w0BgsTopMerge, BitVec.toNat_ofNat]; omega

theorem tagOf_reqWotsStep (ly lf ch st : Nat) (ta : BitVec 64) (n : Node129) :
    tagOf (reqWotsStep ly lf ch st ta n) = 0 := by
  simp only [tagOf, reqWotsStep, word0Of_qBlock1, w0WotsStep, BitVec.toNat_ofNat]; omega

theorem tagOf_reqWotsCompress (l : Nat) (hl : l ≤ 22) (ly lf : Nat) (ta : BitVec 64) (e : Fin l → Node129) :
    tagOf (reqWotsCompress l hl ly lf ta e) = 0 := by
  simp only [tagOf, reqWotsCompress, word0Of_qBlock6, w0WotsCompress, BitVec.toNat_ofNat]; omega

theorem tagOf_reqXmssNode (ly ht p : Nat) (ta : BitVec 64) (a b : Node) :
    tagOf (reqXmssNode ly ht p ta a b) = 0 := by
  simp only [tagOf, reqXmssNode, word0Of_qBlock1, w0XmssNode, BitVec.toNat_ofNat]; omega

theorem tagOf_reqWotsDigest (ly lf ctr : Nat) (ta : BitVec 64) (r : Node) :
    tagOf (reqWotsDigest ly lf ctr ta r) = 0 := by
  simp only [tagOf, reqWotsDigest, word0Of_qBlock1, w0WotsDigest, BitVec.toNat_ofNat]; omega

theorem tagOf_reqPrfBgs (ri ow lf : Nat) (ta : BitVec 64) (s : Node) :
    tagOf (reqPrfBgs ri ow lf ta s) = 1 := by
  simp only [tagOf, reqPrfBgs, word0Of_qBlock1, w0PrfBgs, BitVec.toNat_ofNat]; omega

theorem tagOf_reqPrfWots (ly lf ch : Nat) (ta : BitVec 64) (s : Node) :
    tagOf (reqPrfWots ly lf ch ta s) = 1 := by
  simp only [tagOf, reqPrfWots, word0Of_qBlock1, w0PrfWots, BitVec.toNat_ofNat]; omega

theorem tagOf_reqPrfMsg (sp : Node) (m : Message) :
    tagOf (reqPrfMsg sp m) = 2 := by
  simp [tagOf, reqPrfMsg, word0Of_qBlock1]

theorem tagOf_reqHMsg (ctr : Nat) (r : Node) (m : Message) :
    tagOf (reqHMsg ctr r m) = 3 := by
  simp only [tagOf, reqHMsg, word0Of_qBlock1, w0HMsg, BitVec.toNat_ofNat]; omega

theorem kindOf_reqBgsGuard (ri ow lf st : Nat) (ta : BitVec 64) (n : Node129) :
    kindOf (reqBgsGuard ri ow lf st ta n) = 1 := by
  simp only [kindOf, reqBgsGuard, word0Of_qBlock1, w0BgsGuard, BitVec.toNat_ofNat]; omega

theorem kindOf_reqBgsLeaf (ri ow lf : Nat) (ta : BitVec 64) (g c : Node129) :
    kindOf (reqBgsLeaf ri ow lf ta g c) = 2 := by
  simp only [kindOf, reqBgsLeaf, word0Of_qBlock1, w0BgsLeaf, BitVec.toNat_ofNat]; omega

theorem kindOf_reqBgsEdge (ri ow d idx st : Nat) (ta : BitVec 64) (n : Node129) :
    kindOf (reqBgsEdge ri ow d idx st ta n) = 3 := by
  simp only [kindOf, reqBgsEdge, word0Of_qBlock1, w0BgsEdge, BitVec.toNat_ofNat]; omega

theorem kindOf_reqBgsMerge (ri ow d p : Nat) (ta : BitVec 64) (a b : Node129) :
    kindOf (reqBgsMerge ri ow d p ta a b) = 4 := by
  simp only [kindOf, reqBgsMerge, word0Of_qBlock1, w0BgsMerge, BitVec.toNat_ofNat]; omega

theorem kindOf_reqBgsTopMerge (lvl p : Nat) (ta : BitVec 64) (a b : Node) :
    kindOf (reqBgsTopMerge lvl p ta a b) = 5 := by
  simp only [kindOf, reqBgsTopMerge, word0Of_qBlock1, w0BgsTopMerge, BitVec.toNat_ofNat]; omega

theorem kindOf_reqWotsStep (ly lf ch st : Nat) (ta : BitVec 64) (n : Node129) :
    kindOf (reqWotsStep ly lf ch st ta n) = 6 := by
  simp only [kindOf, reqWotsStep, word0Of_qBlock1, w0WotsStep, BitVec.toNat_ofNat]; omega

theorem kindOf_reqWotsCompress (l : Nat) (hl : l ≤ 22) (ly lf : Nat) (ta : BitVec 64) (e : Fin l → Node129) :
    kindOf (reqWotsCompress l hl ly lf ta e) = 7 := by
  simp only [kindOf, reqWotsCompress, word0Of_qBlock6, w0WotsCompress, BitVec.toNat_ofNat]; omega

theorem kindOf_reqXmssNode (ly ht p : Nat) (ta : BitVec 64) (a b : Node) :
    kindOf (reqXmssNode ly ht p ta a b) = 8 := by
  simp only [kindOf, reqXmssNode, word0Of_qBlock1, w0XmssNode, BitVec.toNat_ofNat]; omega

theorem kindOf_reqWotsDigest (ly lf ctr : Nat) (ta : BitVec 64) (r : Node) :
    kindOf (reqWotsDigest ly lf ctr ta r) = 9 := by
  simp only [kindOf, reqWotsDigest, word0Of_qBlock1, w0WotsDigest, BitVec.toNat_ofNat]; omega

theorem kindOf_reqPrfBgs (ri ow lf : Nat) (ta : BitVec 64) (s : Node) :
    kindOf (reqPrfBgs ri ow lf ta s) = 0 := by
  simp only [kindOf, reqPrfBgs, word0Of_qBlock1, w0PrfBgs, BitVec.toNat_ofNat]; omega

theorem kindOf_reqPrfWots (ly lf ch : Nat) (ta : BitVec 64) (s : Node) :
    kindOf (reqPrfWots ly lf ch ta s) = 1 := by
  simp only [kindOf, reqPrfWots, word0Of_qBlock1, w0PrfWots, BitVec.toNat_ofNat]; omega

/-- Extract low 128-bit `Node` from a 256-bit oracle answer (bits `0..127`). -/
def loNode (ans : BitVec 256) : Node :=
  (ans.extractLsb' 0 64, ans.extractLsb' 64 64)

/-- Extract high 128-bit `Node` from a 256-bit oracle answer (bits `128..255`), for `two_seeds` PRF packing. -/
def hiNode (ans : BitVec 256) : Node :=
  (ans.extractLsb' 128 64, ans.extractLsb' 192 64)

/-- The public per-message salt keeps the first 112 bits of the independent PRF response. -/
def saltNode (ans : BitVec 256) : Node :=
  ((loNode ans).1, ((loNode ans).2 <<< (16 : Nat)) >>> (16 : Nat))

/-- Extract low 129-bit `Node129` from a 256-bit oracle answer. -/
def loNode129 (ans : BitVec 256) : Node129 :=
  (ans.extractLsb' 0 64, ans.extractLsb' 64 64, ans.extractLsb' 128 1)

/-- Alternating 128/129-bit chain output node for destination step `nextSt`:
    wide (129-bit) if `nextSt` is odd, narrow (128-bit, top bit `0#1`) if `nextSt` is even. -/
def stepNode (nextSt : Nat) (ans : BitVec 256) : Node129 :=
  if nextSt % 2 = 1 then loNode129 ans else node128To129 (loNode ans)

theorem stepNode_top_even {nextSt : Nat} (h : nextSt % 2 = 0) (ans : BitVec 256) :
    (stepNode nextSt ans).2.2 = 0#1 := by
  simp [stepNode, node128To129, h]

theorem stepNode_odd {nextSt : Nat} (h : nextSt % 2 = 1) (ans : BitVec 256) :
    stepNode nextSt ans = loNode129 ans := by
  simp [stepNode, h]

end ShrincsGolfCandidate.V3.Requests

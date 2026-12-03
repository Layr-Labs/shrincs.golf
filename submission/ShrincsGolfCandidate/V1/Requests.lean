import ShrincsGolf
import Mathlib.Data.BitVec
import Mathlib.Tactic

/-!
# V1 64-byte Random Oracle request framing, disjointness, and injectivity

Every oracle query in V1 is a sequence of `8 * (n + 1)` 64-bit little-endian words.
Word 0 encodes `(tag, kind, metadata)`:
- `tag = word0.toNat % 4`:
  - `0`: public hash (`kind ∈ {1..7}`)
  - `1`: `PRF_SECRET` (`kind = 0`)
  - `2`: `PRF_MSG` (`kind = 0`)
  - `3`: `H_MSG` (`kind = 0`)
-/

namespace ShrincsGolfCandidate.V1.Requests

open ShrincsGolf

/-- A 16-byte node represented as two 64-bit little-endian words `(lo, hi)`. -/
abbrev Node := BitVec 64 × BitVec 64

/-- Pack a list of 64-bit words into a `Bytes (8 * m)` little-endian bitvector. -/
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
  -- Split sum into i < j, i = j, i > j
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

/-- Construct a 3-block (192-byte) `Query` for `FORS_COMPRESS`. -/
def qBlock3 (w0 w1 : BitVec 64) (roots : Fin 9 → Node) : Query :=
  ⟨2, packWords 24 fun i =>
    if i.val = 0 then w0
    else if i.val = 1 then w1
    else if h : i.val < 20 then
      let k : Fin 9 := ⟨(i.val - 2) / 2, by omega⟩
      if (i.val - 2) % 2 = 0 then (roots k).1 else (roots k).2
    else 0#64⟩

/-- Construct a 6-block (384-byte) `Query` for `WOTS_COMPRESS`. -/
def qBlock6 (w0 w1 : BitVec 64) (ends : Fin 22 → Node) : Query :=
  ⟨5, packWords 48 fun i =>
    if i.val = 0 then w0
    else if i.val = 1 then w1
    else if h : i.val < 46 then
      let c : Fin 22 := ⟨(i.val - 2) / 2, by omega⟩
      if (i.val - 2) % 2 = 0 then (ends c).1 else (ends c).2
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

theorem word0Of_qBlock3 (w0 w1 : BitVec 64) (roots : Fin 9 → Node) :
    word0Of (qBlock3 w0 w1 roots) = w0 := by
  have h := unpackWord_packWords (m := 24) (fun i =>
    if i.val = 0 then w0 else if i.val = 1 then w1
    else if h : i.val < 20 then
      let k : Fin 9 := ⟨(i.val - 2) / 2, by omega⟩
      if (i.val - 2) % 2 = 0 then (roots k).1 else (roots k).2
    else 0#64) ⟨0, by decide⟩
  simpa [word0Of, qBlock3, unpackWord] using h

theorem word0Of_qBlock6 (w0 w1 : BitVec 64) (ends : Fin 22 → Node) :
    word0Of (qBlock6 w0 w1 ends) = w0 := by
  have h := unpackWord_packWords (m := 48) (fun i =>
    if i.val = 0 then w0 else if i.val = 1 then w1
    else if h : i.val < 46 then
      let c : Fin 22 := ⟨(i.val - 2) / 2, by omega⟩
      if (i.val - 2) % 2 = 0 then (ends c).1 else (ends c).2
    else 0#64) ⟨0, by decide⟩
  simpa [word0Of, qBlock6, unpackWord] using h

/-! ### The 10 V1 Request Constructors -/

def w0Hdr (tag kind f1 f2 f3 f4 : Nat) : BitVec 64 :=
  BitVec.ofNat 64
    ((tag % 4) + 4 * (kind % 64) + 2 ^ 8 * (f1 % 256) +
     2 ^ 16 * (f2 % 256) + 2 ^ 24 * (f3 % 256) + 2 ^ 32 * (f4 % 65536))

def w0PrfSecret (subkind layerOrK pairIdx : Nat) : BitVec 64 :=
  BitVec.ofNat 64
    (1 + 2 ^ 8 * (subkind % 256) + 2 ^ 16 * (layerOrK % 256) + 2 ^ 24 * (pairIdx % 2 ^ 32))

def w0ForsLeaf (k leafIdx : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (20 + 2 ^ 8 * (k % 256) + 2 ^ 16 * (leafIdx % 65536))

def w0ForsNode (k height nodeIdx : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (24 + 2 ^ 8 * (k % 256) + 2 ^ 16 * (height % 256) + 2 ^ 24 * (nodeIdx % 65536))

def reqPrfSecret (subkind layerOrK pairIdx : Nat) (treeAddr : BitVec 64) (skSeed : Node) : Query :=
  qBlock1 (w0PrfSecret subkind layerOrK pairIdx) treeAddr skSeed.1 skSeed.2 0#64 0#64 0#64 0#64

def reqPrfMsg (skPrf : Node) (msg : Message) : Query :=
  qBlock1 2#64 0#64 skPrf.1 skPrf.2
    (msg.extractLsb' 0 64) (msg.extractLsb' 64 64)
    (msg.extractLsb' 128 64) (msg.extractLsb' 192 64)

def reqHMsg (r : Node) (msg : Message) : Query :=
  qBlock1 3#64 0#64 r.1 r.2
    (msg.extractLsb' 0 64) (msg.extractLsb' 64 64)
    (msg.extractLsb' 128 64) (msg.extractLsb' 192 64)

def reqWotsChain (layer leaf chain step : Nat) (treeAddr : BitVec 64) (node : Node) : Query :=
  qBlock1 (w0Hdr 0 1 layer leaf chain step) treeAddr node.1 node.2 0#64 0#64 0#64 0#64

def reqWotsCompress (layer leaf : Nat) (treeAddr : BitVec 64) (ends : Fin 22 → Node) : Query :=
  qBlock6 (w0Hdr 0 2 layer leaf 0 0) treeAddr ends

def reqWotsGrind (layer leaf ctr : Nat) (treeAddr : BitVec 64) (childRoot : Node) : Query :=
  qBlock1 (w0Hdr 0 3 layer leaf 0 ctr) treeAddr childRoot.1 childRoot.2 0#64 0#64 0#64 0#64

def reqXmssNode (layer height nodeIdx : Nat) (treeAddr : BitVec 64) (left right : Node) : Query :=
  qBlock1 (w0Hdr 0 4 layer height nodeIdx 0) treeAddr left.1 left.2 right.1 right.2 0#64 0#64

def reqForsLeaf (k leafIdx : Nat) (treeAddr : BitVec 64) (skLeaf : Node) : Query :=
  qBlock1 (w0ForsLeaf k leafIdx) treeAddr skLeaf.1 skLeaf.2 0#64 0#64 0#64 0#64

def reqForsNode (k height nodeIdx : Nat) (treeAddr : BitVec 64) (left right : Node) : Query :=
  qBlock1 (w0ForsNode k height nodeIdx) treeAddr left.1 left.2 right.1 right.2 0#64 0#64

def reqForsCompress (treeAddr : BitVec 64) (roots : Fin 9 → Node) : Query :=
  qBlock3 28#64 treeAddr roots

/-! ### Tag and Kind lemmas (immediate domain separation) -/

theorem tagOf_reqPrfSecret (sk lk pi : Nat) (ta : BitVec 64) (s : Node) :
    tagOf (reqPrfSecret sk lk pi ta s) = 1 := by
  simp only [tagOf, reqPrfSecret, word0Of_qBlock1, w0PrfSecret, BitVec.toNat_ofNat]
  omega

theorem tagOf_reqPrfMsg (sp : Node) (m : Message) : tagOf (reqPrfMsg sp m) = 2 := by
  simp [tagOf, reqPrfMsg, word0Of_qBlock1]

theorem tagOf_reqHMsg (r : Node) (m : Message) : tagOf (reqHMsg r m) = 3 := by
  simp [tagOf, reqHMsg, word0Of_qBlock1]

theorem tagOf_reqWotsChain (l lf c st : Nat) (ta : BitVec 64) (n : Node) :
    tagOf (reqWotsChain l lf c st ta n) = 0 := by
  simp only [tagOf, reqWotsChain, word0Of_qBlock1, w0Hdr, BitVec.toNat_ofNat]; omega

theorem tagOf_reqWotsCompress (l lf : Nat) (ta : BitVec 64) (e : Fin 22 → Node) :
    tagOf (reqWotsCompress l lf ta e) = 0 := by
  simp only [tagOf, reqWotsCompress, word0Of_qBlock6, w0Hdr, BitVec.toNat_ofNat]; omega

theorem tagOf_reqWotsGrind (l lf ct : Nat) (ta : BitVec 64) (cr : Node) :
    tagOf (reqWotsGrind l lf ct ta cr) = 0 := by
  simp only [tagOf, reqWotsGrind, word0Of_qBlock1, w0Hdr, BitVec.toNat_ofNat]; omega

theorem tagOf_reqXmssNode (l h ni : Nat) (ta : BitVec 64) (a b : Node) :
    tagOf (reqXmssNode l h ni ta a b) = 0 := by
  simp only [tagOf, reqXmssNode, word0Of_qBlock1, w0Hdr, BitVec.toNat_ofNat]; omega

theorem tagOf_reqForsLeaf (k li : Nat) (ta : BitVec 64) (s : Node) :
    tagOf (reqForsLeaf k li ta s) = 0 := by
  simp only [tagOf, reqForsLeaf, word0Of_qBlock1, w0ForsLeaf, BitVec.toNat_ofNat]; omega

theorem tagOf_reqForsNode (k h ni : Nat) (ta : BitVec 64) (a b : Node) :
    tagOf (reqForsNode k h ni ta a b) = 0 := by
  simp only [tagOf, reqForsNode, word0Of_qBlock1, w0ForsNode, BitVec.toNat_ofNat]; omega

theorem tagOf_reqForsCompress (ta : BitVec 64) (rs : Fin 9 → Node) :
    tagOf (reqForsCompress ta rs) = 0 := by
  simp [tagOf, reqForsCompress, word0Of_qBlock3]

theorem kindOf_reqWotsChain (l lf c st : Nat) (ta : BitVec 64) (n : Node) :
    kindOf (reqWotsChain l lf c st ta n) = 1 := by
  simp only [kindOf, reqWotsChain, word0Of_qBlock1, w0Hdr, BitVec.toNat_ofNat]; omega

theorem kindOf_reqWotsCompress (l lf : Nat) (ta : BitVec 64) (e : Fin 22 → Node) :
    kindOf (reqWotsCompress l lf ta e) = 2 := by
  simp only [kindOf, reqWotsCompress, word0Of_qBlock6, w0Hdr, BitVec.toNat_ofNat]; omega

theorem kindOf_reqWotsGrind (l lf ct : Nat) (ta : BitVec 64) (cr : Node) :
    kindOf (reqWotsGrind l lf ct ta cr) = 3 := by
  simp only [kindOf, reqWotsGrind, word0Of_qBlock1, w0Hdr, BitVec.toNat_ofNat]; omega

theorem kindOf_reqXmssNode (l h ni : Nat) (ta : BitVec 64) (a b : Node) :
    kindOf (reqXmssNode l h ni ta a b) = 4 := by
  simp only [kindOf, reqXmssNode, word0Of_qBlock1, w0Hdr, BitVec.toNat_ofNat]; omega

theorem kindOf_reqForsLeaf (k li : Nat) (ta : BitVec 64) (s : Node) :
    kindOf (reqForsLeaf k li ta s) = 5 := by
  simp only [kindOf, reqForsLeaf, word0Of_qBlock1, w0ForsLeaf, BitVec.toNat_ofNat]; omega

theorem kindOf_reqForsNode (k h ni : Nat) (ta : BitVec 64) (a b : Node) :
    kindOf (reqForsNode k h ni ta a b) = 6 := by
  simp only [kindOf, reqForsNode, word0Of_qBlock1, w0ForsNode, BitVec.toNat_ofNat]; omega

theorem kindOf_reqForsCompress (ta : BitVec 64) (rs : Fin 9 → Node) :
    kindOf (reqForsCompress ta rs) = 7 := by
  simp [kindOf, reqForsCompress, word0Of_qBlock3]

/-- Helper: extract 16-byte `Node` from low 128 bits of a 256-bit oracle answer. -/
def loNode (ans : BitVec 256) : Node :=
  (ans.extractLsb' 0 64, ans.extractLsb' 64 64)

/-- Helper: extract 16-byte `Node` from high 128 bits of a 256-bit oracle answer (2-in-1 PRF). -/
def hiNode (ans : BitVec 256) : Node :=
  (ans.extractLsb' 128 64, ans.extractLsb' 192 64)

end ShrincsGolfCandidate.V1.Requests

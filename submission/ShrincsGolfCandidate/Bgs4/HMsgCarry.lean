import ShrincsGolfCandidate.Bgs4.Codebook

/-!
Sixteen-bit H_MSG carry. Only answer bits [24,27) and [115,128) change.
The payload is taken from [105,121) of the *reduced* opposite height-8 top node.
The strict decoder is a permutation of the old decoder for each fixed pair.
The public decoder forgets the byte; its larger fibers are never used as the
strict acceptance probability.
-/
namespace ShrincsGolfCandidate.Bgs4.HMsgCarry

open ShrincsGolf ShrincsGolfCandidate.Bgs4 Codebook
open scoped BigOperators

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

abbrev TopPair := Bool → Node

def nodeByte (n : Node) : BitVec 16 := n.extractLsb' 105 16

/-- The half bit is bit 36 of the position, hence bit 63 of the answer. -/
def selectedByte (nodes : TopPair) (a : BitVec 256) : BitVec 16 :=
  nodeByte (nodes (!a.getLsbD 63))

def answerByte (a : BitVec 256) : BitVec 16 :=
  a.extractLsb' 115 13 ++ a.extractLsb' 24 3

def setByte (a : BitVec 256) (b : BitVec 16) : BitVec 256 :=
  a.extractLsb' 128 128 ++ (b.extractLsb' 3 13 ++
    (a.extractLsb' 27 88 ++ (b.extractLsb' 0 3 ++ a.extractLsb' 0 24)))

theorem answerByte_bit (a : BitVec 256) (i : Nat) (hi : i < 16) :
    (answerByte a).getLsbD i = if i < 3 then a.getLsbD (24+i) else a.getLsbD (112+i) := by
  simp only [answerByte,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb']
  by_cases h : i < 3
  · simp [h]
  · simp [h,show i-3 < 13 by omega,show 115+(i-3)=112+i by omega]

theorem setByte_bit (a : BitVec 256) (b : BitVec 16) (i : Nat) (hi : i < 256) :
    (setByte a b).getLsbD i =
      if i < 24 then a.getLsbD i
      else if i < 27 then b.getLsbD (i-24)
      else if i < 115 then a.getLsbD i
      else if i < 128 then b.getLsbD (i-112) else a.getLsbD i := by
  unfold setByte
  simp only [BitVec.getLsbD_append,BitVec.getLsbD_extractLsb']
  by_cases h0 : i < 24
  · simp [h0,show i < 27 by omega,show i < 115 by omega,show i < 128 by omega]
  · by_cases h1 : i < 27
    · simp [h0,h1,show i < 115 by omega,show i < 128 by omega,show i-24 < 3 by omega]
    · by_cases h2 : i < 115
      · simp [h0,h1,h2,show i < 128 by omega,show i-27 < 88 by omega,
          show 27+(i-27)=i by omega]
      · by_cases h3 : i < 128
        · simp [h0,h1,h2,h3,show i-115 < 13 by omega,show 3+(i-115)=i-112 by omega]
        · simp [h0,h1,h2,h3,show i-128 < 128 by omega,show 128+(i-128)=i by omega]

@[simp] theorem answerByte_setByte (a : BitVec 256) (b : BitVec 16) :
    answerByte (setByte a b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [answerByte_bit _ _ hi]
  by_cases h : i < 3
  · rw [if_pos h,setByte_bit _ _ _ (by omega)]
    simp [show ¬24+i < 24 by omega,show 24+i < 27 by omega]
  · rw [if_neg h,setByte_bit _ _ _ (by omega)]
    simp [show ¬112+i < 24 by omega,show ¬112+i < 27 by omega,
      show ¬112+i < 115 by omega,show 112+i < 128 by omega]

@[simp] theorem setByte_original (a : BitVec 256) : setByte a (answerByte a) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [setByte_bit _ _ _ hi]
  split_ifs with h0 h1 h2 h3
  · rfl
  · rw [answerByte_bit _ _ (by omega),if_pos (by omega)]
    congr 1; omega
  · rfl
  · rw [answerByte_bit _ _ (by omega),if_neg (by omega)]
    congr 1; omega
  · rfl

@[simp] theorem setByte_setByte (a : BitVec 256) (b c : BitVec 16) :
    setByte (setByte a b) c = setByte a c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [setByte_bit _ _ _ hi]
  split_ifs <;> rfl

@[simp] theorem selectedByte_setByte (nodes : TopPair) (a : BitVec 256) (b : BitVec 16) :
    selectedByte nodes (setByte a b) = selectedByte nodes a := by
  unfold selectedByte
  rw [setByte_bit _ _ 63 (by decide)]
  rfl

theorem extract_setByte (a : BitVec 256) (b : BitVec 16) (start len : Nat)
    (hbound : start + len ≤ 256)
    (hout : start + len ≤ 24 ∨ (27 ≤ start ∧ start+len ≤ 115) ∨ 128 ≤ start) :
    (setByte a b).extractLsb' start len = a.extractLsb' start len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and]
  rw [setByte_bit _ _ _ (by omega)]
  rcases hout with h | ⟨h0,h1⟩ | h
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega),if_neg (by omega),if_pos (by omega)]
  · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

@[simp] theorem extractPos_setByte (a : BitVec 256) (b : BitVec 16) :
    extractPos (setByte a b) = extractPos a :=
  extract_setByte a b 27 37 (by decide) (Or.inr (Or.inl (by decide)))

@[simp] theorem extractLeaf_setByte (a : BitVec 256) (b : BitVec 16) (s : Fin BGS_R) :
    extractLeaf (setByte a b) s = extractLeaf a s := by
  have hs : s.val < 8 := s.isLt
  apply Fin.ext
  change ((setByte a b).extractLsb' (64 + 6 * s.val) 6).toNat = (a.extractLsb' (64 + 6 * s.val) 6).toNat
  rw [extract_setByte _ _ _ _ (by omega) (Or.inr (Or.inl (by constructor <;> omega)))]

@[simp] theorem extractUIdx_setByte (a : BitVec 256) (b : BitVec 16) :
    extractUIdx (setByte a b) = extractUIdx a := by
  apply Fin.ext
  change ((setByte a b).extractLsb' 112 3).toNat = (a.extractLsb' 112 3).toNat
  rw [extract_setByte _ _ _ _ (by decide) (Or.inr (Or.inl (by decide)))]

@[simp] theorem hMsgW2_setByte (a : BitVec 256) (b : BitVec 16) :
    hMsgW2 (setByte a b) = hMsgW2 a :=
  extract_setByte a b 128 64 (by decide) (Or.inr (Or.inr (by decide)))

@[simp] theorem hMsgW3_setByte (a : BitVec 256) (b : BitVec 16) :
    hMsgW3 (setByte a b) = hMsgW3 a :=
  extract_setByte a b 192 64 (by decide) (Or.inr (Or.inr (by decide)))

@[simp] theorem extractRank_setByte (a : BitVec 256) (b : BitVec 16) (s : Fin BGS_R) :
    extractRank (setByte a b) s = extractRank a s := by
  simp only [extractRank,hMsgW2_setByte,hMsgW3_setByte]

/-- This selection-indexed XOR is an involution on the entire answer space,
including answers whose positions are outside POS_LIMIT. -/
def twist (nodes : TopPair) (a : BitVec 256) : BitVec 256 :=
  setByte a (answerByte a ^^^ selectedByte nodes a)

@[simp] theorem twist_twist (nodes : TopPair) (a : BitVec 256) :
    twist nodes (twist nodes a) = a := by
  simp [twist, BitVec.xor_assoc]

def twistEquiv (nodes : TopPair) : BitVec 256 ≃ BitVec 256 where
  toFun := twist nodes
  invFun := twist nodes
  left_inv := twist_twist nodes
  right_inv := twist_twist nodes

def strict (nodes : TopPair) (a : BitVec 256) : Option GoodDigest :=
  decodeHMsg (twist nodes a)

def weak (a : BitVec 256) : Option GoodDigest := decodeHMsg (setByte a 0)

/-- Accepted old answers have zero in all sixteen gate payload bits. -/
theorem answerByte_eq_zero_of_decode {a : BitVec 256} {gd : GoodDigest}
    (ha : decodeHMsg a = some gd) : answerByte a = 0 := by
  have hg : gate40 a < T_GATE := by
    unfold decodeHMsg at ha
    split at ha
    · rename_i h; exact h.1
    · contradiction
  have ht : T_GATE < 2^24 := by decide
  have hg' : (extractGateHi a).toNat = 0 := by
    unfold gate40 at hg; omega
  have hz : extractGateHi a = 0 := BitVec.eq_of_toNat_eq hg'
  have hlo : (a.extractLsb' 0 27).toNat < 2^24 := by
    unfold gate40 at hg; omega
  have hl : (a.extractLsb' 24 3) = 0 := by
    have he : a.extractLsb' 24 3 = (a.extractLsb' 0 27).extractLsb' 24 3 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_extractLsb',hi,show 24+i < 27 by omega]
    rw [he]
    apply BitVec.eq_of_toNat_eq
    have hlo' : a.toNat % 134217728 < 16777216 := by
      simpa [BitVec.extractLsb',BitVec.toNat_ofNat] using hlo
    simp [BitVec.extractLsb',BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt hlo']
  change extractGateHi a ++ a.extractLsb' 24 3 = 0
  rw [hz,hl]
  rfl

theorem strict_some_iff (nodes : TopPair) (a : BitVec 256) (gd : GoodDigest) :
    strict nodes a = some gd ↔ weak a = some gd ∧ answerByte a = selectedByte nodes a := by
  constructor
  · intro h
    have hz := answerByte_eq_zero_of_decode h
    have hb : answerByte a = selectedByte nodes a := by
      simpa [twist, BitVec.xor_eq_zero_iff] using hz
    constructor
    · simpa [strict, twist, hb, weak] using h
    · exact hb
  · rintro ⟨hw, hb⟩
    simpa [strict, twist, hb, weak] using hw

/-- Exact fixed-key transport of the accepted-answer equivalence. -/
def strictAcceptedEquiv (nodes : TopPair) :
    {a : BitVec 256 // (strict nodes a).isSome = true} ≃
      {a : BitVec 256 // (decodeHMsg a).isSome = true} where
  toFun a := ⟨twist nodes a.1, a.2⟩
  invFun a := ⟨twist nodes a.1, by simpa [strict] using a.2⟩
  left_inv a := Subtype.ext (twist_twist nodes a.1)
  right_inv a := Subtype.ext (twist_twist nodes a.1)

def strictDigestEquiv (nodes : TopPair) :
    {a : BitVec 256 // (strict nodes a).isSome = true} ≃ GoodDigest × HMsgFiber :=
  (strictAcceptedEquiv nodes).trans decodeHMsgEquiv

theorem card_strict_fiber (nodes : TopPair) (gd : GoodDigest) :
    (Finset.univ.filter (fun a : BitVec 256 => strict nodes a = some gd)).card = HMSG_MULT := by
  rw [← card_decodeHMsg_fiber gd, ← Fintype.card_subtype, ← Fintype.card_subtype]
  apply Fintype.card_congr
  exact {
    toFun := fun a => ⟨twist nodes a.1, a.2⟩
    invFun := fun a => ⟨twist nodes a.1, by simpa [strict] using a.2⟩
    left_inv := fun a => Subtype.ext (twist_twist nodes a.1)
    right_inv := fun a => Subtype.ext (twist_twist nodes a.1) }

theorem sum_strict_eq {α : Type*} [AddCommMonoid α] (nodes : TopPair) (g : GoodDigest → α)
    [instBV : Fintype (BitVec 256)] [instGD : Fintype GoodDigest] :
    (∑ a : BitVec 256, match strict nodes a with | some gd => g gd | none => 0) =
      HMSG_MULT • ∑ gd : GoodDigest, g gd := by
  calc
    _ = ∑ a : BitVec 256, match decodeHMsg a with | some gd => g gd | none => 0 := by
      refine Finset.sum_bij (fun a _ => twist nodes a) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro a _ b _ h
        exact (twistEquiv nodes).injective h
      · intro b _
        exact ⟨twist nodes b, Finset.mem_univ _, twist_twist nodes b⟩
      · intro a _
        rfl
    _ = _ := @sum_decodeHMsg_eq α _ g instBV instGD

end ShrincsGolfCandidate.Bgs4.HMsgCarry

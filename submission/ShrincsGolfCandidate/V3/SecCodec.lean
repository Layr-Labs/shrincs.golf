import ShrincsGolfCandidate.V3.Spec
import ShrincsGolfCandidate.V3.BlindCore

namespace ShrincsGolfCandidate.V3.SecCodec

open ShrincsGolf Requests Spec BlindCore

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-- Recover any word of a one-block request. -/
def firstBlockWord (q : Query) (j : Fin 8) : BitVec 64 :=
  q.2.extractLsb' (64 * j.val) 64

theorem firstBlockWord_qBlock1 (a b c d e f g h : BitVec 64) (j : Fin 8) :
    firstBlockWord (qBlock1 a b c d e f g h) j = ![a,b,c,d,e,f,g,h] j := by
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

theorem hMsg_randomizer (ctr : Nat) (r : Node) (msg : Message) :
    queryNode (reqHMsg ctr r msg) 2 = r := by
  exact queryNode_qBlock1_2 _ _ r
    (msg.extractLsb' 0 64, msg.extractLsb' 64 64)
    (msg.extractLsb' 128 64, msg.extractLsb' 192 64)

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

theorem hMsg_input_injective {ctr ctr' : Nat} {r r' : Node} {m m' : Message}
    (h : reqHMsg ctr r m = reqHMsg ctr' r' m') :
    ctr % 2 ^ 25 = ctr' % 2 ^ 25 ∧ r = r' ∧ m = m' := by
  have hw := qBlock1_words h
  refine ⟨?_, Prod.ext hw.2.2.1 hw.2.2.2.1,
    message_eq_of_words hw.2.2.2.2.1 hw.2.2.2.2.2.1 hw.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2⟩
  have hv := congrArg BitVec.toNat hw.1
  have headerNat (c : Nat) : (w0HMsg c).toNat = 3 + 2 ^ 8 * (c % 2 ^ 25) := by
    rw [w0HMsg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have small : 3 + 2 ^ 8 * (c % 2 ^ 25) < 2 ^ 34 := by
      have := Nat.mod_lt c (by decide : 0 < 2 ^ 25)
      omega
    exact small.trans (by decide)
  rw [headerNat, headerNat] at hv
  omega

theorem qBlock6_nodes (l : Nat) (hl : l ≤ 22) (a b : BitVec 64)
    (ends : Fin l → Node129) (j : Fin l) :
    queryNode (qBlock6 l hl a b ends) (2 + 2 * j.val) = node129To128 (ends j) := by
  let words (i : Fin 48) : BitVec 64 :=
    if h0 : i.val = 0 then a
    else if h1 : i.val = 1 then b
    else if hi : i.val < 2 + 2 * l then
      let k : Fin l := ⟨(i.val - 2) / 2, by omega⟩
      if (i.val - 2) % 2 = 0 then (ends k).1 else (ends k).2.1.zeroExtend 64
    else if i.val = 46 then wotsTopMask ends
    else 0#64
  change (unpackWord (packWords 48 words) ⟨2 + 2 * j.val, by omega⟩,
    unpackWord (packWords 48 words) ⟨2 + 2 * j.val + 1, by omega⟩) = node129To128 (ends j)
  have index : (⟨2 + 2 * j.val + 1, by omega⟩ : Fin 48) =
      ⟨3 + 2 * j.val, by omega⟩ := Fin.ext (by dsimp only; omega)
  rw [index]
  rw [unpackWord_packWords, unpackWord_packWords]
  have ha : 2 + 2 * j.val < 2 + 2 * l := by omega
  have hb : 3 + 2 * j.val < 2 + 2 * l := by omega
  have ja : (⟨(2 + 2 * j.val - 2) / 2, by omega⟩ : Fin l) = j :=
    Fin.ext (by dsimp only; omega)
  have jb : (⟨(3 + 2 * j.val - 2) / 2, by omega⟩ : Fin l) = j :=
    Fin.ext (by dsimp only; omega)
  simp only [words, show 2 + 2 * j.val ≠ 0 by omega, show 2 + 2 * j.val ≠ 1 by omega,
    show 3 + 2 * j.val ≠ 0 by omega, show 3 + 2 * j.val ≠ 1 by omega,
    ha, hb, ↓reduceIte, ↓reduceDIte, show (2 + 2 * j.val - 2) % 2 = 0 by omega,
    show (3 + 2 * j.val - 2) % 2 ≠ 0 by omega, ja, jb, node129To128]

theorem wotsCompress_payload_injective (l : Nat) (hl : l ≤ 22) (layer leaf : Nat)
    (tree : BitVec 64) : Function.Injective (reqWotsCompress l hl layer leaf tree) := by
  intro xs ys he
  funext j
  have low := congrArg (fun q => queryNode q (2 + 2 * j.val)) he
  simp only [reqWotsCompress, qBlock6_nodes] at low
  have mask (f : Fin l → Node129) :
      (reqWotsCompress l hl layer leaf tree f).2.extractLsb' (64 * 46) 64 = wotsTopMask f := by
    unfold reqWotsCompress qBlock6
    change unpackWord _ (46 : Fin 48) = _
    rw [unpackWord_packWords]
    have bound : ¬46 < 2 + 2 * l := by omega
    simp [bound]
  have high := congrArg (fun q : Query => q.2.extractLsb' (64 * 46) 64) he
  simp only [mask] at high
  have tr := congrArg (fun w : BitVec 64 => (w.toNat / 4 ^ j.val) % 4) high
  simp only [wotsTopMask_trit hl] at tr
  have top : (xs j).2.2 = (ys j).2.2 := Fin.ext tr
  have lo : (xs j).1 = (ys j).1 := congrArg (fun n : Node => n.1) low
  have hi64 : (xs j).2.1.zeroExtend 64 = (ys j).2.1.zeroExtend 64 :=
    congrArg (fun n : Node => n.2) low
  have hi : (xs j).2.1 = (ys j).2.1 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hlt
    have := congrArg (fun w : BitVec 64 => w.getLsbD i) hi64
    simpa [BitVec.zeroExtend, BitVec.getLsbD_setWidth, hlt, show i < 64 by omega] using this
  exact Prod.ext lo (Prod.ext hi top)


abbrev encodeNode : Node → BitVec 128 := packNode16
abbrev decodeNode : BitVec 128 → Node := unpackNode16

def encodeNode129 (x : Node129) : BlindCore.NodeM :=
  ((x.2.1 ++ x.1).cast (by decide), x.2.2)

def decodeNode129 (x : BlindCore.NodeM) : Node129 :=
  (x.1.extractLsb' 0 64, x.1.extractLsb' 64 63, x.2)

@[simp] theorem encodeNode129_low (x : Node129) :
    (encodeNode129 x).1.zeroExtend 128 = encodeNode (node129To128 x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [encodeNode129, encodeNode, packNode16, node129To128,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_cast, BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · simp [h64, hi]
  · by_cases h127 : i < 127
    · simp [h64, hi, show i - 64 < 64 by omega, show i - 64 < 63 by omega]
    · have hi127 : i = 127 := by omega
      subst hi127
      simp

@[simp] theorem decodeNode129_encodeNode129 (x : Node129) :
    decodeNode129 (encodeNode129 x) = x := by
  rcases x with ⟨lo, hi, tr⟩
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · apply BitVec.eq_of_getLsbD_eq; intro i h64
    simp only [decodeNode129, encodeNode129, BitVec.getLsbD_extractLsb', h64, decide_true,
      Bool.true_and, Nat.zero_add, BitVec.getLsbD_cast, BitVec.getLsbD_append, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i h63
    simp only [decodeNode129, encodeNode129, BitVec.getLsbD_extractLsb', h63, decide_true,
      Bool.true_and, BitVec.getLsbD_cast, BitVec.getLsbD_append,
      show ¬ (64 + i < 64) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

theorem encodeNode129_injective : Function.Injective encodeNode129 :=
  Function.LeftInverse.injective decodeNode129_encodeNode129

theorem encodeNode_loNode (x : BitVec 256) : encodeNode (loNode x) = x.extractLsb' 0 128 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [encodeNode, packNode16, loNode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi]
  split <;> rename_i hh
  · simp [hh]
  · have hb : i - 64 < 64 := by omega
    have he : 64 + (i - 64) = i := by omega
    simp [hb, he]

theorem encodeNode129_loNode129 (x : BitVec 256) :
    encodeNode129 (loNode129 x) = BlindCore.wideProj x := by
  refine Prod.ext ?_ rfl
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encodeNode129, loNode129, BlindCore.wideProj, BitVec.getLsbD_cast,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h64 : i < 64
  · simp [h64]
  · simp [h64, show i - 64 < 63 by omega, show 64 + (i - 64) = i by omega]

theorem encodeNode_node129RootTo128 (x : Node129) :
    encodeNode (node129RootTo128 x) = (BitVec.ofNat 1 (x.2.2.val % 2) ++ (encodeNode129 x).1).cast (by decide) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encodeNode, packNode16, node129RootTo128, encodeNode129, BitVec.getLsbD_cast,
    BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_shiftLeft]
  by_cases h64 : i < 64
  · simp [h64, show i < 127 by omega]
  · by_cases h127 : i < 127
    · simp [h64, h127, show i - 64 < 64 by omega, show i - 64 < 63 by omega]
    · have hi127 : i = 127 := by omega
      subst hi127
      simp [show ¬ (127 < 64) by decide]
      have hcases : x.2.2.val % 2 = 0 ∨ x.2.2.val % 2 = 1 := by omega
      rcases hcases with h0 | h1
      · simp [h0]
      · simp [h1]

theorem encodeNode_node129RootTo128_loNode129 (x : BitVec 256) :
    encodeNode (node129RootTo128 (loNode129 x)) = BlindCore.rootProj x := by
  rw [encodeNode_node129RootTo128, encodeNode129_loNode129]
  rfl

theorem sibling_even {n : Nat} (h : n % 2 = 0) : n ^^^ 1 = n + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  cases i with
  | zero =>
    simp only [Nat.testBit_zero]
    have hn : (n + 1) % 2 = 1 := by omega
    simp [h, hn]
  | succ i =>
    have h1 : (1 : Nat).testBit (i + 1) = false := by rw [Nat.testBit_succ]; simp
    have hn : (n + 1) / 2 = n / 2 := by omega
    rw [h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ, hn]

theorem sibling_odd {n : Nat} (h : n % 2 = 1) : n ^^^ 1 = n - 1 := by
  have he : (n - 1) % 2 = 0 := by omega
  have hx := sibling_even he
  have hn : n - 1 + 1 = n := by omega
  rw [hn] at hx
  calc
    n ^^^ 1 = ((n - 1) ^^^ 1) ^^^ 1 := by rw [hx]
    _ = n - 1 := by rw [Nat.xor_assoc]; simp


theorem child_indices (i : Nat) :
    (if i % 2 = 0 then i else i ^^^ 1) = 2 * (i / 2) ∧
    (if i % 2 = 0 then i ^^^ 1 else i) = 2 * (i / 2) + 1 := by
  by_cases h : i % 2 = 0
  · simp only [h, if_true, sibling_even h]
    omega
  · simp only [h, if_false, sibling_odd (by omega : i % 2 = 1)]
    omega

end ShrincsGolfCandidate.V3.SecCodec

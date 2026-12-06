import ShrincsGolfCandidate.F139_2846.Spec

/-!
# F139_2846 Query & Node Injectivity Codecs for Security and Extraction

Provides lossless word-extraction and injectivity lemmas for every `F139_2846` oracle query
(1-block `qBlock1` and 8B-header 6-block `qBlock6` for `WOTS_COMPRESS`, `l ≤ 23`),
plus `NodeC`/`NodeM` codecs and Merkle sibling arithmetic.
-/

namespace ShrincsGolfCandidate.F139_2846.SecCodec

open ShrincsGolf
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

export Requests (queryWord firstBlockWord firstBlockWord_qBlock1 qBlock1_words queryNode
  queryNode_qBlock1_2 message_eq_of_words qBlock6_slot qBlock6_overflow qBlock6_payload_injective)

theorem hMsg_input_injective {s s' : Salt} {m m' : Message}
    (h : reqHMsgFolded s m = reqHMsgFolded s' m') : s = s' ∧ m = m' :=
  reqHMsgFolded_injective h

private def saltFromWords (lo hi : BitVec 64) (bit : Nat) : Salt :=
  (lo, BitVec.ofNat 57 (hi.toNat % 2 ^ 56 + 2 ^ 56 * bit),
    ⟨hi.toNat / 2 ^ 56 % 139, Nat.mod_lt _ (by decide)⟩)

private theorem saltFromWords_packed (s : Salt) :
    saltFromWords (saltLo s) (saltHi s) (saltTop1 s) = s := by
  rcases s with ⟨lo, hi, d⟩
  have hw : (saltHi (lo, hi, d)).toNat = hi.toNat % 2 ^ 56 + d.val * 2 ^ 56 := by
    simpa only [saltHi, nodeCWords, BitVec.extractLsb'_toNat, Nat.shiftRight_zero] using
      packNodeM_snd_toNat (lo, hi.extractLsb' 0 56, d)
  have hh := hi.isLt
  have hd := d.isLt
  have hhi : BitVec.ofNat 57 ((saltHi (lo, hi, d)).toNat % 2 ^ 56 + 2 ^ 56 * (hi.toNat / 2 ^ 56)) = hi := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, hw]
    omega
  have hradix : (saltHi (lo, hi, d)).toNat / 2 ^ 56 % 139 = d.val := by
    rw [hw]
    omega
  exact Prod.ext rfl (Prod.ext hhi (Fin.ext hradix))

/-- Read the two packed salt words and the extra bit in the folded message query header. -/
def hMsgSaltOf (q : Query) : Salt :=
  saltFromWords (queryWord q 2) (queryWord q 3) ((queryWord q 0).toNat / 256 % 2)

theorem hMsgSaltOf_reqHMsgFolded (s : Salt) (m : Message) :
    hMsgSaltOf (reqHMsgFolded s m) = s := by
  have h0 : queryWord (reqHMsgFolded s m) 0 = w0HMsgFolded (saltTop1 s) :=
    firstBlockWord_qBlock1 _ _ _ _ _ _ _ _ 0
  have h2 : queryWord (reqHMsgFolded s m) 2 = saltLo s :=
    firstBlockWord_qBlock1 _ _ _ _ _ _ _ _ 2
  have h3 : queryWord (reqHMsgFolded s m) 3 = saltHi s :=
    firstBlockWord_qBlock1 _ _ _ _ _ _ _ _ 3
  have ht := saltTop1_lt s
  have hb : (w0HMsgFolded (saltTop1 s)).toNat / 256 % 2 = saltTop1 s := by
    simp only [w0HMsgFolded, BitVec.toNat_ofNat]
    omega
  have hbit := (congrArg (fun z : BitVec 64 => z.toNat / 256 % 2) h0).trans hb
  have hword : (queryWord (reqHMsgFolded s m) 2, queryWord (reqHMsgFolded s m) 3) =
      (saltLo s, saltHi s) := Prod.ext h2 h3
  exact (congrArg₂ (fun p bit => saltFromWords p.1 p.2 bit) hword hbit).trans (saltFromWords_packed s)

theorem wotsCompress_payload_injective (l : Nat) (hl : l ≤ 23) (layer lf : Nat)
    (htTree : BitVec 64) : Function.Injective (reqWotsCompress l hl layer lf htTree) :=
  qBlock6_payload_injective l hl (w0WotsCompress layer lf htTree)

/-! ### Payload injectivity for 1-block `tag = 0` queries -/

theorem chainHeader_eq {header : BitVec 64} {a b c d : NodeC}
    (h : chainHeader header (nodeCBit120 a) (nodeCBit120 b) =
      chainHeader header (nodeCBit120 c) (nodeCBit120 d)) :
    nodeCBit120 a = nodeCBit120 c ∧ nodeCBit120 b = nodeCBit120 d := by
  have he := congrArg BitVec.toNat h
  simp only [chainHeader, BitVec.toNat_ofNat] at he
  have ha := nodeCBit120_lt a
  have hb := nodeCBit120_lt b
  have hc := nodeCBit120_lt c
  have hd := nodeCBit120_lt d
  exact ⟨by omega, by omega⟩

theorem reqBgsGuard_node_injective (ri ow lf st : Nat) (ta : BitVec 64) :
    Function.Injective (reqBgsGuard ri ow lf st ta) := by
  intro a b h
  have hw := qBlock1_words h
  have hc : chainHeader (w0BgsGuard ri ow lf st) (nodeCBit120 a) (nodeCBit120 zeroNodeC) =
      chainHeader (w0BgsGuard ri ow lf st) (nodeCBit120 b) (nodeCBit120 zeroNodeC) := hw.1
  exact nodeCWords_bit120_injective (Prod.ext hw.2.2.1 hw.2.2.2.1) (chainHeader_eq hc).1

theorem reqBgsLeaf_payload_injective (ri ow lf : Nat) (ta : BitVec 64)
    {g g' c c' : NodeC} (h : reqBgsLeaf ri ow lf ta g c = reqBgsLeaf ri ow lf ta g' c') :
    g = g' ∧ c = c' := by
  have hw := qBlock1_words h
  have ht : chainHeader (w0BgsLeaf ri ow lf) (nodeCBit120 g) (nodeCBit120 c) =
      chainHeader (w0BgsLeaf ri ow lf) (nodeCBit120 g') (nodeCBit120 c') := hw.1
  obtain ⟨hg, hc⟩ := chainHeader_eq ht
  exact ⟨nodeCWords_bit120_injective (Prod.ext hw.2.2.1 hw.2.2.2.1) hg,
    nodeCWords_bit120_injective (Prod.ext hw.2.2.2.2.1 hw.2.2.2.2.2.1) hc⟩

theorem reqBgsEdge_node_injective (ri ow d idx st : Nat) (ta : BitVec 64) :
    Function.Injective (reqBgsEdge ri ow d idx st ta) := by
  intro a b h
  have hw := qBlock1_words h
  have hc : chainHeader (w0BgsEdge ri ow d idx st) (nodeCBit120 a) (nodeCBit120 zeroNodeC) =
      chainHeader (w0BgsEdge ri ow d idx st) (nodeCBit120 b) (nodeCBit120 zeroNodeC) := hw.1
  exact nodeCWords_bit120_injective (Prod.ext hw.2.2.1 hw.2.2.2.1) (chainHeader_eq hc).1

theorem reqBgsMerge_payload_injective (ri ow d p : Nat) (ta : BitVec 64)
    {l l' r r' : NodeC} (h : reqBgsMerge ri ow d p ta l r = reqBgsMerge ri ow d p ta l' r') :
    l = l' ∧ r = r' := by
  have hw := qBlock1_words h
  have ht : chainHeader (w0BgsMerge ri ow d p) (nodeCBit120 l) (nodeCBit120 r) =
      chainHeader (w0BgsMerge ri ow d p) (nodeCBit120 l') (nodeCBit120 r') := hw.1
  obtain ⟨hl, hr⟩ := chainHeader_eq ht
  exact ⟨nodeCWords_bit120_injective (Prod.ext hw.2.2.1 hw.2.2.2.1) hl,
    nodeCWords_bit120_injective (Prod.ext hw.2.2.2.2.1 hw.2.2.2.2.2.1) hr⟩

theorem reqBgsTopMerge_payload_injective (lvl p : Nat) (ta : BitVec 64)
    {l l' r r' : NodeM} (h : reqBgsTopMerge lvl p ta l r = reqBgsTopMerge lvl p ta l' r') :
    l = l' ∧ r = r' := by
  have hw := qBlock1_words h
  exact ⟨packNodeM_injective (Prod.ext hw.2.2.1 hw.2.2.2.1),
    packNodeM_injective (Prod.ext hw.2.2.2.2.1 hw.2.2.2.2.2.1)⟩

theorem reqBgsTopMerge4_payload_injective (p : Nat) (ta : BitVec 64)
    {l l' r r' : NodeC} (h : reqBgsTopMerge4 p ta l r = reqBgsTopMerge4 p ta l' r') :
    l = l' ∧ r = r' := by
  have hw := qBlock1_words h
  have ht : chainHeader (w0BgsTopMerge 4 p) (nodeCBit120 l) (nodeCBit120 r) =
      chainHeader (w0BgsTopMerge 4 p) (nodeCBit120 l') (nodeCBit120 r') := hw.1
  obtain ⟨hl, hr⟩ := chainHeader_eq ht
  exact ⟨nodeCWords_bit120_injective (Prod.ext hw.2.2.1 hw.2.2.2.1) hl,
    nodeCWords_bit120_injective (Prod.ext hw.2.2.2.2.1 hw.2.2.2.2.2.1) hr⟩

theorem reqWotsStep_node_injective (layer lf ch st : Nat) (ta : BitVec 64) :
    Function.Injective (reqWotsStep layer lf ch st ta) := by
  intro a b h
  have hw := qBlock1_words h
  have hc : chainHeader (w0WotsStep layer lf ch st) (nodeCBit120 a) (nodeCBit120 zeroNodeC) =
      chainHeader (w0WotsStep layer lf ch st) (nodeCBit120 b) (nodeCBit120 zeroNodeC) := hw.1
  exact nodeCWords_bit120_injective (Prod.ext hw.2.2.1 hw.2.2.2.1) (chainHeader_eq hc).1

theorem reqXmssNode_payload_injective (layer ht p : Nat) (ta : BitVec 64)
    {l l' r r' : NodeM} (h : reqXmssNode layer ht p ta l r = reqXmssNode layer ht p ta l' r') :
    l = l' ∧ r = r' := by
  have hw := qBlock1_words h
  exact ⟨packNodeM_injective (Prod.ext hw.2.2.1 hw.2.2.2.1),
    packNodeM_injective (Prod.ext hw.2.2.2.2.1 hw.2.2.2.2.2.1)⟩

theorem reqWotsDigest_input_injective {ly ly' lf lf' ctr ctr' : Nat}
    (hly : ly < 16) (hly' : ly' < 16) (hlf : lf < 4096) (hlf' : lf' < 4096)
    (hctr : ctr < 2 ^ 24) (hctr' : ctr' < 2 ^ 24)
    {ta ta' : BitVec 64} {r r' : BitVec 256}
    (h : reqWotsDigest ly lf ctr ta r = reqWotsDigest ly' lf' ctr' ta' r') :
    ly = ly' ∧ lf = lf' ∧ ctr = ctr' ∧ ta = ta' ∧ r = r' := by
  have hw := qBlock1_words h
  have hr : r = r' := message_eq_of_words hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2.1
  have h0 := congrArg BitVec.toNat hw.1
  simp only [w0WotsDigest, BitVec.toNat_ofNat] at h0
  have hb1 : 36 + 2 ^ 8 * (ly % 16) + 2 ^ 12 * (lf % 4096) + 2 ^ 24 * (ctr % 2 ^ 24) < 2 ^ 64 := by omega
  have hb2 : 36 + 2 ^ 8 * (ly' % 16) + 2 ^ 12 * (lf' % 4096) + 2 ^ 24 * (ctr' % 2 ^ 24) < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2,
    Nat.mod_eq_of_lt hly, Nat.mod_eq_of_lt hly',
    Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hlf',
    Nat.mod_eq_of_lt hctr, Nat.mod_eq_of_lt hctr'] at h0
  refine ⟨by omega, by omega, by omega, hw.2.1, hr⟩

/-! ### `Node`, `NodeC`, `NodeM` codecs and Merkle sibling indices -/

abbrev encodeNode : Node → BitVec 128 := packNode16
abbrev decodeNode : BitVec 128 → Node := unpackNode16

abbrev encodeNodeCNat : NodeC → Nat := nodeCToNat

theorem encodeNodeCNat_lt (x : NodeC) : encodeNodeCNat x < 139 * 2 ^ 121 := nodeCToNat_lt x

theorem encodeNodeCNat_injective : Function.Injective encodeNodeCNat :=
  Function.LeftInverse.injective nodeCOfNat_toNat

abbrev encodeNodeMNat : NodeM → Nat := nodeMToNat

theorem encodeNodeMNat_lt (x : NodeM) : encodeNodeMNat x < 139 * 2 ^ 120 := nodeMToNat_lt x

theorem encodeNodeMNat_injective : Function.Injective encodeNodeMNat :=
  Function.LeftInverse.injective nodeMOfNat_toNat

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
  · simp only [h, if_true, sibling_even h]; omega
  · simp only [h, if_false, sibling_odd (by omega : i % 2 = 1)]; omega

end ShrincsGolfCandidate.F139_2846.SecCodec

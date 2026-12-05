import ShrincsGolfCandidate.Bgs4.CarryCodec
import ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs

namespace ShrincsGolfCandidate.Bgs4.CarryRestore
open ShrincsGolf ShrincsGolfCandidate.Bgs4 Scheme CarryWire Codebook
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

def node (n : Node) (c : BitVec 16) : Node :=
  bitVecOfFn 129 (fun i => if 105 ≤ i ∧ i < 121 then c.getLsbD (i-105) else n.getLsbD i)

theorem node_bit (n : Node) (c : BitVec 16) (i : Nat) (hi : i < 129) :
    (node n c).getLsbD i = if 105 ≤ i ∧ i < 121 then c.getLsbD (i-105) else n.getLsbD i :=
  getLsbD_bitVecOfFn _ _ i hi

@[simp] theorem node_lo0 (n : Node) (c : BitVec 16) : nodeLo0 (node n c) = nodeLo0 n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [nodeLo0,BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and,Nat.zero_add]
  rw [node_bit _ _ _ (by omega),if_neg (by omega)]

@[simp] theorem node_hi (n : Node) (c : BitVec 16) : nodeHi (node n c) = nodeHi n := by
  unfold nodeHi; rw [node_bit _ _ _ (by decide),if_neg (by decide)]

theorem node_lo1 (n : Node) (c : BitVec 16) :
    nodeLo1 (node n c) = (nodeLo1 n &&& ~~~(65535#64 <<< (41 : Nat))) ||| (c.zeroExtend 64 <<< (41 : Nat)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [nodeLo1,BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and,
    BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,
    BitVec.zeroExtend_eq_setWidth,BitVec.getLsbD_setWidth]
  rw [node_bit _ _ _ (by omega)]
  interval_cases i <;> simp

def parsed (p : ParsedSig) (c : BitVec 16) : ParsedSig :=
  { p with merkle := fun k => if k.val = 39 then node (p.merkle k) c else p.merkle k }

theorem ofParts_bit (lo : BitVec 121) (hi : Nat) (i : Nat) (hb : i < 129) :
    (ofParts lo hi).getLsbD i = if i < 121 then lo.getLsbD i else hi.testBit (i-121) := by
  rw [← BitVec.testBit_toNat]
  simp only [ofParts,BitVec.toNat_ofNat,Nat.testBit_mod_two_pow,hb,decide_true,Bool.true_and]
  rw [Machine.TablesAndCtrs.testBit_add_mul_two_pow lo.isLt]
  simp only [BitVec.testBit_toNat]

theorem restore_bit (s : Full) (c : BitVec 16) (i : Nat) (hi : i < 23136) :
    (restore c s).getLsbD i = if i < 23120 then s.getLsbD i else c.getLsbD (i-23120) := by
  unfold restore
  rw [widen_bit,compact_bit]
  split <;> simp_all

theorem last_node (s : Full) (c : BitVec 16) (hi : Nat) :
    ofParts ((restore c s).extractLsb' 23015 121) hi =
      node (ofParts (s.extractLsb' 23015 121) hi) c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hb
  rw [ofParts_bit _ _ _ hb,node_bit _ _ _ hb,ofParts_bit _ _ _ hb]
  by_cases hl : i < 121
  · simp only [hl,if_true,BitVec.getLsbD_extractLsb',decide_true,Bool.true_and,and_true]
    rw [restore_bit _ _ _ (by omega)]
    by_cases he : i < 105
    · simp [he,show 23015+i < 23120 by omega,show ¬105 ≤ i by omega]
    · simp [show ¬23015+i < 23120 by omega,show 105 ≤ i by omega,show 23015+i-23120=i-105 by omega]
  · simp [hl]

theorem earlier_slots : ∀ k : Fin MERKLE_SLOTS, k.val ≠ 39 →
    merkleBitOff k.val + merkleRawBits k.val ≤ 23120 := by decide +kernel

theorem decode_restore {s : Full} {p : ParsedSig} (hd : decodeSig s = some p) (c : BitVec 16) :
    decodeSig (restore c s) = some (parsed p c) := by
  unfold decodeSig at hd ⊢
  rw [CarryCodec.restore_extract c s trivial 0 1184 (by decide)]
  cases hs : Security.WaveD.FracCodec.decodeChecked smallRadices (s.extractLsb' 0 1184).toNat with
  | none => simp only [hs] at hd; cases hd
  | some ds =>
    simp only [hs] at hd
    cases hd
    dsimp only
    apply congrArg some
    apply ParsedSig.ext'
    · exact CarryCodec.restore_extract c s trivial 2636 94 (by decide)
    · rfl
    · funext k
      change slotOfParts _ _ = slotOfParts _ _
      rw [CarryCodec.restore_extract c s trivial _ 121 (by have := k.isLt; unfold STEP1_SLOTS at this; omega)]
    · funext k
      change chainOfParts _ _ = chainOfParts _ _
      rw [CarryCodec.restore_extract c s trivial _ 122 (by have := k.isLt; unfold CHAIN_SLOTS at this; omega)]
    · dsimp only [parsed]
      funext k
      change ofParts _ _ = if k.val = 39 then node _ c else _
      by_cases he : k.val = 39
      · rw [if_pos he]
        have hk : k = ⟨39,by decide⟩ := Fin.ext he
        subst k
        change ofParts ((restore c s).extractLsb' (merkleBitOff 39) 121) _ = node (ofParts (s.extractLsb' (merkleBitOff 39) 121) _) c
        rw [show merkleBitOff 39 = 23015 by decide]
        exact last_node s c _
      · rw [if_neg he]
        have hb := earlier_slots k he
        rw [CarryCodec.restore_extract c s trivial _ _ hb]

end ShrincsGolfCandidate.Bgs4.CarryRestore

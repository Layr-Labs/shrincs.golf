import ShrincsGolfCandidate.Bgs4.CarryCircuit
import ShrincsGolfCandidate.Bgs4.CarryCodec

namespace ShrincsGolfCandidate.Bgs4.CarryTopPath

open ShrincsGolf ShrincsGolfCandidate.Bgs4 Codebook Scheme Security.Circuit

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 65536

theorem decode_pos {a : BitVec 256} {gd : GoodDigest} (hd : decodeHMsg a = some gd) :
    gd.pos = extractPos a := by
  unfold decodeHMsg at hd
  split at hd
  · cases hd; rfl
  · cases hd

theorem weak_pos {a : BitVec 256} {gd : GoodDigest} (hd : HMsgCarry.weak a = some gd) :
    gd.pos = extractPos a := by
  have hp := decode_pos hd
  rwa [HMsgCarry.extractPos_setByte] at hp

theorem weak_half {a : BitVec 256} {gd : GoodDigest} (hd : HMsgCarry.weak a = some gd) :
    gd.pos.getLsbD 36 = a.getLsbD 63 := by
  rw [weak_pos hd]
  simp [extractPos, BitVec.getLsbD_extractLsb']

theorem auth_last_wire (p : ParsedSig) :
    (htAuthOf p 3).getD 8 0 = p.merkle ⟨39, by decide⟩ := by
  simp [htAuthOf, htHeight, htAuthBase, MERKLE_SLOTS, List.getD_eq_getElem?_getD]

theorem sibling_half (x : Nat) (hx : x < 2 ^ 37) :
    siblingIdx ((x / 2 ^ 28 % 512) / 256) = if !(x.testBit 36) then 1 else 0 := by
  have he : x.testBit 36 = decide (x / 2 ^ 36 % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
  rw [he]
  have hq : x / 2 ^ 28 < 512 := by omega
  have hd : x / 2 ^ 28 / 256 = x / 2 ^ 36 := by rw [Nat.div_div_eq_div_mul]; rfl
  rw [Nat.mod_eq_of_lt hq, hd]
  have hh : x / 2 ^ 36 < 2 := by omega
  unfold siblingIdx
  by_cases hz : x / 2 ^ 36 = 0
  · rw [hz]; rfl
  · have ho : x / 2 ^ 36 = 1 := by omega
    rw [ho]; rfl

theorem auth_last_circuit (v : CircuitVals) (gd : GoodDigest) :
    (htAuthPiece v ⟨gd.pos.toNat, gd.pos.isLt⟩ ⟨3, by decide⟩).getD 8 0 =
      CarryCircuit.topPair v (!gd.pos.getLsbD 36) := by
  simp only [htAuthPiece]
  have hstrip (l : Nat) (xs : List Node) : (htAuthStrip l xs).getD 8 0 = xs.getD 8 0 := by
    cases xs <;> rfl
  rw [hstrip]
  simp only [htAuthPath, htHeight]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
  simp only [Option.getD_some]
  simp only [List.getElem_map, List.getElem_finRange]
  simp only [wotsLeafOfPos, htLeaf, htTree, htBitOffset, htHeight]
  have ht : gd.pos.toNat / 2 ^ (28 + 9) = 0 := Nat.div_eq_of_lt gd.pos.isLt
  simp only [ht, Fin.coe_cast, Fin.val_mk, show 2 ^ 9 = 512 by decide, show 2 ^ 8 = 256 by decide]
  rw [CarryCircuit.topPair_eq_labelNode]
  apply congrArg (fun s => labelNode v (.inr s))
  unfold htTreeLabel CarryCircuit.topHalfSite
  dsimp only
  congr 1
  apply Fin.ext
  simpa only [BitVec.testBit_toNat] using sibling_half gd.pos.toNat gd.pos.isLt

theorem last_node_eq {v : CircuitVals} {p : ParsedSig} {gd : GoodDigest}
    (ha : htAuthOf p 3 = htAuthPiece v ⟨gd.pos.toNat, gd.pos.isLt⟩ ⟨3, by decide⟩) :
    p.merkle ⟨39, by decide⟩ = CarryCircuit.topPair v (!gd.pos.getLsbD 36) := by
  rw [← auth_last_wire p, ha, auth_last_circuit]

theorem strict_of_auth {v : CircuitVals} {p : ParsedSig} {gd : GoodDigest} {a : BitVec 256}
    (hd : HMsgCarry.weak a = some gd)
    (ha : htAuthOf p 3 = htAuthPiece v ⟨gd.pos.toNat, gd.pos.isLt⟩ ⟨3, by decide⟩)
    (hc : CarryWire.carry (encodeSig p) = HMsgCarry.answerByte a) :
    HMsgCarry.strict (CarryCircuit.topPair v) a = some gd := by
  apply (HMsgCarry.strict_some_iff _ _ _).mpr
  refine ⟨hd, ?_⟩
  rw [CarryCodec.carry_encodeSig, last_node_eq ha, weak_half hd] at hc
  exact hc.symm

end ShrincsGolfCandidate.Bgs4.CarryTopPath

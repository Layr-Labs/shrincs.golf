import ShrincsGolfCandidate.V3.WireViews
import ShrincsGolfCandidate.V3.RvCommon
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
namespace ShrincsGolfCandidate.V3.VerifyWire
open CounterWire RvCommon
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
def fields (a b c d : Word) : Groups :=
  Compact2942.CounterGroups.wire (((d.extractLsb' 0 48 ++ c.extractLsb' 55 9) ++ b.extractLsb' 44 20) ++ a.extractLsb' 41 23)
theorem fields_wire (w : Bytes 2942) :
    fields (w.extractLsb' 23296 64) (w.extractLsb' 23360 64)
      (w.extractLsb' 23424 64) (w.extractLsb' 23488 64) = (readShort w).2 := by
  apply congrArg Compact2942.CounterGroups.wire
  simp (discharger := decide) only [readShort, splitAt, extract_inside, Nat.reduceAdd, Nat.zero_add]

def cut (w : Word) (start width : Nat) := (w <<< (64-start-width)) >>> (64-width)

def packedLow (a b c d : Word) : Word :=
  (((a >>> (41 : Nat)) ||| ((b >>> (44 : Nat)) <<< (23 : Nat))) |||
      ((c >>> (55 : Nat)) <<< (43 : Nat))) ||| ((d <<< (56 : Nat)) >>> (4 : Nat))

def counterLow (a b c d : Word) (i : Fin 5) : Word :=
  let v0 := packedLow a b c d
  let v1 := v0 >>> (12 : Nat)
  let v2 := v1 >>> (12 : Nat)
  let v3 := v2 >>> (12 : Nat)
  let v4 := v3 >>> (12 : Nat)
  match i with
  | 0 => v4
  | 1 => (v0 <<< (52 : Nat)) >>> (52 : Nat)
  | 2 => (v1 <<< (52 : Nat)) >>> (52 : Nat)
  | 3 => (v2 <<< (52 : Nat)) >>> (52 : Nat)
  | 4 => (v3 <<< (52 : Nat)) >>> (52 : Nat)

def counterHigh (r : Word) : Fin 5 → Word :=
  let q1 := rv64_divu r 193
  let q2 := rv64_divu q1 230
  let q3 := rv64_divu q2 229
  let q4 := rv64_divu q3 143
  ![q4, rv64_remu r 193, rv64_remu q1 230, rv64_remu q2 229, rv64_remu q3 143]

def counterWord (a b c d : Word) (i : Fin 5) : Word :=
  (counterLow a b c d i + (counterHigh (cut d 8 40) i <<< (12 : Nat))) * BitVec.ofNat 64 (groupSize i)

local macro "trailer_bits" : tactic =>
  `(tactic| (
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    repeat rw [BitVec.getLsbD_setWidth]
    repeat rw [BitVec.getLsbD_append]
    interval_cases i <;>
      simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_append,
        BitVec.getLsbD_of_ge, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, Nat.reduceAdd, Nat.reduceSub,
        Nat.reduceLT, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false,
        BitVec.getLsbD_not, BitVec.getLsbD_one, Nat.reduceEqDiff] <;>
      (try (repeat rw [BitVec.getLsbD_append])) <;>
      try simp (discharger := decide) only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.reduceLT, Nat.reduceSub,
        Nat.reduceAdd, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false] <;> rfl
  ))

private theorem lowMessage_bits (a b c d : Word) :
    counterLow a b c d 0 = ((fields a b c d).lowMessage).setWidth 64 := by
  unfold counterLow packedLow
  change _ = (((((((((d.extractLsb' 0 48 ++ c.extractLsb' 55 9) ++ b.extractLsb' 44 20) ++ a.extractLsb' 41 23)).extractLsb' 12 88).extractLsb' 12 76).extractLsb' 12 64).extractLsb' 12 52).extractLsb' 0 12).setWidth 64
  trailer_bits

private theorem low0_bits (a b c d : Word) :
    counterLow a b c d 1 = ((fields a b c d).low0).setWidth 64 := by
  unfold counterLow packedLow
  change _ = (((((d.extractLsb' 0 48 ++ c.extractLsb' 55 9) ++ b.extractLsb' 44 20) ++ a.extractLsb' 41 23)).extractLsb' 0 12).setWidth 64
  trailer_bits

private theorem low1_bits (a b c d : Word) :
    counterLow a b c d 2 = ((fields a b c d).low1).setWidth 64 := by
  unfold counterLow packedLow
  change _ = ((((((d.extractLsb' 0 48 ++ c.extractLsb' 55 9) ++ b.extractLsb' 44 20) ++ a.extractLsb' 41 23)).extractLsb' 12 88).extractLsb' 0 12).setWidth 64
  trailer_bits

private theorem low2_bits (a b c d : Word) :
    counterLow a b c d 3 = ((fields a b c d).low2).setWidth 64 := by
  unfold counterLow packedLow
  change _ = (((((((d.extractLsb' 0 48 ++ c.extractLsb' 55 9) ++ b.extractLsb' 44 20) ++ a.extractLsb' 41 23)).extractLsb' 12 88).extractLsb' 12 76).extractLsb' 0 12).setWidth 64
  trailer_bits

private theorem low3_bits (a b c d : Word) :
    counterLow a b c d 4 = ((fields a b c d).low3).setWidth 64 := by
  unfold counterLow packedLow
  change _ = ((((((((d.extractLsb' 0 48 ++ c.extractLsb' 55 9) ++ b.extractLsb' 44 20) ++ a.extractLsb' 41 23)).extractLsb' 12 88).extractLsb' 12 76).extractLsb' 12 64).extractLsb' 0 12).setWidth 64
  trailer_bits

private theorem rank_bits (a b c d : Word) :
    cut d 8 40 = ((fields a b c d).rank).setWidth 64 := by
  unfold cut
  change _ = (((((((((d.extractLsb' 0 48 ++ c.extractLsb' 55 9) ++ b.extractLsb' 44 20) ++ a.extractLsb' 41 23)).extractLsb' 12 88).extractLsb' 12 76).extractLsb' 12 64).extractLsb' 12 52).extractLsb' 12 40).setWidth 64
  trailer_bits

private theorem assemble (lo : BitVec 12) (hi : Word) (n k : Nat) (hv : hi.toNat = n) :
    (lo.setWidth 64 + (hi <<< (12 : Nat))) * BitVec.ofNat 64 k =
      BitVec.ofNat 64 (k * (lo.toNat + 4096 * n)) := by
  rw [← BitVec.ofNat_toNat 64 lo, show hi = BitVec.ofNat 64 n from hv ▸ (BitVec.ofNat_toNat 64 hi).symm,
    wordShl, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  congr 1
  ring

theorem counter_value (a b c d : Word) (i : Fin 5) :
    counterWord a b c d i = BitVec.ofNat 64 (groupSize i * index (fields a b c d) i) := by
  let f := fields a b c d
  let r := cut d 8 40
  have hr : r.toNat = f.rank.toNat := by
    change (cut d 8 40).toNat = _
    rw [rank_bits, ← BitVec.ofNat_toNat 64]
    exact Nat.mod_eq_of_lt (f.rank.isLt.trans (by decide : 2^40 < 2^64))
  have m0 : (rv64_remu r 193).toNat = (f.rank.toNat % 193) :=
    (wordRem_toNat r 193 (by decide) (by decide)).trans (congrArg (· % 193) hr)
  have d1 : (rv64_divu r 193).toNat = (f.rank.toNat / 193) :=
    (wordDiv_toNat r 193 (by decide) (by decide)).trans (congrArg (· / 193) hr)
  have m1 : (rv64_remu (rv64_divu r 193) 230).toNat = ((f.rank.toNat / 193) % 230) :=
    (wordRem_toNat (rv64_divu r 193) 230 (by decide) (by decide)).trans (congrArg (· % 230) d1)
  have d2 : (rv64_divu (rv64_divu r 193) 230).toNat = ((f.rank.toNat / 193) / 230) :=
    (wordDiv_toNat (rv64_divu r 193) 230 (by decide) (by decide)).trans (congrArg (· / 230) d1)
  have m2 : (rv64_remu (rv64_divu (rv64_divu r 193) 230) 229).toNat = (((f.rank.toNat / 193) / 230) % 229) :=
    (wordRem_toNat (rv64_divu (rv64_divu r 193) 230) 229 (by decide) (by decide)).trans (congrArg (· % 229) d2)
  have d3 : (rv64_divu (rv64_divu (rv64_divu r 193) 230) 229).toNat = (((f.rank.toNat / 193) / 230) / 229) :=
    (wordDiv_toNat (rv64_divu (rv64_divu r 193) 230) 229 (by decide) (by decide)).trans (congrArg (· / 229) d2)
  have m3 : (rv64_remu (rv64_divu (rv64_divu (rv64_divu r 193) 230) 229) 143).toNat = ((((f.rank.toNat / 193) / 230) / 229) % 143) :=
    (wordRem_toNat (rv64_divu (rv64_divu (rv64_divu r 193) 230) 229) 143 (by decide) (by decide)).trans (congrArg (· % 143) d3)
  have d4 : (rv64_divu (rv64_divu (rv64_divu (rv64_divu r 193) 230) 229) 143).toNat = ((((f.rank.toNat / 193) / 230) / 229) / 143) :=
    (wordDiv_toNat (rv64_divu (rv64_divu (rv64_divu r 193) 230) 229) 143 (by decide) (by decide)).trans (congrArg (· / 143) d3)
  fin_cases i
  · change counterWord a b c d 0 = BitVec.ofNat 64 (groupSize 0 * index (fields a b c d) 0)
    unfold counterWord
    rw [lowMessage_bits]
    apply assemble
    change (rv64_divu (rv64_divu (rv64_divu (rv64_divu r 193) 230) 229) 143).toNat = ((((f.rank.toNat / 193) / 230) / 229) / 143)
    exact d4
  · change counterWord a b c d 1 = BitVec.ofNat 64 (groupSize 1 * index (fields a b c d) 1)
    unfold counterWord
    rw [low0_bits]
    apply assemble
    change (rv64_remu r 193).toNat = (f.rank.toNat % 193)
    exact m0
  · change counterWord a b c d 2 = BitVec.ofNat 64 (groupSize 2 * index (fields a b c d) 2)
    unfold counterWord
    rw [low1_bits]
    apply assemble
    change (rv64_remu (rv64_divu r 193) 230).toNat = ((f.rank.toNat / 193) % 230)
    exact m1
  · change counterWord a b c d 3 = BitVec.ofNat 64 (groupSize 3 * index (fields a b c d) 3)
    unfold counterWord
    rw [low2_bits]
    apply assemble
    change (rv64_remu (rv64_divu (rv64_divu r 193) 230) 229).toNat = (((f.rank.toNat / 193) / 230) % 229)
    exact m2
  · change counterWord a b c d 4 = BitVec.ofNat 64 (groupSize 4 * index (fields a b c d) 4)
    unfold counterWord
    rw [low3_bits]
    apply assemble
    change (rv64_remu (rv64_divu (rv64_divu (rv64_divu r 193) 230) 229) 143).toNat = ((((f.rank.toNat / 193) / 230) / 229) % 143)
    exact m3

end ShrincsGolfCandidate.V3.VerifyWire

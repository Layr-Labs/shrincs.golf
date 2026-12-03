import ShrincsGolfCandidate.ShrincsForsIndices

/-!
# Functional FORS digest indices

The base-2^16 parser produces the eight consecutive 16-bit slices of the first
16 digest bytes, in big-endian bit order.
-/
namespace ShrincsGolfCandidate.ShrincsForsParsing
open ShrincsDigestPosition ShrincsForsIndices
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def forsBytes (a : BitVec 256) : List UInt8 :=
  [UInt8.ofBitVec (a.extractLsb' 0 8),
    UInt8.ofBitVec (a.extractLsb' 8 8),
    UInt8.ofBitVec (a.extractLsb' 16 8),
    UInt8.ofBitVec (a.extractLsb' 24 8),
    UInt8.ofBitVec (a.extractLsb' 32 8),
    UInt8.ofBitVec (a.extractLsb' 40 8),
    UInt8.ofBitVec (a.extractLsb' 48 8),
    UInt8.ofBitVec (a.extractLsb' 56 8),
    UInt8.ofBitVec (a.extractLsb' 64 8),
    UInt8.ofBitVec (a.extractLsb' 72 8),
    UInt8.ofBitVec (a.extractLsb' 80 8),
    UInt8.ofBitVec (a.extractLsb' 88 8),
    UInt8.ofBitVec (a.extractLsb' 96 8),
    UInt8.ofBitVec (a.extractLsb' 104 8),
    UInt8.ofBitVec (a.extractLsb' 112 8),
    UInt8.ofBitVec (a.extractLsb' 120 8)]

theorem forsBytes_eq (a : BitVec 256) :
    (ShrincsBytes.unpack (n := 16) (a.extractLsb' 0 128)).toList = forsBytes a := by
  apply List.ext_getElem
  · simp [forsBytes]
  · intro i hi hi'
    simp at hi
    interval_cases i <;> simp [forsBytes, ShrincsBytes.unpack,
      extract_extract, show 8 ≤ 128 by decide]

theorem base2b_index (a : BitVec 256) (i : Fin 8) :
    (SLHDSA.base2b (forsBytes a) 16 8).getD i.val 0 =
      ((digestBits a).extractLsb' (128 - 16 * (i.val + 1)) 16).toNat := by
  change _ = ((digestBits a).toNat >>> (128 - 16 * (i.val + 1))) % 65536
  fin_cases i
  all_goals
    norm_num only [SLHDSA.base2b, SLHDSA.base2bGo, SLHDSA.base2bFill, forsBytes,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Nat.reduceMul, Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow, ite_true, ite_false,
    UInt8.toNat_ofBitVec, Nat.zero_mul, Nat.zero_add]
  all_goals simp only [digestBits, append_nat, Nat.shiftRight_eq_div_pow]
  all_goals norm_num only [Nat.reducePow]
  all_goals
    have h0 : (a.extractLsb' 0 8).toNat < 256 := (a.extractLsb' 0 8).isLt
    have h1 : (a.extractLsb' 8 8).toNat < 256 := (a.extractLsb' 8 8).isLt
    have h2 : (a.extractLsb' 16 8).toNat < 256 := (a.extractLsb' 16 8).isLt
    have h3 : (a.extractLsb' 24 8).toNat < 256 := (a.extractLsb' 24 8).isLt
    have h4 : (a.extractLsb' 32 8).toNat < 256 := (a.extractLsb' 32 8).isLt
    have h5 : (a.extractLsb' 40 8).toNat < 256 := (a.extractLsb' 40 8).isLt
    have h6 : (a.extractLsb' 48 8).toNat < 256 := (a.extractLsb' 48 8).isLt
    have h7 : (a.extractLsb' 56 8).toNat < 256 := (a.extractLsb' 56 8).isLt
    have h8 : (a.extractLsb' 64 8).toNat < 256 := (a.extractLsb' 64 8).isLt
    have h9 : (a.extractLsb' 72 8).toNat < 256 := (a.extractLsb' 72 8).isLt
    have h10 : (a.extractLsb' 80 8).toNat < 256 := (a.extractLsb' 80 8).isLt
    have h11 : (a.extractLsb' 88 8).toNat < 256 := (a.extractLsb' 88 8).isLt
    have h12 : (a.extractLsb' 96 8).toNat < 256 := (a.extractLsb' 96 8).isLt
    have h13 : (a.extractLsb' 104 8).toNat < 256 := (a.extractLsb' 104 8).isLt
    have h14 : (a.extractLsb' 112 8).toNat < 256 := (a.extractLsb' 112 8).isLt
    have h15 : (a.extractLsb' 120 8).toNat < 256 := (a.extractLsb' 120 8).isLt
    simp only [Option.getD_some] <;> omega
theorem digest_message (a : BitVec 256) :
    (SLHDSA.splitDigest ShrincsSha2.params
      (ShrincsBytes.unpack (a.extractLsb' 0 184))).md.toList = forsBytes a := by
  simp only [SLHDSA.splitDigest, SLHDSA.digestMdBytes_toList]
  norm_num only [ShrincsSha2.params, SLHDSA.Params.digestBytes,
    Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv]
  have hm : ShrincsSha2.params.m = 23 := rfl
  apply List.ext_getElem
  · simp [forsBytes, hm]
  · intro i hi hi'
    simp [hm] at hi
    interval_cases i <;> simp [forsBytes, ShrincsBytes.unpack] <;>
      exact extract_extract a (by decide)

/-- Exact indices used by the functional FORS verifier. -/
theorem fors_index_spec (a : BitVec 256) (i : Fin 8) :
    SLHDSA.forsIdx ShrincsSha2.params
      (SLHDSA.splitDigest ShrincsSha2.params
        (ShrincsBytes.unpack (a.extractLsb' 0 184))).md.toList i.val =
      (indexBits a i).toNat := by
  rw [SLHDSA.forsIdx, digest_message]
  simp only [ShrincsSha2.params]
  rw [base2b_index]
  simp only [indexBits, BitVec.toNat_setWidth_of_le (by decide : 16 ≤ 32)]

/-- Every compiled FORS index equals the index used by the functional verifier.
This statement starts from the actual first HASH response and covers all eight
indices and every 256-bit response. -/
theorem machine_index (s : RiscvZkvm.Rv64.MachineState) (a : BitVec 256) (i : Fin 8) :
    (((ShrincsVerifyDigest.decodeDigest.res.toState (ShrincsVerifyDigest.afterDigest s a)).getMem
      (BitVec.ofNat 64 (16776304 + 8 * (i.val / 2)))).extractLsb'
        (32 * (i.val % 2)) 32).toNat =
      SLHDSA.forsIdx ShrincsSha2.params
        (SLHDSA.splitDigest ShrincsSha2.params
          (ShrincsBytes.unpack (a.extractLsb' 0 184))).md.toList i.val := by
  rw [fors_index_spec]
  have hw := index_words s a ⟨i.val / 2, by omega⟩
  rw [hw]
  fin_cases i <;>
    norm_num only [Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd] <;>
    simp only [BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right]

end ShrincsGolfCandidate.ShrincsForsParsing

#print axioms ShrincsGolfCandidate.ShrincsForsParsing.fors_index_spec

#print axioms ShrincsGolfCandidate.ShrincsForsParsing.machine_index

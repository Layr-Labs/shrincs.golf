import ShrincsGolfCandidate.ShrincsSecurityDigestPacked
import ShrincsGolfCandidate.ShrincsForsParsing

/-! Identify the uniformly distributed bit fields with the typed SHA2
message-digest parser called by the candidate signer and verifier.
Parameters (k, a) = (8, 16): the 23-byte FIPS 205 digest is md bytes 0..15,
tree bytes 16..20, leaf bytes 21..22. -/
namespace ShrincsGolfCandidate.ShrincsSecurityDigestSemantics
open ShrincsSecurityDigestUniform LegacyGolf OracleComp
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

abbrev digest (a : BitVec 256) := SLHDSA.splitDigest ShrincsSha2.params
  (ShrincsBytes.unpack (a.extractLsb' 0 184))

private theorem append_nat {m n : Nat} (x : BitVec m) (y : BitVec n) :
    (x ++ y).toNat = x.toNat * 2^n + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

private theorem extract_extract {w start outer len inner : Nat} (x : BitVec w)
    (h : inner + len ≤ outer) :
    (x.extractLsb' start outer).extractLsb' inner len =
      x.extractLsb' (start + inner) len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, show inner + i < outer by omega, Nat.add_assoc]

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

theorem digest_message (a : BitVec 256) : (digest a).md.toList = forsBytes a := by
  simp only [digest, SLHDSA.splitDigest, SLHDSA.digestMdBytes_toList]
  norm_num only [ShrincsSha2.params, SLHDSA.Params.digestBytes,
    Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv]
  have hm : ShrincsSha2.params.m = 23 := rfl
  apply List.ext_getElem
  · simp [forsBytes, hm]
  · intro i hi hi'
    simp [hm] at hi
    interval_cases i <;> simp [forsBytes, ShrincsBytes.unpack] <;>
      exact extract_extract a (by decide)

theorem base2b_index (a : BitVec 256) (i : Fin 8) :
    (SLHDSA.base2b (forsBytes a) 16 8).getD i.val 0 =
      ((mdBits a).extractLsb' (128 - 16 * (i.val + 1)) 16).toNat := by
  change _ = ((mdBits a).toNat >>> (128 - 16 * (i.val + 1))) % 65536
  fin_cases i
  all_goals
    norm_num only [SLHDSA.base2b, SLHDSA.base2bGo, SLHDSA.base2bFill, forsBytes,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Nat.reduceMul, Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow, ite_true, ite_false,
    UInt8.toNat_ofBitVec, Nat.zero_mul, Nat.zero_add]
  all_goals simp only [mdBits, append_nat, Nat.shiftRight_eq_div_pow]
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

theorem tree (a : BitVec 256) : (digest a).idxTree.val = (parse a).1.1.toNat := by
  simp only [digest, SLHDSA.splitDigest, SLHDSA.digestTreeBytes_toList]
  norm_num only [ShrincsSha2.params, SLHDSA.Params.treeIdxBytes,
    SLHDSA.Params.digestBytes, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceSub]
  have hbytes : ((ShrincsBytes.unpack (n := 23) (a.extractLsb' 0 184)).toList.drop 16).take 5 =
      [UInt8.ofBitVec (a.extractLsb' 128 8), UInt8.ofBitVec (a.extractLsb' 136 8),
       UInt8.ofBitVec (a.extractLsb' 144 8), UInt8.ofBitVec (a.extractLsb' 152 8),
       UInt8.ofBitVec (a.extractLsb' 160 8)] := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp at hi
      interval_cases i <;> simp [ShrincsBytes.unpack] <;> exact extract_extract a (by decide)
  rw [hbytes]
  simp only [SLHDSA.toInt, parse, treeBits, BitVec.toNat_setWidth, append_nat]
  simp [UInt8.toNat_ofBitVec]

theorem leaf (a : BitVec 256) : (digest a).idxLeaf.val = (parse a).1.2.toNat := by
  simp only [digest, SLHDSA.splitDigest, SLHDSA.digestLeafBytes_toList]
  norm_num only [ShrincsSha2.params, SLHDSA.Params.treeIdxBytes,
    SLHDSA.Params.digestBytes, SLHDSA.Params.leafIdxBytes,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceSub]
  have hbytes : ((ShrincsBytes.unpack (n := 23) (a.extractLsb' 0 184)).toList.drop 21).take 2 =
      [UInt8.ofBitVec (a.extractLsb' 168 8), UInt8.ofBitVec (a.extractLsb' 176 8)] := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp at hi
      interval_cases i <;> simp [ShrincsBytes.unpack] <;> exact extract_extract a (by decide)
  rw [hbytes]
  simp only [SLHDSA.toInt, parse, leafBits, BitVec.toNat_setWidth, append_nat]
  simp [UInt8.toNat_ofBitVec]

theorem index (a : BitVec 256) (i : Fin 8) :
    SLHDSA.forsIdx ShrincsSha2.params (digest a).md.toList i.val = ((parse a).2 i).toNat := by
  rw [SLHDSA.forsIdx, digest_message]
  simp only [ShrincsSha2.params]
  rw [base2b_index]
  rfl

end ShrincsGolfCandidate.ShrincsSecurityDigestSemantics
#print axioms ShrincsGolfCandidate.ShrincsSecurityDigestSemantics.tree
#print axioms ShrincsGolfCandidate.ShrincsSecurityDigestSemantics.leaf
#print axioms ShrincsGolfCandidate.ShrincsSecurityDigestSemantics.index

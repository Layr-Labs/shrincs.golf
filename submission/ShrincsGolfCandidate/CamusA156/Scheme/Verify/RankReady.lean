-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkRingOffsets
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkEntry
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RootCovered
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RankRows
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000
set_option maxRecDepth 110000
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
def nib (x : Word) (j : Nat) : Word :=
 if j=0 then x &&& 15 else (x <<< (60 - 4*j)) >>> (60 : Nat)
def value (q : Payload) (i : Nat) :=
 if i < 6 then nib (q 0) i else
 if i < 42 then nib (q ((i-6)/3 + 1)) ((i-6)%3)
 else if i=45 then q 13 >>> (12 : Nat) else nib (q 13) (i-42)
def pack (w : Word) (q : Payload) (start : Nat) : Nat→ Word
 | 0=>w
 | k+1=>StoreKind.b.merge (pack w q start k) k (value q (start+k))
def cell (k : Nat):=word (0xfbc368 + 8*k)
def packed (s : MachineState) (q : Payload) (k : Nat) :=
 (before14 s q).getMem (cell k)=pack (s.getMem (cell k)) q (8*k) (min 8 (46-8*k))
variable (s : MachineState) (q : Payload)
theorem stored (k : Nat) (hk : k<6) : packed s q k:=by
 have cases : k=0∨k=1∨k=2∨k=3∨k=4∨k=5:=by omega
 rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
theorem kept_index : (before14 s q).getMem (word 0xfbc320) =
  StoreKind.w.merge (s.getMem (word 0xfbc320)) 4 ((before0 s q).getReg .x15):=rfl
theorem kept_u : (before14 s q).getReg .x10=value q 44:=rfl
theorem kept_v : (before14 s q).getReg .x15=value q 45:=rfl
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
private theorem mask32_getLsbD (k : Nat) (hk : k < 64) :
  (0xffffffff#64 : BitVec 64).getLsbD k=decide (k < 32):=by
 revert k; decide
private theorem mask8_getLsbD (k : Nat) (hk : k < 64) :
  (0xff#64 : BitVec 64).getLsbD k=decide (k < 8):=by
 revert k; decide
private theorem extractWord32_replaceWord32_ne (w : Word) (p1 p2 : Nat) (hp1 : p1 < 2) (hp2 : p2 < 2)
   (hne : p1 ≠ p2) (v : BitVec 32) :
   extractWord32 (replaceWord32 w p1 v) p2=extractWord32 w p2:=by
 apply BitVec.eq_of_getLsbD_eq; intro i hi
 simp only [extractWord32,replaceWord32,BitVec.truncate,BitVec.zeroExtend,
   BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_or,
   BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,hi,decide_true,Bool.true_and]
 have hlt : p2 * 32 + i < 64:=by omega
 by_cases hle : p1 * 32 ≤ p2 * 32 + i
 · have hbig : 32 ≤ p2 * 32 + i - p1 * 32 := by omega
   have hv : v.getLsbD (p2 * 32 + i - p1 * 32)=false:=BitVec.getLsbD_of_ge v _ hbig
   have hm:=mask32_getLsbD (p2 * 32 + i - p1 * 32) (by omega)
   simp [hlt,show ¬ (p2 * 32 + i < p1 * 32) by omega,show ¬ (p2 * 32 + i - p1 * 32 < 32) by omega,hm,hv]
 · simp [hlt,show p2 * 32 + i < p1 * 32 by omega]
private theorem extractByte_replaceByte_eq (w : Word) (pos : Nat) (hpos : pos < 8) (b : BitVec 8) :
  extractByte (replaceByte w pos b) pos=b:=by
 apply BitVec.eq_of_getLsbD_eq; intro i hi
 simp only [extractByte,replaceByte,BitVec.truncate,BitVec.zeroExtend,
  BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_or,
  BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,hi,decide_true,Bool.true_and]
 have hlt : pos * 8 + i < 64:=by omega
 have hsub : pos * 8 + i - pos * 8=i:=by omega
 have hi64 : i < 64:=by omega
 have hm:=mask8_getLsbD i hi64
 simp [hlt,hsub,hi,hi64,hm]
private theorem extractByte_replaceByte_ne (w : Word) (p1 p2 : Nat) (hp1 : p1 < 8) (hp2 : p2 < 8)
   (hne : p1 ≠ p2) (b : BitVec 8) :
   extractByte (replaceByte w p1 b) p2=extractByte w p2:=by
 apply BitVec.eq_of_getLsbD_eq; intro i hi
 simp only [extractByte,replaceByte,BitVec.truncate,BitVec.zeroExtend,
   BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_or,
   BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,hi,decide_true,Bool.true_and]
 have hlt : p2 * 8 + i < 64:=by omega
 by_cases hle : p1 * 8 ≤ p2 * 8 + i
 · have hbig : 8 ≤ p2 * 8 + i - p1 * 8 := by omega
   have hb : b.getLsbD (p2 * 8 + i - p1 * 8)=false:=BitVec.getLsbD_of_ge b _ hbig
   have hm:=mask8_getLsbD (p2 * 8 + i - p1 * 8) (by omega)
   simp [hlt,show ¬ (p2 * 8 + i < p1 * 8) by omega,show ¬ (p2 * 8 + i - p1 * 8 < 8) by omega,hm,hb]
 · simp [hlt,show p2 * 8 + i < p1 * 8 by omega]
private theorem extractHalfword_replaceByte_high (w : Word) (j : Nat)
  (hj : j < 6) (b : BitVec 8) :
  extractHalfword (replaceByte w j b) 3=extractHalfword w 3:=by
 apply BitVec.eq_of_getLsbD_eq; intro i hi
 simp only [extractHalfword,replaceByte,BitVec.truncate,BitVec.zeroExtend,BitVec.getLsbD_setWidth,
  BitVec.getLsbD_ushiftRight,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,
  BitVec.getLsbD_shiftLeft,hi,decide_true,Bool.true_and]
 have hlt : 3*16+i<64:=by omega
 have hb : 8 ≤ 3*16+i-j*8:=by omega
 have hv:=BitVec.getLsbD_of_ge b _ hb
 have hm:=mask8_getLsbD (3*16+i-j*8) (by omega)
 simp [hlt,show ¬ (3*16+i < j*8) by omega,show ¬ (3*16+i-j*8 < 8) by omega,hm,hv]
theorem unpack (w : Word) (q : Payload) (start k i : Nat) (hk : k ≤ 8) (hi : i < k) :
   extractByte (pack w q start k) i=(value q (start+i)).truncate 8:=by
 induction k with
 | zero=>omega
 | succ k ih =>
   rw [pack,StoreKind.merge]
   by_cases he : i=k
   · subst i;apply extractByte_replaceByte_eq;omega
   rw [extractByte_replaceByte_ne _ _ _ (by omega) (by omega) (by omega)]
   exact ih (by omega) (by omega)
theorem high_cell (w : Word) (q : Payload) (k : Nat) (hk : k ≤ 6) :
  extractHalfword (pack w q 40 k) 3=extractHalfword w 3:=by
 induction k with
 | zero=>rfl
 | succ k ih =>
  rw [pack,StoreKind.merge,extractHalfword_replaceByte_high _ _ (by omega)]
  exact ih (by omega)
variable (s : MachineState) (q : Payload)
theorem owner_same : A156.VerifyWalk.Terminal.mapped (before14 s q)=A156.VerifyWalk.Terminal.mapped s:=by
 change (extractWord32 ((before14 s q).getMem (word 0xfbc320)) 0).zeroExtend 64 =
  (extractWord32 (s.getMem (word 0xfbc320)) 0).zeroExtend 64
 rw [kept_index,StoreKind.merge,extractWord32_replaceWord32_ne _ _ _ (by decide) (by decide) (by decide)]
theorem site_same : (before14 s q).getHalfword (word 0xfbc396)=s.getHalfword (word 0xfbc396):=by
 change extractHalfword ((before14 s q).getMem (cell 5)) 3=extractHalfword (s.getMem (cell 5)) 3
 have hs:=stored s q 5 (by decide)
 unfold packed at hs
 rw [hs]
 exact high_cell _ _ 6 (by decide)
theorem written (i : Nat) (hi : i<46) :
  (before14 s q).getByte (word (0xfbc368+i))=(value q i).truncate 8:=by
 have n : (word (0xfbc368+i)).toNat=0xfbc368+i:=word_num (by omega)
 have adr : alignToDword (word (0xfbc368+i))=cell (i/8):=by
  apply BitVec.eq_of_toNat_eq
  unfold cell
  rw [alignToDword_toNat,n,word_num (by omega)];omega
 have off : byteOffset (word (0xfbc368+i))=i%8:=by rw [byteOffset_eq,n];omega
 have hs:=stored s q (i/8) (by omega)
 unfold packed at hs
 rw [MachineState.getByte,adr,off,hs,unpack _ _ _ _ _ (by omega) (by omega),Nat.div_add_mod]
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
theorem nib_num (x : Word) (j : Nat) (hj : j<6) :
   (nib x j).toNat=x.toNat / 16^j % 16:=by
 by_cases hz : j=0
 · subst j
   rw [nib,if_pos rfl,BitVec.toNat_and,Nat.pow_zero,Nat.div_one]
   exact Nat.and_two_pow_sub_one_eq_mod x.toNat 4
 rw [nib,if_neg hz,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
   Nat.shiftRight_eq_div_pow,show 2^64=2^60 * 16 by decide,Nat.mod_mul_right_div_self]
 have pw : 2^60=2^(60-4*j) * 16^j:=by
   have hh : j=1∨j=2∨j=3∨j=4∨j=5:=by omega
   rcases hh with rfl|rfl|rfl|rfl|rfl <;> decide
 rw [pw,← Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ (by positivity)]
theorem nib_at {xs : List Nat} {j n : Nat} (h : xs.length=n∧Short xs) (hn : n≤6) (hj : j<n) :
    nib (word (foldDigits xs)) j=word (xs.getD j 0):=by
  have b:=fold_lt h
  have hb:=Nat.pow_le_pow_right (by decide : 0<16) hn
  have k : j < xs.length:=by omega
  have small:=h.2 _ k
  apply BitVec.eq_of_toNat_eq
  rw [nib_num _ _ (by omega),word_num (by omega),(fold_spec h.2).2 _ k,word_num (by omega)]
theorem from_root (d : Draw) (j : Nat) (hj : j<6) :
  value (payload d) j=word (rootDigit d j):=by
 rw [value,if_pos hj]
 exact nib_at (root_len d) (by decide) hj
theorem from_triple (d : Draw) (j : Nat) (lo : 6 ≤ j) (hi : j < 42) :
   value (payload d) j=word (ringDigit d (j-6)):=by
 rw [value,if_neg (by omega),if_pos hi,payload,strip,if_neg (by omega),if_neg (by omega),
   ringDigit,if_pos (by omega),Nat.add_sub_cancel]
 exact nib_at (triple_len d _) (by decide) (by omega)
theorem from_terminal (d : Draw) (j : Nat) (lo : 42 ≤ j) (hi : j < 45) :
  value (payload d) j=word ((terminalWord d).getD (j-42) 0):=by
 rw [value,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
 exact nib_at (last_len d) (by decide) (by omega)
theorem from_last (d : Draw) :
  value (payload d) 45=word (termDigit2 d):=by
 have h:=last_len d
 have b:=fold_lt h
 have e:=(fold_spec h.2).2 3 (by omega)
 have sm:=h.2 3 (by omega)
 change word (foldDigits (terminalWord d)) >>> (12:Nat)=word ((terminalWord d).getD 3 0)
 apply BitVec.eq_of_toNat_eq
 rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,word_num (by omega),word_num (by omega)]
 omega
end A156.VerifyWalk.Ranks
end

-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Decode.RvLoad
import ShrincsGolfCandidate.CamusA156.Scheme.Decode.RvHeader
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 23000
namespace Alternative2738
namespace A156.LinkedDecode.Stage6
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.CodecMachine A156.LinkedDecode A156.LinkedDecode.Fetch A156.LinkedDecode.Stage1
open A156.LinkedDecode.Stage2 A156.LinkedDecode.Branch A156.LinkedDecode.Header
def chainSlice : List (BitVec 32):=[
 0xffc62283#32,0x00062303#32,0x0012d29b#32,0x01f31313#32,0x005362b3#32,0x0058a023#32,0x00460613#32,0x00488893#32,
 0xff0610e3#32,0x00000613#32,0x00060663#32,0x00000013#32,0x00000013#32,0x0a810813#32,0x000038b7#32,0x9718889b#32,
 0x00fbd2b7#32,0x7282b283#32,0x31c85337#32,0xb1030313#32,0x9121be37#32,0x243e0e13#32,0x020e1e13#32,0x00007eb7#32,
 0x0e4e8e93#32,0x00003f37#32,0x031f0f1b#32,0x0aa00f93#32,0x00410413#32,0x36a344b7#32,0x62048493#32,0x02049493#32,
 0x02a00913#32,0x00000993#32,0x0068da13#32,0xffca7a13#32,0x01480a33#32,0x000a6a83#32,0x02099993#32,0x0159e9b3#32,
 0x0259bab3#32,0x01cada93#32,0x026a8b33#32,0x015a2023#32,0xffca0a13#32,0x416989b3#32,0xfd0a1ee3#32,0x02099a13#32,
 0x03ca3ab3#32,0x02eadb13#32,0x03db0bb3#32,0x417989bb#32,0x00261b93#32,0x03099c13#32,0x031c5c13#32,0x03ec0c33#32,
 0x014c5c13#32,0x03fc0cb3#32,0x419989bb#32,0x01740bb3#32,0x013b8023#32,0x018b80a3#32,0x002a9a93#32,0x031ad993#32,
 0x03e989b3#32,0x0149d993#32,0x03f989b3#32,0x413b09bb#32,0x013b8123#32,0x029a39b3#32,0x0349d993#32,0x013b81a3#32,
 0x00160613#32,0xf1388893#32,0xf5261ee3#32,0x0ac16803#32,0x0b016883#32,0x02089893#32,0x0108e833#32,0x0ab14883#32,
 0x03f80833#32,0x01180833#32,0x5d86b283#32,0x00100613#32,0x4502e263#32,0x00800e13#32,0x03c878b3#32,0x03c85633#32,
 0x23168a23#32,0x00700e13#32,0x03c678b3#32,0x03c65633#32,0x23168aa3#32,0x00800e13#32,0x03c678b3#32,0x03c65633#32,
 0x23168b23#32,0x00b00e13#32,0x03c678b3#32,0x03c65633#32,0x23168ba3#32,0x01600e13#32,0x03c678b3#32,0x03c65633#32,
 0x23168c23#32,0x50400e13#32,0x03c65eb3#32,0x0ce00e13#32,0x03cef333#32,0x03cedeb3#32,0x0be00e13#32,0x03cef2b3#32,
 0x03cedeb3#32,0x0ce00e13#32,0x03cef8b3#32,0x0e000463#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,
 0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,
 0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,
 0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,
 0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,
 0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,
 0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,
 0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x21068e13#32,0x08710e93#32,0x6a538393#32,
 0x000ecf03#32,0x01ee0023#32,0x001e0e13#32,0x001e8e93#32,0xfe7e18e3#32,0x00fbd3b7#32,0x50400393#32,0x027653b3#32,
 0x50400e13#32,0x00452e83#32,0x03c383b3#32,0x00056e03#32,0x407603b3#32,0x020e9e93#32,0x00c52603#32,0x01ceee33#32,
 0x00856e83#32,0x01c5b023#32,0x03f61613#32,0x01f65613#32,0x01d66633#32,0x00c5b423#32,0x02058593#32,0x00410613#32,
 0x0a100e13#32,0x08710e93#32,0x02000f13#32,0x0380006f#32,0x00064403#32,0x00749493#32,0x0074d493#32,0xfff5b823#32,
 0x03941f93#32,0x009fefb3#32,0xfff5bc23#32,0x00745413#32,0x0085b023#32,0x00160613#32,0x01858593#32,0x079e0e13#32,
 0x07d60e63#32,0xfc0e0413#32,0x00545f9b#32,0x002f9f93#32,0x01f50933#32,0x00096f83#32,0x00496983#32,0x01f47413#32,
 0x008fdfb3#32,0x408f04b3#32,0x009999b3#32,0x01f9efb3#32,0x00040a63#32,0x00896903#32,0x408009bb#32,0x01391933#32,
 0x01f96fb3#32,0x005e591b#32,0x00291913#32,0x01250933#32,0x00096983#32,0x00496a03#32,0x0089d9b3#32,0x009a14b3#32,
 0x0134e4b3#32,0xf60406e3#32,0x00896903#32,0x4080043b#32,0x00891433#32,0x009464b3#32,0xf59ff06f#32
]
theorem chainSlice_length : chainSlice.length=247:=rfl
class HasChain (im : Image) : Prop where
  here : CodeAt im 0x3544#64 chainSlice
variable {verifyImage : Image} [slice : HasChain verifyImage]
include slice in
theorem codeAt_sub (off len : Nat) (h : off + len ≤ 247) :
  CodeAt verifyImage (word (0x3544 + 4 * off)) ((chainSlice.drop off).take len):=by
 have hlen : ((chainSlice.drop off).take len).length=len:=by
  simp [chainSlice_length]; omega
 have hpc : (word (0x3544 + 4 * off)).toNat=0x3544 + 4 * off:=word_toNat (by omega)
 refine ⟨by rw [hpc]; omega,by rw [hpc]; omega,by rw [hpc,hlen]; omega,?_⟩
 have hdiv : ((word (0x3544 + 4 * off)).toNat - 0x1000) / 4=2385 + off:=by rw [hpc]; omega
 rw [hdiv]
 have hpref : chainSlice <+: verifyImage.code.drop 2385:=slice.here.2.2.2
 obtain ⟨rest,hrest⟩:=hpref
 have hdrop : verifyImage.code.drop (2385 + off)=chainSlice.drop off ++ rest:=by
  rw [← List.drop_drop,← hrest,List.drop_append_of_le_length (by rw [chainSlice_length]; omega)]
 rw [hdrop]
 have htake : (chainSlice.drop off).take len <+: chainSlice.drop off:=List.take_prefix _ _
 exact htake.trans (List.prefix_append _ _)
include slice in
theorem verifyImage_code_at (off : Nat) (hoff : off < 247) :
  verifyImage.code[2385 + off]? = chainSlice[off]? := by
 have hpref : chainSlice <+: verifyImage.code.drop 2385:=slice.here.2.2.2
 obtain ⟨rest,hrest⟩:=hpref
 have h1 : verifyImage.code[2385 + off]? = (verifyImage.code.drop 2385)[off]? := by
  rw [List.getElem?_drop]
 rw [h1,← hrest,List.getElem?_append_left (by rw [chainSlice_length]; omega)]
include slice in
theorem step_chain {s t : MachineState} {off : Nat} {w : BitVec 32} {m : Micro} {c : Nat}
    (hoff : off < 247)
    (hpc : s.pc=word (0x3544 + 4 * off))
    (hw : chainSlice[off]? = some w)
    (hdec : (decodeInstruction w).bind (fun i =>
      (classify i).map (fun m' => (m', instructionCycles i))) = some (m, c))
    (hm : m.exec s=some t) :
    Steps verifyImage s 1 c t:=by
  have hpc_nat : (word (0x3544 + 4 * off)).toNat=0x3544 + 4 * off:=word_toNat (by omega)
  apply step_word hpc (by rw [hpc_nat]; omega) (by rw [hpc_nat]; omega) _ hdec hm
  have hidx : ((word (0x3544 + 4 * off)).toNat - 0x1000) / 4=2385 + off:=by rw [hpc_nat]; omega
  rw [hidx,verifyImage_code_at (verifyImage:=verifyImage) off hoff,hw]
theorem word_mul_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hab : a * b < 2 ^ 64) :
    word a * word b=word (a * b):=by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul,word_toNat ha,word_toNat hb,word_toNat hab,Nat.mod_eq_of_lt hab]
theorem word_sub_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b ≤ a) :
    word a - word b=word (a - b):=by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub,word_toNat ha,word_toNat (by omega),word_toNat (by omega)]
  omega
theorem word_shr_eq {a k : Nat} (ha : a < 2 ^ 64) (hk : k < 64) :
    word a >>> (word k).toNat=word (a / 2 ^ k):=by
  apply BitVec.eq_of_toNat_eq
  have hdiv : a / 2 ^ k < 2 ^ 64:=lt_of_le_of_lt (Nat.div_le_self a _) ha
  rw [BitVec.toNat_ushiftRight, word_toNat ha, word_toNat (by omega : k < 2 ^ 64),
      Nat.shiftRight_eq_div_pow,word_toNat hdiv]
theorem word_shl_eq {a k : Nat} (ha : a < 2 ^ 64) (hk : k < 64) (hlt : a * 2 ^ k < 2 ^ 64) :
    word a <<< (word k).toNat=word (a * 2 ^ k):=by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, word_toNat ha, word_toNat (by omega : k < 2 ^ 64),
      Nat.shiftLeft_eq,word_toNat hlt,Nat.mod_eq_of_lt hlt]
theorem uint64_ofNat_toBitVec (n : Nat) : (UInt64.ofNat n).toBitVec=word n:=rfl
theorem uint64_shr_toBitVec (a : UInt64) {k : Nat} (hk : k < 64) :
    (a >>> UInt64.ofNat k).toBitVec=a.toBitVec >>> k:=by
  rw [UInt64.toBitVec_shiftRight]
  have hmod : ((UInt64.ofNat k).toBitVec % 64#64).toNat=k:=by
    change (word k % 64#64).toNat=k
    rw [BitVec.toNat_umod,word_toNat (by omega),show (64#64 : Word).toNat=64 by decide,Nat.mod_eq_of_lt hk]
  apply BitVec.eq_of_toNat_eq
  change (a.toBitVec >>> ((UInt64.ofNat k).toBitVec % 64#64).toNat).toNat=(a.toBitVec >>> k).toNat
  rw [hmod]
theorem uint64_shl_toBitVec (a : UInt64) {k : Nat} (hk : k < 64) :
    (a <<< UInt64.ofNat k).toBitVec=a.toBitVec <<< k:=by
  rw [UInt64.toBitVec_shiftLeft]
  have hmod : ((UInt64.ofNat k).toBitVec % 64#64).toNat=k:=by
    change (word k % 64#64).toNat=k
    rw [BitVec.toNat_umod,word_toNat (by omega),show (64#64 : Word).toNat=64 by decide,Nat.mod_eq_of_lt hk]
  apply BitVec.eq_of_toNat_eq
  change (a.toBitVec <<< ((UInt64.ofNat k).toBitVec % 64#64).toNat).toNat=(a.toBitVec <<< k).toNat
  rw [hmod]
theorem getU64_toBitVec (src : Nat→ Nat) (bp : Nat) :
   let wi:=bp / 32
   let sh:=bp % 32
   let acc : Word:=(word (src wi) >>> sh) ||| (word (src (wi + 1)) <<< (32 - sh))
   (getU64 src bp).toBitVec =
     if sh ≠ 0 then acc ||| (word (src (wi + 2)) <<< (64 - sh)) else acc:=by
 unfold getU64
 dsimp only
 have hsh : bp % 32 < 32:=Nat.mod_lt bp (by decide)
 by_cases h0 : bp % 32 ≠ 0
 · rw [if_pos h0,if_pos h0]
   simp only [UInt64.toBitVec_or,
     uint64_shr_toBitVec _ (by omega : bp % 32 < 64),
     uint64_shl_toBitVec _ (by omega : 32 - bp % 32 < 64),
     uint64_shl_toBitVec _ (by omega : 64 - bp % 32 < 64),
     uint64_ofNat_toBitVec]
 · rw [if_neg h0,if_neg h0]
   simp only [UInt64.toBitVec_or,
     uint64_shr_toBitVec _ (by omega : bp % 32 < 64),
     uint64_shl_toBitVec _ (by omega : 32 - bp % 32 < 64),
     uint64_ofNat_toBitVec]
theorem zeroExtend_sig_word {s : MachineState} {sig : Bytes 2738} (hs : Stored s 80 sig)
    {i : Nat} (hi : i < 686) :
    (s.getWord32 (word (80 + 4 * i))).zeroExtend 64=word (srcWord (A156.Codec.emit sig) i):=by
  have hw:=stored_sig_word s sig hs i hi
  have hlt : srcWord (A156.Codec.emit sig) i < 2 ^ 32:=by rw [← hw.2]; exact (s.getWord32 _).isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend,BitVec.toNat_setWidth,hw.2,word_toNat (by omega),Nat.mod_eq_of_lt (by omega)]
theorem signExtend_shl32_eq (w : BitVec 32) :
   w.signExtend 64 <<< 32=w.zeroExtend 64 <<< 32:=by
 apply BitVec.eq_of_getLsbD_eq; intro i hi
 simp only [BitVec.getLsbD_shiftLeft,BitVec.getLsbD_signExtend,BitVec.zeroExtend,
   BitVec.getLsbD_setWidth,hi,decide_true,Bool.true_and]
 by_cases h32 : i < 32
 · simp [h32]
 · simp [h32,show i - 32 < 32 by omega]
theorem mask64_getLsbD (k : Nat) (hk : k < 64) (i : Nat) (hi : i < 64) :
  (mask64 (UInt64.ofNat k)).toBitVec.getLsbD i=decide (i < k):=by
 have hm : (mask64 (UInt64.ofNat k)).toBitVec=word (2 ^ k - 1):=by
  unfold mask64
  apply BitVec.eq_of_toNat_eq
  rw [UInt64.toBitVec_sub,BitVec.toNat_sub,uint64_shl_toBitVec _ hk]
  have hpow : (1 : UInt64).toBitVec <<< k=word (2 ^ k):=by
   apply BitVec.eq_of_toNat_eq
   have hlt : 2 ^ k < 2 ^ 64:=Nat.pow_lt_pow_right (by decide) hk
   rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,word_toNat hlt]
   change (1 * 2 ^ k) % 2 ^ 64=2 ^ k
   rw [Nat.one_mul,Nat.mod_eq_of_lt hlt]
  rw [hpow]
  have hlt : 2 ^ k < 2 ^ 64:=Nat.pow_lt_pow_right (by decide) hk
  have h1 : (1 : UInt64).toBitVec.toNat=1:=rfl
  have hge1 : 1 ≤ 2 ^ k:=Nat.one_le_pow k 2 (by decide)
  rw [word_toNat hlt,h1,word_toNat (by omega)]
  omega
 rw [hm]
 have hlt : 2 ^ k - 1 < 2 ^ 64:=by
  have : 2 ^ k < 2 ^ 64:=Nat.pow_lt_pow_right (by decide) hk; omega
 rw [word,BitVec.getLsbD_ofNat,Nat.testBit_two_pow_sub_one]
 simp [hi]
theorem salt1_unpack_eq (w2 w3 : BitVec 32) :
   ((w3.signExtend 64 <<< 63) >>> 31) ||| w2.zeroExtend 64 =
     ((w2.zeroExtend 64 >>> 0) ||| (w3.zeroExtend 64 <<< 32)) &&& (mask64 33).toBitVec:=by
 apply BitVec.eq_of_getLsbD_eq; intro i hi
 have hm : (mask64 33).toBitVec.getLsbD i=decide (i < 33):=mask64_getLsbD 33 (by decide) i hi
 simp only [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_ushiftRight,
   BitVec.getLsbD_shiftLeft,BitVec.getLsbD_signExtend,BitVec.zeroExtend,
   BitVec.getLsbD_setWidth,hm,hi,decide_true,Bool.true_and,Nat.zero_add]
 by_cases h32 : i < 32
 · simp [h32,show i < 33 by omega,show 31 + i < 63 by omega]
 · by_cases heq : i=32
   · subst heq; simp
   · simp [h32, show ¬ (31 + i < 64) by omega, show ¬ (i < 33) by omega,
       BitVec.getLsbD_of_ge w2 i (by omega)]
theorem mid57_mask_eq (x : Word) :
   (x <<< 7) >>> 7=x &&& (mask64 57).toBitVec:=by
 apply BitVec.eq_of_getLsbD_eq; intro i hi
 have hm : (mask64 57).toBitVec.getLsbD i=decide (i < 57):=mask64_getLsbD 57 (by decide) i hi
 simp only [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and,hm]
 by_cases h57 : i < 57
 · simp [h57,show 7 + i < 64 by omega,show ¬ (7 + i < 7) by omega]
 · simp [h57,show ¬ (7 + i < 64) by omega]
theorem h_shl57_eq (h : Word) :
   h <<< 57=(h &&& 0x7f#64) <<< 57:=by
 apply BitVec.eq_of_getLsbD_eq; intro i hi
 simp only [BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and,hi,decide_true,Bool.true_and]
 by_cases h57 : i < 57
 · simp [h57]
 · have hlt : i - 57 < 7 := by omega
   have hbit : (0x7f#64 : Word).getLsbD (i - 57)=true:=by
     rw [BitVec.getLsbD_ofNat, show (0x7f : Nat) = 2 ^ 7 - 1 by decide,
         Nat.testBit_two_pow_sub_one]; simp [hlt,show i - 57 < 64 by omega]
   simp [h57,hbit]
theorem srliw_div32_eq {x : Nat} (hx : x < 2 ^ 31) :
    (wordResult .srl (BitVec.truncate 32 (word x)) (BitVec.truncate 32 5#64)).signExtend 64 =
      word (x / 32):=by
  have h32 : wordResult .srl (BitVec.truncate 32 (word x)) (BitVec.truncate 32 5#64) =
      BitVec.ofNat 32 (x / 32):=by
    apply BitVec.eq_of_toNat_eq
    simp only [wordResult,BitVec.truncate,BitVec.toNat_ushiftRight,BitVec.toNat_setWidth,
      word_toNat (by omega : x < 2 ^ 64),BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega : x < 2 ^ 32),Nat.mod_eq_of_lt (by omega : x / 32 < 2 ^ 32)]
  apply BitVec.eq_of_toNat_eq
  rw [h32,BitVec.toNat_signExtend,word_toNat (by omega)]
  have hmsb : (BitVec.ofNat 32 (x / 32)).msb=false:=by
    rw [BitVec.msb_eq_decide,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by omega)
  simp only [hmsb,Bool.false_eq_true,↓reduceIte,Nat.add_zero,BitVec.toNat_setWidth,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : x / 32 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : x / 32 < 2 ^ 64)]
theorem subw_neg_mod64 {sh : Nat} (h0 : 0 < sh) (h32 : sh < 32) :
    ((wordResult .sub (BitVec.truncate 32 0#64)
      (BitVec.truncate 32 (word sh))).signExtend 64).toNat % 64=64 - sh:=by
  have h32eq : wordResult .sub (BitVec.truncate 32 0#64) (BitVec.truncate 32 (word sh)) =
      BitVec.ofNat 32 (2 ^ 32 - sh):=by
    apply BitVec.eq_of_toNat_eq
    simp only [wordResult,BitVec.truncate,BitVec.toNat_sub,BitVec.toNat_setWidth,
      word_toNat (by omega : sh < 2 ^ 64),BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : sh < 2 ^ 32),Nat.mod_eq_of_lt (by omega : 2 ^ 32 - sh < 2 ^ 32)]
    omega
  rw [h32eq,BitVec.toNat_signExtend]
  have hmsb : (BitVec.ofNat 32 (2 ^ 32 - sh)).msb=true:=by
    rw [BitVec.msb_eq_decide,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_true (by omega)
  simp only [hmsb,↓reduceIte,BitVec.toNat_setWidth,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 2 ^ 32 - sh < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 2 ^ 32 - sh < 2 ^ 64)]
  omega
theorem andi31_mod32 {x : Nat} (hx : x < 2 ^ 64) :
    word x &&& 31#64=word (x % 32):=by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, word_toNat hx, word_toNat (by omega),
      show (31#64 : Word).toNat=2 ^ 5 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
theorem setReg_x0_eq (s : MachineState) (v : Word) : s.setReg .x0 v=s:=rfl
theorem getReg_x0_eq (s : MachineState) : s.getReg .x0=0#64:=rfl
include slice in
private theorem stage6_pre {s : MachineState} {sig : Bytes 2738} {tr : Nat}
    (hpc : s.pc=0x3818#64) (hsp : s.getReg .x2=word 0xfbc0b0)
    (ha0 : s.getReg .x10=word 80) (ha1 : s.getReg .x11=word 0xfbc450)
    (ha2 : s.getReg .x12=word (tr / 108416)) (htr : tr < R1R2.Wire.side)
    (hsig : Stored s 80 sig) :
    ∃ t : MachineState,Steps verifyImage s 23 29 t ∧
      t.pc=0x38a8#64 ∧
      t.getReg .x7=word (tr / 108416 % 1284) ∧
      t.getReg .x11=word 0xfbc470 ∧
      t.getReg .x12=word 0xfbc0b4 ∧
      t.getReg .x28=word 161 ∧
      t.getReg .x29=word 0xfbc137 ∧
      t.getReg .x30=word 32 ∧
      (∀ r ∉ ([.x7,.x11,.x12,.x28,.x29,.x30] : List Reg),t.getReg r=s.getReg r) ∧
      Outside 0xfbc450 0xfbc460 s t ∧
      t.getMem (word 0xfbc450)=(getU64 (srcWord (A156.Codec.emit sig)) 0).toBitVec ∧
      t.getMem (word 0xfbc458)=(getU64 (srcWord (A156.Codec.emit sig)) 64 &&& mask64 33).toBitVec:=by

  have htr_b : tr < 213255404556902400:=htr
  let q5:=tr / 108416
  have hq200 : rv64_divu (word q5) (word 1284)=word (q5 / 1284):=by
    apply BitVec.eq_of_toNat_eq
    rw [rv64_divu,if_neg (by decide),BitVec.toNat_udiv,word_toNat (by omega),word_toNat (by decide),word_toNat (by omega)]
  let src:=srcWord (A156.Codec.emit sig)
  let w0:=s.getWord32 (word 80)
  let w1:=s.getWord32 (word 84)
  let w2:=s.getWord32 (word 88)
  let w3:=s.getWord32 (word 92)
  have hw0_ze : w0.zeroExtend 64=word (src 0):=zeroExtend_sig_word hsig (i:=0) (by decide)
  have hw1_ze : w1.zeroExtend 64=word (src 1):=zeroExtend_sig_word hsig (i:=1) (by decide)
  have hw2_ze : w2.zeroExtend 64=word (src 2):=zeroExtend_sig_word hsig (i:=2) (by decide)
  have hw3_ze : w3.zeroExtend 64=word (src 3):=zeroExtend_sig_word hsig (i:=3) (by decide)
  have hsalt0 : (w1.signExtend 64 <<< 32) ||| w0.zeroExtend 64=(getU64 src 0).toBitVec:=by
    rw [signExtend_shl32_eq,hw0_ze,hw1_ze,getU64_toBitVec src 0]
    simp only [Nat.zero_div,Nat.zero_mod,ne_eq,not_true_eq_false,↓reduceIte,Nat.sub_zero,
      BitVec.ushiftRight_zero]
    exact BitVec.or_comm _ _
  have hsalt1 : ((w3.signExtend 64 <<< 63) >>> 31) ||| w2.zeroExtend 64 =
      (getU64 src 64 &&& mask64 33).toBitVec:=by
    rw [salt1_unpack_eq w2 w3,hw2_ze,hw3_ze,UInt64.toBitVec_and,getU64_toBitVec src 64]
    rfl
  let u1:=(s.setReg .x7 0xfbd000#64).setPC 0x381c#64
  have st1 : Steps verifyImage s 1 1 u1 :=
    step_chain (off:=181) (m := .alu .x7 .add (.imm 0xfbd000#64) (.imm 0#64)) (c:=1)
      (by decide) hpc rfl rfl (by simp only [Micro.exec,BinOp.eval,Src.eval,hpc,u1]; rfl)
  let u2:=(u1.setReg .x7 (word 1284)).setPC 0x3820#64
  have st2 : Steps verifyImage u1 1 1 u2:=by
    refine step_chain (off:=182) (m := .alu .x7 .add (.reg .x0) (.imm 1284#64)) (c:=1) (by decide) rfl rfl rfl ?_
    rfl
  let u3:=(u2.setReg .x7 (word (q5 / 1284))).setPC 0x3824#64
  have st3 : Steps verifyImage u2 1 4 u3:=by
    refine step_chain (off:=183) (m := .alu .x7 .divu (.reg .x12) (.reg .x7)) (c:=4) (by decide) rfl rfl rfl ?_
    have hr12 : u2.getReg .x12=word q5:=by
      simp only [u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact ha2
    have hr7 : u2.getReg .x7=word 1284:=by
      simp only [u2,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr12,hr7,hq200,u3]; rfl
  let u4:=(u3.setReg .x28 (word 1284)).setPC 0x3828#64
  have st4 : Steps verifyImage u3 1 1 u4 :=
    step_chain (off:=184) (m := .alu .x28 .add (.reg .x0) (.imm 1284#64)) (c:=1)
      (by decide) rfl rfl rfl (by simp only [Micro.exec,BinOp.eval,Src.eval,MachineState.getReg,u4]; rfl)
  let u5:=(u4.setReg .x29 (w1.signExtend 64)).setPC 0x382c#64
  have st5 : Steps verifyImage u4 1 1 u5:=by
    refine step_chain (off:=185) (m := .load .w .x29 .x10 4#64) (c:=1) (by decide) rfl rfl rfl ?_
    have hr10 : u4.getReg .x10=word 80:=by
      simp only [u4,u3,u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact ha0
    have ha : word 80 + 4#64=word 84:=by decide
    have hv : accessValid (word 84) 4=true:=accessValid_word (by unfold MEMORY_BYTES; decide) (by decide)
    simp only [Micro.exec,LoadKind.width,LoadKind.read,hr10,ha,hv,↓reduceIte,u5]; rfl
  let u6:=(u5.setReg .x7 (word ((q5 / 1284) * 1284))).setPC 0x3830#64
  have st6 : Steps verifyImage u5 1 4 u6:=by
    refine step_chain (off:=186) (m := .alu .x7 .mul (.reg .x7) (.reg .x28)) (c:=4) (by decide) rfl rfl rfl ?_
    have hr7 : u5.getReg .x7=word (q5 / 1284):=by
      simp only [u5,u4,u3,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr28 : u5.getReg .x28=word 1284:=by
      simp only [u5,u4,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr7,hr28]
    rw [word_mul_eq (by omega) (by decide) (by omega)]; rfl
  let u7:=(u6.setReg .x28 (w0.zeroExtend 64)).setPC 0x3834#64
  have st7 : Steps verifyImage u6 1 1 u7:=by
    refine step_chain (off:=187) (m := .load .wu .x28 .x10 0#64) (c:=1) (by decide) rfl rfl rfl ?_
    have hr10 : u6.getReg .x10=word 80:=by
      simp only [u6,u5,u4,u3,u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact ha0
    have ha : word 80 + 0#64=word 80:=by simp
    have hv : accessValid (word 80) 4=true:=accessValid_word (by unfold MEMORY_BYTES; decide) (by decide)
    simp only [Micro.exec,LoadKind.width,LoadKind.read,hr10,ha,hv,↓reduceIte,u7]; rfl
  let u8:=(u7.setReg .x7 (word (q5 % 1284))).setPC 0x3838#64
  have st8 : Steps verifyImage u7 1 1 u8:=by
    refine step_chain (off:=188) (m := .alu .x7 .sub (.reg .x12) (.reg .x7)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr12 : u7.getReg .x12=word q5:=by
      simp only [u7,u6,u5,u4,u3,u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact ha2
    have hr7 : u7.getReg .x7=word ((q5 / 1284) * 1284):=by
      simp only [u7,u6,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hmod : q5 - (q5 / 1284) * 1284=q5 % 1284:=by omega
    simp only [Micro.exec,BinOp.eval,Src.eval,hr12,hr7]
    rw [word_sub_eq (by omega) (by omega),hmod]; rfl
  let u9:=(u8.setReg .x29 (w1.signExtend 64 <<< 32)).setPC 0x383c#64
  have st9 : Steps verifyImage u8 1 1 u9:=by
    refine step_chain (off:=189) (m := .alu .x29 .sll (.reg .x29) (.imm 32#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr29 : u8.getReg .x29=w1.signExtend 64:=by
      simp only [u8,u7,u6,u5,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr29,u9]; rfl
  let u10:=(u9.setReg .x12 (w3.signExtend 64)).setPC 0x3840#64
  have st10 : Steps verifyImage u9 1 1 u10:=by
    refine step_chain (off:=190) (m := .load .w .x12 .x10 12#64) (c:=1) (by decide) rfl rfl rfl ?_
    have hr10 : u9.getReg .x10=word 80:=by
      simp only [u9,u8,u7,u6,u5,u4,u3,u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact ha0
    have ha : word 80 + 12#64=word 92:=by decide
    have hv : accessValid (word 92) 4=true:=accessValid_word (by unfold MEMORY_BYTES; decide) (by decide)
    simp only [Micro.exec,LoadKind.width,LoadKind.read,hr10,ha,hv,↓reduceIte,u10]; rfl
  let u11:=(u10.setReg .x28 (getU64 src 0).toBitVec).setPC 0x3844#64
  have st11 : Steps verifyImage u10 1 1 u11:=by
    refine step_chain (off:=191) (m := .alu .x28 .or (.reg .x29) (.reg .x28)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr29 : u10.getReg .x29=w1.signExtend 64 <<< 32:=by
      simp only [u10,u9,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr28 : u10.getReg .x28=w0.zeroExtend 64:=by
      simp only [u10,u9,u8,u7,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr29,hr28,hsalt0,u11]; rfl
  let u12:=(u11.setReg .x29 (w2.zeroExtend 64)).setPC 0x3848#64
  have st12 : Steps verifyImage u11 1 1 u12:=by
    refine step_chain (off:=192) (m := .load .wu .x29 .x10 8#64) (c:=1) (by decide) rfl rfl rfl ?_
    have hr10 : u11.getReg .x10=word 80:=by
      simp only [u11,u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact ha0
    have ha : word 80 + 8#64=word 88:=by decide
    have hv : accessValid (word 88) 4=true:=accessValid_word (by unfold MEMORY_BYTES; decide) (by decide)
    simp only [Micro.exec,LoadKind.width,LoadKind.read,hr10,ha,hv,↓reduceIte,u12]; rfl
  let u13:=(u12.setMem (word 0xfbc450) (getU64 src 0).toBitVec).setPC 0x384c#64
  have st13 : Steps verifyImage u12 1 1 u13:=by
    refine step_chain (off:=193) (m := .store .d .x11 .x28 0#64) (c:=1) (by decide) rfl rfl rfl ?_
    have hr11 : u12.getReg .x11=word 0xfbc450:=by
      simp only [u12,u11,u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact ha1
    have hr28 : u12.getReg .x28=(getU64 src 0).toBitVec:=by
      simp only [u12,u11,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have ha : word 0xfbc450 + 0#64=word 0xfbc450:=by simp
    have hv : accessValid (word 0xfbc450) 8=true:=accessValid_word (by unfold MEMORY_BYTES; decide) (by decide)
    simp only [Micro.exec,StoreKind.width,StoreKind.write,hr11,hr28,ha,hv,↓reduceIte,u13]; rfl
  let u14:=(u13.setReg .x12 (w3.signExtend 64 <<< 63)).setPC 0x3850#64
  have st14 : Steps verifyImage u13 1 1 u14:=by
    refine step_chain (off:=194) (m := .alu .x12 .sll (.reg .x12) (.imm 63#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr12 : u13.getReg .x12=w3.signExtend 64:=by
      simp only [u13,u12,u11,u10,getReg_setPC,getReg_setMem,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr12,u14]; rfl
  let u15:=(u14.setReg .x12 ((w3.signExtend 64 <<< 63) >>> 31)).setPC 0x3854#64
  have st15 : Steps verifyImage u14 1 1 u15:=by
    refine step_chain (off:=195) (m := .alu .x12 .srl (.reg .x12) (.imm 31#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr12 : u14.getReg .x12=w3.signExtend 64 <<< 63:=by
      simp only [u14,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr12,u15]; rfl
  let u16:=(u15.setReg .x12 (getU64 src 64 &&& mask64 33).toBitVec).setPC 0x3858#64
  have st16 : Steps verifyImage u15 1 1 u16:=by
    refine step_chain (off:=196) (m := .alu .x12 .or (.reg .x12) (.reg .x29)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr12 : u15.getReg .x12=(w3.signExtend 64 <<< 63) >>> 31:=by
      simp only [u15,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr29 : u15.getReg .x29=w2.zeroExtend 64:=by
      simp only [u15,u14,u13,u12,getReg_setPC,getReg_setMem,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr12,hr29,hsalt1,u16]; rfl
  let u17:=(u16.setMem (word 0xfbc458) (getU64 src 64 &&& mask64 33).toBitVec).setPC 0x385c#64
  have st17 : Steps verifyImage u16 1 1 u17:=by
    refine step_chain (off:=197) (m := .store .d .x11 .x12 8#64) (c:=1) (by decide) rfl rfl rfl ?_
    have hr11 : u16.getReg .x11=word 0xfbc450:=by
      simp only [u16,u15,u14,u13,u12,u11,u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,
        getReg_setPC,getReg_setMem,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact ha1
    have hr12 : u16.getReg .x12=(getU64 src 64 &&& mask64 33).toBitVec:=by
      simp only [u16,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have ha : word 0xfbc450 + 8#64=word 0xfbc458:=by decide
    have hv : accessValid (word 0xfbc458) 8=true:=accessValid_word (by unfold MEMORY_BYTES; decide) (by decide)
    simp only [Micro.exec,StoreKind.width,StoreKind.write,hr11,hr12,ha,hv,↓reduceIte,u17]; rfl
  let u18:=(u17.setReg .x11 (word 0xfbc470)).setPC 0x3860#64
  have st18 : Steps verifyImage u17 1 1 u18:=by
    refine step_chain (off:=198) (m := .alu .x11 .add (.reg .x11) (.imm 32#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr11 : u17.getReg .x11=word 0xfbc450:=by
      simp only [u17,u16,u15,u14,u13,u12,u11,u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,
        getReg_setPC,getReg_setMem,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact ha1
    simp only [Micro.exec,BinOp.eval,Src.eval,hr11,u18]; rfl
  let u19:=(u18.setReg .x12 (word 0xfbc0b4)).setPC 0x3864#64
  have st19 : Steps verifyImage u18 1 1 u19:=by
    refine step_chain (off:=199) (m := .alu .x12 .add (.reg .x2) (.imm 4#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr2 : u18.getReg .x2=word 0xfbc0b0:=by
      simp only [u18,u17,u16,u15,u14,u13,u12,u11,u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,
        getReg_setPC,getReg_setMem,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact hsp
    simp only [Micro.exec,BinOp.eval,Src.eval,hr2,u19]; rfl
  let u20:=(u19.setReg .x28 (word 161)).setPC 0x3868#64
  have st20 : Steps verifyImage u19 1 1 u20 :=
    step_chain (off:=200) (m := .alu .x28 .add (.reg .x0) (.imm 161#64)) (c:=1)
      (by decide) rfl rfl rfl (by simp only [Micro.exec,BinOp.eval,Src.eval,MachineState.getReg,u20]; rfl)
  let u21:=(u20.setReg .x29 (word 0xfbc137)).setPC 0x386c#64
  have st21 : Steps verifyImage u20 1 1 u21:=by
    refine step_chain (off:=201) (m := .alu .x29 .add (.reg .x2) (.imm 135#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr2 : u20.getReg .x2=word 0xfbc0b0:=by
      simp only [u20,u19,u18,u17,u16,u15,u14,u13,u12,u11,u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,
        getReg_setPC,getReg_setMem,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact hsp
    simp only [Micro.exec,BinOp.eval,Src.eval,hr2,u21]; rfl
  let u22:=(u21.setReg .x30 (word 32)).setPC 0x3870#64
  have st22 : Steps verifyImage u21 1 1 u22 :=
    step_chain (off:=202) (m := .alu .x30 .add (.reg .x0) (.imm 32#64)) (c:=1)
      (by decide) rfl rfl rfl (by simp only [Micro.exec,BinOp.eval,Src.eval,MachineState.getReg,u22]; rfl)
  let u23:=u22.setPC 0x38a8#64
  have st23 : Steps verifyImage u22 1 1 u23 :=
    step_chain (off:=203) (m := .jal .x0 56#64) (c:=1)
      (by decide) rfl rfl rfl (by simp only [Micro.exec,setReg_x0_eq,u23]; rfl)
  have hsteps : Steps verifyImage s 23 29 u23 :=
    Steps.of_eq (st1.trans (st2.trans (st3.trans (st4.trans (st5.trans (st6.trans (st7.trans
      (st8.trans (st9.trans (st10.trans (st11.trans (st12.trans (st13.trans (st14.trans
        (st15.trans (st16.trans (st17.trans (st18.trans (st19.trans (st20.trans (st21.trans
          (st22.trans st23)))))))))))))))))))))) rfl rfl
  have hpres : ∀ r ∉ ([.x7,.x11,.x12,.x28,.x29,.x30] : List Reg),u23.getReg r=s.getReg r:=by
    intro r hr
    have h7 : r ≠ .x7:=fun h=>hr (by simp [h])
    have h11 : r ≠ .x11:=fun h=>hr (by simp [h])
    have h12 : r ≠ .x12:=fun h=>hr (by simp [h])
    have h28 : r ≠ .x28:=fun h=>hr (by simp [h])
    have h29 : r ≠ .x29:=fun h=>hr (by simp [h])
    have h30 : r ≠ .x30:=fun h=>hr (by simp [h])
    simp only [u23,u22,u21,u20,u19,u18,u17,u16,u15,u14,u13,u12,u11,u10,u9,u8,u7,
      u6,u5,u4,u3,u2,u1,getReg_setPC,getReg_setMem,
      getReg_setReg_ne _ (Ne.symm h7),getReg_setReg_ne _ (Ne.symm h11),
      getReg_setReg_ne _ (Ne.symm h12),getReg_setReg_ne _ (Ne.symm h28),
      getReg_setReg_ne _ (Ne.symm h29),getReg_setReg_ne _ (Ne.symm h30)]
  have hout : Outside 0xfbc450 0xfbc460 s u23 :=
    Outside.trans (Outside.setMem_self u12 (by decide) (by decide) _)
      (Outside.setMem_self u16 (by decide) (by decide) _)
  have h23m : ∀ a,u23.getMem a=(u16.setMem (word 0xfbc458) (getU64 src 64 &&& mask64 33).toBitVec).getMem a :=
    fun _=>rfl
  have h16m : ∀ a,u16.getMem a=(u12.setMem (word 0xfbc450) (getU64 src 0).toBitVec).getMem a :=
    fun _=>rfl
  refine ⟨u23,hsteps,rfl,
    by simp only [u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8,
      getReg_setPC,getReg_setMem,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; rfl,
    by simp only [u23,u22,u21,u20,u19,u18,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte],
    by simp only [u23,u22,u21,u20,u19,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte],
    by simp only [u23,u22,u21,u20,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte],
    by simp only [u23,u22,u21,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte],
    by simp only [u23,u22,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte],
    hpres,hout,?_,?_⟩
  · rw [h23m,MachineState.getMem_setMem_ne (by decide),h16m,MachineState.getMem_setMem_eq]
  · rw [h23m,MachineState.getMem_setMem_eq]
def chainIterSteps (k : Nat) : Nat :=
 if (97 + 121 * k) % 32=0 then 34 else 43
def chainPrefixSteps : Nat→ Nat
 | 0=>0
 | k + 1=>chainPrefixSteps k + chainIterSteps k
private theorem chainPrefixSteps_131 : chainPrefixSteps 131=5597:=by decide
include slice in
private theorem stage6_lo64 {s : MachineState} {sig : Bytes 2738} {k : Nat} (hk : k < 131)
    (hpc : s.pc=0x38a8#64) (ha0 : s.getReg .x10=word 80)
    (ht3 : s.getReg .x28=word (161 + 121 * k)) (ht5 : s.getReg .x30=word 32)
    (hsig : Stored s 80 sig) :
    let bp:=97 + 121 * k
    let sh:=bp % 32
    let stp:=if sh=0 then 12 else 16
    ∃ t : MachineState,Steps verifyImage s stp stp t ∧
      t.pc=0x38e8#64 ∧
      t.getReg .x31=(getU64 (srcWord (A156.Codec.emit sig)) bp).toBitVec ∧
      t.getReg .x8=word sh ∧
      t.getReg .x9=word (32 - sh) ∧
      (∀ r ∉ ([.x8,.x9,.x18,.x19,.x31] : List Reg),t.getReg r=s.getReg r) ∧
      (∀ a,t.getMem a=s.getMem a):=by
  let bp:=97 + 121 * k
  let wi:=bp / 32
  let sh:=bp % 32
  let src:=srcWord (A156.Codec.emit sig)
  have hbp_lt : bp < 16000:=by omega
  have hwi_lt : wi + 2 < 686:=by omega
  have hsh_lt : sh < 32:=Nat.mod_lt bp (by decide)
  have hw0 : (s.getWord32 (word (80 + 4 * wi))).zeroExtend 64=word (src wi) :=
    zeroExtend_sig_word hsig (i:=wi) (by omega)
  have hw1 : (s.getWord32 (word (80 + 4 * (wi + 1)))).zeroExtend 64=word (src (wi + 1)) :=
    zeroExtend_sig_word hsig (i:=wi + 1) (by omega)
  have hw2 : (s.getWord32 (word (80 + 4 * (wi + 2)))).zeroExtend 64=word (src (wi + 2)) :=
    zeroExtend_sig_word hsig (i:=wi + 2) (by omega)
  let u1:=(s.setReg .x8 (word bp)).setPC 0x38ac#64
  have st1 : Steps verifyImage s 1 1 u1:=by
    refine step_chain (off:=217) (m := .alu .x8 .add (.reg .x28) (.imm (-64#64))) (c:=1) (by decide) hpc rfl rfl ?_
    have hadd : word (161 + 121 * k) + (-64#64)=word bp:=by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, word_toNat (by omega), show (-64#64 : Word).toNat = 2 ^ 64 - 64 by rfl,
          word_toNat (by omega)]; omega
    simp only [Micro.exec,BinOp.eval,Src.eval,ht3,hadd,hpc,u1]; rfl
  let u2:=(u1.setReg .x31 (word wi)).setPC 0x38b0#64
  have st2 : Steps verifyImage u1 1 1 u2:=by
    refine step_chain (off:=218) (m := .alu .x31 (.w .srl) (.reg .x8) (.imm 5#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr8 : u1.getReg .x8=word bp:=by
      simp only [u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr8]
    rw [srliw_div32_eq (by omega : bp < 2 ^ 31)]; rfl
  let u3:=(u2.setReg .x31 (word (4 * wi))).setPC 0x38b4#64
  have st3 : Steps verifyImage u2 1 1 u3:=by
    refine step_chain (off:=219) (m := .alu .x31 .sll (.reg .x31) (.imm 2#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr31 : u2.getReg .x31=word wi:=by
      simp only [u2,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hshl : word wi <<< 2=word (4 * wi):=by
      have h:=word_shl_eq (a:=wi) (k:=2) (by omega) (by decide) (by omega)
      rw [word_toNat (by decide : 2 < 2 ^ 64),show wi * 2 ^ 2=4 * wi by omega] at h; exact h
    simp only [Micro.exec,BinOp.eval,Src.eval,hr31]
    change some ((u2.setReg .x31 (word wi <<< 2)).setPC 0x38b4#64)=_
    rw [hshl]
  let u4:=(u3.setReg .x18 (word (80 + 4 * wi))).setPC 0x38b8#64
  have st4 : Steps verifyImage u3 1 1 u4:=by
    refine step_chain (off:=220) (m := .alu .x18 .add (.reg .x10) (.reg .x31)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr10 : u3.getReg .x10=word 80:=by
      simp only [u3,u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact ha0
    have hr31 : u3.getReg .x31=word (4 * wi):=by
      simp only [u3,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr10,hr31]
    rw [word_add_eq (by decide) (by omega) (by omega)]; rfl
  let u5:=(u4.setReg .x31 (word (src wi))).setPC 0x38bc#64
  have st5 : Steps verifyImage u4 1 1 u5:=by
    refine step_chain (off:=221) (m := .load .wu .x31 .x18 0#64) (c:=1) (by decide) rfl rfl rfl ?_
    have hr18 : u4.getReg .x18=word (80 + 4 * wi):=by
      simp only [u4,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have ha : word (80 + 4 * wi) + 0#64=word (80 + 4 * wi):=by simp
    have hv : accessValid (word (80 + 4 * wi)) 4=true :=
      accessValid_word (by unfold MEMORY_BYTES; omega) (by omega)
    simp only [Micro.exec,LoadKind.width,LoadKind.read,hr18,ha,hv,↓reduceIte]
    change some ((u4.setReg .x31 ((s.getWord32 (word (80 + 4 * wi))).zeroExtend 64)).setPC 0x38bc#64)=_
    rw [hw0]
  let u6:=(u5.setReg .x19 (word (src (wi + 1)))).setPC 0x38c0#64
  have st6 : Steps verifyImage u5 1 1 u6:=by
    refine step_chain (off:=222) (m := .load .wu .x19 .x18 4#64) (c:=1) (by decide) rfl rfl rfl ?_
    have hr18 : u5.getReg .x18=word (80 + 4 * wi):=by
      simp only [u5,u4,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have ha : word (80 + 4 * wi) + 4#64=word (80 + 4 * (wi + 1)):=by
      have h:=word_add_eq (a:=80 + 4 * wi) (b:=4) (by omega) (by decide) (by omega)
      have heq : 80 + 4 * wi + 4=80 + 4 * (wi + 1):=by omega
      rw [heq] at h; exact h
    have hv : accessValid (word (80 + 4 * (wi + 1))) 4=true :=
      accessValid_word (by unfold MEMORY_BYTES; omega) (by omega)
    simp only [Micro.exec,LoadKind.width,LoadKind.read,hr18,ha,hv,↓reduceIte]
    change some ((u5.setReg .x19 ((s.getWord32 (word (80 + 4 * (wi + 1)))).zeroExtend 64)).setPC 0x38c0#64)=_
    rw [hw1]
  let u7:=(u6.setReg .x8 (word sh)).setPC 0x38c4#64
  have st7 : Steps verifyImage u6 1 1 u7:=by
    refine step_chain (off:=223) (m := .alu .x8 .and (.reg .x8) (.imm 31#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr8 : u6.getReg .x8=word bp:=by
      simp only [u6,u5,u4,u3,u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr8]
    rw [andi31_mod32 (by omega)]; rfl
  let u8:=(u7.setReg .x31 (word (src wi) >>> sh)).setPC 0x38c8#64
  have st8 : Steps verifyImage u7 1 1 u8:=by
    refine step_chain (off:=224) (m := .alu .x31 .srl (.reg .x31) (.reg .x8)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr31 : u7.getReg .x31=word (src wi):=by
      simp only [u7,u6,u5,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr8 : u7.getReg .x8=word sh:=by
      simp only [u7,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hmod : (word sh).toNat % 64=sh:=by rw [word_toNat (by omega)]; omega
    simp only [Micro.exec,BinOp.eval,Src.eval,hr31,hr8,hmod,u8]; rfl
  let u9:=(u8.setReg .x9 (word (32 - sh))).setPC 0x38cc#64
  have st9 : Steps verifyImage u8 1 1 u9:=by
    refine step_chain (off:=225) (m := .alu .x9 .sub (.reg .x30) (.reg .x8)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr30 : u8.getReg .x30=word 32:=by
      simp only [u8,u7,u6,u5,u4,u3,u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact ht5
    have hr8 : u8.getReg .x8=word sh:=by
      simp only [u8,u7,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr30,hr8]
    rw [word_sub_eq (by decide) (by omega)]; rfl
  let u10:=(u9.setReg .x19 (word (src (wi + 1)) <<< (32 - sh))).setPC 0x38d0#64
  have st10 : Steps verifyImage u9 1 1 u10:=by
    refine step_chain (off:=226) (m := .alu .x19 .sll (.reg .x19) (.reg .x9)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr19 : u9.getReg .x19=word (src (wi + 1)):=by
      simp only [u9,u8,u7,u6,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr9 : u9.getReg .x9=word (32 - sh):=by
      simp only [u9,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hmod : (word (32 - sh)).toNat % 64=32 - sh:=by rw [word_toNat (by omega)]; omega
    simp only [Micro.exec,BinOp.eval,Src.eval,hr19,hr9,hmod,u10]; rfl
  let acc : Word:=(word (src wi) >>> sh) ||| (word (src (wi + 1)) <<< (32 - sh))
  let u11:=(u10.setReg .x31 acc).setPC 0x38d4#64
  have st11 : Steps verifyImage u10 1 1 u11:=by
    refine step_chain (off:=227) (m := .alu .x31 .or (.reg .x19) (.reg .x31)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr19 : u10.getReg .x19=word (src (wi + 1)) <<< (32 - sh):=by
      simp only [u10,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr31 : u10.getReg .x31=word (src wi) >>> sh:=by
      simp only [u10,u9,u8,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr19,hr31,BitVec.or_comm,u11]; rfl
  have h11 : Steps verifyImage s 11 11 u11 :=
    Steps.of_eq (st1.trans (st2.trans (st3.trans (st4.trans (st5.trans (st6.trans
      (st7.trans (st8.trans (st9.trans (st10.trans st11)))))))))) rfl rfl
  have hu11_pres : ∀ r ∉ ([.x8,.x9,.x18,.x19,.x31] : List Reg),u11.getReg r=s.getReg r:=by
    intro r hr
    have h8 : r ≠ .x8:=fun h=>hr (by simp [h])
    have h9 : r ≠ .x9:=fun h=>hr (by simp [h])
    have h18 : r ≠ .x18:=fun h=>hr (by simp [h])
    have h19 : r ≠ .x19:=fun h=>hr (by simp [h])
    have h31 : r ≠ .x31:=fun h=>hr (by simp [h])
    simp only [u11,u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,getReg_setPC,
      getReg_setReg_ne _ (Ne.symm h8),getReg_setReg_ne _ (Ne.symm h9),
      getReg_setReg_ne _ (Ne.symm h18),getReg_setReg_ne _ (Ne.symm h19),
      getReg_setReg_ne _ (Ne.symm h31)]
  by_cases hsh0 : sh=0
  · dsimp only; rw [if_pos hsh0]
    let u12:=u11.setPC 0x38e8#64
    have st12 : Steps verifyImage u11 1 1 u12:=by
      refine step_chain (off:=228) (m := .branch .eq .x8 .x0 20#64) (c:=1) (by decide) rfl rfl rfl ?_
      have hr8 : u11.getReg .x8=0#64:=by
        simp only [u11,u10,u9,u8,u7,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,hsh0]; rfl
      simp only [Micro.exec,CmpOp.eval,hr8,getReg_x0_eq,u12]; rfl
    have hgu : (getU64 src bp).toBitVec=acc:=by
      rw [getU64_toBitVec src bp]; simp [sh,hsh0,acc,wi]
    refine ⟨u12,Steps.trans_eq h11 st12 rfl rfl,rfl,
      by simp only [u12,u11,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact hgu.symm,
      by simp only [u12,u11,u10,u9,u8,u7,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; rfl,
      by simp only [u12,u11,u10,u9,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; rfl,
      fun r hr=>hu11_pres r hr,fun _=>rfl⟩
  · dsimp only; rw [if_neg hsh0]
    let u12:=u11.setPC 0x38d8#64
    have st12 : Steps verifyImage u11 1 1 u12:=by
      refine step_chain (off:=228) (m := .branch .eq .x8 .x0 20#64) (c:=1) (by decide) rfl rfl rfl ?_
      have hr8 : u11.getReg .x8=word sh:=by
        simp only [u11,u10,u9,u8,u7,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
      have hne : word sh ≠ 0#64:=word_ne_of_ne (by omega) (by decide) hsh0
      have hcmp : (word sh == 0#64)=false:=beq_false_of_ne hne
      simp only [Micro.exec,CmpOp.eval,hr8,getReg_x0_eq,hcmp,Bool.false_eq_true,↓reduceIte,u12]; rfl
    let u13:=(u12.setReg .x18 (word (src (wi + 2)))).setPC 0x38dc#64
    have st13 : Steps verifyImage u12 1 1 u13:=by
      refine step_chain (off:=229) (m := .load .wu .x18 .x18 8#64) (c:=1) (by decide) rfl rfl rfl ?_
      have hr18 : u12.getReg .x18=word (80 + 4 * wi):=by
        simp only [u12,u11,u10,u9,u8,u7,u6,u5,u4,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
      have ha : word (80 + 4 * wi) + 8#64=word (80 + 4 * (wi + 2)):=by
        have h:=word_add_eq (a:=80 + 4 * wi) (b:=8) (by omega) (by decide) (by omega)
        have heq : 80 + 4 * wi + 8=80 + 4 * (wi + 2):=by omega
        rw [heq] at h; exact h
      have hv : accessValid (word (80 + 4 * (wi + 2))) 4=true :=
        accessValid_word (by unfold MEMORY_BYTES; omega) (by omega)
      simp only [Micro.exec,LoadKind.width,LoadKind.read,hr18,ha,hv,↓reduceIte]
      change some ((u12.setReg .x18 ((s.getWord32 (word (80 + 4 * (wi + 2)))).zeroExtend 64)).setPC 0x38dc#64)=_
      rw [hw2]
    let negSh : Word:=(wordResult .sub (BitVec.truncate 32 0#64) (BitVec.truncate 32 (word sh))).signExtend 64
    let u14:=(u13.setReg .x19 negSh).setPC 0x38e0#64
    have st14 : Steps verifyImage u13 1 1 u14:=by
      refine step_chain (off:=230) (m := .alu .x19 (.w .sub) (.reg .x0) (.reg .x8)) (c:=1) (by decide) rfl rfl rfl ?_
      have hr8 : u13.getReg .x8=word sh:=by
        simp only [u13,u12,u11,u10,u9,u8,u7,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
      simp only [Micro.exec,BinOp.eval,Src.eval,getReg_x0_eq,hr8,u14]; rfl
    let u15:=(u14.setReg .x18 (word (src (wi + 2)) <<< (64 - sh))).setPC 0x38e4#64
    have st15 : Steps verifyImage u14 1 1 u15:=by
      refine step_chain (off:=231) (m := .alu .x18 .sll (.reg .x18) (.reg .x19)) (c:=1) (by decide) rfl rfl rfl ?_
      have hr18 : u14.getReg .x18=word (src (wi + 2)):=by
        simp only [u14,u13,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
      have hr19 : u14.getReg .x19=negSh:=by
        simp only [u14,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
      have hmod : negSh.toNat % 64=64 - sh:=subw_neg_mod64 (by omega) hsh_lt
      simp only [Micro.exec,BinOp.eval,Src.eval,hr18,hr19,hmod,u15]; rfl
    let u16:=(u15.setReg .x31 (getU64 src bp).toBitVec).setPC 0x38e8#64
    have st16 : Steps verifyImage u15 1 1 u16:=by
      refine step_chain (off:=232) (m := .alu .x31 .or (.reg .x18) (.reg .x31)) (c:=1) (by decide) rfl rfl rfl ?_
      have hr18 : u15.getReg .x18=word (src (wi + 2)) <<< (64 - sh):=by
        simp only [u15,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
      have hr31 : u15.getReg .x31=acc:=by
        simp only [u15,u14,u13,u12,u11,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
      have hgu : (word (src (wi + 2)) <<< (64 - sh)) ||| acc=(getU64 src bp).toBitVec:=by
        rw [getU64_toBitVec src bp,if_pos hsh0,BitVec.or_comm]
      simp only [Micro.exec,BinOp.eval,Src.eval,hr18,hr31,hgu,u16]; rfl
    have htail : Steps verifyImage u11 5 5 u16 :=
      Steps.of_eq (st12.trans (st13.trans (st14.trans (st15.trans st16)))) rfl rfl
    have hpres : ∀ r ∉ ([.x8,.x9,.x18,.x19,.x31] : List Reg),u16.getReg r=s.getReg r:=by
      intro r hr
      have h18 : r ≠ .x18:=fun h=>hr (by simp [h])
      have h19 : r ≠ .x19:=fun h=>hr (by simp [h])
      have h31 : r ≠ .x31:=fun h=>hr (by simp [h])
      have e1 : u16.getReg r=u11.getReg r:=by
        simp only [u16,u15,u14,u13,u12,getReg_setPC,
          getReg_setReg_ne _ (Ne.symm h18),getReg_setReg_ne _ (Ne.symm h19),
          getReg_setReg_ne _ (Ne.symm h31)]
      exact e1.trans (hu11_pres r hr)
    refine ⟨u16,Steps.trans_eq h11 htail rfl rfl,rfl,
      by simp only [u16,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; rfl,
      by simp only [u16,u15,u14,u13,u12,u11,u10,u9,u8,u7,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; rfl,
      by simp only [u16,u15,u14,u13,u12,u11,u10,u9,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; rfl,
      hpres,fun _=>rfl⟩
include slice in
private theorem stage6_hi64 {s : MachineState} {sig : Bytes 2738} {k : Nat} (hk : k < 131)
    (hpc : s.pc=0x38e8#64) (ha0 : s.getReg .x10=word 80)
    (ht3 : s.getReg .x28=word (161 + 121 * k))
    (hs0 : s.getReg .x8=word ((97 + 121 * k) % 32))
    (hs1 : s.getReg .x9=word (32 - (97 + 121 * k) % 32))
    (hsig : Stored s 80 sig) :
    let bp2:=161 + 121 * k
    let sh:=(97 + 121 * k) % 32
    let stp:=if sh=0 then 9 else 14
    ∃ t : MachineState,Steps verifyImage s stp stp t ∧
      t.pc=0x3874#64 ∧
      t.getReg .x9=(getU64 (srcWord (A156.Codec.emit sig)) bp2).toBitVec ∧
      (∀ r ∉ ([.x8,.x9,.x18,.x19,.x20] : List Reg),t.getReg r=s.getReg r) ∧
      (∀ a,t.getMem a=s.getMem a):=by
  let bp2:=161 + 121 * k
  let wi:=bp2 / 32
  let sh:=(97 + 121 * k) % 32
  have hsh_eq : bp2 % 32=sh:=by omega
  let src:=srcWord (A156.Codec.emit sig)
  have hbp_lt : bp2 < 16100:=by omega
  have hwi_lt : wi + 2 < 686:=by omega
  have hsh_lt : sh < 32:=Nat.mod_lt _ (by decide)
  have hw0 : (s.getWord32 (word (80 + 4 * wi))).zeroExtend 64=word (src wi) :=
    zeroExtend_sig_word hsig (i:=wi) (by omega)
  have hw1 : (s.getWord32 (word (80 + 4 * (wi + 1)))).zeroExtend 64=word (src (wi + 1)) :=
    zeroExtend_sig_word hsig (i:=wi + 1) (by omega)
  have hw2 : (s.getWord32 (word (80 + 4 * (wi + 2)))).zeroExtend 64=word (src (wi + 2)) :=
    zeroExtend_sig_word hsig (i:=wi + 2) (by omega)
  let u1:=(s.setReg .x18 (word wi)).setPC 0x38ec#64
  have st1 : Steps verifyImage s 1 1 u1:=by
    refine step_chain (off:=233) (m := .alu .x18 (.w .srl) (.reg .x28) (.imm 5#64)) (c:=1) (by decide) hpc rfl rfl ?_
    simp only [Micro.exec,BinOp.eval,Src.eval,ht3,hpc]
    rw [srliw_div32_eq (by omega : bp2 < 2 ^ 31)]; rfl
  let u2:=(u1.setReg .x18 (word (4 * wi))).setPC 0x38f0#64
  have st2 : Steps verifyImage u1 1 1 u2:=by
    refine step_chain (off:=234) (m := .alu .x18 .sll (.reg .x18) (.imm 2#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr18 : u1.getReg .x18=word wi:=by
      simp only [u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hshl : word wi <<< 2=word (4 * wi):=by
      have h:=word_shl_eq (a:=wi) (k:=2) (by omega) (by decide) (by omega)
      rw [word_toNat (by decide : 2 < 2 ^ 64),show wi * 2 ^ 2=4 * wi by omega] at h; exact h
    simp only [Micro.exec,BinOp.eval,Src.eval,hr18]
    change some ((u1.setReg .x18 (word wi <<< 2)).setPC 0x38f0#64)=_
    rw [hshl]
  let u3:=(u2.setReg .x18 (word (80 + 4 * wi))).setPC 0x38f4#64
  have st3 : Steps verifyImage u2 1 1 u3:=by
    refine step_chain (off:=235) (m := .alu .x18 .add (.reg .x10) (.reg .x18)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr10 : u2.getReg .x10=word 80:=by
      simp only [u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact ha0
    have hr18 : u2.getReg .x18=word (4 * wi):=by
      simp only [u2,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr10,hr18]
    rw [word_add_eq (by decide) (by omega) (by omega)]; rfl
  let u4:=(u3.setReg .x19 (word (src wi))).setPC 0x38f8#64
  have st4 : Steps verifyImage u3 1 1 u4:=by
    refine step_chain (off:=236) (m := .load .wu .x19 .x18 0#64) (c:=1) (by decide) rfl rfl rfl ?_
    have hr18 : u3.getReg .x18=word (80 + 4 * wi):=by
      simp only [u3,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have ha : word (80 + 4 * wi) + 0#64=word (80 + 4 * wi):=by simp
    have hv : accessValid (word (80 + 4 * wi)) 4=true :=
      accessValid_word (by unfold MEMORY_BYTES; omega) (by omega)
    simp only [Micro.exec,LoadKind.width,LoadKind.read,hr18,ha,hv,↓reduceIte]
    change some ((u3.setReg .x19 ((s.getWord32 (word (80 + 4 * wi))).zeroExtend 64)).setPC 0x38f8#64)=_
    rw [hw0]
  let u5:=(u4.setReg .x20 (word (src (wi + 1)))).setPC 0x38fc#64
  have st5 : Steps verifyImage u4 1 1 u5:=by
    refine step_chain (off:=237) (m := .load .wu .x20 .x18 4#64) (c:=1) (by decide) rfl rfl rfl ?_
    have hr18 : u4.getReg .x18=word (80 + 4 * wi):=by
      simp only [u4,u3,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have ha : word (80 + 4 * wi) + 4#64=word (80 + 4 * (wi + 1)):=by
      have h:=word_add_eq (a:=80 + 4 * wi) (b:=4) (by omega) (by decide) (by omega)
      have heq : 80 + 4 * wi + 4=80 + 4 * (wi + 1):=by omega
      rw [heq] at h; exact h
    have hv : accessValid (word (80 + 4 * (wi + 1))) 4=true :=
      accessValid_word (by unfold MEMORY_BYTES; omega) (by omega)
    simp only [Micro.exec,LoadKind.width,LoadKind.read,hr18,ha,hv,↓reduceIte]
    change some ((u4.setReg .x20 ((s.getWord32 (word (80 + 4 * (wi + 1)))).zeroExtend 64)).setPC 0x38fc#64)=_
    rw [hw1]
  let u6:=(u5.setReg .x19 (word (src wi) >>> sh)).setPC 0x3900#64
  have st6 : Steps verifyImage u5 1 1 u6:=by
    refine step_chain (off:=238) (m := .alu .x19 .srl (.reg .x19) (.reg .x8)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr19 : u5.getReg .x19=word (src wi):=by
      simp only [u5,u4,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr8 : u5.getReg .x8=word sh:=by
      simp only [u5,u4,u3,u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact hs0
    have hmod : (word sh).toNat % 64=sh:=by rw [word_toNat (by omega)]; omega
    simp only [Micro.exec,BinOp.eval,Src.eval,hr19,hr8,hmod,u6]; rfl
  let u7:=(u6.setReg .x9 (word (src (wi + 1)) <<< (32 - sh))).setPC 0x3904#64
  have st7 : Steps verifyImage u6 1 1 u7:=by
    refine step_chain (off:=239) (m := .alu .x9 .sll (.reg .x20) (.reg .x9)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr20 : u6.getReg .x20=word (src (wi + 1)):=by
      simp only [u6,u5,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr9 : u6.getReg .x9=word (32 - sh):=by
      simp only [u6,u5,u4,u3,u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact hs1
    have hmod : (word (32 - sh)).toNat % 64=32 - sh:=by rw [word_toNat (by omega)]; omega
    simp only [Micro.exec,BinOp.eval,Src.eval,hr20,hr9,hmod,u7]; rfl
  let acc : Word:=(word (src wi) >>> sh) ||| (word (src (wi + 1)) <<< (32 - sh))
  let u8:=(u7.setReg .x9 acc).setPC 0x3908#64
  have st8 : Steps verifyImage u7 1 1 u8:=by
    refine step_chain (off:=240) (m := .alu .x9 .or (.reg .x9) (.reg .x19)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr9 : u7.getReg .x9=word (src (wi + 1)) <<< (32 - sh):=by
      simp only [u7,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr19 : u7.getReg .x19=word (src wi) >>> sh:=by
      simp only [u7,u6,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr9,hr19,BitVec.or_comm,u8]; rfl
  have h8 : Steps verifyImage s 8 8 u8 :=
    Steps.of_eq (st1.trans (st2.trans (st3.trans (st4.trans (st5.trans (st6.trans (st7.trans st8))))))) rfl rfl
  have hu8_pres : ∀ r ∉ ([.x8,.x9,.x18,.x19,.x20] : List Reg),u8.getReg r=s.getReg r:=by
    intro r hr
    have h9 : r ≠ .x9:=fun h=>hr (by simp [h])
    have h18 : r ≠ .x18:=fun h=>hr (by simp [h])
    have h19 : r ≠ .x19:=fun h=>hr (by simp [h])
    have h20 : r ≠ .x20:=fun h=>hr (by simp [h])
    simp only [u8,u7,u6,u5,u4,u3,u2,u1,getReg_setPC,
      getReg_setReg_ne _ (Ne.symm h9),getReg_setReg_ne _ (Ne.symm h18),
      getReg_setReg_ne _ (Ne.symm h19),getReg_setReg_ne _ (Ne.symm h20)]
  by_cases hsh0 : sh=0
  · dsimp only; rw [if_pos hsh0]
    let u9:=u8.setPC 0x3874#64
    have st9 : Steps verifyImage u8 1 1 u9:=by
      refine step_chain (off:=241) (m := .branch .eq .x8 .x0 (-148#64)) (c:=1) (by decide) rfl rfl rfl ?_
      have hr8 : u8.getReg .x8=0#64:=by
        simp only [u8,u7,u6,u5,u4,u3,u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
        rw [hs0]; change word sh=0#64; rw [hsh0]; rfl
      have hpc8 : u8.pc=0x3908#64:=rfl
      simp only [Micro.exec,CmpOp.eval,hr8,getReg_x0_eq,hpc8,u9]; rfl
    have hgu : (getU64 src bp2).toBitVec=acc:=by
      rw [getU64_toBitVec src bp2]; simp [hsh_eq,hsh0,acc,wi]
    refine ⟨u9,Steps.trans_eq h8 st9 rfl rfl,rfl,
      by simp only [u9,u8,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact hgu.symm,
      fun r hr=>hu8_pres r hr,fun _=>rfl⟩
  · dsimp only; rw [if_neg hsh0]
    let u9:=u8.setPC 0x390c#64
    have st9 : Steps verifyImage u8 1 1 u9:=by
      refine step_chain (off:=241) (m := .branch .eq .x8 .x0 (-148#64)) (c:=1) (by decide) rfl rfl rfl ?_
      have hr8 : u8.getReg .x8=word sh:=by
        simp only [u8,u7,u6,u5,u4,u3,u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact hs0
      have hne : word sh ≠ 0#64:=word_ne_of_ne (by omega) (by decide) hsh0
      have hcmp : (word sh == 0#64)=false:=beq_false_of_ne hne
      have hpc8 : u8.pc=0x3908#64:=rfl
      simp only [Micro.exec,CmpOp.eval,hr8,getReg_x0_eq,hcmp,Bool.false_eq_true,↓reduceIte,hpc8,u9]; rfl
    let u10:=(u9.setReg .x18 (word (src (wi + 2)))).setPC 0x3910#64
    have st10 : Steps verifyImage u9 1 1 u10:=by
      refine step_chain (off:=242) (m := .load .wu .x18 .x18 8#64) (c:=1) (by decide) rfl rfl rfl ?_
      have hr18 : u9.getReg .x18=word (80 + 4 * wi):=by
        simp only [u9,u8,u7,u6,u5,u4,u3,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
      have ha : word (80 + 4 * wi) + 8#64=word (80 + 4 * (wi + 2)):=by
        have h:=word_add_eq (a:=80 + 4 * wi) (b:=8) (by omega) (by decide) (by omega)
        have heq : 80 + 4 * wi + 8=80 + 4 * (wi + 2):=by omega
        rw [heq] at h; exact h
      have hv : accessValid (word (80 + 4 * (wi + 2))) 4=true :=
        accessValid_word (by unfold MEMORY_BYTES; omega) (by omega)
      simp only [Micro.exec,LoadKind.width,LoadKind.read,hr18,ha,hv,↓reduceIte]
      change some ((u9.setReg .x18 ((s.getWord32 (word (80 + 4 * (wi + 2)))).zeroExtend 64)).setPC 0x3910#64)=_
      rw [hw2]
    let negSh : Word:=(wordResult .sub (BitVec.truncate 32 0#64) (BitVec.truncate 32 (word sh))).signExtend 64
    let u11:=(u10.setReg .x8 negSh).setPC 0x3914#64
    have st11 : Steps verifyImage u10 1 1 u11:=by
      refine step_chain (off:=243) (m := .alu .x8 (.w .sub) (.reg .x0) (.reg .x8)) (c:=1) (by decide) rfl rfl rfl ?_
      have hr8 : u10.getReg .x8=word sh:=by
        simp only [u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact hs0
      simp only [Micro.exec,BinOp.eval,Src.eval,getReg_x0_eq,hr8,u11]; rfl
    let u12:=(u11.setReg .x8 (word (src (wi + 2)) <<< (64 - sh))).setPC 0x3918#64
    have st12 : Steps verifyImage u11 1 1 u12:=by
      refine step_chain (off:=244) (m := .alu .x8 .sll (.reg .x18) (.reg .x8)) (c:=1) (by decide) rfl rfl rfl ?_
      have hr18 : u11.getReg .x18=word (src (wi + 2)):=by
        simp only [u11,u10,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
      have hr8 : u11.getReg .x8=negSh:=by
        simp only [u11,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
      have hmod : negSh.toNat % 64=64 - sh:=subw_neg_mod64 (by omega) hsh_lt
      simp only [Micro.exec,BinOp.eval,Src.eval,hr18,hr8,hmod,u12]; rfl
    let u13:=(u12.setReg .x9 (getU64 src bp2).toBitVec).setPC 0x391c#64
    have st13 : Steps verifyImage u12 1 1 u13:=by
      refine step_chain (off:=245) (m := .alu .x9 .or (.reg .x8) (.reg .x9)) (c:=1) (by decide) rfl rfl rfl ?_
      have hr8 : u12.getReg .x8=word (src (wi + 2)) <<< (64 - sh):=by
        simp only [u12,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
      have hr9 : u12.getReg .x9=acc:=by
        simp only [u12,u11,u10,u9,u8,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
      have hgu : (word (src (wi + 2)) <<< (64 - sh)) ||| acc=(getU64 src bp2).toBitVec:=by
        rw [getU64_toBitVec src bp2,hsh_eq,if_pos hsh0,BitVec.or_comm]
      simp only [Micro.exec,BinOp.eval,Src.eval,hr8,hr9,hgu,u13]; rfl
    let u14:=u13.setPC 0x3874#64
    have st14 : Steps verifyImage u13 1 1 u14:=by
      refine step_chain (off:=246) (m := .jal .x0 (-168#64)) (c:=1) (by decide) rfl rfl rfl ?_
      have hpc13 : u13.pc=0x391c#64:=rfl
      simp only [Micro.exec,setReg_x0_eq,hpc13,u14]; rfl
    have htail : Steps verifyImage u8 6 6 u14 :=
      Steps.of_eq (st9.trans (st10.trans (st11.trans (st12.trans (st13.trans st14))))) rfl rfl
    have hpres : ∀ r ∉ ([.x8,.x9,.x18,.x19,.x20] : List Reg),u14.getReg r=s.getReg r:=by
      intro r hr
      have h8 : r ≠ .x8:=fun h=>hr (by simp [h])
      have h9 : r ≠ .x9:=fun h=>hr (by simp [h])
      have h18 : r ≠ .x18:=fun h=>hr (by simp [h])
      have e1 : u14.getReg r=u8.getReg r:=by
        simp only [u14,u13,u12,u11,u10,u9,getReg_setPC,
          getReg_setReg_ne _ (Ne.symm h8),getReg_setReg_ne _ (Ne.symm h9),
          getReg_setReg_ne _ (Ne.symm h18)]
      exact e1.trans (hu8_pres r hr)
    refine ⟨u14,Steps.trans_eq h8 htail rfl rfl,rfl,
      by simp only [u14,u13,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; rfl,
      hpres,fun _=>rfl⟩
include slice in
private theorem stage6_store {s : MachineState} {lo64 hi64 : Word} {hval k : Nat} (hk : k < 131)
    (hh : hval < 256)
    (hpc : s.pc=0x3874#64)
    (ha1 : s.getReg .x11=word (0xfbc470 + 24 * k))
    (ha2 : s.getReg .x12=word (0xfbc0b4 + k))
    (ht3 : s.getReg .x28=word (161 + 121 * k))
    (ht4 : s.getReg .x29=word 0xfbc137)
    (ht6 : s.getReg .x31=lo64) (hs1 : s.getReg .x9=hi64)
    (hdig : (s.getByte (word (0xfbc0b4 + k))).toNat=hval) :
    let hU : UInt64:=UInt64.ofNat hval
    let mid57 : Word:=hi64 &&& (mask64 57).toBitVec
    let nodeHi : Word:=mid57 ||| ((hU &&& 0x7f) <<< 57).toBitVec
    let nodeTop : Word:=(hU >>> 7).toBitVec
    ∃ t : MachineState,Steps verifyImage s 13 13 t ∧
      t.pc=(if k + 1 < 131 then 0x38a8#64 else 0x3920#64) ∧
      t.getReg .x11=word (0xfbc470 + 24 * (k + 1)) ∧
      t.getReg .x12=word (0xfbc0b4 + (k + 1)) ∧
      t.getReg .x28=word (161 + 121 * (k + 1)) ∧
      (∀ r ∉ ([.x8,.x9,.x11,.x12,.x28,.x31] : List Reg),t.getReg r=s.getReg r) ∧
      Outside (0xfbc460 + 24 * k) (0xfbc460 + 24 * (k + 1)) s t ∧
      t.getMem (word (0xfbc460 + 24 * k))=lo64 ∧
      t.getMem (word (0xfbc468 + 24 * k))=nodeHi ∧
      t.getMem (word (0xfbc470 + 24 * k))=nodeTop:=by
  let hU : UInt64:=UInt64.ofNat hval
  let mid57 : Word:=hi64 &&& (mask64 57).toBitVec
  let nodeHi : Word:=mid57 ||| ((hU &&& 0x7f) <<< 57).toBitVec
  let nodeTop : Word:=(hU >>> 7).toBitVec
  have hbyte : (s.getByte (word (0xfbc0b4 + k))).zeroExtend 64=word hval:=by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend,BitVec.toNat_setWidth,hdig,word_toNat (by omega),Nat.mod_eq_of_lt (by omega)]
  have hhi_eq : (word hval <<< 57) ||| mid57=nodeHi:=by
    rw [BitVec.or_comm]
    have h1 : word hval <<< 57=((hU &&& 0x7f) <<< 57).toBitVec:=by
      rw [h_shl57_eq (word hval)]
      have h2:=uint64_shl_toBitVec (hU &&& 0x7f) (k:=57) (by decide)
      change (word hval &&& 0x7f#64) <<< 57=((hU &&& 0x7f) <<< UInt64.ofNat 57).toBitVec
      rw [h2,UInt64.toBitVec_and]; rfl
    rw [h1]
  have htop_eq : word hval >>> 7=nodeTop:=by
    exact (uint64_shr_toBitVec hU (k:=7) (by decide)).symm
  let u1:=(s.setReg .x8 (word hval)).setPC 0x3878#64
  have st1 : Steps verifyImage s 1 1 u1:=by
    refine step_chain (off:=204) (m := .load .bu .x8 .x12 0#64) (c:=1) (by decide) hpc rfl rfl ?_
    have ha : word (0xfbc0b4 + k) + 0#64=word (0xfbc0b4 + k):=by simp
    have hv : accessValid (word (0xfbc0b4 + k)) 1=true :=
      accessValid_word (by unfold MEMORY_BYTES; omega) (by omega)
    simp only [Micro.exec,LoadKind.width,LoadKind.read,ha2,ha,hv,↓reduceIte,hbyte,hpc,u1]; rfl
  let u2:=(u1.setReg .x9 (hi64 <<< 7)).setPC 0x387c#64
  have st2 : Steps verifyImage u1 1 1 u2:=by
    refine step_chain (off:=205) (m := .alu .x9 .sll (.reg .x9) (.imm 7#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr9 : u1.getReg .x9=hi64:=by
      simp only [u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact hs1
    simp only [Micro.exec,BinOp.eval,Src.eval,hr9,u2]; rfl
  let u3:=(u2.setReg .x9 mid57).setPC 0x3880#64
  have st3 : Steps verifyImage u2 1 1 u3:=by
    refine step_chain (off:=206) (m := .alu .x9 .srl (.reg .x9) (.imm 7#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr9 : u2.getReg .x9=hi64 <<< 7:=by
      simp only [u2,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr9]
    change some ((u2.setReg .x9 ((hi64 <<< 7) >>> 7)).setPC 0x3880#64)=_
    rw [mid57_mask_eq]
  let u4:=(u3.setMem (word (0xfbc460 + 24 * k)) lo64).setPC 0x3884#64
  have st4 : Steps verifyImage u3 1 1 u4:=by
    refine step_chain (off:=207) (m := .store .d .x11 .x31 (-16#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr11 : u3.getReg .x11=word (0xfbc470 + 24 * k):=by
      simp only [u3,u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact ha1
    have hr31 : u3.getReg .x31=lo64:=by
      simp only [u3,u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact ht6
    have ha : word (0xfbc470 + 24 * k) + (-16#64)=word (0xfbc460 + 24 * k):=by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, word_toNat (by omega), show (-16#64 : Word).toNat = 2 ^ 64 - 16 by rfl,
          word_toNat (by omega)]; omega
    have hv : accessValid (word (0xfbc460 + 24 * k)) 8=true :=
      accessValid_word (by unfold MEMORY_BYTES; omega) (by omega)
    simp only [Micro.exec,StoreKind.width,StoreKind.write,hr11,hr31,ha,hv,↓reduceIte,u4]; rfl
  let u5:=(u4.setReg .x31 (word hval <<< 57)).setPC 0x3888#64
  have st5 : Steps verifyImage u4 1 1 u5:=by
    refine step_chain (off:=208) (m := .alu .x31 .sll (.reg .x8) (.imm 57#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr8 : u4.getReg .x8=word hval:=by
      simp only [u4,u3,u2,u1,getReg_setPC,getReg_setMem,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr8,u5]; rfl
  let u6:=(u5.setReg .x31 nodeHi).setPC 0x388c#64
  have st6 : Steps verifyImage u5 1 1 u6:=by
    refine step_chain (off:=209) (m := .alu .x31 .or (.reg .x31) (.reg .x9)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr31 : u5.getReg .x31=word hval <<< 57:=by
      simp only [u5,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr9 : u5.getReg .x9=mid57:=by
      simp only [u5,u4,u3,getReg_setPC,getReg_setMem,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr31,hr9,hhi_eq,u6]; rfl
  let u7:=(u6.setMem (word (0xfbc468 + 24 * k)) nodeHi).setPC 0x3890#64
  have st7 : Steps verifyImage u6 1 1 u7:=by
    refine step_chain (off:=210) (m := .store .d .x11 .x31 (-8#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr11 : u6.getReg .x11=word (0xfbc470 + 24 * k):=by
      simp only [u6,u5,u4,u3,u2,u1,getReg_setPC,getReg_setMem,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact ha1
    have hr31 : u6.getReg .x31=nodeHi:=by
      simp only [u6,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have ha : word (0xfbc470 + 24 * k) + (-8#64)=word (0xfbc468 + 24 * k):=by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, word_toNat (by omega), show (-8#64 : Word).toNat = 2 ^ 64 - 8 by rfl,
          word_toNat (by omega)]; omega
    have hv : accessValid (word (0xfbc468 + 24 * k)) 8=true :=
      accessValid_word (by unfold MEMORY_BYTES; omega) (by omega)
    simp only [Micro.exec,StoreKind.width,StoreKind.write,hr11,hr31,ha,hv,↓reduceIte,u7]; rfl
  let u8:=(u7.setReg .x8 nodeTop).setPC 0x3894#64
  have st8 : Steps verifyImage u7 1 1 u8:=by
    refine step_chain (off:=211) (m := .alu .x8 .srl (.reg .x8) (.imm 7#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr8 : u7.getReg .x8=word hval:=by
      simp only [u7,u6,u5,u4,u3,u2,u1,getReg_setPC,getReg_setMem,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr8]
    change some ((u7.setReg .x8 (word hval >>> 7)).setPC 0x3894#64)=_
    rw [htop_eq]
  let u9:=(u8.setMem (word (0xfbc470 + 24 * k)) nodeTop).setPC 0x3898#64
  have st9 : Steps verifyImage u8 1 1 u9:=by
    refine step_chain (off:=212) (m := .store .d .x11 .x8 0#64) (c:=1) (by decide) rfl rfl rfl ?_
    have hr11 : u8.getReg .x11=word (0xfbc470 + 24 * k):=by
      simp only [u8,u7,u6,u5,u4,u3,u2,u1,getReg_setPC,getReg_setMem,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact ha1
    have hr8 : u8.getReg .x8=nodeTop:=by
      simp only [u8,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have ha : word (0xfbc470 + 24 * k) + 0#64=word (0xfbc470 + 24 * k):=by simp
    have hv : accessValid (word (0xfbc470 + 24 * k)) 8=true :=
      accessValid_word (by unfold MEMORY_BYTES; omega) (by omega)
    simp only [Micro.exec,StoreKind.width,StoreKind.write,hr11,hr8,ha,hv,↓reduceIte,u9]; rfl
  let u10:=(u9.setReg .x12 (word (0xfbc0b4 + (k + 1)))).setPC 0x389c#64
  have st10 : Steps verifyImage u9 1 1 u10:=by
    refine step_chain (off:=213) (m := .alu .x12 .add (.reg .x12) (.imm 1#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr12 : u9.getReg .x12=word (0xfbc0b4 + k):=by
      simp only [u9,u8,u7,u6,u5,u4,u3,u2,u1,getReg_setPC,getReg_setMem,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact ha2
    have hadd : word (0xfbc0b4 + k) + 1#64=word (0xfbc0b4 + (k + 1)):=by
      simpa [word,Nat.add_assoc] using word_add_eq (a:=0xfbc0b4 + k) (b:=1) (by omega) (by decide) (by omega)
    simp only [Micro.exec,BinOp.eval,Src.eval,hr12,hadd,u10]; rfl
  let u11:=(u10.setReg .x11 (word (0xfbc470 + 24 * (k + 1)))).setPC 0x38a0#64
  have st11 : Steps verifyImage u10 1 1 u11:=by
    refine step_chain (off:=214) (m := .alu .x11 .add (.reg .x11) (.imm 24#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr11 : u10.getReg .x11=word (0xfbc470 + 24 * k):=by
      simp only [u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,getReg_setPC,getReg_setMem,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact ha1
    have hadd : word (0xfbc470 + 24 * k) + 24#64=word (0xfbc470 + 24 * (k + 1)):=by
      have h:=word_add_eq (a:=0xfbc470 + 24 * k) (b:=24) (by omega) (by decide) (by omega)
      have heq : 0xfbc470 + 24 * k + 24=0xfbc470 + 24 * (k + 1):=by omega
      rw [heq] at h; exact h
    simp only [Micro.exec,BinOp.eval,Src.eval,hr11,hadd,u11]; rfl
  let u12:=(u11.setReg .x28 (word (161 + 121 * (k + 1)))).setPC 0x38a4#64
  have st12 : Steps verifyImage u11 1 1 u12:=by
    refine step_chain (off:=215) (m := .alu .x28 .add (.reg .x28) (.imm 121#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr28 : u11.getReg .x28=word (161 + 121 * k):=by
      simp only [u11,u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,getReg_setPC,getReg_setMem,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact ht3
    have hadd : word (161 + 121 * k) + 121#64=word (161 + 121 * (k + 1)):=by
      have h:=word_add_eq (a:=161 + 121 * k) (b:=121) (by omega) (by decide) (by omega)
      have heq : 161 + 121 * k + 121=161 + 121 * (k + 1):=by omega
      rw [heq] at h; exact h
    simp only [Micro.exec,BinOp.eval,Src.eval,hr28,hadd,u12]; rfl
  let nextPc : Word:=if k + 1 < 131 then 0x38a8#64 else 0x3920#64
  let u13:=u12.setPC nextPc
  have st13 : Steps verifyImage u12 1 1 u13:=by
    refine step_chain (off:=216) (m := .branch .eq .x12 .x29 124#64) (c:=1) (by decide) rfl rfl rfl ?_
    have hr12 : u12.getReg .x12=word (0xfbc0b4 + (k + 1)):=by
      simp only [u12,u11,u10,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr29 : u12.getReg .x29=word 0xfbc137:=by
      simp only [u12,u11,u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,getReg_setPC,getReg_setMem,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact ht4
    have hpc12 : u12.pc=0x38a4#64:=rfl
    simp only [Micro.exec,CmpOp.eval,hr12,hr29,hpc12]
    by_cases hlt : k + 1 < 131
    · have hne : word (0xfbc0b4 + (k + 1)) ≠ word 0xfbc137 :=
        word_ne_of_ne (by omega) (by decide) (by omega)
      have hcmp : (word (0xfbc0b4 + (k + 1)) == word 0xfbc137)=false:=beq_false_of_ne hne
      simp only [hcmp,Bool.false_eq_true,↓reduceIte,nextPc,hlt,u13]; rfl
    · have heq : 0xfbc0b4 + (k + 1) = 0xfbc137 := by omega
      simp only [heq,beq_self_eq_true,↓reduceIte,nextPc,hlt,u13]; rfl
  have hsteps : Steps verifyImage s 13 13 u13 :=
    Steps.of_eq (st1.trans (st2.trans (st3.trans (st4.trans (st5.trans (st6.trans (st7.trans
      (st8.trans (st9.trans (st10.trans (st11.trans (st12.trans st13)))))))))))) rfl rfl
  have hpres : ∀ r ∉ ([.x8,.x9,.x11,.x12,.x28,.x31] : List Reg),u13.getReg r=s.getReg r:=by
    intro r hr
    have h8 : r ≠ .x8:=fun h=>hr (by simp [h])
    have h9 : r ≠ .x9:=fun h=>hr (by simp [h])
    have h11 : r ≠ .x11:=fun h=>hr (by simp [h])
    have h12 : r ≠ .x12:=fun h=>hr (by simp [h])
    have h28 : r ≠ .x28:=fun h=>hr (by simp [h])
    have h31 : r ≠ .x31:=fun h=>hr (by simp [h])
    simp only [u13,u12,u11,u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,getReg_setPC,getReg_setMem,
      getReg_setReg_ne _ (Ne.symm h8),getReg_setReg_ne _ (Ne.symm h9),
      getReg_setReg_ne _ (Ne.symm h11),getReg_setReg_ne _ (Ne.symm h12),
      getReg_setReg_ne _ (Ne.symm h28),getReg_setReg_ne _ (Ne.symm h31)]
  have hout : Outside (0xfbc460 + 24 * k) (0xfbc460 + 24 * (k + 1)) s u13 :=
    Outside.trans (Outside.setMem_self u3 (by rw [word_toNat (by omega)]) (by rw [word_toNat (by omega)]; omega) _)
      (Outside.trans (Outside.setMem_self u6 (by rw [word_toNat (by omega)]; omega) (by rw [word_toNat (by omega)]; omega) _)
        (Outside.setMem_self u8 (by rw [word_toNat (by omega)]; omega) (by rw [word_toNat (by omega)]; omega) _))
  have hm13 : ∀ a,u13.getMem a=(u8.setMem (word (0xfbc470 + 24 * k)) nodeTop).getMem a:=fun _=>rfl
  have hm8 : ∀ a,u8.getMem a=(u6.setMem (word (0xfbc468 + 24 * k)) nodeHi).getMem a:=fun _=>rfl
  have hm6 : ∀ a,u6.getMem a=(u3.setMem (word (0xfbc460 + 24 * k)) lo64).getMem a:=fun _=>rfl
  refine ⟨u13,hsteps,rfl,
    by simp only [u13,u12,u11,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte],
    by simp only [u13,u12,u11,u10,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte],
    by simp only [u13,u12,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte],
    hpres,hout,?_,?_,?_⟩
  · rw [hm13, MachineState.getMem_setMem_ne (word_ne_of_ne (by omega) (by omega) (by omega)),
        hm8,MachineState.getMem_setMem_ne (word_ne_of_ne (by omega) (by omega) (by omega)),
        hm6,MachineState.getMem_setMem_eq]
  · rw [hm13, MachineState.getMem_setMem_ne (word_ne_of_ne (by omega) (by omega) (by omega)),
        hm8,MachineState.getMem_setMem_eq]
  · rw [hm13,MachineState.getMem_setMem_eq]
include slice in
private theorem stage6_loop {s : MachineState} {sig : Bytes 2738} {digs : Nat→ Nat}
    (hpc : s.pc=0x38a8#64)
    (ha0 : s.getReg .x10=word 80)
    (ha1 : s.getReg .x11=word 0xfbc470)
    (ha2 : s.getReg .x12=word 0xfbc0b4)
    (ht3 : s.getReg .x28=word 161)
    (ht4 : s.getReg .x29=word 0xfbc137)
    (ht5 : s.getReg .x30=word 32)
    (hsig : Stored s 80 sig)
    (hdigs : ∀ k < 131,(s.getByte (word (0xfbc0b4 + k))).toNat=digs k)
    (hdig_lt : ∀ k < 131,digs k < 256) :
    ∀ m ≤ 131,
    ∃ t : MachineState,Steps verifyImage s (chainPrefixSteps m) (chainPrefixSteps m) t ∧
      t.pc=(if m < 131 then 0x38a8#64 else 0x3920#64) ∧
      t.getReg .x11=word (0xfbc470 + 24 * m) ∧
      t.getReg .x12=word (0xfbc0b4 + m) ∧
      t.getReg .x28=word (161 + 121 * m) ∧
      (∀ r ∉ ([.x8,.x9,.x11,.x12,.x18,.x19,.x20,.x28,.x31] : List Reg),t.getReg r=s.getReg r) ∧
      Outside 0xfbc460 (0xfbc460 + 24 * m) s t ∧
      (∀ k < m,
        let src:=srcWord (A156.Codec.emit sig)
        let bp:=97 + 121 * k
        let hU : UInt64:=UInt64.ofNat (digs k)
        let mid57 : Word:=(getU64 src (bp + 64) &&& mask64 57).toBitVec
        t.getMem (word (0xfbc460 + 24 * k))=(getU64 src bp).toBitVec ∧
        t.getMem (word (0xfbc468 + 24 * k))=(mid57 ||| ((hU &&& 0x7f) <<< 57).toBitVec) ∧
        t.getMem (word (0xfbc470 + 24 * k))=(hU >>> 7).toBitVec):=by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨s, Steps.refl s, by simpa using hpc, ha1, ha2, ht3, fun _ _ => rfl,
      Outside.refl _ _ s,fun _ h=>absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm
    obtain ⟨u,hsu,hupc,hua1,hua2,hut3,hupres,huout,huchain⟩:=ih (by omega)
    have hm132 : m < 131:=by omega
    rw [if_pos hm132] at hupc
    have huout_wide : Outside 0xfbc460 0xfbd0c0 s u :=
      Outside.mono huout (Nat.le_refl _) (by omega)
    have husig : Stored u 80 sig :=
      hsig.keep (fun i hi=>huout_wide _ (Or.inl (by rw [word_toNat (by omega)]; omega)))
    have hudig : (u.getByte (word (0xfbc0b4 + m))).toNat=digs m:=by
      rw [Outside.getByte (by decide) (by decide) huout_wide
        (Or.inl (by rw [word_toNat (by omega)]; omega))]
      exact hdigs m hm132
    obtain ⟨u1,hu1_steps,hu1_pc,hu1_t6,hu1_s0,hu1_s1,hu1_pres,hu1_mem⟩ :=
      stage6_lo64 (verifyImage:=verifyImage) hm132 hupc ((hupres .x10 (by decide)).trans ha0) hut3
        ((hupres .x30 (by decide)).trans ht5) husig
    have hu1_sig : Stored u1 80 sig:=husig.keep (fun i _=>hu1_mem _)
    obtain ⟨u2,hu2_steps,hu2_pc,hu2_s1,hu2_pres,hu2_mem⟩ :=
      stage6_hi64 (verifyImage:=verifyImage) hm132 hu1_pc
        ((hu1_pres .x10 (by decide)).trans ((hupres .x10 (by decide)).trans ha0))
        ((hu1_pres .x28 (by decide)).trans hut3)
        hu1_s0 hu1_s1 hu1_sig
    have hu2_dig : (u2.getByte (word (0xfbc0b4 + m))).toNat=digs m:=by
      simp only [MachineState.getByte,hu2_mem,hu1_mem]; exact hudig
    obtain ⟨t,ht_steps,ht_pc,ht_a1,ht_a2,ht_t3,ht_pres,ht_out,ht_lo,ht_hi,ht_top⟩ :=
      stage6_store (verifyImage:=verifyImage) hm132 (hdig_lt m hm132) hu2_pc
        ((hu2_pres .x11 (by decide)).trans ((hu1_pres .x11 (by decide)).trans hua1))
        ((hu2_pres .x12 (by decide)).trans ((hu1_pres .x12 (by decide)).trans hua2))
        ((hu2_pres .x28 (by decide)).trans ((hu1_pres .x28 (by decide)).trans hut3))
        ((hu2_pres .x29 (by decide)).trans ((hu1_pres .x29 (by decide)).trans ((hupres .x29 (by decide)).trans ht4)))
        ((hu2_pres .x31 (by decide)).trans hu1_t6) hu2_s1 hu2_dig
    have hiter_cnt : (if (97 + 121 * m) % 32=0 then 12 else 16) +
        (if (97 + 121 * m) % 32=0 then 9 else 14) + 13=chainIterSteps m:=by
      unfold chainIterSteps; split <;> rfl
    have hiter : Steps verifyImage u (chainIterSteps m) (chainIterSteps m) t :=
      Steps.trans_eq (Steps.trans_eq hu1_steps hu2_steps rfl rfl) ht_steps hiter_cnt hiter_cnt
    have hpres : ∀ r ∉ ([.x8,.x9,.x11,.x12,.x18,.x19,.x20,.x28,.x31] : List Reg),
        t.getReg r=s.getReg r:=by
      intro r hr
      have hr1 : r ∉ ([.x8,.x9,.x11,.x12,.x28,.x31] : List Reg):=fun h=>hr (by simp at h ⊢; tauto)
      have hr2 : r ∉ ([.x8,.x9,.x18,.x19,.x20] : List Reg):=fun h=>hr (by simp at h ⊢; tauto)
      have hr3 : r ∉ ([.x8,.x9,.x18,.x19,.x31] : List Reg):=fun h=>hr (by simp at h ⊢; tauto)
      exact (ht_pres r hr1).trans ((hu2_pres r hr2).trans ((hu1_pres r hr3).trans (hupres r hr)))
    have hout_u_t : Outside (0xfbc460 + 24 * m) (0xfbc460 + 24 * (m + 1)) u t:=fun a ha =>
      (ht_out a ha).trans ((hu2_mem a).trans (hu1_mem a))
    have hout_s_t : Outside 0xfbc460 (0xfbc460 + 24 * (m + 1)) s t :=
      Outside.trans (Outside.mono huout (Nat.le_refl _) (by omega))
        (Outside.mono hout_u_t (by omega) (Nat.le_refl _))
    refine ⟨t,Steps.trans_eq hsu hiter rfl rfl,ht_pc,ht_a1,ht_a2,ht_t3,hpres,hout_s_t,?_⟩
    intro k hk
    by_cases hkm : k < m
    · have hkeep (off : Nat) (hoff : off < 24) :
          t.getMem (word (0xfbc460 + off + 24 * k))=u.getMem (word (0xfbc460 + off + 24 * k)) :=
        hout_u_t _ (Or.inl (by rw [word_toNat (by omega)]; omega))
      obtain ⟨hlo,hhi,htop⟩:=huchain k hkm
      refine ⟨(hkeep 0 (by decide)).trans hlo,?_,?_⟩
      · have e:=hkeep 8 (by decide); simpa [Nat.add_assoc] using e.trans hhi
      · have e:=hkeep 16 (by decide); simpa [Nat.add_assoc] using e.trans htop
    · have hkm_eq : k = m := by omega
      subst hkm_eq
      have hbp_eq : 97 + 121 * k + 64=161 + 121 * k:=by omega
      refine ⟨ht_lo,?_,ht_top⟩
      simpa only [UInt64.toBitVec_and,hbp_eq] using ht_hi
structure Post6 (s0 s3 : MachineState) (sig : Bytes 2738) (s : MachineState) : Prop where
 pc : s.pc=0x3920#64
 sp : s.getReg .x2=word 0xfbc0b0
 ra : s.getReg .x1=0x1064#64
 a0 : s.getReg .x10=word 80
 a3 : s.getReg .x13=word 0xfbd0c0
 a4 : s.getReg .x14=word 2600
 a5 : s.getReg .x15=word 2127
 a6 : s.getReg .x16=word (R1R2.Wire.trailerValue (A156.Codec.load (A156.Codec.emit sig)).toNat)
 t2 : s.getReg .x7=word (R1R2.Wire.trailerValue (A156.Codec.load (A156.Codec.emit sig)).toNat / 108416 % 1284)
 t1 : s.getReg .x6=word (R1R2.Wire.trailerValue (A156.Codec.load (A156.Codec.emit sig)).toNat / 139206144 % 206)
 t0 : s.getReg .x5=word (R1R2.Wire.trailerValue (A156.Codec.load (A156.Codec.emit sig)).toNat / 28676465664 % 190)
 a7 : s.getReg .x17=word (R1R2.Wire.trailerValue (A156.Codec.load (A156.Codec.emit sig)).toNat / 5448528476160 % 206)
 tr_lt : R1R2.Wire.trailerValue (A156.Codec.load (A156.Codec.emit sig)).toNat < R1R2.Wire.side
 out_lo : Outside 0xfbc0b0 0xfbc200 s0 s3
 out_hi : Outside 0xfbc450 0xfbd300 s3 s
 salt0 : s.getMem (word 0xfbc450)=(getU64 (srcWord (A156.Codec.emit sig)) 0).toBitVec
 salt1 : s.getMem (word 0xfbc458)=(getU64 (srcWord (A156.Codec.emit sig)) 64 &&& mask64 33).toBitVec
 chainLo : ∀ k : Fin 131,s.getMem (word (0xfbc460 + 24 * k.val)) =
             (getU64 (srcWord (A156.Codec.emit sig)) (97 + 121 * k.val)).toBitVec
 chainHi : ∀ k : Fin 131,s.getMem (word (0xfbc468 + 24 * k.val)) =
             ((getU64 (srcWord (A156.Codec.emit sig)) (97 + 121 * k.val + 64) &&& mask64 57) |||
              ((UInt64.ofNat ((runPasses (initLimbs (srcWord (A156.Codec.emit sig)))).2.getD k.val 0) &&& 0x7f) <<< 57)).toBitVec
 chainTop : ∀ k : Fin 131,s.getMem (word (0xfbc470 + 24 * k.val)) =
             (UInt64.ofNat ((runPasses (initLimbs (srcWord (A156.Codec.emit sig)))).2.getD k.val 0) >>> 7).toBitVec
 matched : ∀ i : Fin 36,s.getByte (word (0xfbd2d0 + i.val)) =
             BitVec.ofNat 8 ((runPasses (initLimbs (srcWord (A156.Codec.emit sig)))).2.getD (131 + i.val) 0)
 nonces  : let tr := R1R2.Wire.trailerValue (A156.Codec.load (A156.Codec.emit sig)).toNat
           s.getByte (word 0xfbd2f4)=BitVec.ofNat 8 (tr % 8) ∧
           s.getByte (word 0xfbd2f5)=BitVec.ofNat 8 (tr / 8 % 7) ∧
           s.getByte (word 0xfbd2f6)=BitVec.ofNat 8 (tr / 56 % 8) ∧
           s.getByte (word 0xfbd2f7)=BitVec.ofNat 8 (tr / 448 % 11) ∧
           s.getByte (word 0xfbd2f8)=BitVec.ofNat 8 (tr / 4928 % 22)
include slice in
theorem stage6_run {s0 s3 s5 : MachineState} {sig : Bytes 2738}
    (hp5 : Post5 s0 s3 sig s5) (hsig : Stored s5 80 sig) :
    ∃ s6 : MachineState,Steps verifyImage s5 5620 5626 s6∧Post6 s0 s3 sig s6:=by
  obtain ⟨sp,hpre,hp_pc,hp_t2,hp_a1,hp_a2,hp_t3,hp_t4,hp_t5,hp_pres,hp_out,hs0,hs1⟩ :=
    stage6_pre (verifyImage:=verifyImage) hp5.pc hp5.sp hp5.a0 hp5.a1 hp5.a2 hp5.tr_lt hsig
  have hpsig : Stored sp 80 sig :=
    hsig.keep (fun i hi=>hp_out _ (Or.inl (by rw [word_toNat (by omega)]; omega)))
  let digsFn : Nat→ Nat:=fun k=>(runPasses (initLimbs (srcWord (A156.Codec.emit sig)))).2.getD k 0
  have hlen : (A156.Codec.emit sig).length=2738:=A156.Codec.octets_length _ _
  have hdig_lt : ∀ k < 131,digsFn k < 256:=by
    intro k hk
    have hlt152 : digsFn k < 170:=by
      have hspec:=(runPasses_final_trailer (A156.Codec.emit sig) hlen).2.2.2 k (by omega)
      dsimp only [digsFn]; rw [hspec]; exact Nat.mod_lt _ (by decide)
    omega
  have hp_digs : ∀ k < 131,(sp.getByte (word (0xfbc0b4 + k))).toNat=digsFn k:=by
    intro k hk
    rw [Outside.getByte (by decide) (by decide) hp_out
      (Or.inl (by rw [word_toNat (by omega)]; omega))]
    exact hp5.digs k (by omega)
  obtain ⟨s6,hloop,h6_pc,_,_,_,h6_pres,h6_out,h6_chain⟩ :=
    stage6_loop (verifyImage:=verifyImage) hp_pc ((hp_pres .x10 (by decide)).trans hp5.a0) hp_a1 hp_a2 hp_t3 hp_t4 hp_t5
      hpsig hp_digs hdig_lt 131 (Nat.le_refl 131)
  have h6_out_wide : Outside 0xfbc460 0xfbd0c0 sp s6:=by
    exact Outside.mono h6_out (Nat.le_refl _) (by decide)
  have hout_56 : Outside 0xfbc450 0xfbd0c0 s5 s6 :=
    Outside.trans (Outside.mono hp_out (Nat.le_refl _) (by decide))
      (Outside.mono h6_out_wide (by decide) (Nat.le_refl _))
  have hout_hi : Outside 0xfbc450 0xfbd300 s3 s6 :=
    Outside.trans (Outside.mono hp5.out_hi (by decide) (Nat.le_refl _))
      (Outside.mono hout_56 (Nat.le_refl _) (by decide))
  have hsteps : Steps verifyImage s5 5620 5626 s6 :=
    Steps.trans_eq hpre hloop (by rw [chainPrefixSteps_131]) (by rw [chainPrefixSteps_131])
  have hkeep_byte : ∀ a : Nat,0xfbd0c0 ≤ a→ a < 2 ^ 64→ s6.getByte (word a)=s5.getByte (word a):=by
    intro a ha ha64
    exact Outside.getByte (by decide) (by decide) hout_56 (Or.inr (by rw [word_toNat ha64]; omega))
  refine ⟨s6,hsteps,{
    pc:=by simpa using h6_pc
    sp:=(h6_pres .x2 (by decide)).trans ((hp_pres .x2 (by decide)).trans hp5.sp)
    ra:=(h6_pres .x1 (by decide)).trans ((hp_pres .x1 (by decide)).trans hp5.ra)
    a0:=(h6_pres .x10 (by decide)).trans ((hp_pres .x10 (by decide)).trans hp5.a0)
    a3:=(h6_pres .x13 (by decide)).trans ((hp_pres .x13 (by decide)).trans hp5.a3)
    a4:=(h6_pres .x14 (by decide)).trans ((hp_pres .x14 (by decide)).trans hp5.a4)
    a5:=(h6_pres .x15 (by decide)).trans ((hp_pres .x15 (by decide)).trans hp5.a5)
    a6:=(h6_pres .x16 (by decide)).trans ((hp_pres .x16 (by decide)).trans hp5.a6)
    t2:=(h6_pres .x7 (by decide)).trans hp_t2
    t1:=(h6_pres .x6 (by decide)).trans ((hp_pres .x6 (by decide)).trans hp5.t1)
    t0:=(h6_pres .x5 (by decide)).trans ((hp_pres .x5 (by decide)).trans hp5.t0)
    a7:=(h6_pres .x17 (by decide)).trans ((hp_pres .x17 (by decide)).trans hp5.a7)
    tr_lt:=hp5.tr_lt
    out_lo:=hp5.out_lo
    out_hi:=hout_hi
    salt0:=(h6_out_wide _ (Or.inl (by decide))).trans hs0
    salt1:=(h6_out_wide _ (Or.inl (by decide))).trans hs1
    chainLo:=fun k=>(h6_chain k.val k.isLt).1
    chainHi:=fun k=>by simpa only [UInt64.toBitVec_or] using (h6_chain k.val k.isLt).2.1
    chainTop:=fun k=>(h6_chain k.val k.isLt).2.2
    matched:=fun i=>(hkeep_byte (0xfbd2d0 + i.val) (by omega) (by omega)).trans (hp5.matched i)
    nonces   := ⟨(hkeep_byte 0xfbd2f4 (by decide) (by decide)).trans hp5.nonces.1,
                 (hkeep_byte 0xfbd2f5 (by decide) (by decide)).trans hp5.nonces.2.1,
                 (hkeep_byte 0xfbd2f6 (by decide) (by decide)).trans hp5.nonces.2.2.1,
                 (hkeep_byte 0xfbd2f7 (by decide) (by decide)).trans hp5.nonces.2.2.2.1,
                 (hkeep_byte 0xfbd2f8 (by decide) (by decide)).trans hp5.nonces.2.2.2.2⟩
  }⟩
end A156.LinkedDecode.Stage6
end Alternative2738

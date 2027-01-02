-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Decode.RvStream
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 30000
set_option exponentiation.threshold 23000
namespace Alternative2739
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.CodecMachine A156.LinkedDecode A156.LinkedDecode.Fetch A156.LinkedDecode.Stage1
open A156.LinkedDecode.Stage2 A156.LinkedDecode.Branch A156.LinkedDecode.Header A156.LinkedDecode.Stage6
open A156.LinkedDecode.Stage78
namespace A156.LinkedDecode.Emit
def fullSlice : List (BitVec 32):=[
 0xffc62283#32,0x00062303#32,0x0002d29b#32,0x02031313#32,0x005362b3#32,0x0058a023#32,0x00460613#32,0x00488893#32,
 0xff0610e3#32,0x00000613#32,0x00060663#32,0x00000013#32,0x00000013#32,0x0a810813#32,0x000038b7#32,0x8cd8889b#32,
 0x00fbd2b7#32,0x7282b283#32,0x27100337#32,0x00030313#32,0xa3d71e37#32,0xa3ee0e13#32,0x020e1e13#32,0x00006eb7#32,
 0x400e8e93#32,0x0000df37#32,0xccdf0f1b#32,0x0a000f93#32,0x00410413#32,0x418934b7#32,0x74c48493#32,0x02049493#32,
 0x02a00913#32,0x00000993#32,0x0068da13#32,0xffca7a13#32,0x01480a33#32,0x000a6a83#32,0x02099993#32,0x0159e9b3#32,
 0x0259bab3#32,0x01cada93#32,0x026a8b33#32,0x015a2023#32,0xffca0a13#32,0x416989b3#32,0xfd0a1ee3#32,0x02099a13#32,
 0x03ca3ab3#32,0x02eadb13#32,0x03db0bb3#32,0x417989bb#32,0x00261b93#32,0x03099c13#32,0x032c5c13#32,0x03ec0c33#32,
 0x015c5c13#32,0x03fc0cb3#32,0x419989bb#32,0x01740bb3#32,0x013b8023#32,0x018b80a3#32,0x002a9a93#32,0x032ad993#32,
 0x03e989b3#32,0x0159d993#32,0x03f989b3#32,0x413b09bb#32,0x013b8123#32,0x029a39b3#32,0x0349d993#32,0x013b81a3#32,
 0x00160613#32,0xf1588893#32,0xf5261ee3#32,0x0ac16803#32,0x0b016883#32,0x02089893#32,0x0108e833#32,0x0ab14883#32,
 0x03f80833#32,0x01180833#32,0x5d86b283#32,0x00100613#32,0x4502e263#32,0x00800e13#32,0x03c878b3#32,0x03c85633#32,
 0x23168a23#32,0x00800e13#32,0x03c678b3#32,0x03c65633#32,0x23168aa3#32,0x00900e13#32,0x03c678b3#32,0x03c65633#32,
 0x23168b23#32,0x00b00e13#32,0x03c678b3#32,0x03c65633#32,0x23168ba3#32,0x01b00e13#32,0x03c678b3#32,0x03c65633#32,
 0x23168c23#32,0x02600e13#32,0x03c65eb3#32,0x06700e13#32,0x03cef333#32,0x03cedeb3#32,0x06100e13#32,0x03cef2b3#32,
 0x03cedeb3#32,0x06700e13#32,0x03cef8b3#32,0x0e000463#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,
 0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,
 0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,
 0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,
 0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,
 0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,
 0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,
 0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x21068e13#32,0x08710e93#32,0x6a538393#32,
 0x000ecf03#32,0x01ee0023#32,0x001e0e13#32,0x001e8e93#32,0xfe7e18e3#32,0x00fbd3b7#32,0x02600393#32,0x027653b3#32,
 0x02600e13#32,0x00452e83#32,0x03c383b3#32,0x00056e03#32,0x407603b3#32,0x020e9e93#32,0x00c52603#32,0x01ceee33#32,
 0x00856e83#32,0x01c5b023#32,0x03f61613#32,0x01f65613#32,0x01d66633#32,0x00c5b423#32,0x02058593#32,0x00410613#32,
 0x0a100e13#32,0x08710e93#32,0x02000f13#32,0x0380006f#32,0x00064403#32,0x00749493#32,0x0074d493#32,0xfff5b823#32,
 0x03941f93#32,0x009fefb3#32,0xfff5bc23#32,0x00745413#32,0x0085b023#32,0x00160613#32,0x01858593#32,0x079e0e13#32,
 0x07d60e63#32,0xfc0e0413#32,0x00545f9b#32,0x002f9f93#32,0x01f50933#32,0x00096f83#32,0x00496983#32,0x01f47413#32,
 0x008fdfb3#32,0x408f04b3#32,0x009999b3#32,0x01f9efb3#32,0x00040a63#32,0x00896903#32,0x408009bb#32,0x01391933#32,
 0x01f96fb3#32,0x005e591b#32,0x00291913#32,0x01250933#32,0x00096983#32,0x00496a03#32,0x0089d9b3#32,0x009a14b3#32,
 0x0134e4b3#32,0xf60406e3#32,0x00896903#32,0x4080043b#32,0x00891433#32,0x009464b3#32,0xf59ff06f#32,0x7d050513#32,
 0x1d978593#32,0x00068613#32,0x00052783#32,0xffc56e03#32,0xff856e83#32,0x03479793#32,0x014e1e13#32,0x00cede93#32,
 0x01de6e33#32,0x01c7e7b3#32,0x00f63023#32,0x00850513#32,0x00860613#32,0xfcb51ae3#32,0x00000013#32,0x00000513#32,
 0x00000013#32,0x20a6b423#32,0x6086b503#32,0x02a85833#32,0x00000613#32,0xff876503#32,0xffc76583#32,0x00076783#32,
 0x00355513#32,0x01d59593#32,0x00a5e5b3#32,0x03d79513#32,0x00b56533#32,0x02479793#32,0x0277d793#32,0x01939e13#32,
 0x01c7e7b3#32,0x24a6b023#32,0x24f6b423#32,0x00000013#32,0x00000013#32,0x00076503#32,0x00476583#32,0x00876783#32,
 0x00c76e03#32,0x01076e83#32,0x01c55513#32,0x00459593#32,0x00a5e5b3#32,0x02479513#32,0x00b56533#32,0x01c7d793#32,
 0x020e1e13#32,0x01ce5e13#32,0x00fe67b3#32,0x03be9e93#32,0x017ede93#32,0x00fee7b3#32,0x02931e13#32,0x01c7e7b3#32,
 0x24a6b823#32,0x24f6bc23#32,0x01076503#32,0x01476583#32,0x01876783#32,0x01c76e03#32,0x00555513#32,0x01b59593#32,
 0x00a5e5b3#32,0x03b79513#32,0x00b56533#32,0x0057d793#32,0x032e1e13#32,0x017e5e13#32,0x00fe67b3#32,0x02929e13#32,
 0x01c7e7b3#32,0x26a6b023#32,0x26f6b423#32,0x01c76503#32,0x02076583#32,0x02476783#32,0x02876e03#32,0x00e55513#32,
 0x01259593#32,0x00a5e5b3#32,0x03279513#32,0x00b56533#32,0x00e7d793#32,0x029e1e13#32,0x017e5e13#32,0x00fe67b3#32,
 0x02989e13#32,0x01c7e7b3#32,0x26a6b823#32,0x26f6bc23#32,0x02876503#32,0x02c76583#32,0x03076783#32,0x03476e03#32,
 0x01755513#32,0x00959593#32,0x00a5e5b3#32,0x02979513#32,0x00b56533#32,0x0177d793#32,0x020e1e13#32,0x017e5e13#32,
 0x00fe67b3#32,0x02981e13#32,0x01c7e7b3#32,0x28a6b023#32,0x28f6b423#32,0x00060513#32,0x19813403#32,0x19013483#32,
 0x18813903#32,0x18013983#32,0x17813a03#32,0x17013a83#32,0x16813b03#32,0x16013b83#32,0x15813c03#32,0x15013c83#32,
 0x1a010113#32,0xd5cfd06f#32
]
theorem fullSlice_length : fullSlice.length=370:=rfl
class HasFull (im : Image) : Prop where
  here : CodeAt im 0x3544#64 fullSlice
variable {verifyImage : Image} [slice : HasFull verifyImage]
include slice in
theorem codeAt_sub (off len : Nat) (h : off + len ≤ 370) :
  CodeAt verifyImage (word (0x3544 + 4 * off)) ((fullSlice.drop off).take len):=by
 have hlen : ((fullSlice.drop off).take len).length=len:=by
  simp [fullSlice_length]; omega
 have hpc : (word (0x3544 + 4 * off)).toNat=0x3544 + 4 * off:=word_toNat (by omega)
 refine ⟨by rw [hpc]; omega,by rw [hpc]; omega,by rw [hpc,hlen]; omega,?_⟩
 have hdiv : ((word (0x3544 + 4 * off)).toNat - 0x1000) / 4=2385 + off:=by rw [hpc]; omega
 rw [hdiv]
 have hpref : fullSlice <+: verifyImage.code.drop 2385:=slice.here.2.2.2
 obtain ⟨rest,hrest⟩:=hpref
 have hdrop : verifyImage.code.drop (2385 + off)=fullSlice.drop off ++ rest:=by
  rw [← List.drop_drop,← hrest,List.drop_append_of_le_length (by rw [fullSlice_length]; omega)]
 rw [hdrop]
 have htake : (fullSlice.drop off).take len <+: fullSlice.drop off:=List.take_prefix _ _
 exact htake.trans (List.prefix_append _ _)
include slice in
theorem verifyImage_code_at (off : Nat) (hoff : off < 370) :
  verifyImage.code[2385 + off]? = fullSlice[off]? := by
 have hpref : fullSlice <+: verifyImage.code.drop 2385:=slice.here.2.2.2
 obtain ⟨rest,hrest⟩:=hpref
 have h1 : verifyImage.code[2385 + off]? = (verifyImage.code.drop 2385)[off]? := by
  rw [List.getElem?_drop]
 rw [h1,← hrest,List.getElem?_append_left (by rw [fullSlice_length]; omega)]
include slice in
theorem step_full {s t : MachineState} {off : Nat} {w : BitVec 32} {m : Micro} {c : Nat}
    (hoff : off < 370)
    (hpc : s.pc=word (0x3544 + 4 * off))
    (hw : fullSlice[off]? = some w)
    (hdec : (decodeInstruction w).bind (fun i =>
      (classify i).map (fun m' => (m', instructionCycles i))) = some (m, c))
    (hm : m.exec s=some t) :
    Steps verifyImage s 1 c t:=by
  have hpc_nat : (word (0x3544 + 4 * off)).toNat=0x3544 + 4 * off:=word_toNat (by omega)
  apply step_word hpc (by rw [hpc_nat]; omega) (by rw [hpc_nat]; omega) _ hdec hm
  have hidx : ((word (0x3544 + 4 * off)).toNat - 0x1000) / 4=2385 + off:=by rw [hpc_nat]; omega
  rw [hidx,verifyImage_code_at (verifyImage:=verifyImage) off hoff,hw]
private theorem getU64_mask_two {m sh : Nat} (hm : m < 64) (hsh0 : 0 < sh) (hsh32 : sh < 32)
    (hlo : 32 - sh ≤ m) (hhi : m ≤ 64 - sh) (w0 w1 w2 : BitVec 32) :
    ((w1.zeroExtend 64 <<< (64 - (m - (32 - sh)))) >>> (64 - m)) ||| (w0.zeroExtend 64 >>> sh) =
      (((w0.zeroExtend 64 >>> sh) ||| (w1.zeroExtend 64 <<< (32 - sh))) |||
        (w2.zeroExtend 64 <<< (64 - sh))) &&& (mask64 (UInt64.ofNat m)).toBitVec:=by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hmk:=mask64_getLsbD m hm i hi
  simp only [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft,BitVec.zeroExtend,BitVec.getLsbD_setWidth,hmk]
  by_cases h1 : i < 32 - sh
  · have hlt_m : i < m := by omega
    have hlt_sh : 64 - m + i < 64 - (m - (32 - sh)):=by omega
    simp [h1, hlt_m, hlt_sh, show 64 - m + i < 64 by omega,
      show sh + i < 64 by omega,show sh + i < 32 by omega,show i < 64 - sh by omega]
  · by_cases h2 : i < m
    · have hge_sh : ¬ (64 - m + i < 64 - (m - (32 - sh))) := by omega
      have heq_idx : 64 - m + i - (64 - (m - (32 - sh)))=i - (32 - sh):=by omega
      have hw0_f : w0.getLsbD (sh + i)=false:=BitVec.getLsbD_of_ge w0 _ (by omega)
      simp [h1, h2, hi, hge_sh, heq_idx, hw0_f, show 64 - m + i < 64 by omega,
        show i - (32 - sh) < 64 by omega,show i - (32 - sh) < 32 by omega,
        show i < 64 - sh by omega]
    · have hge64 : ¬ (64 - m + i < 64) := by omega
      have hw0_f : w0.getLsbD (sh + i)=false:=BitVec.getLsbD_of_ge w0 _ (by omega)
      simp [h2,hge64,hw0_f]
private theorem getU64_mask25_sh3 (w0 w1 w2 : BitVec 32) :
    (w0.zeroExtend 64 <<< 36) >>> 39 =
      (((w0.zeroExtend 64 >>> 3) ||| (w1.zeroExtend 64 <<< 29)) |||
        (w2.zeroExtend 64 <<< 61)) &&& (mask64 25).toBitVec:=by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hmk : (mask64 25).toBitVec.getLsbD i=decide (i < 25):=mask64_getLsbD 25 (by decide) i hi
  simp only [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft,BitVec.zeroExtend,BitVec.getLsbD_setWidth,hmk]
  by_cases h1 : i < 25
  · simp [h1, show 39 + i < 64 by omega, show ¬ (39 + i < 36) by omega,
      show 39 + i - 36 = 3 + i by omega, show 3 + i < 64 by omega, show 3 + i < 32 by omega,
      show i < 29 by omega, show i < 61 by omega]
  · simp [h1, show ¬ (39 + i < 64) by omega]
private theorem getU64_mask41_sh28 (w0 w1 w2 : BitVec 32) :
    ((w2.zeroExtend 64 <<< 59) >>> 23) |||
      (((w1.zeroExtend 64 <<< 32) >>> 28) ||| (w0.zeroExtend 64 >>> 28)) =
      (((w0.zeroExtend 64 >>> 28) ||| (w1.zeroExtend 64 <<< 4)) |||
        (w2.zeroExtend 64 <<< 36)) &&& (mask64 41).toBitVec:=by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hmk : (mask64 41).toBitVec.getLsbD i=decide (i < 41):=mask64_getLsbD 41 (by decide) i hi
  simp only [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft,BitVec.zeroExtend,BitVec.getLsbD_setWidth,hmk]
  by_cases h1 : i < 4
  · simp [h1, hi, show i < 41 by omega, show 23 + i < 59 by omega, show 28 + i < 32 by omega,
      show 28 + i < 64 by omega, show i < 36 by omega]
  · by_cases h2 : i < 36
    · have hw0 : w0.getLsbD (28 + i)=false:=BitVec.getLsbD_of_ge w0 _ (by omega)
      simp [h1, h2, hi, hw0, show i < 41 by omega, show 23 + i < 59 by omega,
        show ¬ (28 + i < 32) by omega, show 28 + i < 64 by omega,
        show 28 + i - 32 = i - 4 by omega, show i - 4 < 64 by omega]
    · by_cases h3 : i < 41
      · have hw0 : w0.getLsbD (28 + i)=false:=BitVec.getLsbD_of_ge w0 _ (by omega)
        have hw1 : w1.getLsbD (i - 4)=false:=BitVec.getLsbD_of_ge w1 _ (by omega)
        simp [h1, h2, h3, hi, hw0, hw1, show 23 + i < 64 by omega,
          show ¬ (23 + i < 59) by omega,
          show 23 + i - 59 = i - 36 by omega, show i - 36 < 64 by omega,
          show ¬ (28 + i < 64) by omega]
      · have hw0 : w0.getLsbD (28 + i)=false:=BitVec.getLsbD_of_ge w0 _ (by omega)
        simp [h3, hw0, show ¬ (23 + i < 64) by omega, show ¬ (28 + i < 64) by omega]
private theorem getU64_aligned_eq (src : Nat→ Nat) (bp : Nat) (hsh : bp % 32 = 0) :
    (word (src (bp / 32 + 1))) <<< 32 ||| (word (src (bp / 32))) = (getU64 src bp).toBitVec:=by
  unfold getU64
  simp only [hsh, ↓reduceIte, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft]
  rw [BitVec.or_comm]
  rfl
private theorem getU64_mask40_sh0 (w0 w1 : BitVec 32) :
    ((w1.zeroExtend 64 <<< 56) >>> 24) ||| w0.zeroExtend 64 =
      (w0.zeroExtend 64 ||| (w1.zeroExtend 64 <<< 32)) &&& (mask64 40).toBitVec:=by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hmk : (mask64 40).toBitVec.getLsbD i=decide (i < 40):=mask64_getLsbD 40 (by decide) i hi
  simp only [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft,BitVec.zeroExtend,BitVec.getLsbD_setWidth,hmk]
  by_cases h1 : i < 32
  · simp [h1, show i < 40 by omega, show 24 + i < 64 by omega, show 24 + i < 56 by omega, show i < 64 by omega]
  · by_cases h2 : i < 40
    · have hw0_f : w0.getLsbD i=false:=BitVec.getLsbD_of_ge w0 _ (by omega)
      simp [h1, h2, hi, hw0_f, show 24 + i < 64 by omega, show ¬ (24 + i < 56) by omega,
        show 24 + i - 56 = i - 32 by omega, show i - 32 < 64 by omega, show i - 32 < 32 by omega]
    · have hw0_f : w0.getLsbD i=false:=BitVec.getLsbD_of_ge w0 _ (by omega)
      simp [h2, hw0_f, show ¬ (24 + i < 64) by omega]

def blkq0_slice:=(fullSlice.drop 269).take 16
include slice in
theorem blkq0_at : CodeAt verifyImage 0x3978#64 blkq0_slice:=codeAt_sub 269 16 (by decide)
shrincs_block blkq0 := symRun {} blkq0_slice 0x3978#64 16

include slice in
theorem putQ0 {s : MachineState} {sig : Bytes 2735} {q : Nat}
    (hpc : s.pc=0x3978#64) (ha3 : s.getReg .x13=word 0xfbd0c0)
    (ha4 : s.getReg .x14=word 2600) (hq : s.getReg .x7=word q) (hsig : Stored s 80 sig) :
    let src:=srcWord (A156.Codec.emit sig)
    ∃ t, Steps verifyImage s 16 16 t ∧ t.pc=0x39b8#64 ∧
      (∀ r ∉ ([.x10,.x11,.x15,.x28,.x29] : List Reg),t.getReg r=s.getReg r) ∧
      Outside 0xfbd300 0xfbd310 s t ∧
      t.getMem (word 0xfbd300)=(getU64 src 20099).toBitVec ∧
      t.getMem (word 0xfbd308)=((getU64 src 20163 &&& mask64 25) ||| (UInt64.ofNat q <<< 25)).toBitVec:=by
  let src:=srcWord (A156.Codec.emit sig)
  have hl : (word (src 630)) <<< 61 ||| ((word (src 629)) <<< 29 ||| (word (src 628)) >>> 3)=(getU64 src 20099).toBitVec:=by
    exact getU64_unaligned_eq src 20099 (by decide)
  have hh : ((word (src 630)) <<< 36) >>> 39=(getU64 src 20163 &&& mask64 25).toBitVec:=by
    have hw:=getU64_mask25_sh3 (s.getWord32 (word (80 + 4 * 630))) (s.getWord32 (word (80 + 4 * 631))) (s.getWord32 (word (80 + 4 * 632)))
    rw [zeroExtend_sig_word hsig (i:=630) (by decide),zeroExtend_sig_word hsig (i:=631) (by decide),
        zeroExtend_sig_word hsig (i:=632) (by decide)] at hw
    exact hw.trans (by rw [UInt64.toBitVec_and,getU64_toBitVec src 20163];rfl)
  have hz : (((word (src 630)) <<< 36) >>> 39) ||| (word q <<< 25)=((getU64 src 20163 &&& mask64 25) ||| (UInt64.ofNat q <<< 25)).toBitVec:=by
    rw [hh,UInt64.toBitVec_or];rfl
  have valid : blkq0.res.obligs s:=by
    simp only [Result.obligs,blkq0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ha3,ha4]
    decide
  let t:=blkq0.res.toState s
  have run : Steps verifyImage s 16 16 t:=Steps.of_eq
    (symRun_sound blkq0 (blkq0_at (verifyImage:=verifyImage)) s hpc valid) rfl rfl
  have hm : ∀ a,t.getMem a=if a=word 0xfbd308 then ((getU64 src 20163 &&& mask64 25) ||| (UInt64.ofNat q <<< 25)).toBitVec
      else if a=word 0xfbd300 then (getU64 src 20099).toBitVec else s.getMem a:=by
    intro a
    change memEval s blkq0.res.st.mem a=_
    simp only [blkq0.res,memEval,Addr.eval,E.eval,ha3,ha4,hq,UnOp.eval,LoadKind.fromWord,BinOp.eval]
    rw [← hl,← hz]
    have w628 : (s.getWord32 (word (80 + 4 * 628))).zeroExtend 64=(word (src 628)):=zeroExtend_sig_word hsig (i:=628) (by decide)
    have w629 : (s.getWord32 (word (80 + 4 * 629))).zeroExtend 64=(word (src 629)):=zeroExtend_sig_word hsig (i:=629) (by decide)
    have w630 : (s.getWord32 (word (80 + 4 * 630))).zeroExtend 64=(word (src 630)):=zeroExtend_sig_word hsig (i:=630) (by decide)
    rw [← w628,← w629,← w630]
    rfl
  refine ⟨t,run,rfl,?_,?_,?_,?_⟩
  · intro r hr; cases r <;> first | exact False.elim (hr (by decide)) | rfl
  · intro a ha
    have ne0 : a ≠ word 0xfbd300:=by intro e; subst a; revert ha; decide
    have ne1 : a ≠ word 0xfbd308:=by intro e; subst a; revert ha; decide
    rw [hm,if_neg ne1,if_neg ne0]
  · rw [hm,if_neg (by decide),if_pos rfl]
  · rw [hm,if_pos rfl]

def blkq1_slice:=(fullSlice.drop 285).take 21
include slice in
theorem blkq1_at : CodeAt verifyImage 0x39b8#64 blkq1_slice:=codeAt_sub 285 21 (by decide)
shrincs_block blkq1 := symRun {} blkq1_slice 0x39b8#64 21

include slice in
theorem putQ1 {s : MachineState} {sig : Bytes 2735} {q : Nat}
    (hpc : s.pc=0x39b8#64) (ha3 : s.getReg .x13=word 0xfbd0c0)
    (ha4 : s.getReg .x14=word 2600) (hq : s.getReg .x6=word q) (hsig : Stored s 80 sig) :
    let src:=srcWord (A156.Codec.emit sig)
    ∃ t, Steps verifyImage s 21 21 t ∧ t.pc=0x3a0c#64 ∧
      (∀ r ∉ ([.x10,.x11,.x15,.x28,.x29] : List Reg),t.getReg r=s.getReg r) ∧
      Outside 0xfbd310 0xfbd320 s t ∧
      t.getMem (word 0xfbd310)=(getU64 src 20188).toBitVec ∧
      t.getMem (word 0xfbd318)=((getU64 src 20252 &&& mask64 41) ||| (UInt64.ofNat q <<< 41)).toBitVec:=by
  let src:=srcWord (A156.Codec.emit sig)
  have hl : (word (src 632)) <<< 36 ||| ((word (src 631)) <<< 4 ||| (word (src 630)) >>> 28)=(getU64 src 20188).toBitVec:=by
    exact getU64_unaligned_eq src 20188 (by decide)
  have hh : ((word (src 634)) <<< 59) >>> 23 ||| (((word (src 633)) <<< 32) >>> 28 ||| (word (src 632)) >>> 28)=(getU64 src 20252 &&& mask64 41).toBitVec:=by
    have hw:=getU64_mask41_sh28 (s.getWord32 (word (80 + 4 * 632))) (s.getWord32 (word (80 + 4 * 633))) (s.getWord32 (word (80 + 4 * 634)))
    rw [zeroExtend_sig_word hsig (i:=632) (by decide),zeroExtend_sig_word hsig (i:=633) (by decide),
        zeroExtend_sig_word hsig (i:=634) (by decide)] at hw
    exact hw.trans (by rw [UInt64.toBitVec_and,getU64_toBitVec src 20252];rfl)
  have hz : (((word (src 634)) <<< 59) >>> 23 ||| (((word (src 633)) <<< 32) >>> 28 ||| (word (src 632)) >>> 28)) ||| (word q <<< 41)=((getU64 src 20252 &&& mask64 41) ||| (UInt64.ofNat q <<< 41)).toBitVec:=by
    rw [hh,UInt64.toBitVec_or];rfl
  have valid : blkq1.res.obligs s:=by
    simp only [Result.obligs,blkq1.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ha3,ha4]
    decide
  let t:=blkq1.res.toState s
  have run : Steps verifyImage s 21 21 t:=Steps.of_eq
    (symRun_sound blkq1 (blkq1_at (verifyImage:=verifyImage)) s hpc valid) rfl rfl
  have hm : ∀ a,t.getMem a=if a=word 0xfbd318 then ((getU64 src 20252 &&& mask64 41) ||| (UInt64.ofNat q <<< 41)).toBitVec
      else if a=word 0xfbd310 then (getU64 src 20188).toBitVec else s.getMem a:=by
    intro a
    change memEval s blkq1.res.st.mem a=_
    simp only [blkq1.res,memEval,Addr.eval,E.eval,ha3,ha4,hq,UnOp.eval,LoadKind.fromWord,BinOp.eval]
    rw [← hl,← hz]
    have w630 : (s.getWord32 (word (80 + 4 * 630))).zeroExtend 64=(word (src 630)):=zeroExtend_sig_word hsig (i:=630) (by decide)
    have w631 : (s.getWord32 (word (80 + 4 * 631))).zeroExtend 64=(word (src 631)):=zeroExtend_sig_word hsig (i:=631) (by decide)
    have w632 : (s.getWord32 (word (80 + 4 * 632))).zeroExtend 64=(word (src 632)):=zeroExtend_sig_word hsig (i:=632) (by decide)
    have w633 : (s.getWord32 (word (80 + 4 * 633))).zeroExtend 64=(word (src 633)):=zeroExtend_sig_word hsig (i:=633) (by decide)
    have w634 : (s.getWord32 (word (80 + 4 * 634))).zeroExtend 64=(word (src 634)):=zeroExtend_sig_word hsig (i:=634) (by decide)
    rw [← w630,← w631,← w632,← w633,← w634]
    rfl
  refine ⟨t,run,rfl,?_,?_,?_,?_⟩
  · intro r hr; cases r <;> first | exact False.elim (hr (by decide)) | rfl
  · intro a ha
    have ne0 : a ≠ word 0xfbd310:=by intro e; subst a; revert ha; decide
    have ne1 : a ≠ word 0xfbd318:=by intro e; subst a; revert ha; decide
    rw [hm,if_neg ne1,if_neg ne0]
  · rw [hm,if_neg (by decide),if_pos rfl]
  · rw [hm,if_pos rfl]

def blkq2_slice:=(fullSlice.drop 306).take 17
include slice in
theorem blkq2_at : CodeAt verifyImage 0x3a0c#64 blkq2_slice:=codeAt_sub 306 17 (by decide)
shrincs_block blkq2 := symRun {} blkq2_slice 0x3a0c#64 17

include slice in
theorem putQ2 {s : MachineState} {sig : Bytes 2735} {q : Nat}
    (hpc : s.pc=0x3a0c#64) (ha3 : s.getReg .x13=word 0xfbd0c0)
    (ha4 : s.getReg .x14=word 2600) (hq : s.getReg .x5=word q) (hsig : Stored s 80 sig) :
    let src:=srcWord (A156.Codec.emit sig)
    ∃ t, Steps verifyImage s 17 17 t ∧ t.pc=0x3a50#64 ∧
      (∀ r ∉ ([.x10,.x11,.x15,.x28,.x29] : List Reg),t.getReg r=s.getReg r) ∧
      Outside 0xfbd320 0xfbd330 s t ∧
      t.getMem (word 0xfbd320)=(getU64 src 20293).toBitVec ∧
      t.getMem (word 0xfbd328)=((getU64 src 20357 &&& mask64 41) ||| (UInt64.ofNat q <<< 41)).toBitVec:=by
  let src:=srcWord (A156.Codec.emit sig)
  have hl : (word (src 636)) <<< 59 ||| ((word (src 635)) <<< 27 ||| (word (src 634)) >>> 5)=(getU64 src 20293).toBitVec:=by
    exact getU64_unaligned_eq src 20293 (by decide)
  have hh : ((word (src 637)) <<< 50) >>> 23 ||| (word (src 636)) >>> 5=(getU64 src 20357 &&& mask64 41).toBitVec:=by
    have hw:=getU64_mask_two (m:=41) (sh:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (s.getWord32 (word (80 + 4 * 636))) (s.getWord32 (word (80 + 4 * 637))) (s.getWord32 (word (80 + 4 * 638)))
    rw [zeroExtend_sig_word hsig (i:=636) (by decide),zeroExtend_sig_word hsig (i:=637) (by decide),
        zeroExtend_sig_word hsig (i:=638) (by decide)] at hw
    exact hw.trans (by rw [UInt64.toBitVec_and,getU64_toBitVec src 20357];rfl)
  have hz : (((word (src 637)) <<< 50) >>> 23 ||| (word (src 636)) >>> 5) ||| (word q <<< 41)=((getU64 src 20357 &&& mask64 41) ||| (UInt64.ofNat q <<< 41)).toBitVec:=by
    rw [hh,UInt64.toBitVec_or];rfl
  have valid : blkq2.res.obligs s:=by
    simp only [Result.obligs,blkq2.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ha3,ha4]
    decide
  let t:=blkq2.res.toState s
  have run : Steps verifyImage s 17 17 t:=Steps.of_eq
    (symRun_sound blkq2 (blkq2_at (verifyImage:=verifyImage)) s hpc valid) rfl rfl
  have hm : ∀ a,t.getMem a=if a=word 0xfbd328 then ((getU64 src 20357 &&& mask64 41) ||| (UInt64.ofNat q <<< 41)).toBitVec
      else if a=word 0xfbd320 then (getU64 src 20293).toBitVec else s.getMem a:=by
    intro a
    change memEval s blkq2.res.st.mem a=_
    simp only [blkq2.res,memEval,Addr.eval,E.eval,ha3,ha4,hq,UnOp.eval,LoadKind.fromWord,BinOp.eval]
    rw [← hl,← hz]
    have w634 : (s.getWord32 (word (80 + 4 * 634))).zeroExtend 64=(word (src 634)):=zeroExtend_sig_word hsig (i:=634) (by decide)
    have w635 : (s.getWord32 (word (80 + 4 * 635))).zeroExtend 64=(word (src 635)):=zeroExtend_sig_word hsig (i:=635) (by decide)
    have w636 : (s.getWord32 (word (80 + 4 * 636))).zeroExtend 64=(word (src 636)):=zeroExtend_sig_word hsig (i:=636) (by decide)
    have w637 : (s.getWord32 (word (80 + 4 * 637))).zeroExtend 64=(word (src 637)):=zeroExtend_sig_word hsig (i:=637) (by decide)
    rw [← w634,← w635,← w636,← w637]
    rfl
  refine ⟨t,run,rfl,?_,?_,?_,?_⟩
  · intro r hr; cases r <;> first | exact False.elim (hr (by decide)) | rfl
  · intro a ha
    have ne0 : a ≠ word 0xfbd320:=by intro e; subst a; revert ha; decide
    have ne1 : a ≠ word 0xfbd328:=by intro e; subst a; revert ha; decide
    rw [hm,if_neg ne1,if_neg ne0]
  · rw [hm,if_neg (by decide),if_pos rfl]
  · rw [hm,if_pos rfl]

def blkq3_slice:=(fullSlice.drop 323).take 17
include slice in
theorem blkq3_at : CodeAt verifyImage 0x3a50#64 blkq3_slice:=codeAt_sub 323 17 (by decide)
shrincs_block blkq3 := symRun {} blkq3_slice 0x3a50#64 17

include slice in
theorem putQ3 {s : MachineState} {sig : Bytes 2735} {q : Nat}
    (hpc : s.pc=0x3a50#64) (ha3 : s.getReg .x13=word 0xfbd0c0)
    (ha4 : s.getReg .x14=word 2600) (hq : s.getReg .x17=word q) (hsig : Stored s 80 sig) :
    let src:=srcWord (A156.Codec.emit sig)
    ∃ t, Steps verifyImage s 17 17 t ∧ t.pc=0x3a94#64 ∧
      (∀ r ∉ ([.x10,.x11,.x15,.x28,.x29] : List Reg),t.getReg r=s.getReg r) ∧
      Outside 0xfbd330 0xfbd340 s t ∧
      t.getMem (word 0xfbd330)=(getU64 src 20398).toBitVec ∧
      t.getMem (word 0xfbd338)=((getU64 src 20462 &&& mask64 41) ||| (UInt64.ofNat q <<< 41)).toBitVec:=by
  let src:=srcWord (A156.Codec.emit sig)
  have hl : (word (src 639)) <<< 50 ||| ((word (src 638)) <<< 18 ||| (word (src 637)) >>> 14)=(getU64 src 20398).toBitVec:=by
    exact getU64_unaligned_eq src 20398 (by decide)
  have hh : ((word (src 640)) <<< 41) >>> 23 ||| (word (src 639)) >>> 14=(getU64 src 20462 &&& mask64 41).toBitVec:=by
    have hw:=getU64_mask_two (m:=41) (sh:=14) (by decide) (by decide) (by decide) (by decide) (by decide) (s.getWord32 (word (80 + 4 * 639))) (s.getWord32 (word (80 + 4 * 640))) (s.getWord32 (word (80 + 4 * 641)))
    rw [zeroExtend_sig_word hsig (i:=639) (by decide),zeroExtend_sig_word hsig (i:=640) (by decide),
        zeroExtend_sig_word hsig (i:=641) (by decide)] at hw
    exact hw.trans (by rw [UInt64.toBitVec_and,getU64_toBitVec src 20462];rfl)
  have hz : (((word (src 640)) <<< 41) >>> 23 ||| (word (src 639)) >>> 14) ||| (word q <<< 41)=((getU64 src 20462 &&& mask64 41) ||| (UInt64.ofNat q <<< 41)).toBitVec:=by
    rw [hh,UInt64.toBitVec_or];rfl
  have valid : blkq3.res.obligs s:=by
    simp only [Result.obligs,blkq3.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ha3,ha4]
    decide
  let t:=blkq3.res.toState s
  have run : Steps verifyImage s 17 17 t:=Steps.of_eq
    (symRun_sound blkq3 (blkq3_at (verifyImage:=verifyImage)) s hpc valid) rfl rfl
  have hm : ∀ a,t.getMem a=if a=word 0xfbd338 then ((getU64 src 20462 &&& mask64 41) ||| (UInt64.ofNat q <<< 41)).toBitVec
      else if a=word 0xfbd330 then (getU64 src 20398).toBitVec else s.getMem a:=by
    intro a
    change memEval s blkq3.res.st.mem a=_
    simp only [blkq3.res,memEval,Addr.eval,E.eval,ha3,ha4,hq,UnOp.eval,LoadKind.fromWord,BinOp.eval]
    rw [← hl,← hz]
    have w637 : (s.getWord32 (word (80 + 4 * 637))).zeroExtend 64=(word (src 637)):=zeroExtend_sig_word hsig (i:=637) (by decide)
    have w638 : (s.getWord32 (word (80 + 4 * 638))).zeroExtend 64=(word (src 638)):=zeroExtend_sig_word hsig (i:=638) (by decide)
    have w639 : (s.getWord32 (word (80 + 4 * 639))).zeroExtend 64=(word (src 639)):=zeroExtend_sig_word hsig (i:=639) (by decide)
    have w640 : (s.getWord32 (word (80 + 4 * 640))).zeroExtend 64=(word (src 640)):=zeroExtend_sig_word hsig (i:=640) (by decide)
    rw [← w637,← w638,← w639,← w640]
    rfl
  refine ⟨t,run,rfl,?_,?_,?_,?_⟩
  · intro r hr; cases r <;> first | exact False.elim (hr (by decide)) | rfl
  · intro a ha
    have ne0 : a ≠ word 0xfbd330:=by intro e; subst a; revert ha; decide
    have ne1 : a ≠ word 0xfbd338:=by intro e; subst a; revert ha; decide
    rw [hm,if_neg ne1,if_neg ne0]
  · rw [hm,if_neg (by decide),if_pos rfl]
  · rw [hm,if_pos rfl]

def blkq4_slice:=(fullSlice.drop 340).take 17
include slice in
theorem blkq4_at : CodeAt verifyImage 0x3a94#64 blkq4_slice:=codeAt_sub 340 17 (by decide)
shrincs_block blkq4 := symRun {} blkq4_slice 0x3a94#64 17

include slice in
theorem putQ4 {s : MachineState} {sig : Bytes 2735} {q : Nat}
    (hpc : s.pc=0x3a94#64) (ha3 : s.getReg .x13=word 0xfbd0c0)
    (ha4 : s.getReg .x14=word 2600) (hq : s.getReg .x16=word q) (hsig : Stored s 80 sig) :
    let src:=srcWord (A156.Codec.emit sig)
    ∃ t, Steps verifyImage s 17 17 t ∧ t.pc=0x3ad8#64 ∧
      (∀ r ∉ ([.x10,.x11,.x15,.x28,.x29] : List Reg),t.getReg r=s.getReg r) ∧
      Outside 0xfbd340 0xfbd350 s t ∧
      t.getMem (word 0xfbd340)=(getU64 src 20503).toBitVec ∧
      t.getMem (word 0xfbd348)=((getU64 src 20567 &&& mask64 41) ||| (UInt64.ofNat q <<< 41)).toBitVec:=by
  let src:=srcWord (A156.Codec.emit sig)
  have hl : (word (src 642)) <<< 41 ||| ((word (src 641)) <<< 9 ||| (word (src 640)) >>> 23)=(getU64 src 20503).toBitVec:=by
    exact getU64_unaligned_eq src 20503 (by decide)
  have hh : ((word (src 643)) <<< 32) >>> 23 ||| (word (src 642)) >>> 23=(getU64 src 20567 &&& mask64 41).toBitVec:=by
    have hw:=getU64_mask_two (m:=41) (sh:=23) (by decide) (by decide) (by decide) (by decide) (by decide) (s.getWord32 (word (80 + 4 * 642))) (s.getWord32 (word (80 + 4 * 643))) (s.getWord32 (word (80 + 4 * 644)))
    rw [zeroExtend_sig_word hsig (i:=642) (by decide),zeroExtend_sig_word hsig (i:=643) (by decide),
        zeroExtend_sig_word hsig (i:=644) (by decide)] at hw
    exact hw.trans (by rw [UInt64.toBitVec_and,getU64_toBitVec src 20567];rfl)
  have hz : (((word (src 643)) <<< 32) >>> 23 ||| (word (src 642)) >>> 23) ||| (word q <<< 41)=((getU64 src 20567 &&& mask64 41) ||| (UInt64.ofNat q <<< 41)).toBitVec:=by
    rw [hh,UInt64.toBitVec_or];rfl
  have valid : blkq4.res.obligs s:=by
    simp only [Result.obligs,blkq4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ha3,ha4]
    decide
  let t:=blkq4.res.toState s
  have run : Steps verifyImage s 17 17 t:=Steps.of_eq
    (symRun_sound blkq4 (blkq4_at (verifyImage:=verifyImage)) s hpc valid) rfl rfl
  have hm : ∀ a,t.getMem a=if a=word 0xfbd348 then ((getU64 src 20567 &&& mask64 41) ||| (UInt64.ofNat q <<< 41)).toBitVec
      else if a=word 0xfbd340 then (getU64 src 20503).toBitVec else s.getMem a:=by
    intro a
    change memEval s blkq4.res.st.mem a=_
    simp only [blkq4.res,memEval,Addr.eval,E.eval,ha3,ha4,hq,UnOp.eval,LoadKind.fromWord,BinOp.eval]
    rw [← hl,← hz]
    have w640 : (s.getWord32 (word (80 + 4 * 640))).zeroExtend 64=(word (src 640)):=zeroExtend_sig_word hsig (i:=640) (by decide)
    have w641 : (s.getWord32 (word (80 + 4 * 641))).zeroExtend 64=(word (src 641)):=zeroExtend_sig_word hsig (i:=641) (by decide)
    have w642 : (s.getWord32 (word (80 + 4 * 642))).zeroExtend 64=(word (src 642)):=zeroExtend_sig_word hsig (i:=642) (by decide)
    have w643 : (s.getWord32 (word (80 + 4 * 643))).zeroExtend 64=(word (src 643)):=zeroExtend_sig_word hsig (i:=643) (by decide)
    rw [← w640,← w641,← w642,← w643]
    rfl
  refine ⟨t,run,rfl,?_,?_,?_,?_⟩
  · intro r hr; cases r <;> first | exact False.elim (hr (by decide)) | rfl
  · intro a ha
    have ne0 : a ≠ word 0xfbd340:=by intro e; subst a; revert ha; decide
    have ne1 : a ≠ word 0xfbd348:=by intro e; subst a; revert ha; decide
    rw [hm,if_neg ne1,if_neg ne0]
  · rw [hm,if_neg (by decide),if_pos rfl]
  · rw [hm,if_pos rfl]


def blkPartial_slice:=(fullSlice.drop 262).take 7
include slice in
theorem blkPartial_at : CodeAt verifyImage 0x395c#64 blkPartial_slice:=codeAt_sub 262 7 (by decide)
shrincs_block blkPartial := symRun {} blkPartial_slice 0x395c#64 7

def Divisor (s : MachineState) := s.getMem (word 0xfbd6c8)=word 6689731897728
include slice in
theorem last_word {s : MachineState} {sig : Bytes 2735} {tr : Nat}
    (hpc : s.pc=0x395c#64) (ha3 : s.getReg .x13=word 0xfbd0c0)
    (ha4 : s.getReg .x14=word 2600) (ha6 : s.getReg .x16=word tr)
    (ht : tr < 635524530284160) (hh : Divisor s) (hsig : Stored s 80 sig) :
    ∃ t, Steps verifyImage s 7 10 t ∧ t.pc=0x3978#64 ∧
      (∀ r ∉ ([.x10,.x12,.x16] : List Reg),t.getReg r=s.getReg r) ∧
      t.getReg .x12=0#64 ∧ t.getReg .x16=word (tr / 6689731897728) ∧
      Outside 0xfbd2c8 0xfbd2d0 s t ∧
      t.getMem (word 0xfbd2c8)=0#64:=by
  have hv : rv64_divu (word tr) (word 6689731897728)=word (tr / 6689731897728):=by
    apply BitVec.eq_of_toNat_eq
    rw [rv64_divu,if_neg (by decide),BitVec.toNat_udiv,word_toNat (by omega),word_toNat (by decide),word_toNat (by omega)]
  have valid : blkPartial.res.obligs s:=by
    simp only [Result.obligs,blkPartial.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ha3]
    decide
  let t:=blkPartial.res.toState s
  have run : Steps verifyImage s 7 10 t:=Steps.of_eq
    (symRun_sound blkPartial (blkPartial_at (verifyImage:=verifyImage)) s hpc valid) rfl rfl
  refine ⟨t,run,rfl,?_,rfl,?_,?_,?_⟩
  · intro r hr; cases r <;> first | exact False.elim (hr (by decide)) | rfl
  · change rv64_divu (s.getReg .x16) (s.getMem (s.getReg .x13 + 1544#64))=_
    rw [ha6,ha3,show word 0xfbd0c0 + 1544#64=word 0xfbd6c8 from rfl,show s.getMem (word 0xfbd6c8)=_ from hh,hv]
  · intro a ha
    change memEval s blkPartial.res.st.mem a=_
    simp only [blkPartial.res,memEval,Addr.eval,E.eval,ha3]
    exact if_neg (by intro e; subst a; revert ha; decide)
  · change memEval s blkPartial.res.st.mem (word 0xfbd2c8)=_
    simp only [blkPartial.res,memEval,Addr.eval,E.eval,ha3]
    rw [if_pos (by decide)]
end A156.LinkedDecode.Emit
end Alternative2739

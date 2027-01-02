-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Decode.RvChain
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 23000
namespace Alternative2739
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.CodecMachine A156.LinkedDecode A156.LinkedDecode.Fetch A156.LinkedDecode.Stage1
open A156.LinkedDecode.Stage2 A156.LinkedDecode.Branch A156.LinkedDecode.Header A156.LinkedDecode.Stage6
namespace A156.LinkedDecode.Stage78
def streamSlice : List (BitVec 32):=[
 0xffc62283#32,0x00062303#32,0x0002d29b#32,0x02031313#32,0x005362b3#32,0x0058a023#32,0x00460613#32,0x00488893#32,
 0xff0610e3#32,0x00000613#32,0x00060663#32,0x00000013#32,0x00000013#32,0x0a810813#32,0x000038b7#32,0x9dc8889b#32,
 0x00ff02b7#32,0x8c82b283#32,0x31c85337#32,0xb1030313#32,0x9121be37#32,0x243e0e13#32,0x020e1e13#32,0x00007eb7#32,
 0x0e4e8e93#32,0x00006f37#32,0x061f0f1b#32,0x0aa00f93#32,0x00410413#32,0x36a344b7#32,0x62048493#32,0x02049493#32,
 0x02a00913#32,0x00000993#32,0x0068da13#32,0xffca7a13#32,0x01480a33#32,0x000a6a83#32,0x02099993#32,0x0159e9b3#32,
 0x0259bab3#32,0x01cada93#32,0x026a8b33#32,0x015a2023#32,0xffca0a13#32,0x416989b3#32,0xfd0a1ee3#32,0x02099a13#32,
 0x03ca3ab3#32,0x02eadb13#32,0x03db0bb3#32,0x417989bb#32,0x00261b93#32,0x03099c13#32,0x031c5c13#32,0x03ec0c33#32,
 0x015c5c13#32,0x03fc0cb3#32,0x419989bb#32,0x01740bb3#32,0x013b8023#32,0x018b80a3#32,0x002a9a93#32,0x031ad993#32,
 0x03e989b3#32,0x0159d993#32,0x03f989b3#32,0x413b09bb#32,0x013b8123#32,0x029a39b3#32,0x0349d993#32,0x013b81a3#32,
 0x00160613#32,0xf1288893#32,0xf5261ee3#32,0x0ac16803#32,0x0b016883#32,0x02089893#32,0x0108e833#32,0x0ab14883#32,
 0x03f80833#32,0x01180833#32,0x5d86b283#32,0x00100613#32,0x4502e263#32,0x00800e13#32,0x03c878b3#32,0x03c85633#32,
 0x23168a23#32,0x00800e13#32,0x03c678b3#32,0x03c65633#32,0x23168aa3#32,0x00900e13#32,0x03c678b3#32,0x03c65633#32,
 0x23168b23#32,0x00b00e13#32,0x03c678b3#32,0x03c65633#32,0x23168ba3#32,0x01900e13#32,0x03c678b3#32,0x03c65633#32,
 0x23168c23#32,0x50000e13#32,0x03c65eb3#32,0x0c500e13#32,0x03cef333#32,0x03cedeb3#32,0x0be00e13#32,0x03cef2b3#32,
 0x03cedeb3#32,0x0d300e13#32,0x03cef8b3#32,0x0e000463#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,
 0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,
 0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,
 0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,
 0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,
 0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,
 0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,
 0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x21068e13#32,0x08710e93#32,0x6a538393#32,
 0x000ecf03#32,0x01ee0023#32,0x001e0e13#32,0x001e8e93#32,0xfe7e18e3#32,0x00ff03b7#32,0x50000393#32,0x027653b3#32,
 0x50000e13#32,0x00452e83#32,0x03c383b3#32,0x00056e03#32,0x407603b3#32,0x020e9e93#32,0x00c52603#32,0x01ceee33#32,
 0x00856e83#32,0x01c5b023#32,0x03f61613#32,0x01f65613#32,0x01d66633#32,0x00c5b423#32,0x02058593#32,0x00410613#32,
 0x0a100e13#32,0x08710e93#32,0x02000f13#32,0x0380006f#32,0x00064403#32,0x00749493#32,0x0074d493#32,0xfff5b823#32,
 0x03941f93#32,0x009fefb3#32,0xfff5bc23#32,0x00745413#32,0x0085b023#32,0x00160613#32,0x01858593#32,0x079e0e13#32,
 0x07d60e63#32,0xfc0e0413#32,0x00545f9b#32,0x002f9f93#32,0x01f50933#32,0x00096f83#32,0x00496983#32,0x01f47413#32,
 0x008fdfb3#32,0x408f04b3#32,0x009999b3#32,0x01f9efb3#32,0x00040a63#32,0x00896903#32,0x408009bb#32,0x01391933#32,
 0x01f96fb3#32,0x005e591b#32,0x00291913#32,0x01250933#32,0x00096983#32,0x00496a03#32,0x0089d9b3#32,0x009a14b3#32,
 0x0134e4b3#32,0xf60406e3#32,0x00896903#32,0x4080043b#32,0x00891433#32,0x009464b3#32,0xf59ff06f#32,0x7d050513#32,
 0x1d978593#32,0x00068613#32,0x00052783#32,0xffc56e03#32,0xff856e83#32,0x03479793#32,0x014e1e13#32,0x00cede93#32,
 0x01de6e33#32,0x01c7e7b3#32,0x00f63023#32,0x00850513#32,0x00860613#32,0xfcb51ae3#32
]
theorem streamSlice_length : streamSlice.length=262:=rfl
class HasStream (im : Image) : Prop where
  here : CodeAt im 0x3544#64 streamSlice
variable {verifyImage : Image} [slice : HasStream verifyImage]
include slice in
theorem codeAt_sub (off len : Nat) (h : off + len ≤ 262) :
  CodeAt verifyImage (word (0x3544 + 4 * off)) ((streamSlice.drop off).take len):=by
 have hlen : ((streamSlice.drop off).take len).length=len:=by
  simp [streamSlice_length]; omega
 have hpc : (word (0x3544 + 4 * off)).toNat=0x3544 + 4 * off:=word_toNat (by omega)
 refine ⟨by rw [hpc]; omega,by rw [hpc]; omega,by rw [hpc,hlen]; omega,?_⟩
 have hdiv : ((word (0x3544 + 4 * off)).toNat - 0x1000) / 4=2385 + off:=by rw [hpc]; omega
 rw [hdiv]
 have hpref : streamSlice <+: verifyImage.code.drop 2385:=slice.here.2.2.2
 obtain ⟨rest,hrest⟩:=hpref
 have hdrop : verifyImage.code.drop (2385 + off)=streamSlice.drop off ++ rest:=by
  rw [← List.drop_drop,← hrest,List.drop_append_of_le_length (by rw [streamSlice_length]; omega)]
 rw [hdrop]
 have htake : (streamSlice.drop off).take len <+: streamSlice.drop off:=List.take_prefix _ _
 exact htake.trans (List.prefix_append _ _)
include slice in
theorem verifyImage_code_at (off : Nat) (hoff : off < 262) :
  verifyImage.code[2385 + off]? = streamSlice[off]? := by
 have hpref : streamSlice <+: verifyImage.code.drop 2385:=slice.here.2.2.2
 obtain ⟨rest,hrest⟩:=hpref
 have h1 : verifyImage.code[2385 + off]? = (verifyImage.code.drop 2385)[off]? := by
  rw [List.getElem?_drop]
 rw [h1,← hrest,List.getElem?_append_left (by rw [streamSlice_length]; omega)]
include slice in
theorem step_stream {s t : MachineState} {off : Nat} {w : BitVec 32} {m : Micro} {c : Nat}
    (hoff : off < 262)
    (hpc : s.pc=word (0x3544 + 4 * off))
    (hw : streamSlice[off]? = some w)
    (hdec : (decodeInstruction w).bind (fun i =>
      (classify i).map (fun m' => (m', instructionCycles i))) = some (m, c))
    (hm : m.exec s=some t) :
    Steps verifyImage s 1 c t:=by
  have hpc_nat : (word (0x3544 + 4 * off)).toNat=0x3544 + 4 * off:=word_toNat (by omega)
  apply step_word hpc (by rw [hpc_nat]; omega) (by rw [hpc_nat]; omega) _ hdec hm
  have hidx : ((word (0x3544 + 4 * off)).toNat - 0x1000) / 4=2385 + off:=by rw [hpc_nat]; omega
  rw [hidx,verifyImage_code_at (verifyImage:=verifyImage) off hoff,hw]
private theorem signExtend_shl_ge32 (w : BitVec 32) {k : Nat} (hk32 : 32 ≤ k) (hk64 : k < 64) :
    w.signExtend 64 <<< k=w.zeroExtend 64 <<< k:=by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_shiftLeft,BitVec.getLsbD_signExtend,BitVec.zeroExtend,
    BitVec.getLsbD_setWidth,hi,decide_true,Bool.true_and]
  by_cases hlt : i < k
  · simp [hlt]
  · simp [hlt,show i - k < 32 by omega]
theorem getU64_unaligned_eq (src : Nat→ Nat) (bp : Nat) (hsh : bp % 32 ≠ 0) :
  (word (src (bp / 32 + 2)) <<< (64 - bp % 32)) |||
   ((word (src (bp / 32 + 1)) <<< (32 - bp % 32)) ||| (word (src (bp / 32)) >>> (bp % 32))) =
   (getU64 src bp).toBitVec:=by
 rw [getU64_toBitVec src bp,if_pos hsh,BitVec.or_comm]
 congr 1
 exact BitVec.or_comm _ _
include slice in
private theorem stage7_iter {s : MachineState} {sig : Bytes 2738} {i : Nat} (hi : i < 65)
    (hpc : s.pc=0x392c#64)
    (ha0 : s.getReg .x10=word (2080 + 8 * i))
    (ha1 : s.getReg .x11=word 2600)
    (ha2 : s.getReg .x12=word (0xfef260 + 8 * i))
    (hsig : Stored s 80 sig) :
    ∃ t : MachineState,Steps verifyImage s 12 12 t ∧
      t.pc=(if i + 1 < 65 then 0x392c#64 else 0x395c#64) ∧
      t.getReg .x10=word (2080 + 8 * (i + 1)) ∧
      t.getReg .x12=word (0xfef260 + 8 * (i + 1)) ∧
      (∀ r ∉ ([.x10,.x12,.x15,.x28,.x29] : List Reg),t.getReg r=s.getReg r) ∧
      Outside (0xfef260 + 8 * i) (0xfef260 + 8 * (i + 1)) s t ∧
      t.getMem (word (0xfef260 + 8 * i))=(getU64 (srcWord (A156.Codec.emit sig)) (15948 + 64 * i)).toBitVec:=by
  let src:=srcWord (A156.Codec.emit sig)
  let bp:=15948 + 64 * i
  have hbp_div : bp / 32=498 + 2 * i:=by omega
  have hbp_mod : bp % 32=12:=by omega
  have hw0 : (s.getWord32 (word (80 + 4 * (498 + 2 * i)))).zeroExtend 64=word (src (498 + 2 * i)) :=
    zeroExtend_sig_word hsig (i:=498 + 2 * i) (by omega)
  have hw1 : (s.getWord32 (word (80 + 4 * (499 + 2 * i)))).zeroExtend 64=word (src (499 + 2 * i)) :=
    zeroExtend_sig_word hsig (i:=499 + 2 * i) (by omega)
  have hw2 : (s.getWord32 (word (80 + 4 * (500 + 2 * i)))).zeroExtend 64=word (src (500 + 2 * i)) :=
    zeroExtend_sig_word hsig (i:=500 + 2 * i) (by omega)
  let w2raw:=s.getWord32 (word (2080 + 8 * i))
  have hw2_shl : w2raw.signExtend 64 <<< 52=word (src (500 + 2 * i)) <<< 52:=by
    rw [signExtend_shl_ge32 _ (by decide) (by decide)]
    have heq : 2080 + 8 * i=80 + 4 * (500 + 2 * i):=by omega
    dsimp only [w2raw]; rw [heq,hw2]
  have hcomb : (word (src (500 + 2 * i)) <<< 52) |||
      ((word (src (499 + 2 * i)) <<< 20) ||| (word (src (498 + 2 * i)) >>> 12)) =
      (getU64 src bp).toBitVec:=by
    have h:=getU64_unaligned_eq src bp (by omega)
    rw [hbp_div,hbp_mod,
        show 498 + 2 * i + 2=500 + 2 * i by omega,
        show 498 + 2 * i + 1=499 + 2 * i by omega] at h
    exact h
  let u1:=(s.setReg .x15 (w2raw.signExtend 64)).setPC 0x3930#64
  have st1 : Steps verifyImage s 1 1 u1:=by
    refine step_stream (off:=250) (m := .load .w .x15 .x10 0#64) (c:=1) (by decide) hpc rfl rfl ?_
    have ha : word (2080 + 8 * i) + 0#64=word (2080 + 8 * i):=by simp
    have hv : accessValid (word (2080 + 8 * i)) 4=true :=
      accessValid_word (by unfold MEMORY_BYTES; omega) (by omega)
    simp only [Micro.exec,LoadKind.width,LoadKind.read,ha0,ha,hv,↓reduceIte,hpc,u1]; rfl
  let u2:=(u1.setReg .x28 (word (src (499 + 2 * i)))).setPC 0x3934#64
  have st2 : Steps verifyImage u1 1 1 u2:=by
    refine step_stream (off:=251) (m := .load .wu .x28 .x10 (-4#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr10 : u1.getReg .x10=word (2080 + 8 * i):=by
      simp only [u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact ha0
    have ha : word (2080 + 8 * i) + (-4#64)=word (80 + 4 * (499 + 2 * i)):=by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, word_toNat (by omega), show (-4#64 : Word).toNat = 2 ^ 64 - 4 by rfl,
          word_toNat (by omega)]; omega
    have hv : accessValid (word (80 + 4 * (499 + 2 * i))) 4=true :=
      accessValid_word (by unfold MEMORY_BYTES; omega) (by omega)
    simp only [Micro.exec,LoadKind.width,LoadKind.read,hr10,ha,hv,↓reduceIte]
    change some ((u1.setReg .x28 ((s.getWord32 (word (80 + 4 * (499 + 2 * i)))).zeroExtend 64)).setPC 0x3934#64)=_
    rw [hw1]
  let u3:=(u2.setReg .x29 (word (src (498 + 2 * i)))).setPC 0x3938#64
  have st3 : Steps verifyImage u2 1 1 u3:=by
    refine step_stream (off:=252) (m := .load .wu .x29 .x10 (-8#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr10 : u2.getReg .x10=word (2080 + 8 * i):=by
      simp only [u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact ha0
    have ha : word (2080 + 8 * i) + (-8#64)=word (80 + 4 * (498 + 2 * i)):=by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, word_toNat (by omega), show (-8#64 : Word).toNat = 2 ^ 64 - 8 by rfl,
          word_toNat (by omega)]; omega
    have hv : accessValid (word (80 + 4 * (498 + 2 * i))) 4=true :=
      accessValid_word (by unfold MEMORY_BYTES; omega) (by omega)
    simp only [Micro.exec,LoadKind.width,LoadKind.read,hr10,ha,hv,↓reduceIte]
    change some ((u2.setReg .x29 ((s.getWord32 (word (80 + 4 * (498 + 2 * i)))).zeroExtend 64)).setPC 0x3938#64)=_
    rw [hw0]
  let u4:=(u3.setReg .x15 (word (src (500 + 2 * i)) <<< 52)).setPC 0x393c#64
  have st4 : Steps verifyImage u3 1 1 u4:=by
    refine step_stream (off:=253) (m := .alu .x15 .sll (.reg .x15) (.imm 52#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr15 : u3.getReg .x15=w2raw.signExtend 64:=by
      simp only [u3,u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr15]
    change some ((u3.setReg .x15 (w2raw.signExtend 64 <<< 52)).setPC 0x393c#64)=_
    rw [hw2_shl]
  let u5:=(u4.setReg .x28 (word (src (499 + 2 * i)) <<< 20)).setPC 0x3940#64
  have st5 : Steps verifyImage u4 1 1 u5:=by
    refine step_stream (off:=254) (m := .alu .x28 .sll (.reg .x28) (.imm 20#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr28 : u4.getReg .x28=word (src (499 + 2 * i)):=by
      simp only [u4,u3,u2,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr28,u5]; rfl
  let u6:=(u5.setReg .x29 (word (src (498 + 2 * i)) >>> 12)).setPC 0x3944#64
  have st6 : Steps verifyImage u5 1 1 u6:=by
    refine step_stream (off:=255) (m := .alu .x29 .srl (.reg .x29) (.imm 12#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr29 : u5.getReg .x29=word (src (498 + 2 * i)):=by
      simp only [u5,u4,u3,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr29,u6]; rfl
  let u7:=(u6.setReg .x28 ((word (src (499 + 2 * i)) <<< 20) ||| (word (src (498 + 2 * i)) >>> 12))).setPC 0x3948#64
  have st7 : Steps verifyImage u6 1 1 u7:=by
    refine step_stream (off:=256) (m := .alu .x28 .or (.reg .x28) (.reg .x29)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr28 : u6.getReg .x28=word (src (499 + 2 * i)) <<< 20:=by
      simp only [u6,u5,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr29 : u6.getReg .x29=word (src (498 + 2 * i)) >>> 12:=by
      simp only [u6,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr28,hr29,u7]; rfl
  let u8:=(u7.setReg .x15 (getU64 src bp).toBitVec).setPC 0x394c#64
  have st8 : Steps verifyImage u7 1 1 u8:=by
    refine step_stream (off:=257) (m := .alu .x15 .or (.reg .x15) (.reg .x28)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr15 : u7.getReg .x15=word (src (500 + 2 * i)) <<< 52:=by
      simp only [u7,u6,u5,u4,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr28 : u7.getReg .x28=(word (src (499 + 2 * i)) <<< 20) ||| (word (src (498 + 2 * i)) >>> 12):=by
      simp only [u7,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr15,hr28,hcomb,u8]; rfl
  let u9:=(u8.setMem (word (0xfef260 + 8 * i)) (getU64 src bp).toBitVec).setPC 0x3950#64
  have st9 : Steps verifyImage u8 1 1 u9:=by
    refine step_stream (off:=258) (m := .store .d .x12 .x15 0#64) (c:=1) (by decide) rfl rfl rfl ?_
    have hr12 : u8.getReg .x12=word (0xfef260 + 8 * i):=by
      simp only [u8,u7,u6,u5,u4,u3,u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact ha2
    have hr15 : u8.getReg .x15=(getU64 src bp).toBitVec:=by
      simp only [u8,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have ha : word (0xfef260 + 8 * i) + 0#64=word (0xfef260 + 8 * i):=by simp
    have hv : accessValid (word (0xfef260 + 8 * i)) 8=true :=
      accessValid_word (by unfold MEMORY_BYTES; omega) (by omega)
    simp only [Micro.exec,StoreKind.width,StoreKind.write,hr12,hr15,ha,hv,↓reduceIte,u9]; rfl
  let u10:=(u9.setReg .x10 (word (2080 + 8 * (i + 1)))).setPC 0x3954#64
  have st10 : Steps verifyImage u9 1 1 u10:=by
    refine step_stream (off:=259) (m := .alu .x10 .add (.reg .x10) (.imm 8#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr10 : u9.getReg .x10=word (2080 + 8 * i):=by
      simp only [u9,u8,u7,u6,u5,u4,u3,u2,u1,getReg_setPC,getReg_setMem,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact ha0
    have hadd : word (2080 + 8 * i) + 8#64=word (2080 + 8 * (i + 1)):=by
      have h:=word_add_eq (a:=2080 + 8 * i) (b:=8) (by omega) (by decide) (by omega)
      have heq : 2080 + 8 * i + 8=2080 + 8 * (i + 1):=by omega
      rw [heq] at h; exact h
    simp only [Micro.exec,BinOp.eval,Src.eval,hr10,hadd,u10]; rfl
  let u11:=(u10.setReg .x12 (word (0xfef260 + 8 * (i + 1)))).setPC 0x3958#64
  have st11 : Steps verifyImage u10 1 1 u11:=by
    refine step_stream (off:=260) (m := .alu .x12 .add (.reg .x12) (.imm 8#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr12 : u10.getReg .x12=word (0xfef260 + 8 * i):=by
      simp only [u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,getReg_setPC,getReg_setMem,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact ha2
    have hadd : word (0xfef260 + 8 * i) + 8#64=word (0xfef260 + 8 * (i + 1)):=by
      have h:=word_add_eq (a:=0xfef260 + 8 * i) (b:=8) (by omega) (by decide) (by omega)
      have heq : 0xfef260 + 8 * i + 8=0xfef260 + 8 * (i + 1):=by omega
      rw [heq] at h; exact h
    simp only [Micro.exec,BinOp.eval,Src.eval,hr12,hadd,u11]; rfl
  let nextPc : Word:=if i + 1 < 65 then 0x392c#64 else 0x395c#64
  let u12:=u11.setPC nextPc
  have st12 : Steps verifyImage u11 1 1 u12:=by
    refine step_stream (off:=261) (m := .branch .ne .x10 .x11 (-44#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr10 : u11.getReg .x10=word (2080 + 8 * (i + 1)):=by
      simp only [u11,u10,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr11 : u11.getReg .x11=word 2600:=by
      simp only [u11,u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,getReg_setPC,getReg_setMem,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact ha1
    have hpc11 : u11.pc=0x3958#64:=rfl
    simp only [Micro.exec,CmpOp.eval,hr10,hr11,hpc11]
    by_cases hlt : i + 1 < 65
    · have hne : word (2080 + 8 * (i + 1)) ≠ word 2600 := word_ne_of_ne (by omega) (by decide) (by omega)
      have hcmp : (word (2080 + 8 * (i + 1)) != word 2600)=true:=by simp [hne]
      simp only [hcmp,↓reduceIte,nextPc,hlt,u12]; rfl
    · have heq : 2080 + 8 * (i + 1) = 2600 := by omega
      simp only [heq,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,nextPc,hlt,u12]; rfl
  have hsteps : Steps verifyImage s 12 12 u12 :=
    Steps.of_eq (st1.trans (st2.trans (st3.trans (st4.trans (st5.trans (st6.trans (st7.trans
      (st8.trans (st9.trans (st10.trans (st11.trans st12))))))))))) rfl rfl
  have hpres : ∀ r ∉ ([.x10,.x12,.x15,.x28,.x29] : List Reg),u12.getReg r=s.getReg r:=by
    intro r hr
    have h10 : r ≠ .x10:=fun h=>hr (by simp [h])
    have h12 : r ≠ .x12:=fun h=>hr (by simp [h])
    have h15 : r ≠ .x15:=fun h=>hr (by simp [h])
    have h28 : r ≠ .x28:=fun h=>hr (by simp [h])
    have h29 : r ≠ .x29:=fun h=>hr (by simp [h])
    simp only [u12,u11,u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,getReg_setPC,getReg_setMem,
      getReg_setReg_ne _ (Ne.symm h10),getReg_setReg_ne _ (Ne.symm h12),
      getReg_setReg_ne _ (Ne.symm h15),getReg_setReg_ne _ (Ne.symm h28),
      getReg_setReg_ne _ (Ne.symm h29)]
  have hout : Outside (0xfef260 + 8 * i) (0xfef260 + 8 * (i + 1)) s u12 :=
    Outside.setMem_self u8 (by rw [word_toNat (by omega)]) (by rw [word_toNat (by omega)]; omega) _
  have hm12 : ∀ a,u12.getMem a=(u8.setMem (word (0xfef260 + 8 * i)) (getU64 src bp).toBitVec).getMem a:=fun _=>rfl
  exact ⟨u12,hsteps,rfl,
    by simp only [u12,u11,u10,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte],
    by simp only [u12,u11,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte],
    hpres,hout,by rw [hm12,MachineState.getMem_setMem_eq]⟩
include slice in
private theorem stage7_loop {s : MachineState} {sig : Bytes 2738}
    (hpc : s.pc=0x392c#64) (ha0 : s.getReg .x10=word 2080)
    (ha1 : s.getReg .x11=word 2600) (ha2 : s.getReg .x12=word 0xfef260)
    (hsig : Stored s 80 sig) :
    ∀ m ≤ 65,
    ∃ t : MachineState,Steps verifyImage s (12 * m) (12 * m) t ∧
      t.pc=(if m < 65 then 0x392c#64 else 0x395c#64) ∧
      t.getReg .x10=word (2080 + 8 * m) ∧
      t.getReg .x12=word (0xfef260 + 8 * m) ∧
      (∀ r ∉ ([.x10,.x12,.x15,.x28,.x29] : List Reg),t.getReg r=s.getReg r) ∧
      Outside 0xfef260 (0xfef260 + 8 * m) s t ∧
      (∀ i < m,t.getMem (word (0xfef260 + 8 * i))=(getU64 (srcWord (A156.Codec.emit sig)) (15948 + 64 * i)).toBitVec):=by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨s, Steps.refl s, by simpa using hpc, ha0, ha2, fun _ _ => rfl,
      Outside.refl _ _ s,fun _ h=>absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm
    obtain ⟨u,hsu,hupc,hua0,hua2,hupres,huout,hust⟩:=ih (by omega)
    have hm64 : m < 65:=by omega
    rw [if_pos hm64] at hupc
    have huout_wide : Outside 0xfef260 0xfef468 s u:=Outside.mono huout (Nat.le_refl _) (by omega)
    have husig : Stored u 80 sig :=
      hsig.keep (fun k hk=>huout_wide _ (Or.inl (by rw [word_toNat (by omega)]; omega)))
    obtain ⟨t,hut,htpc,hta0,hta2,htpres,htout,htnew⟩ :=
      stage7_iter (verifyImage:=verifyImage) hm64 hupc hua0 ((hupres .x11 (by decide)).trans ha1) hua2 husig
    refine ⟨t, Steps.trans_eq hsu hut (by omega) (by omega), htpc, hta0, hta2,
      fun r hr=>(htpres r hr).trans (hupres r hr),
      Outside.trans (Outside.mono huout (Nat.le_refl _) (by omega))
        (Outside.mono htout (by omega) (Nat.le_refl _)),?_⟩
    intro i hi
    by_cases him : i < m
    · rw [htout _ (Or.inl (by rw [word_toNat (by omega)]; omega))]
      exact hust i him
    · have heq : i = m := by omega
      subst heq; exact htnew
include slice in
theorem stage7_run {s0 s3 s6 : MachineState} {sig : Bytes 2738}
    (hp6 : Post6 s0 s3 sig s6) (hsig : Stored s6 80 sig) :
    ∃ s7 : MachineState,Steps verifyImage s6 783 783 s7 ∧
      s7.pc=0x395c#64 ∧
      (∀ r ∉ ([.x10,.x11,.x12,.x15,.x28,.x29] : List Reg),s7.getReg r=s6.getReg r) ∧
      Outside 0xfef260 0xfef468 s6 s7 ∧
      (∀ i < 65,s7.getMem (word (0xfef260 + 8 * i))=(getU64 (srcWord (A156.Codec.emit sig)) (15948 + 64 * i)).toBitVec):=by
  let p1:=(s6.setReg .x10 (word 2080)).setPC 0x3924#64
  have sp1 : Steps verifyImage s6 1 1 p1 :=
    step_stream (off:=247) (m := .alu .x10 .add (.reg .x10) (.imm 2000#64)) (c:=1)
      (by decide) hp6.pc rfl rfl (by simp only [Micro.exec,BinOp.eval,Src.eval,hp6.a0,hp6.pc,p1]; rfl)
  let p2:=(p1.setReg .x11 (word 2600)).setPC 0x3928#64
  have sp2 : Steps verifyImage p1 1 1 p2:=by
    refine step_stream (off:=248) (m := .alu .x11 .add (.reg .x15) (.imm 473#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr15 : p1.getReg .x15=word 2127:=by
      simp only [p1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact hp6.a5
    simp only [Micro.exec,BinOp.eval,Src.eval,hr15,p2]; rfl
  let p3:=(p2.setReg .x12 (word 0xfef260)).setPC 0x392c#64
  have sp3 : Steps verifyImage p2 1 1 p3:=by
    refine step_stream (off:=249) (m := .alu .x12 .add (.reg .x13) (.imm 0#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr13 : p2.getReg .x13=word 0xfef260:=by
      simp only [p2,p1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact hp6.a3
    simp only [Micro.exec,BinOp.eval,Src.eval,hr13,p3]; rfl
  obtain ⟨s7,hloop,h7pc,_,_,h7pres,h7out,h7st⟩ :=
    stage7_loop (verifyImage:=verifyImage) (s:=p3) rfl
      (by simp only [p3,p2,p1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte])
      (by simp only [p3,p2,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte])
      (by simp only [p3,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte])
      (hsig.keep (fun _ _=>rfl)) 65 (Nat.le_refl 65)
  have hsteps : Steps verifyImage s6 783 783 s7 :=
    Steps.trans_eq (Steps.trans_eq (Steps.trans_eq sp1 sp2 rfl rfl) sp3 rfl rfl) hloop rfl rfl
  have hpres : ∀ r ∉ ([.x10,.x11,.x12,.x15,.x28,.x29] : List Reg),s7.getReg r=s6.getReg r:=by
    intro r hr
    have h10 : r ≠ .x10:=fun h=>hr (by simp [h])
    have h11 : r ≠ .x11:=fun h=>hr (by simp [h])
    have h12 : r ≠ .x12:=fun h=>hr (by simp [h])
    have e1 := h7pres r (by simp [h10, h12, show r ≠ .x15 from fun h => hr (by simp [h]),
      show r ≠ .x28 from fun h=>hr (by simp [h]),show r ≠ .x29 from fun h=>hr (by simp [h])])
    simpa only [p3,p2,p1,getReg_setPC,getReg_setReg_ne _ (Ne.symm h10),
      getReg_setReg_ne _ (Ne.symm h11),getReg_setReg_ne _ (Ne.symm h12)] using e1
  exact ⟨s7, hsteps, by simpa using h7pc, hpres,
    fun a ha=>by
      have h7out' : Outside 0xfef260 0xfef468 p3 s7 := by
        simpa only [show (0xfef260 : Nat) + 8 * 65=0xfef468 by decide] using h7out
      exact h7out' a ha,
    h7st⟩
end A156.LinkedDecode.Stage78
end Alternative2739

-- SPDX-License-Identifier: Apache-2.0
-- Decoder fragment for 2739_14_0. Derived from LocalUnrank and Stage2Branch.
import ShrincsGolfCandidate.CamusA156.Scheme.Security.CodecMachine
import ShrincsGolfCandidate.Upstream.Rv64Machine
import Mathlib.Tactic.Ring
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option exponentiation.threshold 23000
namespace Alternative2739
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.CodecMachine
namespace A156.LinkedDecode
def word (n : Nat):=BitVec.ofNat 64 n
theorem plus {x y : Word} (h : x=y) (c : Word) : x+c=y+c := congrArg (·+c) h
def Outside (lo hi : Nat) (s t : MachineState) : Prop :=
 ∀ a : Word,a.toNat < lo∨hi ≤ a.toNat→ t.getMem a=s.getMem a
variable {verifyImage : Image}
theorem Outside.refl (lo hi : Nat) (s : MachineState) : Outside lo hi s s :=
 fun _ _=>rfl
theorem Outside.trans {lo hi : Nat} {s t u : MachineState}
    (h1 : Outside lo hi s t) (h2 : Outside lo hi t u) : Outside lo hi s u :=
  fun a ha=>(h2 a ha).trans (h1 a ha)
theorem Outside.mono {lo₁ hi₁ lo₂ hi₂ : Nat} {s t : MachineState}
    (h : Outside lo₁ hi₁ s t) (hlo : lo₂ ≤ lo₁) (hhi : hi₁ ≤ hi₂) : Outside lo₂ hi₂ s t :=
  fun a ha=>h a (by omega)
theorem Outside.setPC {lo hi : Nat} {s t : MachineState} (h : Outside lo hi s t) (pc : Word) :
    Outside lo hi s (t.setPC pc):=h
theorem Outside.setReg {lo hi : Nat} {s t : MachineState} (h : Outside lo hi s t) (r : Reg) (v : Word) :
    Outside lo hi s (t.setReg r v):=by
  intro a ha
  unfold MachineState.setReg
  split <;> exact h a ha
theorem Outside.setMem_self {lo hi : Nat} (s : MachineState) {a : Word}
    (hlo : lo ≤ a.toNat) (hhi : a.toNat < hi) (v : Word) :
    Outside lo hi s (s.setMem a v):=by
  intro a' ha'
  have hne : a' ≠ a := by
    intro he; subst he; omega
  exact MachineState.getMem_setMem_ne hne
theorem alignToDword_bounds {lo hi : Nat} (hlo8 : lo % 8=0) (hhi8 : hi % 8=0)
    {a : Word} (hlo : lo ≤ a.toNat) (hhi : a.toNat < hi) :
    lo ≤ (alignToDword a).toNat∧(alignToDword a).toNat < hi:=by
  rw [alignToDword_toNat]
  omega
theorem alignToDword_outside {lo hi : Nat} (hlo8 : lo % 8=0) (hhi8 : hi % 8=0)
    {a : Word} (hout : a.toNat < lo∨hi ≤ a.toNat) :
    (alignToDword a).toNat < lo∨hi ≤ (alignToDword a).toNat:=by
  rw [alignToDword_toNat]
  omega
theorem Outside.setWord32_self {lo hi : Nat} (hlo8 : lo % 8=0) (hhi8 : hi % 8=0)
    (s : MachineState) {a : Word} (hlo : lo ≤ a.toNat) (hhi : a.toNat < hi) (v : BitVec 32) :
    Outside lo hi s (s.setWord32 a v):=by
  have hb:=alignToDword_bounds hlo8 hhi8 hlo hhi
  exact Outside.setMem_self s hb.1 hb.2 _
theorem Outside.setByte_self {lo hi : Nat} (hlo8 : lo % 8=0) (hhi8 : hi % 8=0)
    (s : MachineState) {a : Word} (hlo : lo ≤ a.toNat) (hhi : a.toNat < hi) (b : BitVec 8) :
    Outside lo hi s (s.setByte a b):=by
  have hb:=alignToDword_bounds hlo8 hhi8 hlo hhi
  exact Outside.setMem_self s hb.1 hb.2 _
theorem Outside.getWord32 {lo hi : Nat} (hlo8 : lo % 8=0) (hhi8 : hi % 8=0)
    {s t : MachineState} (h : Outside lo hi s t) {a : Word}
    (hout : a.toNat < lo∨hi ≤ a.toNat) :
    t.getWord32 a=s.getWord32 a:=by
  simp only [MachineState.getWord32]
  rw [h (alignToDword a) (alignToDword_outside hlo8 hhi8 hout)]
theorem Outside.getByte {lo hi : Nat} (hlo8 : lo % 8=0) (hhi8 : hi % 8=0)
    {s t : MachineState} (h : Outside lo hi s t) {a : Word}
    (hout : a.toNat < lo∨hi ≤ a.toNat) :
    t.getByte a=s.getByte a:=by
  simp only [MachineState.getByte]
  rw [h (alignToDword a) (alignToDword_outside hlo8 hhi8 hout)]
private theorem mask32_getLsbD (k : Nat) (hk : k < 64) :
  (0xffffffff#64 : BitVec 64).getLsbD k=decide (k < 32):=by
 revert k; decide
private theorem mask8_getLsbD (k : Nat) (hk : k < 64) :
  (0xff#64 : BitVec 64).getLsbD k=decide (k < 8):=by
 revert k; decide
private theorem extractWord32_replaceWord32_eq (w : Word) (pos : Nat) (hpos : pos < 2) (v : BitVec 32) :
  extractWord32 (replaceWord32 w pos v) pos=v:=by
 apply BitVec.eq_of_getLsbD_eq; intro i hi
 simp only [extractWord32,replaceWord32,BitVec.truncate,BitVec.zeroExtend,
  BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_or,
  BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,hi,decide_true,Bool.true_and]
 have hlt : pos * 32 + i < 64:=by omega
 have hsub : pos * 32 + i - pos * 32=i:=by omega
 have hi64 : i < 64:=by omega
 have hm:=mask32_getLsbD i hi64
 simp [hlt,hsub,hi,hi64,hm]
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
private theorem extractWord32_replaceByte_disjoint (w : Word) (bp wp : Nat)
   (hbp : bp < 8) (hwp : wp < 2) (hdisj : bp / 4 ≠ wp) (b : BitVec 8) :
   extractWord32 (replaceByte w bp b) wp=extractWord32 w wp:=by
 apply BitVec.eq_of_getLsbD_eq; intro i hi
 simp only [extractWord32,replaceByte,BitVec.truncate,BitVec.zeroExtend,
   BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_or,
   BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,hi,decide_true,Bool.true_and]
 have hlt : wp * 32 + i < 64:=by omega
 by_cases hle : bp * 8 ≤ wp * 32 + i
 · have hbig : 8 ≤ wp * 32 + i - bp * 8 := by omega
   have hb : b.getLsbD (wp * 32 + i - bp * 8)=false:=BitVec.getLsbD_of_ge b _ hbig
   have hm:=mask8_getLsbD (wp * 32 + i - bp * 8) (by omega)
   simp [hlt,show ¬ (wp * 32 + i < bp * 8) by omega,show ¬ (wp * 32 + i - bp * 8 < 8) by omega,hm,hb]
 · simp [hlt,show wp * 32 + i < bp * 8 by omega]
theorem getWord32_setWord32_eq (s : MachineState) (a : Word) (v : BitVec 32) :
  (s.setWord32 a v).getWord32 a=v:=by
 simp only [MachineState.getWord32,MachineState.setWord32,MachineState.getMem_setMem_eq]
 apply extractWord32_replaceWord32_eq
 rw [byteOffset_eq]; omega
theorem getWord32_setWord32_ne (s : MachineState) {a a' : Word}
    (ha : a.toNat % 4 = 0) (ha' : a'.toNat % 4 = 0) (hne : a ≠ a') (v : BitVec 32) :
    (s.setWord32 a v).getWord32 a' = s.getWord32 a' := by
  simp only [MachineState.getWord32,MachineState.setWord32]
  by_cases hwa : alignToDword a' = alignToDword a
  · rw [hwa,MachineState.getMem_setMem_eq]
    apply extractWord32_replaceWord32_ne
    · rw [byteOffset_eq]; omega
    · rw [byteOffset_eq]; omega
    · intro hpos
      apply hne
      apply BitVec.eq_of_toNat_eq
      have hal : (alignToDword a').toNat=(alignToDword a).toNat:=congrArg BitVec.toNat hwa
      rw [alignToDword_toNat,alignToDword_toNat] at hal
      rw [byteOffset_eq,byteOffset_eq] at hpos
      omega
  · rw [MachineState.getMem_setMem_ne hwa]
theorem getByte_setByte_eq (s : MachineState) (a : Word) (b : BitVec 8) :
  (s.setByte a b).getByte a=b:=by
 simp only [MachineState.getByte,MachineState.setByte,MachineState.getMem_setMem_eq]
 apply extractByte_replaceByte_eq
 rw [byteOffset_eq]; omega
theorem getByte_setByte_ne (s : MachineState) {a a' : Word} (hne : a ≠ a') (b : BitVec 8) :
    (s.setByte a b).getByte a' = s.getByte a' := by
  simp only [MachineState.getByte,MachineState.setByte]
  by_cases hwa : alignToDword a' = alignToDword a
  · rw [hwa,MachineState.getMem_setMem_eq]
    apply extractByte_replaceByte_ne
    · rw [byteOffset_eq]; omega
    · rw [byteOffset_eq]; omega
    · intro hpos
      apply hne
      apply BitVec.eq_of_toNat_eq
      have hal : (alignToDword a').toNat=(alignToDword a).toNat:=congrArg BitVec.toNat hwa
      rw [alignToDword_toNat,alignToDword_toNat] at hal
      rw [byteOffset_eq,byteOffset_eq] at hpos
      omega
  · rw [MachineState.getMem_setMem_ne hwa]
theorem getWord32_setByte_disjoint (s : MachineState) {a b : Word}
    (ha : a.toNat % 4=0) (hdisj : b.toNat < a.toNat∨a.toNat + 4 ≤ b.toNat) (x : BitVec 8) :
    (s.setByte b x).getWord32 a=s.getWord32 a:=by
  simp only [MachineState.getWord32,MachineState.setByte]
  by_cases hwa : alignToDword a=alignToDword b
  · rw [hwa,MachineState.getMem_setMem_eq]
    apply extractWord32_replaceByte_disjoint
    · rw [byteOffset_eq]; omega
    · rw [byteOffset_eq]; omega
    · have hal : (alignToDword a).toNat=(alignToDword b).toNat:=congrArg BitVec.toNat hwa
      rw [alignToDword_toNat,alignToDword_toNat] at hal
      rw [byteOffset_eq,byteOffset_eq]
      omega
  · rw [MachineState.getMem_setMem_ne hwa]
theorem Steps.trans_eq {s t u : MachineState} {n₁ c₁ n₂ c₂ n c : Nat}
    (h1 : Steps verifyImage s n₁ c₁ t) (h2 : Steps verifyImage t n₂ c₂ u)
    (hn : n₁ + n₂ = n) (hc : c₁ + c₂ = c) :
    Steps verifyImage s n c u :=
  Steps.of_eq (h1.trans h2) hn hc
theorem word_toNat {n : Nat} (h : n < 2 ^ 64) : (word n).toNat=n:=by
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]
theorem word_add_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hab : a + b < 2 ^ 64) :
    word a + word b=word (a + b):=by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,word_toNat ha,word_toNat hb,word_toNat hab,Nat.mod_eq_of_lt hab]
theorem word_ne_of_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    word a ≠ word b:=by
  intro he
  have:=congrArg BitVec.toNat he
  rw [word_toNat ha,word_toNat hb] at this
  exact hne this
theorem truncate_signExtend_32 (w : BitVec 32) :
  BitVec.truncate 32 (BitVec.signExtend 64 w)=w:=by
 apply BitVec.eq_of_getLsbD_eq; intro i hi
 simp only [BitVec.truncate,BitVec.getLsbD_setWidth,BitVec.getLsbD_signExtend,
  hi,decide_true,Bool.true_and,show i < 64 by omega,↓reduceIte]
theorem getReg_setPC (s : MachineState) (pc : Word) (r : Reg) :
  (s.setPC pc).getReg r=s.getReg r:=rfl
theorem getReg_setMem (s : MachineState) (a v : Word) (r : Reg) :
  (s.setMem a v).getReg r=s.getReg r:=rfl
theorem getReg_setWord32 (s : MachineState) (a : Word) (v : BitVec 32) (r : Reg) :
  (s.setWord32 a v).getReg r=s.getReg r:=rfl
theorem getReg_setByte (s : MachineState) (a : Word) (b : BitVec 8) (r : Reg) :
  (s.setByte a b).getReg r=s.getReg r:=rfl
theorem getReg_setReg_self (s : MachineState) {r : Reg} (hr : r ≠ .x0) (v : Word) :
    (s.setReg r v).getReg r=v:=by
  unfold MachineState.setReg MachineState.getReg
  split
  · exact absurd rfl hr
  · simp
theorem getReg_setReg_ne (s : MachineState) {r r' : Reg} (hne : r ≠ r') (v : Word) :
    (s.setReg r v).getReg r' = s.getReg r' := by
  unfold MachineState.setReg MachineState.getReg
  split
  · rfl
  · split
    · rfl
    · simp [hne.symm]
theorem step_word {s t : MachineState} {pc : Word} {w : BitVec 32} {m : Micro} {c : Nat}
    (hpc : s.pc=pc)
    (hlo : 0x1000 ≤ pc.toNat) (hal : pc.toNat % 4=0)
    (hcode : verifyImage.code[(pc.toNat - 0x1000) / 4]? = some w)
    (hdec : (decodeInstruction w).bind (fun i =>
      (classify i).map (fun m' => (m', instructionCycles i))) = some (m, c))
    (hm : m.exec s=some t) :
    Steps verifyImage s 1 c t:=by
  cases hd : decodeInstruction w with
  | none=>rw [hd] at hdec; cases hdec
  | some i =>
    rw [hd] at hdec
    cases hc : classify i with
    | none=>simp [hc] at hdec
    | some m' =>
      simp only [Option.bind_some,hc,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hdec
      obtain ⟨rfl,rfl⟩:=hdec
      have hf : fetch verifyImage s=some i:=by
        unfold fetch
        rw [hpc,if_pos ⟨hlo,hal⟩,hcode]
        exact hd
      have hos : ordinaryStep s i=some t:=(classify_sound hc s).trans hm
      exact Steps.of_eq (Steps.step hf hos (Steps.refl t)) rfl (Nat.add_zero _)
theorem accessValid_word {a w : Nat} (ha : a + w ≤ MEMORY_BYTES) (hal : a % w=0) :
    accessValid (word a) w=true:=by
  have hlt : a < 2 ^ 64:=by unfold MEMORY_BYTES at ha; omega
  simp only [accessValid,rangeValid,word_toNat hlt,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨ha,hal⟩
end A156.LinkedDecode
namespace A156.LinkedDecode.Fetch
theorem _root_.Alternative2739.A156.LinkedDecode.getReg_setReg_ite (s : MachineState) (r r' : Reg) (v : Word) :
   (s.setReg r v).getReg r' = if r' = .x0 then 0 else if r' = r then v else s.getReg r' := by
 by_cases h0 : r' = .x0
 · subst h0; simp [MachineState.getReg]
 · by_cases he : r' = r
   · subst he; rw [if_neg h0,if_pos rfl,getReg_setReg_self s h0 v]
   · rw [if_neg h0,if_neg he,getReg_setReg_ne s (Ne.symm he) v]

def decodeSlice : List (BitVec 32):=[
 0xffc62283#32,0x00062303#32,0x0002d29b#32,0x02031313#32,0x005362b3#32,0x0058a023#32,0x00460613#32,0x00488893#32,
 0xff0610e3#32,0x00000613#32,0x00060663#32,0x00000013#32,0x00000013#32,0x0a810813#32,0x000038b7#32,0x9dc8889b#32,
 0x00fbd2b7#32,0x7282b283#32,0x39310337#32,0x00030313#32,0x8767be37#32,0xb60e0e13#32,0x020e1e13#32,0x00008eb7#32,
 0x900e8e93#32,0x00001f37#32,0x746f0f1b#32,0x0b000f93#32,0x00410413#32,0x313d04b7#32,0x88048493#32,0x02049493#32,
 0x02a00913#32,0x00000993#32,0x0068da13#32,0xffca7a13#32,0x01480a33#32,0x000a6a83#32,0x02099993#32,0x0159e9b3#32,
 0x0259bab3#32,0x01cada93#32,0x026a8b33#32,0x015a2023#32,0xffca0a13#32,0x416989b3#32,0xfd0a1ee3#32,0x02099a13#32,
 0x03ca3ab3#32,0x02eadb13#32,0x03db0bb3#32,0x417989bb#32,0x00261b93#32,0x03099c13#32,0x033c5c13#32,0x03ec0c33#32,
 0x011c5c13#32,0x03fc0cb3#32,0x419989bb#32,0x01740bb3#32,0x013b8023#32,0x018b80a3#32,0x002a9a93#32,0x033ad993#32,
 0x03e989b3#32,0x0119d993#32,0x03f989b3#32,0x413b09bb#32,0x013b8123#32,0x029a39b3#32,0x0349d993#32,0x013b81a3#32,
 0x00160613#32,0xf1288893#32,0xf5261ee3#32,0x0ac16803#32,0x0b016883#32,0x02089893#32,0x0108e833#32,0x0ab14883#32,
 0x03f80833#32,0x01180833#32,0x5d86b283#32,0x00100613#32,0x4502e263#32
]
theorem decodeSlice_length : decodeSlice.length=85:=rfl
class HasDecode (im : Image) : Prop where
  here : CodeAt im 0x3544#64 decodeSlice
variable {verifyImage : Image} [slice : HasDecode verifyImage]
include slice
theorem codeAt_sub (off len : Nat) (h : off + len ≤ 85) :
  CodeAt verifyImage (word (0x3544 + 4 * off)) ((decodeSlice.drop off).take len):=by
 have hlen : ((decodeSlice.drop off).take len).length=len:=by
  simp [decodeSlice_length]; omega
 have hpc : (word (0x3544 + 4 * off)).toNat=0x3544 + 4 * off:=word_toNat (by omega)
 refine ⟨by rw [hpc]; omega,by rw [hpc]; omega,by rw [hpc,hlen]; omega,?_⟩
 have hdiv : ((word (0x3544 + 4 * off)).toNat - 0x1000) / 4=2385 + off:=by rw [hpc]; omega
 rw [hdiv]
 have hpref : decodeSlice <+: verifyImage.code.drop 2385:=slice.here.2.2.2
 obtain ⟨rest,hrest⟩:=hpref
 have hdrop : verifyImage.code.drop (2385 + off)=decodeSlice.drop off ++ rest:=by
  rw [← List.drop_drop,← hrest,List.drop_append_of_le_length (by rw [decodeSlice_length]; omega)]
 rw [hdrop]
 have htake : (decodeSlice.drop off).take len <+: decodeSlice.drop off:=List.take_prefix _ _
 exact htake.trans (List.prefix_append _ _)
theorem verifyImage_code_at (off : Nat) (hoff : off < 85) :
  verifyImage.code[2385 + off]? = decodeSlice[off]? := by
 have hpref : decodeSlice <+: verifyImage.code.drop 2385:=slice.here.2.2.2
 obtain ⟨rest,hrest⟩:=hpref
 have h1 : verifyImage.code[2385 + off]? = (verifyImage.code.drop 2385)[off]? := by
  rw [List.getElem?_drop]
 rw [h1,← hrest,List.getElem?_append_left (by rw [decodeSlice_length]; omega)]
theorem step_decode {s t : MachineState} {off : Nat} {w : BitVec 32} {m : Micro} {c : Nat}
    (hoff : off < 85)
    (hpc : s.pc=word (0x3544 + 4 * off))
    (hw : decodeSlice[off]? = some w)
    (hdec : (decodeInstruction w).bind (fun i =>
      (classify i).map (fun m' => (m', instructionCycles i))) = some (m, c))
    (hm : m.exec s=some t) :
    Steps verifyImage s 1 c t:=by
  have hpc_nat : (word (0x3544 + 4 * off)).toNat=0x3544 + 4 * off:=word_toNat (by omega)
  apply step_word hpc (by rw [hpc_nat]; omega) (by rw [hpc_nat]; omega) _ hdec hm
  have hidx : ((word (0x3544 + 4 * off)).toNat - 0x1000) / 4=2385 + off:=by rw [hpc_nat]; omega
  rw [hidx,verifyImage_code_at (verifyImage:=verifyImage) off hoff,hw]
def slice_stage2_setup : List (BitVec 32):=(decodeSlice.drop 13).take 20
theorem codeAt_stage2_setup : CodeAt verifyImage 0x3578#64 slice_stage2_setup:=codeAt_sub 13 20 (by decide)
shrincs_block blk_stage2_setup:=symRun {} slice_stage2_setup 0x3578#64 20
end A156.LinkedDecode.Fetch
namespace A156.LinkedDecode.Stage1
structure Post1 (s0 : MachineState) (sig : Bytes 2739) (s : MachineState) : Prop where
 pc : s.pc=0x3578#64
 sp : s.getReg .x2=word 0xfbc0b0
 ra : s.getReg .x1=word 0x1064
 t2 : s.getReg .x7=word 0xfbcc4f
 s0r : s.getReg .x8=word 0xfbc450
 a0 : s.getReg .x10=word 80
 a1 : s.getReg .x11=word 0xfbc450
 a2 : s.getReg .x12=word 0
 a3 : s.getReg .x13=word 0xfbd0c0
 a4 : s.getReg .x14=word 2600
 a5 : s.getReg .x15=word 2127
 out : Outside 0xfbc158 0xfbc200 s0 s
 vals : ∀ i < 41,(s.getWord32 (word (0xfbc15c + 4 * i))).toNat =
          (initLimbs (srcWord (A156.Codec.emit sig))).getD i 0
end A156.LinkedDecode.Stage1
namespace A156.LinkedDecode
def DecodeConsts (s : MachineState) : Prop :=
 s.getMem (word 0xfbd728)=0x479e80b9c31de1d3#64 ∧ s.getMem (word 0xfbd698)=344275011331891199#64
end A156.LinkedDecode
end Alternative2739

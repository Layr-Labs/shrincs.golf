-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.ControlSuccs
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.DirectMeter
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.EntryScan
import ShrincsGolfCandidate.Upstream.Rv64Machine
import ShrincsGolfCandidate.CamusA156.Scheme.Decode.RvChecked
import ShrincsGolfCandidate.CamusA156.Scheme.Security.CodecMachine
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 4000000
set_option maxRecDepth 36000
section
namespace A156.Clock.Local.Unrank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio ShrincsGolfCandidate.M167_2832.Machine.Rv
theorem seed_only (b : Bool) (pc : Word) (eq : mark b pc = .seed) : pc=word (seed b):=by
 have ex : pc.toNat=seed b:=by
  by_contra hn
  simp [mark,tag,ite_eq_iff,hn] at eq
 rw [← ex]
 simp [word]
def slab (b : Bool) : Slice (plan b) where
 outside := .outside
 enter := .enter
 need q l s:=q = .seed→ s.getReg (if b then .x17 else .x18)=word (roots b l) ∧
   s.getReg (widthReg b)=word (width l)
 at_entry pc:=by simp [plan,mark,tag,ite_eq_iff]
 at_branch:=by cases b <;> decide +kernel
 reads s l h:=by
   intro e
   have ptr:=seed_only b s.pc e
   cases b
   · exact h.first ptr
   exact h.second ptr
def target (deep : Bool):=if deep then Tag.inner else Tag.outer
def location (side deep : Bool):=seed side + (if deep then 0x5c else 0x80)
def unit (deep : Bool) (l : Nat):=if deep then width l - 1 else 1
def base (deep : Bool) (l n : Nat):=n * unit deep l
def fee (side deep : Bool) (l : Nat):=base deep l (roots side l)
def left (deep : Bool) (l n j : Nat):=base deep l n + if deep then width l - 1 - j else 1
def finalCost (deep : Bool) (l n : Nat):=base deep l n + hit (target deep) .outer
def contract (b d : Bool):=(slab b).policy (target d) (fee b d)
theorem widths (l) : 43 ≤ width l∧width l ≤ 56:=by
 unfold width
 split_ifs <;> decide
theorem lengths (b l) : ∃ m,m < 11∧roots b l=m+1:=by
 have h : roots b l=10∨roots b l=11:=by
   simp only [roots,right,digits]
   split_ifs <;> decide
 rcases h with h|h
 · exact ⟨9,by decide,h⟩
 exact ⟨10,by decide,h⟩
theorem arith : ∀ i : Fin 57,
  (word i.val).toNat=i.val∧word i.val + 1=word (i.val+1) ∧
  BinOp.eval (.w .add) (word (i.val+1)) (-1)=word i.val ∧
  CmpOp.ne.eval (word i.val) 0=decide (i.val ≠ 0):=by decide +kernel
theorem cmp {l j : Nat} (hj : j < width l) :
    CmpOp.geu.eval (word (j+1)) (word (width l))=decide (width l ≤ j+1):=by
  have hu:=(widths l).2
  have a : (word (j+1)).toNat=j+1:=(arith ⟨j+1,by omega⟩).1
  have b : (word (width l)).toNat=width l:=(arith ⟨width l,by omega⟩).1
  simp [CmpOp.eval,BitVec.ult,a,b]
  by_cases he : j+1 < width l
  · simp [he,not_le.mpr he]
  simp [he,not_lt.mp he]
theorem launch (d l n) : left d l n 0=base d l (n+1):=by
 cases d <;> simp [left,base,unit,Nat.succ_mul]
theorem slack (d l n j) : finalCost d l n ≤ left d l n j:=by
 cases d <;> simp [left,finalCost,hit,target]
theorem tight (d : Bool) {l j : Nat} (n : Nat) (hj : j+1 < width l) :
    hit (target d) .inner + left d l n (j+1)=left d l n j:=by
  cases d <;> simp [left,hit,target]; omega
def Row (b : Bool) (l : Nat) (s : MachineState) (n : Nat) :=
 s.getReg (remReg b)=word n∧s.getReg (widthReg b)=word (width l)
def Digit (b : Bool) (s : MachineState) (j : Nat):=s.getReg (digitReg b)=word j
def inv (b d : Bool) (q : Tag) (l : Nat) (s : MachineState) (k : Nat) : Prop :=
 match q with
 | .outside | .enter=>k=0
 | .front | .seed=>k=fee b d l
 | .dec => ∃ n,n < 11∧Row b l s (n+1)∧k=base d l (n+1)
 | .start | .zeroD => ∃ n,n < 11∧Row b l s n∧k=base d l (n+1)
 | .walk | .inc => ∃ n j,n < 11∧j < width l∧Row b l s n∧Digit b s j∧k=left d l n j
 | .probe | .cmp => ∃ n j,n < 11∧j < width l∧Row b l s n∧Digit b s (j+1)∧k=left d l n j
 | .pass | .inner => ∃ n j,n < 11∧j+1 < width l∧Row b l s n∧Digit b s (j+1)∧k=left d l n j
 | .tail | .outer => ∃ n,n < 11∧Row b l s n∧k=finalCost d l n
variable {b d : Bool} {s t : MachineState} {l n k j : Nat} {q : Tag}
theorem paid (h : inv b d q l s k) (_ : (contract b d).require q l s) :
   (contract b d).debit q l ≤ k + (contract b d).refill q l:=by
 apply Nat.le_add_right_of_le
 change hit (target d) q ≤ k
 by_cases deep : q = .inner
 · subst q
   obtain ⟨m,i,_,hi,_,_,rfl⟩:=h
   rw [← tight d m hi]
   exact Nat.le_add_right _ _
 by_cases last : q = .outer
 · subst q
   obtain ⟨m,_,_,rfl⟩:=h
   exact Nat.le_add_left _ _
 cases d <;> simp [target,hit,deep,last]
theorem Row.retain (x : Row b l s n) (ra : t.getReg (remReg b)=s.getReg (remReg b))
  (rb : t.getReg (widthReg b)=s.getReg (widthReg b)) : Row b l t n :=
 ⟨ra.trans x.1,rb.trans x.2⟩
theorem rw_ne (b : Bool) : remReg b ≠ widthReg b:=by cases b <;> decide
theorem dr_ne (b : Bool) : digitReg b ≠ remReg b:=by cases b <;> decide
theorem dw_ne (b : Bool) : digitReg b ≠ widthReg b:=by cases b <;> decide
@[simp] theorem skip_outside (d : Bool) : hit (target d) .outside=0:=by cases d <;> decide
@[simp] theorem skip_enter (d : Bool) : hit (target d) .enter=0:=by cases d <;> decide
@[simp] theorem skip_front (d : Bool) : hit (target d) .front=0:=by cases d <;> decide
@[simp] theorem skip_seed (d : Bool) : hit (target d) .seed=0:=by cases d <;> decide
@[simp] theorem skip_dec (d : Bool) : hit (target d) .dec=0:=by cases d <;> decide
@[simp] theorem skip_start (d : Bool) : hit (target d) .start=0:=by cases d <;> decide
@[simp] theorem skip_zeroD (d : Bool) : hit (target d) .zeroD=0:=by cases d <;> decide
@[simp] theorem skip_walk (d : Bool) : hit (target d) .walk=0:=by cases d <;> decide
@[simp] theorem skip_inc (d : Bool) : hit (target d) .inc=0:=by cases d <;> decide
@[simp] theorem skip_probe (d : Bool) : hit (target d) .probe=0:=by cases d <;> decide
@[simp] theorem skip_cmp (d : Bool) : hit (target d) .cmp=0:=by cases d <;> decide
@[simp] theorem skip_pass (d : Bool) : hit (target d) .pass=0:=by cases d <;> decide
@[simp] theorem skip_tail (d : Bool) : hit (target d) .tail=0:=by cases d <;> decide
end A156.Clock.Local.Unrank
end
section
namespace A156.LinkedDecode
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon A156.DirectMeter
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Local A156.Clock.Local.Data
open A156.Clock.Local.Entry A156.CodecMachine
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
theorem data_at_before_read (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey)
  (sig : Bytes 2736) (k : Nat) (hk : 8 * k < 272768) :
  (before_read key sign m pk sig).getMem (word (0xfbd680 + 8 * k)) =
   bytesToWordLE ((verifyImage.data.drop (8 * k)).take 8):=by
 let s:=start key sign m pk sig
 have hpc : s.pc=4096:=entry_pc (submitted (impl key sign verifyImage)) (m,pk,sig)
 have hsp : s.getReg .x2=word 0xfbd680:=stack key sign m pk sig
 have hp:=prologue s hpc hsp
 have hcall:=call_regs s hsp
 have hd:=decoder (call s) hcall.pc hcall.sp
 have hge : 0xfbd680 ≤ (word (0xfbd680 + 8 * k)).toNat:=by
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; omega
 have h1 : (before_read key sign m pk sig).getMem (word (0xfbd680 + 8 * k)) =
   (call s).getMem (word (0xfbd680 + 8 * k)) :=
  hd.2 _ (Or.inr (by omega))
 have h2 : (call s).getMem (word (0xfbd680 + 8 * k))=s.getMem (word (0xfbd680 + 8 * k)) :=
  hp.2 _ (Or.inr hge)
 rw [h1,h2]
 exact at_start key sign m pk sig k hk
theorem sigPad_at_before_read (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey)
  (sig : Bytes 2736) :
  (before_read key sign m pk sig).getMem (word 2816) = 0#64 := by
 let s:=start key sign m pk sig
 have hpc : s.pc=4096:=entry_pc (submitted (impl key sign verifyImage)) (m,pk,sig)
 have hsp : s.getReg .x2=word 0xfbd680:=stack key sign m pk sig
 have hp:=prologue s hpc hsp
 have hcall:=call_regs s hsp
 have hd:=decoder (call s) hcall.pc hcall.sp
 have h1 : (before_read key sign m pk sig).getMem (word 2816) = (call s).getMem (word 2816) :=
  hd.2 _ (Or.inl (by decide))
 have h2 : (call s).getMem (word 2816) = s.getMem (word 2816) :=
  hp.2 _ (Or.inl (by decide))
 rw [h1,h2]
 exact sig_pad key sign m pk sig
structure SavedCallee (s : MachineState) (s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v : Word) : Prop where
 s0 : s.getMem (word 0xfbc248)=s0v
 s1 : s.getMem (word 0xfbc240)=s1v
 s2 : s.getMem (word 0xfbc238)=s2v
 s3 : s.getMem (word 0xfbc230)=s3v
 s4 : s.getMem (word 0xfbc228)=s4v
 s5 : s.getMem (word 0xfbc220)=s5v
 s6 : s.getMem (word 0xfbc218)=s6v
 s7 : s.getMem (word 0xfbc210)=s7v
 s8 : s.getMem (word 0xfbc208)=s8v
 s9 : s.getMem (word 0xfbc200)=s9v
theorem SavedCallee.keep {s t : MachineState} {s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v : Word}
    (h : SavedCallee s s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v)
    {lo hi : Nat} (out : Outside lo hi s t) (hdisj : hi ≤ 0xfbc200∨0xfbc250 ≤ lo) :
    SavedCallee t s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v:=by
  have hk : ∀ a : Nat,0xfbc200 ≤ a→ a < 0xfbc250→ t.getMem (word a)=s.getMem (word a):=by
    intro a ha1 ha2
    apply out
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  exact ⟨(hk 0xfbc248 (by omega) (by omega)).trans h.s0,
         (hk 0xfbc240 (by omega) (by omega)).trans h.s1,
         (hk 0xfbc238 (by omega) (by omega)).trans h.s2,
         (hk 0xfbc230 (by omega) (by omega)).trans h.s3,
         (hk 0xfbc228 (by omega) (by omega)).trans h.s4,
         (hk 0xfbc220 (by omega) (by omega)).trans h.s5,
         (hk 0xfbc218 (by omega) (by omega)).trans h.s6,
         (hk 0xfbc210 (by omega) (by omega)).trans h.s7,
         (hk 0xfbc208 (by omega) (by omega)).trans h.s8,
         (hk 0xfbc200 (by omega) (by omega)).trans h.s9⟩
private theorem memEval_to_read_eq (c : MachineState) (hsp : c.getReg .x2=word 0xfbc250) :
  (prep c).getMem (word 0xfbc248)=c.getReg .x8 ∧
  (prep c).getMem (word 0xfbc240)=c.getReg .x9 ∧
  (prep c).getMem (word 0xfbc238)=c.getReg .x18 ∧
  (prep c).getMem (word 0xfbc230)=c.getReg .x19 ∧
  (prep c).getMem (word 0xfbc228)=c.getReg .x20 ∧
  (prep c).getMem (word 0xfbc220)=c.getReg .x21 ∧
  (prep c).getMem (word 0xfbc218)=c.getReg .x22 ∧
  (prep c).getMem (word 0xfbc210)=c.getReg .x23 ∧
  (prep c).getMem (word 0xfbc208)=c.getReg .x24 ∧
  (prep c).getMem (word 0xfbc200)=c.getReg .x25:=by
 have step (a : Word) : (prep c).getMem a =
  if a=word 0xfbc200 then c.getReg .x25
  else if a=word 0xfbc208 then c.getReg .x24
  else if a=word 0xfbc210 then c.getReg .x23
  else if a=word 0xfbc218 then c.getReg .x22
  else if a=word 0xfbc220 then c.getReg .x21
  else if a=word 0xfbc228 then c.getReg .x20
  else if a=word 0xfbc230 then c.getReg .x19
  else if a=word 0xfbc238 then c.getReg .x18
  else if a=word 0xfbc240 then c.getReg .x9
  else if a=word 0xfbc248 then c.getReg .x8
  else c.getMem a:=by
  change memEval c to_read.res.st.mem a=_
  simp only [to_read.res,memEval,Addr.eval,E.eval,hsp,word]
  rfl
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals (rw [step]; simp only [word]; rfl)
private theorem savedCallee_prep (c : MachineState) (hsp : c.getReg .x2=word 0xfbc250)
   (hs0 : c.getReg .x8=word 0xfbc450) :
   SavedCallee (prep c)
     (word 0xfbc450) (c.getReg .x9) (c.getReg .x18) (c.getReg .x19) (c.getReg .x20)
     (c.getReg .x21) (c.getReg .x22) (c.getReg .x23) (c.getReg .x24) (c.getReg .x25):=by
 have hm:=memEval_to_read_eq c hsp
 exact ⟨hm.1.trans hs0,hm.2.1,hm.2.2.1,hm.2.2.2.1,hm.2.2.2.2.1,
        hm.2.2.2.2.2.1,hm.2.2.2.2.2.2.1,hm.2.2.2.2.2.2.2.1,
        hm.2.2.2.2.2.2.2.2.1,hm.2.2.2.2.2.2.2.2.2⟩
theorem savedCallee_at_before_read (key sign : Image) (m : ShrincsGolf.Message)
  (pk : PublicKey) (sig : Bytes 2736) :
  let c:=call (start key sign m pk sig)
  SavedCallee (before_read key sign m pk sig)
   (word 0xfbc450) (c.getReg .x9) (c.getReg .x18) (c.getReg .x19) (c.getReg .x20)
   (c.getReg .x21) (c.getReg .x22) (c.getReg .x23) (c.getReg .x24) (c.getReg .x25):=by
 have hc:=call_regs (start key sign m pk sig) (stack key sign m pk sig)
 exact savedCallee_prep _ hc.sp hc.s0
abbrev MemWire := Alternative2739.A156.LinkedDecode.MemWire
theorem Steps.trans_eq {s t u : MachineState} {n₁ c₁ n₂ c₂ n c : Nat}
    (h1 : Steps verifyImage s n₁ c₁ t) (h2 : Steps verifyImage t n₂ c₂ u)
    (hn : n₁ + n₂ = n) (hc : c₁ + c₂ = c) :
    Steps verifyImage s n c u :=
  Steps.of_eq (h1.trans h2) hn hc
theorem stored_sig_word (s : MachineState) (sig : Bytes 2736) (h : Stored s 80 sig)
  (i : Nat) (hi : i < 684) :
  accessValid (word (80 + 4 * i)) 4=true ∧
  (s.getWord32 (word (80 + 4 * i))).toNat=srcWord (Codec.emit sig) i:=by
 have hl:=h.limb (by decide) (by decide) i (by omega)
 have hlen : (Codec.emit sig).length=2736:=Codec.octets_length _ _
 have he:=Codec.load_value (Codec.emit sig) hlen
 rw [Codec.load_emit] at he
 refine ⟨hl.1,?_⟩
 rw [hl.2,he,srcWord_eq_limb (Codec.emit sig) i]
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
end

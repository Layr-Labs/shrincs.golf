-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkEntry
import ShrincsGolfCandidate.CamusA156.Scheme.Security.UsableFlow
import ShrincsGolfCandidate.CamusA156.Scheme.Security.HardPath
import ShrincsGolfCandidate.CamusA156.Scheme.Security.EarlyFalling
import ShrincsGolfCandidate.CamusA156.Scheme.Security.PolySigner
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.DirectMeter
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.EntrySlice
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.LocalUnrank
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 2100000
set_option maxRecDepth 36000
section
namespace A156.VerifyWalk.Terminal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
def here (d : Draw):=ringSite d 38
def pos (d : Draw):=positionWord d.pos
def opening (v : Codec.CodecValue):=chainNode v ⟨44,by decide⟩
def askA (d : Draw) (i : Nat) (x : Node):=termChainQ (pos d) (here d) 1 i x
def marker (d : Draw):=word (here d * 2^16)
def digit2 (s : MachineState):=(s.getByte (word 0xfcc395)).zeroExtend 64
def mapped (s : MachineState):=(s.getWord32 (word 0xfcc320)).zeroExtend 64
def Writing (s t : MachineState) :=
 ∀ a : Word,a ≠ word 0xfcc2f0→ (a.toNat < 0xfcd350∨0xfcd438 ≤ a.toNat)→
  t.getMem a=s.getMem a
structure Triple (s : MachineState) (x : Node) : Prop where
 lo : s.getReg .x17 = x.extractLsb' 0 64
 mid : s.getReg .x6 = x.extractLsb' 64 64
 hi : s.getReg .x8=highNode x
structure Source (s : MachineState) (d : Draw) (x : Node) : Prop where
 pc : s.pc=0x1bd4
 fix : Fixed s
 fst : s.getReg .x10=word (termDigit1 d)
 snd : s.getReg .x15=word (termDigit2 d)
 low : s.getReg .x14=0x1ffffffffffffff#64
 stride : s.getReg .x23=8589934592#64
 mask : s.getReg .x28=4294967295#64
 digit : digit2 s=word (termDigit2 d)
 magic : s.getMem (word 0xfcd6c0)=A156.KG.Chain.magic
 matchWord : s.getMem (word 0xfcc3e8)=word (offsetU d.pos)
 field : s.getMem (word 0xfcc340)=word (pos d)
 owner : mapped s=word d.owner.val
 finalSite : (s.getHalfword (siteAddr 38)).toNat=here d
 lo : s.getMem (word 0xfcc880) = x.extractLsb' 0 64
 mid : s.getMem (word 0xfcc888) = x.extractLsb' 64 64
 hi : s.getMem (word 0xfcc890)=highNode x
structure Stable (s : MachineState) (d : Draw) : Prop where
 fix : Fixed s
 five : s.getReg .x7=5#64
 four : s.getReg .x9=4#64
 low : s.getReg .x14=0x1ffffffffffffff#64
 site : s.getReg .x16=marker d
 matchWord : s.getReg .x20=word (offsetU d.pos)
 stride : s.getReg .x23=8589934592#64
 mask : s.getReg .x28=4294967295#64
 owner : s.getReg .x30=word d.owner.val
 digit : digit2 s=word (termDigit2 d)
 magic : s.getMem (word 0xfcd6c0)=A156.KG.Chain.magic
 spill : s.getMem (word 0xfcc2f0)=word (pos d)
 tree : s.getMem (word 0xfcd400)=word (pos d)
 tail4 : s.getMem (word 0xfcd418)=0
 tail5 : s.getMem (word 0xfcd420)=0
 tail6 : s.getMem (word 0xfcd428)=0
 tail7 : s.getMem (word 0xfcd430)=0
structure Live (s : MachineState) (d : Draw) (i : Nat) (x : Node) : Prop where
 pc : s.pc=0x1c48
 common : Stable s d
 cells : Triple s x
 mode : s.getReg .x5=0#64
 next : s.getReg .x15=word (i+1)
 hdr : s.getReg .x18=word (head0 (here d) 1 i)
 radix : s.getReg .x19=152#64
 magic : s.getReg .x29=A156.KG.Chain.magic
structure Done (s : MachineState) (d : Draw) (x : Node) : Prop where
 pc : s.pc=0x1cc0
 common : Stable s d
 cells : Triple s x
 next : s.getReg .x15=word (termDigit2 d)
variable {s t u : MachineState} {d : Draw} {x : Node}
theorem Writing.trans (p : Writing s t) (q : Writing t u) : Writing s u :=
 fun a h b=>(q a h b).trans (p a h b)
theorem staged_writes (s : MachineState) : Writing s (staged s) :=
 fun a h b=>stage_mem s a h (by omega)
theorem staged_stable (a : Source s d x) : Stable (staged s) d:=by
 refine ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,a.low,?_,a.matchWord,a.stride,a.mask,a.owner,?_,?_ ,
     a.field,a.field,rfl,rfl,rfl,rfl⟩
 · change liftedSite (s.getHalfword (siteAddr 38))=_
   rw [site_ok _ (by rw [a.finalSite];exact ringSite_lt _ _),a.finalSite]
   rfl
 · unfold digit2 MachineState.getByte
   rw [stage_mem _ _ (by decide) (by decide)]
   exact a.digit
 · rw [stage_mem _ _ (by decide) (by decide)]
   exact a.magic
theorem staged_cells (a : Source s d x) : Triple (staged s) x:=⟨a.lo,a.mid,a.hi⟩
end A156.VerifyWalk.Terminal
end
section
namespace A156.VerifyWalk.Terminal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
def ptrInit:=fixedReg digestInit .x13 0xfcd360
structure Pointers (s : MachineState) : Prop where
 sp : s.getReg .x2=word 0xfcc250
 ptr : s.getReg .x13=word 0xfcd360
variable {s : MachineState}
theorem ptr_initial (f : Pointers s) {pc : Word} (hp : s.pc=pc) :
    ptrInit.toState s pc=s:=by
  unfold ptrInit fixedReg
  rw [← SymState.toState_setReg,stack_init hp f.sp]
  simp only [E.eval]
  rw [retain_reg _ _ _ (by decide) f.ptr]
theorem ptr_steps {stop pc : Word} {n : Nat} {r : Result}
    (path : pathRun {} verifyImage stop n pc ptrInit=some r)
    (hp : s.pc=pc) (f : Pointers s) (valid : r.obligs s) :
    Steps verifyImage s r.steps r.cycles (r.toState s):=by
  have proof:=(pathRun_sound {} verifyImage stop s _ _ _ _ path
    ((Oblig.all_iff _ _).mp valid)).1
  rwa [ptr_initial f hp] at proof
shrincs_block startB:=pathRun {} verifyImage 0x1ce8 11 0x1cc0 termInit
shrincs_block readyB:=pathRun {} verifyImage 0x1d14 11 0x1cec ptrInit
shrincs_block issueB:=pathRun {} verifyImage 0 14 0x1d14 ptrInit
shrincs_block recvB:=pathRun {} verifyImage 0x1d88 16 0x1d4c ptrInit
def stagedB (s : MachineState):=startB.res.toState s
def activeB (s : MachineState):=readyB.res.toState s
def issuedB (s : MachineState):=issueB.res.toState s
def receivedB (s : MachineState):=recvB.res.toState s
theorem startB_steps (pc : s.pc=0x1cc0) (f : Fixed s) :
  Steps verifyImage s 10 10 (stagedB s) :=
 fixed_steps startB pc f (by change Oblig.all s []; trivial)
theorem readyB_steps (pc : s.pc=0x1cec) (f : Pointers s) :
  Steps verifyImage s 10 10 (activeB s) :=
 ptr_steps readyB pc f (by change Oblig.all s []; trivial)
theorem issueB_steps (pc : s.pc=0x1d14) (f : Pointers s) :
   Steps verifyImage s 13 13 (issuedB s)∧fetch verifyImage (issuedB s)=some (.base .ECALL):=by
 have proof:=pathRun_sound {} verifyImage 0 s _ _ _ _ issueB
   (by change ∀ o ∈ ([] : List Oblig),o.holds s; simp)
 rw [ptr_initial f pc] at proof
 exact ⟨proof.1,proof.2.2 rfl⟩
theorem recvB_steps (pc : s.pc=0x1d4c) (f : Pointers s) :
  Steps verifyImage s 15 21 (receivedB s) :=
 ptr_steps recvB pc f (by change Oblig.all s []; trivial)
theorem stageB_mem (s : MachineState) : Entry.Outside 0xfcd400 0xfcd438 s (stagedB s):=by
 apply Entry.framed startB.res
 simp only [startB.res,List.forall_mem_cons,nil_addr,Addr.eval]
 decide +kernel
theorem issueB_mem (s : MachineState) : Entry.Outside 0xfcd3f8 0xfcd418 s (issuedB s):=by
 apply Entry.framed issueB.res
 simp only [issueB.res,List.forall_mem_cons,nil_addr,Addr.eval]
 decide +kernel
theorem entryB_test (pc : s.pc=0x1ce8) (four : s.getReg .x9=4#64)
  (k : Nat) (hk : k ≤ 5) (ctr : s.getReg .x5=word (5-k)) :
  Steps verifyImage s 1 1 (s.setPC (if k=0 then 0x1d8c else 0x1cec)):=by
 have a : fetch verifyImage s=some (.base (.BLTU .x9 .x5 164)):=by
  unfold fetch; rw [pc]; rfl
 refine Steps.step a ?_ (Steps.refl _)
 rw [classify_sound (m:= .branch .ltu .x9 .x5 164) rfl]
 have test : BitVec.ult 4#64 (word (5-k))=true ↔ k=0:=by
  change decide (4 < (word (5-k)).toNat)=true ↔ _
  rw [word_num (by omega),decide_eq_true_eq]
  omega
 simp only [Micro.exec,CmpOp.eval,four,ctr,pc,test]
 rfl
theorem repeatB_test (pc : s.pc=0x1d88) (five : s.getReg .x9=5#64)
   (k : Nat) (hk : k ≤ 5) (ctr : s.getReg .x5=word k) :
   Steps verifyImage s 1 1 (s.setPC (if k=5 then 0x1d8c else 0x1d14)):=by
 have a : fetch verifyImage s=some (.base (.BNE .x5 .x9 8076)):=by
   unfold fetch; rw [pc]; rfl
 refine Steps.step a ?_ (Steps.refl _)
 rw [classify_sound (m:= .branch .ne .x5 .x9 0xffffffffffffff8c#64) rfl]
 have test : (word k ≠ 5#64) ↔ ¬k=5:=by
   apply not_congr
   constructor
   · intro h
     have eq:=congrArg BitVec.toNat h
     rwa [word_num (by omega),show (5#64).toNat=5 by decide] at eq
   · intro h; rw [h];rfl
 simp only [Micro.exec,CmpOp.eval,pc,ctr,five,bne_iff_ne,test]
 by_cases h : k=5 <;> simp only [h,not_true_eq_false,not_false_eq_true,↓reduceIte] <;> rfl
end A156.VerifyWalk.Terminal
end
section
namespace A156.VerifyWalk.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.Trace
def Safe (s t : MachineState) :=
 ∀ a : Word,(a.toNat < 0xfcd350∨0xfcd438 ≤ a.toNat)→ t.getMem a=s.getMem a
variable {s t u : MachineState}
theorem Safe.trans (h : Safe s t) (k : Safe t u) : Safe s u :=
 fun a out=>(k a out).trans (h a out)
theorem Safe.refl (s : MachineState) : Safe s s:=fun _ _=>rfl
def header (kind layer idx step : Nat) :=
 kind * 2^8 + layer * 2^12 + idx * 2^16 + step * 2^33
theorem header_next (k l idx n : Nat) :
  word (header k l idx n) + 8589934592#64=word (header k l idx (n+1)):=by
 rw [show 8589934592#64=word (2^33) by decide,word_add]
 unfold header
 rw [Nat.succ_mul n (2^33),Nat.add_assoc]
theorem header_mask (k l idx n : Nat) (x : Node) (hk : k < 16) (hl : l < 16)
   (hi : idx < 4096) (hn : n < 128) :
   word (header k l idx n) ||| (highNode x <<< (40:Nat)) =
     word (hdr 0 k l idx 0 n (A156.Flow.hi [x])):=by
 have h0 : header k l idx n < 2^40:=by unfold header;omega
 have hx:=x.isLt
 apply asWord
 rw [BitVec.toNat_or,word_num (lt_trans h0 (by decide)),BitVec.toNat_shiftLeft,
   Nat.shiftLeft_eq,highNode,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,
   Nat.mod_eq_of_lt (by omega : x.toNat/2^128 < 2^64),
   Nat.mod_eq_of_lt (by omega : x.toNat/2^128*2^40 < 2^64),glue 40 h0]
 simp only [A156.Flow.hi,hdr,header,Nat.mul_zero,Nat.add_zero]
 omega
theorem header_start (site j : Nat) (hs : site < 4096) (hj : j < 128) :
  baseReg (word j) (word (site*2^16)) 1536#64=word (header 6 0 site j):=by
 apply asWord
 rw [baseReg,BitVec.toNat_add,BitVec.toNat_or,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
  word_num (by omega),word_num (by omega),show (1536#64).toNat=1536 from rfl,
  Nat.mod_eq_of_lt (by omega : j*2^33 < 2^64),Nat.or_comm,glue 33 (by omega)]
 unfold header
 omega
theorem msw_ok (i : Nat) (hi : i < 128) :
   word i &&& 4294967295#64=word i:=by
 apply asWord
 rw [BitVec.toNat_and,word_num (by omega),show (4294967295#64).toNat = 2^32 - 1 by decide,
   Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]
theorem count_sub (k i : Nat) (hk : k < 128) (hi : i ≤ k) :
  word k - word i=word (k-i):=by
 apply asWord
 rw [BitVec.toNat_sub,word_num (by omega),word_num (by omega)]
 omega
theorem countdown (k i : Nat) (hk : k < 128) (hi : i < k) :
   word (k-i) + 0xffffffffffffffff#64=word (k-(i+1)):=by
 apply asWord
 rw [BitVec.toNat_add,word_num (by omega),
   show (0xffffffffffffffff#64).toNat=2^64-1 from rfl]
 omega
theorem ne_word (x y : Nat) (hx : x < 128) (hy : y < 128) : word x ≠ word y ↔ x ≠ y:=by
 apply not_congr
 constructor
 · intro h;have h' := congrArg BitVec.toNat h
   rwa [word_num (by omega),word_num (by omega)] at h'
 · intro h;rw [h]
end A156.VerifyWalk.Ring
end
section
namespace A156.VerifyWalk.HTCaller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.VerifyWalk.Ring (Safe)
open A156.Trace
variable {s : MachineState}
shrincs_block bumpCode:=pathRun {} verifyImage 0x3364 6 0x3350 ptrInit
def bump (s : MachineState):=bumpCode.res.toState s
theorem bump_steps (pc : s.pc=0x3350) (f : Pointers s) :
  Steps verifyImage s 5 5 (bump s) :=
 ptr_steps bumpCode pc f (by change Oblig.all s [];trivial)
shrincs_block slotsCode:=pathRun {} verifyImage 0x3370 3 0x3368 ptrInit
def slots (s : MachineState):=slotsCode.res.toState s
theorem slots_steps (pc : s.pc=0x3368) (f : Pointers s) :
  Steps verifyImage s 2 2 (slots s) :=
 ptr_steps slotsCode pc f (by change Oblig.all s [];trivial)
shrincs_block bitsCode:=pathRun {} verifyImage 0x3380 3 0x3378 ptrInit
def bits (s : MachineState):=bitsCode.res.toState s
theorem bits_steps (pc : s.pc=0x3378) (f : Pointers s) :
  Steps verifyImage s 2 2 (bits s) :=
 ptr_steps bitsCode pc f (by change Oblig.all s [];trivial)
shrincs_block sendRootCode:=pathRun {} verifyImage 0 18 0x3388 ptrInit
def sendRoot (s : MachineState):=sendRootCode.res.toState s
theorem sendRoot_steps (pc : s.pc=0x3388) (f : Pointers s) :
   Steps verifyImage s 17 17 (sendRoot s)∧fetch verifyImage (sendRoot s)=some (.base .ECALL):=by
 have a:=pathRun_sound {} verifyImage 0 s _ _ _ _ sendRootCode
   (by change ∀ o ∈ ([] : List Oblig),o.holds s; simp)
 rw [ptr_initial f pc] at a
 exact ⟨a.1,a.2.2 rfl⟩
end A156.VerifyWalk.HTCaller
end
section
namespace A156.VerifyWalk.HTCaller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.VerifyWalk.Ring (Safe)
open A156.Trace
variable {s : MachineState}
shrincs_block readLoCode:=pathRun {} verifyImage 0x3430 25 0x33d0 digestInit
def readLo (s : MachineState):=readLoCode.res.toState s
theorem readLo_steps (pc : s.pc=0x33d0) (sp : s.getReg .x2=word 0xfcc250) :
  Steps verifyImage s 24 24 (readLo s) :=
 stack_path readLoCode pc sp (by change Oblig.all s [];trivial)
shrincs_block readHiCode:=pathRun {} verifyImage 0x1070 33 0x3438 digestInit
def readHi (s : MachineState):=readHiCode.res.toState s
theorem readHi_steps (pc : s.pc=0x3438) (sp : s.getReg .x2=word 0xfcc250) :
  Steps verifyImage s 32 32 (readHi s) :=
 stack_path readHiCode pc sp (by change Oblig.all s [];trivial)
end A156.VerifyWalk.HTCaller
end
section
namespace A156.VerifyWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
def partByte (x : Word) (i : Nat) : Word :=
 (extractByte x i).zeroExtend 64 <<< (8*i)
def joinBytes (x : Word) : Word :=
 (((partByte x 1 ||| (extractByte x 0).zeroExtend 64) ||| (partByte x 2 ||| partByte x 3)) |||
  ((partByte x 4 ||| partByte x 5) ||| partByte x 6)) ||| partByte x 7
theorem join_bytes (x : Word) : joinBytes x=x:=by
 apply BitVec.eq_of_getLsbD_eq
 intro i hi
 simp only [joinBytes,partByte,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,BitVec.zeroExtend,
  BitVec.getLsbD_setWidth,Data.extractByte_getLsbD]
 interval_cases i <;> simp
theorem packed_writes (s : MachineState) (k : Nat) (hk : k < 4) :
  (digestState s).getMem (word (0xfcc428+8*k))=s.getMem (word (48+8*k)):=by
 rw [← join_bytes (s.getMem (word (48+8*k)))]
 interval_cases k <;> rfl
end A156.VerifyWalk
end
section
namespace A156.VerifyWalk.HTCaller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.Trace
def reverseJoin (x : Word) : Word :=
 partByte x 7 ||| ((partByte x 6 ||| (partByte x 5 ||| partByte x 4)) |||
  ((partByte x 3 ||| partByte x 2) ||| (partByte x 1 ||| (extractByte x 0).zeroExtend 64)))
theorem reverseJoin_eq (x : Word) : reverseJoin x=x:=by
 unfold reverseJoin
 rw [BitVec.or_comm (partByte x 5),BitVec.or_comm (partByte x 3),
  BitVec.or_comm (partByte x 6),BitVec.or_comm (partByte x 2 ||| partByte x 3),
  BitVec.or_comm (_ ||| partByte x 6),BitVec.or_comm (partByte x 7)]
 exact join_bytes x
theorem lo_key (s : MachineState) : (readLo s).getReg .x14=s.getMem 32#64 :=
 join_bytes _
def testKey (x y : Word) : Word :=
 (BinOp.eval .sltu (x ^^^ y) 1#64 + 0xffffffffffffffff#64) &&& 41#64
theorem test_key (x y : Word) : testKey x y=if x=y then 0 else 41:=by
 have e : (x ^^^ y).ult 1#64=true ↔ x=y:=by
  rw [BitVec.ult_iff_toNat_lt,← BitVec.xor_eq_zero_iff]
  change (x ^^^ y).toNat < 1 ↔ _
  rw [Nat.lt_one_iff,← BitVec.toNat_inj]
  rfl
 rw [testKey,BinOp.eval,if_congr e rfl rfl]
 split <;> rfl
theorem hi_key (s : MachineState) :
  (readHi s).getReg .x10=if s.getMem (word 0xfcc3f8)=s.getMem 40#64 then 0 else 41:=by
 change testKey (s.getMem (word 0xfcc3f8)) (reverseJoin (s.getMem 40#64))=_
 rw [reverseJoin_eq,test_key]
end A156.VerifyWalk.HTCaller
end
section
namespace A156.VerifyWalk.HTCaller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.Trace
variable {s : MachineState}
theorem branch3364 (pc : s.pc=0x3364) {c : Prop} [Decidable c]
    (test : s.getReg .x28 ≠ s.getReg .x10 ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x2748 else 0x3368)):=by
  have hf : fetch verifyImage s=some (.base (.BNE .x28 .x10 5092)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .ne .x28 .x10 0xfffffffffffff3e4#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,bne_iff_ne,test]
  rfl
theorem branch3370 (pc : s.pc=0x3370) {c : Prop} [Decidable c]
    (test : s.getReg .x24=s.getReg .x14 ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x3378 else 0x3374)):=by
  have hf : fetch verifyImage s=some (.base (.BEQ .x24 .x14 8)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .eq .x24 .x14 0x8#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,beq_iff_eq,test]
  rfl
theorem branch3380 (pc : s.pc=0x3380) {c : Prop} [Decidable c]
    (test : s.getReg .x7=s.getReg .x14 ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x3388 else 0x3384)):=by
  have hf : fetch verifyImage s=some (.base (.BEQ .x7 .x14 8)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .eq .x7 .x14 0x8#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,beq_iff_eq,test]
  rfl
theorem branch3430 (pc : s.pc=0x3430) {c : Prop} [Decidable c]
    (test : s.getReg .x11=s.getReg .x14 ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x3438 else 0x3434)):=by
  have hf : fetch verifyImage s=some (.base (.BEQ .x11 .x14 8)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .eq .x11 .x14 0x8#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,beq_iff_eq,test]
  rfl
theorem mismatch (pc : s.pc=0x3434) :
  Steps verifyImage s 1 1 (s.setPC 0x1070):=by
 have hf : fetch verifyImage s=some (.base (.JAL .x0 2087996)):=by
  unfold fetch;rw [pc];rfl
 refine Steps.step hf ?_ (Steps.refl _)
 rw [classify_sound (m:= .jal .x0 0xffffffffffffdc3c#64) rfl,Micro.exec,pc]
 rfl
end A156.VerifyWalk.HTCaller
end
section
namespace A156.VerifyWalk.HTCaller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.Trace
variable {s : MachineState} {pk : PublicKey} {a : BitVec 256}
theorem key_iff (a : BitVec 256) (pk : PublicKey) :
   pkOf a = pk ↔ (a.extractLsb' 0 64 = pk.extractLsb' 0 64 ∧
                   a.extractLsb' 64 64 = pk.extractLsb' 64 64) := by
 constructor
 · rintro rfl
   constructor
   · apply BitVec.eq_of_getLsbD_eq;intro i hi
     simp only [pkOf,BitVec.getLsbD_extractLsb',Nat.zero_add,hi,decide_true,Bool.true_and,
       show i < 128 by omega]
   · apply BitVec.eq_of_getLsbD_eq;intro i hi
     simp only [pkOf,BitVec.getLsbD_extractLsb',Nat.zero_add,hi,decide_true,Bool.true_and,
       show 64+i < 128 by omega]
 · rintro ⟨x,y⟩
   apply BitVec.eq_of_getLsbD_eq;intro i hi
   change i < 128 at hi
   simp only [pkOf,BitVec.getLsbD_extractLsb',Nat.zero_add,hi,decide_true,Bool.true_and]
   by_cases h : i<64
   · simpa only [BitVec.getLsbD_extractLsb',Nat.zero_add,h,decide_true,Bool.true_and] using
       congrArg (fun w=>BitVec.getLsbD w i) x
   · simpa only [BitVec.getLsbD_extractLsb',show i-64<64 by omega,
       show 64+(i-64)=i by omega,decide_true,Bool.true_and] using
       congrArg (fun w=>BitVec.getLsbD w (i-64)) y
def compareSteps (a : BitVec 256) (pk : PublicKey) :=
 if a.extractLsb' 0 64 = pk.extractLsb' 0 64 then 57 else 26
def status (a : BitVec 256) (pk : PublicKey) : Word :=
 if pkOf a=pk then 0 else 41
theorem compare_key (pc : s.pc=0x33d0) (sp : s.getReg .x2=word 0xfcc250)
   (key : Data.Stored s 32 pk)
   (lo : s.getMem (word 0xfcc3f0) = a.extractLsb' 0 64)
   (hi : s.getMem (word 0xfcc3f8) = a.extractLsb' 64 64) :
   ∃ t,Steps verifyImage s (compareSteps a pk) (compareSteps a pk) t ∧
     t.pc=0x1070∧t.getReg .x2=word 0xfcc250∧t.getReg .x10=status a pk:=by
 have e0 : s.getMem 32#64 = pk.extractLsb' 0 64 := (key 0 (by decide)).trans (Data.raw_eq pk 0)
 have e1 : s.getMem 40#64 = pk.extractLsb' 64 64 := (key 1 (by decide)).trans (Data.raw_eq pk 1)
 have br := branch3430 (s:=readLo s) rfl (c:=a.extractLsb' 0 64 = pk.extractLsb' 0 64) (by
   rw [lo_key,e0]
   change s.getMem (word 0xfcc3f0)=_ ↔ _
   rw [lo])
 have path:=(readLo_steps pc sp).trans br
 unfold compareSteps status
 rw [if_congr (key_iff a pk) rfl rfl]
 by_cases ok : a.extractLsb' 0 64 = pk.extractLsb' 0 64
 · rw [if_pos ok] at path
   rw [if_pos ok]
   refine ⟨_,path.trans (readHi_steps rfl rfl),rfl,rfl,?_⟩
   rw [hi_key]
   change (if s.getMem (word 0xfcc3f8)=s.getMem 40#64 then 0 else 41)=_
   simp only [hi,e1,ok,true_and]
 · rw [if_neg ok] at path
   rw [if_neg ok,if_neg (fun h=>ok h.1)]
   exact ⟨_,path.trans (mismatch rfl),rfl,rfl,rfl⟩
end A156.VerifyWalk.HTCaller
end
section
namespace A156.VerifyWalk.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.Trace
def lower (w : Word):=w + 0xffffffffffffffff#64
def pickBit (r ix : Word):=(r >>> (ix.toNat % 64)) &&& 1#64
def indexSite (w : Word):=(w <<< (52:Nat)) >>> (36:Nat)
def rawSib (d : Draw) (i : Nat):=(1-bit d (6+i))*(1027^i%2053) + ringSite d i
def adjust (w top : Word) :=
 w + (BinOp.eval (.w .sub) 0#64 (BinOp.eval .sltu top w) &&& 2043#64)
theorem minus (i : Nat) (hi : i<128) : lower (word (i+1))=word i:=by
 apply asWord
 rw [lower,BitVec.toNat_add,word_num (by omega),
   show (0xffffffffffffffff#64).toNat=2^64-1 by rfl]
 omega
theorem twice (i : Nat) (hi : i < 128) : word i <<< (1:Nat)=word (2*i):=by
 apply asWord
 rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,word_num (by omega)];omega
theorem ix_word (i : Nat) : word (i+1) + 5#64=word (6+i):=by
 change word _ + word 5=_
 rw [word_add,show i+1+5=6+i by omega]
theorem indexed_bit (d : Draw) (i : Nat) (hi : i<44) :
  pickBit (word d.route.val) (word i)=word (bit d i):=by
 have b:=d.route.isLt
 apply asWord
 rw [pickBit,BitVec.toNat_and,show (1#64).toNat=2^1-1 from rfl,
  Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
  word_num (by omega),word_num (by omega),Nat.mod_eq_of_lt (by omega : i<64)]
 rfl
theorem make_tree (d : Draw) (i : Nat) (hi : i<38) :
  (word i <<< (40:Nat)) ||| word (pos d)=word (bg (pos d) i 0):=by
 have b : pos d < 2^40:=positionWord_lt_40 _
 apply asWord
 rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
  word_num (by omega),word_num (by omega),Nat.mod_eq_of_lt (by omega : i * 2^40 < 2^64),
  Nat.or_comm,glue 40 b,bg]
 omega
theorem site_index (j : Nat) (hj : j < 4096) : indexSite (word j)=word (j*2^16):=by
 apply asWord
 rw [indexSite,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
  BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,word_num (by omega)]
 omega
theorem nonbit (b : Nat) (hb : b < 2) : word b ^^^ 1#64=word (1-b):=by
 rcases (show b=0∨b=1 by omega) with rfl|rfl <;> rfl
theorem sibling_sum (d : Draw) (i : Nat) :
  (word (bit d (6+i)) ^^^ 1#64) * word (1027^i%2053) + word (ringSite d i)=word (rawSib d i):=by
 rw [nonbit _ (bit_lt_two _ _)]
 unfold word
 rw [← BitVec.ofNat_mul]
 exact word_add _ _
theorem sibling_range (d : Draw) (i : Nat) : rawSib d i < 4106 ∧
  rawSib d i % 2053=ringSibSite d i:=by
 have hb:=bit_lt_two d (6+i)
 have hp:=ringSite_lt d i
 have hw : 1027^i%2053 < 2053:=Nat.mod_lt _ (by decide)
 have hx:=Nat.mul_le_mul_right (1027^i%2053) (show 1-bit d (6+i) ≤ 1 by omega)
 rw [Nat.one_mul] at hx
 unfold rawSib ringSibSite
 rw [ringChild_bit_eq_mod _ _ _ (by omega),Nat.add_comm]
 exact ⟨by omega,rfl⟩
theorem adjust_ok (v : Nat) (hv : v<4106) :
   indexSite (adjust (word v) 2052#64)=word ((v%2053)*2^16):=by
 have cmp : BitVec.ult 2052#64 (word v)=decide (2052<v):=by
   change decide (2052 < (word v).toNat)=_
   rw [word_num (by omega)]
 apply asWord
 rw [indexSite,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
   BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,adjust,BitVec.toNat_add,word_num (by omega)]
 simp only [BinOp.eval,cmp,decide_eq_true_eq]
 split
 · change (v+2043)%2^64*2^52%2^64/2^36=v%2053*2^16
   omega
 · change (v+0)%2^64*2^52%2^64/2^36=v%2053*2^16
   omega
end A156.VerifyWalk.Ring
end
section
namespace A156.VerifyWalk.Terminal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
shrincs_block mergeA:=pathRun {} verifyImage 0 30 0x1d8c ptrInit
shrincs_block mergeB:=pathRun {} verifyImage 0x1f14 26 0x1e04 ptrInit
def merged (s : MachineState):=mergeA.res.toState s
def carried (s : MachineState):=mergeB.res.toState s
variable {s : MachineState}
theorem merge_issue (pc : s.pc=0x1d8c) (f : Pointers s) :
   Steps verifyImage s 29 29 (merged s)∧fetch verifyImage (merged s)=some (.base .ECALL):=by
 have proof:=pathRun_sound {} verifyImage 0 s _ _ _ _ mergeA
   (by change ∀ o ∈ ([] : List Oblig),o.holds s; simp)
 rw [ptr_initial f pc] at proof
 exact ⟨proof.1,proof.2.2 rfl⟩
theorem merge_recv (pc : s.pc=0x1e04) (f : Pointers s) :
  Steps verifyImage s 25 31 (carried s) :=
 ptr_steps mergeB pc f (by change Oblig.all s []; trivial)
def Writes (s t : MachineState) := ∀ a : Word,
 a ≠ word 0xfcc2c8→ a ≠ word 0xfcc2d0→ a ≠ word 0xfcc2f0→
 (a.toNat < 0xfcd350∨0xfcd438 ≤ a.toNat)→ t.getMem a=s.getMem a
theorem merge_writes (s : MachineState) : Writes s (merged s):=by
 intro a w1 w2 _ outside
 apply memEval_frame
 intro p hp
 simp only [mergeA.res,List.mem_cons,List.not_mem_nil,or_false] at hp
 rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp only [Addr.eval] <;> intro eq <;>
  first | exact w1 eq | exact w2 eq | rw [eq] at outside;revert outside;decide
end A156.VerifyWalk.Terminal
end
section
namespace A156.VerifyWalk.Terminal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
def openingB (v : Codec.CodecValue):=chainNode v ⟨45,by decide⟩
def askB (d : Draw) (i : Nat) (x : Node):=termChainQ (pos d) (here d) 2 i x
structure SourceB (s : MachineState) (d : Draw) (x y : Node) : Prop where
 prev : Done s d x
 lo : s.getMem (word 0xfcc898) = y.extractLsb' 0 64
 mid : s.getMem (word 0xfcc8a0) = y.extractLsb' 64 64
 hi : s.getMem (word 0xfcc8a8)=highNode y
structure Other (s : MachineState) (y : Node) : Prop where
 lo : s.getReg .x10 = y.extractLsb' 0 64
 mid : s.getReg .x11 = y.extractLsb' 64 64
 hi : s.getReg .x12=highNode y
structure KeptB (s : MachineState) (d : Draw) (x : Node) : Prop where
 fix : Pointers s
 low : s.getReg .x14=0x1ffffffffffffff#64
 site : s.getReg .x16=marker d
 matchWord : s.getReg .x20=word (offsetU d.pos)
 stride : s.getReg .x23=8589934592#64
 mask : s.getReg .x28=4294967295#64
 owner : s.getReg .x30=word d.owner.val
 magic : s.getMem (word 0xfcd6c0)=A156.KG.Chain.magic
 spill : s.getMem (word 0xfcc2f0)=word (pos d)
 tree : s.getMem (word 0xfcd400)=word (pos d)
 tail4 : s.getMem (word 0xfcd418)=0
 tail5 : s.getMem (word 0xfcd420)=0
 tail6 : s.getMem (word 0xfcd428)=0
 tail7 : s.getMem (word 0xfcd430)=0
 left : Triple s x
structure LiveB (s : MachineState) (d : Draw) (x : Node) (i : Nat) (y : Node) : Prop where
 pc : s.pc=0x1d14
 common : KeptB s d x
 cells : Other s y
 next : s.getReg .x15=word (i+1)
 hdr : s.getReg .x29=word (head0 (here d) 2 i)
 radix : s.getReg .x31=152#64
 magic : s.getReg .x7=A156.KG.Chain.magic
 five : s.getReg .x9=5#64
structure DoneB (s : MachineState) (d : Draw) (x y : Node) : Prop where
 pc : s.pc=0x1d8c
 common : KeptB s d x
 cells : Other s y
variable {s : MachineState} {d : Draw} {x y : Node}
theorem stageB_writes (s : MachineState) : Writing s (stagedB s) :=
 fun a _ out=>stageB_mem s a (by omega)
theorem stageB_counter (a : SourceB s d x y) :
  (stagedB s).getReg .x5=word (5-termDigit2 d):=by
 change s.getReg .x7 - s.getReg .x15=_
 rw [a.prev.common.five,a.prev.next,start_num _ (termDigit2_le d)]
theorem stageB_kept (a : SourceB s d x y) (pc : Word) : KeptB ((stagedB s).setPC pc) d x:=by
 have h:=a.prev.common
 have l:=a.prev.cells
 exact ⟨⟨rfl,rfl⟩,h.low,h.site,h.matchWord,h.stride,h.mask,h.owner,h.magic,h.spill,h.spill,
  rfl,rfl,rfl,rfl,⟨l.lo,l.mid,l.hi⟩⟩
theorem stageB_right (a : SourceB s d x y) (pc : Word) : Other ((stagedB s).setPC pc) y :=
 ⟨a.lo,a.mid,a.hi⟩
theorem prepareB_zero (a : SourceB s d x y) (zero : termDigit2 d=0) :
  ∃ t,Steps verifyImage s 11 11 t∧Writing s t∧DoneB t d x y:=by
 have step:=entryB_test (s:=stagedB s) rfl a.prev.common.four _ (termDigit2_le d) (stageB_counter a)
 rw [if_pos zero] at step
 exact ⟨_,(startB_steps a.prev.pc a.prev.common.fix).trans step,stageB_writes s,
  ⟨rfl,stageB_kept a _,stageB_right a _⟩⟩
theorem readyB_live {i : Nat} (hi : i ≤ 5) (h : KeptB s d x) (r : Other s y)
    (step : s.getReg .x5=word i) : LiveB (activeB s) d x i y:=by
  have l:=h.left
  refine ⟨rfl,⟨⟨rfl,rfl⟩,h.low,h.site,h.matchWord,h.stride,h.mask,h.owner,h.magic,h.spill,h.tree,
    h.tail4,h.tail5,h.tail6,h.tail7,⟨l.lo,l.mid,l.hi⟩⟩,⟨r.lo,r.mid,r.hi⟩,?_,?_,rfl,h.magic,rfl⟩
  · change s.getReg .x5 + 1#64=_
    rw [step]; exact word_add i 1
  · change baseReg (s.getReg .x5) (s.getReg .x16) 536872960#64=_
    rw [step,h.site,marker,show 536872960#64=word (8*2^8+2*2^28) by decide]
    exact baseReg_ok (here d) 2 i (ringSite_lt _ _) (by decide) hi
theorem prepareB_pos (a : SourceB s d x y) (pos : termDigit2 d ≠ 0) :
  ∃ t,Steps verifyImage s 21 21 t∧Writing s t∧LiveB t d x (5-termDigit2 d) y:=by
 have step:=entryB_test (s:=stagedB s) rfl a.prev.common.four _ (termDigit2_le d) (stageB_counter a)
 rw [if_neg pos] at step
 have k:=stageB_kept a 0x1cec
 have last:=readyB_steps rfl k.fix
 refine ⟨_,((startB_steps a.prev.pc a.prev.common.fix).trans step).trans last,?_,
  readyB_live (by omega) k (stageB_right a _) (stageB_counter a)⟩
 exact fun addr ha h=>stageB_writes s addr ha h
end A156.VerifyWalk.Terminal
end
section
namespace A156.VerifyWalk.Compress
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.VerifyWalk.Ring (Safe)
open A156.Trace
variable {s : MachineState}
shrincs_block foldValsCode:=pathRun {} verifyImage 0x2ec8 42 0x2e24 ptrInit
def foldVals (s : MachineState):=foldValsCode.res.toState s
theorem foldVals_steps (pc : s.pc=0x2e24) (f : Pointers s) :
  Steps verifyImage s 41 41 (foldVals s) :=
 ptr_steps foldValsCode pc f (by change Oblig.all s [];trivial)
shrincs_block foldTreeCode:=pathRun {} verifyImage 0x2ed8 4 0x2ecc ptrInit
def foldTree (s : MachineState):=foldTreeCode.res.toState s
theorem foldTree_steps (pc : s.pc=0x2ecc) (f : Pointers s) :
  Steps verifyImage s 3 3 (foldTree s) :=
 ptr_steps foldTreeCode pc f (by change Oblig.all s [];trivial)
/-! ### The compress request, cut at the three layer hooks

The single straight-line `sendCode` block no longer exists: indices 1979, 1985 and 2000
(runtime PCs `0x2eec`, `0x2f04`, `0x2f40`) are now `jal zero` to the tails at indices
2775, 2790 and 2796 (runtime `0x3b5c`, `0x3b98`, `0x3bb0`).  Each tail materialises
`lui a4,3` (= 12288 = 4096*3) and tests `a7` against it: on equality (layer 3) it
re-executes the original instruction verbatim, otherwise it takes the 64-byte three-tip
route.  `pathRun` follows an unconditional `jal` (its control expression is literal) but
it cannot cross a conditional branch — `literalNext` returns `none` there — so the region
is cut into seven branch-free blocks joined by three `sendBranch*` steps.

Step/cycle totals, checked instruction by instruction against the image:
layer 3 takes 6+1+9+1+18+1+6 = 42 steps, every other layer 6+1+18+1+18+1+6 = 51,
against the 30 of the old single block. -/
shrincs_block sendHeadCode:=pathRun {} verifyImage 0x3b60 7 0x2edc ptrInit
def sendHead (s : MachineState):=sendHeadCode.res.toState s
theorem sendHead_steps (pc : s.pc=0x2edc) (f : Pointers s) :
  Steps verifyImage s 6 6 (sendHead s) :=
 ptr_steps sendHeadCode pc f (by change Oblig.all s [];trivial)
shrincs_block sendTopACode:=pathRun {} verifyImage 0x3b9c 10 0x3b90 ptrInit
def sendTopA (s : MachineState):=sendTopACode.res.toState s
theorem sendTopA_steps (pc : s.pc=0x3b90) (f : Pointers s) :
  Steps verifyImage s 9 9 (sendTopA s) :=
 ptr_steps sendTopACode pc f (by change Oblig.all s [];trivial)
shrincs_block sendLowACode:=pathRun {} verifyImage 0x3b9c 19 0x3b64 ptrInit
def sendLowA (s : MachineState):=sendLowACode.res.toState s
theorem sendLowA_steps (pc : s.pc=0x3b64) (f : Pointers s) :
  Steps verifyImage s 18 18 (sendLowA s) :=
 ptr_steps sendLowACode pc f (by change Oblig.all s [];trivial)
shrincs_block sendTopBCode:=pathRun {} verifyImage 0x3bb4 19 0x3ba8 ptrInit
def sendTopB (s : MachineState):=sendTopBCode.res.toState s
theorem sendTopB_steps (pc : s.pc=0x3ba8) (f : Pointers s) :
  Steps verifyImage s 18 18 (sendTopB s) :=
 ptr_steps sendTopBCode pc f (by change Oblig.all s [];trivial)
shrincs_block sendLowBCode:=pathRun {} verifyImage 0x3bb4 19 0x3ba0 ptrInit
def sendLowB (s : MachineState):=sendLowBCode.res.toState s
theorem sendLowB_steps (pc : s.pc=0x3ba0) (f : Pointers s) :
  Steps verifyImage s 18 18 (sendLowB s) :=
 ptr_steps sendLowBCode pc f (by change Oblig.all s [];trivial)
shrincs_block sendTopCCode:=pathRun {} verifyImage 0 7 0x3bc0 ptrInit
def sendTopC (s : MachineState):=sendTopCCode.res.toState s
theorem sendTopC_steps (pc : s.pc=0x3bc0) (f : Pointers s) :
   Steps verifyImage s 6 6 (sendTopC s)∧fetch verifyImage (sendTopC s)=some (.base .ECALL):=by
 have a:=pathRun_sound {} verifyImage 0 s _ _ _ _ sendTopCCode
   (by change ∀ o ∈ ([] : List Oblig),o.holds s; simp)
 rw [ptr_initial f pc] at a
 exact ⟨a.1,a.2.2 rfl⟩
shrincs_block sendLowCCode:=pathRun {} verifyImage 0 7 0x3bb8 ptrInit
def sendLowC (s : MachineState):=sendLowCCode.res.toState s
theorem sendLowC_steps (pc : s.pc=0x3bb8) (f : Pointers s) :
   Steps verifyImage s 6 6 (sendLowC s)∧fetch verifyImage (sendLowC s)=some (.base .ECALL):=by
 have a:=pathRun_sound {} verifyImage 0 s _ _ _ _ sendLowCCode
   (by change ∀ o ∈ ([] : List Oblig),o.holds s; simp)
 rw [ptr_initial f pc] at a
 exact ⟨a.1,a.2.2 rfl⟩
/-- `beq a7,a4 -> 2788` at index 2776 (runtime `0x3b60`), byte immediate 48. -/
theorem sendBranch1 (pc : s.pc=0x3b60) {c : Prop} [Decidable c]
    (test : s.getReg .x17=s.getReg .x31 ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x3b90 else 0x3b64)):=by
  have hf : fetch verifyImage s=some (.base (.BEQ .x17 .x31 48)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .eq .x17 .x31 0x30#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,beq_iff_eq,test]
  rfl
/-- `beq a7,a4 -> 2794` at index 2791 (runtime `0x3b9c`), byte immediate 12. -/
theorem sendBranch2 (pc : s.pc=0x3b9c) {c : Prop} [Decidable c]
    (test : s.getReg .x17=s.getReg .x31 ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x3ba8 else 0x3ba0)):=by
  have hf : fetch verifyImage s=some (.base (.BEQ .x17 .x31 12)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .eq .x17 .x31 0xc#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,beq_iff_eq,test]
  rfl
/-- `beq a7,a4 -> 2800` at index 2797 (runtime `0x3bb4`), byte immediate 12. -/
theorem sendBranch3 (pc : s.pc=0x3bb4) {c : Prop} [Decidable c]
    (test : s.getReg .x17=s.getReg .x31 ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x3bc0 else 0x3bb8)):=by
  have hf : fetch verifyImage s=some (.base (.BEQ .x17 .x31 12)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .eq .x17 .x31 0xc#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,beq_iff_eq,test]
  rfl
/-- The layer-3 (upper) arm: every hook re-executes its original instruction, so the
machine state at the `ecall` is the old `send s` with three extra `lui a4,3` writes. -/
def send3 (s : MachineState) : MachineState :=
 sendTopC ((sendTopB ((sendTopA ((sendHead s).setPC 0x3b90)).setPC 0x3ba8)).setPC 0x3bc0)
/-- Every other layer: the 64-byte three-tip arm. -/
def sendLow (s : MachineState) : MachineState :=
 sendLowC ((sendLowB ((sendLowA ((sendHead s).setPC 0x3b64)).setPC 0x3ba0)).setPC 0x3bb8)
theorem send3_steps (pc : s.pc=0x2edc) (f : Pointers s)
    (hl : (sendHead s).getReg .x17=(sendHead s).getReg .x31) :
   Steps verifyImage s 42 42 (send3 s)∧fetch verifyImage (send3 s)=some (.base .ECALL):=by
 have h1:=sendHead_steps pc f
 have hb1:=sendBranch1 (s:=sendHead s) (c:=True) rfl (iff_true_intro hl)
 rw [if_pos trivial] at hb1
 have h2:=sendTopA_steps (s:=(sendHead s).setPC 0x3b90) rfl ⟨rfl,rfl⟩
 have hb2:=sendBranch2 (s:=sendTopA ((sendHead s).setPC 0x3b90)) rfl (c:=True)
   (iff_true_intro hl)
 rw [if_pos trivial] at hb2
 have h3:=sendTopB_steps (s:=(sendTopA ((sendHead s).setPC 0x3b90)).setPC 0x3ba8) rfl ⟨rfl,rfl⟩
 have hb3:=sendBranch3
   (s:=sendTopB ((sendTopA ((sendHead s).setPC 0x3b90)).setPC 0x3ba8)) rfl (c:=True)
   (iff_true_intro hl)
 rw [if_pos trivial] at hb3
 have ⟨h4,ec⟩:=sendTopC_steps
   (s:=(sendTopB ((sendTopA ((sendHead s).setPC 0x3b90)).setPC 0x3ba8)).setPC 0x3bc0)
   rfl ⟨rfl,rfl⟩
 exact ⟨h1.trans (hb1.trans (h2.trans (hb2.trans (h3.trans (hb3.trans h4))))),ec⟩
theorem sendLow_steps (pc : s.pc=0x2edc) (f : Pointers s)
    (hl : (sendHead s).getReg .x17 ≠ (sendHead s).getReg .x31) :
   Steps verifyImage s 51 51 (sendLow s)∧fetch verifyImage (sendLow s)=some (.base .ECALL):=by
 have h1:=sendHead_steps pc f
 have hb1:=sendBranch1 (s:=sendHead s) (c:=False) rfl (iff_false_intro hl)
 rw [if_neg not_false] at hb1
 have h2:=sendLowA_steps (s:=(sendHead s).setPC 0x3b64) rfl ⟨rfl,rfl⟩
 have hb2:=sendBranch2 (s:=sendLowA ((sendHead s).setPC 0x3b64)) rfl (c:=False)
   (iff_false_intro hl)
 rw [if_neg not_false] at hb2
 have h3:=sendLowB_steps (s:=(sendLowA ((sendHead s).setPC 0x3b64)).setPC 0x3ba0) rfl ⟨rfl,rfl⟩
 have hb3:=sendBranch3
   (s:=sendLowB ((sendLowA ((sendHead s).setPC 0x3b64)).setPC 0x3ba0)) rfl (c:=False)
   (iff_false_intro hl)
 rw [if_neg not_false] at hb3
 have ⟨h4,ec⟩:=sendLowC_steps
   (s:=(sendLowB ((sendLowA ((sendHead s).setPC 0x3b64)).setPC 0x3ba0)).setPC 0x3bb8)
   rfl ⟨rfl,rfl⟩
 exact ⟨h1.trans (hb1.trans (h2.trans (hb2.trans (h3.trans (hb3.trans h4))))),ec⟩
end A156.VerifyWalk.Compress
end
section
namespace A156.VerifyWalk.Merkle
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.VerifyWalk.Ring (Safe)
open A156.Trace
variable {s : MachineState}
shrincs_block actLeftCode:=pathRun {} verifyImage 0x3244 5 0x3234 ptrInit
def actLeft (s : MachineState):=actLeftCode.res.toState s
theorem actLeft_steps (pc : s.pc=0x3234) (f : Pointers s) :
  Steps verifyImage s 4 4 (actLeft s) :=
 ptr_steps actLeftCode pc f (by change Oblig.all s [];trivial)
shrincs_block actRightCode:=pathRun {} verifyImage 0x30d8 3 0x30d0 ptrInit
def actRight (s : MachineState):=actRightCode.res.toState s
theorem actRight_steps (pc : s.pc=0x30d0) (f : Pointers s) :
  Steps verifyImage s 2 2 (actRight s) :=
 ptr_steps actRightCode pc f (by change Oblig.all s [];trivial)
shrincs_block treeBaseCode:=pathRun {} verifyImage 0x30dc 2 0x30d8 ptrInit
def treeBase (s : MachineState):=treeBaseCode.res.toState s
theorem treeBase_steps (pc : s.pc=0x30d8) (f : Pointers s) :
  Steps verifyImage s 1 1 (treeBase s) :=
 ptr_steps treeBaseCode pc f (by change Oblig.all s [];trivial)
shrincs_block sendUpCode:=pathRun {} verifyImage 0 24 0x30e0 ptrInit
def sendUp (s : MachineState):=sendUpCode.res.toState s
theorem sendUp_steps (pc : s.pc=0x30e0) (f : Pointers s) :
   Steps verifyImage s 23 23 (sendUp s)∧fetch verifyImage (sendUp s)=some (.base .ECALL):=by
 have a:=pathRun_sound {} verifyImage 0 s _ _ _ _ sendUpCode
   (by change ∀ o ∈ ([] : List Oblig),o.holds s; simp)
 rw [ptr_initial f pc] at a
 exact ⟨a.1,a.2.2 rfl⟩
theorem sendUp_safe (s : MachineState) : Safe s (sendUp s):=by
 intro a out
 apply memEval_frame
 intro p hp
 simp only [sendUpCode.res,List.mem_cons,List.not_mem_nil,or_false] at hp
 rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp only [Addr.eval] <;> intro eq <;> rw [eq] at out <;> revert out <;> decide
shrincs_block recvUpCode:=pathRun {} verifyImage 0x3184 18 0x3140 ptrInit
def recvUp (s : MachineState):=recvUpCode.res.toState s
theorem recvUp_steps (pc : s.pc=0x3140) (f : Pointers s) :
  Steps verifyImage s 17 23 (recvUp s) :=
 ptr_steps recvUpCode pc f (by change Oblig.all s [];trivial)
theorem recvUp_safe (s : MachineState) : Safe s (recvUp s):=fun _ _=>rfl
end A156.VerifyWalk.Merkle
end
section
namespace A156.VerifyWalk.Merkle
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.VerifyWalk.Ring (Safe)
open A156.Trace
variable {s : MachineState}
shrincs_block recvMCode:=pathRun {} verifyImage 0x3098 11 0x3070 ptrInit
def recvM (s : MachineState):=recvMCode.res.toState s
theorem recvM_steps (pc : s.pc=0x3070) (f : Pointers s) :
  Steps verifyImage s 10 16 (recvM s) :=
 ptr_steps recvMCode pc f (by change Oblig.all s [];trivial)
shrincs_block recvHCode:=pathRun {} verifyImage 0x30ac 5 0x309c ptrInit
def recvH (s : MachineState):=recvHCode.res.toState s
theorem recvH_steps (pc : s.pc=0x309c) (f : Pointers s) :
  Steps verifyImage s 4 4 (recvH s) :=
 ptr_steps recvHCode pc f (by change Oblig.all s [];trivial)
shrincs_block prepLoopCode:=pathRun {} verifyImage 0x30cc 8 0x30b0 ptrInit
def prepLoop (s : MachineState):=prepLoopCode.res.toState s
theorem prepLoop_steps (pc : s.pc=0x30b0) (f : Pointers s) :
  Steps verifyImage s 7 7 (prepLoop s) :=
 ptr_steps prepLoopCode pc f (by change Oblig.all s [];trivial)
end A156.VerifyWalk.Merkle
end
section
namespace A156.VerifyWalk.Merkle
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.VerifyWalk.Ring (Safe)
open A156.Trace
variable {s : MachineState}
shrincs_block isRightCode:=pathRun {} verifyImage 0x2fd4 3 0x2fcc ptrInit
def isRight (s : MachineState):=isRightCode.res.toState s
theorem isRight_steps (pc : s.pc=0x2fcc) (f : Pointers s) :
  Steps verifyImage s 2 2 (isRight s) :=
 ptr_steps isRightCode pc f (by change Oblig.all s [];trivial)
shrincs_block isLeftCode:=pathRun {} verifyImage 0x2fe8 5 0x2fd8 ptrInit
def isLeft (s : MachineState):=isLeftCode.res.toState s
theorem isLeft_steps (pc : s.pc=0x2fd8) (f : Pointers s) :
  Steps verifyImage s 4 4 (isLeft s) :=
 ptr_steps isLeftCode pc f (by change Oblig.all s [];trivial)
shrincs_block seekByteCode:=pathRun {} verifyImage 0x3000 7 0x2fe8 ptrInit
def seekByte (s : MachineState):=seekByteCode.res.toState s
theorem seekByte_steps (pc : s.pc=0x2fe8) (f : Pointers s) :
  Steps verifyImage s 6 6 (seekByte s) :=
 ptr_steps seekByteCode pc f (by change Oblig.all s [];trivial)
shrincs_block sendMCode:=pathRun {} verifyImage 0 27 0x3004 ptrInit
def sendM (s : MachineState):=sendMCode.res.toState s
theorem sendM_steps (pc : s.pc=0x3004) (f : Pointers s) :
   Steps verifyImage s 26 26 (sendM s)∧fetch verifyImage (sendM s)=some (.base .ECALL):=by
 have a:=pathRun_sound {} verifyImage 0 s _ _ _ _ sendMCode
   (by change ∀ o ∈ ([] : List Oblig),o.holds s; simp)
 rw [ptr_initial f pc] at a
 exact ⟨a.1,a.2.2 rfl⟩
theorem sendM_safe (s : MachineState) : Safe s (sendM s):=by
 intro a out
 apply memEval_frame
 intro p hp
 simp only [sendMCode.res,List.mem_cons,List.not_mem_nil,or_false] at hp
 rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp only [Addr.eval] <;> intro eq <;> rw [eq] at out <;> revert out <;> decide
end A156.VerifyWalk.Merkle
end
section
namespace A156.VerifyWalk.Merkle
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.VerifyWalk.Ring (Safe)
open A156.Trace
variable {s : MachineState}
shrincs_block tipFoldCode:=pathRun {} verifyImage 0x3310 10 0x32ec ptrInit
def tipFold (s : MachineState):=tipFoldCode.res.toState s
theorem tipFold_steps (pc : s.pc=0x32ec) (f : Pointers s) :
  Steps verifyImage s 9 9 (tipFold s) :=
 ptr_steps tipFoldCode pc f (by change Oblig.all s [];trivial)
theorem tipFold_safe (s : MachineState) : Safe s (tipFold s):=fun _ _=>rfl
shrincs_block tipPackCode:=pathRun {} verifyImage 0x332c 7 0x3314 ptrInit
def tipPack (s : MachineState):=tipPackCode.res.toState s
theorem tipPack_steps (pc : s.pc=0x3314) (f : Pointers s) :
  Steps verifyImage s 6 6 (tipPack s) :=
 ptr_steps tipPackCode pc f (by change Oblig.all s [];trivial)
shrincs_block tipBitCode:=pathRun {} verifyImage 0x3330 2 0x332c ptrInit
def tipBit (s : MachineState):=tipBitCode.res.toState s
theorem tipBit_steps (pc : s.pc=0x332c) (f : Pointers s) :
  Steps verifyImage s 1 1 (tipBit s) :=
 ptr_steps tipBitCode pc f (by change Oblig.all s [];trivial)
shrincs_block tipRightCode:=pathRun {} verifyImage 0x333c 3 0x3334 ptrInit
def tipRight (s : MachineState):=tipRightCode.res.toState s
theorem tipRight_steps (pc : s.pc=0x3334) (f : Pointers s) :
  Steps verifyImage s 2 2 (tipRight s) :=
 ptr_steps tipRightCode pc f (by change Oblig.all s [];trivial)
shrincs_block tipLeftCode:=pathRun {} verifyImage 0x3350 5 0x3340 ptrInit
def tipLeft (s : MachineState):=tipLeftCode.res.toState s
theorem tipLeft_steps (pc : s.pc=0x3340) (f : Pointers s) :
  Steps verifyImage s 4 4 (tipLeft s) :=
 ptr_steps tipLeftCode pc f (by change Oblig.all s [];trivial)
end A156.VerifyWalk.Merkle
end
section
namespace A156.VerifyWalk.Merkle
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.VerifyWalk.Ring (Safe)
open A156.Trace
variable {s : MachineState}
shrincs_block seekLowCode:=pathRun {} verifyImage 0x3194 4 0x3188 ptrInit
def seekLow (s : MachineState):=seekLowCode.res.toState s
theorem seekLow_steps (pc : s.pc=0x3188) (f : Pointers s) :
  Steps verifyImage s 3 3 (seekLow s) :=
 ptr_steps seekLowCode pc f (by change Oblig.all s [];trivial)
theorem seekLow_safe (s : MachineState) : Safe s (seekLow s):=fun _ _=>rfl
shrincs_block remLowCode:=pathRun {} verifyImage 0x319c 2 0x3198 ptrInit
def remLow (s : MachineState):=remLowCode.res.toState s
theorem remLow_steps (pc : s.pc=0x3198) (f : Pointers s) :
  Steps verifyImage s 1 1 (remLow s) :=
 ptr_steps remLowCode pc f (by change Oblig.all s [];trivial)
shrincs_block crossLowCode:=pathRun {} verifyImage 0x31b4 5 0x31a4 ptrInit
def crossLow (s : MachineState):=crossLowCode.res.toState s
theorem crossLow_steps (pc : s.pc=0x31a4) (f : Pointers s) :
  Steps verifyImage s 4 4 (crossLow s) :=
 ptr_steps crossLowCode pc f (by change Oblig.all s [];trivial)
shrincs_block getWidthCode:=pathRun {} verifyImage 0x31c0 4 0x31b4 ptrInit
def getWidth (s : MachineState):=getWidthCode.res.toState s
theorem getWidth_steps (pc : s.pc=0x31b4) (f : Pointers s) :
  Steps verifyImage s 3 3 (getWidth s) :=
 ptr_steps getWidthCode pc f (by change Oblig.all s [];trivial)
shrincs_block seekHighCode:=pathRun {} verifyImage 0x31d8 6 0x31c4 ptrInit
def seekHigh (s : MachineState):=seekHighCode.res.toState s
theorem seekHigh_steps (pc : s.pc=0x31c4) (f : Pointers s) :
  Steps verifyImage s 5 5 (seekHigh s) :=
 ptr_steps seekHighCode pc f (by change Oblig.all s [];trivial)
shrincs_block remHighCode:=pathRun {} verifyImage 0x31e0 2 0x31dc ptrInit
def remHigh (s : MachineState):=remHighCode.res.toState s
theorem remHigh_steps (pc : s.pc=0x31dc) (f : Pointers s) :
  Steps verifyImage s 1 1 (remHigh s) :=
 ptr_steps remHighCode pc f (by change Oblig.all s [];trivial)
shrincs_block crossHighCode:=pathRun {} verifyImage 0x31fc 6 0x31e8 ptrInit
def crossHigh (s : MachineState):=crossHighCode.res.toState s
theorem crossHigh_steps (pc : s.pc=0x31e8) (f : Pointers s) :
  Steps verifyImage s 5 5 (crossHigh s) :=
 ptr_steps crossHighCode pc f (by change Oblig.all s [];trivial)
shrincs_block foldLowCode:=pathRun {} verifyImage 0x3214 7 0x31fc ptrInit
def foldLow (s : MachineState):=foldLowCode.res.toState s
theorem foldLow_steps (pc : s.pc=0x31fc) (f : Pointers s) :
  Steps verifyImage s 6 6 (foldLow s) :=
 ptr_steps foldLowCode pc f (by change Oblig.all s [];trivial)
theorem foldLow_safe (s : MachineState) : Safe s (foldLow s):=fun _ _=>rfl
shrincs_block foldHighCode:=pathRun {} verifyImage 0x3230 7 0x3218 ptrInit
def foldHigh (s : MachineState):=foldHighCode.res.toState s
theorem foldHigh_steps (pc : s.pc=0x3218) (f : Pointers s) :
  Steps verifyImage s 6 6 (foldHigh s) :=
 ptr_steps foldHighCode pc f (by change Oblig.all s [];trivial)
end A156.VerifyWalk.Merkle
end
section
namespace A156.VerifyWalk.Merkle
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.VerifyWalk.Ring (Safe)
open A156.Trace
variable {s : MachineState}
shrincs_block fetchAnsCode:=pathRun {} verifyImage 0x2f60 3 0x2f58 ptrInit
def fetchAns (s : MachineState):=fetchAnsCode.res.toState s
theorem fetchAns_steps (pc : s.pc=0x2f58) (f : Pointers s) :
  Steps verifyImage s 2 2 (fetchAns s) :=
 ptr_steps fetchAnsCode pc f (by change Oblig.all s [];trivial)
shrincs_block cfgCode:=pathRun {} verifyImage 0x2f68 2 0x2f64 ptrInit
def cfg (s : MachineState):=cfgCode.res.toState s
theorem cfg_steps (pc : s.pc=0x2f64) (f : Pointers s) :
  Steps verifyImage s 1 1 (cfg s) :=
 ptr_steps cfgCode pc f (by change Oblig.all s [];trivial)
shrincs_block keepMidCode:=pathRun {} verifyImage 0x2f74 3 0x2f6c ptrInit
def keepMid (s : MachineState):=keepMidCode.res.toState s
theorem keepMid_steps (pc : s.pc=0x2f6c) (f : Pointers s) :
  Steps verifyImage s 2 2 (keepMid s) :=
 ptr_steps keepMidCode pc f (by change Oblig.all s [];trivial)
shrincs_block shortIdxCode:=pathRun {} verifyImage 0x2f84 4 0x2f78 ptrInit
def shortIdx (s : MachineState):=shortIdxCode.res.toState s
theorem shortIdx_steps (pc : s.pc=0x2f78) (f : Pointers s) :
  Steps verifyImage s 3 3 (shortIdx s) :=
 ptr_steps shortIdxCode pc f (by change Oblig.all s [];trivial)
shrincs_block highPartCode:=pathRun {} verifyImage 0x2fa4 9 0x2f84 ptrInit
def highPart (s : MachineState):=highPartCode.res.toState s
theorem highPart_steps (pc : s.pc=0x2f84) (f : Pointers s) :
  Steps verifyImage s 8 14 (highPart s) :=
 ptr_steps highPartCode pc f (by change Oblig.all s [];trivial)
shrincs_block assembleCode:=pathRun {} verifyImage 0x2fc8 9 0x2fa8 ptrInit
def assemble (s : MachineState):=assembleCode.res.toState s
theorem assemble_steps (pc : s.pc=0x2fa8) (f : Pointers s) :
  Steps verifyImage s 8 8 (assemble s) :=
 ptr_steps assembleCode pc f (by change Oblig.all s [];trivial)
end A156.VerifyWalk.Merkle
end
section
namespace A156.VerifyWalk.Merkle
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.VerifyWalk.Ring (Safe)
open A156.Trace
variable {s : MachineState}
theorem branch2f74 (pc : s.pc=0x2f74) {c : Prop} [Decidable c]
    (test : BitVec.ult (s.getReg .x11) (s.getReg .x12)=true ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x2f84 else 0x2f78)):=by
  have hf : fetch verifyImage s=some (.base (.BLTU .x11 .x12 16)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .ltu .x11 .x12 0x10#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,test]
  rfl
theorem branch2fc8 (pc : s.pc=0x2fc8) {c : Prop} [Decidable c]
    (test : s.getReg .x7=s.getReg .x0 ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x2fd8 else 0x2fcc)):=by
  have hf : fetch verifyImage s=some (.base (.BEQ .x7 .x0 16)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .eq .x7 .x0 0x10#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,beq_iff_eq,test]
  rfl
theorem branch2fd4 (pc : s.pc=0x2fd4) :
  Steps verifyImage s 1 1 (s.setPC 0x2fe8):=by
 have hf : fetch verifyImage s=some (.base (.JAL .x0 20)):=by
  unfold fetch;rw [pc];rfl
 refine Steps.step hf ?_ (Steps.refl _)
 rw [classify_sound (m:= .jal .x0 0x14#64) rfl,Micro.exec,pc]
 rfl
theorem branch30ac (pc : s.pc=0x30ac) {c : Prop} [Decidable c]
    (test : (!BitVec.ult (s.getReg .x5) (s.getReg .x10))=true ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x3248 else 0x30b0)):=by
  have hf : fetch verifyImage s=some (.base (.BGEU .x5 .x10 412)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .geu .x5 .x10 0x19c#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,test]
  rfl
theorem branch30cc (pc : s.pc=0x30cc) :
  Steps verifyImage s 1 1 (s.setPC 0x3188):=by
 have hf : fetch verifyImage s=some (.base (.JAL .x0 188)):=by
  unfold fetch;rw [pc];rfl
 refine Steps.step hf ?_ (Steps.refl _)
 rw [classify_sound (m:= .jal .x0 0xbc#64) rfl,Micro.exec,pc]
 rfl
theorem branch3184 (pc : s.pc=0x3184) {c : Prop} [Decidable c]
    (test : s.getReg .x9=s.getReg .x0 ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x3250 else 0x3188)):=by
  have hf : fetch verifyImage s=some (.base (.BEQ .x9 .x0 204)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .eq .x9 .x0 0xcc#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,beq_iff_eq,test]
  rfl
theorem branch319c (pc : s.pc=0x319c) {c : Prop} [Decidable c]
    (test : s.getReg .x15=s.getReg .x0 ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x31b4 else 0x31a0)):=by
  have hf : fetch verifyImage s=some (.base (.BEQ .x15 .x0 24)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .eq .x15 .x0 0x18#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,beq_iff_eq,test]
  rfl
theorem branch31e0 (pc : s.pc=0x31e0) {c : Prop} [Decidable c]
    (test : s.getReg .x7=s.getReg .x0 ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x31fc else 0x31e4)):=by
  have hf : fetch verifyImage s=some (.base (.BEQ .x7 .x0 28)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .eq .x7 .x0 0x1c#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,beq_iff_eq,test]
  rfl
theorem branch3230 (pc : s.pc=0x3230) {c : Prop} [Decidable c]
    (test : s.getReg .x30 ≠ s.getReg .x0 ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x30d0 else 0x3234)):=by
  have hf : fetch verifyImage s=some (.base (.BNE .x30 .x0 7840)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .ne .x30 .x0 0xfffffffffffffea0#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,bne_iff_ne,test]
  rfl
theorem branch3244 (pc : s.pc=0x3244) :
  Steps verifyImage s 1 1 (s.setPC 0x30d8):=by
 have hf : fetch verifyImage s=some (.base (.JAL .x0 2096788)):=by
  unfold fetch;rw [pc];rfl
 refine Steps.step hf ?_ (Steps.refl _)
 rw [classify_sound (m:= .jal .x0 0xfffffffffffffe94#64) rfl,Micro.exec,pc]
 rfl
theorem branch3258 (pc : s.pc=0x3258) {c : Prop} [Decidable c]
    (test : s.getReg .x16 ≠ s.getReg .x15 ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x327c else 0x325c)):=by
  have hf : fetch verifyImage s=some (.base (.BNE .x16 .x15 36)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .ne .x16 .x15 0x24#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,bne_iff_ne,test]
  rfl
theorem branch3278 (pc : s.pc=0x3278) :
  Steps verifyImage s 1 1 (s.setPC 0x332c):=by
 have hf : fetch verifyImage s=some (.base (.JAL .x0 180)):=by
  unfold fetch;rw [pc];rfl
 refine Steps.step hf ?_ (Steps.refl _)
 rw [classify_sound (m:= .jal .x0 0xb4#64) rfl,Micro.exec,pc]
 rfl
theorem branch3290 (pc : s.pc=0x3290) {c : Prop} [Decidable c]
    (test : s.getReg .x16=s.getReg .x0 ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x32a8 else 0x3294)):=by
  have hf : fetch verifyImage s=some (.base (.BEQ .x16 .x0 24)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .eq .x16 .x0 0x18#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,beq_iff_eq,test]
  rfl
theorem branch32d4 (pc : s.pc=0x32d4) {c : Prop} [Decidable c]
    (test : s.getReg .x7=s.getReg .x0 ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x32ec else 0x32d8)):=by
  have hf : fetch verifyImage s=some (.base (.BEQ .x7 .x0 24)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .eq .x7 .x0 0x18#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,beq_iff_eq,test]
  rfl
theorem branch3330 (pc : s.pc=0x3330) {c : Prop} [Decidable c]
    (test : s.getReg .x10=s.getReg .x0 ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x3340 else 0x3334)):=by
  have hf : fetch verifyImage s=some (.base (.BEQ .x10 .x0 16)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .eq .x10 .x0 0x10#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,beq_iff_eq,test]
  rfl
theorem branch333c (pc : s.pc=0x333c) :
  Steps verifyImage s 1 1 (s.setPC 0x3350):=by
 have hf : fetch verifyImage s=some (.base (.JAL .x0 20)):=by
  unfold fetch;rw [pc];rfl
 refine Steps.step hf ?_ (Steps.refl _)
 rw [classify_sound (m:= .jal .x0 0x14#64) rfl,Micro.exec,pc]
 rfl
end A156.VerifyWalk.Merkle
end
section
namespace A156.VerifyWalk.Merkle
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.VerifyWalk.Ring (Safe)
open A156.Trace
variable {s : MachineState}
shrincs_block tipStartCode:=pathRun {} verifyImage 0x3258 3 0x3250 ptrInit
def tipStart (s : MachineState):=tipStartCode.res.toState s
theorem tipStart_steps (pc : s.pc=0x3250) (f : Pointers s) :
  Steps verifyImage s 2 2 (tipStart s) :=
 ptr_steps tipStartCode pc f (by change Oblig.all s [];trivial)
shrincs_block tipTopCode:=pathRun {} verifyImage 0x3278 8 0x325c ptrInit
def tipTop (s : MachineState):=tipTopCode.res.toState s
theorem tipTop_steps (pc : s.pc=0x325c) (f : Pointers s) :
  Steps verifyImage s 7 7 (tipTop s) :=
 ptr_steps tipTopCode pc f (by change Oblig.all s [];trivial)
shrincs_block tipLowCode:=pathRun {} verifyImage 0x3288 4 0x327c ptrInit
def tipLow (s : MachineState):=tipLowCode.res.toState s
theorem tipLow_steps (pc : s.pc=0x327c) (f : Pointers s) :
  Steps verifyImage s 3 3 (tipLow s) :=
 ptr_steps tipLowCode pc f (by change Oblig.all s [];trivial)
theorem tipLow_safe (s : MachineState) : Safe s (tipLow s):=fun _ _=>rfl
shrincs_block tipRemCode:=pathRun {} verifyImage 0x3290 2 0x328c ptrInit
def tipRem (s : MachineState):=tipRemCode.res.toState s
theorem tipRem_steps (pc : s.pc=0x328c) (f : Pointers s) :
  Steps verifyImage s 1 1 (tipRem s) :=
 ptr_steps tipRemCode pc f (by change Oblig.all s [];trivial)
shrincs_block tipCrossCode:=pathRun {} verifyImage 0x32a8 5 0x3298 ptrInit
def tipCross (s : MachineState):=tipCrossCode.res.toState s
theorem tipCross_steps (pc : s.pc=0x3298) (f : Pointers s) :
  Steps verifyImage s 4 4 (tipCross s) :=
 ptr_steps tipCrossCode pc f (by change Oblig.all s [];trivial)
shrincs_block tipWidthCode:=pathRun {} verifyImage 0x32b4 4 0x32a8 ptrInit
def tipWidth (s : MachineState):=tipWidthCode.res.toState s
theorem tipWidth_steps (pc : s.pc=0x32a8) (f : Pointers s) :
  Steps verifyImage s 3 3 (tipWidth s) :=
 ptr_steps tipWidthCode pc f (by change Oblig.all s [];trivial)
shrincs_block tipHighCode:=pathRun {} verifyImage 0x32cc 6 0x32b8 ptrInit
def tipHigh (s : MachineState):=tipHighCode.res.toState s
theorem tipHigh_steps (pc : s.pc=0x32b8) (f : Pointers s) :
  Steps verifyImage s 5 5 (tipHigh s) :=
 ptr_steps tipHighCode pc f (by change Oblig.all s [];trivial)
shrincs_block tipHighRemCode:=pathRun {} verifyImage 0x32d4 2 0x32d0 ptrInit
def tipHighRem (s : MachineState):=tipHighRemCode.res.toState s
theorem tipHighRem_steps (pc : s.pc=0x32d0) (f : Pointers s) :
  Steps verifyImage s 1 1 (tipHighRem s) :=
 ptr_steps tipHighRemCode pc f (by change Oblig.all s [];trivial)
shrincs_block tipHighCrossCode:=pathRun {} verifyImage 0x32ec 5 0x32dc ptrInit
def tipHighCross (s : MachineState):=tipHighCrossCode.res.toState s
theorem tipHighCross_steps (pc : s.pc=0x32dc) (f : Pointers s) :
  Steps verifyImage s 4 4 (tipHighCross s) :=
 ptr_steps tipHighCrossCode pc f (by change Oblig.all s [];trivial)
end A156.VerifyWalk.Merkle
end
section
namespace A156.VerifyWalk.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.Trace
variable {s : MachineState}
theorem branch2444 (pc : s.pc=0x2444) {c : Prop} [Decidable c]
    (test : s.getReg .x15 ≠ s.getReg .x17 ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x251c else 0x2448)):=by
  have hf : fetch verifyImage s=some (.base (.BNE .x15 .x17 216)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .ne .x15 .x17 0xd8#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,bne_iff_ne,test]
  rfl
theorem branch254c (pc : s.pc=0x254c) :
  Steps verifyImage s 1 1 (s.setPC 0x2610):=by
 have hf : fetch verifyImage s=some (.base (.JAL .x0 196)):=by
  unfold fetch;rw [pc];rfl
 refine Steps.step hf ?_ (Steps.refl _)
 rw [classify_sound (m:= .jal .x0 0xc4#64) rfl,Micro.exec,pc]
 rfl
theorem branch260c (pc : s.pc=0x260c) {c : Prop} [Decidable c]
    (test : (!BitVec.ult (s.getReg .x8) (s.getReg .x15))=true ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x2458 else 0x2610)):=by
  have hf : fetch verifyImage s=some (.base (.BGEU .x8 .x15 7756)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .geu .x8 .x15 0xfffffffffffffe4c#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,test]
  rfl
theorem branch2624 (pc : s.pc=0x2624) {c : Prop} [Decidable c]
    (test : s.getReg .x5=s.getReg .x0 ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x263c else 0x2628)):=by
  have hf : fetch verifyImage s=some (.base (.BEQ .x5 .x0 24)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .eq .x5 .x0 0x18#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,beq_iff_eq,test]
  rfl
theorem branch2660 (pc : s.pc=0x2660) {c : Prop} [Decidable c]
    (test : s.getReg .x7=s.getReg .x0 ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x2678 else 0x2664)):=by
  have hf : fetch verifyImage s=some (.base (.BEQ .x7 .x0 24)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .eq .x7 .x0 0x18#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,beq_iff_eq,test]
  rfl
theorem branch26a4 (pc : s.pc=0x26a4) {c : Prop} [Decidable c]
    (test : s.getReg .x15 ≠ s.getReg .x0 ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x2550 else 0x26a8)):=by
  have hf : fetch verifyImage s=some (.base (.BNE .x15 .x0 7852)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .ne .x15 .x0 0xfffffffffffffeac#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,bne_iff_ne,test]
  rfl
theorem branch26b8 (pc : s.pc=0x26b8) :
  Steps verifyImage s 1 1 (s.setPC 0x2558):=by
 have hf : fetch verifyImage s=some (.base (.JAL .x0 2096800)):=by
  unfold fetch;rw [pc];rfl
 refine Steps.step hf ?_ (Steps.refl _)
 rw [classify_sound (m:= .jal .x0 0xfffffffffffffea0#64) rfl,Micro.exec,pc]
 rfl
theorem branch248c (pc : s.pc=0x248c) {c : Prop} [Decidable c]
    (test : s.getReg .x6=s.getReg .x0 ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x24a4 else 0x2490)):=by
  have hf : fetch verifyImage s=some (.base (.BEQ .x6 .x0 24)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .eq .x6 .x0 0x18#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,beq_iff_eq,test]
  rfl
theorem branch24bc (pc : s.pc=0x24bc) {c : Prop} [Decidable c]
    (test : s.getReg .x7=s.getReg .x0 ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x24d4 else 0x24c0)):=by
  have hf : fetch verifyImage s=some (.base (.BEQ .x7 .x0 24)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .eq .x7 .x0 0x18#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,beq_iff_eq,test]
  rfl
theorem branch250c (pc : s.pc=0x250c) {c : Prop} [Decidable c]
    (test : s.getReg .x17=s.getReg .x0 ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x26bc else 0x2510)):=by
  have hf : fetch verifyImage s=some (.base (.BEQ .x17 .x0 432)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .eq .x17 .x0 0x1b0#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,beq_iff_eq,test]
  rfl
theorem branch2518 (pc : s.pc=0x2518) :
  Steps verifyImage s 1 1 (s.setPC 0x26cc):=by
 have hf : fetch verifyImage s=some (.base (.JAL .x0 436)):=by
  unfold fetch;rw [pc];rfl
 refine Steps.step hf ?_ (Steps.refl _)
 rw [classify_sound (m:= .jal .x0 0x1b4#64) rfl,Micro.exec,pc]
 rfl
end A156.VerifyWalk.Owner
end
section
namespace A156.VerifyWalk.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.VerifyWalk.Ring (Safe)
open A156.Trace
variable {s : MachineState}
shrincs_block lastRCode:=pathRun {} verifyImage 0x2518 3 0x2510 ptrInit
def lastR (s : MachineState):=lastRCode.res.toState s
theorem lastR_steps (pc : s.pc=0x2510) (f : Pointers s) :
  Steps verifyImage s 2 2 (lastR s) :=
 ptr_steps lastRCode pc f (by change Oblig.all s [];trivial)
shrincs_block lastLCode:=pathRun {} verifyImage 0x26cc 5 0x26bc ptrInit
def lastL (s : MachineState):=lastLCode.res.toState s
theorem lastL_steps (pc : s.pc=0x26bc) (f : Pointers s) :
  Steps verifyImage s 4 4 (lastL s) :=
 ptr_steps lastLCode pc f (by change Oblig.all s [];trivial)
shrincs_block finishCode:=pathRun {} verifyImage 0x2748 32 0x26cc ptrInit
def finish (s : MachineState):=finishCode.res.toState s
theorem finish_steps (pc : s.pc=0x26cc) (f : Pointers s) :
  Steps verifyImage s 31 31 (finish s) :=
 ptr_steps finishCode pc f (by change Oblig.all s [];trivial)
end A156.VerifyWalk.Owner
end
section
namespace A156.VerifyWalk.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.VerifyWalk.Ring (Safe)
open A156.Trace
variable {s : MachineState}
shrincs_block seekNonceCode:=pathRun {} verifyImage 0x238c 2 0x2388 ptrInit
def seekNonce (s : MachineState):=seekNonceCode.res.toState s
theorem seekNonce_steps (pc : s.pc=0x2388) (f : Pointers s) :
  Steps verifyImage s 1 1 (seekNonce s) :=
 ptr_steps seekNonceCode pc f (by change Oblig.all s [];trivial)
shrincs_block sendOCode:=pathRun {} verifyImage 0 27 0x2390 ptrInit
def sendO (s : MachineState):=sendOCode.res.toState s
theorem sendO_steps (pc : s.pc=0x2390) (f : Pointers s) :
   Steps verifyImage s 26 26 (sendO s)∧fetch verifyImage (sendO s)=some (.base .ECALL):=by
 have a:=pathRun_sound {} verifyImage 0 s _ _ _ _ sendOCode
   (by change ∀ o ∈ ([] : List Oblig),o.holds s; simp)
 rw [ptr_initial f pc] at a
 exact ⟨a.1,a.2.2 rfl⟩
theorem sendO_safe (s : MachineState) : Safe s (sendO s):=by
 intro a out
 apply memEval_frame
 intro p hp
 simp only [sendOCode.res,List.mem_cons,List.not_mem_nil,or_false] at hp
 rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp only [Addr.eval] <;> intro eq <;> rw [eq] at out <;> revert out <;> decide
shrincs_block getOCode:=pathRun {} verifyImage 0x2444 19 0x23fc ptrInit
def getO (s : MachineState):=getOCode.res.toState s
theorem getO_steps (pc : s.pc=0x23fc) (f : Pointers s) :
  Steps verifyImage s 18 24 (getO s) :=
 ptr_steps getOCode pc f (by change Oblig.all s [];trivial)
theorem getO_safe (s : MachineState) : Safe s (getO s):=fun _ _=>rfl
shrincs_block setupCode:=pathRun {} verifyImage 0x254c 13 0x251c ptrInit
def setup (s : MachineState):=setupCode.res.toState s
theorem setup_steps (pc : s.pc=0x251c) (f : Pointers s) :
  Steps verifyImage s 12 12 (setup s) :=
 ptr_steps setupCode pc f (by change Oblig.all s [];trivial)
end A156.VerifyWalk.Owner
end
section
namespace A156.VerifyWalk.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.VerifyWalk.Ring (Safe)
open A156.Trace
variable {s : MachineState}
shrincs_block lastWidthCode:=pathRun {} verifyImage 0x2464 4 0x2458 ptrInit
def lastWidth (s : MachineState):=lastWidthCode.res.toState s
theorem lastWidth_steps (pc : s.pc=0x2458) (f : Pointers s) :
  Steps verifyImage s 3 3 (lastWidth s) :=
 ptr_steps lastWidthCode pc f (by change Oblig.all s [];trivial)
theorem lastWidth_safe (s : MachineState) : Safe s (lastWidth s):=fun _ _=>rfl
shrincs_block lastLowCode:=pathRun {} verifyImage 0x2480 7 0x2468 ptrInit
def lastLow (s : MachineState):=lastLowCode.res.toState s
theorem lastLow_steps (pc : s.pc=0x2468) (f : Pointers s) :
  Steps verifyImage s 6 6 (lastLow s) :=
 ptr_steps lastLowCode pc f (by change Oblig.all s [];trivial)
shrincs_block lastBitCode:=pathRun {} verifyImage 0x248c 3 0x2484 ptrInit
def lastBit (s : MachineState):=lastBitCode.res.toState s
theorem lastBit_steps (pc : s.pc=0x2484) (f : Pointers s) :
  Steps verifyImage s 2 2 (lastBit s) :=
 ptr_steps lastBitCode pc f (by change Oblig.all s [];trivial)
shrincs_block lastShiftCode:=pathRun {} verifyImage 0x24a4 5 0x2494 ptrInit
def lastShift (s : MachineState):=lastShiftCode.res.toState s
theorem lastShift_steps (pc : s.pc=0x2494) (f : Pointers s) :
  Steps verifyImage s 4 4 (lastShift s) :=
 ptr_steps lastShiftCode pc f (by change Oblig.all s [];trivial)
shrincs_block lastHighCode:=pathRun {} verifyImage 0x24b4 5 0x24a4 ptrInit
def lastHigh (s : MachineState):=lastHighCode.res.toState s
theorem lastHigh_steps (pc : s.pc=0x24a4) (f : Pointers s) :
  Steps verifyImage s 4 4 (lastHigh s) :=
 ptr_steps lastHighCode pc f (by change Oblig.all s [];trivial)
theorem lastHigh_safe (s : MachineState) : Safe s (lastHigh s):=fun _ _=>rfl
shrincs_block lastHBitCode:=pathRun {} verifyImage 0x24bc 2 0x24b8 ptrInit
def lastHBit (s : MachineState):=lastHBitCode.res.toState s
theorem lastHBit_steps (pc : s.pc=0x24b8) (f : Pointers s) :
  Steps verifyImage s 1 1 (lastHBit s) :=
 ptr_steps lastHBitCode pc f (by change Oblig.all s [];trivial)
shrincs_block lastHShiftCode:=pathRun {} verifyImage 0x24d4 5 0x24c4 ptrInit
def lastHShift (s : MachineState):=lastHShiftCode.res.toState s
theorem lastHShift_steps (pc : s.pc=0x24c4) (f : Pointers s) :
  Steps verifyImage s 4 4 (lastHShift s) :=
 ptr_steps lastHShiftCode pc f (by change Oblig.all s [];trivial)
shrincs_block lastJoinCode:=pathRun {} verifyImage 0x24f0 8 0x24d4 ptrInit
def lastJoin (s : MachineState):=lastJoinCode.res.toState s
theorem lastJoin_steps (pc : s.pc=0x24d4) (f : Pointers s) :
  Steps verifyImage s 7 7 (lastJoin s) :=
 ptr_steps lastJoinCode pc f (by change Oblig.all s [];trivial)
theorem lastJoin_safe (s : MachineState) : Safe s (lastJoin s):=fun _ _=>rfl
shrincs_block lastPackCode:=pathRun {} verifyImage 0x250c 7 0x24f4 ptrInit
def lastPack (s : MachineState):=lastPackCode.res.toState s
theorem lastPack_steps (pc : s.pc=0x24f4) (f : Pointers s) :
  Steps verifyImage s 6 6 (lastPack s) :=
 ptr_steps lastPackCode pc f (by change Oblig.all s [];trivial)
end A156.VerifyWalk.Owner
end
section
namespace A156.VerifyWalk.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.VerifyWalk.Ring (Safe)
open A156.Trace
variable {s : MachineState}
shrincs_block rightOCode:=pathRun {} verifyImage 0x2558 3 0x2550 ptrInit
def rightO (s : MachineState):=rightOCode.res.toState s
theorem rightO_steps (pc : s.pc=0x2550) (f : Pointers s) :
  Steps verifyImage s 2 2 (rightO s) :=
 ptr_steps rightOCode pc f (by change Oblig.all s [];trivial)
shrincs_block sendPCode:=pathRun {} verifyImage 0 24 0x2558 ptrInit
def sendP (s : MachineState):=sendPCode.res.toState s
theorem sendP_steps (pc : s.pc=0x2558) (f : Pointers s) :
   Steps verifyImage s 23 23 (sendP s)∧fetch verifyImage (sendP s)=some (.base .ECALL):=by
 have a:=pathRun_sound {} verifyImage 0 s _ _ _ _ sendPCode
   (by change ∀ o ∈ ([] : List Oblig),o.holds s; simp)
 rw [ptr_initial f pc] at a
 exact ⟨a.1,a.2.2 rfl⟩
theorem sendP_safe (s : MachineState) : Safe s (sendP s):=by
 intro a out
 apply memEval_frame
 intro p hp
 simp only [sendPCode.res,List.mem_cons,List.not_mem_nil,or_false] at hp
 rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp only [Addr.eval] <;> intro eq <;> rw [eq] at out <;> revert out <;> decide
shrincs_block getPCode:=pathRun {} verifyImage 0x260c 22 0x25b8 ptrInit
def getP (s : MachineState):=getPCode.res.toState s
theorem getP_steps (pc : s.pc=0x25b8) (f : Pointers s) :
  Steps verifyImage s 21 27 (getP s) :=
 ptr_steps getPCode pc f (by change Oblig.all s [];trivial)
theorem getP_safe (s : MachineState) : Safe s (getP s):=fun _ _=>rfl
shrincs_block leftOCode:=pathRun {} verifyImage 0x26b8 5 0x26a8 ptrInit
def leftO (s : MachineState):=leftOCode.res.toState s
theorem leftO_steps (pc : s.pc=0x26a8) (f : Pointers s) :
  Steps verifyImage s 4 4 (leftO s) :=
 ptr_steps leftOCode pc f (by change Oblig.all s [];trivial)
end A156.VerifyWalk.Owner
end
section
namespace A156.VerifyWalk.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.VerifyWalk.Ring (Safe)
open A156.Trace
variable {s : MachineState}
shrincs_block lowAdrCode:=pathRun {} verifyImage 0x261c 4 0x2610 ptrInit
def lowAdr (s : MachineState):=lowAdrCode.res.toState s
theorem lowAdr_steps (pc : s.pc=0x2610) (f : Pointers s) :
  Steps verifyImage s 3 3 (lowAdr s) :=
 ptr_steps lowAdrCode pc f (by change Oblig.all s [];trivial)
theorem lowAdr_safe (s : MachineState) : Safe s (lowAdr s):=fun _ _=>rfl
shrincs_block lowBitCode:=pathRun {} verifyImage 0x2624 2 0x2620 ptrInit
def lowBit (s : MachineState):=lowBitCode.res.toState s
theorem lowBit_steps (pc : s.pc=0x2620) (f : Pointers s) :
  Steps verifyImage s 1 1 (lowBit s) :=
 ptr_steps lowBitCode pc f (by change Oblig.all s [];trivial)
shrincs_block lowShiftCode:=pathRun {} verifyImage 0x263c 5 0x262c ptrInit
def lowShift (s : MachineState):=lowShiftCode.res.toState s
theorem lowShift_steps (pc : s.pc=0x262c) (f : Pointers s) :
  Steps verifyImage s 4 4 (lowShift s) :=
 ptr_steps lowShiftCode pc f (by change Oblig.all s [];trivial)
shrincs_block widthAdrCode:=pathRun {} verifyImage 0x2640 2 0x263c ptrInit
def widthAdr (s : MachineState):=widthAdrCode.res.toState s
theorem widthAdr_steps (pc : s.pc=0x263c) (f : Pointers s) :
  Steps verifyImage s 1 1 (widthAdr s) :=
 ptr_steps widthAdrCode pc f (by change Oblig.all s [];trivial)
theorem widthAdr_safe (s : MachineState) : Safe s (widthAdr s):=fun _ _=>rfl
shrincs_block highAdrCode:=pathRun {} verifyImage 0x2658 6 0x2644 ptrInit
def highAdr (s : MachineState):=highAdrCode.res.toState s
theorem highAdr_steps (pc : s.pc=0x2644) (f : Pointers s) :
  Steps verifyImage s 5 5 (highAdr s) :=
 ptr_steps highAdrCode pc f (by change Oblig.all s [];trivial)
shrincs_block highBitOCode:=pathRun {} verifyImage 0x2660 2 0x265c ptrInit
def highBitO (s : MachineState):=highBitOCode.res.toState s
theorem highBitO_steps (pc : s.pc=0x265c) (f : Pointers s) :
  Steps verifyImage s 1 1 (highBitO s) :=
 ptr_steps highBitOCode pc f (by change Oblig.all s [];trivial)
shrincs_block highShiftCode:=pathRun {} verifyImage 0x2678 5 0x2668 ptrInit
def highShift (s : MachineState):=highShiftCode.res.toState s
theorem highShift_steps (pc : s.pc=0x2668) (f : Pointers s) :
  Steps verifyImage s 4 4 (highShift s) :=
 ptr_steps highShiftCode pc f (by change Oblig.all s [];trivial)
shrincs_block joinLCode:=pathRun {} verifyImage 0x2688 5 0x2678 ptrInit
def joinL (s : MachineState):=joinLCode.res.toState s
theorem joinL_steps (pc : s.pc=0x2678) (f : Pointers s) :
  Steps verifyImage s 4 4 (joinL s) :=
 ptr_steps joinLCode pc f (by change Oblig.all s [];trivial)
theorem joinL_safe (s : MachineState) : Safe s (joinL s):=fun _ _=>rfl
shrincs_block joinHCode:=pathRun {} verifyImage 0x26a4 7 0x268c ptrInit
def joinH (s : MachineState):=joinHCode.res.toState s
theorem joinH_steps (pc : s.pc=0x268c) (f : Pointers s) :
  Steps verifyImage s 6 6 (joinH s) :=
 ptr_steps joinHCode pc f (by change Oblig.all s [];trivial)
end A156.VerifyWalk.Owner
end
section
namespace A156.VerifyWalk.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.Trace
def atWidth (a b : Route156.Flag) (j : Nat):=424 + 36*(2*a.val+b.val) + j
theorem table_exact : ∀ a b : Route156.Flag,∀ j : Fin 6,j.val < 4+a.val+b.val→
  let loc:=atWidth a b j.val
  (extractByte (bytesToWordLE ((verifyImage.data.drop (8*(loc/8))).take 8)) (loc%8)).toNat =
   Route156.matched a b j.val:=by
 decide +kernel
def off (a b : Route156.Flag):=R1R2.Wire.offset (Route156.sent a b)
theorem offsets_exact : ∀ a b : Route156.Flag,∀ j : Fin 6,j.val < 4+a.val+b.val→
  let k:=off a b j.val
  let m:=Route156.matched a b j.val
  k ≤ 575∧m ≤ k∧(k%64=0 ↔ j.val=0)∧((k+(64-m))%64=0 ↔ j.val=0):=by
 decide +kernel
end A156.VerifyWalk.Owner
end

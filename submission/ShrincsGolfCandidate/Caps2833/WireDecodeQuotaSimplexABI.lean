import ShrincsGolfCandidate.Caps2833.WireQuotaABI
import ShrincsGolfCandidate.Caps2833.WireHighGroups
import ShrincsGolfCandidate.Caps2833.WireTables
import ShrincsGolfCandidate.Caps2833.WireBucketPass
import ShrincsGolfCandidate.Caps2833.WireBucketLane
import ShrincsGolfCandidate.Caps2833.WireDecodeQuotaProof.Body00

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WireQuotaSimplex
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

abbrev word (n:Nat) : Word := .ofNat 64 n

def writes (p:Nat) : List (Nat×Nat) := [(p+120,p+136),(0x1c1078,0x1c1098)]

structure Input (p n:Nat)(r:Bool)(rem:Fin 4→Nat)(s:MachineState) : Prop where
  lower:0xb00000≤p
  upper:p≤0xe00000
  align:p%8=0
  pc:s.pc=0x2610#64
  stack:s.getReg .x2=word p
  out:s.getReg .x11=0x1c1068#64
  table:s.getReg .x13=word (0xffc514+16*routeN r)
  small:n<2^32
  rank:s.getWord32 (word (p+40))=.ofNat 32 n
  tableWords:∀i:Fin 4,s.getWord32 (word (0xffc514+16*routeN r+4*i.val))=.ofNat 32 (bucket r i.val)
  remainders:∀i:Fin 4,s.getWord32 (word (p+136+4*i.val))=.ofNat 32 (rem i)
  limited:∀i:Fin 4,rem i<bucket r i.val

def accepted (t:MachineState)(r:Bool)(n:Nat)(rem:Fin 4→Nat) : Prop :=
  t.pc=0x27b4#64 ∧ t.getReg .x12=0 ∧ t.getReg .x11=0x1c1068#64 ∧
  ∀i:Fin 4,t.getMem (word (0x1c1078+8*i.val))=word (rem i+bucket r i.val*four (Simplex.decode4 n) i.val)

def Run (budget:Nat) := ∀(p n:Nat)(r:Bool)(rem:Fin 4→Nat)(s:MachineState), Input p n r rem s →
    ∃ (t:MachineState) (k c:Nat), Steps verifyImage s k c t ∧ c≤budget ∧
    (∀j∈[Reg.x2,.x3,.x4],t.getReg j=s.getReg j) ∧ MemEqOutside (writes p) s t ∧
    (if n<simplexRadix then accepted t r n rem else t.pc=0x228c#64)
end ShrincsGolfCandidate.Caps2833.WireQuotaSimplex
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeBuckets
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireLow WireHigh WireBank
open F5Caps2833.Wire F5Caps2833.Wire.RV F5Caps2833.Wire.Cost WireDecodeReads
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
set_option exponentiation.threshold 24000
abbrev word (n : Nat) : Word := .ofNat 64 n
def romSlot (r : Bool) (i : Nat) := word (0xffc514+16*routeN r+4*i)
abbrev table (r : Bool) (s : MachineState) := ∀ i : Fin 4,s.getWord32 (romSlot r i)=.ofNat 32 (bucket r i)
def baseValue (raw : Raw) (r : Bool) := after (WireQuota.tail raw) (qs r)
def maxV (r : Bool) := after (after (2^587-1) tail) (qs r)
def residual (r : Bool) (v i : Nat) := v / Radix.volume (bucket r) i
abbrev rems (r : Bool) (v : Nat) (i : Fin 4) := Radix.digit (bucket r) v i.val
def writes (p : Nat) : List (Nat×Nat) := [(p+40,p+120),(p+136,p+152)]
structure Input (p v : Nat) (r : Bool) (s : MachineState) : Prop where
  lower : 0xb00000≤p
  upper : p≤0xe00000
  align : p%8=0
  pc : s.pc=0x251c#64
  stack : s.getReg .x2=word p
  out : s.getReg .x11=0x1c1068#64
  before : s.getReg .x12=word (p+36)
  width : s.getReg .x16=word (limbs v)
  route : s.getReg .x17=word (16*routeN r)
  hdr : s.getWord32 (WireBank.slot (p+40) 19)=.ofNat 32 (limbs v)
  bank : BankAt s (p+40) 19 v
  bounded : v≤maxV r
  tables : table r s

def Run (budget : Nat) := ∀ (p v : Nat) (r : Bool) (s : MachineState), Input p v r s →
  ∃ (t : MachineState) (n c : Nat), Steps verifyImage s n c t ∧ c≤budget ∧
     (∀ j∈[Reg.x2,.x3,.x4,.x11],t.getReg j=s.getReg j) ∧ MemEqOutside (writes p) s t ∧
     WireQuotaSimplex.Input p (after v (bs r)) r (rems r v) t

theorem small_input (raw : Raw) (r : Bool) : baseValue raw r≤maxV r := by
  apply after_mono
  rw [WireQuota.tail_raw,←tail_remainder]
  apply after_mono
  have H : readPlane raw 9<2^587 := Radix.digit_lt widths _ 9 (by decide)
  omega

theorem table_rom {s : MachineState} (ro : constantsAt verifyImage s) (r : Bool) : table r s := by
  have h : Verify.Initial.ReadOnly s := by
    intro i hi
    have H : i<verifyData.length := by simpa only [verifyData_length] using hi
    have E:=ro i H
    change s.getByte (.ofNat 64 (dataBase verifyImage)+BitVec.ofNat 64 i)=verifyData.getD i 0 at E
    rw [verify_dataBase] at E;exact E
  intro i
  have val:=(qtables h r i).2.1
  have addr : Verify.Parameters.address (424916+4*qIndex r i)=romSlot r i := by cases r <;> fin_cases i <;> rfl
  rw [addr] at val
  rw [←val,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem model (r : Bool) : List.ofFn (fun i : Fin 4=>bucket r i.val)=bs r := by cases r <;> rfl
theorem max_width (r : Bool) : limbs (maxV r)=3 ∧ charge (maxV r) (bs r)=10 ∧
    after (maxV r) (bs r)<2^32 ∧ maxV r<2^(32*3) := by cases r <;> decide +kernel
theorem final_bound (r : Bool) (v : Nat) (bound : v≤maxV r) : after v (bs r)<2^32 :=
  (after_mono (bs r) bound).trans_lt (max_width r).2.2.1
theorem exact_rank_max (r : Bool) : after (maxV r) (bs r)=if r then 48520503 else 48519693 := by cases r <;> decide +kernel
#print axioms table_rom
#print axioms final_bound
#print axioms exact_rank_max
end ShrincsGolfCandidate.Caps2833.WireDecodeBuckets
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeBuckets.Code
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
def startWords : List (BitVec 32) := [0x713#32,0x8810793#32,0x400293#32,0xffa517#32,0xfec50693#32,0x11686b3#32,0x2810893#32,0x80393#32,0x1c0006f#32]
theorem startAt : CodeAt verifyImage 0x251c#64 startWords := Verify.Code.codeAt 1351 _ (by decide) (by decide +kernel)
shrincs_block startSym := symRun {} startWords 0x251c#64 9
abbrev start (s : MachineState) := startSym.res.toState s
theorem start_steps (s : MachineState) (p : s.pc=0x251c#64) : Steps verifyImage s 9 9 (start s) := symRun_sound startSym startAt s p (by trivial)
def testWords : List (BitVec 32) := [0x3851b#32,0x271313#32,0x8050863#32]
theorem testAt : CodeAt verifyImage 0x2558#64 testWords := Verify.Code.codeAt 1366 _ (by decide) (by decide +kernel)
shrincs_block testSym := symRun {} testWords 0x2558#64 3
abbrev test (s : MachineState) := testSym.res.toState s
theorem test_steps (s : MachineState) (p : s.pc=0x2558#64) : Steps verifyImage s 3 3 (test s) := symRun_sound testSym testAt s p (by trivial)
def denWords : List (BitVec 32) := [0x513#32,0x668833#32]
theorem denAt : CodeAt verifyImage 0x2564#64 denWords := Verify.Code.codeAt 1369 _ (by decide) (by decide +kernel)
shrincs_block denSym := symRun {} denWords 0x2564#64 2
abbrev den (s : MachineState) := denSym.res.toState s
theorem den_steps (s : MachineState) (p : s.pc=0x2564#64) : Steps verifyImage s 2 2 (den s) := symRun_sound denSym denAt s p (by trivial)
def ptrWords : List (BitVec 32) := [0x2039393#32,0x1e3d393#32,0x7603b3#32]
theorem ptrAt : CodeAt verifyImage 0x2570#64 ptrWords := Verify.Code.codeAt 1372 _ (by decide) (by decide +kernel)
shrincs_block ptrSym := symRun {} ptrWords 0x2570#64 3
abbrev ptr (s : MachineState) := ptrSym.res.toState s
theorem ptr_steps (s : MachineState) (p : s.pc=0x2570#64) : Steps verifyImage s 3 3 (ptr s) := symRun_sound ptrSym ptrAt s p (by trivial)
def emptyWords : List (BitVec 32) := [0x393#32]
theorem emptyAt : CodeAt verifyImage 0x25f0#64 emptyWords := Verify.Code.codeAt 1404 _ (by decide) (by decide +kernel)
shrincs_block emptySym := symRun {} emptyWords 0x25f0#64 1
abbrev empty (s : MachineState) := emptySym.res.toState s
theorem empty_steps (s : MachineState) (p : s.pc=0x25f0#64) : Steps verifyImage s 1 1 (empty s) := symRun_sound emptySym emptyAt s p (by trivial)
def addEWords : List (BitVec 32) := [0x678333#32,0x170713#32]
theorem addEAt : CodeAt verifyImage 0x2548#64 addEWords := Verify.Code.codeAt 1362 _ (by decide) (by decide +kernel)
shrincs_block addESym := symRun {} addEWords 0x2548#64 2
abbrev addE (s : MachineState) := addESym.res.toState s
theorem addE_steps (s : MachineState) (p : s.pc=0x2548#64) : Steps verifyImage s 2 2 (addE s) := symRun_sound addESym addEAt s p (by trivial)
def addNWords : List (BitVec 32) := [0x678333#32,0x170713#32]
theorem addNAt : CodeAt verifyImage 0x25f4#64 addNWords := Verify.Code.codeAt 1405 _ (by decide) (by decide +kernel)
shrincs_block addNSym := symRun {} addNWords 0x25f4#64 2
abbrev addN (s : MachineState) := addNSym.res.toState s
theorem addN_steps (s : MachineState) (p : s.pc=0x25f4#64) : Steps verifyImage s 2 2 (addN s) := symRun_sound addNSym addNAt s p (by trivial)
def nextEWords : List (BitVec 32) := [0xa570e63#32]
theorem nextEAt : CodeAt verifyImage 0x2554#64 nextEWords := Verify.Code.codeAt 1365 _ (by decide) (by decide +kernel)
shrincs_block nextESym := symRun {} nextEWords 0x2554#64 1
abbrev nextE (s : MachineState) := nextESym.res.toState s
theorem nextE_steps (s : MachineState) (p : s.pc=0x2554#64) : Steps verifyImage s 1 1 (nextE s) := symRun_sound nextESym nextEAt s p (by trivial)
def nextNWords : List (BitVec 32) := [0xf4571ce3#32]
theorem nextNAt : CodeAt verifyImage 0x2600#64 nextNWords := Verify.Code.codeAt 1408 _ (by decide) (by decide +kernel)
shrincs_block nextNSym := symRun {} nextNWords 0x2600#64 1
abbrev nextN (s : MachineState) := nextNSym.res.toState s
theorem nextN_steps (s : MachineState) (p : s.pc=0x2600#64) : Steps verifyImage s 1 1 (nextN s) := symRun_sound nextNSym nextNAt s p (by trivial)
def finishWords : List (BitVec 32) := [0x8081b#32,0x100513#32,0xc90560e3#32]
theorem finishAt : CodeAt verifyImage 0x2604#64 finishWords := Verify.Code.codeAt 1409 _ (by decide) (by decide +kernel)
shrincs_block finishSym := symRun {} finishWords 0x2604#64 3
abbrev finish (s : MachineState) := finishSym.res.toState s
theorem finish_steps (s : MachineState) (p : s.pc=0x2604#64) : Steps verifyImage s 3 3 (finish s) := symRun_sound finishSym finishAt s p (by trivial)
def readDenWords : List (BitVec 32) := [0x86803#32]
theorem readDenAt : CodeAt verifyImage 0x256c#64 readDenWords := Verify.Code.codeAt 1371 _ (by decide) (by decide +kernel)
def writeEWords : List (BitVec 32) := [0xa32023#32]
theorem writeEAt : CodeAt verifyImage 0x2550#64 writeEWords := Verify.Code.codeAt 1364 _ (by decide) (by decide +kernel)
def writeNWords : List (BitVec 32) := [0xa32023#32]
theorem writeNAt : CodeAt verifyImage 0x25fc#64 writeNWords := Verify.Code.codeAt 1407 _ (by decide) (by decide +kernel)
#print axioms start_steps
#print axioms finish_steps
end ShrincsGolfCandidate.Caps2833.WireDecodeBuckets.Code
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeBuckets
open F5Caps2833.Wire F5Caps2833.Wire.RV F5Caps2833.Wire.Cost WireBank
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
theorem residual_zero (r : Bool) (v : Nat) : residual r v 0=v := by simp [residual,Radix.volume]
theorem residual_succ (r : Bool) (v : Nat) (i : Fin 4) :
    residual r v i.val / bucket r i.val=residual r v (i.val+1) := by
  cases r <;> fin_cases i <;> simp [residual,Radix.volume,bucket,Nat.div_div_eq_div_mul]
theorem rem_value (r : Bool) (v : Nat) (i : Fin 4) : residual r v i.val % bucket r i.val=rems r v i := by
  unfold rems residual;rw [digit_formula]
theorem final_value (r : Bool) (v : Nat) : residual r v 4=after v (bs r) := by
  have D : bs r=[bucket r 0,bucket r 1,bucket r 2,bucket r 3] := rfl
  rw [D];cases r <;> simp [residual,Radix.volume,bucket,after,Nat.div_div_eq_div_mul]
theorem divisor_range (r : Bool) (i : Fin 4) : 0<bucket r i.val ∧ bucket r i.val<2^32 := by
  cases r <;> fin_cases i <;> decide
theorem fits_width (r : Bool) (v : Nat) (hv : v≤maxV r) (i : Nat) :
    residual r v i<2^(32*limbs (residual r v i)) := by
  have H := trimmed_count (residual r v i) 3 (by decide)
    ((Nat.div_le_self _ _).trans_lt (hv.trans_lt (max_width r).2.2.2))
  simpa only [H.1] using H.2
def widthSupply (r : Bool) (i : Fin 4) := limbs (residual r (maxV r) i.val)
theorem width_le (r : Bool) (v : Nat) (hv : v≤maxV r) (i : Fin 4) :
    limbs (residual r v i.val)≤widthSupply r i :=
  limbsAux_mono (Nat.div_le_div_right hv) 19
theorem widthSupply_le (r : Bool) (i : Fin 4) : widthSupply r i≤3 := by cases r <;> fin_cases i <;> decide +kernel
theorem sumSupply (r : Bool) : widthSupply r 0 + widthSupply r 1 + widthSupply r 2 + widthSupply r 3=10 := by
  cases r <;> decide +kernel
theorem final_width (r : Bool) (v : Nat) (hv : v≤maxV r) : limbs (residual r v 4)≤1 := by
  rw [final_value]
  have lt:=final_bound r v hv
  exact (limbsAux_mono (by omega : after v (bs r)≤2^32-1) 19).trans (by decide +kernel)
#print axioms fits_width
#print axioms sumSupply
end ShrincsGolfCandidate.Caps2833.WireDecodeBuckets
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeBuckets
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireLow WireHigh WireBank
open F5Caps2833.Wire F5Caps2833.Wire.RV F5Caps2833.Wire.Cost WireDecodeReads
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

abbrev changing : List Reg := [.x6,.x7,.x10,.x14,.x16,.x28,.x29]
structure Fixed (p : Nat) (r : Bool) (s : MachineState) : Prop where
  stack : s.getReg .x2=word p
  four : s.getReg .x5=4#64
  out : s.getReg .x11=0x1c1068#64
  before : s.getReg .x12=word (p+36)
  tab : s.getReg .x13=romSlot r 0
  dst : s.getReg .x15=word (p+136)
  base : s.getReg .x17=word (p+40)
structure Loop (p v : Nat) (r : Bool) (i : Nat) (s : MachineState) : Prop where
  fixed : Fixed p r s
  pc : s.pc=(if i=4 then 0x2610#64 else 0x2558#64)
  idx : s.getReg .x14=word i
  width : s.getReg .x7=word (limbs (residual r v i))
  width16 : s.getReg .x16=word (limbs (residual r v i))
  head : s.getWord32 (WireBank.slot (p+40) 19)=.ofNat 32 (limbs (residual r v i))
  bank : BankAt s (p+40) 19 (residual r v i)
  rom : table r s
  stackRem : ∀ j : Fin 4, j.val < i → s.getWord32 (WireBank.slot (p+136) j.val)=.ofNat 32 (rems r v j)

theorem Fixed.forward {p : Nat} {r : Bool} {s t : MachineState} (f : Fixed p r s) (h : RegsPreserved changing s t) : Fixed p r t :=
  ⟨(h _ (by decide)).trans f.stack,(h _ (by decide)).trans f.four,(h _ (by decide)).trans f.out,
    (h _ (by decide)).trans f.before,(h _ (by decide)).trans f.tab,(h _ (by decide)).trans f.dst,(h _ (by decide)).trans f.base⟩

theorem entry {p v : Nat} {r : Bool} {s : MachineState} (h : Input p v r s) :
    Loop p v r 0 (Code.start s) ∧ (∀j∈[Reg.x2,.x3,.x4,.x11],(Code.start s).getReg j=s.getReg j) ∧
    ∀ a,(Code.start s).getMem a=s.getMem a := by
  refine ⟨⟨?_,rfl,rfl,?_,?_,?_,?_,h.tables,fun j hj=>by omega⟩,?_,fun _=>rfl⟩
  · refine ⟨h.stack,rfl,h.out,h.before,?_,?_,?_⟩
    · simp only [Code.start,Result.toState_getReg,Code.startSym.res,RegFile.get,E.eval,BinOp.eval,h.route]
      cases r <;> rfl
    · change s.getReg .x2+136#64=_
      rw [h.stack];unfold word;bv_omega
    · change s.getReg .x2+40#64=_
      rw [h.stack];unfold word;bv_omega
  · rw [residual_zero];exact h.width
  · rw [residual_zero];exact h.width
  · rw [residual_zero];exact h.hdr
  · rw [residual_zero];exact h.bank
  · intro j hj;rcases List.mem_cons.mp hj with rfl|hj
    · rfl
    rcases List.mem_cons.mp hj with rfl|hj
    · rfl
    rcases List.mem_cons.mp hj with rfl|hj
    · rfl
    rcases List.mem_singleton.mp hj with rfl;rfl

theorem test (s : MachineState) (i : Fin 4) (k : Fin 20) (idx : s.getReg .x14=word i.val)
    (cnt : s.getReg .x7=word k.val) :
    (Code.test s).pc=(if k.val=0 then 0x25f0#64 else 0x2564#64) ∧
    (Code.test s).getReg .x6=word (4*i.val) ∧ (Code.test s).getReg .x10=word k.val ∧
    RegsPreserved [.x6,.x10] s (Code.test s) ∧ ∀a,(Code.test s).getMem a=s.getMem a := by
  refine ⟨?_,?_,?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  · change (if (wordResult .add ((s.getReg .x7).truncate 32) 0#32).signExtend 64==0#64 then _ else _)=_
    rw [cnt];fin_cases k <;> rfl
  · change s.getReg .x14 <<< 2=_
    rw [idx];fin_cases i <;> rfl
  · change (wordResult .add ((s.getReg .x7).truncate 32) 0#32).signExtend 64=_
    rw [cnt];fin_cases k <;> rfl

theorem denom (s : MachineState) (p : Nat) (r : Bool) (i : Fin 4) (k : Fin 20)
    (pc : s.pc=0x2564#64) (base : s.getReg .x13=romSlot r 0) (offset : s.getReg .x6=word (4*i.val))
    (before : s.getReg .x12=word (p+36)) (cnt : s.getReg .x7=word k.val) (rom : table r s) :
    ∃ t,Steps verifyImage s 6 6 t ∧ t.pc=0x257c#64 ∧ t.getReg .x10=0#64 ∧ t.getReg .x16=word (bucket r i.val) ∧
      t.getReg .x7=cursor (p+40) k.val ∧ RegsPreserved [.x7,.x10,.x16] s t ∧ ∀a,t.getMem a=s.getMem a := by
  let u:=Code.den s
  have addr : u.getReg .x16=romSlot r i.val := by
    change s.getReg .x13+s.getReg .x6=_
    rw [base,offset];cases r <;> fin_cases i <;> rfl
  let x:=(u.setReg .x16 ((u.getWord32 (romSlot r i.val)).zeroExtend 64)).setPC 0x2570
  have f : fetch verifyImage u=some (.base (.LWU .x16 .x16 0)) := (Code.readDenAt.fetch u rfl).trans rfl
  have dx : Steps verifyImage u 1 1 x := by
    apply (Steps.step f ?_ (Steps.refl _)).of_eq rfl (by decide)
    rw [classify_sound (show classify (.base (.LWU .x16 .x16 0))=some (.load .wu .x16 .x16 0) from rfl)]
    have V : accessValid (romSlot r i.val) 4=true := by cases r <;> fin_cases i <;> decide
    simp only [Micro.exec,LoadKind.width,addr,LoadKind.read]
    rw [show romSlot r i.val+0=romSlot r i.val by bv_omega,V]
    rfl
  refine ⟨_,((Code.den_steps s pc).trans dx).trans (Code.ptr_steps x rfl),rfl,rfl,?_,?_,?_,fun _=>rfl⟩
  · change (s.getWord32 (romSlot r i.val)).zeroExtend 64=_
    rw [rom];cases r <;> fin_cases i <;> rfl
  · change s.getReg .x12+((s.getReg .x7<<<32)>>>30)=_
    rw [before,cnt]
    have sh : (word k.val<<<32)>>>30=word (4*k.val) := by fin_cases k <;> rfl
    rw [sh];unfold word cursor;rw [show p+40-4=p+36 by omega];bv_omega
  · intro j hj;cases j <;> first | exact (hj (by decide)).elim | rfl
#print axioms entry
#print axioms denom
end ShrincsGolfCandidate.Caps2833.WireDecodeBuckets
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeBuckets
open F5Caps2833.Wire F5Caps2833.Wire.RV F5Caps2833.Wire.Cost WireBank
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option exponentiation.threshold 24000

theorem after_quotient (n : Nat) (ds : List Nat) : after n ds=n/ds.prod := by
  induction ds generalizing n with
  | nil => simp [after]
  | cons a xs ih => rw [after,ih,List.prod_cons,Nat.div_div_eq_div_mul]

theorem tail_product (r : Bool) (i : Fin 4) :
    Radix.volume (tailRad r) (33+i.val)=(radix^29*(qs r).prod)*Radix.volume (bucket r) i.val ∧
       tailRad r (33+i.val)=bucket r i.val := by cases r <;> fin_cases i <;> decide +kernel

theorem digit_agree (r : Bool) (raw : Raw) (i : Fin 4) :
    rems r (baseValue raw r) i=Radix.digit (tailRad r) (readPlane raw 9) (33+i.val) := by
  unfold rems baseValue
  simp only [WireQuota.tail_raw,after_quotient,digit_formula,Nat.div_div_eq_div_mul,(tail_product r i).1,(tail_product r i).2]

theorem rank_agree (r : Bool) (raw : Raw) :
    after (baseValue raw r) (bs r)=readPlane raw 9/Radix.volume (tailRad r) 37 := by
  have E : Radix.volume (tailRad r) 37=(radix^29*(qs r).prod)*(bs r).prod := by cases r <;> decide +kernel
  simp only [baseValue,WireQuota.tail_raw,after_quotient,Nat.div_div_eq_div_mul,E]

theorem fits_agree (r : Bool) (raw : Raw) :
    after (baseValue raw r) (bs r)<simplexRadix ↔ readPlane raw 9<Radix.volume (tailRad r) 38 := by
  have lo : 0<Radix.volume (tailRad r) 37 := by cases r <;> decide +kernel
  have E : Radix.volume (tailRad r) 38=simplexRadix*Radix.volume (tailRad r) 37 := by cases r <;> decide +kernel
  rw [E,rank_agree,Nat.div_lt_iff_lt_mul lo]

theorem counter_agree (r : Bool) (raw : Raw) (i : Fin 4) (good : after (baseValue raw r) (bs r)<simplexRadix) :
    rems r (baseValue raw r) i + bucket r i.val * four (Simplex.decode4 (after (baseValue raw r) (bs r))) i.val=
      (assemble r (readPlane raw)).counters i := by
  have E : tailRad r 37=simplexRadix := by cases r <;> rfl
  change _=Radix.digit (tailRad r) (readPlane raw 9) (33+i.val) + bucket r i.val *
    four (Simplex.decode4 (Radix.digit (tailRad r) (readPlane raw 9) 37)) i.val
  rw [digit_agree,digit_formula (tailRad r) _ 37,E,←rank_agree,Nat.mod_eq_of_lt good]
#print axioms fits_agree
#print axioms counter_agree
end ShrincsGolfCandidate.Caps2833.WireDecodeBuckets
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeBuckets
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireLow WireHigh WireBank
open F5Caps2833.Wire F5Caps2833.Wire.RV F5Caps2833.Wire.Cost WireDecodeReads
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
abbrev popChanges : List Reg := [.x6,.x7,.x10,.x16,.x28,.x29]
theorem pop (p v : Nat) (r : Bool) (i : Fin 4) (s : MachineState) (align : p%8=0) (room : p≤0xe00000)
    (bound : v≤maxV r) (inv : Loop p v r i.val s) :
    let k:=limbs (residual r v i.val)
    let j:=limbs (residual r v (i.val+1))
    ∃ (e : Bool) (t : MachineState) (n c : Nat), Steps verifyImage s n c t ∧ c≤29+15*k+8*(k-j) ∧
       t.pc=(if e then 0x2548#64 else 0x25f4#64) ∧ t.getReg .x6=word (4*i.val) ∧ t.getReg .x10=word (rems r v i) ∧
       t.getReg .x7=word j ∧ t.getReg .x16=word j ∧ t.getWord32 (WireBank.slot (p+40) 19)=.ofNat 32 j ∧
       BankAt t (p+40) 19 (residual r v (i.val+1)) ∧ RegsPreserved popChanges s t ∧ MemEqOutside [(p+40,p+120)] s t := by
  intro k j
  let value:=residual r v i.val
  let d:=bucket r i.val
  have fit : value<2^(32*k) := fits_width r v bound i.val
  have cap : k≤3 := (width_le r v bound i).trans (widthSupply_le r i)
  have dp : 0<d := (divisor_range r i).1
  have ds : d<2^32 := (divisor_range r i).2
  have div : value/d=residual r v (i.val+1) := residual_succ r v i
  have rem : value%d=rems r v i := rem_value r v i
  have norm : trim (value/d) k=j := (trimmed_count _ _ (by omega) ((Nat.div_le_self _ _).trans_lt fit)).1.trans (congrArg limbs div)
  have pp : s.pc=0x2558#64 := inv.pc.trans (if_neg i.isLt.ne)
  let u:=Code.test s
  have ⟨entry,off,ct,ur,um⟩:=test s i ⟨k,by omega⟩ inv.idx inv.width
  have su:=Code.test_steps s pp
  by_cases zero : k=0
  · have vz : value=0 := (WireHighCtx.limbs_zero value).mp zero
    have qz : residual r v (i.val+1)=0 := by rw [←div,vz,Nat.zero_div]
    have jz : j=0 := by change limbs _=0;exact (WireHighCtx.limbs_zero _).mpr qz
    have rz : rems r v i=0 := by rw [←rem,vz,Nat.zero_mod]
    have up : u.pc=0x25f0#64 := entry.trans (if_pos zero)
    let t:=Code.empty u
    refine ⟨false,t,4,4,su.trans (Code.empty_steps u up),by omega,rfl,off,?_,?_,?_,?_,?_,?_,fun a _=>rfl⟩
    · change u.getReg .x10=_;rw [rz,←zero];exact ct
    · rw [jz];rfl
    · rw [jz,←zero];exact inv.width16
    · rw [jz,←zero];exact inv.head
    · rw [qz,←vz];exact inv.bank
    · intro reg h;cases reg <;> first | exact (h (by decide)).elim | rfl
  · have up : u.pc=0x2564#64 := entry.trans (if_neg zero)
    obtain ⟨x,ux,xp,carry,den,ptr,xr,xm⟩:=denom u p r i ⟨k,by omega⟩ up ((ur _ (by decide)).trans inv.fixed.tab) off
      ((ur _ (by decide)).trans inv.fixed.before) ((ur _ (by decide)).trans inv.width)
      (fun l=>(getWord32_congr _ _ um _).trans (inv.rom l))
    have rx (reg : Reg) (h : reg∉popChanges) : x.getReg reg=s.getReg reg :=
      (xr _ (by cases reg <;> first | decide | exact (h (by decide)).elim)).trans
        (ur _ (by cases reg <;> first | decide | exact (h (by decide)).elim))
    have mx (a) : x.getMem a=s.getMem a := (xm a).trans (um a)
    have B : BankAt x (p+40) 19 value := fun l hl=>(getWord32_congr _ _ mx _).trans (inv.bank l hl)
    have ca : remAbove value d k=0 := by unfold remAbove;rw [Nat.div_eq_of_lt fit,Nat.zero_mod]
    obtain ⟨y,xy,yp,ry,byq,hd,yr,ym⟩:=bucket_pass_header (p+40) 19 value d (by omega) (by omega) (by omega) (by decide) dp ds k (by omega) x
      (by rw [if_neg zero];exact xp) (by rw [rx _ (by decide),inv.fixed.before];unfold word;rw [show p+40-4=p+36 by omega]) ptr
      (by rw [ca];exact carry) den (mixed_start x (p+40) 19 k value d fit B)
    have yreg (reg : Reg) (h : reg∉popChanges) : y.getReg reg=s.getReg reg :=
      (yr _ (by cases reg <;> first | decide | exact (h (by decide)).elim)).trans (rx _ h)
    have sh : WireDrop.header y=WireBank.slot (p+40) 19 := by
      unfold WireDrop.header WireBank.slot;rw [yreg _ (by decide),inv.fixed.stack];unfold word;bv_omega
    have yh : y.getWord32 (WireBank.slot (p+40) 19)=.ofNat 32 k := hd.trans ((getWord32_congr _ _ mx _).trans inv.head)
    obtain ⟨t,c,yt,tc,ep,w7,w16,ht,bt,tr,tm⟩:=WireDrop.normalized .bucket (p+40) 19 (value/d) (by omega) (by omega)
      (by decide) k (by omega) y yp ((yreg Reg.x17 (by decide)).trans inv.fixed.base) sh yh byq
    rw [norm] at ep w7 w16 ht tc
    refine ⟨decide (j=0),t,_,_,((su.trans ux).trans xy).trans yt,by omega,ep,?_,?_,w7,w16,ht,div ▸ bt,?_,?_⟩
    · exact (tr _ (by decide)).trans ((yr _ (by decide)).trans ((xr _ (by decide)).trans off))
    · exact (tr _ (by decide)).trans (ry.trans (congrArg word rem))
    · intro reg h;exact (tr reg (by cases reg <;> first | decide | exact (h (by decide)).elim)).trans (yreg reg h)
    · intro a ha;exact (tm a ha).trans ((ym a ha).trans (mx a))
#print axioms pop
end ShrincsGolfCandidate.Caps2833.WireDecodeBuckets
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeBuckets
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireLow WireHigh WireBank
open F5Caps2833.Wire F5Caps2833.Wire.RV F5Caps2833.Wire.Cost WireDecodeReads
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 8192
def stored (e : Bool) (s : MachineState) := if e then Code.addE s else Code.addN s
def branchState (e : Bool) (s : MachineState) := if e then Code.nextE s else Code.nextN s
theorem commit (e : Bool) (p : Nat) (i : Fin 4) (rem : Nat) (s : MachineState) (al : p%8=0) (room : p≤0xe00000)
    (pc : s.pc=(if e then 0x2548#64 else 0x25f4#64)) (reg5 : s.getReg .x5=4#64)
    (offset : s.getReg .x6=word (4*i.val)) (digit : s.getReg .x10=word rem)
    (idx : s.getReg .x14=word i.val) (base : s.getReg .x15=word (p+136)) :
    ∃ t,Steps verifyImage s 4 4 t ∧ t.pc=(if i.val+1=4 then (if e then 0x2610#64 else 0x2604#64) else 0x2558#64) ∧
       t.getReg .x14=word (i.val+1) ∧ RegsPreserved [.x6,.x14] s t ∧
       ∀a,t.getMem a=(s.setWord32 (WireBank.slot (p+136) i.val) (.ofNat 32 rem)).getMem a := by
  let u:=stored e s
  have st : Steps verifyImage s 2 2 u := by cases e <;> first | exact Code.addE_steps s pc | exact Code.addN_steps s pc
  have addr : u.getReg .x6+0=WireBank.slot (p+136) i.val := by
    cases e <;> change (s.getReg .x15+s.getReg .x6)+0=_ <;> rw [base,offset] <;> unfold WireBank.slot word <;> bv_omega
  have hidx : u.getReg .x14=word (i.val+1) := by
    cases e <;> change s.getReg .x14+1#64=word (i.val+1) <;> rw [idx] <;> fin_cases i <;> rfl
  have hd : (u.getReg .x10).truncate 32=.ofNat 32 rem := by
    cases e <;> change (s.getReg .x10).truncate 32=_ <;> rw [digit] <;>
      exact BitVec.eq_of_toNat_eq (Nat.mod_mod_of_dvd _ (by decide : 2^32∣2^64))
  let v:=(u.setWord32 (WireBank.slot (p+136) i.val) (.ofNat 32 rem)).setPC (if e then 0x2554#64 else 0x2600#64)
  have valid : accessValid (u.getReg .x6+0#64) 4=true := addr ▸ scratch_valid (p+136) i.val (by omega) (by omega) (by omega)
  have store : Steps verifyImage u 1 1 v := by
    have hu : u.pc=(if e then 0x2550#64 else 0x25fc#64) := by cases e <;> rfl
    have f : fetch verifyImage u=some (.base (.SW .x6 .x10 0)) := by
      cases e
      · exact (Code.writeNAt.fetch _ hu).trans rfl
      · exact (Code.writeEAt.fetch _ hu).trans rfl
    have next : u.pc+4=(if e then 0x2554#64 else 0x2600#64) := by rw [hu];cases e <;> rfl
    have step:=WireOps.sw u _ .x6 .x10 0 _ (show classify (.base (.SW .x6 .x10 0))=some (.store .w .x6 .x10 0) from rfl) next valid
    rw [addr,hd] at step
    exact (Steps.step f step (Steps.refl _)).of_eq rfl (by decide)
  have branch : Steps verifyImage v 1 1 (branchState e v) := by
    cases e <;> first | exact Code.nextE_steps v rfl | exact Code.nextN_steps v rfl
  have v14 : v.getReg .x14=word (i.val+1) := hidx
  have v5 : v.getReg .x5=4#64 := by cases e <;> exact reg5
  refine ⟨_,(st.trans store).trans branch,?_,?_,?_,?_⟩
  · cases e
    · change (if (!(v.getReg .x14==v.getReg .x5)) then 0x2558#64 else 0x2604#64)=_
      rw [v14,v5];fin_cases i <;> rfl
    · change (if v.getReg .x14==v.getReg .x5 then 0x2610#64 else 0x2558#64)=_
      rw [v14,v5];fin_cases i <;> rfl
  · cases e <;> exact v14
  · intro j hj;cases e <;> cases j <;> first | exact (hj (by decide)).elim | rfl
  · intro a;cases e <;> rfl

theorem last_guard (s : MachineState) (k : Fin 2) (pc : s.pc=0x2604#64) (width : s.getReg .x16=word k.val) :
    (Code.finish s).pc=0x2610#64 ∧ (Code.finish s).getReg .x16=word k.val ∧
      RegsPreserved [.x10,.x16] s (Code.finish s) ∧ ∀a,(Code.finish s).getMem a=s.getMem a := by
  refine ⟨?_,?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  · change (if BitVec.ult 1#64 ((wordResult .add ((s.getReg .x16).truncate 32) 0#32).signExtend 64) then 0x228c#64 else 0x2610#64)=_
    rw [width];fin_cases k <;> rfl
  · change (wordResult .add ((s.getReg .x16).truncate 32) 0#32).signExtend 64=_
    rw [width];fin_cases k <;> rfl

theorem exact_frame {p : Nat} (al : p%8=0) (room : p≤0xe00000) (i : Fin 4) (s : MachineState) (v : BitVec 32) :
    MemEqOutside [(p+136,p+152)] s (s.setWord32 (WireBank.slot (p+136) i.val) v) := by
  intro a ha
  unfold MachineState.setWord32
  apply MachineState.getMem_setMem_ne
  intro eq
  have E:=congrArg BitVec.toNat eq
  rw [alignToDword_toNat,WireBank.slot,scratchWord (p+136) i.val (by omega) (by omega)] at E
  have N:=ha (p+136,p+152) (by simp)
  simp only at N
  have I:=i.isLt
  omega
#print axioms commit
#print axioms last_guard
end ShrincsGolfCandidate.Caps2833.WireDecodeBuckets
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeBuckets
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireLow WireHigh WireBank
open F5Caps2833.Wire F5Caps2833.Wire.RV F5Caps2833.Wire.Cost WireDecodeReads
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
theorem either_frame {p : Nat} {s u t : MachineState} (f : MemEqOutside [(p+40,p+120)] s u)
    (g : MemEqOutside [(p+136,p+152)] u t) : MemEqOutside (writes p) s t := by
  intro a ha
  have H := ha (p+40,p+120) (by simp [writes])
  have G := ha (p+136,p+152) (by simp [writes])
  exact (g a (by intro x hx;rcases List.mem_singleton.mp hx with rfl;exact G)).trans
    (f a (by intro x hx;rcases List.mem_singleton.mp hx with rfl;exact H))

theorem bank_after {p : Nat} {s t : MachineState} (al : p%8=0) (room : p≤0xe00000)
    (g : MemEqOutside [(p+136,p+152)] s t) (i : Nat) (hi : i≤19) :
    t.getWord32 (WireBank.slot (p+40) i)=s.getWord32 (WireBank.slot (p+40) i) := by
  unfold MachineState.getWord32;rw [g]
  intro x hx;rcases List.mem_singleton.mp hx with rfl;left
  rw [alignToDword_toNat,WireBank.slot,scratchWord (p+40) i (by omega) (by omega)]
  omega

theorem rem_before {p : Nat} {s t : MachineState} (al : p%8=0) (room : p≤0xe00000)
    (g : MemEqOutside [(p+40,p+120)] s t) (i : Fin 4) :
    t.getWord32 (WireBank.slot (p+136) i.val)=s.getWord32 (WireBank.slot (p+136) i.val) := by
  unfold MachineState.getWord32;rw [g]
  intro x hx;rcases List.mem_singleton.mp hx with rfl;right
  rw [alignToDword_toNat,WireBank.slot,scratchWord (p+136) i.val (by omega) (by omega)]
  omega

theorem table_after {p : Nat} {s t : MachineState} (r : Bool) (room : p≤0xe00000)
    (g : MemEqOutside (writes p) s t) (h : table r s) : table r t := by
  intro i
  have eq : t.getWord32 (romSlot r i.val)=s.getWord32 (romSlot r i.val) := by
    unfold MachineState.getWord32;rw [g]
    intro x hx
    have H : 0xffc510≤(alignToDword (romSlot r i.val)).toNat := by cases r <;> fin_cases i <;> decide
    simp only [writes,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> right <;> simp only <;> omega
  exact eq.trans (h i)
#print axioms table_after
end ShrincsGolfCandidate.Caps2833.WireDecodeBuckets
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeBuckets
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireLow WireHigh WireBank
open F5Caps2833.Wire F5Caps2833.Wire.RV F5Caps2833.Wire.Cost WireDecodeReads
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
theorem next_pc (p v : Nat) (r : Bool) (i : Fin 4) (e : Bool) (s : MachineState) (bound : v≤maxV r)
    (pc : s.pc=(if i.val+1=4 then (if e then 0x2610#64 else 0x2604#64) else 0x2558#64))
    (lim : s.getReg .x16=word (limbs (residual r v (i.val+1)))) :
    ∃ (t : MachineState) (c : Nat), Steps verifyImage s c c t ∧ c≤3 ∧ t.pc=(if i.val+1=4 then 0x2610#64 else 0x2558#64) ∧
     t.getReg .x16=word (limbs (residual r v (i.val+1))) ∧ RegsPreserved [.x10,.x16] s t ∧ ∀a,t.getMem a=s.getMem a := by
  by_cases last : i.val+1=4
  · rw [if_pos last] at pc ⊢
    cases e
    · have max:=final_width r v bound
      rw [←last] at max
      obtain ⟨exit,width,pres,mem⟩:=last_guard s ⟨limbs (residual r v (i.val+1)),Nat.lt_succ_of_le max⟩ pc lim
      exact ⟨_,3,Code.finish_steps s pc,by decide,exit,width,pres,mem⟩
    · exact ⟨s,0,Steps.refl _,by decide,pc,lim,RegsPreserved.refl _ _,fun _=>rfl⟩
  · rw [if_neg last] at pc ⊢
    exact ⟨s,0,Steps.refl _,by decide,pc,lim,RegsPreserved.refl _ _,fun _=>rfl⟩

theorem row (p v : Nat) (r : Bool) (i : Fin 4) (s : MachineState) (align : p%8=0) (room : p≤0xe00000)
    (bound : v≤maxV r) (inv : Loop p v r i.val s) :
    let k:=limbs (residual r v i.val)
    let j:=limbs (residual r v (i.val+1))
    ∃ (t : MachineState) (n c : Nat), Steps verifyImage s n c t ∧ c≤36+15*k+8*(k-j) ∧
       Loop p v r (i.val+1) t ∧ RegsPreserved changing s t ∧ MemEqOutside (writes p) s t := by
  intro k j
  obtain ⟨e,u,n,c,su,cb,up,off,rem,w7,w16,head,bank,ur,f⟩:=pop p v r i s align room bound inv
  have U : RegsPreserved changing s u := fun reg h=>ur reg (by cases reg <;> first | decide | exact (h (by decide)).elim)
  have UF:=inv.fixed.forward U
  have ui:= (ur Reg.x14 (by decide)).trans inv.idx
  obtain ⟨x,ux,xp,idx,xr,xm⟩:=commit e p i (rems r v i) u align room up UF.four off rem ui UF.dst
  obtain ⟨t,a,xt,ab,tp,t16,tr,tm⟩:=next_pc p v r i e x bound xp ((xr _ (by decide)).trans w16)
  have xm' (a) : t.getMem a=(u.setWord32 (WireBank.slot (p+136) i.val) (.ofNat 32 (rems r v i))).getMem a :=
    (tm a).trans (xm a)
  have g : MemEqOutside [(p+136,p+152)] u t := fun a ha=>(xm' a).trans (exact_frame align room i u _ a ha)
  have both:=either_frame f g
  have uxregs (reg : Reg) (h : reg∉changing) : x.getReg reg=s.getReg reg :=
    (xr reg (by cases reg <;> first | decide | exact (h (by decide)).elim)).trans (U reg h)
  have T : RegsPreserved changing s t := fun reg h=>(tr reg (by cases reg <;> first | decide | exact (h (by decide)).elim)).trans (uxregs reg h)
  refine ⟨_,_,_,(su.trans ux).trans xt,by omega,?_,T,both⟩
  refine ⟨inv.fixed.forward T,tp,(tr _ (by decide)).trans idx,(tr _ (by decide)).trans ((xr _ (by decide)).trans w7),t16,
     (bank_after align room g 19 (by decide)).trans head,fun l hl=>(bank_after align room g l hl.le).trans (bank l hl),
     table_after r room both inv.rom,?_⟩
  intro l hl
  rw [getWord32_congr _ _ xm']
  by_cases eq : i.val=l.val
  · have eq' : i=l := Fin.ext eq
    subst l;exact read_after_store32 _ _ _
  · unfold WireBank.slot
    rw [scratch_other (p+136) i.val l.val (by omega) (by omega) (by omega) (by omega) eq]
    exact (rem_before align room f l).trans (inv.stackRem l (by omega))
#print axioms row
end ShrincsGolfCandidate.Caps2833.WireDecodeBuckets
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeBuckets
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireLow WireHigh WireBank
open F5Caps2833.Wire F5Caps2833.Wire.RV F5Caps2833.Wire.Cost WireDecodeReads
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

theorem width_decreases (r : Bool) (v : Nat) (i : Fin 4) :
    limbs (residual r v (i.val+1))≤limbs (residual r v i.val) := by
  rw [←residual_succ r v i]
  exact limbsAux_mono (Nat.div_le_self _ _) 19

theorem last_input {p v : Nat} {r : Bool} (s t : MachineState) (input : Input p v r s) (h : Loop p v r 4 t) :
    WireQuotaSimplex.Input p (after v (bs r)) r (rems r v) t := by
  have fit:=final_bound r v input.bounded
  refine ⟨input.lower,input.upper,input.align,h.pc,h.fixed.stack,h.fixed.out,h.fixed.tab,fit,?_,h.rom,
     fun i=>h.stackRem i i.isLt,?_⟩
  · have H:=h.bank 0 (by decide)
    rw [final_value] at H
    simpa only [WireBank.slot,WireBank.limb,Nat.mul_zero,pow_zero,Nat.div_one,Nat.add_zero,Nat.mod_eq_of_lt fit] using H
  · intro i
    exact Radix.digit_lt _ _ _ (divisor_range r i).1

-- The frame covers exactly the two mutable regions; every immutable caller field is retained.
theorem run : Run 327 := by
  intro p v r s input
  obtain ⟨ini,preserved,mem⟩:=entry input
  have start:=Code.start_steps s input.pc
  have each (i : Fin 4) (x : MachineState) (h : Loop p v r i.val x) :=
    row p v r i x input.align input.upper input.bounded h
  obtain ⟨u0,n0,c0,s0,b0,l0,r0,f0⟩:=each 0 _ ini
  obtain ⟨u1,n1,c1,s1,b1,l1,r1,f1⟩:=each 1 _ l0
  obtain ⟨u2,n2,c2,s2,b2,l2,r2,f2⟩:=each 2 _ l1
  obtain ⟨u3,n3,c3,s3,b3,l3,r3,f3⟩:=each 3 _ l2
  refine ⟨u3,_,_,(((start.trans s0).trans s1).trans s2).trans s3,?_,?_,?_,last_input s u3 input l3⟩
  · let W (i : Nat):=limbs (residual r v i)
    change c0≤36+15*W 0+8*(W 0-W 1) at b0
    change c1≤36+15*W 1+8*(W 1-W 2) at b1
    change c2≤36+15*W 2+8*(W 2-W 3) at b2
    change c3≤36+15*W 3+8*(W 3-W 4) at b3
    have d0 : W 1≤W 0 := width_decreases r v 0
    have d1 : W 2≤W 1 := width_decreases r v 1
    have d2 : W 3≤W 2 := width_decreases r v 2
    have d3 : W 4≤W 3 := width_decreases r v 3
    have h0 : W 0≤widthSupply r 0 := width_le r v input.bounded 0
    have h1 : W 1≤widthSupply r 1 := width_le r v input.bounded 1
    have h2 : W 2≤widthSupply r 2 := width_le r v input.bounded 2
    have h3 : W 3≤widthSupply r 3 := width_le r v input.bounded 3
    have hk:=widthSupply_le r 0
    have total:=sumSupply r
    omega
  · intro reg h
    have hr : reg∉changing := by cases reg <;> first | decide | exact (by simp at h)
    exact (r3 _ hr).trans ((r2 _ hr).trans ((r1 _ hr).trans ((r0 _ hr).trans (preserved reg h))))
  · intro a ha;exact (f3 a ha).trans ((f2 a ha).trans ((f1 a ha).trans ((f0 a ha).trans (mem a))))
#print axioms run
end ShrincsGolfCandidate.Caps2833.WireDecodeBuckets
end

section
namespace ShrincsGolfCandidate.Caps2833.WireQuotaSimplex
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5Caps2833.Wire
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

theorem signedNat (n:Nat)(small:n<2^31) : (BitVec.ofNat 32 n).signExtend 64=word n:=by
  let x:=BitVec.ofNat 32 n
  have v:x.toNat=n:=Nat.mod_eq_of_lt (by omega)
  have sign:x.msb=false:=by rw [BitVec.msb_eq_decide];simp;omega
  change x.signExtend 64=_
  rw [BitVec.signExtend_eq_setWidth_of_msb_false sign]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,v,word,BitVec.toNat_ofNat]

theorem trunc (n:Nat)(small:n<2^64) : (word n).truncate 32=.ofNat 32 n:=by
  apply BitVec.eq_of_toNat_eq
  simp only [word,BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]

theorem signedW (n:Nat)(small:n<2^31) : BinOp.eval (.w .add) (word n) 0#64=word n:=by
  simp only [BinOp.eval,wordResult,trunc n (by omega)]
  change ((BitVec.ofNat 32 n)+0#32).signExtend 64=_
  rw [BitVec.add_zero];exact signedNat n small

theorem wordLE (x y:Nat)(sx:x<2^64)(sy:y<2^64) :
    (!BitVec.ult (word y) (word x))=decide (x≤y):=by
  change (!decide ((word y).toNat < (word x).toNat)) = decide (x≤y)
  rw [show (word x).toNat=x from Nat.mod_eq_of_lt sx,show (word y).toNat=y from Nat.mod_eq_of_lt sy]
  by_cases h:x≤y
  · simp [h,show ¬y<x by omega]
  · simp [h,show y<x by omega]

theorem wordLT (x y:Nat)(sx:x<2^64)(sy:y<2^64) :
    BitVec.ult (word x) (word y)=decide (x<y):=by
  change decide ((word x).toNat < (word y).toNat)=_
  rw [show (word x).toNat=x from Nat.mod_eq_of_lt sx,show (word y).toNat=y from Nat.mod_eq_of_lt sy]

theorem smallChoose (m k:Nat)(b:m≤185)(h:k≤4):m.choose k<2^31:=by
  apply lt_of_le_of_lt (Nat.choose_le_choose k b)
  interval_cases k <;> decide +kernel

theorem midpoint (lo hi:Nat)(small:lo≤185)(small':hi≤185) :
    BinOp.eval (.w .srl) (word hi+word lo+1#64) 1#64=word ((lo+hi+1)/2):=by
  rw [←BitVec.ofNat_add,←BitVec.ofNat_add]
  let n:=hi+lo+1
  have h:n<2^31:=by dsimp [n];omega
  simp only [BinOp.eval,wordResult,trunc (hi+lo+1) (by omega)]
  change ((BitVec.ofNat 32 n >>> 1).signExtend 64)=_
  have val:(BitVec.ofNat 32 n >>> 1).toNat=(lo+hi+1)/2:=by
    simp only [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow];dsimp [n];omega
  rw [show (BitVec.ofNat 32 n >>> 1)=BitVec.ofNat 32 ((lo+hi+1)/2) by
    apply BitVec.eq_of_toNat_eq;simp only [val,BitVec.toNat_ofNat];omega]
  exact signedNat _ (by omega)

theorem subOne (m:Nat)(small:m≤185)(pos:0<m) :
    BinOp.eval (.w .add) (word m) 0xffffffffffffffff#64=word (m-1):=by
  have all : ∀ (i:Fin 186), (0 < i.val) → BinOp.eval (.w .add) (word i.val) 0xffffffffffffffff#64=word (i.val-1):=by decide +kernel
  exact all ⟨m,by omega⟩ pos

theorem subValue (a b:Nat)(ha:a<2^31)(hb:b≤a) : BinOp.eval (.w .sub) (word a) (word b)=word (a-b):=by
  simp only [BinOp.eval,wordResult,trunc a (by omega),trunc b (by omega)]
  rw [show BitVec.ofNat 32 a-BitVec.ofNat 32 b=BitVec.ofNat 32 (a-b) by
    apply BitVec.eq_of_toNat_eq;simp only [BitVec.toNat_sub,BitVec.toNat_ofNat];omega]
  exact signedNat _ (by omega)

theorem smaller (k:Nat)(pos:0<k) : word k+0xffffffffffffffff#64=word (k-1):=by
  cases k with
  | zero=>omega
  | succ k=>simp [word,BitVec.ofNat_add,BitVec.add_assoc]

#print axioms midpoint
#print axioms signedNat
end ShrincsGolfCandidate.Caps2833.WireQuotaSimplex
end

section
namespace ShrincsGolfCandidate.Caps2833.WireQuotaSimplex
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5Caps2833.Wire F5Caps2833.Wire.RV
open WireDecodeQuotaProof.Block
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
abbrev outputs : List (Nat×Nat):=[(0x1c1078,0x1c1098)]
abbrev tableAddr (r:Bool) := 0xffc514+16*routeN r
abbrev outAddr (j:Nat):Word:=word (0x1c1078+8*j)

structure Source (s:MachineState)(p:Nat)(r:Bool)(bars rem:Fin 4→Nat) : Prop where
  lower:0xb00000≤p
  upper:p≤0xe00000
  align:p%8=0
  bar:∀i:Fin 4,s.getWord32 (word (p+120+4*i.val))=.ofNat 32 (bars i)
  rems:∀i:Fin 4,s.getWord32 (word (p+136+4*i.val))=.ofNat 32 (rem i)
  table:∀i:Fin 4,s.getWord32 (word (tableAddr r+4*i.val))=.ofNat 32 (bucket r i.val)
  small:∀i:Fin 4,bars i≤185
  limited:∀i:Fin 4,rem i<bucket r i.val

theorem size_bucket : ∀r:Bool,∀i:Fin 4,bucket r i.val≤40000:=by decide +kernel

theorem half (m:Nat)(small:m<2^32) : (BitVec.ofNat 32 m).zeroExtend 64=word m:=by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat,word,Nat.mod_eq_of_lt small]

theorem gap (a b:Nat)(less:a<b) : word b+~~~word a=word (b-a-1):=by
  have eq:b=(b-a-1)+a+1:=by omega
  have wb:word b=word (b-a-1)+word a+1#64:=by conv_lhs=>rw [eq];simp only [word,BitVec.ofNat_add]
  rw [wb];bv_omega

theorem wordMul (x y:Nat) : word x*word y=word (x*y):=(BitVec.ofNat_mul ..).symm
theorem wordAdd (x y:Nat) : word x+word y=word (x+y):=(BitVec.ofNat_add ..).symm

theorem highRead {s t:MachineState}(frame:MemEqOutside outputs s t)(x:Word)(hi:0xb00000≤x.toNat):
    t.getWord32 x=s.getWord32 x:=by
  unfold MachineState.getWord32
  rw [frame]
  intro q hq;change q∈[(0x1c1078,0x1c1098)] at hq;rw [List.mem_singleton] at hq;subst q;right
  have a:=alignToDword_add_byteOffset x;have b:=byteOffset_lt_8 x;omega

theorem Source.transfer {s t:MachineState}{p:Nat}{r:Bool}{bars rem:Fin 4→Nat}
    (h:Source s p r bars rem)(frame:MemEqOutside outputs s t):Source t p r bars rem:=by
  refine ⟨h.lower,h.upper,h.align,fun i=>(highRead frame _ ?_).trans (h.bar i),fun i=>(highRead frame _ ?_).trans (h.rems i),
    fun i=>(highRead frame _ ?_).trans (h.table i),h.small,h.limited⟩
  · have:=i.isLt;have:=h.lower;have:=h.upper;change 0xb00000≤(p+120+4*i.val)%2^64;omega
  · have:=i.isLt;have:=h.lower;have:=h.upper;change 0xb00000≤(p+136+4*i.val)%2^64;omega
  · cases r <;> fin_cases i <;> decide

theorem areaSlot (p:Nat)(bound:p≤0xe00000)(align:p%8=0)(off:Nat)(four:off%4=0)(range:off≤152) :
    accessValid (word (p+off)) 4=true:=by simp [accessValid,rangeValid,MEMORY_BYTES,word];omega

theorem tableSlot : ∀r:Bool,∀i:Fin 4,accessValid (word (tableAddr r+4*i.val)) 4=true:=by decide +kernel

structure FieldWrite (s t:MachineState)(j val:Nat) :Prop where
  out:t.getMem (outAddr j)=word val
  off:∀x,x≠outAddr j→t.getMem x=s.getMem x

theorem FieldWrite.frame {s t:MachineState}{j val:Nat}(jBound:j<4)(write:FieldWrite s t j val):MemEqOutside outputs s t:=by
  intro x r;apply write.off;intro eq;subst x;have a:=r (0x1c1078,0x1c1098) (by simp [outputs]);dsimp only at a
  change (0x1c1078+8*j)%2^64<0x1c1078 ∨ 0x1c1098≤(0x1c1078+8*j)%2^64 at a;omega
#print axioms gap
end ShrincsGolfCandidate.Caps2833.WireQuotaSimplex
end

section
namespace ShrincsGolfCandidate.Caps2833.WireQuotaSimplex.Field0
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5Caps2833.Wire F5Caps2833.Wire.RV
open WireDecodeQuotaProof.Block
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
abbrev mods : List Reg := [.x10,.x12,.x14,.x15,.x16]
theorem write (s:MachineState)(p:Nat)(r:Bool)(bs rem:Fin 4→Nat)(pc:s.pc=0x2720#64)
    (h:Source s p r bs rem)(stack:s.getReg .x2=word p)(out:s.getReg .x11=0x1c1068#64)
    (tab:s.getReg .x13=word (tableAddr r))(incr:bs 0<bs 1) :
 ∃t,Steps verifyImage s 10 13 t ∧ t.pc=0x2748#64 ∧ RegsPreserved mods s t ∧
  FieldWrite s t 0 (rem 0+bucket r 0*(bs 0)) ∧ t.getReg .x10=word (bs 1-bs 0-1) ∧ t.getReg .x16=word (bs 1) ∧ t.getReg .x12=0#64:=by
  let s1:=b2720 s
  have p0:s.getReg .x2+signExtend12 120#12=word (p+120+4*(0:Fin 4).val):=by rw [stack];exact (BitVec.ofNat_add ..).symm
  have step0:=b2720_steps s pc (by rw [p0];exact areaSlot p h.upper h.align 120 (by decide) (by decide))
  have g0:s1.getReg .x10=word (bs 0):=by
    change ((s.getWord32 _).zeroExtend 64)=_
    rw [p0,(show s.getWord32 (word (p+120+4*(0:Fin 4).val))=s.getWord32 (word (p+120+4*(0:Fin 4).val)) from rfl),h.bar 0]
    exact half _ (by have:=h.small 0;omega)
  have pc0:s1.pc=0x2724#64:=by change s.pc+4#64=_;rw [pc];rfl
  let s2:=b2724 s1
  have p1:s1.getReg .x13+signExtend12 0#12=word (tableAddr r+4*(0:Fin 4).val):=by rw [(show s1.getReg .x13=s.getReg .x13 from rfl).trans tab];exact (BitVec.ofNat_add ..).symm
  have step1:=b2724_steps s1 pc0 (by rw [p1];exact tableSlot r 0)
  have g1:s2.getReg .x14=word (bucket r 0):=by
    change ((s1.getWord32 _).zeroExtend 64)=_
    rw [p1,(show s1.getWord32 (word (tableAddr r+4*(0:Fin 4).val))=s.getWord32 (word (tableAddr r+4*(0:Fin 4).val)) from rfl),h.table 0]
    exact half _ (by have:=size_bucket r 0;omega)
  have pc1:s2.pc=0x2728#64:=by change s1.pc+4#64=_;rw [pc0];rfl
  let s3:=b2728 s2
  have p2:s2.getReg .x2+signExtend12 136#12=word (p+136+4*(0:Fin 4).val):=by rw [(show s2.getReg .x2=s.getReg .x2 from rfl).trans stack];exact (BitVec.ofNat_add ..).symm
  have step2:=b2728_steps s2 pc1 (by rw [p2];exact areaSlot p h.upper h.align 136 (by decide) (by decide))
  have g2:s3.getReg .x15=word (rem 0):=by
    change ((s2.getWord32 _).zeroExtend 64)=_
    rw [p2,(show s2.getWord32 (word (p+136+4*(0:Fin 4).val))=s.getWord32 (word (p+136+4*(0:Fin 4).val)) from rfl),h.rems 0]
    exact half _ (by have:=h.limited 0;have:=size_bucket r 0;omega)
  have pc2:s3.pc=0x272c#64:=by change s2.pc+4#64=_;rw [pc1];rfl
  let s4:=b272c s3
  have step3:=b272c_steps s3 pc2 (by trivial)
  have g3:s4.getReg .x14=word (bucket r 0*(bs 0)):=by
    change (s3.getReg .x14)*s3.getReg .x10=_;rw [(show s3.getReg .x14=s2.getReg .x14 from rfl).trans g1,(show s3.getReg .x10=s1.getReg .x10 from rfl).trans g0];rw [wordMul]
  have pc3:s4.pc=0x2734#64:=rfl
  let s5:=b2734 s4
  have p4:s4.getReg .x2+signExtend12 124#12=word (p+120+4*(1:Fin 4).val):=by rw [(show s4.getReg .x2=s.getReg .x2 from rfl).trans stack];exact (BitVec.ofNat_add ..).symm
  have step4:=b2734_steps s4 pc3 (by rw [p4];exact areaSlot p h.upper h.align 124 (by decide) (by decide))
  have g4:s5.getReg .x16=word (bs 1):=by
    change ((s4.getWord32 _).signExtend 64)=_
    rw [p4,(show s4.getWord32 (word (p+120+4*(1:Fin 4).val))=s.getWord32 (word (p+120+4*(1:Fin 4).val)) from rfl),h.bar 1]
    exact signedNat _ (by have:=h.small 1;omega)
  have pc4:s5.pc=0x2738#64:=by change s4.pc+4#64=_;rw [pc3];rfl
  let s6:=b2738 s5
  have step5:=b2738_steps s5 pc4 (by simp [Result.obligs,b2738Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,(show s5.getReg .x11=s.getReg .x11 from rfl).trans out] <;> decide)
  have pc5:s6.pc=0x2748#64:=rfl
  have address:s5.getReg .x11+16#64=outAddr 0:=by rw [(show s5.getReg .x11=s.getReg .x11 from rfl).trans out];rfl
  have value:s5.getReg .x14+s5.getReg .x15=word (rem 0+bucket r 0*(bs 0)):=by rw [(show s5.getReg .x14=s4.getReg .x14 from rfl).trans g3,(show s5.getReg .x15=s3.getReg .x15 from rfl).trans g2,wordAdd,Nat.add_comm]
  have writeMem (x:Word):s6.getMem x=(s5.setMem (outAddr 0) (word (rem 0+bucket r 0*(bs 0)))).getMem x:=by
    simp only [s6,b2738,Result.toState_getMem,b2738Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,RegFile.get]
    change (if x=s5.getReg .x11+16#64 then s5.getReg .x14+s5.getReg .x15 else s5.getMem x)=_
    by_cases eq:x=outAddr 0
    · have hp:=eq.trans address.symm;rw [if_pos hp,eq,MachineState.getMem_setMem_eq];exact value
    · have hp:x≠s5.getReg .x11+16#64:=fun he=>eq (he.trans address)
      rw [if_neg hp,MachineState.getMem_setMem_ne eq]
  have fr:RegsPreserved mods s s6:=by intro q hq;cases q <;> first | exact False.elim (hq (by decide)) | rfl
  have nextVal:s6.getReg .x10=word (bs 1-bs 0-1):=by
    simp only [s6,b2738,Result.toState_getReg,b2738Sym.res,E.eval,BinOp.eval,RegFile.get];rw [g4,(show s5.getReg .x10=s1.getReg .x10 from rfl).trans g0,(show word (bs 0) ^^^ 18446744073709551615#64 = ~~~word (bs 0) from BitVec.xor_allOnes),gap _ _ incr]
  exact ⟨s6,(((((step0.trans step1).trans step2).trans step3).trans step4).trans step5),pc5,fr,⟨by rw [writeMem,MachineState.getMem_setMem_eq],fun x ne=>by rw [writeMem,MachineState.getMem_setMem_ne ne] <;>rfl⟩,nextVal,g4,rfl⟩
#print axioms write
end ShrincsGolfCandidate.Caps2833.WireQuotaSimplex.Field0
end

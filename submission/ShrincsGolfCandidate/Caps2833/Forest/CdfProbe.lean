import ShrincsGolfCandidate.Caps2833.Forest.CdfRom
import ShrincsGolfCandidate.Caps2833.Verify.Code
import ShrincsGolfCandidate.Caps2833.Signer.Code
import ShrincsGolfCandidate.Caps2833.Forest.DecodedState
import ShrincsGolfCandidate.Caps2833.Forest.RomParams
import ShrincsGolfCandidate.Caps2833.Forest.GuardRound
import ShrincsGolfCandidate.Caps2833.PacketKeygenCall
import ShrincsGolfCandidate.Caps2833.Signer.DivideMiddle

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfProbe
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def image (sg : Bool) := if sg then signImage else verifyImage
def pcOf (sg : Bool) : Word := if sg then 0x42a8#64 else 0x33c4#64
def words : List (BitVec 32) := [0x001ecf83#32,0x000ece83#32]
theorem code (sg : Bool) : CodeAt (image sg) (pcOf sg) words := by
  cases sg
  · exact Verify.Code.codeAt 2289 words (by decide) (by decide +kernel)
  · exact Signer.Code.codeAt 3242 words (by decide) (by decide +kernel)

def readHigh (s : MachineState) (p : Word) : MachineState :=
  (s.setReg .x31 ((s.getByte (p+1#64)).zeroExtend 64)).setPC (s.pc+4#64)
def readLow (s : MachineState) (p : Word) : MachineState :=
  (s.setReg .x29 ((s.getByte p).zeroExtend 64)).setPC (s.pc+4#64)

theorem byteAccess (sg : Bool) (k : Nat) (room : k<sizeFor sg) : accessValid (locationAt sg k) 1=true := by
  apply accessValid_of_nat
  · have size : (baseFor sg).toNat+sizeFor sg=16777216 := by cases sg <;> decide
    rw [show (locationAt sg k).toNat=(baseFor sg).toNat+k from addrValue _ _ (by omega)]
    change _≤16777216;omega
  · exact Nat.mod_one _

theorem read (sg : Bool) (s : MachineState) (pc : s.pc=pcOf sg) (rom : Loaded sg s)
    (row : CdfRom.Row) (i : Nat) (room : CdfRom.lowOff sg row i+1<sizeFor sg)
    (adr : s.getReg .x29=locationAt sg (CdfRom.lowOff sg row i)) :
    let p:=s.getReg .x29
    let t:=readLow (readHigh s p) p
    Steps (image sg) s 2 2 t ∧ t.pc=pcOf sg+8#64 ∧
    ((((t.getReg .x29).toNat+256*(t.getReg .x31).toNat) >>> (i*row.bits%8))%2^row.bits)=CdfRom.lowAt sg row i := by
  let k:=CdfRom.lowOff sg row i
  let p:=s.getReg .x29
  let u:=readHigh s p
  let t:=readLow u p
  have move : locationAt sg k+1#64=locationAt sg (k+1) := by
    simp only [locationAt,BitVec.ofNat_add,BitVec.add_assoc]
  have h1 : accessValid (s.getReg .x29+1#64) 1=true := by
    rw [adr,show locationAt sg (CdfRom.lowOff sg row i)+1#64=locationAt sg (k+1) from move]
    exact byteAccess sg _ (by omega)
  have f1 : fetch (image sg) s=some (.base (.LBU .x31 .x29 1)) := CodeAt.fetch_at (code sg) 0 0x001ecf83#32 rfl s (by simpa using pc)
  have first : Steps (image sg) s 1 1 u := by
    refine Steps.step f1 ?_ (Steps.refl _)
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,signExtend12,h1,u,p,readHigh]
  have uPC : u.pc=pcOf sg+4#64 := congrArg (·+4#64) pc
  have ureg : u.getReg .x29=s.getReg .x29 := rfl
  have h0 : accessValid (u.getReg .x29) 1=true := by
    rw [ureg,adr]
    exact byteAccess sg _ (by omega)
  have f0 : fetch (image sg) u=some (.base (.LBU .x29 .x29 0)) := CodeAt.fetch_at (code sg) 1 0x000ece83#32 rfl u uPC
  have second : Steps (image sg) u 1 1 t := by
    refine Steps.step f0 ?_ (Steps.refl _)
    have ha : accessValid (s.getReg .x29) 1=true := ureg ▸ h0
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,signExtend12,h0,ha,t,readLow,ureg,p]
  refine ⟨first.trans second,?_,?_⟩
  · change (s.pc+4#64)+4#64=pcOf sg+8#64
    rw [pc,BitVec.add_assoc];rfl
  · have sh:=CdfRom.low_read rom row i room
    change ((((s.getByte p).zeroExtend 64).toNat+256*((s.getByte (p+1#64)).zeroExtend 64).toNat) >>> _) % _=_
    have ext (x : BitVec 8) : (x.zeroExtend 64).toNat = x.toNat := by
      change (x.setWidth 64).toNat=_
      rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by have := x.isLt;omega)]
    have base : p=locationAt sg k := adr
    have adjacent : p+1#64=locationAt sg (k+1) := (congrArg (·+1#64) base).trans move
    rw [ext,ext,adjacent,base]
    exact sh
#print axioms read
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfProbe
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfProbe
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def atPC (sg : Bool) (vf : Nat) : Word := .ofNat 64 (vf+if sg then 0xee4 else 0)

def checkWords : List (BitVec 32) := [0x05a9f863#32]
theorem checkVerifyCode : CodeAt verifyImage 0x33ac#64 checkWords :=
  Verify.Code.codeAt 2283 checkWords (by decide) (by decide +kernel)
shrincs_block checkVerifySym := symRun {} checkWords 0x33ac#64 2
theorem checkSignCode : CodeAt signImage 0x4290#64 checkWords :=
  Signer.Code.codeAt 3236 checkWords (by decide) (by decide +kernel)
shrincs_block checkSignSym := symRun {} checkWords 0x4290#64 2
abbrev checkResult (sg : Bool) : Result := if sg then checkSignSym.res else checkVerifySym.res
abbrev checkState (sg : Bool) (s : MachineState) := (checkResult sg).toState s
theorem check_run (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x33ac) :
    Steps (image sg) s 1 (checkResult sg).cycles (checkState sg s) := by
  cases sg
  · exact symRun_sound checkVerifySym checkVerifyCode s pc (by trivial)
  · exact symRun_sound checkSignSym checkSignCode s pc (by trivial)

def addressWords : List (BitVec 32) := [0x013d0833#32, 0x0018581b#32, 0x037803b3#32, 0x0033de9b#32, 0x01dc8eb3#32]
theorem addressVerifyCode : CodeAt verifyImage 0x33b0#64 addressWords :=
  Verify.Code.codeAt 2284 addressWords (by decide) (by decide +kernel)
shrincs_block addressVerifySym := symRun {} addressWords 0x33b0#64 6
theorem addressSignCode : CodeAt signImage 0x4294#64 addressWords :=
  Signer.Code.codeAt 3237 addressWords (by decide) (by decide +kernel)
shrincs_block addressSignSym := symRun {} addressWords 0x4294#64 6
abbrev addressResult (sg : Bool) : Result := if sg then addressSignSym.res else addressVerifySym.res
abbrev addressState (sg : Bool) (s : MachineState) := (addressResult sg).toState s
theorem address_run (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x33b0) :
    Steps (image sg) s 5 (addressResult sg).cycles (addressState sg s) := by
  cases sg
  · exact symRun_sound addressVerifySym addressVerifyCode s pc (by trivial)
  · exact symRun_sound addressSignSym addressSignCode s pc (by trivial)

def extractWords : List (BitVec 32) := [0x008f9f93#32, 0x01dfeeb3#32, 0x0073f393#32, 0x007ed3bb#32, 0x0183f3b3#32, 0x01b3f663#32]
theorem extractVerifyCode : CodeAt verifyImage 0x33cc#64 extractWords :=
  Verify.Code.codeAt 2291 extractWords (by decide) (by decide +kernel)
shrincs_block extractVerifySym := symRun {} extractWords 0x33cc#64 7
theorem extractSignCode : CodeAt signImage 0x42b0#64 extractWords :=
  Signer.Code.codeAt 3244 extractWords (by decide) (by decide +kernel)
shrincs_block extractSignSym := symRun {} extractWords 0x42b0#64 7
abbrev extractResult (sg : Bool) : Result := if sg then extractSignSym.res else extractVerifySym.res
abbrev extractState (sg : Bool) (s : MachineState) := (extractResult sg).toState s
theorem extract_run (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x33cc) :
    Steps (image sg) s 6 (extractResult sg).cycles (extractState sg s) := by
  cases sg
  · exact symRun_sound extractVerifySym extractVerifyCode s pc (by trivial)
  · exact symRun_sound extractSignSym extractSignCode s pc (by trivial)

def lessWords : List (BitVec 32) := [0xfdb3f4e3#32]
theorem lessVerifyCode : CodeAt verifyImage 0x33e4#64 lessWords :=
  Verify.Code.codeAt 2297 lessWords (by decide) (by decide +kernel)
shrincs_block lessVerifySym := symRun {} lessWords 0x33e4#64 2
theorem lessSignCode : CodeAt signImage 0x42c8#64 lessWords :=
  Signer.Code.codeAt 3250 lessWords (by decide) (by decide +kernel)
shrincs_block lessSignSym := symRun {} lessWords 0x42c8#64 2
abbrev lessResult (sg : Bool) : Result := if sg then lessSignSym.res else lessVerifySym.res
abbrev lessState (sg : Bool) (s : MachineState) := (lessResult sg).toState s
theorem less_run (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x33e4) :
    Steps (image sg) s 1 (lessResult sg).cycles (lessState sg s) := by
  cases sg
  · exact symRun_sound lessVerifySym lessVerifyCode s pc (by trivial)
  · exact symRun_sound lessSignSym lessSignCode s pc (by trivial)

def jumpLowWords : List (BitVec 32) := [0x00c0006f#32]
theorem jumpLowVerifyCode : CodeAt verifyImage 0x33e8#64 jumpLowWords :=
  Verify.Code.codeAt 2298 jumpLowWords (by decide) (by decide +kernel)
shrincs_block jumpLowVerifySym := symRun {} jumpLowWords 0x33e8#64 2
theorem jumpLowSignCode : CodeAt signImage 0x42cc#64 jumpLowWords :=
  Signer.Code.codeAt 3251 jumpLowWords (by decide) (by decide +kernel)
shrincs_block jumpLowSignSym := symRun {} jumpLowWords 0x42cc#64 2
abbrev jumpLowResult (sg : Bool) : Result := if sg then jumpLowSignSym.res else jumpLowVerifySym.res
abbrev jumpLowState (sg : Bool) (s : MachineState) := (jumpLowResult sg).toState s
theorem jumpLow_run (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x33e8) :
    Steps (image sg) s 1 (jumpLowResult sg).cycles (jumpLowState sg s) := by
  cases sg
  · exact symRun_sound jumpLowVerifySym jumpLowVerifyCode s pc (by trivial)
  · exact symRun_sound jumpLowSignSym jumpLowSignCode s pc (by trivial)

def setHighWords : List (BitVec 32) := [0x00080d13#32, 0xfbb3fee3#32]
theorem setHighVerifyCode : CodeAt verifyImage 0x33ec#64 setHighWords :=
  Verify.Code.codeAt 2299 setHighWords (by decide) (by decide +kernel)
shrincs_block setHighVerifySym := symRun {} setHighWords 0x33ec#64 3
theorem setHighSignCode : CodeAt signImage 0x42d0#64 setHighWords :=
  Signer.Code.codeAt 3252 setHighWords (by decide) (by decide +kernel)
shrincs_block setHighSignSym := symRun {} setHighWords 0x42d0#64 3
abbrev setHighResult (sg : Bool) : Result := if sg then setHighSignSym.res else setHighVerifySym.res
abbrev setHighState (sg : Bool) (s : MachineState) := (setHighResult sg).toState s
theorem setHigh_run (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x33ec) :
    Steps (image sg) s 2 (setHighResult sg).cycles (setHighState sg s) := by
  cases sg
  · exact symRun_sound setHighVerifySym setHighVerifyCode s pc (by trivial)
  · exact symRun_sound setHighSignSym setHighSignCode s pc (by trivial)

def setLowWords : List (BitVec 32) := [0x0018099b#32, 0xfb5ff06f#32]
theorem setLowVerifyCode : CodeAt verifyImage 0x33f4#64 setLowWords :=
  Verify.Code.codeAt 2301 setLowWords (by decide) (by decide +kernel)
shrincs_block setLowVerifySym := symRun {} setLowWords 0x33f4#64 3
theorem setLowSignCode : CodeAt signImage 0x42d8#64 setLowWords :=
  Signer.Code.codeAt 3254 setLowWords (by decide) (by decide +kernel)
shrincs_block setLowSignSym := symRun {} setLowWords 0x42d8#64 3
abbrev setLowResult (sg : Bool) : Result := if sg then setLowSignSym.res else setLowVerifySym.res
abbrev setLowState (sg : Bool) (s : MachineState) := (setLowResult sg).toState s
theorem setLow_run (sg : Bool) (s : MachineState) (pc : s.pc=atPC sg 0x33f4) :
    Steps (image sg) s 2 (setLowResult sg).cycles (setLowState sg s) := by
  cases sg
  · exact symRun_sound setLowVerifySym setLowVerifyCode s pc (by trivial)
  · exact symRun_sound setLowSignSym setLowSignCode s pc (by trivial)

theorem ordinary_costs (sg : Bool) : (checkResult sg).cycles=1 ∧ (addressResult sg).cycles≤8 ∧
    (extractResult sg).cycles=6 ∧ (lessResult sg).cycles=1 ∧ (jumpLowResult sg).cycles=1 ∧
    (setHighResult sg).cycles=2 ∧ (setLowResult sg).cycles=2 := by cases sg <;> decide
#print axioms address_run
#print axioms extract_run
#print axioms ordinary_costs
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfProbe
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfProbe
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem upper (sg : Bool) (s : MachineState) (pc : s.pc = atPC sg 0x33ec)
    (yes : (s.getReg .x27).toNat ≤ (s.getReg .x7).toNat) :
    let t:=setHighState sg s
    Steps (image sg) s 2 2 t ∧ t.pc=atPC sg 0x33ac ∧ t.getReg .x26=s.getReg .x16 ∧
    RegsPreserved [.x26] s t ∧ ∀a,t.getMem a=s.getMem a := by
  refine ⟨(ordinary_costs sg).2.2.2.2.2.1 ▸ setHigh_run sg s pc,?_,?_,?_,?_⟩
  · have cmp : BitVec.ult (s.getReg .x7) (s.getReg .x27)=false := by
      exact decide_eq_false (Nat.not_lt_of_ge yes)
    cases sg <;> simp [setHighState,setHighResult,Result.toState_pc,setHighVerifySym.res,
      setHighSignSym.res,E.eval,CmpOp.eval,cmp,atPC]
  · cases sg <;>rfl
  · cases sg
    · exact SymState.regsPreserved (st:=setHighVerifySym.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=setHighSignSym.res.st) (by decide) s _
  · cases sg <;>exact fun _=>rfl

theorem lower (sg : Bool) (s : MachineState) (pc : s.pc = atPC sg 0x33e4)
    (no : (s.getReg .x7).toNat < (s.getReg .x27).toNat) :
    let t:=setLowState sg (jumpLowState sg (lessState sg s))
    Steps (image sg) s 4 4 t ∧ t.pc=atPC sg 0x33ac ∧
      t.getReg .x19=BinOp.eval (.w .add) (s.getReg .x16) 1#64 ∧
      RegsPreserved [.x19] s t ∧ ∀a,t.getMem a=s.getMem a := by
  have cmp : BitVec.ult (s.getReg .x7) (s.getReg .x27)=true := decide_eq_true no
  have a : (lessState sg s).pc=atPC sg 0x33e8 := by
    cases sg <;> simp [lessState,lessResult,Result.toState_pc,lessVerifySym.res,
      lessSignSym.res,E.eval,CmpOp.eval,cmp,atPC]
  have b : (jumpLowState sg (lessState sg s)).pc=atPC sg 0x33f4 := by cases sg <;>rfl
  have steps:=(less_run sg s pc).trans ((jumpLow_run sg _ a).trans (setLow_run sg _ b))
  have costs:=ordinary_costs sg
  rw [costs.2.2.2.1,costs.2.2.2.2.1,costs.2.2.2.2.2.2] at steps
  refine ⟨steps,?_,?_,?_,?_⟩
  · cases sg <;>rfl
  · cases sg <;>rfl
  · cases sg <;> intro r hr <;> cases r <;> (first | rfl | simp at hr)
  · cases sg <;>exact fun _=>rfl

theorem check_bounds (sg : Bool) (s : MachineState) (pc : s.pc = atPC sg 0x33ac) :
    let t:=checkState sg s
    Steps (image sg) s 1 1 t ∧
    t.pc=(if (s.getReg .x19).toNat < (s.getReg .x26).toNat then atPC sg 0x33b0 else atPC sg 0x33fc) ∧
    (∀r,t.getReg r=s.getReg r) ∧ ∀a,t.getMem a=s.getMem a := by
  refine ⟨(ordinary_costs sg).1 ▸ check_run sg s pc,?_,?_,?_⟩
  · by_cases h : (s.getReg .x19).toNat < (s.getReg .x26).toNat
    · have cmp : BitVec.ult (s.getReg .x19) (s.getReg .x26)=true := decide_eq_true h
      cases sg <;> simp [checkState,checkResult,Result.toState_pc,checkVerifySym.res,checkSignSym.res,E.eval,CmpOp.eval,cmp,h,atPC]
    · have cmp : BitVec.ult (s.getReg .x19) (s.getReg .x26)=false := decide_eq_false h
      cases sg <;> simp [checkState,checkResult,Result.toState_pc,checkVerifySym.res,checkSignSym.res,E.eval,CmpOp.eval,cmp,h,atPC]
  · cases sg <;> intro r <;> cases r <;>rfl
  · cases sg <;>exact fun _=>rfl
#print axioms upper
#print axioms lower
#print axioms check_bounds
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfProbe
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Columns
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

def digitPtrVerifyWords : List (BitVec 32) := [0x00261813#32, 0x00c80833#32, 0x01058833#32, 0x018803b3#32, 0x001c0c13#32]
theorem digitPtrVerifyCode : CodeAt verifyImage 0x342c#64 digitPtrVerifyWords :=
  Verify.Code.codeAt 2315 _ (by decide) (by decide +kernel)
shrincs_block digitPtrVerifySym := symRun {} digitPtrVerifyWords 0x342c#64 6

def digitPtrSignWords : List (BitVec 32) := [0x00261813#32, 0x00c80833#32, 0x01058833#32, 0x018803b3#32, 0x001c0c13#32]
theorem digitPtrSignCode : CodeAt signImage 0x4310#64 digitPtrSignWords :=
  Signer.Code.codeAt 3268 _ (by decide) (by decide +kernel)
shrincs_block digitPtrSignSym := symRun {} digitPtrSignWords 0x4310#64 6
abbrev digitPtrResult (sg:Bool) := if sg then digitPtrSignSym.res else digitPtrVerifySym.res
abbrev digitPtrState (sg:Bool) (s:MachineState) := (digitPtrResult sg).toState s
theorem digitPtr_run (sg:Bool) (s:MachineState) (pc:s.pc=atPC sg 0x342c) :
    let t:=digitPtrState sg s
    Steps (image sg) s 5 5 t ∧ t.pc=atPC sg 0x3440 ∧
      t.getReg .x7=s.getReg .x11+((s.getReg .x12 <<< 2)+s.getReg .x12)+s.getReg .x24 ∧
      t.getReg .x24=s.getReg .x24+1#64 ∧
      RegsPreserved [.x7,.x16,.x24] s t ∧ ∀a,t.getMem a=s.getMem a :=by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · cases sg
    · exact symRun_sound digitPtrVerifySym digitPtrVerifyCode s pc (by trivial)
    · exact symRun_sound digitPtrSignSym digitPtrSignCode s pc (by trivial)
  · cases sg <;>rfl
  · cases sg <;>rfl
  · cases sg <;>rfl
  · cases sg
    · exact SymState.regsPreserved (st:=digitPtrVerifySym.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=digitPtrSignSym.res.st) (by decide) s _
  · cases sg <;>exact fun _=>rfl
#print axioms digitPtr_run

def capPtrVerifyWords : List (BitVec 32) := [0x002b9813#32, 0x01780833#32, 0x00ffa397#32, 0x33438393#32, 0x018383b3#32, 0x01038833#32]
theorem capPtrVerifyCode : CodeAt verifyImage 0x3448#64 capPtrVerifyWords :=
  Verify.Code.codeAt 2322 _ (by decide) (by decide +kernel)
shrincs_block capPtrVerifySym := symRun {} capPtrVerifyWords 0x3448#64 7

def capPtrSignWords : List (BitVec 32) := [0x002b9813#32, 0x01780833#32, 0x00ff9397#32, 0x44a38393#32, 0x018383b3#32, 0x01038833#32]
theorem capPtrSignCode : CodeAt signImage 0x432c#64 capPtrSignWords :=
  Signer.Code.codeAt 3275 _ (by decide) (by decide +kernel)
shrincs_block capPtrSignSym := symRun {} capPtrSignWords 0x432c#64 7
abbrev capPtrResult (sg:Bool) := if sg then capPtrSignSym.res else capPtrVerifySym.res
abbrev capPtrState (sg:Bool) (s:MachineState) := (capPtrResult sg).toState s
theorem capPtr_run (sg:Bool) (s:MachineState) (pc:s.pc=atPC sg 0x3448) :
    let t:=capPtrState sg s
    Steps (image sg) s 6 6 t ∧ t.pc=atPC sg 0x3460 ∧
      t.getReg .x16=((if sg then 0xffd77e#64 else 0xffd784#64)+s.getReg .x24)+((s.getReg .x23 <<< 2)+s.getReg .x23) ∧
      RegsPreserved [.x7,.x16] s t ∧ ∀a,t.getMem a=s.getMem a :=by
  refine ⟨?_,?_,?_,?_,?_⟩
  · cases sg
    · exact symRun_sound capPtrVerifySym capPtrVerifyCode s pc (by trivial)
    · exact symRun_sound capPtrSignSym capPtrSignCode s pc (by trivial)
  · cases sg <;>rfl
  · cases sg <;>simp [capPtrState,capPtrResult,Result.toState,SymState.toState_getReg,capPtrVerifySym.res,capPtrSignSym.res,RegFile.get,E.eval,BinOp.eval] <;>exact add_comm _ _
  · cases sg
    · exact SymState.regsPreserved (st:=capPtrVerifySym.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=capPtrSignSym.res.st) (by decide) s _
  · cases sg <;>exact fun _=>rfl
#print axioms capPtr_run

def chooseCapVerifyWords : List (BitVec 32) := [0x019fe463#32]
theorem chooseCapVerifyCode : CodeAt verifyImage 0x3464#64 chooseCapVerifyWords :=
  Verify.Code.codeAt 2329 _ (by decide) (by decide +kernel)
shrincs_block chooseCapVerifySym := symRun {} chooseCapVerifyWords 0x3464#64 2

def chooseCapSignWords : List (BitVec 32) := [0x019fe463#32]
theorem chooseCapSignCode : CodeAt signImage 0x4348#64 chooseCapSignWords :=
  Signer.Code.codeAt 3282 _ (by decide) (by decide +kernel)
shrincs_block chooseCapSignSym := symRun {} chooseCapSignWords 0x4348#64 2
abbrev chooseCapResult (sg:Bool) := if sg then chooseCapSignSym.res else chooseCapVerifySym.res
abbrev chooseCapState (sg:Bool) (s:MachineState) := (chooseCapResult sg).toState s
theorem chooseCap_run (sg:Bool) (s:MachineState) (pc:s.pc=atPC sg 0x3464) :
    let t:=chooseCapState sg s
    Steps (image sg) s 1 1 t ∧ t.pc=(if BitVec.ult (s.getReg .x31) (s.getReg .x25) then atPC sg 0x346c else atPC sg 0x3468) ∧
      RegsPreserved [] s t ∧ ∀a,t.getMem a=s.getMem a :=by
  refine ⟨?_,?_,?_,?_⟩
  · cases sg
    · exact symRun_sound chooseCapVerifySym chooseCapVerifyCode s pc (by trivial)
    · exact symRun_sound chooseCapSignSym chooseCapSignCode s pc (by trivial)
  · cases sg <;>simp [chooseCapState,chooseCapResult,Result.toState_pc,chooseCapVerifySym.res,chooseCapSignSym.res,E.eval,CmpOp.eval,atPC] <;> first | rfl | split <;> rfl
  · cases sg
    · exact SymState.regsPreserved (st:=chooseCapVerifySym.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=chooseCapSignSym.res.st) (by decide) s _
  · cases sg <;>exact fun _=>rfl
#print axioms chooseCap_run

def capWeightVerifyWords : List (BitVec 32) := [0x000c8f93#32]
theorem capWeightVerifyCode : CodeAt verifyImage 0x3468#64 capWeightVerifyWords :=
  Verify.Code.codeAt 2330 _ (by decide) (by decide +kernel)
shrincs_block capWeightVerifySym := symRun {} capWeightVerifyWords 0x3468#64 2

def capWeightSignWords : List (BitVec 32) := [0x000c8f93#32]
theorem capWeightSignCode : CodeAt signImage 0x434c#64 capWeightSignWords :=
  Signer.Code.codeAt 3283 _ (by decide) (by decide +kernel)
shrincs_block capWeightSignSym := symRun {} capWeightSignWords 0x434c#64 2
abbrev capWeightResult (sg:Bool) := if sg then capWeightSignSym.res else capWeightVerifySym.res
abbrev capWeightState (sg:Bool) (s:MachineState) := (capWeightResult sg).toState s
theorem capWeight_run (sg:Bool) (s:MachineState) (pc:s.pc=atPC sg 0x3468) :
    let t:=capWeightState sg s
    Steps (image sg) s 1 1 t ∧ t.pc=atPC sg 0x346c ∧
      t.getReg .x31=s.getReg .x25 ∧
      RegsPreserved [.x31] s t ∧ ∀a,t.getMem a=s.getMem a :=by
  refine ⟨?_,?_,?_,?_,?_⟩
  · cases sg
    · exact symRun_sound capWeightVerifySym capWeightVerifyCode s pc (by trivial)
    · exact symRun_sound capWeightSignSym capWeightSignCode s pc (by trivial)
  · cases sg <;>rfl
  · cases sg <;>rfl
  · cases sg
    · exact SymState.regsPreserved (st:=capWeightVerifySym.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=capWeightSignSym.res.st) (by decide) s _
  · cases sg <;>exact fun _=>rfl
#print axioms capWeight_run

def afterDigitVerifyWords : List (BitVec 32) := [0x09ac0463#32]
theorem afterDigitVerifyCode : CodeAt verifyImage 0x3444#64 afterDigitVerifyWords :=
  Verify.Code.codeAt 2321 _ (by decide) (by decide +kernel)
shrincs_block afterDigitVerifySym := symRun {} afterDigitVerifyWords 0x3444#64 2

def afterDigitSignWords : List (BitVec 32) := [0x09ac0463#32]
theorem afterDigitSignCode : CodeAt signImage 0x4328#64 afterDigitSignWords :=
  Signer.Code.codeAt 3274 _ (by decide) (by decide +kernel)
shrincs_block afterDigitSignSym := symRun {} afterDigitSignWords 0x4328#64 2
abbrev afterDigitResult (sg:Bool) := if sg then afterDigitSignSym.res else afterDigitVerifySym.res
abbrev afterDigitState (sg:Bool) (s:MachineState) := (afterDigitResult sg).toState s
theorem afterDigit_run (sg:Bool) (s:MachineState) (pc:s.pc=atPC sg 0x3444) :
    let t:=afterDigitState sg s
    Steps (image sg) s 1 1 t ∧ t.pc=(if s.getReg .x24=s.getReg .x26 then atPC sg 0x34cc else atPC sg 0x3448) ∧
      RegsPreserved [] s t ∧ ∀a,t.getMem a=s.getMem a :=by
  refine ⟨?_,?_,?_,?_⟩
  · cases sg
    · exact symRun_sound afterDigitVerifySym afterDigitVerifyCode s pc (by trivial)
    · exact symRun_sound afterDigitSignSym afterDigitSignCode s pc (by trivial)
  · cases sg <;>simp [afterDigitState,afterDigitResult,Result.toState_pc,afterDigitVerifySym.res,afterDigitSignSym.res,E.eval,CmpOp.eval,atPC] <;> first | rfl | split <;> rfl
  · cases sg
    · exact SymState.regsPreserved (st:=afterDigitVerifySym.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=afterDigitSignSym.res.st) (by decide) s _
  · cases sg <;>exact fun _=>rfl
#print axioms afterDigit_run

def padTestVerifyWords : List (BitVec 32) := [0x00500393#32, 0xde760ee3#32]
theorem padTestVerifyCode : CodeAt verifyImage 0x34cc#64 padTestVerifyWords :=
  Verify.Code.codeAt 2355 _ (by decide) (by decide +kernel)
shrincs_block padTestVerifySym := symRun {} padTestVerifyWords 0x34cc#64 3

def padTestSignWords : List (BitVec 32) := [0x00500393#32, 0xde760ee3#32]
theorem padTestSignCode : CodeAt signImage 0x43b0#64 padTestSignWords :=
  Signer.Code.codeAt 3308 _ (by decide) (by decide +kernel)
shrincs_block padTestSignSym := symRun {} padTestSignWords 0x43b0#64 3
abbrev padTestResult (sg:Bool) := if sg then padTestSignSym.res else padTestVerifySym.res
abbrev padTestState (sg:Bool) (s:MachineState) := (padTestResult sg).toState s
theorem padTest_run (sg:Bool) (s:MachineState) (pc:s.pc=atPC sg 0x34cc) :
    let t:=padTestState sg s
    Steps (image sg) s 2 2 t ∧ t.pc=(if s.getReg .x12=5#64 then atPC sg 0x32cc else atPC sg 0x34d4) ∧
      t.getReg .x7=5#64 ∧
      RegsPreserved [.x7] s t ∧ ∀a,t.getMem a=s.getMem a :=by
  refine ⟨?_,?_,?_,?_,?_⟩
  · cases sg
    · exact symRun_sound padTestVerifySym padTestVerifyCode s pc (by trivial)
    · exact symRun_sound padTestSignSym padTestSignCode s pc (by trivial)
  · cases sg <;>simp [padTestState,padTestResult,Result.toState_pc,padTestVerifySym.res,padTestSignSym.res,E.eval,CmpOp.eval,atPC] <;> first | rfl | split <;> rfl
  · cases sg <;>rfl
  · cases sg
    · exact SymState.regsPreserved (st:=padTestVerifySym.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=padTestSignSym.res.st) (by decide) s _
  · cases sg <;>exact fun _=>rfl
#print axioms padTest_run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Columns
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Columns
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

def shapePtrVerifyWords : List (BitVec 32) := [0x00c48833#32]
theorem shapePtrVerifyCode : CodeAt verifyImage 0x33fc#64 shapePtrVerifyWords :=
  Verify.Code.codeAt 2303 _ (by decide) (by decide +kernel)
shrincs_block shapePtrVerifySym := symRun {} shapePtrVerifyWords 0x33fc#64 2

def shapePtrSignWords : List (BitVec 32) := [0x00c48833#32]
theorem shapePtrSignCode : CodeAt signImage 0x42e0#64 shapePtrSignWords :=
  Signer.Code.codeAt 3256 _ (by decide) (by decide +kernel)
shrincs_block shapePtrSignSym := symRun {} shapePtrSignWords 0x42e0#64 2
abbrev shapePtrResult (sg:Bool) := if sg then shapePtrSignSym.res else shapePtrVerifySym.res
abbrev shapePtrState (sg:Bool) (s:MachineState) := (shapePtrResult sg).toState s
theorem shapePtr_run (sg:Bool) (s:MachineState) (pc:s.pc=atPC sg 0x33fc) :
    let t:=shapePtrState sg s
    Steps (image sg) s 1 1 t ∧ t.pc=atPC sg 0x3400 ∧
      t.getReg .x16=s.getReg .x9+s.getReg .x12 ∧
      RegsPreserved [.x16] s t ∧ ∀a,t.getMem a=s.getMem a :=by
  refine ⟨?_,?_,?_,?_,?_⟩
  · cases sg
    · exact symRun_sound shapePtrVerifySym shapePtrVerifyCode s pc (by trivial)
    · exact symRun_sound shapePtrSignSym shapePtrSignCode s pc (by trivial)
  · cases sg <;>rfl
  · cases sg <;>rfl
  · cases sg
    · exact SymState.regsPreserved (st:=shapePtrVerifySym.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=shapePtrSignSym.res.st) (by decide) s _
  · cases sg <;>exact fun _=>rfl
#print axioms shapePtr_run

def weightPtrVerifyWords : List (BitVec 32) := [0x01790833#32]
theorem weightPtrVerifyCode : CodeAt verifyImage 0x3404#64 weightPtrVerifyWords :=
  Verify.Code.codeAt 2305 _ (by decide) (by decide +kernel)
shrincs_block weightPtrVerifySym := symRun {} weightPtrVerifyWords 0x3404#64 2

def weightPtrSignWords : List (BitVec 32) := [0x01790833#32]
theorem weightPtrSignCode : CodeAt signImage 0x42e8#64 weightPtrSignWords :=
  Signer.Code.codeAt 3258 _ (by decide) (by decide +kernel)
shrincs_block weightPtrSignSym := symRun {} weightPtrSignWords 0x42e8#64 2
abbrev weightPtrResult (sg:Bool) := if sg then weightPtrSignSym.res else weightPtrVerifySym.res
abbrev weightPtrState (sg:Bool) (s:MachineState) := (weightPtrResult sg).toState s
theorem weightPtr_run (sg:Bool) (s:MachineState) (pc:s.pc=atPC sg 0x3404) :
    let t:=weightPtrState sg s
    Steps (image sg) s 1 1 t ∧ t.pc=atPC sg 0x3408 ∧
      t.getReg .x16=s.getReg .x18+s.getReg .x23 ∧
      RegsPreserved [.x16] s t ∧ ∀a,t.getMem a=s.getMem a :=by
  refine ⟨?_,?_,?_,?_,?_⟩
  · cases sg
    · exact symRun_sound weightPtrVerifySym weightPtrVerifyCode s pc (by trivial)
    · exact symRun_sound weightPtrSignSym weightPtrSignCode s pc (by trivial)
  · cases sg <;>rfl
  · cases sg <;>rfl
  · cases sg
    · exact SymState.regsPreserved (st:=weightPtrVerifySym.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=weightPtrSignSym.res.st) (by decide) s _
  · cases sg <;>exact fun _=>rfl
#print axioms weightPtr_run

def shapeInitVerifyWords : List (BitVec 32) := [0x00000c13#32, 0x0ff87c93#32, 0xffb60813#32, 0x00183d13#32, 0x004d0d13#32, 0x035b8db3#32, 0x0240006f#32]
theorem shapeInitVerifyCode : CodeAt verifyImage 0x340c#64 shapeInitVerifyWords :=
  Verify.Code.codeAt 2307 _ (by decide) (by decide +kernel)
shrincs_block shapeInitVerifySym := symRun {} shapeInitVerifyWords 0x340c#64 8

def shapeInitSignWords : List (BitVec 32) := [0x00000c13#32, 0x0ff87c93#32, 0xffb60813#32, 0x00183d13#32, 0x004d0d13#32, 0x035b8db3#32, 0x0240006f#32]
theorem shapeInitSignCode : CodeAt signImage 0x42f0#64 shapeInitSignWords :=
  Signer.Code.codeAt 3260 _ (by decide) (by decide +kernel)
shrincs_block shapeInitSignSym := symRun {} shapeInitSignWords 0x42f0#64 8
abbrev shapeInitResult (sg:Bool) := if sg then shapeInitSignSym.res else shapeInitVerifySym.res
abbrev shapeInitState (sg:Bool) (s:MachineState) := (shapeInitResult sg).toState s
theorem shapeInit_run (sg:Bool) (s:MachineState) (pc:s.pc=atPC sg 0x340c) :
    let t:=shapeInitState sg s
    Steps (image sg) s 7 10 t ∧ t.pc=atPC sg 0x3448 ∧
      t.getReg .x24=0#64 ∧
      t.getReg .x25=s.getReg .x16 &&& 255#64 ∧
      t.getReg .x27=s.getReg .x23*s.getReg .x21 ∧
      RegsPreserved [.x16,.x24,.x25,.x26,.x27] s t ∧ ∀a,t.getMem a=s.getMem a :=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · cases sg
    · exact symRun_sound shapeInitVerifySym shapeInitVerifyCode s pc (by trivial)
    · exact symRun_sound shapeInitSignSym shapeInitSignCode s pc (by trivial)
  · cases sg <;>rfl
  · cases sg <;>rfl
  · cases sg <;>rfl
  · cases sg <;>rfl
  · cases sg
    · exact SymState.regsPreserved (st:=shapeInitVerifySym.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=shapeInitSignSym.res.st) (by decide) s _
  · cases sg <;>exact fun _=>rfl
#print axioms shapeInit_run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Columns
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.RowBytes
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

inductive Slot where | leaf | digit | padding deriving DecidableEq
def loc : Slot→Nat | .leaf=>0x3304 | .digit=>0x3440 | .padding=>0x34d4
def ins : Slot→BitVec 32 | .leaf=>0x010e8023#32 | .digit=>0x01f38023#32 | .padding=>0x00080223#32
def base : Slot→Reg | .leaf=>.x29 | .digit=>.x7 | .padding=>.x16
def reg : Slot→Reg | .leaf=>.x16 | .digit=>.x31 | .padding=>.x0
def off : Slot→BitVec 12 | .leaf|.digit=>0 | .padding=>4
def ptr (s:MachineState) (p:Slot) := s.getReg (base p)+signExtend12 (off p)
def value (s:MachineState) (p:Slot) := (s.getReg (reg p)).truncate 8

theorem code (sg:Bool) (k:Slot) : CodeAt (image sg) (atPC sg (loc k)) [ins k] :=by
  cases sg <;> cases k
  · exact Verify.Code.codeAt 2241 _ (by decide) (by decide +kernel)
  · exact Verify.Code.codeAt 2320 _ (by decide) (by decide +kernel)
  · exact Verify.Code.codeAt 2357 _ (by decide) (by decide +kernel)
  · exact Signer.Code.codeAt 3194 _ (by decide) (by decide +kernel)
  · exact Signer.Code.codeAt 3273 _ (by decide) (by decide +kernel)
  · exact Signer.Code.codeAt 3310 _ (by decide) (by decide +kernel)

def state (s:MachineState) (p:Slot) := (s.setByte (ptr s p) (value s p)).setPC (s.pc+4)
theorem store (s:MachineState) (sg:Bool) (k:Slot) (pc:s.pc=atPC sg (loc k)) (valid:accessValid (ptr s k) 1=true) :
    let t:=state s k
    Steps (image sg) s 1 1 t ∧ t.pc=atPC sg (loc k+4) ∧ (∀r,t.getReg r=s.getReg r) ∧
    ∀a,t.getByte a=if a=ptr s k then value s k else s.getByte a :=by
  have raw:fetch (image sg) s=some (.base (.SB (base k) (reg k) (off k))) :=by
    have eq:decodeInstruction (ins k)=some (.base (.SB (base k) (reg k) (off k))):=by cases k <;>rfl
    exact (CodeAt.fetch (code sg k) s pc).trans eq
  refine ⟨Steps.of_sb raw valid,?_,fun _=>rfl,?_⟩
  · change s.pc+4#64=_
    rw [pc];cases sg <;>cases k <;>rfl
  · intro a
    change (s.setByte _ _).getByte a=_
    by_cases same:a=ptr s k
    · rw [if_pos same,same,getByte_setByte_eq]
    · rw [if_neg same,getByte_setByte_ne _ _ _ _ same]
#print axioms store
end ShrincsGolfCandidate.Caps2833.Forest.Physical.RowBytes
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Columns
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

theorem bytes_same {s t:MachineState} (mem:∀a,t.getMem a=s.getMem a) (a:Word) : t.getByte a=s.getByte a:=by
  unfold MachineState.getByte;rw [mem]

def destination (s:MachineState) (j:Fin 12) (c:Nat):Word:=s.getReg .x11+BitVec.ofNat 64 (5*j.val+c)

theorem digit_store (sg:Bool) (s:MachineState) (pc:s.pc=atPC sg 0x342c) (j:Fin 12) (c len:Nat)
    (hc:c<5) (hl:len≤5) (row:s.getReg .x12=.ofNat 64 j.val) (col:s.getReg .x24=.ofNat 64 c)
    (length:s.getReg .x26=.ofNat 64 len) (ok:accessValid (destination s j c) 1=true) :
    ∃ t,Steps (image sg) s 7 7 t ∧ t.pc=(if c+1=len then atPC sg 0x34cc else atPC sg 0x3448) ∧
      t.getReg .x24=.ofNat 64 (c+1) ∧ RegsPreserved [.x7,.x16,.x24] s t ∧
      (∀ a,t.getByte a=if a=destination s j c then (s.getReg .x31).truncate 8 else s.getByte a) ∧
      t.getReg .x16=destination s j 0 :=by
  let u:=digitPtrState sg s
  obtain ⟨step,uc,ptr,next,regs,ram⟩:=digitPtr_run sg s pc
  have five:∀k:Fin 12,((BitVec.ofNat 64 k.val <<< 2)+.ofNat 64 k.val)=.ofNat 64 (5*k.val):=by decide +kernel
  have adr:RowBytes.ptr u .digit=destination s j c:=by
    change u.getReg .x7+0#64=_
    rw [BitVec.add_zero]
    apply ptr.trans
    simp only [row,col,five,BitVec.add_assoc,destination,BitVec.ofNat_add]
  have stepVal:RowBytes.value u .digit=(s.getReg .x31).truncate 8:=congrArg (fun x:Word=>x.truncate 8) (regs _ (by decide))
  let v:=RowBytes.state u .digit
  obtain ⟨store,vc,kept,bytes⟩:=RowBytes.store u sg .digit uc (adr ▸ ok)
  obtain ⟨exitStep,tc,held,last⟩:=afterDigit_run sg v vc
  have num:v.getReg .x24=.ofNat 64 (c+1):=by rw [kept,next,col,BitVec.ofNat_add]
  have cap:v.getReg .x26=.ofNat 64 len:=(kept _).trans ((regs _ (by decide)).trans length)
  have eq:(v.getReg .x24=v.getReg .x26)↔c+1=len:=by
    rw [num,cap];constructor
    · intro equal
      have val:=congrArg BitVec.toNat equal
      simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : c+1<2^64),Nat.mod_eq_of_lt (by omega : len<2^64)] using val
    · intro same;rw [same]
  refine ⟨_,step.trans (store.trans exitStep),by simpa only [eq] using tc,(held _ (by decide)).trans num,?_,?_,?_⟩
  · intro r hr
    exact (held r (by simp)).trans ((kept r).trans (regs r hr))
  · intro a
    rw [bytes_same last,bytes,adr,stepVal,bytes_same ram]
  · have base:u.getReg .x16=s.getReg .x11+((s.getReg .x12 <<< 2)+s.getReg .x12):=by cases sg <;>rfl
    rw [held _ (by decide),kept,base,row,five,destination,Nat.add_zero]
#print axioms digit_store
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Columns
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Memory WotsRank.Machine RomParams
open F5_2871.Machine.Base F5_2871.Machine.Rv PacketModel PacketContract
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 16384

theorem limit_data {s:MachineState} (rom:Loaded true s) : ThresholdAt s (signTables 512) 512 :=by
  have cert:∀j:Fin (PacketAlgorithm.boundWidth 512),
      baseFor true+.ofNat 64 (429348+4*j.val)=signTables 512+.ofNat 64 (4*j.val) ∧
      (packed true (429348+4*j.val) 32).toNat=limit 512/limbBase^j.val%limbBase ∧
      (429348+4*j.val)%4=0 ∧ 429348+4*j.val+4≤sizeFor true:=by decide +kernel
  intro j hj
  obtain ⟨eq,val,al,ub⟩:=cert ⟨j,hj⟩
  rw [←eq];exact (congrArg BitVec.toNat (rom.word32 _ al ub)).trans val

theorem magic_data {s:MachineState} (rom:Loaded true s) : s.getMem 0xffc668#64=.ofNat 64 magic:=by
  have h:=rom.word 425192 (by decide) (by decide)
  exact h.trans (by decide +kernel)

def groupDest (g:Nat) : Word := .ofNat 64 (0x610000+12288*g)
def answer (xs:List (BitVec 256)) (j:Nat):BitVec 256:=xs[j]?.getD 0

theorem tape_words (s:MachineState) (xs:List (BitVec 256)) (base:Nat) (mem:stored s base xs) :
    ∀i,i<xs.length→∀k:Fin 4,s.getMem (location (base+i) k)=(answer xs i).extractLsb' (64*k.val) 64:=by
  induction xs generalizing base with
  | nil=>simp
  | cons a xs ih=>
    intro i hi k;cases i with
    | zero=>exact (Nat.add_zero base ▸ mem.1 k)
    | succ i=>rw [show base+(i+1)=base+1+i by omega];exact ih (base+1) mem.2 i (by simp at hi;omega) k

theorem raw_tape (s:MachineState) (xs:List (BitVec 256)) (sz:xs.length=258) (mem:stored s 0 xs) :
    TapeAt s inputPtr 512 (answer xs):=by
  intro i hi k
  have val:=tape_words s xs 0 mem i (by change i<258 at hi;omega) k
  have loc:location (0+i) k=inputPtr+.ofNat 64 (32*i+8*k.val):=by
    simp only [location,slot,Nat.zero_add,inputPtr]
    change BitVec.ofNat 64 (0x160000+32*i)+.ofNat 64 (8*k.val)=BitVec.ofNat 64 0x160000+.ofNat 64 (32*i+8*k.val)
    rw [←BitVec.ofNat_add,←BitVec.ofNat_add,Nat.add_assoc]
  exact loc ▸ val

theorem arguments (s:MachineState) (g:Fin 8) (xs:List (BitVec 256)) (sz:xs.length=258) (mem:stored s 0 xs)
    (raw:s.getReg .x10=inputPtr) (size:s.getReg .x11=512#64) (dest:s.getReg .x12=groupDest g.val)
    (stack:s.getReg .x2=sp) (rom:Loaded true s) :
    Arguments s 512 inputPtr (groupDest g.val) 0xdff980 (signTables 512) 0xffc668 (answer xs) :=by
  have room:∀i:Fin 8,(groupDest i.val).toNat%8=0 ∧ Region (groupDest i.val).toNat (24*512) ∧
    (groupDest i.val).toNat+24*512+8≤(0xdff980#64).toNat ∧ inputPtr.toNat+32*physicalCount 512+8≤(groupDest i.val).toNat:=by
    intro i;constructor
    · revert i;decide
    · refine ⟨⟨?_⟩,?_,?_⟩ <;>revert i <;>decide +kernel
  obtain ⟨al,area,high,low⟩:=room g
  exact ⟨raw,size,dest,stack,.inl rfl,by decide,by decide,al,by decide,⟨by decide⟩,area,⟨by decide⟩,
    ⟨by decide⟩,by decide,high,low,by decide,raw_tape s xs sz mem,limit_data rom,magic_data rom⟩
#print axioms arguments
end ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardFill
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer.Block
open F5_2871.Machine.Base F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

def basis (stack:Word):SymState := {SymState.init with regs:={RegFile.init with r2:=.c stack}}
theorem basis_eq (s:MachineState) (p stack:Word) (pc:s.pc=p) (ptr:s.getReg .x2=stack) :
    (basis stack).toState s p=s :=by
  apply MachineState.ext' (a:=(basis stack).toState s p) (b:=s) ?_ rfl rfl pc.symm rfl rfl rfl rfl
  funext r;cases r <;>first|rfl|exact ptr.symm

theorem frame_literal (s:MachineState) (b:Result) (lo hi:Nat)
    (cert:b.st.mem.all (fun ⟨k,_⟩=>k.base.isNone && decide (lo≤k.off.toNat ∧ k.off.toNat<hi))=true) :
    MemEqOutside [(lo,hi)] s (b.toState s) :=by
  apply SymState.memEqOutside s _
  rintro ⟨⟨base,off⟩,v⟩ mem a ha same
  have h:=List.all_eq_true.mp cert _ mem
  cases base <;>simp only [Option.isNone,Bool.false_and,Bool.true_and,Bool.false_eq_true,decide_eq_true_eq] at h
  have eq:a=off:=same
  have out:=ha (lo,hi) (by simp)
  rw [eq] at out;dsimp at out;omega

def prologueWords : List (BitVec 32):=[0xf4010113#32, 0xa113c23#32, 0xa813823#32, 0xa913423#32, 0xb213023#32, 0x9313c23#32, 0x9413823#32, 0x9513423#32, 0x9613023#32, 0x7713c23#32, 0x7813823#32, 0x7913423#32, 0x70413#32, 0x60493#32, 0x913#32, 0x2051513#32, 0x2055513#32, 0x2059593#32, 0x185d593#32, 0xa589b3#32, 0x2069693#32, 0x206da13#32, 0x102ab7#32, 0x80000537#32, 0xfff5051b#32, 0xd51b13#32, 0x1bb7#32, 0x162537#32, 0x4050c1b#32, 0x1800c93#32]
shrincs_block prologueSym := symRunAux {} prologueWords 0x1040 31 (basis 0xdffea0)
abbrev prologueState (s:MachineState):=prologueSym.res.toState s
theorem prologue_run (s:MachineState) (pc:s.pc=0x1040#64) (stk:s.getReg .x2=0xdffea0#64) :
    Steps signImage s 30 30 (prologueState s) :=by
  have code:=Signer.Code.codeAt 16 prologueWords (by decide) (by decide +kernel)
  have t:=(symRunAux_sound {} signImage s _ _ _ _ _ prologueSym code (by simp [prologueSym.res])).1
  change Steps signImage ((basis (0xdffea0#64)).toState s (0x1040#64)) 30 30 (prologueState s) at t
  rw [basis_eq s _ _ pc stk] at t;exact t
theorem prologue_frame (s:MachineState) : MemEqOutside [(0xdffe48,0xdffea0)] s (prologueState s) :=
  frame_literal s _ _ _ (by decide +kernel)
def headerWords : List (BitVec 32):=[0x3590533#32, 0x1657533#32, 0xa98533#32, 0x2a13423#32, 0x2913823#32, 0x3503#32, 0x2a13c23#32, 0x803503#32, 0x2991693#32, 0x206d693#32, 0x4a13023#32, 0x4013423#32, 0x4013823#32, 0x4013c23#32, 0x6013023#32, 0x160737#32]
shrincs_block headerSym := symRunAux {} headerWords 0x10b8 17 (basis 0xdffde0)
abbrev headerState (s:MachineState):=headerSym.res.toState s
theorem header_run (s:MachineState) (pc:s.pc=0x10b8#64) (stk:s.getReg .x2=0xdffde0#64) :
    Steps signImage s 16 19 (headerState s) :=by
  have code:=Signer.Code.codeAt 46 headerWords (by decide) (by decide +kernel)
  have t:=(symRunAux_sound {} signImage s _ _ _ _ _ headerSym code (by simp [headerSym.res])).1
  change Steps signImage ((basis (0xdffde0#64)).toState s (0x10b8#64)) 16 19 (headerState s) at t
  rw [basis_eq s _ _ pc stk] at t;exact t
theorem header_frame (s:MachineState) : MemEqOutside [(0xdffe08,0xdffe48)] s (headerState s) :=
  frame_literal s _ _ _ (by decide +kernel)
def retBlockWords : List (BitVec 32):=[0xb813083#32, 0xb013403#32, 0xa813483#32, 0xa013903#32, 0x9813983#32, 0x9013a03#32, 0x8813a83#32, 0x8013b03#32, 0x7813b83#32, 0x7013c03#32, 0x6813c83#32, 0xc010113#32, 0x8067#32]
shrincs_block retBlockSym := symRunAux {} retBlockWords 0x1160 14 (basis 0xdffde0)
abbrev retBlockState (s:MachineState):=retBlockSym.res.toState s
theorem retBlock_run (s:MachineState) (pc:s.pc=0x1160#64) (stk:s.getReg .x2=0xdffde0#64) :
    Steps signImage s 13 13 (retBlockState s) :=by
  have code:=Signer.Code.codeAt 88 retBlockWords (by decide) (by decide +kernel)
  have t:=(symRunAux_sound {} signImage s _ _ _ _ _ retBlockSym code (by simp [retBlockSym.res])).1
  change Steps signImage ((basis (0xdffde0#64)).toState s (0x1160#64)) 13 13 (retBlockState s) at t
  rw [basis_eq s _ _ pc stk] at t;exact t
#print axioms prologue_run
#print axioms header_run
#print axioms retBlock_run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardFill
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer.Block
open F5_2871.Machine.Base F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
abbrev w (n:Nat):Word:=.ofNat 64 n
abbrev mask:Word:=0xffffffff#64 >>> 1 <<< 13
abbrev groups (r:Fin 12):Nat:=if r.val=5 then 8 else 4

def savedReg (i:Fin 11):Reg:=([.x1,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25]:List Reg)[i.val]? |>.getD .x0
def savedSlot (i:Fin 11):Word:=w (0xdffe98-8*i.val)
def saved (entry s:MachineState):Prop:= (∀i:Fin 11,s.getMem (savedSlot i)=entry.getReg (savedReg i)) ∧ s.getReg .x26=entry.getReg .x26 ∧ s.getReg .x27=entry.getReg .x27
structure Control (s:MachineState) (r:Fin 12) (tree g:Nat):Prop where
  ptr:s.getReg .x2=sp
  out:s.getReg .x8=0x610000#64
  treeId:s.getReg .x9=w tree
  index:s.getReg .x18=w g
  tag:s.getReg .x19=w (46+256*r.val)
  total:s.getReg .x20=w (groups r)
  coeff:s.getReg .x21=0x102000#64
  sel:s.getReg .x22=mask
  inc:s.getReg .x23=4096#64
  limit:s.getReg .x24=0x162040#64
  width:s.getReg .x25=24#64

theorem control_copy {s t:MachineState} {r:Fin 12} {tree g:Nat} (h:Control s r tree g)
    (pr:RegsPreserved (.x1::PacketContract.callerSaved) s t):Control t r tree g:=by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩:=h
  constructor <;> first | (exact (pr _ (by decide)).trans (by assumption))

theorem boot (s:MachineState) (r:Fin 12) (tree:Nat) (pc:s.pc=0x103c#64) (stack:s.getReg .x2=0xdffea0#64)
    (tag:s.getReg .x10=46#64) (row:s.getReg .x11=w r.val) (pos:s.getReg .x12=w tree)
    (n:s.getReg .x13=w (groups r)) (dest:s.getReg .x14=0x610000#64) :
    ∃t,Steps signImage s 31 31 t ∧ t.pc=0x10b8#64 ∧ Control t r tree 0 ∧ saved s t ∧ MemEqOutside [(0xdffe48,0xdffea0)] s t:=by
  let u:=b103c s
  have nn:∀i:Fin 12,w (groups i)≠0#64:=by decide
  have p:u.pc=0x1040#64:=by simp [u,b103c,Result.toState_pc,b103cSym.res,E.eval,CmpOp.eval,n,nn r]
  have t:=prologue_run u p stack
  refine ⟨_,(b103c_steps s pc trivial).trans t,rfl,?_,?_,prologue_frame u⟩
  · have cTag:∀i:Fin 12,(((w i.val)<<<32)>>>24)+46=w (46+256*i.val):=by decide +kernel
    have cSize:∀i:Fin 12,(((w (groups i))<<<32)>>>32)=w (groups i):=by decide +kernel
    refine ⟨rfl,dest,pos,rfl,?_,?_,rfl,rfl,rfl,rfl,rfl⟩
    · change (((s.getReg .x11<<<32)>>>24)+((s.getReg .x10<<<32)>>>32))=_
      rw [row,tag];exact cTag r
    · change (((s.getReg .x13<<<32)>>>32))=_
      rw [n];exact cSize r
  · refine ⟨?_,rfl,rfl⟩;intro i;fin_cases i <;>rfl

theorem header_data (s:MachineState) (sk:SecretKey) (r:Fin 12) (tree:Nat) (g:Fin 8)
    (e:Control s r tree g.val) (key:s.getMem 0=sk.extractLsb' 0 64 ∧ s.getMem 8=sk.extractLsb' 64 64) :
    let t:=headerState s
    t.pc=0x10f8#64 ∧ t.getReg .x14=slot 0 ∧ t.getReg .x13=w (512*g.val) ∧
    Input t sk r.val tree (258*g.val) ∧ Control t r tree g.val ∧ t.getReg .x26=s.getReg .x26 ∧ t.getReg .x27=s.getReg .x27:=by
  have coeff:∀(l:Fin 12)(k:Fin 8),w (46+256*l.val)+((w k.val*0x102000#64) &&& mask)=w (46+256*l.val+4096*(258*k.val)):=by decide +kernel
  have idx:∀k:Fin 8,((w k.val <<<41)>>>32)=w (512*k.val):=by decide
  have hidx:(headerState s).getReg .x13=w (512*g.val):=by
    change ((s.getReg .x18<<<41)>>>32)=_;rw [e.index];exact idx g
  refine ⟨rfl,rfl,hidx,⟨rfl,?_,e.treeId,key.1,key.2,rfl,rfl,rfl,rfl⟩,?_,rfl,rfl⟩
  · change s.getReg .x19+((s.getReg .x18*s.getReg .x21) &&& s.getReg .x22)=_
    rw [e.tag,e.index,e.coeff,e.sel];exact coeff r g
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩:=e
    constructor <;>first|rfl|assumption
#print axioms boot
#print axioms header_data
end ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardFill
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

def leafMaskVerifyWords : List (BitVec 32) := [0x00700813#32, 0x00b00393#32, 0x00760463#32]
theorem leafMaskVerifyCode : CodeAt verifyImage 0x32d8#64 leafMaskVerifyWords :=
  Verify.Code.codeAt 2230 leafMaskVerifyWords (by decide) (by decide +kernel)
shrincs_block leafMaskVerifySym := symRun {} leafMaskVerifyWords 0x32d8#64 4

def leafMaskSignWords : List (BitVec 32) := [0x00700813#32, 0x00b00393#32, 0x00760463#32]
theorem leafMaskSignCode : CodeAt signImage 0x41bc#64 leafMaskSignWords :=
  Signer.Code.codeAt 3183 leafMaskSignWords (by decide) (by decide +kernel)
shrincs_block leafMaskSignSym := symRun {} leafMaskSignWords 0x41bc#64 4
abbrev leafMaskResult (sg : Bool) : Result := if sg then leafMaskSignSym.res else leafMaskVerifySym.res
abbrev leafMaskState (sg : Bool) (s : MachineState) := (leafMaskResult sg).toState s
theorem leafMask_run (sg : Bool) (s : MachineState) (pc:s.pc=atPC sg 0x32d8) :
    Steps (image sg) s 3 3 (leafMaskState sg s) := by
  cases sg
  · exact symRun_sound leafMaskVerifySym leafMaskVerifyCode s pc (by trivial)
  · exact symRun_sound leafMaskSignSym leafMaskSignCode s pc (by trivial)

def wideMaskVerifyWords : List (BitVec 32) := [0x00f00813#32]
theorem wideMaskVerifyCode : CodeAt verifyImage 0x32e4#64 wideMaskVerifyWords :=
  Verify.Code.codeAt 2233 wideMaskVerifyWords (by decide) (by decide +kernel)
shrincs_block wideMaskVerifySym := symRun {} wideMaskVerifyWords 0x32e4#64 2

def wideMaskSignWords : List (BitVec 32) := [0x00f00813#32]
theorem wideMaskSignCode : CodeAt signImage 0x41c8#64 wideMaskSignWords :=
  Signer.Code.codeAt 3186 wideMaskSignWords (by decide) (by decide +kernel)
shrincs_block wideMaskSignSym := symRun {} wideMaskSignWords 0x41c8#64 2
abbrev wideMaskResult (sg : Bool) : Result := if sg then wideMaskSignSym.res else wideMaskVerifySym.res
abbrev wideMaskState (sg : Bool) (s : MachineState) := (wideMaskResult sg).toState s
theorem wideMask_run (sg : Bool) (s : MachineState) (pc:s.pc=atPC sg 0x32e4) :
    Steps (image sg) s 1 1 (wideMaskState sg s) := by
  cases sg
  · exact symRun_sound wideMaskVerifySym wideMaskVerifyCode s pc (by trivial)
  · exact symRun_sound wideMaskSignSym wideMaskSignCode s pc (by trivial)

def rankFieldsVerifyWords : List (BitVec 32) := [0x01d3d3b3#32, 0x01071ebb#32, 0xfffece93#32, 0x01d3feb3#32, 0x00c6d3b3#32, 0x0013ff93#32, 0x00600393#32]
theorem rankFieldsVerifyCode : CodeAt verifyImage 0x3324#64 rankFieldsVerifyWords :=
  Verify.Code.codeAt 2249 rankFieldsVerifyWords (by decide) (by decide +kernel)
shrincs_block rankFieldsVerifySym := symRun {} rankFieldsVerifyWords 0x3324#64 8

def rankFieldsSignWords : List (BitVec 32) := [0x01d3d3b3#32, 0x01071ebb#32, 0xfffece93#32, 0x01d3feb3#32, 0x00c6d3b3#32, 0x0013ff93#32, 0x00600393#32]
theorem rankFieldsSignCode : CodeAt signImage 0x4208#64 rankFieldsSignWords :=
  Signer.Code.codeAt 3202 rankFieldsSignWords (by decide) (by decide +kernel)
shrincs_block rankFieldsSignSym := symRun {} rankFieldsSignWords 0x4208#64 8
abbrev rankFieldsResult (sg : Bool) : Result := if sg then rankFieldsSignSym.res else rankFieldsVerifySym.res
abbrev rankFieldsState (sg : Bool) (s : MachineState) := (rankFieldsResult sg).toState s
theorem rankFields_run (sg : Bool) (s : MachineState) (pc:s.pc=atPC sg 0x3324) :
    Steps (image sg) s 7 7 (rankFieldsState sg s) := by
  cases sg
  · exact symRun_sound rankFieldsVerifySym rankFieldsVerifyCode s pc (by trivial)
  · exact symRun_sound rankFieldsSignSym rankFieldsSignCode s pc (by trivial)

def nextRowVerifyWords : List (BitVec 32) := [0x00160613#32, 0x00c00813#32, 0x21060463#32]
theorem nextRowVerifyCode : CodeAt verifyImage 0x32cc#64 nextRowVerifyWords :=
  Verify.Code.codeAt 2227 nextRowVerifyWords (by decide) (by decide +kernel)
shrincs_block nextRowVerifySym := symRun {} nextRowVerifyWords 0x32cc#64 4

def nextRowSignWords : List (BitVec 32) := [0x00160613#32, 0x00c00813#32, 0x21060463#32]
theorem nextRowSignCode : CodeAt signImage 0x41b0#64 nextRowSignWords :=
  Signer.Code.codeAt 3180 nextRowSignWords (by decide) (by decide +kernel)
shrincs_block nextRowSignSym := symRun {} nextRowSignWords 0x41b0#64 4
abbrev nextRowResult (sg : Bool) : Result := if sg then nextRowSignSym.res else nextRowVerifySym.res
abbrev nextRowState (sg : Bool) (s : MachineState) := (nextRowResult sg).toState s
theorem nextRow_run (sg : Bool) (s : MachineState) (pc:s.pc=atPC sg 0x32cc) :
    Steps (image sg) s 3 3 (nextRowState sg s) := by
  cases sg
  · exact symRun_sound nextRowVerifySym nextRowVerifyCode s pc (by trivial)
  · exact symRun_sound nextRowSignSym nextRowSignCode s pc (by trivial)

theorem rank_regs (sg : Bool) (s : MachineState) :
    let t:=rankFieldsState sg s
    let lane:=s.getReg .x7 >>> ((s.getReg .x29).toNat%64)
    t.pc=atPC sg 0x3340 ∧ t.getReg .x7=6#64 ∧ t.getReg .x16=s.getReg .x16 ∧
    t.getReg .x31=(s.getReg .x13 >>> ((s.getReg .x12).toNat%64)) &&& 1#64 ∧
    t.getReg .x29=lane &&& ((BinOp.eval (.w .sll) (s.getReg .x14) (s.getReg .x16)) ^^^ 0xffffffffffffffff#64) ∧
    RegsPreserved [.x7,.x29,.x31] s t ∧ ∀a,t.getMem a=s.getMem a :=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · cases sg <;>rfl
  · cases sg <;>rfl
  · cases sg <;>rfl
  · cases sg <;>rfl
  · cases sg <;>rfl
  · cases sg
    · exact SymState.regsPreserved (st:=rankFieldsVerifySym.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=rankFieldsSignSym.res.st) (by decide) s _
  · cases sg <;>exact fun _=>rfl
#print axioms rankFields_run
#print axioms rank_regs
end ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
open F5Caps2833.Address ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

theorem scalar_shape (j:Fin 12) : rankBits j<16 ∧ rankOffset j<64 ∧ rankLane j<4 := by
  have all:∀j:Fin 12,rankBits j<16 ∧ rankOffset j<64 ∧ rankLane j<4:=by decide +kernel
  exact all j

theorem meta_reads (sg:Bool) (j:Fin 12) (s:MachineState) (rom:Loaded sg s) :
    (s.getByte (locationAt sg (RomParams.lowOff sg j))).toNat=rankBits j ∧
    (s.getByte (locationAt sg (laneOff sg j))).toNat=rankLane j ∧
    (s.getByte (locationAt sg (shiftOff sg j))).toNat=rankOffset j :=by
  have all : ∀ (sg:Bool) (j:Fin 12),RomParams.lowOff sg j<sizeFor sg ∧ laneOff sg j<sizeFor sg ∧ shiftOff sg j<sizeFor sg:=by decide +kernel
  obtain ⟨a,b,c⟩:=all sg j
  rw [byte rom _ a,byte rom _ b,byte rom _ c]
  exact rank_reads sg j

theorem decoded_fields (raw:BitVec 256) (d:Decoded) (hit:decode raw=some d) (j:Fin 12) :
    d.leaves j=field (word64 raw 1) (4*j.val) (if j.val=11 then 3 else 4) ∧
    d.ranks j=field (word64 raw (rankLane j.val)) (rankOffset j.val) (rankBits j.val)+
      field (word64 raw 1 >>> (47+(3+d.route.toNat))) j.val 1*2^(rankBits j) := by
  unfold decode at hit
  dsimp only [Id.run] at hit
  split at hit
  · contradiction
  · cases hit;exact ⟨rfl,rfl⟩

theorem rank_mask (k:Nat) (lt:k<16) :
    ((BinOp.eval (.w .sll) 0xffffffffffffffff#64 (.ofNat 64 k)) ^^^ 0xffffffffffffffff#64)=BitVec.ofNat 64 (2^k-1) := by
  have all:∀k:Fin 16,((BinOp.eval (.w .sll) 0xffffffffffffffff#64 (.ofNat 64 k.val)) ^^^ 0xffffffffffffffff#64)=BitVec.ofNat 64 (2^k.val-1):=by decide +kernel
  exact all ⟨k,lt⟩

theorem fields (sg:Bool) (j:Fin 12) (s:MachineState) (pc:s.pc=atPC sg 0x3324)
    (raw:BitVec 256) (d:Decoded) (hit:decode raw=some d)
    (bits:s.getReg .x16=.ofNat 64 (rankBits j)) (off:s.getReg .x29=.ofNat 64 (rankOffset j))
    (ones:s.getReg .x14=0xffffffffffffffff#64) (row:s.getReg .x12=.ofNat 64 j.val)
    (lane:(s.getReg .x7).toNat=word64 raw (rankLane j))
    (high:(s.getReg .x13).toNat=word64 raw 1 >>> (47+(3+d.route.toNat))) :
    let t:=rankFieldsState sg s
    Steps (image sg) s 7 7 t ∧ t.pc=atPC sg 0x3340 ∧ t.getReg .x7=6#64 ∧
      t.getReg .x16=.ofNat 64 (rankBits j) ∧ (t.getReg .x29).toNat<2^(rankBits j) ∧
      (t.getReg .x31).toNat<2 ∧
      (t.getReg .x29).toNat+(t.getReg .x31).toNat*2^(rankBits j)=d.ranks j ∧
      RegsPreserved [.x7,.x29,.x31] s t ∧ ∀a,t.getMem a=s.getMem a :=by
  let t:=rankFieldsState sg s
  obtain ⟨done,six,same,top,low,regs,ram⟩:=rank_regs sg s
  obtain ⟨bb,oo,_⟩:=scalar_shape j
  have jj:=j.isLt
  have lowN : (t.getReg .x29).toNat = field (word64 raw (rankLane j)) (rankOffset j) (rankBits j) :=by
    rw [low,bits,off,ones]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : rankBits j<2^64),Nat.mod_eq_of_lt (by omega : rankBits j<32),
      Nat.mod_eq_of_lt (by omega : rankOffset j<2^64),Nat.mod_eq_of_lt oo,rank_mask _ bb, BitVec.toNat_and,BitVec.toNat_ushiftRight]
    rw [Nat.mod_eq_of_lt (by have:=Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_of_lt bb);omega),
      Nat.and_two_pow_sub_one_eq_mod,lane];rfl
  have highN : (t.getReg .x31).toNat=field (word64 raw 1 >>> (47+(3+d.route.toNat))) j.val 1 :=by
    rw [top,row,BitVec.toNat_and,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j.val<2^64),Nat.mod_eq_of_lt (by omega : j.val<64),high]
    exact Nat.and_two_pow_sub_one_eq_mod _ 1
  refine ⟨rankFields_run sg s pc,done,six,same.trans bits,?_,?_,?_,regs,ram⟩
  · rw [lowN];exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · rw [highN];exact Nat.mod_lt _ (by decide)
  · rw [lowN,highN,(decoded_fields raw d hit j).2]
theorem packed_rank (t:MachineState) (j:Fin 12) (n:Nat)
    (b:t.getReg .x16=.ofNat 64 (rankBits j)) (lo:(t.getReg .x29).toNat<2^(rankBits j))
    (hi:(t.getReg .x31).toNat<2) (val:(t.getReg .x29).toNat+(t.getReg .x31).toNat*2^(rankBits j)=n) :
    t.getReg .x29 ||| ((t.getReg .x31) <<< ((t.getReg .x16).toNat%64))=BitVec.ofNat 64 n := by
  have sm:rankBits j<16:=(scalar_shape j).1
  have pw : 2^(rankBits j)≤65536:=Nat.pow_le_pow_right (by decide) (Nat.le_of_lt sm)
  have factor : (t.getReg .x31).toNat*2^(rankBits j)≤2^(rankBits j):=by
    calc _ ≤ 1*2^(rankBits j):=Nat.mul_le_mul_right _ (by omega)
         _ = _ := Nat.one_mul _
  have mid:(t.getReg .x31).toNat <<< (rankBits j)<2^64:=by rw[Nat.shiftLeft_eq];omega
  apply BitVec.eq_of_toNat_eq
  rw [b,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : rankBits j<2^64),Nat.mod_eq_of_lt (by omega : rankBits j<64),
    BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt mid,nat_lor_eq_add_of_shift lo,val,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
#print axioms packed_rank
#print axioms fields
end ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.RowRead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

inductive Kind where | lane | shift | bits | shape | weight | limit deriving DecidableEq
def place : Kind→Nat
  | .lane=>0x32fc
  | .shift=>0x331c
  | .bits=>0x3320
  | .shape=>0x3400
  | .weight=>0x3408
  | .limit=>0x3460
def dst : Kind→Reg
  | .lane=>.x7
  | .shift=>.x29
  | .bits=>.x16
  | .shape=>.x23
  | .weight=>.x16
  | .limit=>.x31
def src : Kind→Reg
  | .lane=>.x7
  | .shift=>.x29
  | .bits=>.x16
  | .shape=>.x16
  | .weight=>.x16
  | .limit=>.x16
def words : Kind→List (BitVec 32)
  | .lane=>[0x0003c383#32]
  | .shift=>[0x000ece83#32]
  | .bits=>[0x00084803#32]
  | .shape=>[0x00084b83#32]
  | .weight=>[0x00084803#32]
  | .limit=>[0x00084f83#32]
theorem code (sg:Bool) (k:Kind):CodeAt (image sg) (atPC sg (place k)) (words k) :=by
  cases sg <;>cases k
  · exact Verify.Code.codeAt 2239 _ (by decide) (by decide +kernel)
  · exact Verify.Code.codeAt 2247 _ (by decide) (by decide +kernel)
  · exact Verify.Code.codeAt 2248 _ (by decide) (by decide +kernel)
  · exact Verify.Code.codeAt 2304 _ (by decide) (by decide +kernel)
  · exact Verify.Code.codeAt 2306 _ (by decide) (by decide +kernel)
  · exact Verify.Code.codeAt 2328 _ (by decide) (by decide +kernel)
  · exact Signer.Code.codeAt 3192 _ (by decide) (by decide +kernel)
  · exact Signer.Code.codeAt 3200 _ (by decide) (by decide +kernel)
  · exact Signer.Code.codeAt 3201 _ (by decide) (by decide +kernel)
  · exact Signer.Code.codeAt 3257 _ (by decide) (by decide +kernel)
  · exact Signer.Code.codeAt 3259 _ (by decide) (by decide +kernel)
  · exact Signer.Code.codeAt 3281 _ (by decide) (by decide +kernel)

theorem fetched (sg:Bool) (k:Kind) (s:MachineState) (pc:s.pc=atPC sg (place k)) :
    fetch (image sg) s=some (.base (.LBU (dst k) (src k) 0)) :=by
  cases k
  · exact CodeAt.fetch_at (code sg .lane) 0 0x0003c383#32 rfl s (by simpa using pc)
  · exact CodeAt.fetch_at (code sg .shift) 0 0x000ece83#32 rfl s (by simpa using pc)
  · exact CodeAt.fetch_at (code sg .bits) 0 0x00084803#32 rfl s (by simpa using pc)
  · exact CodeAt.fetch_at (code sg .shape) 0 0x00084b83#32 rfl s (by simpa using pc)
  · exact CodeAt.fetch_at (code sg .weight) 0 0x00084803#32 rfl s (by simpa using pc)
  · exact CodeAt.fetch_at (code sg .limit) 0 0x00084f83#32 rfl s (by simpa using pc)

def next (k:Kind) (s:MachineState) := (s.setReg (dst k) ((s.getByte (s.getReg (src k))).zeroExtend 64)).setPC (s.pc+4#64)

theorem read (sg:Bool) (k:Kind) (s:MachineState) (pc:s.pc=atPC sg (place k))
    (ok:accessValid (s.getReg (src k)) 1=true) :
    let t:=next k s
    Steps (image sg) s 1 1 t ∧ t.pc=atPC sg (place k+4) ∧
      (t.getReg (dst k)).toNat=(s.getByte (s.getReg (src k))).toNat ∧
      RegsPreserved [dst k] s t ∧ ∀a,t.getMem a=s.getMem a :=by
  apply And.intro (Steps.step (fetched sg k s pc) ?_ (Steps.refl _))
  · refine ⟨?_,?_,?_,by cases k <;>exact fun _=>rfl⟩
    · change s.pc+4#64=_
      rw [pc];cases sg <;>cases k <;>rfl
    · have eq:(next k s).getReg (dst k)=(s.getByte (s.getReg (src k))).zeroExtend 64:=by cases k <;>rfl
      rw [eq];change ((s.getByte _).setWidth 64).toNat=_
      rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by have:=(s.getByte (s.getReg (src k))).isLt;omega)]
    · intro r hr
      have ne:r≠dst k:=by simpa using hr
      simp only [next,MachineState.getReg_setPC];apply MachineState.getReg_setReg_ne <;>first | exact ne | exact Ne.symm ne
  · simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,signExtend12,ok,next]
#print axioms read
end ShrincsGolfCandidate.Caps2833.Forest.Physical.RowRead
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def extractVerifyWords : List (BitVec 32) := [0x00853383#32, 0x00261e93#32, 0x01d3d3b3#32, 0x0103f833#32, 0x00c283b3#32]
theorem extractVerifyCode : CodeAt verifyImage 0x32e8#64 extractVerifyWords :=
  Verify.Code.codeAt 2234 _ (by decide) (by decide +kernel)
shrincs_block extractVerifySym := symRun {} extractVerifyWords 0x32e8#64 6

def extractSignWords : List (BitVec 32) := [0x00853383#32, 0x00261e93#32, 0x01d3d3b3#32, 0x0103f833#32, 0x00c283b3#32]
theorem extractSignCode : CodeAt signImage 0x41cc#64 extractSignWords :=
  Signer.Code.codeAt 3187 _ (by decide) (by decide +kernel)
shrincs_block extractSignSym := symRun {} extractSignWords 0x41cc#64 6
abbrev extractResult (sg:Bool):=if sg then extractSignSym.res else extractVerifySym.res
abbrev extractState (sg:Bool) (s:MachineState):=(extractResult sg).toState s
theorem extract_run (sg:Bool) (s:MachineState) (pc:s.pc=atPC sg 0x32e8) (valid:accessValid (s.getReg .x10+8#64) 8=true) :
    let t:=extractState sg s
    Steps (image sg) s 5 5 t ∧ t.pc=atPC sg 0x32fc ∧ t.getReg .x16=((s.getMem (s.getReg .x10+8#64)) >>> ((s.getReg .x12 <<< 2).toNat%64)) &&& s.getReg .x16 ∧
      t.getReg .x7=s.getReg .x5+s.getReg .x12 ∧
      RegsPreserved [.x7,.x16,.x29] s t ∧ ∀a,t.getMem a=s.getMem a :=by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · cases sg
    · exact symRun_sound extractVerifySym extractVerifyCode s pc (by simpa [Result.obligs,extractVerifySym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval] using valid)
    · exact symRun_sound extractSignSym extractSignCode s pc (by simpa [Result.obligs,extractSignSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval] using valid)
  · cases sg <;>rfl
  · cases sg <;>simp [extractState,extractResult,Result.toState,SymState.toState_getReg,extractVerifySym.res,extractSignSym.res,RegFile.get,E.eval,BinOp.eval,LoadKind.fromWord,Addr.eval] <;> exact BitVec.and_comm ..
  · cases sg <;>rfl
  · cases sg
    · exact SymState.regsPreserved (st:=extractVerifySym.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=extractSignSym.res.st) (by decide) s _
  · cases sg <;>exact fun _=>rfl
#print axioms extract_run

def leafDstVerifyWords : List (BitVec 32) := [0x00c78eb3#32]
theorem leafDstVerifyCode : CodeAt verifyImage 0x3300#64 leafDstVerifyWords :=
  Verify.Code.codeAt 2240 _ (by decide) (by decide +kernel)
shrincs_block leafDstVerifySym := symRun {} leafDstVerifyWords 0x3300#64 2

def leafDstSignWords : List (BitVec 32) := [0x00c78eb3#32]
theorem leafDstSignCode : CodeAt signImage 0x41e4#64 leafDstSignWords :=
  Signer.Code.codeAt 3193 _ (by decide) (by decide +kernel)
shrincs_block leafDstSignSym := symRun {} leafDstSignWords 0x41e4#64 2
abbrev leafDstResult (sg:Bool):=if sg then leafDstSignSym.res else leafDstVerifySym.res
abbrev leafDstState (sg:Bool) (s:MachineState):=(leafDstResult sg).toState s
theorem leafDst_run (sg:Bool) (s:MachineState) (pc:s.pc=atPC sg 0x3300) :
    let t:=leafDstState sg s
    Steps (image sg) s 1 1 t ∧ t.pc=atPC sg 0x3304 ∧ t.getReg .x29=s.getReg .x15+s.getReg .x12 ∧
      RegsPreserved [.x29] s t ∧ ∀a,t.getMem a=s.getMem a :=by
  refine ⟨?_,?_,?_,?_,?_⟩
  · cases sg
    · exact symRun_sound leafDstVerifySym leafDstVerifyCode s pc (by trivial)
    · exact symRun_sound leafDstSignSym leafDstSignCode s pc (by trivial)
  · cases sg <;>rfl
  · cases sg <;>rfl
  · cases sg
    · exact SymState.regsPreserved (st:=leafDstVerifySym.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=leafDstSignSym.res.st) (by decide) s _
  · cases sg <;>exact fun _=>rfl
#print axioms leafDst_run

def rankLaneWordVerifyWords : List (BitVec 32) := [0x00c88833#32, 0x00339393#32, 0x007503b3#32, 0x0003b383#32, 0x00c30eb3#32]
theorem rankLaneWordVerifyCode : CodeAt verifyImage 0x3308#64 rankLaneWordVerifyWords :=
  Verify.Code.codeAt 2242 _ (by decide) (by decide +kernel)
shrincs_block rankLaneWordVerifySym := symRun {} rankLaneWordVerifyWords 0x3308#64 6

def rankLaneWordSignWords : List (BitVec 32) := [0x00c88833#32, 0x00339393#32, 0x007503b3#32, 0x0003b383#32, 0x00c30eb3#32]
theorem rankLaneWordSignCode : CodeAt signImage 0x41ec#64 rankLaneWordSignWords :=
  Signer.Code.codeAt 3195 _ (by decide) (by decide +kernel)
shrincs_block rankLaneWordSignSym := symRun {} rankLaneWordSignWords 0x41ec#64 6
abbrev rankLaneWordResult (sg:Bool):=if sg then rankLaneWordSignSym.res else rankLaneWordVerifySym.res
abbrev rankLaneWordState (sg:Bool) (s:MachineState):=(rankLaneWordResult sg).toState s
theorem rankLaneWord_run (sg:Bool) (s:MachineState) (pc:s.pc=atPC sg 0x3308) (valid:accessValid (s.getReg .x10+(s.getReg .x7 <<< 3)) 8=true) :
    let t:=rankLaneWordState sg s
    Steps (image sg) s 5 5 t ∧ t.pc=atPC sg 0x331c ∧ t.getReg .x16=s.getReg .x17+s.getReg .x12 ∧
      t.getReg .x29=s.getReg .x6+s.getReg .x12 ∧
      t.getReg .x7=s.getMem (s.getReg .x10+(s.getReg .x7 <<< 3)) ∧
      RegsPreserved [.x7,.x16,.x29] s t ∧ ∀a,t.getMem a=s.getMem a :=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · cases sg
    · exact symRun_sound rankLaneWordVerifySym rankLaneWordVerifyCode s pc (by simpa [Result.obligs,rankLaneWordVerifySym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval] using valid)
    · exact symRun_sound rankLaneWordSignSym rankLaneWordSignCode s pc (by simpa [Result.obligs,rankLaneWordSignSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval] using valid)
  · cases sg <;>rfl
  · cases sg <;>rfl
  · cases sg <;>rfl
  · cases sg <;>rfl
  · cases sg
    · exact SymState.regsPreserved (st:=rankLaneWordVerifySym.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=rankLaneWordSignSym.res.st) (by decide) s _
  · cases sg <;>exact fun _=>rfl
#print axioms rankLaneWord_run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
end

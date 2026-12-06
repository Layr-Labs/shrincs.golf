import ShrincsGolfCandidate.Caps2833.Forest.CdfProbe
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixPartXD
import ShrincsGolfCandidate.Caps2833.Forest.RowMask
import ShrincsGolfCandidate.Caps2833.Forest.DecodedState
import ShrincsGolfCandidate.Caps2833.Forest.PairRequest
import ShrincsGolfCandidate.Caps2833.Forest.Decode

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SuffixSteps
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def beginVerifyWords : List (BitVec 32) := [0x00000393#32, 0xfff00093#32, 0x034c0eb3#32, 0x000f8813#32, 0x00098b13#32]
theorem beginVerifyCode : CodeAt verifyImage 0x346c#64 beginVerifyWords :=
  Verify.Code.codeAt 2331 beginVerifyWords (by decide) (by decide +kernel)
shrincs_block beginVerifySym := symRun {} beginVerifyWords 0x346c#64 6
def beginSignWords : List (BitVec 32) := [0x00000393#32, 0xfff00093#32, 0x034c0eb3#32, 0x000f8813#32, 0x00098b13#32]
theorem beginSignCode : CodeAt signImage 0x4350#64 beginSignWords :=
  Signer.Code.codeAt 3284 beginSignWords (by decide) (by decide +kernel)
shrincs_block beginSignSym := symRun {} beginSignWords 0x4350#64 6
abbrev beginResult (sg : Bool) : Result := if sg then beginSignSym.res else beginVerifySym.res
abbrev beginState (sg : Bool) (s : MachineState) := (beginResult sg).toState s
theorem begin_run (sg : Bool) (s : MachineState) (pc : s.pc=CdfProbe.atPC sg 0x346c) :
    Steps (image sg) s 5 (beginResult sg).cycles (beginState sg s) := by
  cases sg
  · exact symRun_sound beginVerifySym beginVerifyCode s pc (by trivial)
  · exact symRun_sound beginSignSym beginSignCode s pc (by trivial)

def guardCapVerifyWords : List (BitVec 32) := [0x000b0993#32, 0xfa0802e3#32]
theorem guardCapVerifyCode : CodeAt verifyImage 0x3480#64 guardCapVerifyWords :=
  Verify.Code.codeAt 2336 guardCapVerifyWords (by decide) (by decide +kernel)
shrincs_block guardCapVerifySym := symRun {} guardCapVerifyWords 0x3480#64 3
def guardCapSignWords : List (BitVec 32) := [0x000b0993#32, 0xfa0802e3#32]
theorem guardCapSignCode : CodeAt signImage 0x4364#64 guardCapSignWords :=
  Signer.Code.codeAt 3289 guardCapSignWords (by decide) (by decide +kernel)
shrincs_block guardCapSignSym := symRun {} guardCapSignWords 0x4364#64 3
abbrev guardCapResult (sg : Bool) : Result := if sg then guardCapSignSym.res else guardCapVerifySym.res
abbrev guardCapState (sg : Bool) (s : MachineState) := (guardCapResult sg).toState s
theorem guardCap_run (sg : Bool) (s : MachineState) (pc : s.pc=CdfProbe.atPC sg 0x3480) :
    Steps (image sg) s 2 (guardCapResult sg).cycles (guardCapState sg s) := by
  cases sg
  · exact symRun_sound guardCapVerifySym guardCapVerifyCode s pc (by trivial)
  · exact symRun_sound guardCapSignSym guardCapSignCode s pc (by trivial)

def addressVerifyWords : List (BitVec 32) := [0x007c8b33#32, 0x00ffc417#32, 0x6fc40413#32, 0x01b40433#32, 0x01d40433#32, 0x020b1b13#32, 0x01fb5b13#32, 0x01640433#32]
theorem addressVerifyCode : CodeAt verifyImage 0x3488#64 addressVerifyWords :=
  Verify.Code.codeAt 2338 addressVerifyWords (by decide) (by decide +kernel)
shrincs_block addressVerifySym := symRun {} addressVerifyWords 0x3488#64 9
def addressSignWords : List (BitVec 32) := [0x007c8b33#32, 0x00ffc417#32, 0x81240413#32, 0x01b40433#32, 0x01d40433#32, 0x020b1b13#32, 0x01fb5b13#32, 0x01640433#32]
theorem addressSignCode : CodeAt signImage 0x436c#64 addressSignWords :=
  Signer.Code.codeAt 3291 addressSignWords (by decide) (by decide +kernel)
shrincs_block addressSignSym := symRun {} addressSignWords 0x436c#64 9
abbrev addressResult (sg : Bool) : Result := if sg then addressSignSym.res else addressVerifySym.res
abbrev addressState (sg : Bool) (s : MachineState) := (addressResult sg).toState s
theorem address_run (sg : Bool) (s : MachineState) (pc : s.pc=CdfProbe.atPC sg 0x3488) :
    Steps (image sg) s 8 (addressResult sg).cycles (addressState sg s) := by
  cases sg
  · exact symRun_sound addressVerifySym addressVerifyCode s pc (by trivial)
  · exact symRun_sound addressSignSym addressSignCode s pc (by trivial)

def decideBucketVerifyWords : List (BitVec 32) := [0x40898b3b#32, 0xfff80813#32, 0x00108093#32, 0xfff38393#32, 0xfc89f2e3#32]
theorem decideBucketVerifyCode : CodeAt verifyImage 0x34ac#64 decideBucketVerifyWords :=
  Verify.Code.codeAt 2347 decideBucketVerifyWords (by decide) (by decide +kernel)
shrincs_block decideBucketVerifySym := symRun {} decideBucketVerifyWords 0x34ac#64 6
def decideBucketSignWords : List (BitVec 32) := [0x40898b3b#32, 0xfff80813#32, 0x00108093#32, 0xfff38393#32, 0xfc89f2e3#32]
theorem decideBucketSignCode : CodeAt signImage 0x4390#64 decideBucketSignWords :=
  Signer.Code.codeAt 3300 decideBucketSignWords (by decide) (by decide +kernel)
shrincs_block decideBucketSignSym := symRun {} decideBucketSignWords 0x4390#64 6
abbrev decideBucketResult (sg : Bool) : Result := if sg then decideBucketSignSym.res else decideBucketVerifySym.res
abbrev decideBucketState (sg : Bool) (s : MachineState) := (decideBucketResult sg).toState s
theorem decideBucket_run (sg : Bool) (s : MachineState) (pc : s.pc=CdfProbe.atPC sg 0x34ac) :
    Steps (image sg) s 5 (decideBucketResult sg).cycles (decideBucketState sg s) := by
  cases sg
  · exact symRun_sound decideBucketVerifySym decideBucketVerifyCode s pc (by trivial)
  · exact symRun_sound decideBucketSignSym decideBucketSignCode s pc (by trivial)

def selectedVerifyWords : List (BitVec 32) := [0x401c8cbb#32, 0x00008f93#32, 0xf65ff06f#32]
theorem selectedVerifyCode : CodeAt verifyImage 0x34c0#64 selectedVerifyWords :=
  Verify.Code.codeAt 2352 selectedVerifyWords (by decide) (by decide +kernel)
shrincs_block selectedVerifySym := symRun {} selectedVerifyWords 0x34c0#64 4
def selectedSignWords : List (BitVec 32) := [0x401c8cbb#32, 0x00008f93#32, 0xf65ff06f#32]
theorem selectedSignCode : CodeAt signImage 0x43a4#64 selectedSignWords :=
  Signer.Code.codeAt 3305 selectedSignWords (by decide) (by decide +kernel)
shrincs_block selectedSignSym := symRun {} selectedSignWords 0x43a4#64 4
abbrev selectedResult (sg : Bool) : Result := if sg then selectedSignSym.res else selectedVerifySym.res
abbrev selectedState (sg : Bool) (s : MachineState) := (selectedResult sg).toState s
theorem selected_run (sg : Bool) (s : MachineState) (pc : s.pc=CdfProbe.atPC sg 0x34c0) :
    Steps (image sg) s 3 (selectedResult sg).cycles (selectedState sg s) := by
  cases sg
  · exact symRun_sound selectedVerifySym selectedVerifyCode s pc (by trivial)
  · exact symRun_sound selectedSignSym selectedSignCode s pc (by trivial)

def allUsedVerifyWords : List (BitVec 32) := [0x41fc8cbb#32]
theorem allUsedVerifyCode : CodeAt verifyImage 0x3428#64 allUsedVerifyWords :=
  Verify.Code.codeAt 2314 allUsedVerifyWords (by decide) (by decide +kernel)
shrincs_block allUsedVerifySym := symRun {} allUsedVerifyWords 0x3428#64 2
def allUsedSignWords : List (BitVec 32) := [0x41fc8cbb#32]
theorem allUsedSignCode : CodeAt signImage 0x430c#64 allUsedSignWords :=
  Signer.Code.codeAt 3267 allUsedSignWords (by decide) (by decide +kernel)
shrincs_block allUsedSignSym := symRun {} allUsedSignWords 0x430c#64 2
abbrev allUsedResult (sg : Bool) : Result := if sg then allUsedSignSym.res else allUsedVerifySym.res
abbrev allUsedState (sg : Bool) (s : MachineState) := (allUsedResult sg).toState s
theorem allUsed_run (sg : Bool) (s : MachineState) (pc : s.pc=CdfProbe.atPC sg 0x3428) :
    Steps (image sg) s 1 (allUsedResult sg).cycles (allUsedState sg s) := by
  cases sg
  · exact symRun_sound allUsedVerifySym allUsedVerifyCode s pc (by trivial)
  · exact symRun_sound allUsedSignSym allUsedSignCode s pc (by trivial)

theorem costs (sg : Bool) :
    (beginResult sg).cycles=8 ∧ (guardCapResult sg).cycles=2 ∧ (addressResult sg).cycles=8 ∧
    (decideBucketResult sg).cycles=5 ∧ (selectedResult sg).cycles=3 ∧ (allUsedResult sg).cycles=1 := by cases sg <;> decide
#print axioms address_run
#print axioms decideBucket_run
#print axioms costs
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SuffixSteps
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SuffixSteps
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

theorem begin_fields (sg:Bool) (s:MachineState) (pc:s.pc=atPC sg 0x346c) :
    let t:=beginState sg s
    Steps (image sg) s 5 8 t ∧ t.pc=atPC sg 0x3480 ∧ t.getReg .x7=0#64 ∧ t.getReg .x1=0xffffffffffffffff#64 ∧
      t.getReg .x29=s.getReg .x24*s.getReg .x20 ∧ t.getReg .x16=s.getReg .x31 ∧ t.getReg .x22=s.getReg .x19 ∧
      RegsPreserved [.x7,.x1,.x29,.x16,.x22] s t ∧ ∀a,t.getMem a=s.getMem a := by
  refine ⟨(costs sg).1 ▸ begin_run sg s pc,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · cases sg <;>rfl
  · cases sg <;>rfl
  · cases sg <;>rfl
  · cases sg <;>rfl
  · cases sg <;>rfl
  · cases sg <;>rfl
  · cases sg
    · exact SymState.regsPreserved (st:=beginVerifySym.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=beginSignSym.res.st) (by decide) s _
  · cases sg <;>exact fun _=>rfl
#print axioms begin_fields
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SuffixSteps
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SuffixSteps
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem limit_test (sg : Bool) (s : MachineState) (pc:s.pc=atPC sg 0x3480) :
    let t:=guardCapState sg s
    Steps (image sg) s 2 2 t ∧ t.pc=(if s.getReg .x16=0#64 then atPC sg 0x3428 else atPC sg 0x3488) ∧
    t.getReg .x19=s.getReg .x22 ∧ RegsPreserved [.x19] s t ∧ ∀a,t.getMem a=s.getMem a := by
  refine ⟨(costs sg).2.1 ▸ guardCap_run sg s pc,?_,?_,?_,?_⟩
  · cases sg <;>simp [guardCapState,guardCapResult,Result.toState_pc,guardCapVerifySym.res,guardCapSignSym.res,E.eval,CmpOp.eval,atPC]
  · cases sg <;>rfl
  · cases sg
    · exact SymState.regsPreserved (st:=guardCapVerifySym.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=guardCapSignSym.res.st) (by decide) s _
  · cases sg <;>exact fun _=>rfl

theorem compare (sg : Bool) (s : MachineState) (pc:s.pc=atPC sg 0x34ac) :
    let t:=decideBucketState sg s
    Steps (image sg) s 5 5 t ∧ t.pc=(if (s.getReg .x8).toNat≤(s.getReg .x19).toNat then atPC sg 0x3480 else atPC sg 0x34c0) ∧
      t.getReg .x22=BinOp.eval (.w .sub) (s.getReg .x19) (s.getReg .x8) ∧
      t.getReg .x16=s.getReg .x16+0xffffffffffffffff#64 ∧ t.getReg .x1=s.getReg .x1+1#64 ∧ t.getReg .x7=s.getReg .x7+0xffffffffffffffff#64 ∧
      RegsPreserved [.x1,.x7,.x16,.x22] s t ∧ ∀a,t.getMem a=s.getMem a := by
  refine ⟨(costs sg).2.2.2.1 ▸ decideBucket_run sg s pc,?_,?_,?_,?_,?_,?_,?_⟩
  · have eq : (if !BitVec.ult (s.getReg .x19) (s.getReg .x8) then atPC sg 0x3480 else atPC sg 0x34c0)=
        (if (s.getReg .x8).toNat≤(s.getReg .x19).toNat then atPC sg 0x3480 else atPC sg 0x34c0) := by
      by_cases good : (s.getReg .x8).toNat≤(s.getReg .x19).toNat
      · have val : BitVec.ult (s.getReg .x19) (s.getReg .x8)=false := decide_eq_false (Nat.not_lt_of_ge good)
        simp only [val,Bool.not_false,if_true,good]
      · have val : BitVec.ult (s.getReg .x19) (s.getReg .x8)=true := decide_eq_true (Nat.lt_of_not_ge good)
        simp only [val,Bool.not_true,Bool.false_eq_true,if_false,good]
    cases sg <;>exact eq
  · cases sg <;>rfl
  · cases sg <;>rfl
  · cases sg <;>rfl
  · cases sg <;>rfl
  · cases sg
    · exact SymState.regsPreserved (st:=decideBucketVerifySym.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=decideBucketSignSym.res.st) (by decide) s _
  · cases sg <;>exact fun _=>rfl

theorem choose_here (sg : Bool) (s : MachineState) (pc:s.pc=atPC sg 0x34c0) :
    let t:=selectedState sg s
    Steps (image sg) s 3 3 t ∧ t.pc=atPC sg 0x342c ∧ t.getReg .x31=s.getReg .x1 ∧
    t.getReg .x25=BinOp.eval (.w .sub) (s.getReg .x25) (s.getReg .x1) ∧
    RegsPreserved [.x25,.x31] s t ∧ ∀a,t.getMem a=s.getMem a := by
  refine ⟨(costs sg).2.2.2.2.1 ▸ selected_run sg s pc,?_,?_,?_,?_,?_⟩
  · cases sg <;>rfl
  · cases sg <;>rfl
  · cases sg <;>rfl
  · cases sg
    · exact SymState.regsPreserved (st:=selectedVerifySym.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=selectedSignSym.res.st) (by decide) s _
  · cases sg <;>exact fun _=>rfl

theorem choose_limit (sg : Bool) (s : MachineState) (pc:s.pc=atPC sg 0x3428) :
    let t:=allUsedState sg s
    Steps (image sg) s 1 1 t ∧ t.pc=atPC sg 0x342c ∧
    t.getReg .x25=BinOp.eval (.w .sub) (s.getReg .x25) (s.getReg .x31) ∧
    RegsPreserved [.x25] s t ∧ ∀a,t.getMem a=s.getMem a := by
  refine ⟨(costs sg).2.2.2.2.2 ▸ allUsed_run sg s pc,?_,?_,?_,?_⟩
  · cases sg <;>rfl
  · cases sg <;>rfl
  · cases sg
    · exact SymState.regsPreserved (st:=allUsedVerifySym.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=allUsedSignSym.res.st) (by decide) s _
  · cases sg <;>exact fun _=>rfl
#print axioms limit_test
#print axioms compare
#print axioms choose_here
#print axioms choose_limit
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SuffixSteps
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SuffixSteps
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def loadWords : List (BitVec 32) := [0x00045403#32]
theorem load_code (sg : Bool) : CodeAt (image sg) (atPC sg 0x34a8) loadWords := by
  cases sg
  · exact Verify.Code.codeAt 2346 loadWords (by decide) (by decide +kernel)
  · exact Signer.Code.codeAt 3299 loadWords (by decide) (by decide +kernel)

def loadState (s : MachineState) := (s.setReg .x8 ((s.getHalfword (s.getReg .x8)).zeroExtend 64)).setPC (s.pc+4#64)
theorem load (sg : Bool) (s : MachineState) (pc:s.pc=atPC sg 0x34a8) (ro:Loaded sg s)
    (shape : Fin 6) (col weight : Nat) (hc:col<5) (hw:weight<19)
    (adr:s.getReg .x8=locationAt sg (Suffix.off sg shape col weight)) :
    let t:=loadState s
    Steps (image sg) s 1 1 t ∧ t.pc=atPC sg 0x34ac ∧ (t.getReg .x8).toNat=Suffix.suffix shape col weight ∧
    RegsPreserved [.x8] s t ∧ ∀a,t.getMem a=s.getMem a := by
  let k:=Suffix.off sg shape col weight
  have room:k+2≤sizeFor sg := Suffix.in_image sg shape.isLt hc hw
  have align:k%2=0 := Suffix.aligned sg _ _ _
  have ok : accessValid (s.getReg .x8) 2=true:=by
    rw [adr]
    have siz : (baseFor sg).toNat+sizeFor sg=16777216 := by cases sg <;>decide
    have low : (baseFor sg).toNat%2=0 := by cases sg <;>decide
    apply accessValid_of_nat
    · change (locationAt sg k).toNat+2≤16777216
      rw [show (locationAt sg k).toNat=(baseFor sg).toNat+k from addrValue _ _ (by omega)];omega
    · change (locationAt sg k).toNat%2=0
      rw [show (locationAt sg k).toNat=(baseFor sg).toNat+k from addrValue _ _ (by omega)];omega
  have fetch' : fetch (image sg) s=some (.base (.LHU .x8 .x8 0)) := CodeAt.fetch_at (load_code sg) 0 0x00045403#32 rfl s (by simpa using pc)
  refine ⟨?_,?_,?_,?_,fun _=>rfl⟩
  · refine Steps.step fetch' ?_ (Steps.refl _)
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,signExtend12,ok,loadState]
  · change s.pc+4#64=_
    rw [pc];cases sg <;>rfl
  · change ((s.getHalfword (s.getReg .x8)).setWidth 64).toNat=_
    rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by have h:=(s.getHalfword (s.getReg .x8)).isLt;omega),adr]
    exact Suffix.suffix_loaded ro shape col weight hc hw
  · intro r hr
    cases r <;> (first | rfl | simp at hr)

theorem index_address (sg : Bool) (s : MachineState) (pc:s.pc=atPC sg 0x3488)
    (shape col weight : Nat) (hw:weight<19)
    (sh:s.getReg .x27=.ofNat 64 (190*shape)) (c:s.getReg .x29=.ofNat 64 (38*col))
    (v:s.getReg .x25+s.getReg .x7=.ofNat 64 weight) :
    let t:=addressState sg s
    Steps (image sg) s 8 8 t ∧ t.pc=atPC sg 0x34a8 ∧ t.getReg .x8=locationAt sg (Suffix.off sg shape col weight) ∧
    RegsPreserved [.x8,.x22] s t ∧ ∀a,t.getMem a=s.getMem a := by
  have twice : ((s.getReg .x25+s.getReg .x7) <<< 32) >>> 31=BitVec.ofNat 64 (2*weight) := by
    rw [v]
    have all : ∀ i:Fin 19,((BitVec.ofNat 64 i.val <<< 32) >>> 31)=BitVec.ofNat 64 (2*i.val) := by decide +kernel
    exact all ⟨weight,hw⟩
  let base:=locationAt sg (offsetOf sg 16776066 16776072)
  have addr : base+s.getReg .x27+s.getReg .x29+(((s.getReg .x25+s.getReg .x7) <<< 32) >>> 31)
      =locationAt sg (Suffix.off sg shape col weight) := by
    rw [twice,c,sh];unfold base locationAt Suffix.off
    simp only [BitVec.add_assoc,←BitVec.ofNat_add]
    congr 2
    omega
  refine ⟨(costs sg).2.2.1 ▸ address_run sg s pc,?_,?_,?_,fun a=>?_⟩
  · cases sg <;>rfl
  · have baseValue : base=(if sg then 0xfffb82#64 else 0xfffb88#64) := by cases sg <;> rfl
    rw [baseValue] at addr
    cases sg
    · simp only [addressState,addressResult,if_false,Bool.false_eq_true,Result.toState,
        SymState.toState_getReg,addressVerifySym.res,RegFile.get,E.eval,BinOp.eval] 
      simp only [Bool.false_eq_true,if_false] at addr
      rw [BitVec.add_comm (s.getReg .x27) 0xfffb88#64]
      exact addr
    · simp only [addressState,addressResult,if_true,Result.toState,SymState.toState_getReg,
        addressSignSym.res,RegFile.get,E.eval,BinOp.eval]
      simp only [if_true] at addr
      rw [BitVec.add_comm (s.getReg .x27) 0xfffb82#64]
      exact addr
  · cases sg
    · exact SymState.regsPreserved (st:=addressVerifySym.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=addressSignSym.res.st) (by decide) s _
  · cases sg <;> rfl
#print axioms load
#print axioms index_address
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SuffixSteps
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SuffixSteps
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 320000

theorem subw (x y : Nat) (h:y≤x) (bound:x<2^31) :
    BinOp.eval (.w .sub) (.ofNat 64 x) (.ofNat 64 y)=.ofNat 64 (x-y) := by
  change (((BitVec.ofNat 64 x).truncate 32-(BitVec.ofNat 64 y).truncate 32).signExtend 64)=_
  have eq : ((BitVec.ofNat 64 x).truncate 32-(BitVec.ofNat 64 y).truncate 32)=BitVec.ofNat 32 (x-y) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub,BitVec.toNat_setWidth,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : x<2^64),Nat.mod_eq_of_lt (by omega : x<2^32),
      Nat.mod_eq_of_lt (by omega : y<2^64),Nat.mod_eq_of_lt (by omega : y<2^32),
      Nat.mod_eq_of_lt (by omega : x-y<2^32)]
    omega
  rw [eq]
  have small : x-y<2^32 :=by omega
  have large : x-y<2^64 :=by omega
  have ms : (BitVec.ofNat 32 (x-y)).msb=false := by
    simp only [BitVec.msb_eq_decide,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
    exact decide_eq_false (by omega)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_signExtend,ms,Bool.false_eq_true,if_false,BitVec.toNat_setWidth,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt large,Nat.add_zero]

theorem subnat (w d : Nat) (le:d≤w) : BitVec.ofNat 64 w - .ofNat 64 d=.ofNat 64 (w-d) := by
  rw [←Nat.sub_add_cancel le]
  simp only [BitVec.ofNat_add,add_sub_cancel_right,Nat.add_sub_cancel]

theorem natword (x : Word) (n : Nat) (h:x.toNat=n) : x=BitVec.ofNat 64 n := by
  rw [←h]
  simp
#print axioms subw
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SuffixSteps
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Columns
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

abbrev capChanges : List Reg := [.x7,.x16,.x31]
theorem limit (sg r:Bool) (j:Fin 12) (c:Fin 5) (w:Nat) (hw:w<19) (s:MachineState) (pc:s.pc=atPC sg 0x3448)
    (rom:Loaded sg s) (shape:s.getReg .x23=.ofNat 64 (RomParams.shape r j)) (pos:s.getReg .x24=.ofNat 64 c.val)
    (mass:s.getReg .x25=.ofNat 64 w) :
    let bound:=((rowCaps r j)[c.val]?).getD 0
    ∃ (t:MachineState) (k:Nat),Steps (image sg) s k k t ∧ k≤9 ∧ t.pc=atPC sg 0x346c ∧ t.getReg .x31=.ofNat 64 (min bound w) ∧
      RegsPreserved capChanges s t ∧ ∀a,t.getMem a=s.getMem a :=by
  let bound:=((rowCaps r j)[c.val]?).getD 0
  let sh:=RomParams.shape r j
  let u:=capPtrState sg s
  obtain ⟨step,uc,ptr,reg,ram⟩:=capPtr_run sg s pc
  have tab:∀(sg r:Bool) (j:Fin 12) (c:Fin 5),((if sg then 0xffd77e#64 else 0xffd784#64)+.ofNat 64 c.val)+
      ((BitVec.ofNat 64 (RomParams.shape r j) <<< 2)+.ofNat 64 (RomParams.shape r j))=locationAt sg (capsOff sg (RomParams.shape r j) c) :=by decide +kernel
  have atCap:u.getReg .x16=locationAt sg (capsOff sg sh c):=by rw [ptr,pos,shape];exact tab sg r j c
  have room:∀(sg r:Bool) (j:Fin 12) (c:Fin 5),capsOff sg (RomParams.shape r j) c<sizeFor sg :=by decide +kernel
  have valid:accessValid (u.getReg .x16) 1=true:=atCap ▸ byteAccess sg _ (room sg r j c)
  let v:=RowRead.next .limit u
  obtain ⟨load,vc,num,get,mem⟩:=RowRead.read sg .limit u uc valid
  obtain ⟨shapeVal,cap,_⟩:=row_loaded rom r j c
  rw [shapeVal] at cap
  have value:(v.getReg .x31).toNat=bound:=by
    have read:(u.getByte (u.getReg .x16)).toNat=(s.getByte (locationAt sg (capsOff sg sh c))).toNat:=by
      rw [atCap];unfold MachineState.getByte;rw [ram]
    exact num.trans (read.trans cap)
  let x:=chooseCapState sg v
  obtain ⟨branch,xc,held,keep⟩:=chooseCap_run sg v vc
  have f01:RegsPreserved capChanges s v:=reg.trans get (by decide) (by decide)
  have f02:RegsPreserved capChanges s x:=f01.trans held (by decide) (by decide)
  have all:∀a,x.getMem a=s.getMem a:=fun a=>(keep a).trans ((mem a).trans (ram a))
  have w25:v.getReg .x25=.ofNat 64 w:=(f01 _ (by decide)).trans mass
  have nat25:(v.getReg .x25).toNat=w:=by rw [w25,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have test:BitVec.ult (v.getReg .x31) (v.getReg .x25)=decide (bound<w):=by change decide (_<_)=_;rw [value,nat25]
  have direct:x.getReg .x31=.ofNat 64 bound:=(held _ (by decide)).trans (SuffixSteps.natword _ _ value)
  rw [test] at xc
  by_cases lt:bound<w
  · rw [decide_eq_true lt,if_pos rfl] at xc
    exact ⟨x,8,step.trans (load.trans branch),by decide,xc,by rwa [Nat.min_eq_left (Nat.le_of_lt lt)],f02,all⟩
  · rw [decide_eq_false lt,if_neg (by decide)] at xc
    obtain ⟨last,done,out,f3,m3⟩:=capWeight_run sg x xc
    exact ⟨_,9,step.trans (load.trans (branch.trans last)),by decide,done,
      by rw [out,f02 _ (by decide),mass,Nat.min_eq_right (Nat.le_of_not_gt lt)],f02.trans f3 (by decide) (by decide),fun a=>(m3 a).trans (all a)⟩
#print axioms limit
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Columns
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests WotsRank.Machine
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def trialWrites : List (Nat×Nat) := [(0xdffec0,0xdfff98),(0x10a0,0x10a8)]
def trialClobbers : List Reg := [.x5,.x6,.x10,.x11,.x12]
abbrev gateState (s : MachineState) := branchState (loadedState (addressState s))
abbrev answerState (s : MachineState) (x : BitVec 256) := gateState (writeHash (trialReady s) x)

theorem input_frame (s : MachineState) (sp : s.getReg .x2=0xdffea0#64)
    (ptr : s.getReg .x19=0x10a0#64) (ans : BitVec 256) :
    MemEqOutside trialWrites s (writeHash (trialReady s) ans) := by
  intro addr out
  have work:=out (0xdffec0,0xdfff98) (by simp [trialWrites])
  have low:=out (0x10a0,0x10a8) (by simp [trialWrites])
  have different (b : Word) (inside : (0xdffec0≤b.toNat ∧ b.toNat<0xdfff98) ∨ (0x10a0≤b.toNat ∧ b.toNat<0x10a8)) :
      addr≠b := by intro e;rw [e] at work low;omega
  have dst:=(trial_regs s sp).2.2.2.2
  rw [writeHash_getMem_ne _ _ _ (by rw [dst];apply different;decide) (by rw [dst];apply different;decide)
    (by rw [dst];apply different;decide) (by rw [dst];apply different;decide)]
  simp (disch:=decide) [trialReady,Result.toState,SymState.toState_getMem,trialSym.res,memEval,Addr.eval,E.eval,
    BinOp.eval,sp,ptr,different]

theorem gate_frame (s : MachineState) (sp : s.getReg .x2=0xdffea0#64) :
    MemEqOutside trialWrites s (gateState s) := by
  let t:=loadedState (addressState s)
  have tsp : t.getReg .x2=0xdffea0#64 := sp
  have tail : MemEqOutside [(0xdffee0,0xdffef8)] t (branchState t) :=
    stack_frame t branchSym.res.st _ _ tsp _ _ (by decide +kernel)
  have broader : MemEqOutside trialWrites t (branchState t) := tail.mono (by intro a out;simp [trialWrites] at out ⊢;omega)
  exact fun a out=>broader a out

theorem trial_frame (s : MachineState) (sp : s.getReg .x2=0xdffea0#64)
    (ptr : s.getReg .x19=0x10a0#64) (ans : BitVec 256) :
    MemEqOutside trialWrites s (answerState s ans) :=
  (input_frame s sp ptr ans).trans (gate_frame _ ((writeHash_getReg _ _ _).trans sp))

theorem trial_regs_held (s : MachineState) (ans : BitVec 256) :
    RegsPreserved trialClobbers s (answerState s ans) := by
  let u:=writeHash (trialReady s) ans
  let v:=addressState u
  let t:=loadedState v
  have p : RegsPreserved trialClobbers s (trialReady s) := SymState.regsPreserved (st:=trialSym.res.st) (by decide) s _
  have q : RegsPreserved trialClobbers u v := SymState.regsPreserved (st:=addressSym.res.st) (by decide) u _
  have r : RegsPreserved trialClobbers t (branchState t) := SymState.regsPreserved (st:=branchSym.res.st) (by decide) t _
  intro reg outside
  have ne : reg≠.x6 := fun h=>outside (h ▸ by decide)
  have rt : t.getReg reg=v.getReg reg := by
    simp only [t,loadedState,MachineState.getReg_setPC]
    apply MachineState.getReg_setReg_ne <;> first | exact ne | exact Ne.symm ne
  exact (r reg outside).trans (rt.trans ((q reg outside).trans ((writeHash_getReg _ _ _).trans (p reg outside))))

#print axioms trial_frame
#print axioms trial_regs_held
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests WotsRank.Machine
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem gate_endpoint (s : MachineState) (pc : s.pc=0x3288#64) (sp : s.getReg .x2=0xdffea0#64)
    (ptr : s.getReg .x15=0xdffec8#64) (base : s.getReg .x16=0xffd69e#64) (w : Word)
    (low : s.getMem 0xdffec0#64=w) (rom : Loaded true s) :
    let t:=gateState s
    Steps signImage s 16 16 t ∧ t.pc=dest w ∧ t.getReg .x10=w ∧
      t.getMem 0xdffee0#64=s.getMem 0xdffec8#64 ∧ t.getMem 0xdffee8#64=s.getMem 0xdffed0#64 ∧
      t.getMem 0xdffef0#64=s.getMem 0xdffed8#64 := by
  let t:=addressState s
  obtain ⟨stepA,pcA,aw,whereA,h1,h2,h3,regs,mem⟩:=address_run s pc sp ptr base w low
  have ro : Loaded true t := by
    intro i hi
    have read:=rom i hi
    unfold MachineState.getByte at read ⊢
    rw [mem];exact read
  obtain ⟨stepL,lim,regsL⟩:=load_run t pcA _ whereA ro
  let v:=loadedState t
  have g10 : v.getReg .x10=w := (regsL _ (by decide)).trans aw
  have vsp : v.getReg .x2=0xdffea0#64 := (regsL _ (by decide)).trans ((regs _ (by decide)).trans sp)
  obtain ⟨stepB,done,m1,m2,m3,regsB⟩:=branch_run v rfl vsp w g10 lim
  exact ⟨(stepA.trans stepL).trans stepB,done,(regsB _ (by decide)).trans g10,
    m1.trans ((regsL _ (by decide)).trans h1),m2.trans ((regsL _ (by decide)).trans h2),
    m3.trans ((regsL _ (by decide)).trans h3)⟩

theorem trial_endpoint (s : MachineState) (pc : s.pc=0x3228#64) (sp : s.getReg .x2=0xdffea0#64)
    (salt : Nat) (msg : Message) (ptr : s.getReg .x19=0x10a0#64)
    (low : s.getReg .x13 ^^^ s.getReg .x14=BitVec.ofNat 64 salt)
    (mid : s.getMem 0x10a8#64=BitVec.ofNat 64 (salt/2^64))
    (top : s.getMem 0x10b0#64=BitVec.ofNat 64 (salt/2^128)) (hm : MsgAt s msg)
    (dptr : s.getReg .x15=0xdffec8#64) (base : s.getReg .x16=0xffd69e#64) (rom : Loaded true s) :
    SimRun signImage s (qQuery (hmsgQuery salt msg)) 40 (fun t ans c=>
      t=answerState s ans ∧ t.pc=(if (decode ans).isNone then 0x32c8#64 else 0x32d8#64) ∧ t.getReg .x10=ans.extractLsb' 0 64 ∧
      t.getMem 0xdffee0#64=ans.extractLsb' 64 64 ∧ t.getMem 0xdffee8#64=ans.extractLsb' 128 64 ∧
      t.getMem 0xdffef0#64=ans.extractLsb' 192 64 ∧ c=⟨40,39+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  apply (trial_query s pc sp salt msg ptr low mid top hm).then_steps_var (M:=16)
  rintro t ans c ⟨rfl,rfl⟩ _
  let t:=writeHash (trialReady s) ans
  have here : t.pc=0x3288#64 := by rw [show t.pc=(trialReady s).pc+4#64 from writeHash_pc _ _,(trial_regs s sp).1];rfl
  have ur (r : Reg) : t.getReg r=(trialReady s).getReg r := writeHash_getReg _ _ _
  have words:=writeHash_getMem_words (trialReady s) ans
  rw [(trial_regs s sp).2.2.2.2] at words
  obtain ⟨a,b,c,e⟩:=words
  have q:=gate_endpoint t here ((ur .x2).trans sp) ((ur .x15).trans dptr) ((ur .x16).trans base)
    _ a (trial_rom s sp ptr ans rom)
  obtain ⟨steps,done,w,x,y,z⟩:=q
  exact ⟨16,16,_,le_rfl,steps,rfl,done.trans (decoded_dest ans),w,x.trans b,y.trans c,z.trans e,rfl⟩
#print axioms trial_endpoint
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests WotsRank.Machine
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

structure SearchEnv (s : MachineState) (x i : Nat) (msg : Message) : Prop where
  stack : s.getReg .x2=0xdffea0#64
  seed : s.getReg .x13=BitVec.ofNat 64 x
  count : s.getReg .x14=BitVec.ofNat 64 i
  digest : s.getReg .x15=0xdffec8#64
  table : s.getReg .x16=0xffd69e#64
  bound : s.getReg .x17=0x2000000#64
  salt : s.getReg .x19=0x10a0#64
  middle : s.getMem 0x10a8#64=BitVec.ofNat 64 (x/2^64)
  upper : s.getMem 0x10b0#64=BitVec.ofNat 64 (x/2^128)
  words : MsgAt s msg
  rom : Loaded true s

theorem env_after (s : MachineState) (x i : Nat) (msg : Message) (ans : BitVec 256)
    (env : SearchEnv s x i msg) : SearchEnv (answerState s ans) x i msg := by
  have regs:=trial_regs_held s ans
  have mem:=trial_frame s env.stack env.salt ans
  refine ⟨(regs _ (by decide)).trans env.stack,(regs _ (by decide)).trans env.seed,
    (regs _ (by decide)).trans env.count,(regs _ (by decide)).trans env.digest,(regs _ (by decide)).trans env.table,
    (regs _ (by decide)).trans env.bound,(regs _ (by decide)).trans env.salt,
    (mem _ (by decide)).trans env.middle,(mem _ (by decide)).trans env.upper,?_,?_⟩
  · intro j
    apply Eq.trans _ (env.words j)
    apply mem
    have := j.isLt
    simp [trialWrites,BitVec.toNat_ofNat];omega
  · apply preserve_rom env.rom
    intro addr out
    apply mem
    simp [trialWrites];omega

theorem attempt (s : MachineState) (x i : Nat) (msg : Message) (env : SearchEnv s x i msg)
    (pc : s.pc=0x3228#64) (lt : i<2^25) :
    SimRun signImage s (qQuery (hmsgQuery (x^^^i) msg)) 40 (fun t ans fee=>
      t=answerState s ans ∧ t.pc=(if (decode ans).isNone then 0x32c8#64 else 0x32d8#64) ∧
      SearchEnv t x i msg ∧ t.getReg .x10=ans.extractLsb' 0 64 ∧
      t.getMem 0xdffee0#64=ans.extractLsb' 64 64 ∧ t.getMem 0xdffee8#64=ans.extractLsb' 128 64 ∧
      t.getMem 0xdffef0#64=ans.extractLsb' 192 64 ∧ fee=⟨40,39+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  have a:=trial_endpoint s pc env.stack (x^^^i) msg env.salt
    (by rw [env.seed,env.count,xor_low])
    (by rw [xor_high x i 64 (by omega)];exact env.middle)
    (by rw [xor_high x i 128 (by omega)];exact env.upper) env.words env.digest env.table env.rom
  apply a.conseq le_rfl
  rintro t ans c ⟨rfl,done,raw⟩ _
  exact ⟨rfl,done,env_after s x i msg ans env,raw⟩

theorem next_env (s : MachineState) (x i : Nat) (msg : Message) (env : SearchEnv s x i msg)
    (pc : s.pc=0x32c8#64) (lt : i<2^25) :
    let t:=retryState s
    Steps signImage s 2 2 t ∧ t.pc=(if i+1=2^25 then 0x32d0#64 else 0x3228#64) ∧ SearchEnv t x (i+1) msg := by
  obtain ⟨steps,where',count,r,m⟩:=retry s pc i lt env.count env.bound
  refine ⟨steps,where',⟨(r _ (by decide)).trans env.stack,(r _ (by decide)).trans env.seed,count,
    (r _ (by decide)).trans env.digest,(r _ (by decide)).trans env.table,(r _ (by decide)).trans env.bound,
    (r _ (by decide)).trans env.salt,(m _).trans env.middle,(m _).trans env.upper,
    fun j=>(m _).trans (env.words j),preserve_rom env.rom (fun a _=>m a)⟩⟩

#print axioms attempt
#print axioms next_env
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests WotsRank.Machine
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def searchPC (rem : Nat) : Word := if rem=0 then 0x32d0#64 else 0x3228#64
def searchWork (rem : Nat) := 42*rem+2
def searchCycles (rem : Nat) := (41+ORACLE_QUERY_RISCV_CYCLES)*rem+2

def outcome (initial i rem : Nat) (msg : Message) (t : MachineState) (c : ExecCost) :
    Option (Nat×Nat×Decoded)→Prop
  | none=>t.pc=0x35f0#64 ∧ t.getReg .x10=1#64 ∧ c.calls=rem
  | some (salt,n,d)=>∃ ans,
    decode ans=some d ∧ salt = (initial ^^^ (n-1)) ∧ i < n ∧ n ≤ i+rem ∧ c.calls = n-i ∧
    t.pc=0x32d8#64 ∧ SearchEnv t initial (n-1) msg ∧ t.getReg .x10=ans.extractLsb' 0 64 ∧
    t.getMem 0xdffee0#64=ans.extractLsb' 64 64 ∧ t.getMem 0xdffee8#64=ans.extractLsb' 128 64 ∧
    t.getMem 0xdffef0#64=ans.extractLsb' 192 64

def seekPost (s : MachineState) (initial i rem : Nat) (msg : Message) (t : MachineState)
    (out : Option (Nat×Nat×Decoded)) (c : ExecCost) : Prop :=
  MemEqOutside trialWrites s t ∧ c.steps≤c.cycles ∧ c.cycles≤searchCycles rem ∧ c.calls=c.blocks ∧
  outcome initial i rem msg t c out

theorem seek (initial : Nat) (msg : Message) : ∀ (rem i : Nat) (s : MachineState), i+rem=2^25 →
    SearchEnv s initial i msg → s.pc=searchPC rem →
    SimRun signImage s (seekSalt (m:=OracleComp HashSpec) (fun q=>HashSpec.query q) msg initial i rem)
      (searchWork rem) (seekPost s initial i rem msg) := by
  intro rem
  induction rem with
  | zero=>
    intro i s _ _ pc
    obtain ⟨step,done,flag,_,mem⟩:=exhaust s pc
    apply (SimRun.of_steps_val none step).conseq (by decide)
    rintro u out c ⟨rfl,rfl,rfl⟩ _
    exact ⟨fun a _=>mem a,by decide,by decide,rfl,done,flag,rfl⟩
  | succ rem ih=>
    intro i s size env pc
    have first:=attempt s initial i msg env pc (by omega)
    let next : BitVec 256 → OracleComp HashSpec (Option (Nat×Nat×Decoded)) := fun a=>
      match decode a with
      | some d=>pure (some (initial^^^i,i+1,d))
      | none=>seekSalt (m:=OracleComp HashSpec) (fun q=>HashSpec.query q) msg initial (i+1) rem
    change SimRun signImage s (qQuery (hmsgQuery (initial^^^i) msg) >>= next) _ _
    let post := fun (t : MachineState) (a : BitVec 256) (_ : ExecCost) v out c=>
      MemEqOutside trialWrites t v ∧ c.steps≤c.cycles ∧ c.cycles≤2+searchCycles rem ∧ c.calls=c.blocks ∧
      outcome initial i (rem+1) msg v (ExecCost.add ⟨40,39+ORACLE_QUERY_RISCV_CYCLES,1,1⟩ c) out
    refine (first.bind (ideal₂:=next) (P₂:=post) (m₂:=2+searchWork rem) ?_).conseq (by unfold searchWork;omega) ?_
    · intro t ans c result _
      obtain ⟨rfl,rpc,env',a,b,d,e,rfl⟩:=result
      let t:=answerState s ans
      cases dec : decode ans with
      | some v=>
        have rpc' : t.pc=0x32d8#64 := rpc.trans (by simp only [dec,Option.isNone_some,Bool.false_eq_true,if_false])
        change SimRun signImage t (next ans) _ _
        simp only [next,dec]
        apply (SimRun.of_steps_val (some (initial^^^i,i+1,v)) (Steps.refl (image:=signImage) t)).conseq (by omega)
        rintro u out fee ⟨rfl,rfl,rfl⟩ _
        exact ⟨MemEqOutside.refl _ _,by decide,Nat.zero_le _,rfl,
          ans,dec,by rw [Nat.add_sub_cancel],by omega,by omega,by change 1=i+1-i;omega,rpc',by simpa using env',a,b,d,e⟩
      | none=>
        have rpc' : t.pc=0x32c8#64 := rpc.trans (by rw [dec];rfl)
        obtain ⟨step,where',fixed⟩:=next_env t initial i msg env' rpc' (by omega)
        have pc' : (retryState t).pc=searchPC rem := by
          rw [where',searchPC]
          by_cases h : rem=0 <;> simp [h] <;> omega
        have sub:=ih (i+1) (retryState t) (by omega) fixed pc'
        change SimRun signImage t (next ans) _ _
        simp only [next,dec]
        apply (SimRun.steps_then step sub).conseq le_rfl
        rintro u out fee ⟨c',⟨frame,cheap,cBound,calls,sat⟩,_,rfl⟩ _
        refine ⟨fun addr outside=>frame addr outside,?_,?_,by change 0+c'.calls=0+c'.blocks;rw [calls],?_⟩
        · change 2+c'.steps≤2+c'.cycles;omega
        · change 2+c'.cycles≤2+searchCycles rem;omega
        · cases out with
          | none=>
            obtain ⟨done,flag,ct⟩:=sat
            exact ⟨done,flag,by change 1+(0+c'.calls)=rem+1;omega⟩
          | some v=>
            obtain ⟨salt,n,dig⟩:=v
            obtain ⟨raw,hit,salt',lower,upper,ct,rest⟩:=sat
            exact ⟨raw,hit,salt',by omega,by omega,by change 1+(0+c'.calls)=n-i;omega,rest⟩
    · rintro u out fee ⟨t,a,fc,cc,⟨rfl,_,_,_,_,_,_,rfl⟩,_,⟨frame,cheap,cBound,calls,sat⟩,_,rfl⟩ _
      refine ⟨(trial_frame s env.stack env.salt a).trans frame,?_,?_,?_,sat⟩
      · change 40+cc.steps≤39+ORACLE_QUERY_RISCV_CYCLES+cc.cycles
        have := (by decide : 1≤ORACLE_QUERY_RISCV_CYCLES);omega
      · change 39+ORACLE_QUERY_RISCV_CYCLES+cc.cycles≤searchCycles (rem+1)
        simp only [searchCycles,Nat.mul_succ] at cBound ⊢
        omega
      · change 1+cc.calls=1+cc.blocks;rw [calls]
#print axioms seek
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests WotsRank.Machine
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem trial_salt (s:MachineState) (x i:Nat) (msg:Message) (env:SearchEnv s x i msg) (ans:BitVec 256) :
    (answerState s ans).getMem 0x10a0#64=BitVec.ofNat 64 (x^^^i) :=by
  let u:=writeHash (trialReady s) ans
  let t:=loadedState (addressState u)
  have sp:t.getReg .x2=0xdffea0#64:=(writeHash_getReg (trialReady s) ans .x2).trans env.stack
  have gate:MemEqOutside [(0xdffee0,0xdffef8)] t (branchState t):=
    stack_frame t branchSym.res.st _ _ sp _ _ (by decide +kernel)
  have commit:(trialReady s).getMem 0x10a0#64=s.getReg .x13 ^^^ s.getReg .x14:=by
    simp [trialReady,Result.toState,SymState.toState_getMem,trialSym.res,memEval,Addr.eval,E.eval,
      BinOp.eval,env.stack,env.salt]
  have dst:=(trial_regs s env.stack).2.2.2.2
  have heldSalt:u.getMem 0x10a0#64=(trialReady s).getMem 0x10a0#64:=
    writeHash_getMem_ne _ _ _ (by rw [dst];decide) (by rw [dst];decide) (by rw [dst];decide) (by rw [dst];decide)
  rw [←xor_low,←env.seed,←env.count]
  exact (gate 0x10a0#64 (by decide)).trans (heldSalt.trans commit)
#print axioms trial_salt
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests WotsRank.Machine
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def safeOutcome (initial i rem : Nat) (msg : Message) (t : MachineState) (c : ExecCost) :
    Option (Nat×Nat×Decoded)→Prop
  | none=>t.pc=0x35f0#64 ∧ t.getReg .x10=1#64 ∧ c.calls=rem ∧ t.getReg .x2=0xdffea0#64
  | some (salt,n,d)=>∃ ans,
    decode ans=some d ∧ salt = (initial ^^^ (n-1)) ∧ i < n ∧ n ≤ i+rem ∧ c.calls = n-i ∧
    t.pc=0x32d8#64 ∧ SearchEnv t initial (n-1) msg ∧ t.getReg .x10=ans.extractLsb' 0 64 ∧
    t.getMem 0xdffee0#64=ans.extractLsb' 64 64 ∧ t.getMem 0xdffee8#64=ans.extractLsb' 128 64 ∧
    t.getMem 0xdffef0#64=ans.extractLsb' 192 64 ∧ t.getMem 0x10a0#64=.ofNat 64 salt

def safePost (s : MachineState) (initial i rem : Nat) (msg : Message) (t : MachineState)
    (out : Option (Nat×Nat×Decoded)) (c : ExecCost) : Prop :=
  MemEqOutside trialWrites s t ∧ c.steps≤c.cycles ∧ c.cycles≤searchCycles rem ∧ c.calls=c.blocks ∧
  safeOutcome initial i rem msg t c out

theorem safe_seek (initial : Nat) (msg : Message) : ∀ (rem i : Nat) (s : MachineState), i+rem=2^25 →
    SearchEnv s initial i msg → s.pc=searchPC rem →
    SimRun signImage s (seekSalt (m:=OracleComp HashSpec) (fun q=>HashSpec.query q) msg initial i rem)
      (searchWork rem) (safePost s initial i rem msg) := by
  intro rem
  induction rem with
  | zero=>
    intro i s _ env pc
    obtain ⟨step,done,flag,held,mem⟩:=exhaust s pc
    apply (SimRun.of_steps_val none step).conseq (by decide)
    rintro u out c ⟨rfl,rfl,rfl⟩ _
    exact ⟨fun a _=>mem a,by decide,by decide,rfl,done,flag,rfl,(held _ (by decide)).trans env.stack⟩
  | succ rem ih=>
    intro i s size env pc
    have first:=attempt s initial i msg env pc (by omega)
    let next : BitVec 256 → OracleComp HashSpec (Option (Nat×Nat×Decoded)) := fun a=>
      match decode a with
      | some d=>pure (some (initial^^^i,i+1,d))
      | none=>seekSalt (m:=OracleComp HashSpec) (fun q=>HashSpec.query q) msg initial (i+1) rem
    change SimRun signImage s (qQuery (hmsgQuery (initial^^^i) msg) >>= next) _ _
    let post := fun (t : MachineState) (a : BitVec 256) (_ : ExecCost) v out c=>
      MemEqOutside trialWrites t v ∧ c.steps≤c.cycles ∧ c.cycles≤2+searchCycles rem ∧ c.calls=c.blocks ∧
      safeOutcome initial i (rem+1) msg v (ExecCost.add ⟨40,39+ORACLE_QUERY_RISCV_CYCLES,1,1⟩ c) out
    refine (first.bind (ideal₂:=next) (P₂:=post) (m₂:=2+searchWork rem) ?_).conseq (by unfold searchWork;omega) ?_
    · intro t ans c result _
      obtain ⟨rfl,rpc,env',a,b,d,e,rfl⟩:=result
      let t:=answerState s ans
      cases dec : decode ans with
      | some v=>
        have rpc' : t.pc=0x32d8#64 := rpc.trans (by simp only [dec,Option.isNone_some,Bool.false_eq_true,if_false])
        change SimRun signImage t (next ans) _ _
        simp only [next,dec]
        apply (SimRun.of_steps_val (some (initial^^^i,i+1,v)) (Steps.refl (image:=signImage) t)).conseq (by omega)
        rintro u out fee ⟨rfl,rfl,rfl⟩ _
        exact ⟨MemEqOutside.refl _ _,by decide,Nat.zero_le _,rfl,
          ans,dec,by rw [Nat.add_sub_cancel],by omega,by omega,by change 1=i+1-i;omega,rpc',by simpa using env',a,b,d,e,trial_salt s initial i msg env ans⟩
      | none=>
        have rpc' : t.pc=0x32c8#64 := rpc.trans (by rw [dec];rfl)
        obtain ⟨step,where',fixed⟩:=next_env t initial i msg env' rpc' (by omega)
        have pc' : (retryState t).pc=searchPC rem := by
          rw [where',searchPC]
          by_cases h : rem=0 <;> simp [h] <;> omega
        have sub:=ih (i+1) (retryState t) (by omega) fixed pc'
        change SimRun signImage t (next ans) _ _
        simp only [next,dec]
        apply (SimRun.steps_then step sub).conseq le_rfl
        rintro u out fee ⟨c',⟨frame,cheap,cBound,calls,sat⟩,_,rfl⟩ _
        refine ⟨fun addr outside=>frame addr outside,?_,?_,by change 0+c'.calls=0+c'.blocks;rw [calls],?_⟩
        · change 2+c'.steps≤2+c'.cycles;omega
        · change 2+c'.cycles≤2+searchCycles rem;omega
        · cases out with
          | none=>
            obtain ⟨done,flag,ct,stack⟩:=sat
            exact ⟨done,flag,by change 1+(0+c'.calls)=rem+1;omega,stack⟩
          | some v=>
            obtain ⟨salt,n,dig⟩:=v
            obtain ⟨raw,hit,salt',lower,upper,ct,rest⟩:=sat
            exact ⟨raw,hit,salt',by omega,by omega,by change 1+(0+c'.calls)=n-i;omega,rest⟩
    · rintro u out fee ⟨t,a,fc,cc,⟨rfl,_,_,_,_,_,_,rfl⟩,_,⟨frame,cheap,cBound,calls,sat⟩,_,rfl⟩ _
      refine ⟨(trial_frame s env.stack env.salt a).trans frame,?_,?_,?_,sat⟩
      · change 40+cc.steps≤39+ORACLE_QUERY_RISCV_CYCLES+cc.cycles
        have := (by decide : 1≤ORACLE_QUERY_RISCV_CYCLES);omega
      · change 39+ORACLE_QUERY_RISCV_CYCLES+cc.cycles≤searchCycles (rem+1)
        simp only [searchCycles,Nat.mul_succ] at cBound ⊢
        omega
      · change 1+cc.calls=1+cc.blocks;rw [calls]
#print axioms safe_seek
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate
end

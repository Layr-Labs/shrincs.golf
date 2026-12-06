import ShrincsGolfCandidate.Caps2833.Forest.Decode
import ShrincsGolfCandidate.F5_2871.Machine.Base
import ShrincsGolfCandidate.Caps2833.Verify.Code
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833.Address
set_option autoImplicit false

/-- The shared 224-byte Forest object filled by decode_hash on both executables. -/
structure DecodedState (s:MachineState) (d:Decoded) : Prop where
  height : s.getWord32 0x1b0000=.ofNat 32 (3+d.route.toNat)
  owner : s.getWord32 0x1b0004=.ofNat 32 d.owner
  route : s.getWord32 0x1b0008=.ofNat 32 d.route.toNat
  owners : ∀j:Fin 12,s.getWord32 (0x1b000c#64+.ofNat 64 (4*j.val))=.ofNat 32 (ownerAt d j)
  leaves : ∀j:Fin 12,s.getWord32 (0x1b003c#64+.ofNat 64 (4*j.val))=.ofNat 32 (d.leaves j)
  offsets : ∀j:Fin 12,s.getWord32 (0x1b006c#64+.ofNat 64 (4*j.val))=.ofNat 32 (offset j)
  digits : ∀(j:Fin 12)(k:Fin 5),s.getByte (0x1b009c#64+.ofNat 64 (5*j.val+k.val))=.ofNat 8 (d.digits j k)
  position : s.getMem 0x1b00d8=.ofNat 64 (flat d.position)
end ShrincsGolfCandidate.Caps2833.Forest.Physical
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

def hmsgWords : List (BitVec 32) := [
  0x00001537#32, 0x0805041b#32, 0x03043503#32, 0x00851513#32, 0x00350513#32,
  0x0ca13423#32, 0x0c013823#32, 0x02043503#32, 0x0ca13c23#32, 0x02843503#32,
  0x0ea13023#32, 0x03003503#32, 0x0ea13423#32, 0x03803503#32, 0x0ea13823#32,
  0x04003503#32, 0x0ea13c23#32, 0x04803503#32, 0x10a13023#32, 0x0c810513#32,
  0x04000593#32, 0x08810613#32, 0x00000293#32]
theorem hmsgCode : CodeAt verifyImage 0x2a3c#64 hmsgWords :=
  Verify.Code.codeAt 1679 hmsgWords (by decide) (by decide +kernel)

shrincs_block hmsgSym := symRun { noAlias := true } hmsgWords 0x2a3c#64 24
abbrev hmsgReady (s : MachineState) := hmsgSym.res.toState s
abbrev forestSp : Word := 0xdffe90#64
abbrev hmsgSrc : Word := 0xdfff58#64
abbrev hmsgDst : Word := 0xdfff18#64

theorem hmsg_steps (s : MachineState) (pc : s.pc = 0x2a3c#64) (sp : s.getReg .x2 = forestSp) :
    Steps verifyImage s 23 23 (hmsgReady s) := by
  apply symRun_sound hmsgSym hmsgCode s pc
  simp [Result.obligs, hmsgSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp, forestSp] <;> decide

theorem hmsg_regs (s : MachineState) (sp : s.getReg .x2=forestSp) :
    (hmsgReady s).pc=0x2a98#64 ∧ (hmsgReady s).getReg .x5=0#64 ∧
    (hmsgReady s).getReg .x10=hmsgSrc ∧ (hmsgReady s).getReg .x11=64#64 ∧
    (hmsgReady s).getReg .x12=hmsgDst := by
  simp [hmsgReady,Result.toState,SymState.toState_getReg,SymState.toState_pc,hmsgSym.res,
    RegFile.get,E.eval,BinOp.eval,sp,forestSp,hmsgSrc,hmsgDst]

theorem hmsg_words (s : MachineState) (sp : s.getReg .x2=forestSp) :
    (hmsgReady s).getMem (hmsgSrc+0#64)=((s.getMem 0x10b0#64 <<< 8)+3#64) ∧
    (hmsgReady s).getMem (hmsgSrc+8#64)=0#64 ∧
    (hmsgReady s).getMem (hmsgSrc+16#64)=s.getMem 0x10a0#64 ∧
    (hmsgReady s).getMem (hmsgSrc+24#64)=s.getMem 0x10a8#64 ∧
    (hmsgReady s).getMem (hmsgSrc+32#64)=s.getMem 0x30#64 ∧
    (hmsgReady s).getMem (hmsgSrc+40#64)=s.getMem 0x38#64 ∧
    (hmsgReady s).getMem (hmsgSrc+48#64)=s.getMem 0x40#64 ∧
    (hmsgReady s).getMem (hmsgSrc+56#64)=s.getMem 0x48#64 := by
  simp [hmsgReady,Result.toState,SymState.toState_getMem,hmsgSym.res,memEval,Addr.eval,E.eval,
    BinOp.eval,sp,forestSp,hmsgSrc]

theorem hmsg_fetch (s : MachineState) (sp : s.getReg .x2=forestSp) :
    fetch verifyImage (hmsgReady s)=some (.base .ECALL) :=
  (CodeAt.fetch (Verify.Code.codeAt 1702 [0x73#32] (by decide) (by decide +kernel))
    _ (hmsg_regs s sp).1).trans rfl

#print axioms hmsg_steps
#print axioms hmsg_words
end ShrincsGolfCandidate.Caps2833.Forest.Physical
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

private def saltStartWords : List (BitVec 32) := [0xe9010113#32, 0x16113423#32, 0x16813023#32, 0x14913c23#32, 0x15213823#32, 0x15313423#32, 0x15413023#32, 0x13513c23#32, 0x13613823#32, 0x13713423#32, 0x13813023#32, 0x11913c23#32, 0x11a13823#32, 0x11b13423#32, 0xfffff097#32, 0x364080e7#32]
theorem saltStartAt : CodeAt verifyImage 0x29f0#64 saltStartWords :=
  Verify.Code.codeAt 1660 saltStartWords (by decide) (by decide +kernel)
shrincs_block saltStartSym := symRun {} saltStartWords 0x29f0#64 17
abbrev saltStartState (s : MachineState) := saltStartSym.res.toState s
private def saltReturnWords : List (BitVec 32) := [0x00050593#32, 0x00100513#32, 0x72059063#32]
theorem saltReturnAt : CodeAt verifyImage 0x2a30#64 saltReturnWords :=
  Verify.Code.codeAt 1676 saltReturnWords (by decide) (by decide +kernel)
shrincs_block saltReturnSym := symRun {} saltReturnWords 0x2a30#64 4
abbrev saltReturnState (s : MachineState) := saltReturnSym.res.toState s
private def forestReturnWords : List (BitVec 32) := [0x16813083#32, 0x16013403#32, 0x15813483#32, 0x15013903#32, 0x14813983#32, 0x14013a03#32, 0x13813a83#32, 0x13013b03#32, 0x12813b83#32, 0x12013c03#32, 0x11813c83#32, 0x11013d03#32, 0x10813d83#32, 0x17010113#32, 0x00008067#32]
theorem forestReturnAt : CodeAt verifyImage 0x3158#64 forestReturnWords :=
  Verify.Code.codeAt 2134 forestReturnWords (by decide) (by decide +kernel)
shrincs_block forestReturnSym := symRun {} forestReturnWords 0x3158#64 16
abbrev forestReturnState (s : MachineState) := forestReturnSym.res.toState s

def slotReg (i : Fin 13) : Reg := (![.x1,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27] : Fin 13 → Reg) i

def savedRegAt (s : MachineState) (i : Fin 13) := s.getMem (.ofNat 64 (0xe00000-8*(i.val+1)))

def CallerSaved (input s : MachineState) := ∀ i : Fin 13, savedRegAt s i=input.getReg (slotReg i)

end ShrincsGolfCandidate.Caps2833.Forest.Physical
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

/-- An address known from the single stack register and literal displacements. -/
def stackValue (sp : Word) : E → Option Word
  | .c x => some x
  | .reg .x2 => some sp
  | .bin .add x y => return (← stackValue sp x)+(← stackValue sp y)
  | _ => none

theorem stackValue_sound (s : MachineState) (sp : Word) (frame : s.getReg .x2=sp) :
    ∀ (e : E) (x : Word), stackValue sp e=some x → e.eval s=x := by
  intro e
  induction e with
  | c v => intro x eq;simpa [stackValue,E.eval] using eq
  | reg r => intro x eq;cases r <;> simp [stackValue] at eq;simpa [E.eval,←eq] using frame
  | bin op a b ih₁ ih₂ =>
    intro x eq
    cases op <;> simp only [stackValue] at eq
    all_goals try contradiction
    cases ha : stackValue sp a with
    | none => simp [ha] at eq
    | some va =>
      cases hb : stackValue sp b with
      | none => simp [ha,hb] at eq
      | some vb =>
        have ab : va+vb=x := by simpa [ha,hb] using eq
        simpa [E.eval,BinOp.eval,ih₁ va ha,ih₂ vb hb] using ab
  | ld _ _ | un _ _ _ | ite _ _ _ _ _ _ _ _ _ => intro x eq;contradiction

def fixedAddr (sp : Word) (a : Addr) : Option Word :=
  match a.base with
  | none => some a.off
  | some e => return (←stackValue sp e)+a.off

theorem fixedAddr_sound (s : MachineState) (sp : Word) (frame : s.getReg .x2=sp)
    (a : Addr) (v : Word) (eq : fixedAddr sp a=some v) : a.eval s=v := by
  rcases a with ⟨_ | e,off⟩
  · simpa [fixedAddr,Addr.eval] using eq
  · cases h : stackValue sp e with
    | none => simp [fixedAddr,h] at eq
    | some t => simpa [fixedAddr,h,Addr.eval,stackValue_sound s sp frame e t h] using eq

def inStackRange (sp : Word) (lo hi : Nat) (kv : Addr × E) : Bool :=
  (fixedAddr sp kv.1).any (fun a=>decide (lo≤a.toNat ∧ a.toNat<hi))

theorem stack_frame (s : MachineState) (st : SymState) (pc sp : Word) (frame : s.getReg .x2=sp)
    (lo hi : Nat) (checked : st.mem.all (inStackRange sp lo hi)=true) :
    MemEqOutside [(lo,hi)] s (st.toState s pc) := by
  apply SymState.memEqOutside s pc
  intro kv hk a ha eq
  have hh:=(List.all_eq_true.mp checked) kv hk
  have out:=ha (lo,hi) (by simp)
  cases hv : fixedAddr sp kv.1 with
  | none => simp [inStackRange,hv] at hh
  | some v =>
    have inside : lo≤v.toNat ∧ v.toNat<hi := by simpa [inStackRange,hv] using hh
    rw [eq,fixedAddr_sound s sp frame _ _ hv] at out
    exact out.elim (Nat.not_lt_of_ge inside.1) (Nat.not_le_of_lt inside.2)

/-- Find a preserved register in a symbolic list of writes, in newest-first order. -/
def savedAt (sp a : Word) : SymMem → Option Reg
  | [] => none
  | (key,e)::xs => do
    let dest ← fixedAddr sp key
    if a=dest then
      match e with | .reg r => some r | _ => none
    else savedAt sp a xs

theorem savedAt_sound (s : MachineState) (sp a : Word) (frame : s.getReg .x2=sp) :
    ∀ (ws : SymMem) (r : Reg), savedAt sp a ws=some r → memEval s ws a=s.getReg r := by
  intro ws
  induction ws with
  | nil => intro r eq;contradiction
  | cons kv tail ih =>
    rcases kv with ⟨addr,e⟩
    intro r eq
    cases hd : fixedAddr sp addr with
    | none => simp [savedAt,hd] at eq
    | some v =>
      have target:=fixedAddr_sound s sp frame addr v hd
      by_cases h : a=v
      · cases e <;> simp [savedAt,hd,h] at eq
        simpa [memEval,target,h,E.eval,eq]
      · simp [savedAt,hd,h] at eq
        simpa [memEval,target,h] using ih r eq

def restoredFrom (sp : Word) : E → Option Word
  | .ld addr => stackValue sp addr
  | _ => none

theorem restoredFrom_sound (s : MachineState) (sp : Word) (frame : s.getReg .x2=sp)
    (e : E) (a : Word) (eq : restoredFrom sp e=some a) : e.eval s=s.getMem a := by
  cases e <;> simp only [restoredFrom] at eq
  all_goals try contradiction
  exact congrArg s.getMem (stackValue_sound s sp frame _ _ eq)
end ShrincsGolfCandidate.Caps2833.Forest.Physical
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 150000

def stackValid (sp : Word) : Oblig → Bool
  | .valid a w => (fixedAddr sp a).any (accessValid · w)
  | .align8 e => (stackValue sp e).any (fun b=>decide (b.toNat%8=0))
  | .ne a b => (fixedAddr sp a).any (fun x=>(fixedAddr sp b).any (fun y=>x != y))

theorem stackValid_sound (s : MachineState) (sp : Word) (frame : s.getReg .x2=sp)
    (xs : List Oblig) (cert : xs.all (stackValid sp)=true) : Oblig.all s xs := by
  apply (Oblig.all_iff s _).2
  intro o h
  have v:=(List.all_eq_true.mp cert) o h
  cases o with
  | valid a w =>
    cases f : fixedAddr sp a with
    | none => simp [stackValid,f] at v
    | some x => simpa [stackValid,f,Oblig.holds,fixedAddr_sound s sp frame _ _ f] using v
  | align8 e =>
    cases f : stackValue sp e with
    | none => simp [stackValid,f] at v
    | some x => simpa [stackValid,f,Oblig.holds,stackValue_sound s sp frame _ _ f] using v
  | ne a b =>
    cases f : fixedAddr sp a with
    | none => simp [stackValid,f] at v
    | some x =>
      cases g : fixedAddr sp b with
      | none => simp [stackValid,f,g] at v
      | some y =>
        simpa [stackValid,f,g,Oblig.holds,fixedAddr_sound s sp frame _ _ f,fixedAddr_sound s sp frame _ _ g] using v
end ShrincsGolfCandidate.Caps2833.Forest.Physical
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem forest_entry_steps (s : MachineState) (pc : s.pc = 0x29f0#64)
    (sp : s.getReg .x2 = 0xe00000#64) :
    Steps verifyImage s 16 16 (saltStartState s) ∧ (saltStartState s).pc=0x1d8c#64 ∧
      (saltStartState s).getReg .x1=0x2a30#64 ∧ (saltStartState s).getReg .x2=forestSp := by
  refine ⟨?_,rfl,rfl,?_⟩
  · apply symRun_sound saltStartSym saltStartAt s pc
    exact stackValid_sound s _ sp _ (by decide +kernel)
  · simp [saltStartState,Result.toState,SymState.toState_getReg,saltStartSym.res,RegFile.get,E.eval,BinOp.eval,sp,forestSp]

theorem forest_return_steps (s : MachineState) (pc : s.pc=0x3158#64) (sp : s.getReg .x2=forestSp)
    (link : s.getMem 0xdffff8#64=0x100c#64) :
    Steps verifyImage s 15 15 (forestReturnState s) ∧ (forestReturnState s).pc=0x100c#64 ∧
    (forestReturnState s).getReg .x1=0x100c#64 ∧ (forestReturnState s).getReg .x2=0xe00000#64 ∧
    (forestReturnState s).getReg .x10=s.getReg .x10 ∧ ∀ a,(forestReturnState s).getMem a=s.getMem a := by
  refine ⟨?_,?_,?_,?_,rfl,fun _=>rfl⟩
  · apply symRun_sound forestReturnSym forestReturnAt s pc
    exact stackValid_sound s _ sp _ (by decide +kernel)
  · simp [forestReturnState,Result.toState,SymState.toState_pc,forestReturnSym.res,E.eval,BinOp.eval,sp,forestSp,link]
  · simp [forestReturnState,Result.toState,SymState.toState_getReg,forestReturnSym.res,RegFile.get,E.eval,BinOp.eval,sp,forestSp,link]
  · simp [forestReturnState,Result.toState,SymState.toState_getReg,forestReturnSym.res,RegFile.get,E.eval,BinOp.eval,sp,forestSp]

#print axioms forest_entry_steps
#print axioms forest_return_steps
end ShrincsGolfCandidate.Caps2833.Forest.Physical
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem salt_return (s : MachineState) (pc : s.pc=0x2a30#64) (ok : s.getReg .x10=0#64) :
    let t := saltReturnState s
    Steps verifyImage s 3 3 t ∧ t.pc=0x2a3c#64 ∧ (∀ a, t.getMem a=s.getMem a) ∧ RegsPreserved [.x10,.x11] s t := by
  refine ⟨symRun_sound saltReturnSym saltReturnAt s pc (by trivial),?_,fun _=>rfl,SymState.regsPreserved (by decide) s _⟩
  simp [saltReturnState,Result.toState,SymState.toState_pc,saltReturnSym.res,E.eval,CmpOp.eval,ok]

theorem forest_return (entry s : MachineState) (pc : s.pc=0x3158#64) (sp : s.getReg .x2=forestSp)
    (link : entry.getReg .x1=0x100c#64) (saved : CallerSaved entry s) :
    let t:=forestReturnState s
    Steps verifyImage s 15 15 t ∧ t.pc=0x100c#64 ∧ t.getReg .x1=0x100c#64 ∧ t.getReg .x2=0xe00000#64 ∧
      t.getReg .x10=s.getReg .x10 ∧ (∀ a,t.getMem a=s.getMem a) ∧
      ∀ i : Fin 13,t.getReg (slotReg i)=entry.getReg (slotReg i) := by
  have ra : s.getMem 0xdffff8#64=0x100c#64 := (saved 0).trans link
  obtain ⟨steps,pc',link',sp',flag,mem⟩:=forest_return_steps s pc sp ra
  refine ⟨steps,pc',link',sp',flag,mem,?_⟩
  have cert : ∀ i : Fin 13, restoredFrom forestSp (forestReturnSym.res.st.regs.get (slotReg i))=
      some (.ofNat 64 (0xe00000-8*(i.val+1))) := by decide +kernel
  intro i
  rw [←saved i]
  simp only [forestReturnState,Result.toState,SymState.toState_getReg]
  exact restoredFrom_sound s _ sp _ _ (cert i)
#print axioms forest_return
end ShrincsGolfCandidate.Caps2833.Forest.Physical
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem salt_start (s : MachineState) (pc : s.pc=0x29f0#64) (sp : s.getReg .x2=0xe00000#64) :
    let t := saltStartState s
    Steps verifyImage s 16 16 t ∧ t.pc=0x1d8c#64 ∧ t.getReg .x1=0x2a30#64 ∧
    t.getReg .x2=forestSp ∧ CallerSaved s t ∧ MemEqOutside [(0xdfff98,0xe00000)] s t := by
  obtain ⟨steps,pc',link,sp'⟩:=forest_entry_steps s pc sp
  refine ⟨steps,pc',link,sp',?_,?_⟩
  · have cert : ∀ i : Fin 13, savedAt 0xe00000#64 (.ofNat 64 (0xe00000-8*(i.val+1)))
          saltStartSym.res.st.mem=some (slotReg i) := by decide +kernel
    intro i
    exact savedAt_sound s _ _ sp _ _ (cert i)
  · exact stack_frame s saltStartSym.res.st _ _ sp _ _ (by decide +kernel)
#print axioms salt_start
end ShrincsGolfCandidate.Caps2833.Forest.Physical
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 160000
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

def routeOf (w : Word) : Bool := decide (33285996544 ≤ w.toNat % 137438953472)
def gateAddr (r : Bool) : Word := if r then 0xffd740#64 else 0xffd73e#64
def gatePC (w : Word) : Word :=
  if w.toNat / 137438953472 ≥ gateSize (routeOf w) then 0x3158#64 else 0x2ad0#64

theorem gate_bits (w : Word) :
    (((w <<< 27) >>> 57).ult 31#64) = !(routeOf w) := by
  change decide ((((w <<< 27) >>> 57).toNat)<31) = !decide (33285996544≤w.toNat%137438953472)
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  by_cases h : 33285996544≤w.toNat%137438953472 <;> simp [h] <;> omega

def gateTableAt (s : MachineState) : Prop :=
  s.getMem 0xffd738#64=0x093f040103010101#64 ∧ s.getMem 0xffd740#64=0x0f090909090a05cc#64

theorem gate_table_value (s : MachineState) (tab : gateTableAt s) (r : Bool) :
    (s.getHalfword (gateAddr r)).zeroExtend 64 = BitVec.ofNat 64 (gateSize r) := by
  cases r
  · change ((s.getMem 0xffd738#64).extractLsb' 48 16).zeroExtend 64=2367#64
    rw [tab.1]; decide
  · change ((s.getMem 0xffd740#64).extractLsb' 0 16).zeroExtend 64=1484#64
    rw [tab.2]; decide


end ShrincsGolfCandidate.Caps2833.Forest.Physical
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 160000
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

def gateAddressWords : List (BitVec 32) := [0x08813503#32, 0x01b51593#32, 0x0395d593#32, 0x01f5b593#32, 0x0015c593#32, 0x00159593#32, 0x00ffb617#32, 0xc8a60613#32, 0x00b605b3#32]
theorem gateAddressAt : CodeAt verifyImage 0x2a9c#64 gateAddressWords :=
  Verify.Code.codeAt 1703 gateAddressWords (by decide) (by decide +kernel)
shrincs_block gateAddressSym := symRun {} gateAddressWords 0x2a9c#64 10
def gateLoadWords : List (BitVec 32) := [0x0005d583#32]
theorem gateLoadAt : CodeAt verifyImage 0x2ac0#64 gateLoadWords :=
  Verify.Code.codeAt 1712 gateLoadWords (by decide) (by decide +kernel)
def gateBranchWords : List (BitVec 32) := [0x02555613#32, 0x00100513#32, 0x68b67663#32]
theorem gateBranchAt : CodeAt verifyImage 0x2ac4#64 gateBranchWords :=
  Verify.Code.codeAt 1713 gateBranchWords (by decide) (by decide +kernel)
shrincs_block gateBranchSym := symRun {} gateBranchWords 0x2ac4#64 4


end ShrincsGolfCandidate.Caps2833.Forest.Physical
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 80000
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false


abbrev gateAddressState (s : MachineState) := gateAddressSym.res.toState s
theorem gate_address (s : MachineState) (pc : s.pc=0x2a9c#64) (sp : s.getReg .x2=forestSp)
    (w : Word) (input : s.getMem hmsgDst=w) :
    let u:=gateAddressState s
    Steps verifyImage s 9 9 u ∧ u.pc=0x2ac0#64 ∧ u.getReg .x10=w ∧ u.getReg .x11=gateAddr (routeOf w) ∧
       RegsPreserved [.x10,.x11,.x12] s u := by
  let u := gateAddressState s
  refine ⟨?_,rfl,?_,?_,SymState.regsPreserved (by decide) s _⟩
  · apply symRun_sound gateAddressSym gateAddressAt s pc
    simp [Result.obligs,gateAddressSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp,forestSp] <;> decide
  · simpa [gateAddressState,Result.toState,SymState.toState_getReg,gateAddressSym.res,RegFile.get,E.eval,BinOp.eval,sp,forestSp,hmsgDst] using input
  · simp [gateAddressState,Result.toState,SymState.toState_getReg,gateAddressSym.res,RegFile.get,E.eval,BinOp.eval,sp,forestSp]
    simp only [hmsgDst] at input
    rw [input]
    trace_state
    rw [gate_bits]
    cases routeOf w <;> decide

end ShrincsGolfCandidate.Caps2833.Forest.Physical
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 80000
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false


abbrev gateBranchState (s : MachineState) := gateBranchSym.res.toState s
theorem gate_branch (s : MachineState) (pc : s.pc=0x2ac4#64) (w : Word)
    (v10 : s.getReg .x10=w) (v11 : s.getReg .x11=BitVec.ofNat 64 (gateSize (routeOf w))) :
    let t := gateBranchState s
    Steps verifyImage s 3 3 t ∧ t.pc=gatePC w ∧ t.getReg .x10=1#64 ∧ RegsPreserved [.x10,.x12] s t := by
  refine ⟨symRun_sound gateBranchSym gateBranchAt s pc (by trivial),?_,rfl,SymState.regsPreserved (by decide) s _⟩
  change (if !BitVec.ult (s.getReg .x10 >>> 37) (s.getReg .x11) then 0x3158#64 else 0x2ad0#64)=_
  rw [v10,v11]
  simp only [gatePC,BitVec.ult,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat]
  cases routeOf w <;> simp [gateSize] <;> split <;> split <;> omega

end ShrincsGolfCandidate.Caps2833.Forest.Physical
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 80000
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false


abbrev gateLoadState (s : MachineState) := (s.setReg .x11 ((s.getHalfword (s.getReg .x11)).zeroExtend 64)).setPC 0x2ac4#64

theorem gate_load (s : MachineState) (pc : s.pc=0x2ac0#64) (r : Bool)
    (adr : s.getReg .x11=gateAddr r) (table : gateTableAt s) :
    Steps verifyImage s 1 1 (gateLoadState s) ∧ (gateLoadState s).getReg .x11=BitVec.ofNat 64 (gateSize r) ∧
      RegsPreserved [.x11] s (gateLoadState s) := by
  have ok : accessValid (s.getReg .x11) 2=true := by rw [adr];cases r <;> decide
  have hf : fetch verifyImage s=some (.base (.LHU .x11 .x11 0)) := CodeAt.fetch_at gateLoadAt 0 0x0005d583#32 rfl s pc
  refine ⟨Steps.step hf ?_ (Steps.refl _),?_,?_⟩
  · simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,signExtend12,pc,ok,gateLoadState]
  · change (s.getHalfword (s.getReg .x11)).zeroExtend 64=_
    rw [adr]; exact gate_table_value s table _
  · intro q hq
    have ne : q ≠ .x11 := by simpa using hq
    simp only [gateLoadState,MachineState.getReg_setPC]
    apply MachineState.getReg_setReg_ne <;> first | exact ne | exact Ne.symm ne

end ShrincsGolfCandidate.Caps2833.Forest.Physical
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 80000
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

theorem gate_steps (s : MachineState) (pc : s.pc=0x2a9c#64) (sp : s.getReg .x2=forestSp)
    (tab : gateTableAt s) (w : Word) (input : s.getMem hmsgDst=w) :
    ∃ t, Steps verifyImage s 13 13 t ∧ t.pc=gatePC w ∧ t.getReg .x10=1#64 ∧
      (∀ a, t.getMem a=s.getMem a) ∧ RegsPreserved [.x10,.x11,.x12] s t := by

  let u:=gateAddressState s
  let v:=gateLoadState u
  let t:=gateBranchState v
  have ha:=gate_address s pc sp w input
  have ah : gateTableAt u := by
    change u.getMem _=_ ∧ u.getMem _=_
    simpa only [gateTableAt,u,gateAddressState,Result.toState,SymState.toState_getMem,gateAddressSym.res,memEval] using tab
  have hl:=gate_load u ha.2.1 (routeOf w) ha.2.2.2.1 ah
  have vw : v.getReg .x10=w := (hl.2.2 .x10 (by decide)).trans ha.2.2.1
  have hb:=gate_branch v rfl w vw hl.2.1
  have first : Steps verifyImage s 10 10 v := ha.1.trans hl.1
  have last : Steps verifyImage s 13 13 t := first.trans hb.1
  refine ⟨t,last,hb.2.1,hb.2.2.1,?_,?_⟩
  · intro a
    change (gateBranchState v).getMem a=s.getMem a
    simp only [gateBranchState,Result.toState,SymState.toState_getMem,gateBranchSym.res,memEval]
    change u.getMem a=s.getMem a
    simp only [u,gateAddressState,Result.toState,SymState.toState_getMem,gateAddressSym.res,memEval]
  · intro r hr
    simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at hr
    have e1:=hb.2.2.2 r (by simp [hr.1,hr.2.2])
    have e2:=hl.2.2 r (by simp [hr.2.1])
    have e3:=ha.2.2.2.2 r (by simp [hr.1,hr.2.1,hr.2.2])
    exact e1.trans (e2.trans e3)
#print axioms gate_steps

end ShrincsGolfCandidate.Caps2833.Forest.Physical
end

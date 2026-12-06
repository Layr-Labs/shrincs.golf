import ShrincsGolfCandidate.Caps2833.WirePackProof.Body00
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic
import ShrincsGolfCandidate.Caps2833.Verify.Code

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.SimplexRank
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def p2a60Words : List (BitVec 32) := [0x02071713#32,0x02f73733#32,0x00175e13#32]
theorem p2a60At : CodeAt signImage 0x2a60#64 p2a60Words :=
  Code.codeAt 1688 p2a60Words (by decide) (by decide +kernel)
shrincs_block p2a60Sym := symRun {noAlias:=true} p2a60Words 0x2a60#64 4
abbrev p2a60 (s : MachineState) := p2a60Sym.res.toState s
theorem p2a60_steps (s : MachineState) (p : s.pc=0x2a60#64) :
    Steps signImage s 3 6 (p2a60 s) := symRun_sound p2a60Sym p2a60At s p (by trivial)

def p2a6cWords : List (BitVec 32) := [0x01088833#32,0xfff8071b#32,0xffd73e93#32,0x00280713#32,0x00180793#32,0x02079793#32,0x02071713#32,0x02f73733#32,0x00175713#32,0x02081793#32,0x0207d793#32,0x02f70733#32,0xaaaab7b7#32,0xaab7879b#32,0x02079893#32]
theorem p2a6cAt : CodeAt signImage 0x2a6c#64 p2a6cWords :=
  Code.codeAt 1691 p2a6cWords (by decide) (by decide +kernel)
shrincs_block p2a6cSym := symRun {noAlias:=true} p2a6cWords 0x2a6c#64 16
abbrev p2a6c (s : MachineState) := p2a6cSym.res.toState s
theorem p2a6c_steps (s : MachineState) (p : s.pc=0x2a6c#64) :
    Steps signImage s 15 21 (p2a6c s) := symRun_sound p2a6cSym p2a6cAt s p (by trivial)

def p2aacWords : List (BitVec 32) := [0x011787b3#32,0x02f73733#32,0x00175f93#32]
theorem p2aacAt : CodeAt signImage 0x2aac#64 p2aacWords :=
  Code.codeAt 1707 p2aacWords (by decide) (by decide +kernel)
shrincs_block p2aacSym := symRun {noAlias:=true} p2aacWords 0x2aac#64 4
abbrev p2aac (s : MachineState) := p2aacSym.res.toState s
theorem p2aac_steps (s : MachineState) (p : s.pc=0x2aac#64) :
    Steps signImage s 3 6 (p2aac s) := symRun_sound p2aacSym p2aacAt s p (by trivial)

def p2ab8Words : List (BitVec 32) := [0x010f0833#32,0xfff8071b#32,0xffc73f13#32,0x00380713#32,0x00280893#32,0x02089893#32,0x02071713#32,0x03173733#32,0x00175713#32,0x00180893#32,0x02089893#32,0x0208d893#32,0x03170733#32,0x02f73733#32,0x00175713#32,0x02081813#32,0x02085793#32,0x02f70733#32,0x00275413#32]
theorem p2ab8At : CodeAt signImage 0x2ab8#64 p2ab8Words :=
  Code.codeAt 1710 p2ab8Words (by decide) (by decide +kernel)
shrincs_block p2ab8Sym := symRun {noAlias:=true} p2ab8Words 0x2ab8#64 20
abbrev p2ab8 (s : MachineState) := p2ab8Sym.res.toState s
theorem p2ab8_steps (s : MachineState) (p : s.pc=0x2ab8#64) :
    Steps signImage s 19 31 (p2ab8 s) := symRun_sound p2ab8Sym p2ab8At s p (by trivial)
end ShrincsGolfCandidate.Caps2833.WirePackProof.SimplexRank
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.SimplexRank
open Block ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
theorem viewReg (R : Result) (s : MachineState) (k : Reg) (nz : k≠.x0) :
    (R.toState s).getReg k = (R.st.regs.get k).eval s := by cases k <;> first | rfl | contradiction

theorem b2a48_x7 (s : MachineState) : (b2a48 s).getReg .x7 =
    (BinOp.eval .sltu (BinOp.eval (.w .add) (BinOp.eval .add (s.getReg .x16) (s.getReg .x6)) 18446744073709551615#64) 18446744073709551614#64) := by
  have E : b2a48Sym.res.st.regs.get .x7=(.bin .sltu (.bin (.w .add) (.bin .add (.reg .x16) (.reg .x6)) (.c 18446744073709551615#64)) (.c 18446744073709551614#64)) := rfl
  change (b2a48Sym.res.toState s).getReg .x7=_
  rw [viewReg _ _ _ (by decide),E]
  rfl

theorem b2a48_x14 (s : MachineState) : (b2a48 s).getReg .x14 =
    (BinOp.eval .add (BinOp.eval .add (s.getReg .x16) (s.getReg .x6)) 1#64) := by
  have E : b2a48Sym.res.st.regs.get .x14=(.bin .add (.bin .add (.reg .x16) (.reg .x6)) (.c 1#64)) := rfl
  change (b2a48Sym.res.toState s).getReg .x14=_
  rw [viewReg _ _ _ (by decide),E]
  rfl

theorem b2a48_x15 (s : MachineState) : (b2a48 s).getReg .x15 =
    (BinOp.eval .sll (BinOp.eval .add (s.getReg .x16) (s.getReg .x6)) 32#64) := by
  have E : b2a48Sym.res.st.regs.get .x15=(.bin .sll (.bin .add (.reg .x16) (.reg .x6)) (.c 32#64)) := rfl
  change (b2a48Sym.res.toState s).getReg .x15=_
  rw [viewReg _ _ _ (by decide),E]
  rfl

theorem b2a48_x16 (s : MachineState) : (b2a48 s).getReg .x16 =
    (BinOp.eval .add (s.getReg .x16) (s.getReg .x6)) := by
  have E : b2a48Sym.res.st.regs.get .x16=(.bin .add (.reg .x16) (.reg .x6)) := rfl
  change (b2a48Sym.res.toState s).getReg .x16=_
  rw [viewReg _ _ _ (by decide),E]
  rfl

theorem p2a60_x14 (s : MachineState) : (p2a60 s).getReg .x14 =
    (BinOp.eval .mulhu (BinOp.eval .sll (s.getReg .x14) 32#64) (s.getReg .x15)) := by
  have E : p2a60Sym.res.st.regs.get .x14=(.bin .mulhu (.bin .sll (.reg .x14) (.c 32#64)) (.reg .x15)) := rfl
  change (p2a60Sym.res.toState s).getReg .x14=_
  rw [viewReg _ _ _ (by decide),E]
  rfl

theorem p2a60_x28 (s : MachineState) : (p2a60 s).getReg .x28 =
    (BinOp.eval .srl (BinOp.eval .mulhu (BinOp.eval .sll (s.getReg .x14) 32#64) (s.getReg .x15)) 1#64) := by
  have E : p2a60Sym.res.st.regs.get .x28=(.bin .srl (.bin .mulhu (.bin .sll (.reg .x14) (.c 32#64)) (.reg .x15)) (.c 1#64)) := rfl
  change (p2a60Sym.res.toState s).getReg .x28=_
  rw [viewReg _ _ _ (by decide),E]
  rfl

theorem p2a6c_x14 (s : MachineState) : (p2a6c s).getReg .x14 =
    (BinOp.eval .mul (BinOp.eval .srl (BinOp.eval .mulhu (BinOp.eval .sll (BinOp.eval .add (BinOp.eval .add (s.getReg .x17) (s.getReg .x16)) 2#64) 32#64) (BinOp.eval .sll (BinOp.eval .add (BinOp.eval .add (s.getReg .x17) (s.getReg .x16)) 1#64) 32#64)) 1#64) (BinOp.eval .srl (BinOp.eval .sll (BinOp.eval .add (s.getReg .x17) (s.getReg .x16)) 32#64) 32#64)) := by
  have E : p2a6cSym.res.st.regs.get .x14=(.bin .mul (.bin .srl (.bin .mulhu (.bin .sll (.bin .add (.bin .add (.reg .x17) (.reg .x16)) (.c 2#64)) (.c 32#64)) (.bin .sll (.bin .add (.bin .add (.reg .x17) (.reg .x16)) (.c 1#64)) (.c 32#64))) (.c 1#64)) (.bin .srl (.bin .sll (.bin .add (.reg .x17) (.reg .x16)) (.c 32#64)) (.c 32#64))) := rfl
  change (p2a6cSym.res.toState s).getReg .x14=_
  rw [viewReg _ _ _ (by decide),E]
  rfl

theorem p2a6c_x15 (s : MachineState) : (p2a6c s).getReg .x15 =
    18446744072277895851#64 := by
  have E : p2a6cSym.res.st.regs.get .x15=(.c 18446744072277895851#64) := rfl
  change (p2a6cSym.res.toState s).getReg .x15=_
  rw [viewReg _ _ _ (by decide),E]
  rfl

theorem p2a6c_x16 (s : MachineState) : (p2a6c s).getReg .x16 =
    (BinOp.eval .add (s.getReg .x17) (s.getReg .x16)) := by
  have E : p2a6cSym.res.st.regs.get .x16=(.bin .add (.reg .x17) (.reg .x16)) := rfl
  change (p2a6cSym.res.toState s).getReg .x16=_
  rw [viewReg _ _ _ (by decide),E]
  rfl

theorem p2a6c_x17 (s : MachineState) : (p2a6c s).getReg .x17 =
    12297829383904690176#64 := by
  have E : p2a6cSym.res.st.regs.get .x17=(.c 12297829383904690176#64) := rfl
  change (p2a6cSym.res.toState s).getReg .x17=_
  rw [viewReg _ _ _ (by decide),E]
  rfl

theorem p2a6c_x29 (s : MachineState) : (p2a6c s).getReg .x29 =
    (BinOp.eval .sltu (BinOp.eval (.w .add) (BinOp.eval .add (s.getReg .x17) (s.getReg .x16)) 18446744073709551615#64) 18446744073709551613#64) := by
  have E : p2a6cSym.res.st.regs.get .x29=(.bin .sltu (.bin (.w .add) (.bin .add (.reg .x17) (.reg .x16)) (.c 18446744073709551615#64)) (.c 18446744073709551613#64)) := rfl
  change (p2a6cSym.res.toState s).getReg .x29=_
  rw [viewReg _ _ _ (by decide),E]
  rfl

theorem p2aac_x14 (s : MachineState) : (p2aac s).getReg .x14 =
    (BinOp.eval .mulhu (s.getReg .x14) (BinOp.eval .add (s.getReg .x15) (s.getReg .x17))) := by
  have E : p2aacSym.res.st.regs.get .x14=(.bin .mulhu (.reg .x14) (.bin .add (.reg .x15) (.reg .x17))) := rfl
  change (p2aacSym.res.toState s).getReg .x14=_
  rw [viewReg _ _ _ (by decide),E]
  rfl

theorem p2aac_x15 (s : MachineState) : (p2aac s).getReg .x15 =
    (BinOp.eval .add (s.getReg .x15) (s.getReg .x17)) := by
  have E : p2aacSym.res.st.regs.get .x15=(.bin .add (.reg .x15) (.reg .x17)) := rfl
  change (p2aacSym.res.toState s).getReg .x15=_
  rw [viewReg _ _ _ (by decide),E]
  rfl

theorem p2aac_x31 (s : MachineState) : (p2aac s).getReg .x31 =
    (BinOp.eval .srl (BinOp.eval .mulhu (s.getReg .x14) (BinOp.eval .add (s.getReg .x15) (s.getReg .x17))) 1#64) := by
  have E : p2aacSym.res.st.regs.get .x31=(.bin .srl (.bin .mulhu (.reg .x14) (.bin .add (.reg .x15) (.reg .x17))) (.c 1#64)) := rfl
  change (p2aacSym.res.toState s).getReg .x31=_
  rw [viewReg _ _ _ (by decide),E]
  rfl

theorem p2ab8_x8 (s : MachineState) : (p2ab8 s).getReg .x8 =
    (BinOp.eval .srl (BinOp.eval .mul (BinOp.eval .srl (BinOp.eval .mulhu (BinOp.eval .mul (BinOp.eval .srl (BinOp.eval .mulhu (BinOp.eval .sll (BinOp.eval .add (BinOp.eval .add (s.getReg .x30) (s.getReg .x16)) 3#64) 32#64) (BinOp.eval .sll (BinOp.eval .add (BinOp.eval .add (s.getReg .x30) (s.getReg .x16)) 2#64) 32#64)) 1#64) (BinOp.eval .srl (BinOp.eval .sll (BinOp.eval .add (BinOp.eval .add (s.getReg .x30) (s.getReg .x16)) 1#64) 32#64) 32#64)) (s.getReg .x15)) 1#64) (BinOp.eval .srl (BinOp.eval .sll (BinOp.eval .add (s.getReg .x30) (s.getReg .x16)) 32#64) 32#64)) 2#64) := by
  have E : p2ab8Sym.res.st.regs.get .x8=(.bin .srl (.bin .mul (.bin .srl (.bin .mulhu (.bin .mul (.bin .srl (.bin .mulhu (.bin .sll (.bin .add (.bin .add (.reg .x30) (.reg .x16)) (.c 3#64)) (.c 32#64)) (.bin .sll (.bin .add (.bin .add (.reg .x30) (.reg .x16)) (.c 2#64)) (.c 32#64))) (.c 1#64)) (.bin .srl (.bin .sll (.bin .add (.bin .add (.reg .x30) (.reg .x16)) (.c 1#64)) (.c 32#64)) (.c 32#64))) (.reg .x15)) (.c 1#64)) (.bin .srl (.bin .sll (.bin .add (.reg .x30) (.reg .x16)) (.c 32#64)) (.c 32#64))) (.c 2#64)) := rfl
  change (p2ab8Sym.res.toState s).getReg .x8=_
  rw [viewReg _ _ _ (by decide),E]
  rfl

theorem p2ab8_x14 (s : MachineState) : (p2ab8 s).getReg .x14 =
    (BinOp.eval .mul (BinOp.eval .srl (BinOp.eval .mulhu (BinOp.eval .mul (BinOp.eval .srl (BinOp.eval .mulhu (BinOp.eval .sll (BinOp.eval .add (BinOp.eval .add (s.getReg .x30) (s.getReg .x16)) 3#64) 32#64) (BinOp.eval .sll (BinOp.eval .add (BinOp.eval .add (s.getReg .x30) (s.getReg .x16)) 2#64) 32#64)) 1#64) (BinOp.eval .srl (BinOp.eval .sll (BinOp.eval .add (BinOp.eval .add (s.getReg .x30) (s.getReg .x16)) 1#64) 32#64) 32#64)) (s.getReg .x15)) 1#64) (BinOp.eval .srl (BinOp.eval .sll (BinOp.eval .add (s.getReg .x30) (s.getReg .x16)) 32#64) 32#64)) := by
  have E : p2ab8Sym.res.st.regs.get .x14=(.bin .mul (.bin .srl (.bin .mulhu (.bin .mul (.bin .srl (.bin .mulhu (.bin .sll (.bin .add (.bin .add (.reg .x30) (.reg .x16)) (.c 3#64)) (.c 32#64)) (.bin .sll (.bin .add (.bin .add (.reg .x30) (.reg .x16)) (.c 2#64)) (.c 32#64))) (.c 1#64)) (.bin .srl (.bin .sll (.bin .add (.bin .add (.reg .x30) (.reg .x16)) (.c 1#64)) (.c 32#64)) (.c 32#64))) (.reg .x15)) (.c 1#64)) (.bin .srl (.bin .sll (.bin .add (.reg .x30) (.reg .x16)) (.c 32#64)) (.c 32#64))) := rfl
  change (p2ab8Sym.res.toState s).getReg .x14=_
  rw [viewReg _ _ _ (by decide),E]
  rfl

theorem p2ab8_x15 (s : MachineState) : (p2ab8 s).getReg .x15 =
    (BinOp.eval .srl (BinOp.eval .sll (BinOp.eval .add (s.getReg .x30) (s.getReg .x16)) 32#64) 32#64) := by
  have E : p2ab8Sym.res.st.regs.get .x15=(.bin .srl (.bin .sll (.bin .add (.reg .x30) (.reg .x16)) (.c 32#64)) (.c 32#64)) := rfl
  change (p2ab8Sym.res.toState s).getReg .x15=_
  rw [viewReg _ _ _ (by decide),E]
  rfl

theorem p2ab8_x16 (s : MachineState) : (p2ab8 s).getReg .x16 =
    (BinOp.eval .sll (BinOp.eval .add (s.getReg .x30) (s.getReg .x16)) 32#64) := by
  have E : p2ab8Sym.res.st.regs.get .x16=(.bin .sll (.bin .add (.reg .x30) (.reg .x16)) (.c 32#64)) := rfl
  change (p2ab8Sym.res.toState s).getReg .x16=_
  rw [viewReg _ _ _ (by decide),E]
  rfl

theorem p2ab8_x17 (s : MachineState) : (p2ab8 s).getReg .x17 =
    (BinOp.eval .srl (BinOp.eval .sll (BinOp.eval .add (BinOp.eval .add (s.getReg .x30) (s.getReg .x16)) 1#64) 32#64) 32#64) := by
  have E : p2ab8Sym.res.st.regs.get .x17=(.bin .srl (.bin .sll (.bin .add (.bin .add (.reg .x30) (.reg .x16)) (.c 1#64)) (.c 32#64)) (.c 32#64)) := rfl
  change (p2ab8Sym.res.toState s).getReg .x17=_
  rw [viewReg _ _ _ (by decide),E]
  rfl

theorem p2ab8_x30 (s : MachineState) : (p2ab8 s).getReg .x30 =
    (BinOp.eval .sltu (BinOp.eval (.w .add) (BinOp.eval .add (s.getReg .x30) (s.getReg .x16)) 18446744073709551615#64) 18446744073709551612#64) := by
  have E : p2ab8Sym.res.st.regs.get .x30=(.bin .sltu (.bin (.w .add) (.bin .add (.reg .x30) (.reg .x16)) (.c 18446744073709551615#64)) (.c 18446744073709551612#64)) := rfl
  change (p2ab8Sym.res.toState s).getReg .x30=_
  rw [viewReg _ _ _ (by decide),E]
  rfl

theorem b2b14_x5 (s : MachineState) : (b2b14 s).getReg .x5 =
    (BinOp.eval .add (s.getReg .x5) 16762100#64) := by
  have E : b2b14Sym.res.st.regs.get .x5=(.bin .add (.reg .x5) (.c 16762100#64)) := rfl
  change (b2b14Sym.res.toState s).getReg .x5=_
  rw [viewReg _ _ _ (by decide),E]
  rfl

theorem b2b14_x6 (s : MachineState) : (b2b14 s).getReg .x6 =
    (BinOp.eval (.w .add) (BinOp.eval .and (BinOp.eval (.w .sub) 0#64 (s.getReg .x30)) (s.getReg .x8)) (BinOp.eval .add (BinOp.eval .and (BinOp.eval (.w .sub) 0#64 (s.getReg .x29)) (s.getReg .x31)) (BinOp.eval .add (BinOp.eval .and (BinOp.eval (.w .sub) 0#64 (s.getReg .x7)) (s.getReg .x28)) (s.getReg .x6)))) := by
  have E : b2b14Sym.res.st.regs.get .x6=(.bin (.w .add) (.bin .and (.bin (.w .sub) (.c 0#64) (.reg .x30)) (.reg .x8)) (.bin .add (.bin .and (.bin (.w .sub) (.c 0#64) (.reg .x29)) (.reg .x31)) (.bin .add (.bin .and (.bin (.w .sub) (.c 0#64) (.reg .x7)) (.reg .x28)) (.reg .x6)))) := rfl
  change (b2b14Sym.res.toState s).getReg .x6=_
  rw [viewReg _ _ _ (by decide),E]
  rfl

theorem b2b14_x7 (s : MachineState) : (b2b14 s).getReg .x7 =
    (BinOp.eval .and (BinOp.eval (.w .sub) 0#64 (s.getReg .x30)) (s.getReg .x8)) := by
  have E : b2b14Sym.res.st.regs.get .x7=(.bin .and (.bin (.w .sub) (.c 0#64) (.reg .x30)) (.reg .x8)) := rfl
  change (b2b14Sym.res.toState s).getReg .x7=_
  rw [viewReg _ _ _ (by decide),E]
  rfl

theorem b2b14_x9 (s : MachineState) : (b2b14 s).getReg .x9 =
    16762100#64 := by
  have E : b2b14Sym.res.st.regs.get .x9=(.c 16762100#64) := rfl
  change (b2b14Sym.res.toState s).getReg .x9=_
  rw [viewReg _ _ _ (by decide),E]
  rfl

theorem b2b44_x7 (s : MachineState) : (b2b44 s).getReg .x7 =
    4#64 := by
  have E : b2b44Sym.res.st.regs.get .x7=(.c 4#64) := rfl
  change (b2b44Sym.res.toState s).getReg .x7=_
  rw [viewReg _ _ _ (by decide),E]
  rfl

theorem b2b44_x18 (s : MachineState) : (b2b44 s).getReg .x18 =
    8#64 := by
  have E : b2b44Sym.res.st.regs.get .x18=(.c 8#64) := rfl
  change (b2b44Sym.res.toState s).getReg .x18=_
  rw [viewReg _ _ _ (by decide),E]
  rfl

theorem b2b44_x19 (s : MachineState) : (b2b44 s).getReg .x19 =
    18446744073709551615#64 := by
  have E : b2b44Sym.res.st.regs.get .x19=(.c 18446744073709551615#64) := rfl
  change (b2b44Sym.res.toState s).getReg .x19=_
  rw [viewReg _ _ _ (by decide),E]
  rfl

theorem b2b44_x20 (s : MachineState) : (b2b44 s).getReg .x20 =
    36079#64 := by
  have E : b2b44Sym.res.st.regs.get .x20=(.c 36079#64) := rfl
  change (b2b44Sym.res.toState s).getReg .x20=_
  rw [viewReg _ _ _ (by decide),E]
  rfl

theorem b2b44_x28 (s : MachineState) : (b2b44 s).getReg .x28 =
    (BinOp.eval .add (s.getReg .x2) 36#64) := by
  have E : b2b44Sym.res.st.regs.get .x28=(.bin .add (.reg .x2) (.c 36#64)) := rfl
  change (b2b44Sym.res.toState s).getReg .x28=_
  rw [viewReg _ _ _ (by decide),E]
  rfl

theorem b2b44_x29 (s : MachineState) : (b2b44 s).getReg .x29 =
    36864#64 := by
  have E : b2b44Sym.res.st.regs.get .x29=(.c 36864#64) := rfl
  change (b2b44Sym.res.toState s).getReg .x29=_
  rw [viewReg _ _ _ (by decide),E]
  rfl

theorem b2b44_x31 (s : MachineState) : (b2b44 s).getReg .x31 =
    (BinOp.eval .add (s.getReg .x2) 148#64) := by
  have E : b2b44Sym.res.st.regs.get .x31=(.bin .add (.reg .x2) (.c 148#64)) := rfl
  change (b2b44Sym.res.toState s).getReg .x31=_
  rw [viewReg _ _ _ (by decide),E]
  rfl
end ShrincsGolfCandidate.Caps2833.WirePackProof.SimplexRank
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 650000

structure Block where
  pc : Word
  code : List (BitVec 32)
  deriving Repr, Lean.ToExpr
structure Chain where
  st : SymState
  guards : List (E × Word)
  steps : Nat
  cycles : Nat
  deriving Repr, Lean.ToExpr

def next (last : Word) : List Block → Word
  | [] => last
  | b::_ => b.pc

def walk (cfg : Config) (last : Word) : List Block → SymState → Option Chain
  | [],σ => some ⟨σ,[],0,0⟩
  | b::bs,σ => do
    let r ← symRunAux cfg b.code b.pc b.code.length σ
    let u ← walk cfg last bs r.st
    return ⟨u.st,(r.pc,next last bs)::u.guards,r.steps+u.steps,r.cycles+u.cycles⟩

theorem sound (cfg : Config) (im : Image) (s : MachineState) (last : Word) :
    ∀ (bs : List Block) (σ : SymState) (t : Chain), walk cfg last bs σ=some t →
    (∀ b∈bs, CodeAt im b.pc b.code) →
    (∀ o∈t.st.obl,o.holds s) →
    (∀ g∈t.guards,g.1.eval s=g.2) →
    Steps im (σ.toState s (next last bs)) t.steps t.cycles (t.st.toState s last) ∧ σ.obl⊆t.st.obl := by
  intro bs
  induction bs with
  | nil =>
    intro σ t h _ _ _
    simp only [walk,Option.some.injEq] at h
    subst t
    exact ⟨Steps.refl _,List.Subset.refl _⟩
  | cons b bs ih =>
    intro σ t h code obs gs
    cases e : symRunAux cfg b.code b.pc b.code.length σ with
    | none => simp [walk,e] at h
    | some r =>
      cases f : walk cfg last bs r.st with
      | none => simp [walk,e,f] at h
      | some u =>
        simp [walk,e,f] at h
        subst t
        have sub := ih r.st u f (fun a ha=>code a (List.mem_cons_of_mem _ ha)) obs
          (fun g hg=>gs g (List.mem_cons_of_mem _ hg))
        have first := symRunAux_sound cfg im s b.code b.pc b.code.length σ r e
          (code b (List.mem_cons_self)) (fun o ho=>obs o (sub.2 ho))
        have eqpc := gs (r.pc,next last bs) (List.mem_cons_self)
        have run := first.1
        unfold Result.toState at run
        rw [eqpc] at run
        exact ⟨run.trans sub.1,List.Subset.trans first.2.1 sub.2⟩

end ShrincsGolfCandidate.Caps2833.WirePath
end

section
namespace ShrincsGolfCandidate.Caps2833.WireRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv WirePath
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
def width : Block := ⟨7680#64,[0x02000313#32,0x00068293#32,0x0066e463#32]⟩
theorem width_code : CodeAt verifyImage width.pc width.code := Verify.Code.codeAt 896 width.code (by decide) (by decide +kernel)
def cap : Block := ⟨7692#64,[0x02000293#32]⟩
theorem cap_code : CodeAt verifyImage cap.pc cap.code := Verify.Code.codeAt 899 cap.code (by decide) (by decide +kernel)
def index : Block := ⟨7696#64,[0x0067539b#32,0x00f39663#32]⟩
theorem index_code : CodeAt verifyImage index.pc index.code := Verify.Code.codeAt 900 index.code (by decide) (by decide +kernel)
def read : Block := ⟨7712#64,[0x00339313#32,0x05033303#32,0x03977e13#32,0x005e0ebb#32,0x01c35333#32,0xfb0ee2e3#32]⟩
theorem read_code : CodeAt verifyImage read.pc read.code := Verify.Code.codeAt 904 read.code (by decide) (by decide +kernel)
def cross : Block := ⟨7736#64,[0x00138393#32,0xf8f394e3#32]⟩
theorem cross_code : CodeAt verifyImage cross.pc cross.code := Verify.Code.codeAt 910 cross.code (by decide) (by decide +kernel)
def splice : Block := ⟨7620#64,[0x00339393#32,0x0503b383#32,0x41c00e3b#32,0x01c393b3#32,0x0063e333#32]⟩
theorem splice_code : CodeAt verifyImage splice.pc splice.code := Verify.Code.codeAt 881 splice.code (by decide) (by decide +kernel)
def row (i : Nat) : List Block := [width] ++ (if i=17 then [] else [cap]) ++ [index,read] ++
    (if i%2=0 then [cross,splice] else [])

theorem row_code (i : Nat) (b : Block) (h : b∈row i) : CodeAt verifyImage b.pc b.code := by
  have H : b=width ∨ b=cap ∨ b=index ∨ b=read ∨ b=cross ∨ b=splice := by
    by_cases z : i=17 <;> by_cases ev : i%2=0 <;> simp [row,z,ev] at h <;> tauto
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl
  · exact width_code
  · exact cap_code
  · exact index_code
  · exact read_code
  · exact cross_code
  · exact splice_code

def seed (i : Nat) : SymState := {SymState.init with regs := {
    RegFile.init with r13:=.c (.ofNat 64 (545-32*i)), r14:=.c (.ofNat 64 (19897+32*i)),
                      r15:=.c 354, r16:=.c 65, r17:=.c 0xffffffffffffffff#64}}

def guardOK (g : E × Word) : Bool := match g.1 with
  | .c v => v==g.2
  | _ => false

theorem guard_sound {g : E × Word} (ok : guardOK g=true) (s : MachineState) : g.1.eval s=g.2 := by
  obtain ⟨e,pc⟩:=g
  cases e <;> simp [guardOK,E.eval] at ok ⊢
  exact ok

def fixed (i : Nat) : Option Result := do
  let t ← walk {} 0x1dd8 (row i) (seed i)
  if t.guards.all guardOK then
    some ⟨t.st,.c 0x1dd8,.endOfCode,t.steps,t.cycles⟩
  else none

theorem fixed_run {i : Nat} {t : Result} (e : fixed i=some t) (s : MachineState)
    (obs : t.obligs s) : Steps verifyImage ((seed i).toState s 0x1e00) t.steps t.cycles (t.toState s) := by
  unfold fixed at e
  cases w : walk {} 0x1dd8 (row i) (seed i) with
  | none => rw [w] at e;cases e
  | some u =>
    rw [w] at e
    change (if u.guards.all guardOK then some ⟨u.st,.c 0x1dd8,.endOfCode,u.steps,u.cycles⟩ else none)=some t at e
    by_cases ok : u.guards.all guardOK=true
    · simp only [ok,if_true,Option.some.injEq] at e
      subst t
      have g (a : E×Word) (ha : a∈u.guards) := guard_sound (List.all_eq_true.mp ok a ha) s
      exact (sound {} verifyImage s 0x1dd8 _ _ _ w (row_code i) ((Oblig.all_iff _ _).mp obs) g).1
    · rw [if_neg ok] at e;cases e
end ShrincsGolfCandidate.Caps2833.WireRows
end

import ShrincsGolfCandidate.Caps2833.WireHighSecond
import ShrincsGolfCandidate.Caps2833.WirePackNodeSuffix
import ShrincsGolfCandidate.Caps2833.WirePackSaltWrites
import ShrincsGolfCandidate.Caps2833.WirePackProof.Body14
import ShrincsGolfCandidate.Caps2833.WirePutImages
import ShrincsGolfCandidate.Caps2833.WirePackGroupsFields

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV F5Caps2833.Wire.Limbs
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
private theorem code_2f74 : CodeAt signImage 0x2f74#64 [0x00000b13#32] :=
  Signer.Code.codeAt 2013 _ (by decide) (by decide +kernel)
theorem edge2f74 (s : MachineState) (p:s.pc=0x2f74#64) :
    Steps signImage s 1 1 ((s.setReg .x22 (0#64)).setPC 0x2f78#64) := by
  have hit:=CodeAt.fetch_at code_2f74 0 0x00000b13#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.alu .x22 .add (.reg .x0) (.imm 0#64))) rfl]
  change some ((s.setReg .x22 (s.getReg .x0+0#64)).setPC (s.pc+4#64))=_
  rw [p] <;>rfl
private theorem code_2f78 : CodeAt signImage 0x2f78#64 [0x00070a93#32] :=
  Signer.Code.codeAt 2014 _ (by decide) (by decide +kernel)
theorem edge2f78 (s : MachineState) (p:s.pc=0x2f78#64) :
    Steps signImage s 1 1 ((s.setReg .x21 (s.getReg .x14)).setPC 0x2f7c#64) := by
  have hit:=CodeAt.fetch_at code_2f78 0 0x00070a93#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.alu .x21 .add (.reg .x14) (.imm 0#64))) rfl]
  change some ((s.setReg .x21 (s.getReg .x14+0#64)).setPC (s.pc+4#64))=_
  rw [p] <;>simp only [BitVec.add_zero] <;>rfl
private theorem code_2f7c : CodeAt signImage 0x2f7c#64 [0xc40714e3#32] :=
  Signer.Code.codeAt 2015 _ (by decide) (by decide +kernel)
theorem edge2f7cZero (s : MachineState) (p:s.pc=0x2f7c#64) (guard:s.getReg .x14=0#64) :
    Steps signImage s 1 1 (s.setPC 0x2f80#64) := by
  have hit:=CodeAt.fetch_at code_2f7c 0 0xc40714e3#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .ne .x14 .x0 18446744073709550664#64)) rfl]
  have bare : (s.getReg .x14==0#64)=true := by rw [guard] <;>rfl
  change some (s.setPC (if !(s.getReg .x14==0#64) then s.pc+18446744073709550664#64 else s.pc+4#64))=_
  rw [bare,p] <;>rfl
theorem edge2f7cPos (s : MachineState) (p:s.pc=0x2f7c#64) (guard:s.getReg .x14≠0#64) :
    Steps signImage s 1 1 (s.setPC 0x2bc4#64) := by
  have hit:=CodeAt.fetch_at code_2f7c 0 0xc40714e3#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .ne .x14 .x0 18446744073709550664#64)) rfl]
  have bare : (s.getReg .x14==0#64)=false := beq_eq_false_iff_ne.mpr guard
  change some (s.setPC (if !(s.getReg .x14==0#64) then s.pc+18446744073709550664#64 else s.pc+4#64))=_
  rw [bare,p] <;>rfl
private theorem code_2f80 : CodeAt signImage 0x2f80#64 [0xc5dff06f#32] :=
  Signer.Code.codeAt 2016 _ (by decide) (by decide +kernel)
theorem edge2f80 (s : MachineState) (p:s.pc=0x2f80#64) :
    Steps signImage s 1 1 (s.setPC 0x2bdc#64) := by
  have hit:=CodeAt.fetch_at code_2f80 0 0xc5dff06f#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.jal .x0 18446744073709550684#64)) rfl]
  change some ((s.setReg .x0 (s.pc+4#64)).setPC (s.pc+18446744073709550684#64))=_
  rw [p] <;>rfl
private theorem code_2f84 : CodeAt signImage 0x2f84#64 [0x00078b93#32] :=
  Signer.Code.codeAt 2017 _ (by decide) (by decide +kernel)
theorem edge2f84 (s : MachineState) (p:s.pc=0x2f84#64) :
    Steps signImage s 1 1 ((s.setReg .x23 (s.getReg .x15)).setPC 0x2f88#64) := by
  have hit:=CodeAt.fetch_at code_2f84 0 0x00078b93#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.alu .x23 .add (.reg .x15) (.imm 0#64))) rfl]
  change some ((s.setReg .x23 (s.getReg .x15+0#64)).setPC (s.pc+4#64))=_
  rw [p] <;>simp only [BitVec.add_zero] <;>rfl
private theorem code_2f88 : CodeAt signImage 0x2f88#64 [0xc8079ae3#32] :=
  Signer.Code.codeAt 2018 _ (by decide) (by decide +kernel)
theorem edge2f88Zero (s : MachineState) (p:s.pc=0x2f88#64) (guard:s.getReg .x15=0#64) :
    Steps signImage s 1 1 (s.setPC 0x2f8c#64) := by
  have hit:=CodeAt.fetch_at code_2f88 0 0xc8079ae3#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .ne .x15 .x0 18446744073709550740#64)) rfl]
  have bare : (s.getReg .x15==0#64)=true := by rw [guard] <;>rfl
  change some (s.setPC (if !(s.getReg .x15==0#64) then s.pc+18446744073709550740#64 else s.pc+4#64))=_
  rw [bare,p] <;>rfl
theorem edge2f88Pos (s : MachineState) (p:s.pc=0x2f88#64) (guard:s.getReg .x15≠0#64) :
    Steps signImage s 1 1 (s.setPC 0x2c1c#64) := by
  have hit:=CodeAt.fetch_at code_2f88 0 0xc8079ae3#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .ne .x15 .x0 18446744073709550740#64)) rfl]
  have bare : (s.getReg .x15==0#64)=false := beq_eq_false_iff_ne.mpr guard
  change some (s.setPC (if !(s.getReg .x15==0#64) then s.pc+18446744073709550740#64 else s.pc+4#64))=_
  rw [bare,p] <;>rfl
private theorem code_2f8c : CodeAt signImage 0x2f8c#64 [0xca9ff06f#32] :=
  Signer.Code.codeAt 2019 _ (by decide) (by decide +kernel)
theorem edge2f8c (s : MachineState) (p:s.pc=0x2f8c#64) :
    Steps signImage s 1 1 (s.setPC 0x2c34#64) := by
  have hit:=CodeAt.fetch_at code_2f8c 0 0xca9ff06f#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.jal .x0 18446744073709550760#64)) rfl]
  change some ((s.setReg .x0 (s.pc+4#64)).setPC (s.pc+18446744073709550760#64))=_
  rw [p] <;>rfl
private theorem code_2f90 : CodeAt signImage 0x2f90#64 [0x00080b93#32] :=
  Signer.Code.codeAt 2020 _ (by decide) (by decide +kernel)
theorem edge2f90 (s : MachineState) (p:s.pc=0x2f90#64) :
    Steps signImage s 1 1 ((s.setReg .x23 (s.getReg .x16)).setPC 0x2f94#64) := by
  have hit:=CodeAt.fetch_at code_2f90 0 0x00080b93#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.alu .x23 .add (.reg .x16) (.imm 0#64))) rfl]
  change some ((s.setReg .x23 (s.getReg .x16+0#64)).setPC (s.pc+4#64))=_
  rw [p] <;>simp only [BitVec.add_zero] <;>rfl
private theorem code_2f94 : CodeAt signImage 0x2f94#64 [0xce0810e3#32] :=
  Signer.Code.codeAt 2021 _ (by decide) (by decide +kernel)
theorem edge2f94Zero (s : MachineState) (p:s.pc=0x2f94#64) (guard:s.getReg .x16=0#64) :
    Steps signImage s 1 1 (s.setPC 0x2f98#64) := by
  have hit:=CodeAt.fetch_at code_2f94 0 0xce0810e3#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .ne .x16 .x0 18446744073709550816#64)) rfl]
  have bare : (s.getReg .x16==0#64)=true := by rw [guard] <;>rfl
  change some (s.setPC (if !(s.getReg .x16==0#64) then s.pc+18446744073709550816#64 else s.pc+4#64))=_
  rw [bare,p] <;>rfl
theorem edge2f94Pos (s : MachineState) (p:s.pc=0x2f94#64) (guard:s.getReg .x16≠0#64) :
    Steps signImage s 1 1 (s.setPC 0x2c74#64) := by
  have hit:=CodeAt.fetch_at code_2f94 0 0xce0810e3#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .ne .x16 .x0 18446744073709550816#64)) rfl]
  have bare : (s.getReg .x16==0#64)=false := beq_eq_false_iff_ne.mpr guard
  change some (s.setPC (if !(s.getReg .x16==0#64) then s.pc+18446744073709550816#64 else s.pc+4#64))=_
  rw [bare,p] <;>rfl
private theorem code_2f98 : CodeAt signImage 0x2f98#64 [0xcf5ff06f#32] :=
  Signer.Code.codeAt 2022 _ (by decide) (by decide +kernel)
theorem edge2f98 (s : MachineState) (p:s.pc=0x2f98#64) :
    Steps signImage s 1 1 (s.setPC 0x2c8c#64) := by
  have hit:=CodeAt.fetch_at code_2f98 0 0xcf5ff06f#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.jal .x0 18446744073709550836#64)) rfl]
  change some ((s.setReg .x0 (s.pc+4#64)).setPC (s.pc+18446744073709550836#64))=_
  rw [p] <;>rfl
end ShrincsGolfCandidate.Caps2833.WirePackProof.Push
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV F5Caps2833.Wire.Limbs
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
private theorem code_2f9c : CodeAt signImage 0x2f9c#64 [0x00088b93#32] :=
  Signer.Code.codeAt 2023 _ (by decide) (by decide +kernel)
theorem edge2f9c (s : MachineState) (p:s.pc=0x2f9c#64) :
    Steps signImage s 1 1 ((s.setReg .x23 (s.getReg .x17)).setPC 0x2fa0#64) := by
  have hit:=CodeAt.fetch_at code_2f9c 0 0x00088b93#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.alu .x23 .add (.reg .x17) (.imm 0#64))) rfl]
  change some ((s.setReg .x23 (s.getReg .x17+0#64)).setPC (s.pc+4#64))=_
  rw [p] <;>simp only [BitVec.add_zero] <;>rfl
private theorem code_2fa0 : CodeAt signImage 0x2fa0#64 [0xd20896e3#32] :=
  Signer.Code.codeAt 2024 _ (by decide) (by decide +kernel)
theorem edge2fa0Zero (s : MachineState) (p:s.pc=0x2fa0#64) (guard:s.getReg .x17=0#64) :
    Steps signImage s 1 1 (s.setPC 0x2fa4#64) := by
  have hit:=CodeAt.fetch_at code_2fa0 0 0xd20896e3#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .ne .x17 .x0 18446744073709550892#64)) rfl]
  have bare : (s.getReg .x17==0#64)=true := by rw [guard] <;>rfl
  change some (s.setPC (if !(s.getReg .x17==0#64) then s.pc+18446744073709550892#64 else s.pc+4#64))=_
  rw [bare,p] <;>rfl
theorem edge2fa0Pos (s : MachineState) (p:s.pc=0x2fa0#64) (guard:s.getReg .x17≠0#64) :
    Steps signImage s 1 1 (s.setPC 0x2ccc#64) := by
  have hit:=CodeAt.fetch_at code_2fa0 0 0xd20896e3#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .ne .x17 .x0 18446744073709550892#64)) rfl]
  have bare : (s.getReg .x17==0#64)=false := beq_eq_false_iff_ne.mpr guard
  change some (s.setPC (if !(s.getReg .x17==0#64) then s.pc+18446744073709550892#64 else s.pc+4#64))=_
  rw [bare,p] <;>rfl
private theorem code_2fa4 : CodeAt signImage 0x2fa4#64 [0xd41ff06f#32] :=
  Signer.Code.codeAt 2025 _ (by decide) (by decide +kernel)
theorem edge2fa4 (s : MachineState) (p:s.pc=0x2fa4#64) :
    Steps signImage s 1 1 (s.setPC 0x2ce4#64) := by
  have hit:=CodeAt.fetch_at code_2fa4 0 0xd41ff06f#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.jal .x0 18446744073709550912#64)) rfl]
  change some ((s.setReg .x0 (s.pc+4#64)).setPC (s.pc+18446744073709550912#64))=_
  rw [p] <;>rfl
private theorem code_2fa8 : CodeAt signImage 0x2fa8#64 [0x00000b93#32] :=
  Signer.Code.codeAt 2026 _ (by decide) (by decide +kernel)
theorem edge2fa8 (s : MachineState) (p:s.pc=0x2fa8#64) :
    Steps signImage s 1 1 ((s.setReg .x23 (0#64)).setPC 0x2fac#64) := by
  have hit:=CodeAt.fetch_at code_2fa8 0 0x00000b93#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.alu .x23 .add (.reg .x0) (.imm 0#64))) rfl]
  change some ((s.setReg .x23 (s.getReg .x0+0#64)).setPC (s.pc+4#64))=_
  rw [p] <;>rfl
private theorem code_2fac : CodeAt signImage 0x2fac#64 [0xd60a9ce3#32] :=
  Signer.Code.codeAt 2027 _ (by decide) (by decide +kernel)
theorem edge2facZero (s : MachineState) (p:s.pc=0x2fac#64) (guard:s.getReg .x21=0#64) :
    Steps signImage s 1 1 (s.setPC 0x2fb0#64) := by
  have hit:=CodeAt.fetch_at code_2fac 0 0xd60a9ce3#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .ne .x21 .x0 18446744073709550968#64)) rfl]
  have bare : (s.getReg .x21==0#64)=true := by rw [guard] <;>rfl
  change some (s.setPC (if !(s.getReg .x21==0#64) then s.pc+18446744073709550968#64 else s.pc+4#64))=_
  rw [bare,p] <;>rfl
theorem edge2facPos (s : MachineState) (p:s.pc=0x2fac#64) (guard:s.getReg .x21≠0#64) :
    Steps signImage s 1 1 (s.setPC 0x2d24#64) := by
  have hit:=CodeAt.fetch_at code_2fac 0 0xd60a9ce3#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .ne .x21 .x0 18446744073709550968#64)) rfl]
  have bare : (s.getReg .x21==0#64)=false := beq_eq_false_iff_ne.mpr guard
  change some (s.setPC (if !(s.getReg .x21==0#64) then s.pc+18446744073709550968#64 else s.pc+4#64))=_
  rw [bare,p] <;>rfl
private theorem code_2fb0 : CodeAt signImage 0x2fb0#64 [0xd8dff06f#32] :=
  Signer.Code.codeAt 2028 _ (by decide) (by decide +kernel)
theorem edge2fb0 (s : MachineState) (p:s.pc=0x2fb0#64) :
    Steps signImage s 1 1 (s.setPC 0x2d3c#64) := by
  have hit:=CodeAt.fetch_at code_2fb0 0 0xd8dff06f#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.jal .x0 18446744073709550988#64)) rfl]
  change some ((s.setReg .x0 (s.pc+4#64)).setPC (s.pc+18446744073709550988#64))=_
  rw [p] <;>rfl
private theorem code_2fb4 : CodeAt signImage 0x2fb4#64 [0x00000c93#32] :=
  Signer.Code.codeAt 2029 _ (by decide) (by decide +kernel)
theorem edge2fb4 (s : MachineState) (p:s.pc=0x2fb4#64) :
    Steps signImage s 1 1 ((s.setReg .x25 (0#64)).setPC 0x2fb8#64) := by
  have hit:=CodeAt.fetch_at code_2fb4 0 0x00000c93#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.alu .x25 .add (.reg .x0) (.imm 0#64))) rfl]
  change some ((s.setReg .x25 (s.getReg .x0+0#64)).setPC (s.pc+4#64))=_
  rw [p] <;>rfl
private theorem code_2fb8 : CodeAt signImage 0x2fb8#64 [0x01d00a93#32] :=
  Signer.Code.codeAt 2030 _ (by decide) (by decide +kernel)
theorem edge2fb8 (s : MachineState) (p:s.pc=0x2fb8#64) :
    Steps signImage s 1 1 ((s.setReg .x21 (29#64)).setPC 0x2fbc#64) := by
  have hit:=CodeAt.fetch_at code_2fb8 0 0x01d00a93#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.alu .x21 .add (.reg .x0) (.imm 29#64))) rfl]
  change some ((s.setReg .x21 (s.getReg .x0+29#64)).setPC (s.pc+4#64))=_
  rw [p] <;>rfl
private theorem code_2fbc : CodeAt signImage 0x2fbc#64 [0xe60b1ae3#32] :=
  Signer.Code.codeAt 2031 _ (by decide) (by decide +kernel)
theorem edge2fbcZero (s : MachineState) (p:s.pc=0x2fbc#64) (guard:s.getReg .x22=0#64) :
    Steps signImage s 1 1 (s.setPC 0x2fc0#64) := by
  have hit:=CodeAt.fetch_at code_2fbc 0 0xe60b1ae3#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .ne .x22 .x0 18446744073709551220#64)) rfl]
  have bare : (s.getReg .x22==0#64)=true := by rw [guard] <;>rfl
  change some (s.setPC (if !(s.getReg .x22==0#64) then s.pc+18446744073709551220#64 else s.pc+4#64))=_
  rw [bare,p] <;>rfl
theorem edge2fbcPos (s : MachineState) (p:s.pc=0x2fbc#64) (guard:s.getReg .x22≠0#64) :
    Steps signImage s 1 1 (s.setPC 0x2e30#64) := by
  have hit:=CodeAt.fetch_at code_2fbc 0 0xe60b1ae3#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .ne .x22 .x0 18446744073709551220#64)) rfl]
  have bare : (s.getReg .x22==0#64)=false := beq_eq_false_iff_ne.mpr guard
  change some (s.setPC (if !(s.getReg .x22==0#64) then s.pc+18446744073709551220#64 else s.pc+4#64))=_
  rw [bare,p] <;>rfl
private theorem code_2fc0 : CodeAt signImage 0x2fc0#64 [0xe85ff06f#32] :=
  Signer.Code.codeAt 2032 _ (by decide) (by decide +kernel)
theorem edge2fc0 (s : MachineState) (p:s.pc=0x2fc0#64) :
    Steps signImage s 1 1 (s.setPC 0x2e44#64) := by
  have hit:=CodeAt.fetch_at code_2fc0 0 0xe85ff06f#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.jal .x0 18446744073709551236#64)) rfl]
  change some ((s.setReg .x0 (s.pc+4#64)).setPC (s.pc+18446744073709551236#64))=_
  rw [p] <;>rfl
end ShrincsGolfCandidate.Caps2833.WirePackProof.Push
end

section

end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV F5Caps2833.Wire.Limbs
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
def stateExit0Zero (s : MachineState) := (s).setPC 0x2bdc#64
theorem pathExit0Zero (s : MachineState) (p:s.pc=0x2bc0#64) (guard:s.getReg .x21=0#64) :
  Steps signImage s 1 1 (stateExit0Zero s) := by
  let s1 : MachineState := (s).setPC 0x2bdc#64
  have h0:Steps signImage s 1 1 s1:=edge2bc0Zero s p guard
  exact h0
def stateExit0Pos (s : MachineState) := (s).setPC 0x2bc4#64
theorem pathExit0Pos (s : MachineState) (p:s.pc=0x2bc0#64) (guard:s.getReg .x21≠0#64) :
  Steps signImage s 1 1 (stateExit0Pos s) := by
  let s1 : MachineState := (s).setPC 0x2bc4#64
  have h0:Steps signImage s 1 1 s1:=edge2bc0Pos s p guard
  exact h0
def stateEmpty0Zero (s : MachineState) := ((((((s).setReg .x22 (0#64)).setPC 0x2f78#64).setReg .x21 (s.getReg .x14)).setPC 0x2f7c#64).setPC 0x2f80#64).setPC 0x2bdc#64
theorem pathEmpty0Zero (s : MachineState) (p:s.pc=0x2f74#64) (guard:s.getReg .x14=0#64) :
  Steps signImage s 4 4 (stateEmpty0Zero s) := by
  let s1 : MachineState := ((s).setReg .x22 (0#64)).setPC 0x2f78#64
  have h0:Steps signImage s 1 1 s1:=edge2f74 s p
  let s2 : MachineState := ((((s).setReg .x22 (0#64)).setPC 0x2f78#64).setReg .x21 (s.getReg .x14)).setPC 0x2f7c#64
  have h1:Steps signImage s1 1 1 s2:=edge2f78 s1 (by rfl)
  let s3 : MachineState := (((((s).setReg .x22 (0#64)).setPC 0x2f78#64).setReg .x21 (s.getReg .x14)).setPC 0x2f7c#64).setPC 0x2f80#64
  have h2:Steps signImage s2 1 1 s3:=edge2f7cZero s2 (by rfl) guard
  let s4 : MachineState := ((((((s).setReg .x22 (0#64)).setPC 0x2f78#64).setReg .x21 (s.getReg .x14)).setPC 0x2f7c#64).setPC 0x2f80#64).setPC 0x2bdc#64
  have h3:Steps signImage s3 1 1 s4:=edge2f80 s3 (by rfl)
  exact (((h0.trans h1).trans h2).trans h3)
def stateEmpty0Pos (s : MachineState) := (((((s).setReg .x22 (0#64)).setPC 0x2f78#64).setReg .x21 (s.getReg .x14)).setPC 0x2f7c#64).setPC 0x2bc4#64
theorem pathEmpty0Pos (s : MachineState) (p:s.pc=0x2f74#64) (guard:s.getReg .x14≠0#64) :
  Steps signImage s 3 3 (stateEmpty0Pos s) := by
  let s1 : MachineState := ((s).setReg .x22 (0#64)).setPC 0x2f78#64
  have h0:Steps signImage s 1 1 s1:=edge2f74 s p
  let s2 : MachineState := ((((s).setReg .x22 (0#64)).setPC 0x2f78#64).setReg .x21 (s.getReg .x14)).setPC 0x2f7c#64
  have h1:Steps signImage s1 1 1 s2:=edge2f78 s1 (by rfl)
  let s3 : MachineState := (((((s).setReg .x22 (0#64)).setPC 0x2f78#64).setReg .x21 (s.getReg .x14)).setPC 0x2f7c#64).setPC 0x2bc4#64
  have h2:Steps signImage s2 1 1 s3:=edge2f7cPos s2 (by rfl) guard
  exact ((h0.trans h1).trans h2)
def stateExit1Zero (s : MachineState) := (s).setPC 0x2c34#64
theorem pathExit1Zero (s : MachineState) (p:s.pc=0x2c18#64) (guard:s.getReg .x23=0#64) :
  Steps signImage s 1 1 (stateExit1Zero s) := by
  let s1 : MachineState := (s).setPC 0x2c34#64
  have h0:Steps signImage s 1 1 s1:=edge2c18Zero s p guard
  exact h0
def stateExit1Pos (s : MachineState) := (s).setPC 0x2c1c#64
theorem pathExit1Pos (s : MachineState) (p:s.pc=0x2c18#64) (guard:s.getReg .x23≠0#64) :
  Steps signImage s 1 1 (stateExit1Pos s) := by
  let s1 : MachineState := (s).setPC 0x2c1c#64
  have h0:Steps signImage s 1 1 s1:=edge2c18Pos s p guard
  exact h0
def stateEmpty1Zero (s : MachineState) := ((((s).setReg .x23 (s.getReg .x15)).setPC 0x2f88#64).setPC 0x2f8c#64).setPC 0x2c34#64
theorem pathEmpty1Zero (s : MachineState) (p:s.pc=0x2f84#64) (guard:s.getReg .x15=0#64) :
  Steps signImage s 3 3 (stateEmpty1Zero s) := by
  let s1 : MachineState := ((s).setReg .x23 (s.getReg .x15)).setPC 0x2f88#64
  have h0:Steps signImage s 1 1 s1:=edge2f84 s p
  let s2 : MachineState := (((s).setReg .x23 (s.getReg .x15)).setPC 0x2f88#64).setPC 0x2f8c#64
  have h1:Steps signImage s1 1 1 s2:=edge2f88Zero s1 (by rfl) guard
  let s3 : MachineState := ((((s).setReg .x23 (s.getReg .x15)).setPC 0x2f88#64).setPC 0x2f8c#64).setPC 0x2c34#64
  have h2:Steps signImage s2 1 1 s3:=edge2f8c s2 (by rfl)
  exact ((h0.trans h1).trans h2)
def stateEmpty1Pos (s : MachineState) := (((s).setReg .x23 (s.getReg .x15)).setPC 0x2f88#64).setPC 0x2c1c#64
theorem pathEmpty1Pos (s : MachineState) (p:s.pc=0x2f84#64) (guard:s.getReg .x15≠0#64) :
  Steps signImage s 2 2 (stateEmpty1Pos s) := by
  let s1 : MachineState := ((s).setReg .x23 (s.getReg .x15)).setPC 0x2f88#64
  have h0:Steps signImage s 1 1 s1:=edge2f84 s p
  let s2 : MachineState := (((s).setReg .x23 (s.getReg .x15)).setPC 0x2f88#64).setPC 0x2c1c#64
  have h1:Steps signImage s1 1 1 s2:=edge2f88Pos s1 (by rfl) guard
  exact (h0.trans h1)
def stateExit2Zero (s : MachineState) := (s).setPC 0x2c8c#64
theorem pathExit2Zero (s : MachineState) (p:s.pc=0x2c70#64) (guard:s.getReg .x23=0#64) :
  Steps signImage s 1 1 (stateExit2Zero s) := by
  let s1 : MachineState := (s).setPC 0x2c8c#64
  have h0:Steps signImage s 1 1 s1:=edge2c70Zero s p guard
  exact h0
def stateExit2Pos (s : MachineState) := (s).setPC 0x2c74#64
theorem pathExit2Pos (s : MachineState) (p:s.pc=0x2c70#64) (guard:s.getReg .x23≠0#64) :
  Steps signImage s 1 1 (stateExit2Pos s) := by
  let s1 : MachineState := (s).setPC 0x2c74#64
  have h0:Steps signImage s 1 1 s1:=edge2c70Pos s p guard
  exact h0
def stateEmpty2Zero (s : MachineState) := ((((s).setReg .x23 (s.getReg .x16)).setPC 0x2f94#64).setPC 0x2f98#64).setPC 0x2c8c#64
theorem pathEmpty2Zero (s : MachineState) (p:s.pc=0x2f90#64) (guard:s.getReg .x16=0#64) :
  Steps signImage s 3 3 (stateEmpty2Zero s) := by
  let s1 : MachineState := ((s).setReg .x23 (s.getReg .x16)).setPC 0x2f94#64
  have h0:Steps signImage s 1 1 s1:=edge2f90 s p
  let s2 : MachineState := (((s).setReg .x23 (s.getReg .x16)).setPC 0x2f94#64).setPC 0x2f98#64
  have h1:Steps signImage s1 1 1 s2:=edge2f94Zero s1 (by rfl) guard
  let s3 : MachineState := ((((s).setReg .x23 (s.getReg .x16)).setPC 0x2f94#64).setPC 0x2f98#64).setPC 0x2c8c#64
  have h2:Steps signImage s2 1 1 s3:=edge2f98 s2 (by rfl)
  exact ((h0.trans h1).trans h2)
def stateEmpty2Pos (s : MachineState) := (((s).setReg .x23 (s.getReg .x16)).setPC 0x2f94#64).setPC 0x2c74#64
theorem pathEmpty2Pos (s : MachineState) (p:s.pc=0x2f90#64) (guard:s.getReg .x16≠0#64) :
  Steps signImage s 2 2 (stateEmpty2Pos s) := by
  let s1 : MachineState := ((s).setReg .x23 (s.getReg .x16)).setPC 0x2f94#64
  have h0:Steps signImage s 1 1 s1:=edge2f90 s p
  let s2 : MachineState := (((s).setReg .x23 (s.getReg .x16)).setPC 0x2f94#64).setPC 0x2c74#64
  have h1:Steps signImage s1 1 1 s2:=edge2f94Pos s1 (by rfl) guard
  exact (h0.trans h1)
def stateExit3Zero (s : MachineState) := (s).setPC 0x2ce4#64
theorem pathExit3Zero (s : MachineState) (p:s.pc=0x2cc8#64) (guard:s.getReg .x23=0#64) :
  Steps signImage s 1 1 (stateExit3Zero s) := by
  let s1 : MachineState := (s).setPC 0x2ce4#64
  have h0:Steps signImage s 1 1 s1:=edge2cc8Zero s p guard
  exact h0
def stateExit3Pos (s : MachineState) := (s).setPC 0x2ccc#64
theorem pathExit3Pos (s : MachineState) (p:s.pc=0x2cc8#64) (guard:s.getReg .x23≠0#64) :
  Steps signImage s 1 1 (stateExit3Pos s) := by
  let s1 : MachineState := (s).setPC 0x2ccc#64
  have h0:Steps signImage s 1 1 s1:=edge2cc8Pos s p guard
  exact h0
def stateEmpty3Zero (s : MachineState) := ((((s).setReg .x23 (s.getReg .x17)).setPC 0x2fa0#64).setPC 0x2fa4#64).setPC 0x2ce4#64
theorem pathEmpty3Zero (s : MachineState) (p:s.pc=0x2f9c#64) (guard:s.getReg .x17=0#64) :
  Steps signImage s 3 3 (stateEmpty3Zero s) := by
  let s1 : MachineState := ((s).setReg .x23 (s.getReg .x17)).setPC 0x2fa0#64
  have h0:Steps signImage s 1 1 s1:=edge2f9c s p
  let s2 : MachineState := (((s).setReg .x23 (s.getReg .x17)).setPC 0x2fa0#64).setPC 0x2fa4#64
  have h1:Steps signImage s1 1 1 s2:=edge2fa0Zero s1 (by rfl) guard
  let s3 : MachineState := ((((s).setReg .x23 (s.getReg .x17)).setPC 0x2fa0#64).setPC 0x2fa4#64).setPC 0x2ce4#64
  have h2:Steps signImage s2 1 1 s3:=edge2fa4 s2 (by rfl)
  exact ((h0.trans h1).trans h2)
def stateEmpty3Pos (s : MachineState) := (((s).setReg .x23 (s.getReg .x17)).setPC 0x2fa0#64).setPC 0x2ccc#64
theorem pathEmpty3Pos (s : MachineState) (p:s.pc=0x2f9c#64) (guard:s.getReg .x17≠0#64) :
  Steps signImage s 2 2 (stateEmpty3Pos s) := by
  let s1 : MachineState := ((s).setReg .x23 (s.getReg .x17)).setPC 0x2fa0#64
  have h0:Steps signImage s 1 1 s1:=edge2f9c s p
  let s2 : MachineState := (((s).setReg .x23 (s.getReg .x17)).setPC 0x2fa0#64).setPC 0x2ccc#64
  have h1:Steps signImage s1 1 1 s2:=edge2fa0Pos s1 (by rfl) guard
  exact (h0.trans h1)
def stateExit4Zero (s : MachineState) := (s).setPC 0x2d3c#64
theorem pathExit4Zero (s : MachineState) (p:s.pc=0x2d20#64) (guard:s.getReg .x21=0#64) :
  Steps signImage s 1 1 (stateExit4Zero s) := by
  let s1 : MachineState := (s).setPC 0x2d3c#64
  have h0:Steps signImage s 1 1 s1:=edge2d20Zero s p guard
  exact h0
def stateExit4Pos (s : MachineState) := (s).setPC 0x2d24#64
theorem pathExit4Pos (s : MachineState) (p:s.pc=0x2d20#64) (guard:s.getReg .x21≠0#64) :
  Steps signImage s 1 1 (stateExit4Pos s) := by
  let s1 : MachineState := (s).setPC 0x2d24#64
  have h0:Steps signImage s 1 1 s1:=edge2d20Pos s p guard
  exact h0
def stateEmpty4Zero (s : MachineState) := ((((s).setReg .x23 (0#64)).setPC 0x2fac#64).setPC 0x2fb0#64).setPC 0x2d3c#64
theorem pathEmpty4Zero (s : MachineState) (p:s.pc=0x2fa8#64) (guard:s.getReg .x21=0#64) :
  Steps signImage s 3 3 (stateEmpty4Zero s) := by
  let s1 : MachineState := ((s).setReg .x23 (0#64)).setPC 0x2fac#64
  have h0:Steps signImage s 1 1 s1:=edge2fa8 s p
  let s2 : MachineState := (((s).setReg .x23 (0#64)).setPC 0x2fac#64).setPC 0x2fb0#64
  have h1:Steps signImage s1 1 1 s2:=edge2facZero s1 (by rfl) guard
  let s3 : MachineState := ((((s).setReg .x23 (0#64)).setPC 0x2fac#64).setPC 0x2fb0#64).setPC 0x2d3c#64
  have h2:Steps signImage s2 1 1 s3:=edge2fb0 s2 (by rfl)
  exact ((h0.trans h1).trans h2)
def stateEmpty4Pos (s : MachineState) := (((s).setReg .x23 (0#64)).setPC 0x2fac#64).setPC 0x2d24#64
theorem pathEmpty4Pos (s : MachineState) (p:s.pc=0x2fa8#64) (guard:s.getReg .x21≠0#64) :
  Steps signImage s 2 2 (stateEmpty4Pos s) := by
  let s1 : MachineState := ((s).setReg .x23 (0#64)).setPC 0x2fac#64
  have h0:Steps signImage s 1 1 s1:=edge2fa8 s p
  let s2 : MachineState := (((s).setReg .x23 (0#64)).setPC 0x2fac#64).setPC 0x2d24#64
  have h1:Steps signImage s1 1 1 s2:=edge2facPos s1 (by rfl) guard
  exact (h0.trans h1)
def stateExit5Zero (s : MachineState) := (s).setPC 0x2d94#64
theorem pathExit5Zero (s : MachineState) (p:s.pc=0x2d78#64) (guard:s.getReg .x21=0#64) :
  Steps signImage s 1 1 (stateExit5Zero s) := by
  let s1 : MachineState := (s).setPC 0x2d94#64
  have h0:Steps signImage s 1 1 s1:=edge2d78Zero s p guard
  exact h0
def stateExit5Pos (s : MachineState) := (s).setPC 0x2d7c#64
theorem pathExit5Pos (s : MachineState) (p:s.pc=0x2d78#64) (guard:s.getReg .x21≠0#64) :
  Steps signImage s 1 1 (stateExit5Pos s) := by
  let s1 : MachineState := (s).setPC 0x2d7c#64
  have h0:Steps signImage s 1 1 s1:=edge2d78Pos s p guard
  exact h0
def stateEmpty5Zero (s : MachineState) := (s).setPC 0x2d94#64
theorem pathEmpty5Zero (s : MachineState) (p:s.pc=0x2d78#64) (guard:s.getReg .x21=0#64) :
  Steps signImage s 1 1 (stateEmpty5Zero s) := by
  let s1 : MachineState := (s).setPC 0x2d94#64
  have h0:Steps signImage s 1 1 s1:=edge2d78Zero s p guard
  exact h0
def stateEmpty5Pos (s : MachineState) := (s).setPC 0x2d7c#64
theorem pathEmpty5Pos (s : MachineState) (p:s.pc=0x2d78#64) (guard:s.getReg .x21≠0#64) :
  Steps signImage s 1 1 (stateEmpty5Pos s) := by
  let s1 : MachineState := (s).setPC 0x2d7c#64
  have h0:Steps signImage s 1 1 s1:=edge2d78Pos s p guard
  exact h0
def stateExit6Zero (s : MachineState) := (s).setPC 0x2dec#64
theorem pathExit6Zero (s : MachineState) (p:s.pc=0x2dd0#64) (guard:s.getReg .x21=0#64) :
  Steps signImage s 1 1 (stateExit6Zero s) := by
  let s1 : MachineState := (s).setPC 0x2dec#64
  have h0:Steps signImage s 1 1 s1:=edge2dd0Zero s p guard
  exact h0
def stateExit6Pos (s : MachineState) := (s).setPC 0x2dd4#64
theorem pathExit6Pos (s : MachineState) (p:s.pc=0x2dd0#64) (guard:s.getReg .x21≠0#64) :
  Steps signImage s 1 1 (stateExit6Pos s) := by
  let s1 : MachineState := (s).setPC 0x2dd4#64
  have h0:Steps signImage s 1 1 s1:=edge2dd0Pos s p guard
  exact h0
def stateEmpty6Zero (s : MachineState) := (s).setPC 0x2dec#64
theorem pathEmpty6Zero (s : MachineState) (p:s.pc=0x2dd0#64) (guard:s.getReg .x21=0#64) :
  Steps signImage s 1 1 (stateEmpty6Zero s) := by
  let s1 : MachineState := (s).setPC 0x2dec#64
  have h0:Steps signImage s 1 1 s1:=edge2dd0Zero s p guard
  exact h0
def stateEmpty6Pos (s : MachineState) := (s).setPC 0x2dd4#64
theorem pathEmpty6Pos (s : MachineState) (p:s.pc=0x2dd0#64) (guard:s.getReg .x21≠0#64) :
  Steps signImage s 1 1 (stateEmpty6Pos s) := by
  let s1 : MachineState := (s).setPC 0x2dd4#64
  have h0:Steps signImage s 1 1 s1:=edge2dd0Pos s p guard
  exact h0
def stateExit7Zero (s : MachineState) := (((s).setReg .x21 (29#64)).setPC 0x2e2c#64).setPC 0x2e44#64
theorem pathExit7Zero (s : MachineState) (p:s.pc=0x2e28#64) (guard:s.getReg .x22=0#64) :
  Steps signImage s 2 2 (stateExit7Zero s) := by
  let s1 : MachineState := ((s).setReg .x21 (29#64)).setPC 0x2e2c#64
  have h0:Steps signImage s 1 1 s1:=edge2e28 s p
  let s2 : MachineState := (((s).setReg .x21 (29#64)).setPC 0x2e2c#64).setPC 0x2e44#64
  have h1:Steps signImage s1 1 1 s2:=edge2e2cZero s1 (by rfl) guard
  exact (h0.trans h1)
def stateExit7Pos (s : MachineState) := (((s).setReg .x21 (29#64)).setPC 0x2e2c#64).setPC 0x2e30#64
theorem pathExit7Pos (s : MachineState) (p:s.pc=0x2e28#64) (guard:s.getReg .x22≠0#64) :
  Steps signImage s 2 2 (stateExit7Pos s) := by
  let s1 : MachineState := ((s).setReg .x21 (29#64)).setPC 0x2e2c#64
  have h0:Steps signImage s 1 1 s1:=edge2e28 s p
  let s2 : MachineState := (((s).setReg .x21 (29#64)).setPC 0x2e2c#64).setPC 0x2e30#64
  have h1:Steps signImage s1 1 1 s2:=edge2e2cPos s1 (by rfl) guard
  exact (h0.trans h1)
def stateEmpty7Zero (s : MachineState) := ((((((s).setReg .x25 (0#64)).setPC 0x2fb8#64).setReg .x21 (29#64)).setPC 0x2fbc#64).setPC 0x2fc0#64).setPC 0x2e44#64
theorem pathEmpty7Zero (s : MachineState) (p:s.pc=0x2fb4#64) (guard:s.getReg .x22=0#64) :
  Steps signImage s 4 4 (stateEmpty7Zero s) := by
  let s1 : MachineState := ((s).setReg .x25 (0#64)).setPC 0x2fb8#64
  have h0:Steps signImage s 1 1 s1:=edge2fb4 s p
  let s2 : MachineState := ((((s).setReg .x25 (0#64)).setPC 0x2fb8#64).setReg .x21 (29#64)).setPC 0x2fbc#64
  have h1:Steps signImage s1 1 1 s2:=edge2fb8 s1 (by rfl)
  let s3 : MachineState := (((((s).setReg .x25 (0#64)).setPC 0x2fb8#64).setReg .x21 (29#64)).setPC 0x2fbc#64).setPC 0x2fc0#64
  have h2:Steps signImage s2 1 1 s3:=edge2fbcZero s2 (by rfl) guard
  let s4 : MachineState := ((((((s).setReg .x25 (0#64)).setPC 0x2fb8#64).setReg .x21 (29#64)).setPC 0x2fbc#64).setPC 0x2fc0#64).setPC 0x2e44#64
  have h3:Steps signImage s3 1 1 s4:=edge2fc0 s3 (by rfl)
  exact (((h0.trans h1).trans h2).trans h3)
def stateEmpty7Pos (s : MachineState) := (((((s).setReg .x25 (0#64)).setPC 0x2fb8#64).setReg .x21 (29#64)).setPC 0x2fbc#64).setPC 0x2e30#64
theorem pathEmpty7Pos (s : MachineState) (p:s.pc=0x2fb4#64) (guard:s.getReg .x22≠0#64) :
  Steps signImage s 3 3 (stateEmpty7Pos s) := by
  let s1 : MachineState := ((s).setReg .x25 (0#64)).setPC 0x2fb8#64
  have h0:Steps signImage s 1 1 s1:=edge2fb4 s p
  let s2 : MachineState := ((((s).setReg .x25 (0#64)).setPC 0x2fb8#64).setReg .x21 (29#64)).setPC 0x2fbc#64
  have h1:Steps signImage s1 1 1 s2:=edge2fb8 s1 (by rfl)
  let s3 : MachineState := (((((s).setReg .x25 (0#64)).setPC 0x2fb8#64).setReg .x21 (29#64)).setPC 0x2fbc#64).setPC 0x2e30#64
  have h2:Steps signImage s2 1 1 s3:=edge2fbcPos s2 (by rfl) guard
  exact ((h0.trans h1).trans h2)
def stateExit8Zero (s : MachineState) := ((s).setPC 0x2eb0#64).setPC 0x2e58#64
theorem pathExit8Zero (s : MachineState) (p:s.pc=0x2eac#64) (guard:s.getReg .x24=0#64) :
  Steps signImage s 2 2 (stateExit8Zero s) := by
  let s1 : MachineState := (s).setPC 0x2eb0#64
  have h0:Steps signImage s 1 1 s1:=edge2eacZero s p guard
  let s2 : MachineState := ((s).setPC 0x2eb0#64).setPC 0x2e58#64
  have h1:Steps signImage s1 1 1 s2:=edge2eb0 s1 (by rfl)
  exact (h0.trans h1)
def stateExit8Pos (s : MachineState) := (s).setPC 0x2ebc#64
theorem pathExit8Pos (s : MachineState) (p:s.pc=0x2eac#64) (guard:s.getReg .x24≠0#64) :
  Steps signImage s 1 1 (stateExit8Pos s) := by
  let s1 : MachineState := (s).setPC 0x2ebc#64
  have h0:Steps signImage s 1 1 s1:=edge2eacPos s p guard
  exact h0
def stateEmpty8Zero (s : MachineState) := (((s).setReg .x27 (0#64)).setPC 0x2eb8#64).setPC 0x2e58#64
theorem pathEmpty8Zero (s : MachineState) (p:s.pc=0x2eb4#64) (guard:s.getReg .x24=0#64) :
  Steps signImage s 2 2 (stateEmpty8Zero s) := by
  let s1 : MachineState := ((s).setReg .x27 (0#64)).setPC 0x2eb8#64
  have h0:Steps signImage s 1 1 s1:=edge2eb4 s p
  let s2 : MachineState := (((s).setReg .x27 (0#64)).setPC 0x2eb8#64).setPC 0x2e58#64
  have h1:Steps signImage s1 1 1 s2:=edge2eb8Zero s1 (by rfl) guard
  exact (h0.trans h1)
def stateEmpty8Pos (s : MachineState) := (((s).setReg .x27 (0#64)).setPC 0x2eb8#64).setPC 0x2ebc#64
theorem pathEmpty8Pos (s : MachineState) (p:s.pc=0x2eb4#64) (guard:s.getReg .x24≠0#64) :
  Steps signImage s 2 2 (stateEmpty8Pos s) := by
  let s1 : MachineState := ((s).setReg .x27 (0#64)).setPC 0x2eb8#64
  have h0:Steps signImage s 1 1 s1:=edge2eb4 s p
  let s2 : MachineState := (((s).setReg .x27 (0#64)).setPC 0x2eb8#64).setPC 0x2ebc#64
  have h1:Steps signImage s1 1 1 s2:=edge2eb8Pos s1 (by rfl) guard
  exact (h0.trans h1)
def finishPC : Fin 9 → Word
  | 0 => 0x2bdc#64
  | 1 => 0x2c34#64
  | 2 => 0x2c8c#64
  | 3 => 0x2ce4#64
  | 4 => 0x2d3c#64
  | 5 => 0x2d94#64
  | 6 => 0x2dec#64
  | 7 => 0x2e44#64
  | _ => 0x2e58#64
def emptyPC : Fin 9 → Word
  | 0 => 0x2f74#64
  | 1 => 0x2f84#64
  | 2 => 0x2f90#64
  | 3 => 0x2f9c#64
  | 4 => 0x2fa8#64
  | 5 => 0x2d78#64
  | 6 => 0x2dd0#64
  | 7 => 0x2fb4#64
  | _ => 0x2eb4#64
def emptySource : Fin 9 → Reg
  | 0 => .x14
  | 1 => .x15
  | 2 => .x16
  | 3 => .x17
  | 4 => .x21
  | 5 => .x21
  | 6 => .x21
  | 7 => .x22
  | _ => .x24
def source (id : Fin 9) (empty : Bool) : Reg := if empty then emptySource id else (signature id).carryReg
def dispatchPC (id : Fin 9) (empty : Bool) : Word := if empty then emptyPC id else (signature id).pc+36
def dispatchVal (id : Fin 9) (empty : Bool) (s : MachineState) := s.getReg (source id empty)
def setsZero (id : Fin 9) : Bool := decide (id.val=0 ∨ id.val=4 ∨ id.val=7 ∨ id.val=8)
def control (id : Fin 9) (empty zero : Bool) : MachineState → MachineState :=
  match id,empty,zero with
  | 0, false, false => stateExit0Pos
  | 0, false, true => stateExit0Zero
  | 0, true, false => stateEmpty0Pos
  | 0, true, true => stateEmpty0Zero
  | 1, false, false => stateExit1Pos
  | 1, false, true => stateExit1Zero
  | 1, true, false => stateEmpty1Pos
  | 1, true, true => stateEmpty1Zero
  | 2, false, false => stateExit2Pos
  | 2, false, true => stateExit2Zero
  | 2, true, false => stateEmpty2Pos
  | 2, true, true => stateEmpty2Zero
  | 3, false, false => stateExit3Pos
  | 3, false, true => stateExit3Zero
  | 3, true, false => stateEmpty3Pos
  | 3, true, true => stateEmpty3Zero
  | 4, false, false => stateExit4Pos
  | 4, false, true => stateExit4Zero
  | 4, true, false => stateEmpty4Pos
  | 4, true, true => stateEmpty4Zero
  | 5, false, false => stateExit5Pos
  | 5, false, true => stateExit5Zero
  | 5, true, false => stateEmpty5Pos
  | 5, true, true => stateEmpty5Zero
  | 6, false, false => stateExit6Pos
  | 6, false, true => stateExit6Zero
  | 6, true, false => stateEmpty6Pos
  | 6, true, true => stateEmpty6Zero
  | 7, false, false => stateExit7Pos
  | 7, false, true => stateExit7Zero
  | 7, true, false => stateEmpty7Pos
  | 7, true, true => stateEmpty7Zero
  | _, false, false => stateExit8Pos
  | _, false, true => stateExit8Zero
  | _, true, false => stateEmpty8Pos
  | _, true, true => stateEmpty8Zero
def controlCount (id : Fin 9) (empty zero : Bool) : Nat :=
  match id,empty,zero with
  | 0, false, false => 1
  | 0, false, true => 1
  | 0, true, false => 3
  | 0, true, true => 4
  | 1, false, false => 1
  | 1, false, true => 1
  | 1, true, false => 2
  | 1, true, true => 3
  | 2, false, false => 1
  | 2, false, true => 1
  | 2, true, false => 2
  | 2, true, true => 3
  | 3, false, false => 1
  | 3, false, true => 1
  | 3, true, false => 2
  | 3, true, true => 3
  | 4, false, false => 1
  | 4, false, true => 1
  | 4, true, false => 2
  | 4, true, true => 3
  | 5, false, false => 1
  | 5, false, true => 1
  | 5, true, false => 1
  | 5, true, true => 1
  | 6, false, false => 1
  | 6, false, true => 1
  | 6, true, false => 1
  | 6, true, true => 1
  | 7, false, false => 2
  | 7, false, true => 2
  | 7, true, false => 3
  | 7, true, true => 4
  | _, false, false => 1
  | _, false, true => 2
  | _, true, false => 2
  | _, true, true => 2
theorem dispatch (id : Fin 9) (empty zero : Bool) (s : MachineState) (pc:s.pc=dispatchPC id empty)
    (guard : if zero then dispatchVal id empty s=0 else dispatchVal id empty s≠0) :
    Steps signImage s (controlCount id empty zero) (controlCount id empty zero) (control id empty zero s) := by
  fin_cases id <;>cases empty <;>cases zero
  · exact pathExit0Pos s pc guard
  · exact pathExit0Zero s pc guard
  · exact pathEmpty0Pos s pc guard
  · exact pathEmpty0Zero s pc guard
  · exact pathExit1Pos s pc guard
  · exact pathExit1Zero s pc guard
  · exact pathEmpty1Pos s pc guard
  · exact pathEmpty1Zero s pc guard
  · exact pathExit2Pos s pc guard
  · exact pathExit2Zero s pc guard
  · exact pathEmpty2Pos s pc guard
  · exact pathEmpty2Zero s pc guard
  · exact pathExit3Pos s pc guard
  · exact pathExit3Zero s pc guard
  · exact pathEmpty3Pos s pc guard
  · exact pathEmpty3Zero s pc guard
  · exact pathExit4Pos s pc guard
  · exact pathExit4Zero s pc guard
  · exact pathEmpty4Pos s pc guard
  · exact pathEmpty4Zero s pc guard
  · exact pathExit5Pos s pc guard
  · exact pathExit5Zero s pc guard
  · exact pathEmpty5Pos s pc guard
  · exact pathEmpty5Zero s pc guard
  · exact pathExit6Pos s pc guard
  · exact pathExit6Zero s pc guard
  · exact pathEmpty6Pos s pc guard
  · exact pathEmpty6Zero s pc guard
  · exact pathExit7Pos s pc guard
  · exact pathExit7Zero s pc guard
  · exact pathEmpty7Pos s pc guard
  · exact pathEmpty7Zero s pc guard
  · exact pathExit8Pos s pc guard
  · exact pathExit8Zero s pc guard
  · exact pathEmpty8Pos s pc guard
  · exact pathEmpty8Zero s pc guard
theorem control_effect (id : Fin 9) (empty zero : Bool) (s : MachineState) :
    let a:=control id empty zero s
    a.pc=(if zero then finishPC id else writePC id) ∧
    carryValue id a=dispatchVal id empty s ∧
    sizeValue id a=(if empty && setsZero id then 0 else sizeValue id s) ∧
    a.getReg .x28=s.getReg .x28 ∧ a.getReg .x2=s.getReg .x2 ∧
    (∀q,a.getMem q=s.getMem q) := by
  fin_cases id <;>cases empty <;>cases zero <;>exact ⟨rfl,rfl,rfl,rfl,rfl,fun _=>rfl⟩

#print axioms dispatch
end ShrincsGolfCandidate.Caps2833.WirePackProof.Push
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV F5Caps2833.Wire.Limbs
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
def finalInstructions (id : Fin 9) : Nat := if id.val=7 then 0 else 1
def outputState (id : Fin 9) (t : MachineState) : MachineState :=
  if id.val<7 then (t.setReg (signature id).sizeReg ((t.getWord32 (headerAddr t)).signExtend 64)).setPC (finishPC id)
  else if id.val=7 then t else t.setPC (finishPC id)

theorem final_run (id : Fin 9) (s : MachineState) (p:s.pc=writePC id+20#64)
    (header:accessValid (headerAddr s) 4=true) :
    Steps signImage s (finalInstructions id) (finalInstructions id) (outputState id s) := by
  fin_cases id
  · exact edge2bd8 s p header
  · exact edge2c30 s p header
  · exact edge2c88 s p header
  · exact edge2ce0 s p header
  · exact edge2d38 s p header
  · exact edge2d90 s p header
  · exact edge2de8 s p header
  · exact Steps.refl _
  · exact edge2ed0 s p
theorem write_pc (id : Fin 9) (s : MachineState) (pc:s.pc=writePC id) : (w5 id s).pc=writePC id+20#64 := by
  change ((((s.pc+4#64)+4#64)+4#64)+4#64)+4#64=_
  rw [pc];fin_cases id <;>rfl

theorem positive (id : Fin 9) (s : MachineState) (pc:s.pc=writePC id)
    (header:accessValid (headerAddr s) 4=true) (cell:accessValid (extraAddr id s) 4=true) :
    let t:=outputState id (w5 id s)
    Steps signImage s (5+finalInstructions id) (5+finalInstructions id) t ∧
    t.pc=finishPC id ∧ (∀q,t.getMem q=(bothStores id s).getMem q) ∧
    RegsPreserved [.x29,(signature id).sizeReg] s t := by
  dsimp only
  have sp : headerAddr (w5 id s)=headerAddr s:=by fin_cases id <;>rfl
  have p:=write_pc id s pc
  refine ⟨(write id s pc header cell).trans (final_run id _ p (sp ▸ header)),?_,?_,?_⟩
  · fin_cases id <;>first | rfl | exact p
  · intro q;fin_cases id <;>rfl
  · intro q h;fin_cases id <;>cases q <;>first |rfl |exact False.elim (h (by decide))

def cost (id : Fin 9) (empty zero : Bool) :=
  controlCount id empty zero + if zero then 0 else 5+finalInstructions id

def result (id : Fin 9) (empty zero : Bool) (s : MachineState) :=
  let u:=control id empty zero s
  if zero then u else outputState id (w5 id u)

def changed (id : Fin 9) : List Reg := [.x29,.x21,(signature id).sizeReg,(signature id).carryReg]

theorem control_frame (id : Fin 9) (empty zero : Bool) (s : MachineState) :
    RegsPreserved (changed id) s (control id empty zero s) := by
  intro q h;fin_cases id <;>cases empty <;>cases zero <;>cases q <;>
    first |rfl |exact False.elim (h (by decide))

theorem execute (id : Fin 9) (empty zero : Bool) (s : MachineState) (p:s.pc=dispatchPC id empty)
    (guard : if zero then dispatchVal id empty s=0 else dispatchVal id empty s≠0)
    (valid : zero=false → accessValid (headerAddr (control id empty zero s)) 4=true ∧
      accessValid (extraAddr id (control id empty zero s)) 4=true) :
    let u:=control id empty zero s
    let t:=result id empty zero s
    Steps signImage s (cost id empty zero) (cost id empty zero) t ∧ t.pc=finishPC id ∧
    (∀q,t.getMem q=(if zero then s else bothStores id u).getMem q) ∧ RegsPreserved (changed id) s t := by
  dsimp only
  have run:=dispatch id empty zero s p guard
  obtain ⟨whereTo,_,_,_,_,mem⟩:=control_effect id empty zero s
  have live:=control_frame id empty zero s
  cases zero
  · obtain ⟨ok0,ok1⟩:=valid rfl
    obtain ⟨go,done,written,preserve⟩:=positive id _ whereTo ok0 ok1
    exact ⟨run.trans go,done,written,live.trans preserve (fun _ x=>x) (by intro q h;simp [changed] at *;tauto)⟩
  · exact ⟨by simpa only [cost,result,if_true,Nat.add_zero] using run,whereTo,mem,live⟩

theorem regular_cost (id : Fin 9) (zero : Bool) : cost id false zero=
    (if zero then (if id.val<7 then 1 else 2) else 7) := by
  fin_cases id <;>cases zero <;>rfl
theorem empty_cost_bound (id : Fin 9) (zero : Bool) : cost id true zero≤9 := by
  fin_cases id <;>cases zero <;>decide

#print axioms execute
#print axioms regular_cost
end ShrincsGolfCandidate.Caps2833.WirePackProof.Push
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV F5Caps2833.Wire.Limbs
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

theorem bank_frame (b : Nat) (s t : MachineState) (f : MemEqOutside [(b,b+80)] s t) :
    MemEqOutside [(b,b+88)] s t := by
  intro q h;apply f;intro r hr;simp only [List.mem_singleton] at hr;subst r
  have far:=h (b,b+88) (by simp);dsimp only at *;omega

theorem store_length_frame (b : Nat) (room : b<0xf00000) (al : b%8=0) (s : MachineState) (w : BitVec 32) :
    MemEqOutside [(b,b+88)] s (s.setWord32 (topCell b) w) := by
  intro q outside
  unfold MachineState.setWord32
  apply MachineState.getMem_setMem_ne
  intro e
  have h:=congrArg BitVec.toNat e
  have raw : (topCell b).toNat=b+80 := by simp only [topCell,BitVec.toNat_ofNat];omega
  rw [alignToDword_toNat,raw] at h
  have far:=outside (b,b+88) (by simp)
  dsimp only at far;omega

theorem truncated (n : Nat) : (BitVec.ofNat 64 n).truncate 32=.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat];omega

/-- One complete conditional append after its multiply or the matching empty-bank veneer.
The accumulator and its 32-bit length are the only writable memory. -/
theorem finish (id : Fin 9) (empty : Bool) (b top n r d : Nat) (s : MachineState)
    (lo : 32≤b) (room : b<0xf00000) (al : b%8=0) (cap : top≤19) (fits : n<B^top)
    (rad : r≤B) (small : d<r) (overall : n*r+d<2^587)
    (pc : s.pc=dispatchPC id empty) (sp : s.getReg .x2=.ofNat 64 (b-32))
    (base : s.getReg .x28=cell b 0) (len : s.getWord32 (topCell b)=.ofNat 32 top)
    (old : limbsAt s b top (n*r+d)) (cin : dispatchVal id empty s=.ofNat 64 (carry n r d top))
    (size : (if empty && setsZero id then 0 else sizeValue id s)=.ofNat 64 top) :
    let z:=decide (carry n r d top=0)
    let t:=result id empty z s
    let l:=nextTop n r d top
    Steps signImage s (cost id empty z) (cost id empty z) t ∧ t.pc=finishPC id ∧
      limbsAt t b l (n*r+d) ∧ t.getWord32 (topCell b)=.ofNat 32 l ∧
      l≤19 ∧ n*r+d<B^l ∧ MemEqOutside [(b,b+88)] s t ∧ RegsPreserved (changed id) s t := by
  let c:=carry n r d top
  let z:=decide (c=0)
  let u:=control id empty z s
  let t:=result id empty z s
  have bounded : c<2^32:=(carry_lt n r d top small).trans_le rad
  have sz:=length_after n r d top fits cap rad small overall
  obtain ⟨_,car,initSize,gp,stack,same⟩:=control_effect id empty z s
  have hd : headerAddr u=topCell b := by change (control id empty z s).getReg .x2+112#64=_;rw [stack,sp,header_at b lo]
  have fv : sizeValue id u=.ofNat 64 top:=initSize.trans size
  have cv : carryValue id u=.ofNat 64 c:=car.trans cin
  have gp' : u.getReg .x28=cell b 0:=gp.trans base
  have wordAdr : extraAddr id u=cell b top := by
    change u.getReg .x28+(sizeValue id u <<< (2 : Nat))=_
    rw [gp',fv]
    apply BitVec.eq_of_toNat_eq
    simp only [cell,BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
    norm_num;omega
  have guard : if z then dispatchVal id empty s=0 else dispatchVal id empty s≠0 := by
    by_cases h:c=0
    · simp [z,h,cin,show carry n r d top=c from rfl]
    · simp only [z,h,decide_false,Bool.false_eq_true,if_false,cin]
      intro e;have eq:=congrArg BitVec.toNat e
      change ((c%2^64)=0) at eq
      omega
  have valid : z=false → accessValid (headerAddr u) 4=true ∧ accessValid (extraAddr id u) 4=true := by
    intro no
    have nz:c≠0:=by intro h;simp [z,h] at no
    have alloc:top<19:=by
      have v:=sz.1
      rw [nextTop,if_neg nz] at v;omega
    exact ⟨hd ▸ top_valid b al room,wordAdr ▸ cell_valid b top al room alloc⟩
  obtain ⟨run,done,physical,live⟩:=execute id empty z s pc guard valid
  change ∀q,t.getMem q=(if z then s else bothStores id u).getMem q at physical
  by_cases zero:c=0
  · have zz:z=true:=decide_eq_true zero
    rw [if_pos zz] at physical
    have length : nextTop n r d top=top:=if_pos zero
    refine ⟨run,done,?_,?_,sz.1,sz.2,fun q _=>physical q,live⟩
    · rw [length]
      exact fun j hj=>(getWord32_congr s t physical _).trans (old j hj)
    · rw [length];exact (getWord32_congr s t physical _).trans len
  · have zz:z≠true:=by simp [z,zero]
    rw [if_neg zz] at physical
    have length : nextTop n r d top=top+1:=if_neg zero
    have alloc : top<19 := by have v:=sz.1;rw [length] at v;omega
    let a:=u.setWord32 (topCell b) (.ofNat 32 (top+1))
    let out:=a.setWord32 (cell b top) (.ofNat 32 c)
    have hcv : (sizeValue id u+1#64).truncate 32=.ofNat 32 (top+1) := by
      rw [fv,show (1#64)=BitVec.ofNat 64 1 by rfl,←BitVec.ofNat_add,truncated]
    have capture : bothStores id u=out := by
      unfold bothStores headerStore
      rw [wordAdr,hd,hcv,cv,truncated]
    rw [capture] at physical
    have written : ∀q,t.getMem q=out.getMem q := physical
    have oldU : limbsAt u b top (n*r+d) := fun j hj=>(getWord32_congr s u same _).trans (old j hj)
    obtain ⟨values,hdr⟩:=push_word u b top n r d room al alloc oldU fits rad small
    have frame0 : MemEqOutside [(b,b+88)] s u:=fun q _=>same q
    have frame1 := store_length_frame b room al u (.ofNat 32 (top+1))
    have frame2 := bank_frame b a out (scratch_store b (top+1) al room (by omega) a (.ofNat 32 c))
    refine ⟨run,done,?_,?_,sz.1,sz.2,((frame0.trans frame1).trans frame2).trans (fun q _=>written q),live⟩
    · rw [length];exact fun j hj=>(getWord32_congr out t written _).trans (values j hj)
    · rw [length];exact (getWord32_congr out t written _).trans hdr

#print axioms finish
end ShrincsGolfCandidate.Caps2833.WirePackProof.Push
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV F5Caps2833.Wire.Limbs
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

/-- Each continuation receives exactly its emitted register convention. The first seven
reload the new length, the last two leave the extra-limb address in the former size register. -/
theorem size_return (id : Fin 9) (empty zero : Bool) (s : MachineState) :
    let u:=control id empty zero s
    let t:=result id empty zero s
    sizeValue id t=if zero then sizeValue id u else
      if id.val<7 then (t.getWord32 (headerAddr t)).signExtend 64 else extraAddr id u := by
  fin_cases id <;>cases empty <;>cases zero <;>rfl

theorem emit_group_count (empty zero : Bool) (s : MachineState) :
    (result 7 empty zero s).getReg .x21 = 29#64 := by
  cases empty <;>cases zero <;>rfl

#print axioms size_return
#print axioms emit_group_count
end ShrincsGolfCandidate.Caps2833.WirePackProof.Push
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV F5Caps2833.Wire.Limbs
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

/-- The nonempty bank path, from the first multiply through the group continuation.
It uses one 32-bit multiplication lane for every original limb. -/
theorem append (id : Fin 9) (b top n r d : Nat) (s : MachineState)
    (lo : 32≤b) (room : b<0xf00000) (al : b%8=0) (positiveTop : 0<top) (cap : top≤19)
    (fits : n<B^top) (rad : r≤B) (small : d<r) (overall : n*r+d<2^587)
    (cur : Cursor (signature id) b top n r d 0 s) (base : s.getReg .x28=cell b 0) :
    let z:=decide (carry n r d top=0)
    let l:=nextTop n r d top
    ∃ t,Steps signImage s (9*top+cost id false z) (12*top+cost id false z) t ∧ t.pc=finishPC id ∧
      limbsAt t b l (n*r+d) ∧ t.getWord32 (topCell b)=.ofNat 32 l ∧
      l≤19 ∧ n*r+d<B^l ∧ MemEqOutside [(b,b+88)] s t ∧
      RegsPreserved ((signature id).changes++changed id) s t := by
  let v:=signature id
  obtain ⟨mid,walk,ended,terminal,live,untouched⟩:=pass id b top n r d lo room al cap rad small top 0 (by omega)
    s cur (fun h=>by omega)
  have preservesBase : .x28 ∉ v.changes:=by fin_cases id <;>decide
  have gp:= (live .x28 preservesBase).trans base
  have atExit : mid.pc=dispatchPC id false := by simpa only [dispatchPC,Bool.false_eq_true,if_false,Nat.lt_irrefl] using ended.pc
  have physical:=finish id false b top n r d mid lo room al cap fits rad small overall atExit ended.sp gp ended.length
    (group_pass_complete mid b top n r d ended.bank) ended.cin terminal
  obtain ⟨raw,pc,bank,size,bound,representable,frame,regs⟩:=physical
  exact ⟨_,walk.trans raw,pc,bank,size,bound,representable,(bank_frame b s mid untouched).trans frame,
    live.trans regs (fun _ h=>List.mem_append_left _ h) (fun _ h=>List.mem_append_right _ h)⟩

/-- Empty-bank dispatches run their own compiler-emitted veneers. Zero digits retain length
zero and all original memory; a positive initial digit generates exactly one limb. -/
theorem empty_append (id : Fin 9) (b r d : Nat) (s : MachineState)
    (lo : 32≤b) (room : b<0xf00000) (al : b%8=0) (rad : r≤B) (small : d<r)
    (pc : s.pc=emptyPC id) (sp : s.getReg .x2=.ofNat 64 (b-32)) (base : s.getReg .x28=cell b 0)
    (len : s.getWord32 (topCell b)=0) (input : s.getReg (emptySource id)=.ofNat 64 d)
    (size : setsZero id=false → sizeValue id s=0) :
    let z:=decide (d=0)
    let l:=if d=0 then 0 else 1
    let t:=result id true z s
    Steps signImage s (cost id true z) (cost id true z) t ∧ t.pc=finishPC id ∧
      limbsAt t b l d ∧ t.getWord32 (topCell b)=.ofNat 32 l ∧ l≤19 ∧ d<B^l ∧
      MemEqOutside [(b,b+88)] s t ∧ RegsPreserved (changed id) s t := by
  have bound : d<2^587 := (small.trans_le rad).trans (by decide : B<2^587)
  have i : (if true && setsZero id then 0 else sizeValue id s)=0 := by
    cases z:setsZero id <;>simp [z,size]
  have C : carry 0 r d 0=d:=by simp [carry]
  simpa only [C,nextTop,Nat.zero_mul,Nat.zero_add,dispatchPC,Bool.true_eq,if_true] using
    (finish id true b 0 0 r d s lo room al (by decide) (by simp) rad small (by simpa using bound) pc sp base len
      (fun j hj=>by omega) (by simpa only [C,dispatchVal,source,Bool.true_eq,if_true] using input) i)

/-- The scratch area has nineteen slots. Its 587-bit bound rules out an overflow allocation
when the current length is already nineteen. -/
theorem final_slot (n r d : Nat) (fit:n<B^19) (price:r≤B) (digit:d<r) (overall:n*r+d<2^587) :
    carry n r d 19=0 ∧ nextTop n r d 19=19 := by
  have C:carry n r d 19=0 := (carry_end n r d 19 fit price digit).1.trans
    (Nat.div_eq_of_lt (overall.trans_le (by decide +kernel : 2^587≤B^19)))
  simp [nextTop,C]

/-- The nonzero most significant limb of a minimal representation remains nonzero.
A nonzero outgoing carry is exactly the newly allocated most significant limb. -/
theorem canonical_length (n r d top : Nat) (fit:n<B^top) (cap:top≤19)
    (rad:r≤B) (small:d<r) (overall:n*r+d<2^587)
    (minimal:top=0 ∨ B^(top-1)≤n) :
    let l:=nextTop n r d top
    n*r+d<B^l ∧ (l=0 ∨ B^(l-1)≤n*r+d) := by
  refine ⟨(length_after n r d top fit cap rad small overall).2,?_⟩
  unfold nextTop
  split
  · rcases minimal with z|ge
    · exact Or.inl z
    · have r1 : 1≤r:=by omega
      have mul:=Nat.mul_le_mul_left n r1
      rw [Nat.mul_one] at mul
      exact Or.inr (by omega)
  · rename_i nz
    right
    simp only [Nat.add_sub_cancel]
    by_contra! lower
    exact nz ((carry_end n r d top fit rad small).1.trans (Nat.div_eq_of_lt lower))

theorem zero_no_store (id : Fin 9) (empty : Bool) (s : MachineState) :
    ∀ q,(result id empty true s).getMem q=s.getMem q :=
  (control_effect id empty true s).2.2.2.2.2

/-- Even the all-nineteen-limb case needs at most 230 interpreter cycles. -/
theorem append_budget (id : Fin 9) (n r d top : Nat) (fit:n<B^top) (cap:top≤19)
    (rad:r≤B) (small:d<r) (overall:n*r+d<2^587) :
  let z:=decide (carry n r d top=0)
  9*top+cost id false z≤173 ∧ 12*top+cost id false z≤230 := by
  dsimp only
  rw [regular_cost]
  by_cases full:top=19
  · subst top
    have zero := (final_slot n r d fit rad small overall).1
    simp only [zero,decide_true,if_true]
    split <;> decide
  · split <;>first | split <;>omega | omega

#print axioms append_budget
#print axioms canonical_length
#print axioms zero_no_store
#print axioms append
#print axioms empty_append
#print axioms final_slot
end ShrincsGolfCandidate.Caps2833.WirePackProof.Push
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Emit
open F5Caps2833.Wire F5Caps2833.Wire.Limbs WirePut
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 24000

def bitStart (g : Fin 5) := 19897+545*g.val
def span (g : Fin 5) := width (g.val+5)
def bits (g : Fin 5) (j : Nat) := min 32 (span g-32*j)

theorem group_geometry : ∀ g : Fin 5,
    bitStart g+span g≤22664 ∧ span g=(if g.val=4 then 587 else 545) := by decide +kernel

theorem bit_geometry (g : Fin 5) (j : Nat) (live : 32*j<span g) :
    0<bits g j ∧ bits g j≤32 ∧ 32*j+bits g j≤span g ∧
    bitStart g+32*j+bits g j≤22664 ∧ min (32*(j+1)) (span g)=32*j+bits g j := by
  obtain ⟨bound,_⟩:=group_geometry g
  simp only [bits];omega

theorem live_word (g : Fin 5) (v top j : Nat) (small : v<2^(span g))
    (canonical : top=0 ∨ B^(top-1)≤v) (active : j<top) : 32*j<span g := by
  rcases canonical with e|h
  · omega
  by_contra! contra
  have P : 2^(span g)≤(2:Nat)^(32*(top-1)) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_mul] at P
  change 2^(span g)≤B^(top-1) at P
  omega

theorem signext_supplies (x : BitVec 32) (raw : Raw) (p n : Nat) (short : n≤32)
    (s : supplies (x.zeroExtend 64) raw p n) : supplies (x.signExtend 64) raw p n := by
  intro j hj
  have jl : j<32 := by omega
  have eq:=s j hj
  rw [BitVec.getLsbD_signExtend]
  simpa [BitVec.zeroExtend,jl,show j<64 by omega] using eq

theorem word_supplies {r : Bool} {m : Material} (valid : Valid r m) (g : Fin 5)
    (j : Nat) (live : 32*j<span g) :
    supplies ((BitVec.ofNat 32 (lane (plane r m (g.val+5)) j)).signExtend 64)
      (encode r m) (bitStart g+32*j) (bits g j) := by
  obtain ⟨_,short,fit,_,_⟩:=bit_geometry g j live
  have H:=encode_slice valid (⟨g.val+5,by omega⟩ : Fin 10)
  have cut:=subslice (encode r m).toNat (offset (g.val+5)) (span g) (32*j) (bits g j) fit
  change _/(2^(offset (g.val+5)))%2^(span g)=plane r m (g.val+5) at H
  rw [H] at cut
  apply signext_supplies _ _ _ _ short (supplies_of_slice ?_)
  change (encode r m).toNat/(2^(offset (g.val+5)+32*j))%2^(bits g j)=_
  rw [←cut]
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat,BitVec.zeroExtend,lane,Nat.mod_mod]
  change _=(((plane r m (g.val+5)/(2^32)^j%2^32)%2^64)%2^(bits g j))
  rw [←pow_mul,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega : bits g j≤64)),
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ short)]

theorem unused_zero {r : Bool} {m : Material} (valid : Valid r m) (g : Fin 5)
    (top : Nat) (bounded : plane r m (g.val+5)<B^top) :
    ∀ j<span g-min (32*top) (span g),
      (encode r m).getLsbD (bitStart g+min (32*top) (span g)+j)=false := by
  intro j hj
  let k:=min (32*top) (span g)+j
  have available : 32*top≤k ∧ k<span g := by dsimp [k];omega
  have H:=encode_slice valid (⟨g.val+5,by omega⟩ : Fin 10)
  change _/(2^(offset (g.val+5)))%2^(span g)=plane r m (g.val+5) at H
  have cut:=subslice (encode r m).toNat (offset (g.val+5)) (span g) k 1 (by omega)
  rw [H] at cut
  have P : B^top≤2^k := by
    change (2^32)^top≤(2:Nat)^k
    rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) available.1
  rw [Nat.div_eq_of_lt (bounded.trans_le P)] at cut
  have z : supplies (0#64) (encode r m) (bitStart g+k) 1 :=
    supplies_of_slice (by simpa [bitStart,offset] using cut.symm)
  simpa only [Nat.add_zero,BitVec.getLsbD_zero,Bool.false_eq,k,Nat.add_assoc] using (z 0 (by decide)).symm

#print axioms word_supplies
#print axioms unused_zero
end ShrincsGolfCandidate.Caps2833.WirePackProof.Emit
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Emit
open F5Caps2833.Wire WirePut Block ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
abbrev W (n : Nat) := BitVec.ofNat 64 n

def amount (width j : Word) : Word := BinOp.eval (.w .sub) width (j <<< 5)
def narrow (g : Fin 5) (j : Fin 19) : Bool := (amount (W (span g)) (W j.val)).ult 32#64

private theorem controls : ∀ (g : Fin 5) (j : Fin 19),32*j.val<span g →
    (W j.val <<< 5)=W (32*j.val) ∧ (W j.val <<< 2)=W (4*j.val) ∧
    (if narrow g j then amount (W (span g)) (W j.val) else 32#64)=W (bits g j.val) := by
  decide +kernel

theorem word_offset (g : Fin 5) (j : Fin 19) (live : 32*j.val<span g) :
    (W j.val <<< 2)=W (4*j.val) := (controls g j live).2.1

def selectChanges : List Reg := [.x25,.x27,.x29]

theorem select (g : Fin 5) (j : Fin 19) (live : 32*j.val<span g) (s : MachineState)
    (pc : s.pc=0x2f08#64) (length : s.getReg .x21=W (span g))
    (index : s.getReg .x23=W j.val) :
    ∃ t k, Steps signImage s k k t ∧ k≤5 ∧ t.pc=0x2f1c#64 ∧
      t.getReg .x27=W (32*j.val) ∧ t.getReg .x25=W (bits g j.val) ∧
      RegsPreserved selectChanges s t ∧ ∀q,t.getMem q=s.getMem q := by
  let a:=b2f08 s
  have P:=b2f08_steps s pc (by trivial)
  have ⟨off,_,out⟩:=controls g j live
  have offs : a.getReg .x27=W (32*j.val) := by change (s.getReg .x23 <<< 5)=_;rw [index,off]
  have count : a.getReg .x25=amount (W (span g)) (W j.val) := by
    change amount (s.getReg .x21) (s.getReg .x23)=_;rw [length,index]
  have br : a.pc=(if narrow g j then 0x2f1c#64 else 0x2f18#64) := by
    change (if (amount (s.getReg .x21) (s.getReg .x23)).ult 32#64 then _ else _)=_
    rw [length,index]
    rfl
  by_cases small : narrow g j=true
  · rw [if_pos small] at br out
    refine ⟨a,4,P,by decide,br,offs,count.trans out,?_,fun _=>rfl⟩
    intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl
  · rw [if_neg small] at br out
    have Q:=b2f18_steps a br (by trivial)
    refine ⟨b2f18 a,5,P.trans Q,by decide,rfl,offs,?_,?_,fun _=>rfl⟩
    · exact out
    · intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl
#print axioms select
end ShrincsGolfCandidate.Caps2833.WirePackProof.Emit
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Emit
open F5Caps2833.Wire F5Caps2833.Wire.Limbs WirePack WirePut Block ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

def loadChanges : List Reg := [.x26,.x27,.x29]

theorem load (r : Bool) (m : Material) (valid : Valid r m) (g : Fin 5) (j : Fin 19) (b : Nat)
    (room : b<0xf00000) (aligned : b%8=0) (live : 32*j.val<span g)
    (s : MachineState) (mask : Mask) (pc : s.pc=0x2f1c#64)
    (ix : s.getReg .x23=W j.val) (base : s.getReg .x28=cell b 0)
    (pos : s.getReg .x24=W (bitStart g)) (offset : s.getReg .x27=W (32*j.val))
    (size : s.getReg .x25=W (bits g j.val)) (ones : s.getReg .x19=0xffffffffffffffff#64)
    (eight : s.getReg .x18=8#64)
    (mem : s.getWord32 (cell b j.val)=.ofNat 32 (lane (plane r m (g.val+5)) j.val))
    (out : emitted s (encode r m) mask) :
    ∃ t,Steps signImage s 5 5 t ∧
      WirePut.Cursor (controller 6).config (encode r m) mask (bitStart g+32*j.val) (bits g j.val) t ∧
      RegsPreserved loadChanges s t ∧ ∀q,t.getMem q=s.getMem q := by
  let a:=b2f1c s
  let c:=b2f24 a
  let t:=b2f28 c
  have addr : a.getReg .x29=cell b j.val := by
    change s.getReg .x28+(s.getReg .x23 <<< 2)=_
    rw [base,ix,word_offset g j live]
    change W (b+4*(0+1))+W (4*j.val)=W (b+4*(j.val+1))
    rw [←BitVec.ofNat_add];congr 1;omega
  have ok : accessValid (a.getReg .x29+0#64) 4=true := by
    rw [BitVec.add_zero,addr];exact cell_valid b j.val aligned room j.isLt
  have A:=b2f1c_steps s pc (by trivial)
  have C:=b2f24_steps a (by rfl) ok
  have T:=b2f28_steps c (by rfl) (by trivial)
  have nn : bits g j.val≠0 := Nat.ne_of_gt (bit_geometry g j.val live).1
  have src : t.getReg .x26=(BitVec.ofNat 32 (lane (plane r m (g.val+5)) j.val)).signExtend 64 := by
    change (s.getWord32 (a.getReg .x29+0#64)).signExtend 64=_
    rw [BitVec.add_zero,addr,mem]
  have atBit : t.getReg .x27=W (bitStart g+32*j.val) := by
    change s.getReg .x24+s.getReg .x27=_
    rw [pos,offset,←BitVec.ofNat_add]
  refine ⟨t,(A.trans C).trans T,?_,?_,fun _=>rfl⟩
  · constructor
    · simp only [if_neg nn];rfl
    · exact atBit
    · exact size
    · change supplies (t.getReg .x26) _ _ _;rw [src];exact word_supplies valid g j.val live
    · exact ones
    · exact eight
    · exact output_mem out (fun _=>rfl)
  · intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl
#print axioms load
end ShrincsGolfCandidate.Caps2833.WirePackProof.Emit
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Emit
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV WirePack WirePut Block
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

structure Env (s : MachineState) (g : Fin 5) (b top : Nat) : Prop where
  width : s.getReg .x21=W (span g)
  count : s.getReg .x22=W top
  base : s.getReg .x28=cell b 0
  start : s.getReg .x24=W (bitStart g)
  ones : s.getReg .x19=0xffffffffffffffff#64
  eight : s.getReg .x18=8#64

def wordChanges : List Reg := [.x1,.x8,.x9,.x23,.x25,.x26,.x27,.x29,.x30]

theorem env_stable {s t : MachineState} {g : Fin 5} {b top : Nat}
    (env : Env s g b top) (regs : RegsPreserved wordChanges s t) : Env t g b top :=
  ⟨(regs _ (by decide)).trans env.width,(regs _ (by decide)).trans env.count,
   (regs _ (by decide)).trans env.base,(regs _ (by decide)).trans env.start,
   (regs _ (by decide)).trans env.ones,(regs _ (by decide)).trans env.eight⟩

private theorem next_index : ∀j : Fin 19, ∀t : Fin 20,
    (W j.val+1#64)=W (j.val+1) ∧ ((W j.val+1#64)==W t.val)=decide (j.val+1=t.val) := by
  decide +kernel

theorem word (r : Bool) (m : Material) (valid : Valid r m) (g : Fin 5) (j : Fin 19)
    (b top : Nat) (room : b<0xf00000) (aligned : b%8=0) (live : 32*j.val<span g)
    (cap : top≤19) (s : MachineState) (mask : Mask) (pc : s.pc=0x2f08#64)
    (ix : s.getReg .x23=W j.val) (env : Env s g b top)
    (mem : s.getWord32 (cell b j.val)=.ofNat 32 (lane (plane r m (g.val+5)) j.val))
    (out : emitted s (encode r m) mask) :
    ∃ t k m',Steps signImage s k k t ∧ k≤97 ∧
      t.pc=(if j.val+1=top then 0x2b64#64 else 0x2f08#64) ∧ t.getReg .x23=W (j.val+1) ∧
      emitted t (encode r m) m' ∧ includesMask mask m' ∧ covers m' (bitStart g+32*j.val) (bits g j.val) ∧
      RegsPreserved wordChanges s t ∧ MemEqOutside [(80,2920)] s t := by
  obtain ⟨a,k,A,price,pa,off,sz,ra,ma⟩:=select g j live s pc env.width ix
  obtain ⟨c,C,cur,rc,mc⟩:=load r m valid g j b room aligned live a mask pa
    ((ra _ (by decide)).trans ix) ((ra _ (by decide)).trans env.base)
    ((ra _ (by decide)).trans env.start) off sz ((ra _ (by decide)).trans env.ones)
    ((ra _ (by decide)).trans env.eight) ((getWord32_congr _ _ ma _).trans mem) (output_mem out ma)
  obtain ⟨short,limit,fit,last,_⟩:=bit_geometry g j.val live
  obtain ⟨u,n,next,U,cost,done,more,cov,ru,mu⟩:=WirePut.run 6 c (encode r m) mask _ _ last
    (by change bits g j.val≤32;exact limit) cur
  have P : u.pc=0x2f00#64 := done.pc
  have ux : u.getReg .x23=W j.val := (ru _ (by decide)).trans ((rc _ (by decide)).trans ((ra _ (by decide)).trans ix))
  have topu : u.getReg .x22=W top := (ru _ (by decide)).trans ((rc _ (by decide)).trans ((ra _ (by decide)).trans env.count))
  have T:=b2f00_steps u P (by trivial)
  have ⟨add,cmp⟩:=next_index j ⟨top,by omega⟩
  have price2 : n≤85 := by
    change n≤17*credits (bitStart g+32*j.val) (bits g j.val) at cost
    unfold credits at cost
    split at cost <;> omega
  let t:=b2f00 u
  refine ⟨t,k+5+n+2,next,((A.trans C).trans U).trans T,by omega,?_,?_,output_mem done.output (fun _=>rfl),
    more,cov,?_,?_⟩
  · change (if ((u.getReg .x23+1#64)==u.getReg .x22) then 0x2b64#64 else 0x2f08#64)=_
    rw [ux,topu,cmp];simp
  · change u.getReg .x23+1#64=_;rw [ux,add]
  · have ar:RegsPreserved wordChanges s a := ra.mono (by decide)
    have cr:RegsPreserved wordChanges a c := rc.mono (by decide)
    have ur:RegsPreserved wordChanges c u := ru.mono (by decide)
    intro reg h
    have same : t.getReg reg=u.getReg reg := by cases reg <;> first | exact False.elim (h (by decide)) | rfl
    exact same.trans ((ur reg h).trans ((cr reg h).trans (ar reg h)))
  · intro q away;exact (mu q away).trans ((mc q).trans (ma q))
#print axioms word
end ShrincsGolfCandidate.Caps2833.WirePackProof.Emit
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
abbrev W (n : Nat) := BitVec.ofNat 64 n

structure Bank (b top n : Nat) (s : MachineState) : Prop where
  length : s.getWord32 (topCell b)=.ofNat 32 top
  cells : limbsAt s b top n
  cap : top≤19
  fits : n<B^top
  canonical : top=0 ∨ B^(top-1)≤n

theorem bank_mem {b top n : Nat} {s t : MachineState} (bank : Bank b top n s)
    (mem : ∀q,t.getMem q=s.getMem q) : Bank b top n t :=
  ⟨(getWord32_congr _ _ mem _).trans bank.length,fun j hj=>(getWord32_congr _ _ mem _).trans (bank.cells j hj),
   bank.cap,bank.fits,bank.canonical⟩

def stackFrame (b : Nat) : List (Nat×Nat) := [(b,b+88)]
def appendChanges (id : Fin 9) := (signature id).changes++changed id

structure Return (id : Fin 9) (top : Nat) (s t : MachineState) : Prop where
  received : id.val<7 → sizeValue id t=W top
  last : id.val=7 → t.getReg .x21=29#64
  node : id.val=8 → t.getReg .x21=s.getReg .x21

private theorem sewLength (n : Nat) (h : n≤19) :
    (BitVec.ofNat 32 n).signExtend 64=W n := by
  have E : ∀k : Fin 20,(BitVec.ofNat 32 k.val).signExtend 64=W k.val := by decide +kernel
  exact E ⟨n,by omega⟩

private theorem stack_return (id : Fin 9) (empty z : Bool) (s : MachineState) :
    (result id empty z s).getReg .x2=s.getReg .x2 := by fin_cases id <;>cases empty <;>cases z <;>rfl

private theorem continued (id : Fin 9) (empty : Bool) (b top n r d : Nat) (s : MachineState)
    (lo : 32≤b) (stk : s.getReg .x2=W (b-32))
    (size : (if empty && setsZero id then 0 else sizeValue id s)=W top)
    (hdr : (result id empty (decide (carry n r d top=0)) s).getWord32 (topCell b)=.ofNat 32 (nextTop n r d top))
    (cap : nextTop n r d top≤19) : Return id (nextTop n r d top) s (result id empty (decide (carry n r d top=0)) s) := by
  let z:=decide (carry n r d top=0)
  let t:=result id empty z s
  constructor
  · intro active
    rw [size_return]
    by_cases zero : carry n r d top=0
    · simp only [zero,decide_true,if_true,nextTop]
      exact (control_effect id empty true s).2.2.1.trans size
    · have R : t.getReg .x2=s.getReg .x2 := stack_return id empty z s
      have A : headerAddr t=topCell b := by unfold headerAddr;rw [R,stk,header_at b lo]
      change (if z then _ else if id.val<7 then (t.getWord32 (headerAddr t)).signExtend 64 else _)=_
      simp only [z,zero,decide_false,Bool.false_eq_true,if_false,if_pos active] at A ⊢
      rw [A,hdr];exact sewLength _ cap
  · intro h
    have e : id=7:=Fin.ext h
    subst id;exact emit_group_count _ _ _
  · intro h
    have e : id=8:=Fin.ext h
    subst id;cases empty <;>cases zz : decide (carry n r d top=0) <;>rfl

theorem push_pos (id : Fin 9) (b top n r d : Nat) (s : MachineState) (lo : 32≤b)
    (room : b<0xf00000) (al : b%8=0) (bank : Bank b top n s) (pos : 0<top)
    (rad : r≤B) (small : d<r) (overall : n*r+d<2^587)
    (cur : Cursor (signature id) b top n r d 0 s) (base : s.getReg .x28=cell b 0) :
    ∃ t k c,Steps signImage s k c t ∧ c≤230 ∧ t.pc=finishPC id ∧ Bank b (nextTop n r d top) (n*r+d) t ∧
      Return id (nextTop n r d top) s t ∧ RegsPreserved (appendChanges id) s t ∧ MemEqOutside (stackFrame b) s t := by
  obtain ⟨u,T,done,terminal,rt,mt⟩:=Push.pass id b top n r d lo room al bank.cap rad small top 0 (by omega) s cur (fun h=>by omega)
  have gp:= (rt .x28 (by fin_cases id <;>decide)).trans base
  have point : u.pc=dispatchPC id false := by simpa only [dispatchPC,Bool.false_eq_true,if_false,Nat.lt_irrefl] using done.pc
  have size : (if false && setsZero id then 0 else sizeValue id u)=W top := terminal
  obtain ⟨U,pc,limbs,header,sizecap,fit,frame,reg⟩:=finish id false b top n r d u lo room al bank.cap bank.fits rad small overall
    point done.sp gp done.length (group_pass_complete u b top n r d done.bank) done.cin size
  have ret:=continued id false b top n r d u lo done.sp size header sizecap
  have sizeLaw:=canonical_length n r d top bank.fits bank.cap rad small overall bank.canonical
  refine ⟨_,_,_,T.trans U,(append_budget id n r d top bank.fits bank.cap rad small overall).2,pc,
    ⟨header,limbs,sizecap,fit,sizeLaw.2⟩,⟨ret.received,ret.last,?_⟩,
    rt.trans reg (fun _ h=>List.mem_append_left _ h) (fun _ h=>List.mem_append_right _ h),
    (bank_frame b s u mt).trans frame⟩
  intro hi;have e : id=8:=Fin.ext hi
  exact (ret.node hi).trans (rt _ (by subst id;decide))

theorem push_empty (id : Fin 9) (b r d : Nat) (s : MachineState) (lo : 32≤b)
    (room : b<0xf00000) (al : b%8=0) (rad : r≤B) (small : d<r)
    (pc : s.pc=emptyPC id) (stk : s.getReg .x2=W (b-32)) (base : s.getReg .x28=cell b 0)
    (len : s.getWord32 (topCell b)=0) (input : s.getReg (emptySource id)=W d)
    (size : setsZero id=false → sizeValue id s=0) :
    ∃ t k c,Steps signImage s k c t ∧ c≤230 ∧ t.pc=finishPC id ∧ Bank b (nextTop 0 r d 0) d t ∧
      Return id (nextTop 0 r d 0) s t ∧ RegsPreserved (appendChanges id) s t ∧ MemEqOutside (stackFrame b) s t := by
  have eq : carry 0 r d 0=d:=by simp [carry]
  have zlen : nextTop 0 r d 0=(if d=0 then 0 else 1):=by simp only [nextTop,eq]
  obtain ⟨run,atPC,cells,head,cap,fit,mem,regs⟩:=empty_append id b r d s lo room al rad small pc stk base len input size
  rw [←zlen] at cells head cap fit
  have sz : (if true && setsZero id then 0 else sizeValue id s)=W 0 := by cases h:setsZero id <;>simp [h,size]
  have ret:=continued id true b 0 0 r d s lo stk sz (by rw [eq];exact head) cap
  rw [eq] at ret
  have mini : nextTop 0 r d 0=0 ∨ B^(nextTop 0 r d 0-1)≤d := by rw [zlen];split <;>simp_all <;>omega
  exact ⟨_,_,_,run,(empty_cost_bound id _).trans (by decide),atPC,
    ⟨head,cells,cap,fit,mini⟩,ret,regs.mono (fun _ h=>List.mem_append_right _ h),mem⟩
#print axioms push_pos
#print axioms push_empty
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV Push Block
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def offsetIndex (g : Fin 5) : Word := W g.val*36#64+0xffffffffffffffff#64
def highAddr (b i : Nat) := W (b+116+4*i)

private theorem counts : ∀ (g : Fin 5) (k : Fin 37),0<k.val →
    (((offsetIndex g+W k.val) <<< 32) >>> 30)=W (4*(36*g.val+(k.val-1))) ∧
    (BinOp.eval (.w .add) (W k.val) 0xffffffffffffffff#64)=W (k.val-1) ∧
    (W k.val+0xffffffffffffffff#64)=W (k.val-1) ∧
    (W (k.val-1)==0#64)=decide (k.val=1) := by decide +kernel

theorem node_start (g : Fin 5) (s : MachineState) (p : s.pc=0x2e44#64) (ix : s.getReg .x12=W g.val)
    (len : s.getReg .x21=W (nodeCount g)) : ∃ t,
    Steps signImage s 5 8 t ∧ t.pc=0x2e64#64 ∧ t.getReg .x23=W (nodeCount g) ∧
    t.getReg .x22=offsetIndex g ∧ RegsPreserved [.x22,.x23,.x29] s t ∧ ∀q,t.getMem q=s.getMem q := by
  refine ⟨b2e44 s,b2e44_steps s p (by trivial),rfl,len,?_,?_,fun _=>rfl⟩
  · change s.getReg .x12*36#64+0xffffffffffffffff#64=_;rw [ix];rfl
  · intro j h;cases j <;> first | exact False.elim (h (by decide)) | rfl

theorem advance (g : Fin 5) (k : Fin 37) (pos : 0<k.val) (s : MachineState) (p : s.pc=0x2e58#64)
    (a : s.getReg .x21=W k.val) (b : s.getReg .x23=W k.val) :
    ∃ t,Steps signImage s 3 3 t ∧ t.pc=(if k.val=1 then 0x2ed4#64 else 0x2e64#64) ∧
      t.getReg .x21=W (k.val-1) ∧ t.getReg .x23=W (k.val-1) ∧ RegsPreserved [.x21,.x23] s t ∧ ∀q,t.getMem q=s.getMem q := by
  let t:=b2e58 s
  obtain ⟨_,dec,add,cmp⟩:=counts g k pos
  have C : t.getReg .x23=W (k.val-1) := by change BinOp.eval (.w .add) (s.getReg .x23) _=_;rw [b];exact dec
  refine ⟨t,b2e58_steps s p (by trivial),?_,?_,C,?_,fun _=>rfl⟩
  · change (if (t.getReg .x23==0#64) then 0x2ed4#64 else 0x2e64#64)=_;rw [C,cmp];simp
  · change s.getReg .x21+0xffffffffffffffff#64=_;rw [a];exact add
  · intro j h;cases j <;> first | exact False.elim (h (by decide)) | rfl

theorem select (g : Fin 5) (k : Fin 37) (positive : 0<k.val) (b top n d : Nat) (s : MachineState)
    (lo : 32≤b) (room : b<0xf00000) (al : b%8=0) (bank : Bank b top n s) (digit : d<36079)
    (p : s.pc=0x2e64#64) (stk : s.getReg .x2=W (b-32)) (base : s.getReg .x31=W (b+116))
    (ix : s.getReg .x22=offsetIndex g) (kreg : s.getReg .x21=W k.val)
    (high : s.getWord32 (highAddr b (36*g.val+(k.val-1)))=.ofNat 32 d) :
    ∃t,Steps signImage s 7 7 t ∧ t.pc=(if top=0 then 0x2eb4#64 else 0x2e80#64) ∧
      t.getReg .x24=W d ∧ RegsPreserved [.x24,.x25,.x29] s t ∧ ∀q,t.getMem q=s.getMem q := by
  let a:=b2e64 s
  let u:=b2e74 a
  let v:=b2e78 u
  let t:=b2e7c v
  let i:=36*g.val+(k.val-1)
  have I : i≤180 := by have :=g.isLt;have:=k.isLt;dsimp [i];omega
  have A : a.getReg .x29=highAddr b i := by
    change s.getReg .x31+(((s.getReg .x22+s.getReg .x21) <<< 32) >>> 30)=_
    rw [base,ix,kreg,(counts g k positive).1,←BitVec.ofNat_add];rfl
  have H : a.getReg .x2+112#64=topCell b := by change s.getReg .x2+112#64=_;rw [stk,header_at b lo]
  have V : u.getReg .x29+0#64=highAddr b i:=by change a.getReg .x29+0#64=_;rw [A,BitVec.add_zero]
  have AA:=b2e64_steps s p (by trivial)
  have UU:=b2e74_steps a (by rfl) (show accessValid (a.getReg .x2+112#64) 4=true by rw [H];exact top_valid b al room)
  have VV:=b2e78_steps u (by rfl) (show accessValid (u.getReg .x29+0#64) 4=true by
    rw [V];simp [highAddr,accessValid,rangeValid,MEMORY_BYTES];omega)
  have TT:=b2e7c_steps v (by rfl) (by trivial)
  have W' : ∀i : Fin 20,(BitVec.ofNat 32 i.val).signExtend 64=W i.val ∧ (W i.val==0#64)=decide (i.val=0) := by decide +kernel
  obtain ⟨sx,test⟩:=W' ⟨top,by have :=bank.cap;omega⟩
  have val : v.getReg .x25=W top:=by change (s.getWord32 (a.getReg .x2+112#64)).signExtend 64=_;rw [H,bank.length];exact sx
  refine ⟨t,((AA.trans UU).trans VV).trans TT,?_,?_,?_,fun _=>rfl⟩
  · change (if (v.getReg .x25==0#64) then 0x2eb4#64 else 0x2e80#64)=_
    rw [val,show (W top==0#64)=decide (top=0) from test];simp
  · change (s.getWord32 (u.getReg .x29+0#64)).zeroExtend 64=_
    rw [V,high];exact extend32 d (by omega)
  · intro j h;cases j <;> first | exact False.elim (h (by decide)) | rfl

theorem positive_entry (b : Nat) (s : MachineState) (lo : 32≤b) (p : s.pc=0x2e80#64)
    (sp : s.getReg .x2=W (b-32)) : ∃t,Steps signImage s 2 2 t ∧ t.pc=0x2e88#64 ∧
    t.getReg .x25=0#64 ∧ t.getReg .x26=cell b 0 ∧ RegsPreserved [.x25,.x26] s t ∧ ∀q,t.getMem q=s.getMem q := by
  refine ⟨b2e80 s,b2e80_steps s p (by trivial),rfl,rfl,?_,?_,fun _=>rfl⟩
  · change s.getReg .x2+36#64=_
    rw [sp,show (36#64)=W 36 by rfl,←BitVec.ofNat_add];unfold cell;congr 1;omega
  · intro j h;cases j <;> first | exact False.elim (h (by decide)) | rfl
#print axioms select
#print axioms advance
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

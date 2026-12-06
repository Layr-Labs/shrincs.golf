import ShrincsGolfCandidate.Caps2833.KeygenBoot
import ShrincsGolfCandidate.Caps2833.KG.Code
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic
import ShrincsGolfCandidate.F5_2871.Machine.Base
import ShrincsGolfCandidate.Caps2833.Signer.Code
import ShrincsGolfCandidate.Caps2833.PacketArith

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.KeygenState
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

/-- The preceding low secret-key write preserves each of the 960 high static bytes. -/
theorem rodata (sk : SecretKey) (i : Nat) (hi : i<960) :
    (start sk).getByte (0xfffc40#64+BitVec.ofNat 64 i) = keygenData[i]'(by simpa only [keygenData_length] using hi) := by
  rw [loaded]
  let s := Riscv.initialMachine.writeBytesAsWords 0xfffc40#64 keygenData
  let a := 0xfffc40#64 + BitVec.ofNat 64 i
  have ha : 0xfffc40 ≤ a.toNat := by
    simp only [a,BitVec.toNat_add,BitVec.toNat_ofNat];omega
  have keep : (s.writeBytesAsWords 0#64 (bytes sk)).getMem (alignToDword a) = s.getMem (alignToDword a) := by
    apply getMem_writeBytesAsWords_ne
    intro k hk heq
    have hb := congrArg BitVec.toNat heq
    simp [bytes] at hk
    simp only [alignToDword_toNat,BitVec.toNat_add,BitVec.toNat_ofNat] at hb
    omega
  change (s.writeBytesAsWords 0#64 (bytes sk)).getByte a = _
  have keepByte : (s.writeBytesAsWords 0#64 (bytes sk)).getByte a = s.getByte a := by
    unfold MachineState.getByte; rw [keep]
  rw [keepByte]
  have len : i < keygenData.length := by simpa [keygenData_length] using hi
  exact getByte_writeBytesAsWords_eq Riscv.initialMachine 0xfffc40#64 keygenData (by decide) (by rw [keygenData_length];decide) i len

#print axioms rodata
end ShrincsGolfCandidate.Caps2833.KeygenState
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketCellKeygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 260000
def b1b9cWords : List (BitVec 32) := [0x03c889b3#32, 0x0039da1b#32, 0x01450ab3#32]
theorem b1b9cAt : CodeAt keygenImage 0x1b9c#64 b1b9cWords := KG.Code.codeAt 743 b1b9cWords (by decide) (by decide +kernel)
shrincs_block b1b9cSym := symRun {noAlias:=true} b1b9cWords 0x1b9c#64 4
abbrev b1b9c (s : MachineState) := b1b9cSym.res.toState s
theorem b1b9c_steps (s : MachineState) (p : s.pc=0x1b9c#64) (valid : b1b9cSym.res.obligs s) : Steps keygenImage s 3 6 (b1b9c s) :=
  symRun_sound b1b9cSym b1b9cAt s p valid
def b1aa8Words : List (BitVec 32) := [0x03f88a33#32, 0x01460a33#32, 0x015a3023#32, 0x04098993#32, 0x0039d99b#32, 0x013509b3#32]
theorem b1aa8At : CodeAt keygenImage 0x1aa8#64 b1aa8Words := KG.Code.codeAt 682 b1aa8Words (by decide) (by decide +kernel)
shrincs_block b1aa8Sym := symRun {noAlias:=true} b1aa8Words 0x1aa8#64 7
abbrev b1aa8 (s : MachineState) := b1aa8Sym.res.toState s
theorem b1aa8_steps (s : MachineState) (p : s.pc=0x1aa8#64) (valid : b1aa8Sym.res.obligs s) : Steps keygenImage s 6 9 (b1aa8 s) :=
  symRun_sound b1aa8Sym b1aa8At s p valid
def b1b0cWords : List (BitVec 32) := [0x0129d933#32, 0x00f91913#32, 0x00f95913#32, 0x012a3423#32, 0x00188893#32, 0x009a3823#32, 0x10688463#32]
theorem b1b0cAt : CodeAt keygenImage 0x1b0c#64 b1b0cWords := KG.Code.codeAt 707 b1b0cWords (by decide) (by decide +kernel)
shrincs_block b1b0cSym := symRun {noAlias:=true} b1b0cWords 0x1b0c#64 8
abbrev b1b0c (s : MachineState) := b1b0cSym.res.toState s
theorem b1b0c_steps (s : MachineState) (p : s.pc=0x1b0c#64) (valid : b1b0cSym.res.obligs s) : Steps keygenImage s 7 7 (b1b0c s) :=
  symRun_sound b1b0cSym b1b0cAt s p valid
end ShrincsGolfCandidate.Caps2833.PacketCellKeygen
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketCellSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 260000
def b1b9cWords : List (BitVec 32) := [0x03c889b3#32, 0x0039da1b#32, 0x01450ab3#32]
theorem b1b9cAt : CodeAt signImage 0x3f5c#64 b1b9cWords := Signer.Code.codeAt 3031 b1b9cWords (by decide) (by decide +kernel)
shrincs_block b1b9cSym := symRun {noAlias:=true} b1b9cWords 0x3f5c#64 4
abbrev b1b9c (s : MachineState) := b1b9cSym.res.toState s
theorem b1b9c_steps (s : MachineState) (p : s.pc=0x3f5c#64) (valid : b1b9cSym.res.obligs s) : Steps signImage s 3 6 (b1b9c s) :=
  symRun_sound b1b9cSym b1b9cAt s p valid
def b1aa8Words : List (BitVec 32) := [0x03f88a33#32, 0x01460a33#32, 0x015a3023#32, 0x04098993#32, 0x0039d99b#32, 0x013509b3#32]
theorem b1aa8At : CodeAt signImage 0x3e68#64 b1aa8Words := Signer.Code.codeAt 2970 b1aa8Words (by decide) (by decide +kernel)
shrincs_block b1aa8Sym := symRun {noAlias:=true} b1aa8Words 0x3e68#64 7
abbrev b1aa8 (s : MachineState) := b1aa8Sym.res.toState s
theorem b1aa8_steps (s : MachineState) (p : s.pc=0x3e68#64) (valid : b1aa8Sym.res.obligs s) : Steps signImage s 6 9 (b1aa8 s) :=
  symRun_sound b1aa8Sym b1aa8At s p valid
def b1b0cWords : List (BitVec 32) := [0x0129d933#32, 0x00f91913#32, 0x00f95913#32, 0x012a3423#32, 0x00188893#32, 0x009a3823#32, 0x10688463#32]
theorem b1b0cAt : CodeAt signImage 0x3ecc#64 b1b0cWords := Signer.Code.codeAt 2995 b1b0cWords (by decide) (by decide +kernel)
shrincs_block b1b0cSym := symRun {noAlias:=true} b1b0cWords 0x3ecc#64 8
abbrev b1b0c (s : MachineState) := b1b0cSym.res.toState s
theorem b1b0c_steps (s : MachineState) (p : s.pc=0x3ecc#64) (valid : b1b0cSym.res.obligs s) : Steps signImage s 7 7 (b1b0c s) :=
  symRun_sound b1b0cSym b1b0cAt s p valid
end ShrincsGolfCandidate.Caps2833.PacketCellSign
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketDigitKeygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 260000
def b1b28Words : List (BitVec 32) := [0x04078263#32]
theorem b1b28At : CodeAt keygenImage 0x1b28#64 b1b28Words := KG.Code.codeAt 714 b1b28Words (by decide) (by decide +kernel)
shrincs_block b1b28Sym := symRun {noAlias:=true} b1b28Words 0x1b28#64 2
abbrev b1b28 (s : MachineState) := b1b28Sym.res.toState s
theorem b1b28_steps (s : MachineState) (p : s.pc=0x1b28#64) : Steps keygenImage s 1 1 (b1b28 s) :=
  symRun_sound b1b28Sym b1b28At s p (by trivial)
def b1b2cWords : List (BitVec 32) := [0x00000493#32, 0x02079993#32, 0x0209d913#32, 0x01e9d993#32]
theorem b1b2cAt : CodeAt keygenImage 0x1b2c#64 b1b2cWords := KG.Code.codeAt 715 b1b2cWords (by decide) (by decide +kernel)
shrincs_block b1b2cSym := symRun {noAlias:=true} b1b2cWords 0x1b2c#64 5
abbrev b1b2c (s : MachineState) := b1b2cSym.res.toState s
theorem b1b2c_steps (s : MachineState) (p : s.pc=0x1b2c#64) : Steps keygenImage s 4 4 (b1b2c s) :=
  symRun_sound b1b2cSym b1b2cAt s p (by trivial)
def b1b68Words : List (BitVec 32) := [0x00c0006f#32]
theorem b1b68At : CodeAt keygenImage 0x1b68#64 b1b68Words := KG.Code.codeAt 730 b1b68Words (by decide) (by decide +kernel)
shrincs_block b1b68Sym := symRun {noAlias:=true} b1b68Words 0x1b68#64 2
abbrev b1b68 (s : MachineState) := b1b68Sym.res.toState s
theorem b1b68_steps (s : MachineState) (p : s.pc=0x1b68#64) : Steps keygenImage s 1 1 (b1b68 s) :=
  symRun_sound b1b68Sym b1b68At s p (by trivial)
def b1b6cWords : List (BitVec 32) := [0x00000913#32, 0x00000493#32]
theorem b1b6cAt : CodeAt keygenImage 0x1b6c#64 b1b6cWords := KG.Code.codeAt 731 b1b6cWords (by decide) (by decide +kernel)
shrincs_block b1b6cSym := symRun {noAlias:=true} b1b6cWords 0x1b6c#64 3
abbrev b1b6c (s : MachineState) := b1b6cSym.res.toState s
theorem b1b6c_steps (s : MachineState) (p : s.pc=0x1b6c#64) : Steps keygenImage s 2 2 (b1b6c s) :=
  symRun_sound b1b6cSym b1b6cAt s p (by trivial)
def b1b74Words : List (BitVec 32) := [0x00178793#32, 0x00291913#32]
theorem b1b74At : CodeAt keygenImage 0x1b74#64 b1b74Words := KG.Code.codeAt 733 b1b74Words (by decide) (by decide +kernel)
shrincs_block b1b74Sym := symRun {noAlias:=true} b1b74Words 0x1b74#64 3
abbrev b1b74 (s : MachineState) := b1b74Sym.res.toState s
theorem b1b74_steps (s : MachineState) (p : s.pc=0x1b74#64) : Steps keygenImage s 2 2 (b1b74 s) :=
  symRun_sound b1b74Sym b1b74At s p (by trivial)
end ShrincsGolfCandidate.Caps2833.PacketDigitKeygen
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketDigitSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 260000
def b1b28Words : List (BitVec 32) := [0x04078263#32]
theorem b1b28At : CodeAt signImage 0x3ee8#64 b1b28Words := Signer.Code.codeAt 3002 b1b28Words (by decide) (by decide +kernel)
shrincs_block b1b28Sym := symRun {noAlias:=true} b1b28Words 0x3ee8#64 2
abbrev b1b28 (s : MachineState) := b1b28Sym.res.toState s
theorem b1b28_steps (s : MachineState) (p : s.pc=0x3ee8#64) : Steps signImage s 1 1 (b1b28 s) :=
  symRun_sound b1b28Sym b1b28At s p (by trivial)
def b1b2cWords : List (BitVec 32) := [0x00000493#32, 0x02079993#32, 0x0209d913#32, 0x01e9d993#32]
theorem b1b2cAt : CodeAt signImage 0x3eec#64 b1b2cWords := Signer.Code.codeAt 3003 b1b2cWords (by decide) (by decide +kernel)
shrincs_block b1b2cSym := symRun {noAlias:=true} b1b2cWords 0x3eec#64 5
abbrev b1b2c (s : MachineState) := b1b2cSym.res.toState s
theorem b1b2c_steps (s : MachineState) (p : s.pc=0x3eec#64) : Steps signImage s 4 4 (b1b2c s) :=
  symRun_sound b1b2cSym b1b2cAt s p (by trivial)
def b1b68Words : List (BitVec 32) := [0x00c0006f#32]
theorem b1b68At : CodeAt signImage 0x3f28#64 b1b68Words := Signer.Code.codeAt 3018 b1b68Words (by decide) (by decide +kernel)
shrincs_block b1b68Sym := symRun {noAlias:=true} b1b68Words 0x3f28#64 2
abbrev b1b68 (s : MachineState) := b1b68Sym.res.toState s
theorem b1b68_steps (s : MachineState) (p : s.pc=0x3f28#64) : Steps signImage s 1 1 (b1b68 s) :=
  symRun_sound b1b68Sym b1b68At s p (by trivial)
def b1b6cWords : List (BitVec 32) := [0x00000913#32, 0x00000493#32]
theorem b1b6cAt : CodeAt signImage 0x3f2c#64 b1b6cWords := Signer.Code.codeAt 3019 b1b6cWords (by decide) (by decide +kernel)
shrincs_block b1b6cSym := symRun {noAlias:=true} b1b6cWords 0x3f2c#64 3
abbrev b1b6c (s : MachineState) := b1b6cSym.res.toState s
theorem b1b6c_steps (s : MachineState) (p : s.pc=0x3f2c#64) : Steps signImage s 2 2 (b1b6c s) :=
  symRun_sound b1b6cSym b1b6cAt s p (by trivial)
def b1b74Words : List (BitVec 32) := [0x00178793#32, 0x00291913#32]
theorem b1b74At : CodeAt signImage 0x3f34#64 b1b74Words := Signer.Code.codeAt 3021 b1b74Words (by decide) (by decide +kernel)
shrincs_block b1b74Sym := symRun {noAlias:=true} b1b74Words 0x3f34#64 3
abbrev b1b74 (s : MachineState) := b1b74Sym.res.toState s
theorem b1b74_steps (s : MachineState) (p : s.pc=0x3f34#64) : Steps signImage s 2 2 (b1b74 s) :=
  symRun_sound b1b74Sym b1b74At s p (by trivial)
end ShrincsGolfCandidate.Caps2833.PacketDigitSign
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketLimb
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketModel PacketArith
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def limbCode : List (BitVec 32) := [0x01338a33#32, 0x000a6a83#32, 0x02049493#32, 0x0154e4b3#32, 0x03e4bab3#32, 0x00fada93#32, 0x015a2023#32, 0x028a8a33#32, 0xffc98993#32, 0x009a04b3#32]

private theorem alu (s : MachineState) (i : Instruction) (rd : Reg) (op : BinOp) (a b : Src) (u v z pc : Word)
    (hc : classify i = some (.alu rd op a b)) (ha : a.eval s = u) (hb : b.eval s = v)
    (hv : op.eval u v = z) (hp : s.pc + 4 = pc) :
    ordinaryStep s i = some ((s.setReg rd z).setPC pc) := by
  rw [classify_sound hc]; simp only [Micro.exec,ha,hb,hv,hp]

private theorem load (s : MachineState) (i : Instruction) (rd rs : Reg) (a v pc : Word)
    (hc : classify i = some (.load .wu rd rs 0)) (hr : s.getReg rs = a) (hv : accessValid a 4 = true)
    (hw : (s.getWord32 a).zeroExtend 64 = v) (hp : s.pc + 4 = pc) :
    ordinaryStep s i = some ((s.setReg rd v).setPC pc) := by
  rw [classify_sound hc]; simp only [Micro.exec,hr,LoadKind.width,LoadKind.read,hp]
  rw [show (a+(0:Word))=a by bv_omega,hv]
  change some ((s.setReg rd ((s.getWord32 a).zeroExtend 64)).setPC pc) = _
  rw [hw]

private theorem store (s : MachineState) (i : Instruction) (rs rt : Reg) (a v pc : Word)
    (hc : classify i = some (.store .w rs rt 0)) (hr : s.getReg rs = a) (ht : s.getReg rt = v)
    (hv : accessValid a 4 = true) (hp : s.pc + 4 = pc) :
    ordinaryStep s i = some ((s.setWord32 a (v.truncate 32)).setPC pc) := by
  rw [classify_sound hc]; simp only [Micro.exec,hr,ht,StoreKind.width,StoreKind.write,hp]
  rw [show (a+(0:Word))=a by bv_omega,hv]
  rfl

theorem run {image : Image} {B : Word} (hc : CodeAt image B limbCode) (s : MachineState) (hp : s.pc = B)
    (hcarr : (s.getReg .x9).toNat < radix) (hmag : s.getReg .x30 = BitVec.ofNat 64 magic)
    (hneg : s.getReg .x8 = BitVec.ofInt 64 (-36079))
    (hvalid : accessValid (s.getReg .x7+s.getReg .x19) 4 = true) :
    let addr := s.getReg .x7+s.getReg .x19
    let digit := (s.getWord32 addr).toNat
    let dividend := (s.getReg .x9).toNat*limbBase+digit
    ∃ t, Steps image s 10 16 t ∧ t.pc = B+40#64 ∧
      (t.getReg .x9).toNat = dividend%radix ∧ (t.getReg .x21).toNat = dividend/radix ∧
      t.getReg .x19 = s.getReg .x19 - 4 ∧
      (∀ a, t.getMem a = (s.setWord32 addr (BitVec.ofNat 32 (dividend/radix))).getMem a) ∧
      RegsPreserved [.x9,.x19,.x20,.x21] s t := by
  dsimp only
  let addr := s.getReg .x7 + s.getReg .x19
  let w : Word := (s.getWord32 addr).zeroExtend 64
  let v : Word := (s.getReg .x9 <<< 32) ||| w
  let quotient : Word := rv64_mulhu v (BitVec.ofNat 64 magic) >>> 15
  have hw : w.toNat = (s.getWord32 addr).toNat := by
    have h := (s.getWord32 addr).isLt
    simp [w,BitVec.toNat_setWidth] <;> omega
  have div := physical_div (s.getReg .x9) w hcarr (by rw [hw]; exact (s.getWord32 addr).isLt)
  change quotient.toNat = _ ∧ (quotient * BitVec.ofInt 64 (-36079)+v).toNat = _ ∧ _ at div
  rw [hw] at div

  let s1 := (s.setReg .x20 (addr)).setPC (B+4#64)
  have h0 : Steps image s 1 1 s1 := by
    have hf : fetch image s = some (.base (.ADD .x20 .x7 .x19)) :=
      (CodeAt.fetch_at hc 0 0x01338a33#32 rfl s (by simpa using hp)).trans rfl
    have he : ordinaryStep s (.base (.ADD .x20 .x7 .x19)) = some s1 := by
      exact alu s _ .x20 .add (.reg .x7) (.reg .x19) (s.getReg .x7) (s.getReg .x19) addr (B+4#64) rfl rfl rfl rfl (by rw [hp];rfl)
    exact (Steps.step hf he (Steps.refl _)).of_eq rfl (by decide)
  let s2 := (s1.setReg .x21 (w)).setPC (B+8#64)
  have h1 : Steps image s1 1 1 s2 := by
    have hf : fetch image s1 = some (.base (.LWU .x21 .x20 0)) :=
      (CodeAt.fetch_at hc 1 0x000a6a83#32 rfl s1 (by rfl)).trans rfl
    have he : ordinaryStep s1 (.base (.LWU .x21 .x20 0)) = some s2 := by
      exact load s1 _ .x21 .x20 addr w (B+8#64) rfl rfl hvalid rfl (show (s1.pc+4) = (B+8#64) by change (B+4#64)+4 = _; rw [BitVec.add_assoc];rfl)
    exact (Steps.step hf he (Steps.refl _)).of_eq rfl (by decide)
  let s3 := (s2.setReg .x9 (s.getReg .x9 <<< 32)).setPC (B+12#64)
  have h2 : Steps image s2 1 1 s3 := by
    have hf : fetch image s2 = some (.base (.SLLI .x9 .x9 32)) :=
      (CodeAt.fetch_at hc 2 0x02049493#32 rfl s2 (by rfl)).trans rfl
    have he : ordinaryStep s2 (.base (.SLLI .x9 .x9 32)) = some s3 := by
      exact alu s2 _ .x9 .sll (.reg .x9) (.imm 32) (s.getReg .x9) 32 (s.getReg .x9 <<< 32) (B+12#64) rfl rfl rfl rfl (show (s2.pc+4) = (B+12#64) by change (B+8#64)+4 = _; rw [BitVec.add_assoc];rfl)
    exact (Steps.step hf he (Steps.refl _)).of_eq rfl (by decide)
  let s4 := (s3.setReg .x9 (v)).setPC (B+16#64)
  have h3 : Steps image s3 1 1 s4 := by
    have hf : fetch image s3 = some (.base (.OR .x9 .x9 .x21)) :=
      (CodeAt.fetch_at hc 3 0x0154e4b3#32 rfl s3 (by rfl)).trans rfl
    have he : ordinaryStep s3 (.base (.OR .x9 .x9 .x21)) = some s4 := by
      exact alu s3 _ .x9 .or (.reg .x9) (.reg .x21) (s.getReg .x9 <<< 32) w v (B+16#64) rfl rfl rfl rfl (show (s3.pc+4) = (B+16#64) by change (B+12#64)+4 = _; rw [BitVec.add_assoc];rfl)
    exact (Steps.step hf he (Steps.refl _)).of_eq rfl (by decide)
  let s5 := (s4.setReg .x21 (rv64_mulhu v (BitVec.ofNat 64 magic))).setPC (B+20#64)
  have h4 : Steps image s4 1 4 s5 := by
    have hf : fetch image s4 = some (.base (.MULHU .x21 .x9 .x30)) :=
      (CodeAt.fetch_at hc 4 0x03e4bab3#32 rfl s4 (by rfl)).trans rfl
    have he : ordinaryStep s4 (.base (.MULHU .x21 .x9 .x30)) = some s5 := by
      exact alu s4 _ .x21 .mulhu (.reg .x9) (.reg .x30) v (BitVec.ofNat 64 magic) (rv64_mulhu v (BitVec.ofNat 64 magic)) (B+20#64) rfl rfl hmag rfl (show (s4.pc+4) = (B+20#64) by change (B+16#64)+4 = _; rw [BitVec.add_assoc];rfl)
    exact (Steps.step hf he (Steps.refl _)).of_eq rfl (by decide)
  let s6 := (s5.setReg .x21 (quotient)).setPC (B+24#64)
  have h5 : Steps image s5 1 1 s6 := by
    have hf : fetch image s5 = some (.base (.SRLI .x21 .x21 15)) :=
      (CodeAt.fetch_at hc 5 0x00fada93#32 rfl s5 (by rfl)).trans rfl
    have he : ordinaryStep s5 (.base (.SRLI .x21 .x21 15)) = some s6 := by
      exact alu s5 _ .x21 .srl (.reg .x21) (.imm 15) (rv64_mulhu v (BitVec.ofNat 64 magic)) 15 quotient (B+24#64) rfl rfl rfl rfl (show (s5.pc+4) = (B+24#64) by change (B+20#64)+4 = _; rw [BitVec.add_assoc];rfl)
    exact (Steps.step hf he (Steps.refl _)).of_eq rfl (by decide)
  let s7 := (s6.setWord32 addr (quotient.truncate 32)).setPC (B+28#64)
  have h6 : Steps image s6 1 1 s7 := by
    have hf : fetch image s6 = some (.base (.SW .x20 .x21 0)) :=
      (CodeAt.fetch_at hc 6 0x015a2023#32 rfl s6 (by rfl)).trans rfl
    have he : ordinaryStep s6 (.base (.SW .x20 .x21 0)) = some s7 := by
      exact store s6 _ .x20 .x21 addr quotient (B+28#64) rfl rfl rfl hvalid (show (s6.pc+4) = (B+28#64) by change (B+24#64)+4 = _; rw [BitVec.add_assoc];rfl)
    exact (Steps.step hf he (Steps.refl _)).of_eq rfl (by decide)
  let s8 := (s7.setReg .x20 (quotient * BitVec.ofInt 64 (-36079))).setPC (B+32#64)
  have h7 : Steps image s7 1 4 s8 := by
    have hf : fetch image s7 = some (.base (.MUL .x20 .x21 .x8)) :=
      (CodeAt.fetch_at hc 7 0x028a8a33#32 rfl s7 (by rfl)).trans rfl
    have he : ordinaryStep s7 (.base (.MUL .x20 .x21 .x8)) = some s8 := by
      exact alu s7 _ .x20 .mul (.reg .x21) (.reg .x8) quotient (BitVec.ofInt 64 (-36079)) (quotient * BitVec.ofInt 64 (-36079)) (B+32#64) rfl rfl hneg rfl (show (s7.pc+4) = (B+32#64) by change (B+28#64)+4 = _; rw [BitVec.add_assoc];rfl)
    exact (Steps.step hf he (Steps.refl _)).of_eq rfl (by decide)
  let s9 := (s8.setReg .x19 (s.getReg .x19 + 0xfffffffffffffffc#64)).setPC (B+36#64)
  have h8 : Steps image s8 1 1 s9 := by
    have hf : fetch image s8 = some (.base (.ADDI .x19 .x19 4092)) :=
      (CodeAt.fetch_at hc 8 0xffc98993#32 rfl s8 (by rfl)).trans rfl
    have he : ordinaryStep s8 (.base (.ADDI .x19 .x19 4092)) = some s9 := by
      exact alu s8 _ .x19 .add (.reg .x19) (.imm 0xfffffffffffffffc#64) (s.getReg .x19) 0xfffffffffffffffc#64 (s.getReg .x19 + 0xfffffffffffffffc#64) (B+36#64) rfl rfl rfl rfl (show (s8.pc+4) = (B+36#64) by change (B+32#64)+4 = _; rw [BitVec.add_assoc];rfl)
    exact (Steps.step hf he (Steps.refl _)).of_eq rfl (by decide)
  let s10 := (s9.setReg .x9 (quotient * BitVec.ofInt 64 (-36079) + v)).setPC (B+40#64)
  have h9 : Steps image s9 1 1 s10 := by
    have hf : fetch image s9 = some (.base (.ADD .x9 .x20 .x9)) :=
      (CodeAt.fetch_at hc 9 0x009a04b3#32 rfl s9 (by rfl)).trans rfl
    have he : ordinaryStep s9 (.base (.ADD .x9 .x20 .x9)) = some s10 := by
      exact alu s9 _ .x9 .add (.reg .x20) (.reg .x9) (quotient * BitVec.ofInt 64 (-36079)) v (quotient * BitVec.ofInt 64 (-36079)+v) (B+40#64) rfl rfl rfl rfl (show (s9.pc+4) = (B+40#64) by change (B+36#64)+4 = _; rw [BitVec.add_assoc];rfl)
    exact (Steps.step hf he (Steps.refl _)).of_eq rfl (by decide)
  refine ⟨s10,(((((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9),rfl,?_,?_,?_,?_,?_⟩
  · exact div.2.1
  · exact div.1
  · change s.getReg .x19 + 0xfffffffffffffffc#64 = _; bv_omega
  · intro a
    have heq : quotient.truncate 32 = BitVec.ofNat 32 (((s.getReg .x9).toNat*limbBase+(s.getWord32 addr).toNat)/radix) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, div.1]
    change (s.setWord32 addr (quotient.truncate 32)).getMem a = _
    rw [heq]
  · intro r hr; cases r <;> first | exact False.elim (hr (by decide)) | rfl

#print axioms run
end ShrincsGolfCandidate.Caps2833.PacketLimb
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketPass
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketModel
set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 8192

abbrev clob : List Reg := [.x9,.x19,.x20,.x21]
def bound (B : Word) (n : Nat) : Word := if n=0 then B+44#64 else B

theorem branch {image : Image} {B : Word} (hc : CodeAt image (B+40#64) [0xfc099ce3#32]) (s : MachineState)
  (hp : s.pc = B+40#64) (n : Nat) (hn : 4*n<2^64) (hs : s.getReg .x19 = .ofNat 64 (4*n)) :
  Steps image s 1 1 (s.setPC (bound B n)) := by
  have hf : fetch image s = some (.base (.BNE .x19 .x0 8152)) :=
    (CodeAt.fetch_at hc 0 0xfc099ce3#32 rfl s (by simpa using hp)).trans rfl
  have he : ordinaryStep s (.base (.BNE .x19 .x0 8152)) = some (s.setPC (bound B n)) := by
    rw [classify_sound (m:=.branch .ne .x19 .x0 (BitVec.ofInt 64 (-40))) rfl]
    change some (s.setPC (if s.getReg .x19 != s.getReg .x0 then s.pc + BitVec.ofInt 64 (-40) else s.pc+4#64))=_
    rw [hs,hp,show s.getReg .x0=0#64 from rfl]
    apply congrArg (fun w : Word=>some (s.setPC w))
    by_cases zero : n=0
    · subst n;change (B+40#64)+4#64=B+44#64;rw [BitVec.add_assoc];rfl
    · have hnot : BitVec.ofNat 64 (4*n) ≠ 0#64 := by
        intro e; have h:=congrArg BitVec.toNat e; change (4*n)%2^64=0 at h;rw [Nat.mod_eq_of_lt hn] at h;omega
      rw [show (BitVec.ofNat 64 (4*n) != 0#64)=true by simpa using hnot,if_pos rfl,bound,if_neg zero,BitVec.add_assoc]
      exact BitVec.add_zero B
  exact (Steps.step hf he (Steps.refl _)).of_eq rfl (by decide)


#print axioms branch
end ShrincsGolfCandidate.Caps2833.PacketPass
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketDigitControl
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false

abbrev startRegs : List Reg := [.x9,.x15,.x18,.x19]
abbrev stopRegs : List Reg := [.x15,.x18]
theorem offsets : ∀ i:Fin 257, ((BitVec.ofNat 64 i.val <<< 32) >>> 32)=BitVec.ofNat 64 i.val ∧
  ((BitVec.ofNat 64 i.val <<< 32) >>> 30)=BitVec.ofNat 64 (4*i.val) :=by decide +kernel
theorem nextCount : ∀ i:Fin 257, (BitVec.ofNat 64 i.val)+1#64=BitVec.ofNat 64 (i.val+1) ∧
  (BitVec.ofNat 64 i.val <<< 2)=BitVec.ofNat 64 (4*i.val) :=by decide +kernel
structure Controls (image : Image) (entry division afterDiv trim : Word) : Prop where
  empty (s : MachineState) (pc : s.pc=entry) (count : s.getReg .x15=0) :
    ∃ t,Steps image s 5 5 t ∧ t.pc=trim ∧ t.getReg .x9=0 ∧ t.getReg .x18=0 ∧ t.getReg .x15=1 ∧
      RegsPreserved startRegs s t ∧ ∀ a,t.getMem a=s.getMem a
  positive (s : MachineState) (n : Nat) (nz : 0<n) (small : n≤256) (pc : s.pc=entry) (count : s.getReg .x15=.ofNat 64 n) :
    ∃ t,Steps image s 5 5 t ∧ t.pc=division ∧ t.getReg .x9=0 ∧ t.getReg .x15=.ofNat 64 n ∧
      t.getReg .x18=.ofNat 64 n ∧ t.getReg .x19=.ofNat 64 (4*n) ∧ RegsPreserved startRegs s t ∧ ∀ a,t.getMem a=s.getMem a
  finished (s : MachineState) (n : Nat) (small : n≤256) (pc : s.pc=afterDiv)
      (count : s.getReg .x15=.ofNat 64 n) (len : s.getReg .x18=.ofNat 64 n) :
    ∃ t,Steps image s 3 3 t ∧ t.pc=trim ∧ t.getReg .x15=.ofNat 64 (n+1) ∧
      t.getReg .x18=.ofNat 64 (4*n) ∧ RegsPreserved stopRegs s t ∧ ∀ a,t.getMem a=s.getMem a
end ShrincsGolfCandidate.Caps2833.PacketDigitControl
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketDigitKeygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketDigitControl
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192

theorem control : Controls keygenImage 0x1b28#64 0x1b3c#64 0x1b68#64 0x1b7c#64 where
  empty s pc count :=by
    let a:=b1b28 s
    have access : a.pc=0x1b6c#64 :=by change (if s.getReg .x15 == 0#64 then 0x1b6c#64 else 0x1b2c#64)=_;rw [count];rfl
    let b:=b1b6c a
    have p : b.pc=0x1b74#64:=rfl
    let c:=b1b74 b
    have r0 : RegsPreserved startRegs s a:=SymState.regsPreserved (by decide) s _
    have r1 : RegsPreserved startRegs a b:=SymState.regsPreserved (by decide) a _
    have r2 : RegsPreserved startRegs b c:=SymState.regsPreserved (by decide) b _
    exact ⟨c,((b1b28_steps s pc).trans (b1b6c_steps a access)).trans (b1b74_steps b p),rfl,rfl,rfl,
      by change s.getReg .x15+1#64=1#64;rw [count];rfl,fun x h=>(r2 x h).trans ((r1 x h).trans (r0 x h)),fun _=>rfl⟩
  positive s n nz size pc count :=by
    let a:=b1b28 s
    have nonzero : s.getReg .x15≠0#64 :=by
      rw [count];intro eq;have e:=congrArg BitVec.toNat eq;change n%2^64=0 at e;omega
    have access : a.pc=0x1b2c#64 :=by
      change (if s.getReg .x15 == 0#64 then 0x1b6c#64 else 0x1b2c#64)=_
      simp [nonzero]
    let t:=b1b2c a
    have r0 : RegsPreserved startRegs s a:=SymState.regsPreserved (by decide) s _
    have r1 : RegsPreserved startRegs a t:=SymState.regsPreserved (by decide) a _
    have facts:=offsets ⟨n,by omega⟩
    exact ⟨t,(b1b28_steps s pc).trans (b1b2c_steps a access),rfl,rfl,count,
      by change ((s.getReg .x15 <<< 32) >>> 32)=_;rw [count];exact facts.1,
      by change ((s.getReg .x15 <<< 32) >>> 30)=_;rw [count];exact facts.2,
      fun x h=>(r1 x h).trans (r0 x h),fun _=>rfl⟩
  finished s n size pc count len :=by
    let a:=b1b68 s
    have whereA : a.pc=0x1b74#64:=rfl
    let u:=b1b74 a
    have r0 : RegsPreserved stopRegs s a:=SymState.regsPreserved (by decide) s _
    have r1 : RegsPreserved stopRegs a u:=SymState.regsPreserved (by decide) a _
    have facts:=nextCount ⟨n,by omega⟩
    exact ⟨u,(b1b68_steps s pc).trans (b1b74_steps a whereA),rfl,
      by change s.getReg .x15+1#64=_;rw [count];exact facts.1,
      by change (s.getReg .x18 <<< 2)=_;rw [len];exact facts.2,
      fun x h=>(r1 x h).trans (r0 x h),fun _=>rfl⟩
#print axioms control
end ShrincsGolfCandidate.Caps2833.PacketDigitKeygen
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketDigitSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketDigitControl
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192

theorem control : Controls signImage 0x3ee8#64 0x3efc#64 0x3f28#64 0x3f3c#64 where
  empty s pc count :=by
    let a:=b1b28 s
    have access : a.pc=0x3f2c#64 :=by change (if s.getReg .x15 == 0#64 then 0x3f2c#64 else 0x3eec#64)=_;rw [count];rfl
    let b:=b1b6c a
    have p : b.pc=0x3f34#64:=rfl
    let c:=b1b74 b
    have r0 : RegsPreserved startRegs s a:=SymState.regsPreserved (by decide) s _
    have r1 : RegsPreserved startRegs a b:=SymState.regsPreserved (by decide) a _
    have r2 : RegsPreserved startRegs b c:=SymState.regsPreserved (by decide) b _
    exact ⟨c,((b1b28_steps s pc).trans (b1b6c_steps a access)).trans (b1b74_steps b p),rfl,rfl,rfl,
      by change s.getReg .x15+1#64=1#64;rw [count];rfl,fun x h=>(r2 x h).trans ((r1 x h).trans (r0 x h)),fun _=>rfl⟩
  positive s n nz size pc count :=by
    let a:=b1b28 s
    have nonzero : s.getReg .x15≠0#64 :=by
      rw [count];intro eq;have e:=congrArg BitVec.toNat eq;change n%2^64=0 at e;omega
    have access : a.pc=0x3eec#64 :=by
      change (if s.getReg .x15 == 0#64 then 0x3f2c#64 else 0x3eec#64)=_
      simp [nonzero]
    let t:=b1b2c a
    have r0 : RegsPreserved startRegs s a:=SymState.regsPreserved (by decide) s _
    have r1 : RegsPreserved startRegs a t:=SymState.regsPreserved (by decide) a _
    have facts:=offsets ⟨n,by omega⟩
    exact ⟨t,(b1b28_steps s pc).trans (b1b2c_steps a access),rfl,rfl,count,
      by change ((s.getReg .x15 <<< 32) >>> 32)=_;rw [count];exact facts.1,
      by change ((s.getReg .x15 <<< 32) >>> 30)=_;rw [count];exact facts.2,
      fun x h=>(r1 x h).trans (r0 x h),fun _=>rfl⟩
  finished s n size pc count len :=by
    let a:=b1b68 s
    have whereA : a.pc=0x3f34#64:=rfl
    let u:=b1b74 a
    have r0 : RegsPreserved stopRegs s a:=SymState.regsPreserved (by decide) s _
    have r1 : RegsPreserved stopRegs a u:=SymState.regsPreserved (by decide) a _
    have facts:=nextCount ⟨n,by omega⟩
    exact ⟨u,(b1b68_steps s pc).trans (b1b74_steps a whereA),rfl,
      by change s.getReg .x15+1#64=_;rw [count];exact facts.1,
      by change (s.getReg .x18 <<< 2)=_;rw [len];exact facts.2,
      fun x h=>(r1 x h).trans (r0 x h),fun _=>rfl⟩
#print axioms control
end ShrincsGolfCandidate.Caps2833.PacketDigitSign
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option maxHeartbeats 600000
set_option autoImplicit false
/- The subword framing lemmas below are adapted from the Bgs4 machine's Base and SigMem. -/
theorem extractWord32_getLsbD (w : Word) (pos i : Nat) :
    (extractWord32 w pos).getLsbD i = (decide (i < 32) && w.getLsbD (pos * 32 + i)) := by
  unfold extractWord32
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    Nat.add_comm]

private theorem getLsbD_mask32 (j : Nat) (hj : j < 64) :
    (0xFFFFFFFF#64).getLsbD j = decide (j < 32) := by
  have : 0xFFFFFFFF#64 = BitVec.ofNat 64 (2 ^ 32 - 1) := rfl
  rw [this, BitVec.getLsbD_ofNat]
  simp only [hj, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]

theorem replaceWord32_getLsbD (w : Word) (pos : Nat) (v : BitVec 32) (hpos : pos < 2)
    (j : Nat) (hj : j < 64) :
    (replaceWord32 w pos v).getLsbD j =
      if pos * 32 ≤ j ∧ j < pos * 32 + 32 then v.getLsbD (j - pos * 32) else w.getLsbD j := by
  unfold replaceWord32
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hj,
    decide_true, Bool.true_and]
  by_cases h1 : pos * 32 ≤ j
  · have hsublt : j - pos * 32 < 64 := by omega
    have hnotlt : ¬ (j < pos * 32) := by omega
    rw [getLsbD_mask32 (j - pos * 32) hsublt]
    by_cases h2 : j < pos * 32 + 32
    · have hlt32 : j - pos * 32 < 32 := by omega
      simp [h1, h2, hnotlt, hsublt, hlt32]
    · have hge32 : 32 ≤ j - pos * 32 := by omega
      have hv0 : v.getLsbD (j - pos * 32) = false := BitVec.getLsbD_of_ge v (j - pos * 32) hge32
      simp [h1, h2, hnotlt, show ¬ (j - pos * 32 < 32) by omega, hv0]
  · have hlt : j < pos * 32 := by omega
    simp [h1, hlt]

theorem extractWord32_replaceWord32_eq (w : Word) (pos : Nat) (v : BitVec 32) (hpos : pos < 2) :
    extractWord32 (replaceWord32 w pos v) pos = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [extractWord32_getLsbD, replaceWord32_getLsbD w pos v hpos (pos * 32 + i) (by omega)]
  simp [hi]

theorem extractWord32_replaceWord32_ne (w : Word) (pos₁ pos₂ : Nat) (v : BitVec 32)
    (h1 : pos₁ < 2) (h2 : pos₂ < 2) (hne : pos₁ ≠ pos₂) :
    extractWord32 (replaceWord32 w pos₁ v) pos₂ = extractWord32 w pos₂ := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [extractWord32_getLsbD, extractWord32_getLsbD,
    replaceWord32_getLsbD w pos₁ v h1 (pos₂ * 32 + i) (by omega)]
  have hnot : ¬ (pos₁ * 32 ≤ pos₂ * 32 + i ∧ pos₂ * 32 + i < pos₁ * 32 + 32) := by omega
  simp [hi, hnot]

theorem byteOffset_lt_8 (a : Word) : byteOffset a < 8 := by
  rw [byteOffset_eq]; exact Nat.mod_lt _ (by decide)

theorem getWord32_setWord32_eq (s : MachineState) (a : Word) (v : BitVec 32) :
    (s.setWord32 a v).getWord32 a = v := by
  simp only [MachineState.getWord32, MachineState.setWord32, MachineState.getMem_setMem_eq]
  exact extractWord32_replaceWord32_eq _ _ _ (by have := byteOffset_lt_8 a; omega)

theorem getWord32_setWord32_ne (s : MachineState) (a a' : Word) (v : BitVec 32)
    (ha : a.toNat % 4 = 0) (ha' : a'.toNat % 4 = 0) (hne : a' ≠ a) :
    (s.setWord32 a v).getWord32 a' = s.getWord32 a' := by
  simp only [MachineState.getWord32, MachineState.setWord32]
  by_cases hal : alignToDword a' = alignToDword a
  · rw [hal, MachineState.getMem_setMem_eq]
    have hbo : byteOffset a / 4 ≠ byteOffset a' / 4 := by
      intro hdiv
      apply hne
      apply BitVec.eq_of_toNat_eq
      have h1 := alignToDword_add_byteOffset a
      have h2 := alignToDword_add_byteOffset a'
      have hb1 : byteOffset a % 4 = 0 := by rw [byteOffset_eq]; omega
      have hb2 : byteOffset a' % 4 = 0 := by rw [byteOffset_eq]; omega
      rw [hal] at h2; omega
    exact extractWord32_replaceWord32_ne _ _ _ _
      (by have := byteOffset_lt_8 a; omega) (by have := byteOffset_lt_8 a'; omega) hbo
  · rw [MachineState.getMem_setMem_ne hal]

theorem getMem_setWord32_ne (s : MachineState) (a : Word) (v : BitVec 32) (wa : Word)
    (hne : wa ≠ alignToDword a) : (s.setWord32 a v).getMem wa = s.getMem wa := by
  simp [MachineState.setWord32, MachineState.getMem_setMem_ne hne]

/-- Offset one denotes the first 32-bit cell. The compiler points the base one cell below its array. -/
def addr (base : Word) (n : Nat) := base + BitVec.ofNat 64 (4*n)

def reads (s : MachineState) (base : Word) : Nat → List Nat
 | 0 => []
 | n+1 => (s.getWord32 (addr base (n+1))).toNat :: reads s base n

def writes (s : MachineState) (base : Word) : List Nat → MachineState
 | [] => s
 | q::qs => writes (s.setWord32 (addr base (qs.length+1)) (BitVec.ofNat 32 q)) base qs

theorem reads_length (s : MachineState) (base : Word) (n : Nat) : (reads s base n).length=n := by
  induction n with | zero=>rfl | succ n ih=>simp [reads,ih]

theorem addr_nat (base : Word) (n : Nat) (h : base.toNat + 4*n < 2^64) : (addr base n).toNat = base.toNat+4*n := by
  simp only [addr,BitVec.toNat_add,BitVec.toNat_ofNat];omega

theorem reads_below (s : MachineState) (base : Word) (n top : Nat) (v : BitVec 32)
    (ha : base.toNat%4=0) (hn : n<top) (ht : base.toNat+4*top<2^64) :
  reads (s.setWord32 (addr base top) v) base n = reads s base n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [reads,reads,ih (by omega)]
    have hb := addr_nat base top ht
    have hb' := addr_nat base (n+1) (by omega)
    rw [getWord32_setWord32_ne _ _ _ _ (by omega) (by omega) (fun h => by have he := congrArg BitVec.toNat h; omega)]

theorem reads_congr (s t : MachineState) (base : Word) (n : Nat) (h : ∀ a,t.getMem a=s.getMem a) :
    reads t base n=reads s base n := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [reads,MachineState.getWord32,h,ih]

theorem writes_congr (s t : MachineState) (base : Word) (qs : List Nat) (h : ∀ a,t.getMem a=s.getMem a) :
    ∀ a,(writes t base qs).getMem a=(writes s base qs).getMem a := by
  induction qs generalizing s t with
  | nil=>exact h
  | cons q qs ih=>
    apply ih
    intro a
    unfold MachineState.setWord32
    by_cases he : a=alignToDword (addr base (qs.length+1))
    · subst a; simp only [MachineState.getMem_setMem_eq,h]
    · simp only [MachineState.getMem_setMem_ne he,h]

#print axioms reads_below
end ShrincsGolfCandidate.Caps2833.PacketMemory
end

import ShrincsGolfCandidate.Caps2833.Forest.CdfSetup

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfHeader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv CdfProbe RomParams
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
def words : List (BitVec 32) := [0x027603b3#32, 0x007e03b3#32, 0x0043cb83#32, 0x010f9833#32, 0x0023df83#32, 0x010ee833#32, 0x017859bb#32, 0x0049de9b#32, 0x01fe8eb3#32, 0x01400f93#32, 0x03fe8eb3#32, 0x01df0fb3#32, 0x000fde83#32, 0x00f9f993#32, 0x013f8fb3#32, 0x002fcb03#32, 0x003fcf83#32, 0x01db09bb#32, 0x07fb7a63#32, 0x0003dc83#32, 0x017713bb#32, 0xfff3cc13#32, 0x01df8d3b#32, 0x00013383#32, 0x01938cb3#32, 0x01887db3#32, 0x0080006f#32]
theorem code (sg : Bool) : CodeAt (image sg) (atPC sg 0x3340) words := by
  cases sg
  · exact Verify.Code.codeAt 2256 words (by decide) (by decide +kernel)
  · exact Signer.Code.codeAt 3209 words (by decide) (by decide +kernel)

def st0 (s : MachineState) := s
def v0 (s : MachineState) : Word := BinOp.eval .mul (s.getReg .x12) (s.getReg .x7)
def st1 (s : MachineState) : MachineState := ((st0 s).setReg .x7 (v0 s)).setPC ((st0 s).pc+4#64)
def v1 (s : MachineState) : Word := BinOp.eval .add (s.getReg .x28) (v0 s)
def st2 (s : MachineState) : MachineState := ((st1 s).setReg .x7 (v1 s)).setPC ((st1 s).pc+4#64)
def addr2 (s : MachineState) : Word := ((v1 s)+4#64)
def v2 (s : MachineState) : Word := (s.getByte ((v1 s)+4#64)).zeroExtend 64
def st3 (s : MachineState) : MachineState := ((st2 s).setReg .x23 (v2 s)).setPC ((st2 s).pc+4#64)
def v3 (s : MachineState) : Word := BinOp.eval .sll (s.getReg .x31) (s.getReg .x16)
def st4 (s : MachineState) : MachineState := ((st3 s).setReg .x16 (v3 s)).setPC ((st3 s).pc+4#64)
def addr4 (s : MachineState) : Word := ((v1 s)+2#64)
def v4 (s : MachineState) : Word := (s.getHalfword ((v1 s)+2#64)).zeroExtend 64
def st5 (s : MachineState) : MachineState := ((st4 s).setReg .x31 (v4 s)).setPC ((st4 s).pc+4#64)
def v5 (s : MachineState) : Word := BinOp.eval .or (s.getReg .x29) (v3 s)
def st6 (s : MachineState) : MachineState := ((st5 s).setReg .x16 (v5 s)).setPC ((st5 s).pc+4#64)
def v6 (s : MachineState) : Word := BinOp.eval (.w .srl) (v5 s) (v2 s)
def st7 (s : MachineState) : MachineState := ((st6 s).setReg .x19 (v6 s)).setPC ((st6 s).pc+4#64)
def v7 (s : MachineState) : Word := BinOp.eval (.w .srl) (v6 s) 4#64
def st8 (s : MachineState) : MachineState := ((st7 s).setReg .x29 (v7 s)).setPC ((st7 s).pc+4#64)
def v8 (s : MachineState) : Word := BinOp.eval .add (v7 s) (v4 s)
def st9 (s : MachineState) : MachineState := ((st8 s).setReg .x29 (v8 s)).setPC ((st8 s).pc+4#64)
def v9 (s : MachineState) : Word := BinOp.eval .add (s.getReg .x0) 20#64
def st10 (s : MachineState) : MachineState := ((st9 s).setReg .x31 (v9 s)).setPC ((st9 s).pc+4#64)
def v10 (s : MachineState) : Word := BinOp.eval .mul (v8 s) (v9 s)
def st11 (s : MachineState) : MachineState := ((st10 s).setReg .x29 (v10 s)).setPC ((st10 s).pc+4#64)
def v11 (s : MachineState) : Word := BinOp.eval .add (s.getReg .x30) (v10 s)
def st12 (s : MachineState) : MachineState := ((st11 s).setReg .x31 (v11 s)).setPC ((st11 s).pc+4#64)
def addr12 (s : MachineState) : Word := ((v11 s)+0#64)
def v12 (s : MachineState) : Word := (s.getHalfword ((v11 s)+0#64)).zeroExtend 64
def st13 (s : MachineState) : MachineState := ((st12 s).setReg .x29 (v12 s)).setPC ((st12 s).pc+4#64)
def v13 (s : MachineState) : Word := BinOp.eval .and (v6 s) 15#64
def st14 (s : MachineState) : MachineState := ((st13 s).setReg .x19 (v13 s)).setPC ((st13 s).pc+4#64)
def v14 (s : MachineState) : Word := BinOp.eval .add (v11 s) (v13 s)
def st15 (s : MachineState) : MachineState := ((st14 s).setReg .x31 (v14 s)).setPC ((st14 s).pc+4#64)
def addr15 (s : MachineState) : Word := ((v14 s)+2#64)
def v15 (s : MachineState) : Word := (s.getByte ((v14 s)+2#64)).zeroExtend 64
def st16 (s : MachineState) : MachineState := ((st15 s).setReg .x22 (v15 s)).setPC ((st15 s).pc+4#64)
def addr16 (s : MachineState) : Word := ((v14 s)+3#64)
def v16 (s : MachineState) : Word := (s.getByte ((v14 s)+3#64)).zeroExtend 64
def st17 (s : MachineState) : MachineState := ((st16 s).setReg .x31 (v16 s)).setPC ((st16 s).pc+4#64)
def v17 (s : MachineState) : Word := BinOp.eval (.w .add) (v15 s) (v12 s)
def st18 (s : MachineState) : MachineState := ((st17 s).setReg .x19 (v17 s)).setPC ((st17 s).pc+4#64)
def active (s : MachineState) : Prop := (v15 s).toNat < (v16 s).toNat
def early (s : MachineState) : MachineState := (st18 s).setPC ((st18 s).pc+116#64)
def st19 (s : MachineState) : MachineState := ((st18 s)).setPC ((st18 s).pc+4#64)
def addr19 (s : MachineState) : Word := ((v1 s)+0#64)
def v19 (s : MachineState) : Word := (s.getHalfword ((v1 s)+0#64)).zeroExtend 64
def st20 (s : MachineState) : MachineState := ((st19 s).setReg .x25 (v19 s)).setPC ((st19 s).pc+4#64)
def v20 (s : MachineState) : Word := BinOp.eval (.w .sll) (s.getReg .x14) (v2 s)
def st21 (s : MachineState) : MachineState := ((st20 s).setReg .x7 (v20 s)).setPC ((st20 s).pc+4#64)
def v21 (s : MachineState) : Word := BinOp.eval .xor (v20 s) 18446744073709551615#64
def st22 (s : MachineState) : MachineState := ((st21 s).setReg .x24 (v21 s)).setPC ((st21 s).pc+4#64)
def v22 (s : MachineState) : Word := BinOp.eval (.w .add) (v16 s) (v12 s)
def st23 (s : MachineState) : MachineState := ((st22 s).setReg .x26 (v22 s)).setPC ((st22 s).pc+4#64)
def addr23 (s : MachineState) : Word := ((s.getReg .x2)+0#64)
def v23 (s : MachineState) : Word := (s.getMem ((s.getReg .x2)+0#64))
def st24 (s : MachineState) : MachineState := ((st23 s).setReg .x7 (v23 s)).setPC ((st23 s).pc+4#64)
def v24 (s : MachineState) : Word := BinOp.eval .add (v23 s) (v19 s)
def st25 (s : MachineState) : MachineState := ((st24 s).setReg .x25 (v24 s)).setPC ((st24 s).pc+4#64)
def v25 (s : MachineState) : Word := BinOp.eval .and (v5 s) (v21 s)
def st26 (s : MachineState) : MachineState := ((st25 s).setReg .x27 (v25 s)).setPC ((st25 s).pc+4#64)
def st27 (s : MachineState) : MachineState := ((st26 s).setReg .x0 ((st26 s).pc+4#64)).setPC ((st26 s).pc+8#64)

structure ValidPrefix (s : MachineState) : Prop where
  read2 : accessValid (addr2 s) 1=true
  read4 : accessValid (addr4 s) 2=true
  read12 : accessValid (addr12 s) 2=true
  read15 : accessValid (addr15 s) 1=true
  read16 : accessValid (addr16 s) 1=true

structure ValidTail (s : MachineState) : Prop where
  read19 : accessValid (addr19 s) 2=true
  read23 : accessValid (addr23 s) 8=true

theorem pc0 (sg : Bool) (s : MachineState) (p : s.pc=atPC sg 0x3340) : (st0 s).pc=atPC sg 0x3340 := by
  exact p
theorem pc1 (sg : Bool) (s : MachineState) (p : s.pc=atPC sg 0x3340) : (st1 s).pc=atPC sg 0x3344 := by
  change (st0 s).pc+4#64=_
  rw [pc0 sg s p]; cases sg <;>rfl
theorem pc2 (sg : Bool) (s : MachineState) (p : s.pc=atPC sg 0x3340) : (st2 s).pc=atPC sg 0x3348 := by
  change (st1 s).pc+4#64=_
  rw [pc1 sg s p]; cases sg <;>rfl
theorem pc3 (sg : Bool) (s : MachineState) (p : s.pc=atPC sg 0x3340) : (st3 s).pc=atPC sg 0x334c := by
  change (st2 s).pc+4#64=_
  rw [pc2 sg s p]; cases sg <;>rfl
theorem pc4 (sg : Bool) (s : MachineState) (p : s.pc=atPC sg 0x3340) : (st4 s).pc=atPC sg 0x3350 := by
  change (st3 s).pc+4#64=_
  rw [pc3 sg s p]; cases sg <;>rfl
theorem pc5 (sg : Bool) (s : MachineState) (p : s.pc=atPC sg 0x3340) : (st5 s).pc=atPC sg 0x3354 := by
  change (st4 s).pc+4#64=_
  rw [pc4 sg s p]; cases sg <;>rfl
theorem pc6 (sg : Bool) (s : MachineState) (p : s.pc=atPC sg 0x3340) : (st6 s).pc=atPC sg 0x3358 := by
  change (st5 s).pc+4#64=_
  rw [pc5 sg s p]; cases sg <;>rfl
theorem pc7 (sg : Bool) (s : MachineState) (p : s.pc=atPC sg 0x3340) : (st7 s).pc=atPC sg 0x335c := by
  change (st6 s).pc+4#64=_
  rw [pc6 sg s p]; cases sg <;>rfl
theorem pc8 (sg : Bool) (s : MachineState) (p : s.pc=atPC sg 0x3340) : (st8 s).pc=atPC sg 0x3360 := by
  change (st7 s).pc+4#64=_
  rw [pc7 sg s p]; cases sg <;>rfl
theorem pc9 (sg : Bool) (s : MachineState) (p : s.pc=atPC sg 0x3340) : (st9 s).pc=atPC sg 0x3364 := by
  change (st8 s).pc+4#64=_
  rw [pc8 sg s p]; cases sg <;>rfl
theorem pc10 (sg : Bool) (s : MachineState) (p : s.pc=atPC sg 0x3340) : (st10 s).pc=atPC sg 0x3368 := by
  change (st9 s).pc+4#64=_
  rw [pc9 sg s p]; cases sg <;>rfl
theorem pc11 (sg : Bool) (s : MachineState) (p : s.pc=atPC sg 0x3340) : (st11 s).pc=atPC sg 0x336c := by
  change (st10 s).pc+4#64=_
  rw [pc10 sg s p]; cases sg <;>rfl
theorem pc12 (sg : Bool) (s : MachineState) (p : s.pc=atPC sg 0x3340) : (st12 s).pc=atPC sg 0x3370 := by
  change (st11 s).pc+4#64=_
  rw [pc11 sg s p]; cases sg <;>rfl
theorem pc13 (sg : Bool) (s : MachineState) (p : s.pc=atPC sg 0x3340) : (st13 s).pc=atPC sg 0x3374 := by
  change (st12 s).pc+4#64=_
  rw [pc12 sg s p]; cases sg <;>rfl
theorem pc14 (sg : Bool) (s : MachineState) (p : s.pc=atPC sg 0x3340) : (st14 s).pc=atPC sg 0x3378 := by
  change (st13 s).pc+4#64=_
  rw [pc13 sg s p]; cases sg <;>rfl
theorem pc15 (sg : Bool) (s : MachineState) (p : s.pc=atPC sg 0x3340) : (st15 s).pc=atPC sg 0x337c := by
  change (st14 s).pc+4#64=_
  rw [pc14 sg s p]; cases sg <;>rfl
theorem pc16 (sg : Bool) (s : MachineState) (p : s.pc=atPC sg 0x3340) : (st16 s).pc=atPC sg 0x3380 := by
  change (st15 s).pc+4#64=_
  rw [pc15 sg s p]; cases sg <;>rfl
theorem pc17 (sg : Bool) (s : MachineState) (p : s.pc=atPC sg 0x3340) : (st17 s).pc=atPC sg 0x3384 := by
  change (st16 s).pc+4#64=_
  rw [pc16 sg s p]; cases sg <;>rfl
theorem pc18 (sg : Bool) (s : MachineState) (p : s.pc=atPC sg 0x3340) : (st18 s).pc=atPC sg 0x3388 := by
  change (st17 s).pc+4#64=_
  rw [pc17 sg s p]; cases sg <;>rfl
theorem pc19 (sg : Bool) (s : MachineState) (p : s.pc=atPC sg 0x3340) : (st19 s).pc=atPC sg 0x338c := by
  change (st18 s).pc+4#64=_
  rw [pc18 sg s p]; cases sg <;>rfl
theorem pc20 (sg : Bool) (s : MachineState) (p : s.pc=atPC sg 0x3340) : (st20 s).pc=atPC sg 0x3390 := by
  change (st19 s).pc+4#64=_
  rw [pc19 sg s p]; cases sg <;>rfl
theorem pc21 (sg : Bool) (s : MachineState) (p : s.pc=atPC sg 0x3340) : (st21 s).pc=atPC sg 0x3394 := by
  change (st20 s).pc+4#64=_
  rw [pc20 sg s p]; cases sg <;>rfl
theorem pc22 (sg : Bool) (s : MachineState) (p : s.pc=atPC sg 0x3340) : (st22 s).pc=atPC sg 0x3398 := by
  change (st21 s).pc+4#64=_
  rw [pc21 sg s p]; cases sg <;>rfl
theorem pc23 (sg : Bool) (s : MachineState) (p : s.pc=atPC sg 0x3340) : (st23 s).pc=atPC sg 0x339c := by
  change (st22 s).pc+4#64=_
  rw [pc22 sg s p]; cases sg <;>rfl
theorem pc24 (sg : Bool) (s : MachineState) (p : s.pc=atPC sg 0x3340) : (st24 s).pc=atPC sg 0x33a0 := by
  change (st23 s).pc+4#64=_
  rw [pc23 sg s p]; cases sg <;>rfl
theorem pc25 (sg : Bool) (s : MachineState) (p : s.pc=atPC sg 0x3340) : (st25 s).pc=atPC sg 0x33a4 := by
  change (st24 s).pc+4#64=_
  rw [pc24 sg s p]; cases sg <;>rfl
theorem pc26 (sg : Bool) (s : MachineState) (p : s.pc=atPC sg 0x3340) : (st26 s).pc=atPC sg 0x33a8 := by
  change (st25 s).pc+4#64=_
  rw [pc25 sg s p]; cases sg <;>rfl
theorem pc27 (sg : Bool) (s : MachineState) (p : s.pc=atPC sg 0x3340) : (st27 s).pc=atPC sg 0x33b0 := by
  change (st26 s).pc+8#64=_
  rw [pc26 sg s p]; cases sg <;>rfl
instance (s : MachineState) : Decidable (active s) := inferInstanceAs (Decidable ((v15 s).toNat < (v16 s).toNat))
theorem pcEarly (sg : Bool) (s : MachineState) (p : s.pc=atPC sg 0x3340) : (early s).pc=atPC sg 0x33fc := by
  change (st18 s).pc+116#64=_
  rw [pc18 sg s p];cases sg <;>rfl
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfHeader

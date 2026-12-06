import ShrincsGolfCandidate.Caps2833.WirePackProof.Body00
import ShrincsGolfCandidate.Caps2833.WirePackProof.Body14

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Mul2
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open Block
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
def state (s : MachineState) := (b2c60 (b2c5c (b2c58 (b2c50 (b2c4c s)))))
def value (s : MachineState) : Word :=
  (s.getWord32 (s.getReg .x25)).zeroExtend 64 * s.getReg .x21 + s.getReg .x23
def written (s : MachineState) := s.setWord32 (s.getReg .x25) ((value s).truncate 32)
def cap (s : MachineState) := ((written s).getWord32 (s.getReg .x2+112)).zeroExtend 64
theorem run (s : MachineState) (p : s.pc = 0x2c4c#64)
    (pa : accessValid (s.getReg .x25) 4=true) (sp : accessValid (s.getReg .x2+112#64) 4=true) :
    Steps signImage s 9 12 (state s) := by
  let a := b2c4c s
  let b := b2c50 a
  let c := b2c58 b
  let d := b2c5c c
  have p1 : a.pc=0x2c50#64 := by change s.pc+4=_;rw [p];rfl
  have p2 : b.pc=0x2c58#64 := rfl
  have p3 : c.pc=0x2c5c#64 := rfl
  have p4 : d.pc=0x2c60#64 := rfl
  have A : accessValid (s.getReg .x25+signExtend12 0#12) 4=true := by
    change accessValid (s.getReg .x25+0#64) 4=true
    simpa only [BitVec.add_zero] using pa
  exact ((((b2c4c_steps s p A).trans (b2c50_steps a p1 (by trivial))).trans
    (b2c58_steps b p2 A)).trans (b2c5c_steps c p3 sp)).trans (b2c60_steps d p4 (by trivial))

theorem effect (s : MachineState) :
    (state s).getReg .x23=value s >>> 32 ∧
    (state s).getReg .x25=s.getReg .x25+4 ∧
    (state s).getReg .x24=s.getReg .x24+1 ∧
    (state s).getReg .x22=cap s ∧
    (∀q,(state s).getMem q=(written s).getMem q) ∧
    (state s).pc=(if (s.getReg .x24+1).ult (cap s) then 0x2c4c#64 else 0x2c70#64) := by
  have addr (v : Word) : v+signExtend12 0#12=v := by
    change v+0#64=v;exact BitVec.add_zero v
  simp only [state,b2c4c,b2c50,b2c58,b2c5c,b2c60,Result.toState_pc,Result.toState_getReg,
    b2c50Sym.res,b2c60Sym.res,RegFile.get,E.eval,BinOp.eval,LoadKind.read,StoreKind.write,addr]
  exact ⟨rfl,rfl,rfl,rfl,fun _=>rfl,rfl⟩
#print axioms run
#print axioms effect
end ShrincsGolfCandidate.Caps2833.WirePackProof.Mul2
end

section

namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Mul3
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open Block
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
def state (s : MachineState) := (b2cb8 (b2cb4 (b2cb0 (b2ca8 (b2ca4 s)))))
def value (s : MachineState) : Word :=
  (s.getWord32 (s.getReg .x25)).zeroExtend 64 * s.getReg .x21 + s.getReg .x23
def written (s : MachineState) := s.setWord32 (s.getReg .x25) ((value s).truncate 32)
def cap (s : MachineState) := ((written s).getWord32 (s.getReg .x2+112)).zeroExtend 64
theorem run (s : MachineState) (p : s.pc = 0x2ca4#64)
    (pa : accessValid (s.getReg .x25) 4=true) (sp : accessValid (s.getReg .x2+112#64) 4=true) :
    Steps signImage s 9 12 (state s) := by
  let a := b2ca4 s
  let b := b2ca8 a
  let c := b2cb0 b
  let d := b2cb4 c
  have p1 : a.pc=0x2ca8#64 := by change s.pc+4=_;rw [p];rfl
  have p2 : b.pc=0x2cb0#64 := rfl
  have p3 : c.pc=0x2cb4#64 := rfl
  have p4 : d.pc=0x2cb8#64 := rfl
  have A : accessValid (s.getReg .x25+signExtend12 0#12) 4=true := by
    change accessValid (s.getReg .x25+0#64) 4=true
    simpa only [BitVec.add_zero] using pa
  exact ((((b2ca4_steps s p A).trans (b2ca8_steps a p1 (by trivial))).trans
    (b2cb0_steps b p2 A)).trans (b2cb4_steps c p3 sp)).trans (b2cb8_steps d p4 (by trivial))

theorem effect (s : MachineState) :
    (state s).getReg .x23=value s >>> 32 ∧
    (state s).getReg .x25=s.getReg .x25+4 ∧
    (state s).getReg .x24=s.getReg .x24+1 ∧
    (state s).getReg .x22=cap s ∧
    (∀q,(state s).getMem q=(written s).getMem q) ∧
    (state s).pc=(if (s.getReg .x24+1).ult (cap s) then 0x2ca4#64 else 0x2cc8#64) := by
  have addr (v : Word) : v+signExtend12 0#12=v := by
    change v+0#64=v;exact BitVec.add_zero v
  simp only [state,b2ca4,b2ca8,b2cb0,b2cb4,b2cb8,Result.toState_pc,Result.toState_getReg,
    b2ca8Sym.res,b2cb8Sym.res,RegFile.get,E.eval,BinOp.eval,LoadKind.read,StoreKind.write,addr]
  exact ⟨rfl,rfl,rfl,rfl,fun _=>rfl,rfl⟩
#print axioms run
#print axioms effect
end ShrincsGolfCandidate.Caps2833.WirePackProof.Mul3
end

section

namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Mul4
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open Block
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
def state (s : MachineState) := (b2d10 (b2d0c (b2d08 (b2d00 (b2cfc s)))))
def value (s : MachineState) : Word :=
  (s.getWord32 (s.getReg .x25)).zeroExtend 64 * s.getReg .x22 + s.getReg .x21
def written (s : MachineState) := s.setWord32 (s.getReg .x25) ((value s).truncate 32)
def cap (s : MachineState) := ((written s).getWord32 (s.getReg .x2+112)).zeroExtend 64
theorem run (s : MachineState) (p : s.pc = 0x2cfc#64)
    (pa : accessValid (s.getReg .x25) 4=true) (sp : accessValid (s.getReg .x2+112#64) 4=true) :
    Steps signImage s 9 12 (state s) := by
  let a := b2cfc s
  let b := b2d00 a
  let c := b2d08 b
  let d := b2d0c c
  have p1 : a.pc=0x2d00#64 := by change s.pc+4=_;rw [p];rfl
  have p2 : b.pc=0x2d08#64 := rfl
  have p3 : c.pc=0x2d0c#64 := rfl
  have p4 : d.pc=0x2d10#64 := rfl
  have A : accessValid (s.getReg .x25+signExtend12 0#12) 4=true := by
    change accessValid (s.getReg .x25+0#64) 4=true
    simpa only [BitVec.add_zero] using pa
  exact ((((b2cfc_steps s p A).trans (b2d00_steps a p1 (by trivial))).trans
    (b2d08_steps b p2 A)).trans (b2d0c_steps c p3 sp)).trans (b2d10_steps d p4 (by trivial))

theorem effect (s : MachineState) :
    (state s).getReg .x21=value s >>> 32 ∧
    (state s).getReg .x25=s.getReg .x25+4 ∧
    (state s).getReg .x24=s.getReg .x24+1 ∧
    (state s).getReg .x23=cap s ∧
    (∀q,(state s).getMem q=(written s).getMem q) ∧
    (state s).pc=(if (s.getReg .x24+1).ult (cap s) then 0x2cfc#64 else 0x2d20#64) := by
  have addr (v : Word) : v+signExtend12 0#12=v := by
    change v+0#64=v;exact BitVec.add_zero v
  simp only [state,b2cfc,b2d00,b2d08,b2d0c,b2d10,Result.toState_pc,Result.toState_getReg,
    b2d00Sym.res,b2d10Sym.res,RegFile.get,E.eval,BinOp.eval,LoadKind.read,StoreKind.write,addr]
  exact ⟨rfl,rfl,rfl,rfl,fun _=>rfl,rfl⟩
#print axioms run
#print axioms effect
end ShrincsGolfCandidate.Caps2833.WirePackProof.Mul4
end

section

namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Mul5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open Block
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
def state (s : MachineState) := (b2d68 (b2d64 (b2d60 (b2d58 (b2d54 s)))))
def value (s : MachineState) : Word :=
  (s.getWord32 (s.getReg .x25)).zeroExtend 64 * s.getReg .x22 + s.getReg .x21
def written (s : MachineState) := s.setWord32 (s.getReg .x25) ((value s).truncate 32)
def cap (s : MachineState) := ((written s).getWord32 (s.getReg .x2+112)).zeroExtend 64
theorem run (s : MachineState) (p : s.pc = 0x2d54#64)
    (pa : accessValid (s.getReg .x25) 4=true) (sp : accessValid (s.getReg .x2+112#64) 4=true) :
    Steps signImage s 9 12 (state s) := by
  let a := b2d54 s
  let b := b2d58 a
  let c := b2d60 b
  let d := b2d64 c
  have p1 : a.pc=0x2d58#64 := by change s.pc+4=_;rw [p];rfl
  have p2 : b.pc=0x2d60#64 := rfl
  have p3 : c.pc=0x2d64#64 := rfl
  have p4 : d.pc=0x2d68#64 := rfl
  have A : accessValid (s.getReg .x25+signExtend12 0#12) 4=true := by
    change accessValid (s.getReg .x25+0#64) 4=true
    simpa only [BitVec.add_zero] using pa
  exact ((((b2d54_steps s p A).trans (b2d58_steps a p1 (by trivial))).trans
    (b2d60_steps b p2 A)).trans (b2d64_steps c p3 sp)).trans (b2d68_steps d p4 (by trivial))

theorem effect (s : MachineState) :
    (state s).getReg .x21=value s >>> 32 ∧
    (state s).getReg .x25=s.getReg .x25+4 ∧
    (state s).getReg .x24=s.getReg .x24+1 ∧
    (state s).getReg .x23=cap s ∧
    (∀q,(state s).getMem q=(written s).getMem q) ∧
    (state s).pc=(if (s.getReg .x24+1).ult (cap s) then 0x2d54#64 else 0x2d78#64) := by
  have addr (v : Word) : v+signExtend12 0#12=v := by
    change v+0#64=v;exact BitVec.add_zero v
  simp only [state,b2d54,b2d58,b2d60,b2d64,b2d68,Result.toState_pc,Result.toState_getReg,
    b2d58Sym.res,b2d68Sym.res,RegFile.get,E.eval,BinOp.eval,LoadKind.read,StoreKind.write,addr]
  exact ⟨rfl,rfl,rfl,rfl,fun _=>rfl,rfl⟩
#print axioms run
#print axioms effect
end ShrincsGolfCandidate.Caps2833.WirePackProof.Mul5
end

section

namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Mul6
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open Block
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
def state (s : MachineState) := (b2dc0 (b2dbc (b2db8 (b2db0 (b2dac s)))))
def value (s : MachineState) : Word :=
  (s.getWord32 (s.getReg .x25)).zeroExtend 64 * s.getReg .x22 + s.getReg .x21
def written (s : MachineState) := s.setWord32 (s.getReg .x25) ((value s).truncate 32)
def cap (s : MachineState) := ((written s).getWord32 (s.getReg .x2+112)).zeroExtend 64
theorem run (s : MachineState) (p : s.pc = 0x2dac#64)
    (pa : accessValid (s.getReg .x25) 4=true) (sp : accessValid (s.getReg .x2+112#64) 4=true) :
    Steps signImage s 9 12 (state s) := by
  let a := b2dac s
  let b := b2db0 a
  let c := b2db8 b
  let d := b2dbc c
  have p1 : a.pc=0x2db0#64 := by change s.pc+4=_;rw [p];rfl
  have p2 : b.pc=0x2db8#64 := rfl
  have p3 : c.pc=0x2dbc#64 := rfl
  have p4 : d.pc=0x2dc0#64 := rfl
  have A : accessValid (s.getReg .x25+signExtend12 0#12) 4=true := by
    change accessValid (s.getReg .x25+0#64) 4=true
    simpa only [BitVec.add_zero] using pa
  exact ((((b2dac_steps s p A).trans (b2db0_steps a p1 (by trivial))).trans
    (b2db8_steps b p2 A)).trans (b2dbc_steps c p3 sp)).trans (b2dc0_steps d p4 (by trivial))

theorem effect (s : MachineState) :
    (state s).getReg .x21=value s >>> 32 ∧
    (state s).getReg .x25=s.getReg .x25+4 ∧
    (state s).getReg .x24=s.getReg .x24+1 ∧
    (state s).getReg .x23=cap s ∧
    (∀q,(state s).getMem q=(written s).getMem q) ∧
    (state s).pc=(if (s.getReg .x24+1).ult (cap s) then 0x2dac#64 else 0x2dd0#64) := by
  have addr (v : Word) : v+signExtend12 0#12=v := by
    change v+0#64=v;exact BitVec.add_zero v
  simp only [state,b2dac,b2db0,b2db8,b2dbc,b2dc0,Result.toState_pc,Result.toState_getReg,
    b2db0Sym.res,b2dc0Sym.res,RegFile.get,E.eval,BinOp.eval,LoadKind.read,StoreKind.write,addr]
  exact ⟨rfl,rfl,rfl,rfl,fun _=>rfl,rfl⟩
#print axioms run
#print axioms effect
end ShrincsGolfCandidate.Caps2833.WirePackProof.Mul6
end

section

namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Mul7
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open Block
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
def state (s : MachineState) := (b2e18 (b2e14 (b2e10 (b2e08 (b2e04 s)))))
def value (s : MachineState) : Word :=
  (s.getWord32 (s.getReg .x24)).zeroExtend 64 * s.getReg .x21 + s.getReg .x22
def written (s : MachineState) := s.setWord32 (s.getReg .x24) ((value s).truncate 32)
def cap (s : MachineState) := ((written s).getWord32 (s.getReg .x2+112)).zeroExtend 64
theorem run (s : MachineState) (p : s.pc = 0x2e04#64)
    (pa : accessValid (s.getReg .x24) 4=true) (sp : accessValid (s.getReg .x2+112#64) 4=true) :
    Steps signImage s 9 12 (state s) := by
  let a := b2e04 s
  let b := b2e08 a
  let c := b2e10 b
  let d := b2e14 c
  have p1 : a.pc=0x2e08#64 := by change s.pc+4=_;rw [p];rfl
  have p2 : b.pc=0x2e10#64 := rfl
  have p3 : c.pc=0x2e14#64 := rfl
  have p4 : d.pc=0x2e18#64 := rfl
  have A : accessValid (s.getReg .x24+signExtend12 0#12) 4=true := by
    change accessValid (s.getReg .x24+0#64) 4=true
    simpa only [BitVec.add_zero] using pa
  exact ((((b2e04_steps s p A).trans (b2e08_steps a p1 (by trivial))).trans
    (b2e10_steps b p2 A)).trans (b2e14_steps c p3 sp)).trans (b2e18_steps d p4 (by trivial))

theorem effect (s : MachineState) :
    (state s).getReg .x22=value s >>> 32 ∧
    (state s).getReg .x24=s.getReg .x24+4 ∧
    (state s).getReg .x23=s.getReg .x23+1 ∧
    (state s).getReg .x25=cap s ∧
    (∀q,(state s).getMem q=(written s).getMem q) ∧
    (state s).pc=(if (s.getReg .x23+1).ult (cap s) then 0x2e04#64 else 0x2e28#64) := by
  have addr (v : Word) : v+signExtend12 0#12=v := by
    change v+0#64=v;exact BitVec.add_zero v
  simp only [state,b2e04,b2e08,b2e10,b2e14,b2e18,Result.toState_pc,Result.toState_getReg,
    b2e08Sym.res,b2e18Sym.res,RegFile.get,E.eval,BinOp.eval,LoadKind.read,StoreKind.write,addr]
  exact ⟨rfl,rfl,rfl,rfl,fun _=>rfl,rfl⟩
#print axioms run
#print axioms effect
end ShrincsGolfCandidate.Caps2833.WirePackProof.Mul7
end

section

namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Mul8
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open Block
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
def state (s : MachineState) := (b2e9c (b2e98 (b2e94 (b2e8c (b2e88 s)))))
def value (s : MachineState) : Word :=
  (s.getWord32 (s.getReg .x26)).zeroExtend 64 * s.getReg .x20 + s.getReg .x24
def written (s : MachineState) := s.setWord32 (s.getReg .x26) ((value s).truncate 32)
def cap (s : MachineState) := ((written s).getWord32 (s.getReg .x2+112)).zeroExtend 64
theorem run (s : MachineState) (p : s.pc = 0x2e88#64)
    (pa : accessValid (s.getReg .x26) 4=true) (sp : accessValid (s.getReg .x2+112#64) 4=true) :
    Steps signImage s 9 12 (state s) := by
  let a := b2e88 s
  let b := b2e8c a
  let c := b2e94 b
  let d := b2e98 c
  have p1 : a.pc=0x2e8c#64 := by change s.pc+4=_;rw [p];rfl
  have p2 : b.pc=0x2e94#64 := rfl
  have p3 : c.pc=0x2e98#64 := rfl
  have p4 : d.pc=0x2e9c#64 := rfl
  have A : accessValid (s.getReg .x26+signExtend12 0#12) 4=true := by
    change accessValid (s.getReg .x26+0#64) 4=true
    simpa only [BitVec.add_zero] using pa
  exact ((((b2e88_steps s p A).trans (b2e8c_steps a p1 (by trivial))).trans
    (b2e94_steps b p2 A)).trans (b2e98_steps c p3 sp)).trans (b2e9c_steps d p4 (by trivial))

theorem effect (s : MachineState) :
    (state s).getReg .x24=value s >>> 32 ∧
    (state s).getReg .x26=s.getReg .x26+4 ∧
    (state s).getReg .x25=s.getReg .x25+1 ∧
    (state s).getReg .x27=cap s ∧
    (∀q,(state s).getMem q=(written s).getMem q) ∧
    (state s).pc=(if (s.getReg .x25+1).ult (cap s) then 0x2e88#64 else 0x2eac#64) := by
  have addr (v : Word) : v+signExtend12 0#12=v := by
    change v+0#64=v;exact BitVec.add_zero v
  simp only [state,b2e88,b2e8c,b2e94,b2e98,b2e9c,Result.toState_pc,Result.toState_getReg,
    b2e8cSym.res,b2e9cSym.res,RegFile.get,E.eval,BinOp.eval,LoadKind.read,StoreKind.write,addr]
  exact ⟨rfl,rfl,rfl,rfl,fun _=>rfl,rfl⟩
#print axioms run
#print axioms effect
end ShrincsGolfCandidate.Caps2833.WirePackProof.Mul8
end

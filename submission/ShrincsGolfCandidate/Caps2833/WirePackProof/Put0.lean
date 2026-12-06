import ShrincsGolfCandidate.Caps2833.WirePackProof.Body00
import ShrincsGolfCandidate.Caps2833.WirePackNodeSuffix
import ShrincsGolfCandidate.Caps2833.WirePackProof.Body14

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WirePut.P0
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open WirePackProof.Block
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8192
def shape : Config := ⟨0x2740#64,0x2784#64,.x26,.x25,.x24,.x28,.x7,.x27,.x1,false,[.x8,.x13,.x14]⟩
def write (s : MachineState) := b2760 (b275c (b274c (b2748 (b2740 s))))
def select (s : MachineState) := b2770 s
def shorten (s : MachineState) := b277c s
theorem run (s : MachineState) (p : s.pc = shape.entry)
    (access : accessValid (shape.address s) 1=true) : Steps signImage s 12 12 (write s) := by
  let a := b2740 s
  let b := b2748 a
  let c := b274c b
  let d := b275c c
  have p1 : a.pc=0x2748#64 := rfl
  have p2 : b.pc=0x274c#64 := rfl
  have p3 : c.pc=0x275c#64 := rfl
  have p4 : d.pc=0x2760#64 := rfl
  exact ((((b2740_steps s p (by trivial)).trans (b2748_steps a p1 access)).trans
    (b274c_steps b p2 (by trivial))).trans (b275c_steps c p3 access)).trans (b2760_steps d p4 (by trivial))
theorem effect (s : MachineState) :
    (write s).getReg shape.pos=s.getReg shape.take+s.getReg shape.pos ∧
    (write s).getReg shape.bits=shape.newBits s ∧ (write s).getReg shape.value=shape.newValue s ∧
    (∀q,(write s).getMem q=(shape.stored s).getMem q) ∧
    (write s).pc=(if shape.newBits s == 0#64 then shape.exit else shape.entry+48) := by
  exact ⟨rfl,rfl,rfl,fun _=>rfl,rfl⟩
theorem select_run (s : MachineState) (p : s.pc=shape.entry+48) : Steps signImage s 3 3 (select s) :=
  b2770_steps s p (by trivial)
theorem select_effect (s : MachineState) :
    let off:=s.getReg shape.pos &&& 7
    let avail:=s.getReg shape.eight-off
    (select s).getReg shape.offset=off ∧ (select s).getReg shape.take=avail ∧
    (select s).pc=(if avail.ult (s.getReg shape.bits) then shape.entry else shape.entry+60) ∧
    (∀q,(select s).getMem q=s.getMem q) := ⟨rfl,rfl,rfl,fun _=>rfl⟩
theorem shorten_run (s : MachineState) (p : s.pc=shape.entry+60) : Steps signImage s 2 2 (shorten s) :=
  b277c_steps s p (by trivial)
theorem shorten_effect (s : MachineState) : (shorten s).getReg shape.take=s.getReg shape.bits ∧
    (shorten s).pc=shape.entry ∧ (∀q,(shorten s).getMem q=s.getMem q) := ⟨rfl,rfl,fun _=>rfl⟩
theorem regs (s : MachineState) : RegsPreserved shape.changes s (write s) := by
  intro r h;cases r <;> first | rfl | exact False.elim (h (by decide))
theorem select_regs (s : MachineState) : RegsPreserved [shape.take,shape.offset] s (select s) := by
  intro r h;cases r <;> first | rfl | exact False.elim (h (by decide))
theorem shorten_regs (s : MachineState) : RegsPreserved [shape.take] s (shorten s) := by
  intro r h;cases r <;> first | rfl | exact False.elim (h (by decide))
#print axioms effect
#print axioms select_run
end ShrincsGolfCandidate.Caps2833.WirePut.P0
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePut.P1
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open WirePackProof.Block
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8192
def shape : Config := ⟨0x2794#64,0x27d8#64,.x23,.x24,.x22,.x28,.x7,.x25,.x26,false,[.x8,.x13,.x14]⟩
def write (s : MachineState) := b27b4 (b27b0 (b27a0 (b279c (b2794 s))))
def select (s : MachineState) := b27c4 s
def shorten (s : MachineState) := b27d0 s
theorem run (s : MachineState) (p : s.pc = shape.entry)
    (access : accessValid (shape.address s) 1=true) : Steps signImage s 12 12 (write s) := by
  let a := b2794 s
  let b := b279c a
  let c := b27a0 b
  let d := b27b0 c
  have p1 : a.pc=0x279c#64 := rfl
  have p2 : b.pc=0x27a0#64 := rfl
  have p3 : c.pc=0x27b0#64 := rfl
  have p4 : d.pc=0x27b4#64 := rfl
  exact ((((b2794_steps s p (by trivial)).trans (b279c_steps a p1 access)).trans
    (b27a0_steps b p2 (by trivial))).trans (b27b0_steps c p3 access)).trans (b27b4_steps d p4 (by trivial))
theorem effect (s : MachineState) :
    (write s).getReg shape.pos=s.getReg shape.take+s.getReg shape.pos ∧
    (write s).getReg shape.bits=shape.newBits s ∧ (write s).getReg shape.value=shape.newValue s ∧
    (∀q,(write s).getMem q=(shape.stored s).getMem q) ∧
    (write s).pc=(if shape.newBits s == 0#64 then shape.exit else shape.entry+48) := by
  exact ⟨rfl,rfl,rfl,fun _=>rfl,rfl⟩
theorem select_run (s : MachineState) (p : s.pc=shape.entry+48) : Steps signImage s 3 3 (select s) :=
  b27c4_steps s p (by trivial)
theorem select_effect (s : MachineState) :
    let off:=s.getReg shape.pos &&& 7
    let avail:=s.getReg shape.eight-off
    (select s).getReg shape.offset=off ∧ (select s).getReg shape.take=avail ∧
    (select s).pc=(if avail.ult (s.getReg shape.bits) then shape.entry else shape.entry+60) ∧
    (∀q,(select s).getMem q=s.getMem q) := ⟨rfl,rfl,rfl,fun _=>rfl⟩
theorem shorten_run (s : MachineState) (p : s.pc=shape.entry+60) : Steps signImage s 2 2 (shorten s) :=
  b27d0_steps s p (by trivial)
theorem shorten_effect (s : MachineState) : (shorten s).getReg shape.take=s.getReg shape.bits ∧
    (shorten s).pc=shape.entry ∧ (∀q,(shorten s).getMem q=s.getMem q) := ⟨rfl,rfl,fun _=>rfl⟩
theorem regs (s : MachineState) : RegsPreserved shape.changes s (write s) := by
  intro r h;cases r <;> first | rfl | exact False.elim (h (by decide))
theorem select_regs (s : MachineState) : RegsPreserved [shape.take,shape.offset] s (select s) := by
  intro r h;cases r <;> first | rfl | exact False.elim (h (by decide))
theorem shorten_regs (s : MachineState) : RegsPreserved [shape.take] s (shorten s) := by
  intro r h;cases r <;> first | rfl | exact False.elim (h (by decide))
#print axioms effect
#print axioms select_run
end ShrincsGolfCandidate.Caps2833.WirePut.P1
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePut.P2
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open WirePackProof.Block
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8192
def shape : Config := ⟨0x28b0#64,0x28f4#64,.x31,.x18,.x30,.x17,.x16,.x19,.x20,false,[.x8,.x21,.x22]⟩
def write (s : MachineState) := b28d0 (b28cc (b28bc (b28b8 (b28b0 s))))
def select (s : MachineState) := b28e0 s
def shorten (s : MachineState) := b28ec s
theorem run (s : MachineState) (p : s.pc = shape.entry)
    (access : accessValid (shape.address s) 1=true) : Steps signImage s 12 12 (write s) := by
  let a := b28b0 s
  let b := b28b8 a
  let c := b28bc b
  let d := b28cc c
  have p1 : a.pc=0x28b8#64 := rfl
  have p2 : b.pc=0x28bc#64 := rfl
  have p3 : c.pc=0x28cc#64 := rfl
  have p4 : d.pc=0x28d0#64 := rfl
  exact ((((b28b0_steps s p (by trivial)).trans (b28b8_steps a p1 access)).trans
    (b28bc_steps b p2 (by trivial))).trans (b28cc_steps c p3 access)).trans (b28d0_steps d p4 (by trivial))
theorem effect (s : MachineState) :
    (write s).getReg shape.pos=s.getReg shape.take+s.getReg shape.pos ∧
    (write s).getReg shape.bits=shape.newBits s ∧ (write s).getReg shape.value=shape.newValue s ∧
    (∀q,(write s).getMem q=(shape.stored s).getMem q) ∧
    (write s).pc=(if shape.newBits s == 0#64 then shape.exit else shape.entry+48) := by
  exact ⟨rfl,rfl,rfl,fun _=>rfl,rfl⟩
theorem select_run (s : MachineState) (p : s.pc=shape.entry+48) : Steps signImage s 3 3 (select s) :=
  b28e0_steps s p (by trivial)
theorem select_effect (s : MachineState) :
    let off:=s.getReg shape.pos &&& 7
    let avail:=s.getReg shape.eight-off
    (select s).getReg shape.offset=off ∧ (select s).getReg shape.take=avail ∧
    (select s).pc=(if avail.ult (s.getReg shape.bits) then shape.entry else shape.entry+60) ∧
    (∀q,(select s).getMem q=s.getMem q) := ⟨rfl,rfl,rfl,fun _=>rfl⟩
theorem shorten_run (s : MachineState) (p : s.pc=shape.entry+60) : Steps signImage s 2 2 (shorten s) :=
  b28ec_steps s p (by trivial)
theorem shorten_effect (s : MachineState) : (shorten s).getReg shape.take=s.getReg shape.bits ∧
    (shorten s).pc=shape.entry ∧ (∀q,(shorten s).getMem q=s.getMem q) := ⟨rfl,rfl,fun _=>rfl⟩
theorem regs (s : MachineState) : RegsPreserved shape.changes s (write s) := by
  intro r h;cases r <;> first | rfl | exact False.elim (h (by decide))
theorem select_regs (s : MachineState) : RegsPreserved [shape.take,shape.offset] s (select s) := by
  intro r h;cases r <;> first | rfl | exact False.elim (h (by decide))
theorem shorten_regs (s : MachineState) : RegsPreserved [shape.take] s (shorten s) := by
  intro r h;cases r <;> first | rfl | exact False.elim (h (by decide))
#print axioms effect
#print axioms select_run
end ShrincsGolfCandidate.Caps2833.WirePut.P2
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePut.P3
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open WirePackProof.Block
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8192
def shape : Config := ⟨0x2904#64,0x2830#64,.x29,.x30,.x5,.x17,.x16,.x31,.x18,false,[.x8,.x19,.x20]⟩
def write (s : MachineState) := b2924 (b2920 (b2910 (b290c (b2904 s))))
def select (s : MachineState) := b2934 s
def shorten (s : MachineState) := b2940 s
theorem run (s : MachineState) (p : s.pc = shape.entry)
    (access : accessValid (shape.address s) 1=true) : Steps signImage s 12 12 (write s) := by
  let a := b2904 s
  let b := b290c a
  let c := b2910 b
  let d := b2920 c
  have p1 : a.pc=0x290c#64 := rfl
  have p2 : b.pc=0x2910#64 := rfl
  have p3 : c.pc=0x2920#64 := rfl
  have p4 : d.pc=0x2924#64 := rfl
  exact ((((b2904_steps s p (by trivial)).trans (b290c_steps a p1 access)).trans
    (b2910_steps b p2 (by trivial))).trans (b2920_steps c p3 access)).trans (b2924_steps d p4 (by trivial))
theorem effect (s : MachineState) :
    (write s).getReg shape.pos=s.getReg shape.take+s.getReg shape.pos ∧
    (write s).getReg shape.bits=shape.newBits s ∧ (write s).getReg shape.value=shape.newValue s ∧
    (∀q,(write s).getMem q=(shape.stored s).getMem q) ∧
    (write s).pc=(if shape.newBits s == 0#64 then shape.exit else shape.entry+48) := by
  exact ⟨rfl,rfl,rfl,fun _=>rfl,rfl⟩
theorem select_run (s : MachineState) (p : s.pc=shape.entry+48) : Steps signImage s 3 3 (select s) :=
  b2934_steps s p (by trivial)
theorem select_effect (s : MachineState) :
    let off:=s.getReg shape.pos &&& 7
    let avail:=s.getReg shape.eight-off
    (select s).getReg shape.offset=off ∧ (select s).getReg shape.take=avail ∧
    (select s).pc=(if avail.ult (s.getReg shape.bits) then shape.entry else shape.entry+60) ∧
    (∀q,(select s).getMem q=s.getMem q) := ⟨rfl,rfl,rfl,fun _=>rfl⟩
theorem shorten_run (s : MachineState) (p : s.pc=shape.entry+60) : Steps signImage s 2 2 (shorten s) :=
  b2940_steps s p (by trivial)
theorem shorten_effect (s : MachineState) : (shorten s).getReg shape.take=s.getReg shape.bits ∧
    (shorten s).pc=shape.entry ∧ (∀q,(shorten s).getMem q=s.getMem q) := ⟨rfl,rfl,fun _=>rfl⟩
theorem regs (s : MachineState) : RegsPreserved shape.changes s (write s) := by
  intro r h;cases r <;> first | rfl | exact False.elim (h (by decide))
theorem select_regs (s : MachineState) : RegsPreserved [shape.take,shape.offset] s (select s) := by
  intro r h;cases r <;> first | rfl | exact False.elim (h (by decide))
theorem shorten_regs (s : MachineState) : RegsPreserved [shape.take] s (shorten s) := by
  intro r h;cases r <;> first | rfl | exact False.elim (h (by decide))
#print axioms effect
#print axioms select_run
end ShrincsGolfCandidate.Caps2833.WirePut.P3
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePut.P4
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open WirePackProof.Block
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8192
def shape : Config := ⟨0x2968#64,0x29ac#64,.x14,.x13,.x12,.x16,.x15,.x17,.x6,false,[.x7,.x28,.x29]⟩
def write (s : MachineState) := b2988 (b2984 (b2974 (b2970 (b2968 s))))
def select (s : MachineState) := b2998 s
def shorten (s : MachineState) := b29a4 s
theorem run (s : MachineState) (p : s.pc = shape.entry)
    (access : accessValid (shape.address s) 1=true) : Steps signImage s 12 12 (write s) := by
  let a := b2968 s
  let b := b2970 a
  let c := b2974 b
  let d := b2984 c
  have p1 : a.pc=0x2970#64 := rfl
  have p2 : b.pc=0x2974#64 := rfl
  have p3 : c.pc=0x2984#64 := rfl
  have p4 : d.pc=0x2988#64 := rfl
  exact ((((b2968_steps s p (by trivial)).trans (b2970_steps a p1 access)).trans
    (b2974_steps b p2 (by trivial))).trans (b2984_steps c p3 access)).trans (b2988_steps d p4 (by trivial))
theorem effect (s : MachineState) :
    (write s).getReg shape.pos=s.getReg shape.take+s.getReg shape.pos ∧
    (write s).getReg shape.bits=shape.newBits s ∧ (write s).getReg shape.value=shape.newValue s ∧
    (∀q,(write s).getMem q=(shape.stored s).getMem q) ∧
    (write s).pc=(if shape.newBits s == 0#64 then shape.exit else shape.entry+48) := by
  exact ⟨rfl,rfl,rfl,fun _=>rfl,rfl⟩
theorem select_run (s : MachineState) (p : s.pc=shape.entry+48) : Steps signImage s 3 3 (select s) :=
  b2998_steps s p (by trivial)
theorem select_effect (s : MachineState) :
    let off:=s.getReg shape.pos &&& 7
    let avail:=s.getReg shape.eight-off
    (select s).getReg shape.offset=off ∧ (select s).getReg shape.take=avail ∧
    (select s).pc=(if avail.ult (s.getReg shape.bits) then shape.entry else shape.entry+60) ∧
    (∀q,(select s).getMem q=s.getMem q) := ⟨rfl,rfl,rfl,fun _=>rfl⟩
theorem shorten_run (s : MachineState) (p : s.pc=shape.entry+60) : Steps signImage s 2 2 (shorten s) :=
  b29a4_steps s p (by trivial)
theorem shorten_effect (s : MachineState) : (shorten s).getReg shape.take=s.getReg shape.bits ∧
    (shorten s).pc=shape.entry ∧ (∀q,(shorten s).getMem q=s.getMem q) := ⟨rfl,rfl,fun _=>rfl⟩
theorem regs (s : MachineState) : RegsPreserved shape.changes s (write s) := by
  intro r h;cases r <;> first | rfl | exact False.elim (h (by decide))
theorem select_regs (s : MachineState) : RegsPreserved [shape.take,shape.offset] s (select s) := by
  intro r h;cases r <;> first | rfl | exact False.elim (h (by decide))
theorem shorten_regs (s : MachineState) : RegsPreserved [shape.take] s (shorten s) := by
  intro r h;cases r <;> first | rfl | exact False.elim (h (by decide))
#print axioms effect
#print axioms select_run
end ShrincsGolfCandidate.Caps2833.WirePut.P4
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePut.P5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open WirePackProof.Block
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8192
def shape : Config := ⟨0x29c8#64,0x2a0c#64,.x14,.x13,.x12,.x16,.x15,.x17,.x6,false,[.x7,.x28,.x29]⟩
def write (s : MachineState) := b29e8 (b29e4 (b29d4 (b29d0 (b29c8 s))))
def select (s : MachineState) := b29f8 s
def shorten (s : MachineState) := b2a04 s
theorem run (s : MachineState) (p : s.pc = shape.entry)
    (access : accessValid (shape.address s) 1=true) : Steps signImage s 12 12 (write s) := by
  let a := b29c8 s
  let b := b29d0 a
  let c := b29d4 b
  let d := b29e4 c
  have p1 : a.pc=0x29d0#64 := rfl
  have p2 : b.pc=0x29d4#64 := rfl
  have p3 : c.pc=0x29e4#64 := rfl
  have p4 : d.pc=0x29e8#64 := rfl
  exact ((((b29c8_steps s p (by trivial)).trans (b29d0_steps a p1 access)).trans
    (b29d4_steps b p2 (by trivial))).trans (b29e4_steps c p3 access)).trans (b29e8_steps d p4 (by trivial))
theorem effect (s : MachineState) :
    (write s).getReg shape.pos=s.getReg shape.take+s.getReg shape.pos ∧
    (write s).getReg shape.bits=shape.newBits s ∧ (write s).getReg shape.value=shape.newValue s ∧
    (∀q,(write s).getMem q=(shape.stored s).getMem q) ∧
    (write s).pc=(if shape.newBits s == 0#64 then shape.exit else shape.entry+48) := by
  exact ⟨rfl,rfl,rfl,fun _=>rfl,rfl⟩
theorem select_run (s : MachineState) (p : s.pc=shape.entry+48) : Steps signImage s 3 3 (select s) :=
  b29f8_steps s p (by trivial)
theorem select_effect (s : MachineState) :
    let off:=s.getReg shape.pos &&& 7
    let avail:=s.getReg shape.eight-off
    (select s).getReg shape.offset=off ∧ (select s).getReg shape.take=avail ∧
    (select s).pc=(if avail.ult (s.getReg shape.bits) then shape.entry else shape.entry+60) ∧
    (∀q,(select s).getMem q=s.getMem q) := ⟨rfl,rfl,rfl,fun _=>rfl⟩
theorem shorten_run (s : MachineState) (p : s.pc=shape.entry+60) : Steps signImage s 2 2 (shorten s) :=
  b2a04_steps s p (by trivial)
theorem shorten_effect (s : MachineState) : (shorten s).getReg shape.take=s.getReg shape.bits ∧
    (shorten s).pc=shape.entry ∧ (∀q,(shorten s).getMem q=s.getMem q) := ⟨rfl,rfl,fun _=>rfl⟩
theorem regs (s : MachineState) : RegsPreserved shape.changes s (write s) := by
  intro r h;cases r <;> first | rfl | exact False.elim (h (by decide))
theorem select_regs (s : MachineState) : RegsPreserved [shape.take,shape.offset] s (select s) := by
  intro r h;cases r <;> first | rfl | exact False.elim (h (by decide))
theorem shorten_regs (s : MachineState) : RegsPreserved [shape.take] s (shorten s) := by
  intro r h;cases r <;> first | rfl | exact False.elim (h (by decide))
#print axioms effect
#print axioms select_run
end ShrincsGolfCandidate.Caps2833.WirePut.P5
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePut.P6
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open WirePackProof.Block
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8192
def shape : Config := ⟨0x2f30#64,0x2f00#64,.x27,.x25,.x26,.x19,.x18,.x1,.x29,true,[.x8,.x9,.x30]⟩
def write (s : MachineState) := b2f50 (b2f4c (b2f3c (b2f38 (b2f30 s))))
def select (s : MachineState) := b2f60 s
def shorten (s : MachineState) := b2f6c s
theorem run (s : MachineState) (p : s.pc = shape.entry)
    (access : accessValid (shape.address s) 1=true) : Steps signImage s 12 12 (write s) := by
  let a := b2f30 s
  let b := b2f38 a
  let c := b2f3c b
  let d := b2f4c c
  have p1 : a.pc=0x2f38#64 := rfl
  have p2 : b.pc=0x2f3c#64 := rfl
  have p3 : c.pc=0x2f4c#64 := rfl
  have p4 : d.pc=0x2f50#64 := rfl
  exact ((((b2f30_steps s p (by trivial)).trans (b2f38_steps a p1 access)).trans
    (b2f3c_steps b p2 (by trivial))).trans (b2f4c_steps c p3 access)).trans (b2f50_steps d p4 (by trivial))
theorem effect (s : MachineState) :
    (write s).getReg shape.pos=s.getReg shape.take+s.getReg shape.pos ∧
    (write s).getReg shape.bits=shape.newBits s ∧ (write s).getReg shape.value=shape.newValue s ∧
    (∀q,(write s).getMem q=(shape.stored s).getMem q) ∧
    (write s).pc=(if shape.newBits s == 0#64 then shape.exit else shape.entry+48) := by
  exact ⟨rfl,rfl,rfl,fun _=>rfl,rfl⟩
theorem select_run (s : MachineState) (p : s.pc=shape.entry+48) : Steps signImage s 3 3 (select s) :=
  b2f60_steps s p (by trivial)
theorem select_effect (s : MachineState) :
    let off:=s.getReg shape.pos &&& 7
    let avail:=s.getReg shape.eight-off
    (select s).getReg shape.offset=off ∧ (select s).getReg shape.take=avail ∧
    (select s).pc=(if avail.ult (s.getReg shape.bits) then shape.entry else shape.entry+60) ∧
    (∀q,(select s).getMem q=s.getMem q) := ⟨rfl,rfl,rfl,fun _=>rfl⟩
theorem shorten_run (s : MachineState) (p : s.pc=shape.entry+60) : Steps signImage s 2 2 (shorten s) :=
  b2f6c_steps s p (by trivial)
theorem shorten_effect (s : MachineState) : (shorten s).getReg shape.take=s.getReg shape.bits ∧
    (shorten s).pc=shape.entry ∧ (∀q,(shorten s).getMem q=s.getMem q) := ⟨rfl,rfl,fun _=>rfl⟩
theorem regs (s : MachineState) : RegsPreserved shape.changes s (write s) := by
  intro r h;cases r <;> first | rfl | exact False.elim (h (by decide))
theorem select_regs (s : MachineState) : RegsPreserved [shape.take,shape.offset] s (select s) := by
  intro r h;cases r <;> first | rfl | exact False.elim (h (by decide))
theorem shorten_regs (s : MachineState) : RegsPreserved [shape.take] s (shorten s) := by
  intro r h;cases r <;> first | rfl | exact False.elim (h (by decide))
#print axioms effect
#print axioms select_run
end ShrincsGolfCandidate.Caps2833.WirePut.P6
end

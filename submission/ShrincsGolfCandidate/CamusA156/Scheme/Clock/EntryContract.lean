-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.LocalFlow
import ShrincsGolfCandidate.CamusA156.Scheme.Security.ControlSuccs
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.DirectMeter
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.EntryScan
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 27000
section
namespace A156.EntryReads
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter A156.Yukon
open A156.Clock A156.Clock.Ratio A156.Clock.Local A156.Clock.Local.Data
open ShrincsGolfCandidate.M167_2832.Machine.Rv
namespace LayerEcA2
inductive Tag
 | out
 | e1Add | e1Post
 | b1Lui | b1Addw | b1Add | b1Live
 | e2Lui | e2Addw | e2Add | e2Post
 | t0Li | t0Sll | t0Add | t0Live
 | e3Lui | e3Addw | e3Add | e3Post
 | e5Li | e5Sll | e5Add | e5Post
 deriving DecidableEq,Repr
def mark (p : Word) : Tag :=
 let a:=p.toNat
 bif a < 0x27b0 || 0x313c < a then .out
 else bif a == 0x27b0 then .e1Add
 else bif a == 0x27b4 || a == 0x27b8 then .e1Post
 else bif a == 0x2b64 then .b1Lui
 else bif a == 0x2b68 then .b1Addw
 else bif a == 0x2b6c then .b1Add
 else bif 0x2b70 ≤ a && a ≤ 0x2b7c then .b1Live
 else bif a == 0x2c54 then .e2Lui
 else bif a == 0x2c58 then .e2Addw
 else bif a == 0x2c5c then .e2Add
 else bif a == 0x2c60 || a == 0x2c64 then .e2Post
 else bif a == 0x2cbc then .t0Li
 else bif a == 0x2cc0 then .t0Sll
 else bif a == 0x2cc4 then .t0Add
 else bif a == 0x2cc8 then .t0Live
 else bif a == 0x2dd0 || a == 0x2f44 then .e3Lui
 else bif a == 0x2dd4 || a == 0x2f48 then .e3Addw
 else bif a == 0x2dd8 || a == 0x2f4c then .e3Add
 else bif a == 0x2ddc || a == 0x2de0 || a == 0x2f50 || a == 0x2f54 then .e3Post
 else bif a == 0x305c || a == 0x312c then .e5Li
 else bif a == 0x3060 || a == 0x3130 then .e5Sll
 else bif a == 0x3064 || a == 0x3134 then .e5Add
 else bif a == 0x3068 || a == 0x306c || a == 0x3138 || a == 0x313c then .e5Post
 else .out
def rule : Tag→ Rule Tag
 | .out => .pass [] [.out,.e1Add,.b1Lui,.e2Lui,.t0Li,.e3Lui,.e5Li]
 | .e1Add => .alu .x12 .add (.reg .x2) (.imm (signExtend12 (BitVec.ofNat 12 0x1a0))) .e1Post
 | .e1Post => .pass [.x12] [.e1Post,.out]
 | .b1Lui => .alu .x11 .add (.imm (luiVal (BitVec.ofNat 20 1))) (.imm 0) .b1Addw
 | .b1Addw => .alu .x11 (.w .add) (.reg .x11) (.imm (signExtend12 (BitVec.ofNat 12 0x310))) .b1Add
 | .b1Add => .alu .x11 .add (.reg .x2) (.reg .x11) .b1Live
 | .b1Live => .pass [.x11] [.b1Live,.out]
 | .e2Lui => .alu .x12 .add (.imm (luiVal (BitVec.ofNat 20 1))) (.imm 0) .e2Addw
 | .e2Addw => .alu .x12 (.w .add) (.reg .x12) (.imm (signExtend12 (BitVec.ofNat 12 0x328))) .e2Add
 | .e2Add => .alu .x12 .add (.reg .x2) (.reg .x12) .e2Post
 | .e2Post => .pass [.x12] [.e2Post,.out]
 | .t0Li => .alu .x5 .add (.reg .x0) (.imm (signExtend12 (BitVec.ofNat 12 0x11))) .t0Sll
 | .t0Sll => .alu .x5 .sll (.reg .x5) (.imm 8) .t0Add
 | .t0Add => .alu .x5 .add (.reg .x2) (.reg .x5) .t0Live
 | .t0Live => .pass [.x5] [.out]
 | .e3Lui => .alu .x12 .add (.imm (luiVal (BitVec.ofNat 20 1))) (.imm 0) .e3Addw
 | .e3Addw => .alu .x12 (.w .add) (.reg .x12) (.imm (signExtend12 (BitVec.ofNat 12 0x3a8))) .e3Add
 | .e3Add => .alu .x12 .add (.reg .x2) (.reg .x12) .e3Post
 | .e3Post => .pass [.x12] [.e3Post,.out]
 | .e5Li => .alu .x12 .add (.reg .x0) (.imm (signExtend12 (BitVec.ofNat 12 0x11))) .e5Sll
 | .e5Sll => .alu .x12 .sll (.reg .x12) (.imm 8) .e5Add
 | .e5Add => .alu .x12 .add (.reg .x2) (.reg .x12) .e5Post
 | .e5Post => .pass [.x12] [.e5Post,.out]
def plan : Plan Tag:=⟨mark,rule⟩
theorem checked : Scale.scan plan 4096 verifyImage.code=true:=by decide +kernel
private theorem mark_in_range {p : Word} (h : mark p ≠ .out) :
    0x27b0 ≤ p.toNat∧p.toNat ≤ 0x313c:=by
  unfold mark at h; dsimp only at h
  cases hb : decide (p.toNat < 0x27b0) || decide (0x313c < p.toNat) <;> rw [hb] at h
  · simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not] at hb; omega
  · exact absurd rfl h
def inv : Tag→ MachineState→ Nat→ Prop
 | .out,_,_=>True
 | .e1Add,_,_=>True
 | .e1Post,s,_=>s.getReg .x12=word 0xfbc3f0
 | .b1Lui,_,_=>True
 | .b1Addw,s,_=>s.getReg .x11=word 0x1000
 | .b1Add,s,_=>s.getReg .x11=word 0x1310
 | .b1Live,s,_=>s.getReg .x11=word 0xfbd560
 | .e2Lui,_,_=>True
 | .e2Addw,s,_=>s.getReg .x12=word 0x1000
 | .e2Add,s,_=>s.getReg .x12=word 0x1328
 | .e2Post,s,_=>s.getReg .x12=word 0xfbd578
 | .t0Li,_,_=>True
 | .t0Sll,s,_=>s.getReg .x5=word 0x11
 | .t0Add,s,_=>s.getReg .x5=word 0x1100
 | .t0Live,s,_=>s.getReg .x5=word 0xfbd350
 | .e3Lui,_,_=>True
 | .e3Addw,s,_=>s.getReg .x12=word 0x1000
 | .e3Add,s,_=>s.getReg .x12=word 0x13a8
 | .e3Post,s,_=>s.getReg .x12=word 0xfbd5f8
 | .e5Li,_,_=>True
 | .e5Sll,s,_=>s.getReg .x12=word 0x11
 | .e5Add,s,_=>s.getReg .x12=word 0x1100
 | .e5Post,s,_=>s.getReg .x12=word 0xfbd350
theorem holds (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2740)
   (h : Hash) {s : MachineState} {layer : Nat}
   (hr : Reach h verifyImage (Data.start key sign m pk sig) s layer) :
   inv (mark s.pc) s layer:=by
 have pc0 : (Data.start key sign m pk sig).pc=4096 :=
   entry_pc (submitted (impl key sign verifyImage)) (m,pk,sig)
 refine reach_plan_inv plan checked inv rfl pc0 (by rw [pc0]; trivial) ?_ hr
 intro u t _ hru hu act
 dsimp only [plan] at hu act ⊢
 cases hq : mark u.pc <;>
   simp only [rule,hq,Rule.holds,List.mem_cons,List.not_mem_nil,or_false] at act hu
 case out =>
   rcases act.1 with hm | hm | hm | hm | hm | hm | hm <;> (rw [hm]; trivial)
 case e1Add =>
   rw [act.1]; dsimp only [inv]
   have hsp:=sp_main key sign m pk sig h hru (by have:=mark_in_range (by rw [hq]; decide); omega)
   rw [act.2 .x12,if_pos rfl,Src.eval,Src.eval,hsp]; decide
 case e1Post =>
   rcases act.1 with hm | hm
   · rw [hm]; exact (act.2 .x12 rfl).trans hu
   · rw [hm]; trivial
 case b1Lui =>
   rw [act.1]; dsimp only [inv]
   rw [act.2 .x11,if_pos rfl,Src.eval,Src.eval]; decide
 case b1Addw =>
   rw [act.1]; dsimp only [inv]
   rw [act.2 .x11,if_pos rfl,Src.eval,Src.eval,hu]; decide
 case b1Add =>
   rw [act.1]; dsimp only [inv]
   have hsp:=sp_main key sign m pk sig h hru (by have:=mark_in_range (by rw [hq]; decide); omega)
   rw [act.2 .x11,if_pos rfl,Src.eval,Src.eval,hsp,hu]; decide
 case b1Live =>
   rcases act.1 with hm | hm
   · rw [hm]; exact (act.2 .x11 rfl).trans hu
   · rw [hm]; trivial
 case e2Lui =>
   rw [act.1]; dsimp only [inv]
   rw [act.2 .x12,if_pos rfl,Src.eval,Src.eval]; decide
 case e2Addw =>
   rw [act.1]; dsimp only [inv]
   rw [act.2 .x12,if_pos rfl,Src.eval,Src.eval,hu]; decide
 case e2Add =>
   rw [act.1]; dsimp only [inv]
   have hsp:=sp_main key sign m pk sig h hru (by have:=mark_in_range (by rw [hq]; decide); omega)
   rw [act.2 .x12,if_pos rfl,Src.eval,Src.eval,hsp,hu]; decide
 case e2Post =>
   rcases act.1 with hm | hm
   · rw [hm]; exact (act.2 .x12 rfl).trans hu
   · rw [hm]; trivial
 case t0Li =>
   rw [act.1]; dsimp only [inv]
   rw [act.2 .x5,if_pos rfl,Src.eval,Src.eval,show u.getReg .x0=0 from rfl]; decide
 case t0Sll =>
   rw [act.1]; dsimp only [inv]
   rw [act.2 .x5,if_pos rfl,Src.eval,Src.eval,hu]; decide
 case t0Add =>
   rw [act.1]; dsimp only [inv]
   have hsp:=sp_main key sign m pk sig h hru (by have:=mark_in_range (by rw [hq]; decide); omega)
   rw [act.2 .x5,if_pos rfl,Src.eval,Src.eval,hsp,hu]; decide
 case t0Live =>
   rw [act.1]; trivial
 case e3Lui =>
   rw [act.1]; dsimp only [inv]
   rw [act.2 .x12,if_pos rfl,Src.eval,Src.eval]; decide
 case e3Addw =>
   rw [act.1]; dsimp only [inv]
   rw [act.2 .x12,if_pos rfl,Src.eval,Src.eval,hu]; decide
 case e3Add =>
   rw [act.1]; dsimp only [inv]
   have hsp:=sp_main key sign m pk sig h hru (by have:=mark_in_range (by rw [hq]; decide); omega)
   rw [act.2 .x12,if_pos rfl,Src.eval,Src.eval,hsp,hu]; decide
 case e3Post =>
   rcases act.1 with hm | hm
   · rw [hm]; exact (act.2 .x12 rfl).trans hu
   · rw [hm]; trivial
 case e5Li =>
   rw [act.1]; dsimp only [inv]
   rw [act.2 .x12,if_pos rfl,Src.eval,Src.eval,show u.getReg .x0=0 from rfl]; decide
 case e5Sll =>
   rw [act.1]; dsimp only [inv]
   rw [act.2 .x12,if_pos rfl,Src.eval,Src.eval,hu]; decide
 case e5Add =>
   rw [act.1]; dsimp only [inv]
   have hsp:=sp_main key sign m pk sig h hru (by have:=mark_in_range (by rw [hq]; decide); omega)
   rw [act.2 .x12,if_pos rfl,Src.eval,Src.eval,hsp,hu]; decide
 case e5Post =>
   rcases act.1 with hm | hm
   · rw [hm]; exact (act.2 .x12 rfl).trans hu
   · rw [hm]; trivial
end LayerEcA2
theorem layer_ecall_a2 (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey)
   (sig : Bytes 2740) (h : Hash) {s : MachineState} {layer : Nat}
   (hr : Reach h verifyImage (Data.start key sign m pk sig) s layer)
   (hpc : s.pc.toNat=0x27b8∨s.pc.toNat=0x2c64∨s.pc.toNat=0x2de0 ∨
          s.pc.toNat=0x2f54∨s.pc.toNat=0x306c∨s.pc.toNat=0x313c) :
   0xfbc3f0 ≤ (s.getReg .x12).toNat∧(s.getReg .x12).toNat + 32 ≤ 0xfbd680:=by
 have hi:=LayerEcA2.holds key sign m pk sig h hr
 rcases hpc with h1 | h1 | h1 | h1 | h1 | h1
 · have hm : LayerEcA2.mark s.pc = .e1Post := by unfold LayerEcA2.mark; dsimp only; rw [h1]; decide
   rw [hm] at hi; rw [hi]; decide
 · have hm : LayerEcA2.mark s.pc = .e2Post := by unfold LayerEcA2.mark; dsimp only; rw [h1]; decide
   rw [hm] at hi; rw [hi]; decide
 · have hm : LayerEcA2.mark s.pc = .e3Post := by unfold LayerEcA2.mark; dsimp only; rw [h1]; decide
   rw [hm] at hi; rw [hi]; decide
 · have hm : LayerEcA2.mark s.pc = .e3Post := by unfold LayerEcA2.mark; dsimp only; rw [h1]; decide
   rw [hm] at hi; rw [hi]; decide
 · have hm : LayerEcA2.mark s.pc = .e5Post := by unfold LayerEcA2.mark; dsimp only; rw [h1]; decide
   rw [hm] at hi; rw [hi]; decide
 · have hm : LayerEcA2.mark s.pc = .e5Post := by unfold LayerEcA2.mark; dsimp only; rw [h1]; decide
   rw [hm] at hi; rw [hi]; decide
theorem layer_a1_2b70 (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey)
   (sig : Bytes 2740) (h : Hash) {s : MachineState} {layer : Nat}
   (hr : Reach h verifyImage (Data.start key sign m pk sig) s layer)
   (hpc : 0x2b70 ≤ s.pc.toNat∧s.pc.toNat ≤ 0x2b7c) :
   s.getReg .x11=word 0xfbd560:=by
 have hi:=LayerEcA2.holds key sign m pk sig h hr
 have hm : LayerEcA2.mark s.pc = .b1Live:=by
   unfold LayerEcA2.mark; dsimp only
   have : s.pc.toNat=0x2b70∨s.pc.toNat=0x2b71∨s.pc.toNat=0x2b72∨s.pc.toNat=0x2b73 ∨
          s.pc.toNat=0x2b74∨s.pc.toNat=0x2b75∨s.pc.toNat=0x2b76∨s.pc.toNat=0x2b77 ∨
          s.pc.toNat=0x2b78∨s.pc.toNat=0x2b79∨s.pc.toNat=0x2b7a∨s.pc.toNat=0x2b7b ∨
          s.pc.toNat=0x2b7c:=by omega
   rcases this with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
     (rw [h1]; decide)
 rw [hm] at hi; exact hi
theorem layer_t0_2cc8 (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey)
  (sig : Bytes 2740) (h : Hash) {s : MachineState} {layer : Nat}
  (hr : Reach h verifyImage (Data.start key sign m pk sig) s layer)
  (hpc : s.pc=word 0x2cc8) :
  s.getReg .x5=word 0xfbd350:=by
 have hi:=LayerEcA2.holds key sign m pk sig h hr
 rw [hpc] at hi; exact hi
end A156.EntryReads
end
section
namespace A156.EntryReads
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter A156.Yukon
open A156.Clock A156.Clock.Ratio A156.Clock.Local A156.Clock.Local.Data
open ShrincsGolfCandidate.M167_2832.Machine.Rv
namespace DecodeSafe
inductive Tag
 | out
 | cA0 | cA1 | cCall
 | pro0 | pro | dT2 | dA3 | dA5 | dA4 | dA2 | dA6 | dA7
 | l1Body | l1A2 | l1A7 | l1Br
 | l2Mid0 | l2A2 | l2Mid1 | l2A6 | l2A7h | l2A7l | l2Mid2 | l2S0 | l2Mid3 | l2S2
 | l2Pre | l2S4a | l2S4b | l2S4c | l2In | l2InDec | l2InSub | l2InBr
 | l2Post1 | l2S7a | l2Post2 | l2S7b | l2Sb | l2IncA2 | l2DecA7 | l2Br
 | midA3
 | l3T3 | l3T4 | l3T2 | l3Body | l3Inc | l3Mid | l3Br
 | l4Pre | l4A1 | l4A2 | l4Mid | l4T4 | l4Jmp | l4Body | l4IncA2 | l4IncA1 | l4IncT3 | l4Br | l4Tail
 | l5A0 | l5A1 | l5A2 | l5Body | l5IncA0 | l5IncA2 | l5Br
 | epi1 | epi2
 deriving DecidableEq,Repr
private def markCall (a : Nat) : Tag :=
 bif a == 0x1054 then .cA0
 else bif a == 0x1058 then .cA1
 else bif (a == 0x105c || a == 0x1060) then .cCall
 else .out
private def markPart1 (a : Nat) : Tag :=
 bif a ≤ 0x3524 then .pro
 else bif a == 0x3528 then .dT2
 else bif a == 0x352c then .dA3
 else bif a == 0x3530 then .dA5
 else bif a == 0x3534 then .dA4
 else bif a == 0x3538 then .dA2
 else bif a == 0x353c then .dA6
 else bif a == 0x3540 then .dA7
 else bif a ≤ 0x3558 then .l1Body
 else bif a == 0x355c then .l1A2
 else bif a == 0x3560 then .l1A7
 else bif a == 0x3564 then .l1Br
 else bif a == 0x3568 then .l2A2
 else bif a == 0x356c then .l2Mid1
 else bif a ≤ 0x3574 then .l2Mid1
 else bif a == 0x3578 then .l2A6
 else bif a == 0x357c then .l2A7h
 else bif a == 0x3580 then .l2A7l
 else bif a ≤ 0x35b0 then .l2Mid2
 else bif a == 0x35b4 then .l2S0
 else bif a ≤ 0x35c0 then .l2Mid3
 else .l2S2
private def markPart2 (a : Nat) : Tag :=
 bif a == 0x35c8 then .l2Pre
 else bif a == 0x35cc then .l2S4a
 else bif a == 0x35d0 then .l2S4b
 else bif a == 0x35d4 then .l2S4c
 else bif a ≤ 0x35f0 then .l2In
 else bif a == 0x35f4 then .l2InDec
 else bif a == 0x35f8 then .l2InSub
 else bif a == 0x35fc then .l2InBr
 else bif a ≤ 0x3610 then .l2Post1
 else bif a == 0x3614 then .l2S7a
 else bif a ≤ 0x362c then .l2Post2
 else bif a == 0x3630 then .l2S7b
 else bif a ≤ 0x3660 then .l2Sb
 else bif a == 0x3664 then .l2IncA2
 else bif a == 0x3668 then .l2DecA7
 else .l2Br
private def markPart3 (a : Nat) : Tag :=
 bif a ≤ 0x37f4 then .midA3
 else bif a == 0x37f8 then .l3T3
 else bif a == 0x37fc then .l3T4
 else bif a == 0x3800 then .l3T2
 else bif a ≤ 0x3808 then .l3Body
 else bif a == 0x380c then .l3Inc
 else bif a == 0x3810 then .l3Mid
 else bif a == 0x3814 then .l3Br
 else bif a ≤ 0x3858 then .l4Pre
 else bif a == 0x385c then .l4A1
 else bif a == 0x3860 then .l4A2
 else bif a == 0x3864 then .l4Mid
 else bif a == 0x3868 then .l4T4
 else bif a ≤ 0x3870 then .l4Jmp
 else bif a ≤ 0x3894 then .l4Body
 else bif a == 0x3898 then .l4IncA2
 else bif a == 0x389c then .l4IncA1
 else bif a == 0x38a0 then .l4IncT3
 else bif a == 0x38a4 then .l4Br
 else bif a ≤ 0x391c then .l4Tail
 else bif a == 0x3920 then .l5A0
 else bif a == 0x3924 then .l5A1
 else bif a == 0x3928 then .l5A2
 else bif a ≤ 0x394c then .l5Body
 else bif a == 0x3950 then .l5IncA0
 else bif a == 0x3954 then .l5IncA2
 else bif a == 0x3958 then .l5Br
 else .epi1
def mark (p : Word) : Tag :=
 let a:=p.toNat
 bif a < 0x3500 then
  bif a == 0x34fc then .pro0
  else markCall a
 else bif 0x3b08 < a then .out
 else bif 0x3ad8 ≤ a then .epi2
 else bif a ≤ 0x35c4 then markPart1 a
 else bif a ≤ 0x366c then markPart2 a
 else markPart3 a
private def noStore (_ : StoreKind) (_ : Reg) (_ : Word) : Bool:=false
private def allStore (_ : StoreKind) (_ : Reg) (_ : Word) : Bool:=true
private def spDecStore (_ : StoreKind) (rs1 : Reg) (off : Word) : Bool :=
 rs1 == .x2 && off.toNat < 0x1a0
private def a3DecStore (_ : StoreKind) (rs1 : Reg) (off : Word) : Bool :=
 rs1 == .x13 && (0x200 ≤ off.toNat && off.toNat ≤ 0x288)
private def a7ZeroStore (k : StoreKind) (rs1 : Reg) (off : Word) : Bool :=
 k == .w && rs1 == .x17 && off == 0
private def s4ZeroStore (k : StoreKind) (rs1 : Reg) (off : Word) : Bool :=
 k == .w && rs1 == .x20 && off == 0
private def s7SbStore (k : StoreKind) (rs1 : Reg) (off : Word) : Bool :=
 k == .b && rs1 == .x23 && off.toNat ≤ 3
private def t3SbStore (k : StoreKind) (rs1 : Reg) (off : Word) : Bool :=
 k == .b && rs1 == .x28 && off == 0
private def a1InitStore (k : StoreKind) (rs1 : Reg) (off : Word) : Bool :=
 k == .d && rs1 == .x11 && (off == 0 || off == 8)
private def a1LoopStore (k : StoreKind) (rs1 : Reg) (off : Word) : Bool :=
 k == .d && rs1 == .x11 &&
   (off == 0 || off == signExtend12 (BitVec.ofNat 12 (4096 - 8)) ||
    off == signExtend12 (BitVec.ofNat 12 (4096 - 16)))
private def a2ZeroStore (k : StoreKind) (rs1 : Reg) (off : Word) : Bool :=
 k == .d && rs1 == .x12 && off == 0
def rule : Tag→ MRule Tag
 | .out => .pass [] allStore true [.out,.cA0]
 | .cA0 => .alu .x10 .add (.reg .x0) (.imm (signExtend12 (BitVec.ofNat 12 0x50))) .cA1
 | .cA1 => .alu .x11 .add (.reg .x2) (.imm (signExtend12 (BitVec.ofNat 12 0x200))) .cCall
 | .cCall => .pass [.x10,.x11] noStore false [.cCall,.pro0]
 | .pro0 => .pass [.x10,.x11] noStore false [.pro]
 | .pro => .pass [.x10,.x11] spDecStore false [.pro,.dT2]
 | .dT2 => .alu .x7 .add (.reg .x11) (.imm (signExtend12 (BitVec.ofNat 12 0x7ff))) .dA3
 | .dA3 => .alu .x13 .add (.reg .x7) (.imm (signExtend12 (BitVec.ofNat 12 0x471))) .dA5
 | .dA5 => .alu .x15 .add (.reg .x10) (.imm (signExtend12 (BitVec.ofNat 12 0x7ff))) .dA4
 | .dA4 => .pass [.x7,.x10,.x11,.x13,.x15] noStore false [.dA2]
 | .dA2 => .alu .x12 .add (.reg .x15) (.imm (signExtend12 (BitVec.ofNat 12 0x215))) .dA6
 | .dA6 => .alu .x16 .add (.reg .x15) (.imm (signExtend12 (BitVec.ofNat 12 0x2b9))) .dA7
 | .dA7 => .alu .x17 .add (.reg .x2) (.imm (signExtend12 (BitVec.ofNat 12 0xac))) .l1Body
 | .l1Body => .pass [.x7,.x10,.x11,.x12,.x13,.x15,.x16,.x17] a7ZeroStore false [.l1Body,.l1A2]
 | .l1A2 => .alu .x12 .add (.reg .x12) (.imm 4) .l1A7
 | .l1A7 => .alu .x17 .add (.reg .x17) (.imm 4) .l1Br
 | .l1Br => .branch .ne .x12 .x16 .l1Body .l2A2
 | .l2Mid0 => .pass [.x7,.x10,.x11,.x13,.x15] noStore false [.l2A2]
 | .l2A2 => .alu .x12 .add (.reg .x0) (.imm 0) .l2Mid1
 | .l2Mid1 => .pass [.x7,.x10,.x11,.x12,.x13,.x15] spDecStore false [.l2Mid1,.l2A6]
 | .l2A6 => .alu .x16 .add (.reg .x2) (.imm (signExtend12 (BitVec.ofNat 12 0xa8))) .l2A7h
 | .l2A7h => .alu .x17 .add (.imm (luiVal (BitVec.ofNat 20 3))) (.imm 0) .l2A7l
 | .l2A7l => .alu .x17 (.w .add) (.reg .x17) (.imm (signExtend12 (BitVec.ofNat 12 (4096 - 0x666)))) .l2Mid2
 | .l2Mid2 => .pass [.x7,.x10,.x11,.x12,.x13,.x15,.x16,.x17] noStore false [.l2Mid2,.l2S0]
 | .l2S0 => .alu .x8 .add (.reg .x2) (.imm 4) .l2Mid3
 | .l2Mid3 => .pass [.x7,.x8,.x10,.x11,.x12,.x13,.x15,.x16,.x17] noStore false [.l2Mid3,.l2S2]
 | .l2S2 => .alu .x18 .add (.reg .x0) (.imm (signExtend12 (BitVec.ofNat 12 0x2a))) .l2Pre
 | .l2Pre => .pass [.x7,.x8,.x10,.x11,.x12,.x13,.x15,.x16,.x17,.x18] noStore false [.l2S4a]
 | .l2S4a => .alu .x20 .srl (.reg .x17) (.imm 6) .l2S4b
 | .l2S4b => .alu .x20 .and (.reg .x20) (.imm (signExtend12 (BitVec.ofNat 12 (4096 - 4)))) .l2S4c
 | .l2S4c => .alu .x20 .add (.reg .x16) (.reg .x20) .l2In
 | .l2In => .pass [.x7,.x8,.x10,.x11,.x12,.x13,.x15,.x16,.x17,.x18,.x20] s4ZeroStore false [.l2In,.l2InDec]
 | .l2InDec => .alu .x20 .add (.reg .x20) (.imm (signExtend12 (BitVec.ofNat 12 (4096 - 4)))) .l2InSub
 | .l2InSub => .pass [.x7,.x8,.x10,.x11,.x12,.x13,.x15,.x16,.x17,.x18,.x20] noStore false [.l2InBr]
 | .l2InBr => .branch .ne .x20 .x16 .l2In .l2Post1
 | .l2Post1 => .pass [.x7,.x8,.x10,.x11,.x12,.x13,.x15,.x16,.x17,.x18] noStore false [.l2Post1,.l2S7a]
 | .l2S7a => .alu .x23 .sll (.reg .x12) (.imm 2) .l2Post2
 | .l2Post2 => .pass [.x7,.x8,.x10,.x11,.x12,.x13,.x15,.x16,.x17,.x18,.x23] noStore false [.l2Post2,.l2S7b]
 | .l2S7b => .alu .x23 .add (.reg .x8) (.reg .x23) .l2Sb
 | .l2Sb => .pass [.x7,.x8,.x10,.x11,.x12,.x13,.x15,.x16,.x17,.x18,.x23] s7SbStore false [.l2Sb,.l2IncA2]
 | .l2IncA2 => .alu .x12 .add (.reg .x12) (.imm 1) .l2DecA7
 | .l2DecA7 => .alu .x17 .add (.reg .x17) (.imm (signExtend12 (BitVec.ofNat 12 (4096 - 0xee)))) .l2Br
 | .l2Br => .branch .ne .x12 .x18 .l2Pre .midA3
 | .midA3 => .pass [.x7,.x10,.x11,.x13,.x15] a3DecStore false [.midA3,.l3T3,.epi2]
 | .l3T3 => .alu .x28 .add (.reg .x13) (.imm (signExtend12 (BitVec.ofNat 12 0x210))) .l3T4
 | .l3T4 => .pass [.x7,.x10,.x11,.x13,.x15,.x28] noStore false [.l3T2]
 | .l3T2 => .alu .x7 .add (.reg .x7) (.imm (signExtend12 (BitVec.ofNat 12 0x6a5))) .l3Body
 | .l3Body => .pass [.x7,.x10,.x11,.x13,.x15,.x28] t3SbStore false [.l3Body,.l3Inc]
 | .l3Inc => .alu .x28 .add (.reg .x28) (.imm 1) .l3Mid
 | .l3Mid => .pass [.x7,.x10,.x11,.x13,.x15,.x28] noStore false [.l3Br]
 | .l3Br => .branch .ne .x28 .x7 .l3Body .l4Pre
 | .l4Pre => .pass [.x10,.x11,.x13,.x15] a1InitStore false [.l4Pre,.l4A1]
 | .l4A1 => .alu .x11 .add (.reg .x11) (.imm (signExtend12 (BitVec.ofNat 12 0x20))) .l4A2
 | .l4A2 => .alu .x12 .add (.reg .x2) (.imm 4) .l4Mid
 | .l4Mid => .pass [.x10,.x11,.x12,.x13,.x15] noStore false [.l4T4]
 | .l4T4 => .alu .x29 .add (.reg .x2) (.imm (signExtend12 (BitVec.ofNat 12 0x87))) .l4Jmp
 | .l4Jmp => .pass [.x10,.x11,.x12,.x13,.x15,.x29] noStore false [.l4Jmp,.l4Tail]
 | .l4Body => .pass [.x10,.x11,.x12,.x13,.x15,.x29] a1LoopStore false [.l4Body,.l4IncA2]
 | .l4IncA2 => .alu .x12 .add (.reg .x12) (.imm 1) .l4IncA1
 | .l4IncA1 => .alu .x11 .add (.reg .x11) (.imm (signExtend12 (BitVec.ofNat 12 0x18))) .l4IncT3
 | .l4IncT3 => .pass [.x10,.x11,.x12,.x13,.x15,.x29] noStore false [.l4Br]
 | .l4Br => .branch .eq .x12 .x29 .l5A0 .l4Tail
 | .l4Tail => .pass [.x10,.x11,.x12,.x13,.x15,.x29] noStore false [.l4Tail,.l4Body]
 | .l5A0 => .alu .x10 .add (.reg .x10) (.imm (signExtend12 (BitVec.ofNat 12 0x7d0))) .l5A1
 | .l5A1 => .alu .x11 .add (.reg .x15) (.imm (signExtend12 (BitVec.ofNat 12 0x1d9))) .l5A2
 | .l5A2 => .alu .x12 .add (.reg .x13) (.imm 0) .l5Body
 | .l5Body => .pass [.x10,.x11,.x12,.x13] a2ZeroStore false [.l5Body,.l5IncA0]
 | .l5IncA0 => .alu .x10 .add (.reg .x10) (.imm 8) .l5IncA2
 | .l5IncA2 => .alu .x12 .add (.reg .x12) (.imm 8) .l5Br
 | .l5Br => .branch .ne .x10 .x11 .l5Body .epi1
 | .epi1 => .pass [.x13] a3DecStore false [.epi1,.epi2]
 | .epi2 => .pass [] noStore false [.epi2,.out]
def plan : MPlan Tag:=⟨mark,rule⟩
theorem checked : plan.scan 4096 verifyImage.code=true:=by decide +kernel
private theorem cond_ne {α : Type} {b : Bool} {x y z : α}
    (hx : x ≠ z) (hy : y ≠ z) : cond b x y ≠ z:=by
  cases b <;> assumption
private theorem markPart1_ne_cA1 (a : Nat) : markPart1 a ≠ .cA1:=by
 unfold markPart1; repeat (apply cond_ne (by decide))
 decide
private theorem markPart2_ne_cA1 (a : Nat) : markPart2 a ≠ .cA1:=by
 unfold markPart2; repeat (apply cond_ne (by decide))
 decide
private theorem markPart3_ne_cA1 (a : Nat) : markPart3 a ≠ .cA1:=by
 unfold markPart3; repeat (apply cond_ne (by decide))
 decide
private theorem mark_cA1 {p : Word} (h : mark p = .cA1) : p=word 0x1058:=by
  unfold mark at h; dsimp only at h
  cases h1 : decide (p.toNat < 0x3500) <;> rw [h1] at h
  · cases h2 : decide (0x3b08 < p.toNat) <;> rw [h2] at h
    · cases h3 : decide (0x3ad8 ≤ p.toNat) <;> rw [h3] at h
      · cases h4 : decide (p.toNat ≤ 0x35c4) <;> rw [h4] at h
        · cases h5 : decide (p.toNat ≤ 0x366c) <;> rw [h5] at h
          · exact absurd h (markPart3_ne_cA1 _)
          · exact absurd h (markPart2_ne_cA1 _)
        · exact absurd h (markPart1_ne_cA1 _)
      · cases h
    · cases h
  · cases h0 : (p.toNat == 0x34fc) <;> rw [h0] at h
    · unfold markCall at h
      cases ha : (p.toNat == 0x1054) <;> rw [ha] at h
      · cases hb : (p.toNat == 0x1058) <;> rw [hb] at h
        · cases hc : ((p.toNat == 0x105c) || (p.toNat == 0x1060)) <;> rw [hc] at h <;> cases h
        · exact BitVec.eq_of_toNat_eq (beq_iff_eq.mp hb)
      · cases h
    · cases h
private theorem markCall_not_dec (a : Nat) :
  markCall a = .out∨markCall a = .cA0∨markCall a = .cA1∨markCall a = .cCall:=by
 unfold markCall
 cases a == 0x1054 <;> cases a == 0x1058 <;> cases ((a == 0x105c) || (a == 0x1060)) <;> simp
private theorem mark_in_decBody {p : Word}
    (h1 : mark p ≠ .out) (h2 : mark p ≠ .cA0) (h3 : mark p ≠ .cA1)
    (h4 : mark p ≠ .cCall) (h5 : mark p ≠ .pro0) (h6 : mark p ≠ .epi2) :
    0x3500 ≤ p.toNat∧p.toNat ≤ 0x3b00:=by
  unfold mark at h1 h2 h3 h4 h5 h6; dsimp only at h1 h2 h3 h4 h5 h6
  cases ha : decide (p.toNat < 0x3500) <;> rw [ha] at h1 h2 h3 h4 h5 h6
  · cases hb : decide (0x3b08 < p.toNat) <;> rw [hb] at h1 h2 h3 h4 h5 h6
    · cases hd : decide (0x3ad8 ≤ p.toNat) <;> rw [hd] at h1 h2 h3 h4 h5 h6
      · simp only [decide_eq_false_iff_not] at ha hb hd; omega
      · exact absurd rfl h6
    · exact absurd rfl h1
  · cases h0 : (p.toNat == 0x34fc) <;> rw [h0] at h1 h2 h3 h4 h5 h6
    · rcases markCall_not_dec p.toNat with e | e | e | e
      · exact absurd e h1
      · exact absurd e h2
      · exact absurd e h3
      · exact absurd e h4
    · exact absurd rfl h5
private def Base (s : MachineState) : Prop :=
 s.getReg .x7=word 0xfbcc4f∧s.getReg .x10=word 0x50 ∧
 s.getReg .x11=word 0xfbc450∧s.getReg .x13=word 0xfbd0c0 ∧
 s.getReg .x15=word 0x84f
private def Base4 (s : MachineState) : Prop :=
 s.getReg .x10=word 0x50∧s.getReg .x11=word 0xfbc450 ∧
 s.getReg .x13=word 0xfbd0c0∧s.getReg .x15=word 0x84f
private def L2Base (s : MachineState) (k : Nat) : Prop :=
 Base s∧k < 42 ∧
 s.getReg .x8=word 0xfbc0b4∧s.getReg .x16=word 0xfbc158 ∧
 s.getReg .x18=word 42∧s.getReg .x12=word k ∧
 s.getReg .x17=word (10650 - 238 * k)
def inv : Tag→ MachineState→ Nat→ Prop
 | .out,_,_=>True
 | .cA0,_,_=>True
 | .cA1,s,_=>s.getReg .x10=word 0x50
 | .cCall,s,_=>s.getReg .x10=word 0x50∧s.getReg .x11=word 0xfbc450
 | .pro0,s,_=>s.getReg .x10=word 0x50∧s.getReg .x11=word 0xfbc450
 | .pro,s,_=>s.getReg .x10=word 0x50∧s.getReg .x11=word 0xfbc450
 | .dT2,s,_=>s.getReg .x10=word 0x50∧s.getReg .x11=word 0xfbc450
 | .dA3,s,_=>s.getReg .x7=word 0xfbcc4f∧s.getReg .x10=word 0x50∧s.getReg .x11=word 0xfbc450
 | .dA5,s,_=>s.getReg .x7=word 0xfbcc4f∧s.getReg .x10=word 0x50 ∧
                     s.getReg .x11=word 0xfbc450∧s.getReg .x13=word 0xfbd0c0
 | .dA4,s,_=>Base s
 | .dA2,s,_=>Base s
 | .dA6,s,_=>Base s∧s.getReg .x12=word 0xa64
 | .dA7,s,_=>Base s∧s.getReg .x12=word 0xa64∧s.getReg .x16=word 0xb08
 | .l1Body,s,_=>Base s∧s.getReg .x16=word 0xb08 ∧
                     ∃ k,k < 41∧s.getReg .x12=word (0xa64 + 4 * k) ∧
                          s.getReg .x17=word (0xfbc15c + 4 * k)
 | .l1A2,s,_=>Base s∧s.getReg .x16=word 0xb08 ∧
                     ∃ k,k < 41∧s.getReg .x12=word (0xa64 + 4 * k) ∧
                          s.getReg .x17=word (0xfbc15c + 4 * k)
 | .l1A7,s,_=>Base s∧s.getReg .x16=word 0xb08 ∧
                     ∃ k,k < 41∧s.getReg .x12=word (0xa64 + 4 * (k + 1)) ∧
                          s.getReg .x17=word (0xfbc15c + 4 * k)
 | .l1Br,s,_=>Base s∧s.getReg .x16=word 0xb08 ∧
                     ∃ k,k < 41∧s.getReg .x12=word (0xa64 + 4 * (k + 1)) ∧
                          s.getReg .x17=word (0xfbc15c + 4 * (k + 1))
 | .l2Mid0,s,_=>Base s
 | .l2A2,s,_=>Base s
 | .l2Mid1,s,_=>Base s∧s.getReg .x12=0
 | .l2A6,s,_=>Base s∧s.getReg .x12=0
 | .l2A7h,s,_=>Base s∧s.getReg .x12=0∧s.getReg .x16=word 0xfbc158
 | .l2A7l,s,_=>Base s∧s.getReg .x12=0∧s.getReg .x16=word 0xfbc158 ∧
                     s.getReg .x17=word 0x3000
 | .l2Mid2,s,_=>Base s∧s.getReg .x12=0∧s.getReg .x16=word 0xfbc158 ∧
                     s.getReg .x17=word 10650
 | .l2S0,s,_=>Base s∧s.getReg .x12=0∧s.getReg .x16=word 0xfbc158 ∧
                     s.getReg .x17=word 10650
 | .l2Mid3,s,_=>Base s∧s.getReg .x12=0∧s.getReg .x16=word 0xfbc158 ∧
                     s.getReg .x17=word 10650∧s.getReg .x8=word 0xfbc0b4
 | .l2S2,s,_=>Base s∧s.getReg .x12=0∧s.getReg .x16=word 0xfbc158 ∧
                     s.getReg .x17=word 10650∧s.getReg .x8=word 0xfbc0b4
 | .l2Pre,s,_ => ∃ k,L2Base s k
 | .l2S4a,s,_ => ∃ k,L2Base s k
 | .l2S4b,s,_ => ∃ k,L2Base s k ∧ ∃ m,13 ≤ m∧m ≤ 166∧s.getReg .x20=word m
 | .l2S4c,s,_ => ∃ k,L2Base s k ∧ ∃ j,1 ≤ j∧j ≤ 41∧s.getReg .x20=word (4 * j)
 | .l2In,s,_ => ∃ k,L2Base s k ∧ ∃ j,1 ≤ j∧j ≤ 41∧s.getReg .x20=word (0xfbc158 + 4 * j)
 | .l2InDec,s,_ => ∃ k,L2Base s k ∧ ∃ j,1 ≤ j∧j ≤ 41∧s.getReg .x20=word (0xfbc158 + 4 * j)
 | .l2InSub,s,_ => ∃ k,L2Base s k ∧ ∃ j,j ≤ 40∧s.getReg .x20=word (0xfbc158 + 4 * j)
 | .l2InBr,s,_ => ∃ k,L2Base s k ∧ ∃ j,j ≤ 40∧s.getReg .x20=word (0xfbc158 + 4 * j)
 | .l2Post1,s,_ => ∃ k,L2Base s k
 | .l2S7a,s,_ => ∃ k,L2Base s k
 | .l2Post2,s,_ => ∃ k,L2Base s k∧s.getReg .x23=word (4 * k)
 | .l2S7b,s,_ => ∃ k,L2Base s k∧s.getReg .x23=word (4 * k)
 | .l2Sb,s,_ => ∃ k,L2Base s k∧s.getReg .x23=word (0xfbc0b4 + 4 * k)
 | .l2IncA2,s,_ => ∃ k,L2Base s k∧s.getReg .x23=word (0xfbc0b4 + 4 * k)
 | .l2DecA7,s,_=>Base s∧s.getReg .x8=word 0xfbc0b4∧s.getReg .x16=word 0xfbc158 ∧
                     s.getReg .x18=word 42 ∧ ∃ k,k < 42 ∧
                     s.getReg .x12=word (k + 1)∧s.getReg .x17=word (10650 - 238 * k)
 | .l2Br,s,_=>Base s∧s.getReg .x8=word 0xfbc0b4∧s.getReg .x16=word 0xfbc158 ∧
                     s.getReg .x18=word 42 ∧ ∃ k,k < 42 ∧
                     s.getReg .x12=word (k + 1)∧s.getReg .x17=word (10650 - 238 * (k + 1))
 | .midA3,s,_=>Base s
 | .l3T3,s,_=>Base s
 | .l3T4,s,_=>Base s∧s.getReg .x28=word 0xfbd2d0
 | .l3T2,s,_=>Base s∧s.getReg .x28=word 0xfbd2d0
 | .l3Body,s,_=>Base4 s∧s.getReg .x7=word 0xfbd2f4 ∧
                     ∃ k,k < 36∧s.getReg .x28=word (0xfbd2d0 + k)
 | .l3Inc,s,_=>Base4 s∧s.getReg .x7=word 0xfbd2f4 ∧
                     ∃ k,k < 36∧s.getReg .x28=word (0xfbd2d0 + k)
 | .l3Mid,s,_=>Base4 s∧s.getReg .x7=word 0xfbd2f4 ∧
                     ∃ k,k < 36∧s.getReg .x28=word (0xfbd2d0 + (k + 1))
 | .l3Br,s,_=>Base4 s∧s.getReg .x7=word 0xfbd2f4 ∧
                     ∃ k,k < 36∧s.getReg .x28=word (0xfbd2d0 + (k + 1))
 | .l4Pre,s,_=>Base4 s
 | .l4A1,s,_=>Base4 s
 | .l4A2,s,_=>s.getReg .x10=word 0x50∧s.getReg .x13=word 0xfbd0c0 ∧
                     s.getReg .x15=word 0x84f∧s.getReg .x11=word 0xfbc470
 | .l4Mid,s,_=>s.getReg .x10=word 0x50∧s.getReg .x13=word 0xfbd0c0 ∧
                     s.getReg .x15=word 0x84f∧s.getReg .x11=word 0xfbc470 ∧
                     s.getReg .x12=word 0xfbc0b4
 | .l4T4,s,_=>s.getReg .x10=word 0x50∧s.getReg .x13=word 0xfbd0c0 ∧
                     s.getReg .x15=word 0x84f∧s.getReg .x11=word 0xfbc470 ∧
                     s.getReg .x12=word 0xfbc0b4
 | .l4Jmp,s,_=>s.getReg .x10=word 0x50∧s.getReg .x13=word 0xfbd0c0 ∧
                     s.getReg .x15=word 0x84f∧s.getReg .x11=word 0xfbc470 ∧
                     s.getReg .x12=word 0xfbc0b4∧s.getReg .x29=word 0xfbc137
 | .l4Body,s,_=>s.getReg .x10=word 0x50∧s.getReg .x13=word 0xfbd0c0 ∧
                     s.getReg .x15=word 0x84f∧s.getReg .x29=word 0xfbc137 ∧
                     ∃ k,k < 131∧s.getReg .x12=word (0xfbc0b4 + k) ∧
                          s.getReg .x11=word (0xfbc470 + 24 * k)
 | .l4IncA2,s,_=>s.getReg .x10=word 0x50∧s.getReg .x13=word 0xfbd0c0 ∧
                     s.getReg .x15=word 0x84f∧s.getReg .x29=word 0xfbc137 ∧
                     ∃ k,k < 131∧s.getReg .x12=word (0xfbc0b4 + k) ∧
                          s.getReg .x11=word (0xfbc470 + 24 * k)
 | .l4IncA1,s,_=>s.getReg .x10=word 0x50∧s.getReg .x13=word 0xfbd0c0 ∧
                     s.getReg .x15=word 0x84f∧s.getReg .x29=word 0xfbc137 ∧
                     ∃ k,k < 131∧s.getReg .x12=word (0xfbc0b4 + (k + 1)) ∧
                          s.getReg .x11=word (0xfbc470 + 24 * k)
 | .l4IncT3,s,_=>s.getReg .x10=word 0x50∧s.getReg .x13=word 0xfbd0c0 ∧
                     s.getReg .x15=word 0x84f∧s.getReg .x29=word 0xfbc137 ∧
                     ∃ k,k < 131∧s.getReg .x12=word (0xfbc0b4 + (k + 1)) ∧
                          s.getReg .x11=word (0xfbc470 + 24 * (k + 1))
 | .l4Br,s,_=>s.getReg .x10=word 0x50∧s.getReg .x13=word 0xfbd0c0 ∧
                     s.getReg .x15=word 0x84f∧s.getReg .x29=word 0xfbc137 ∧
                     ∃ k,k < 131∧s.getReg .x12=word (0xfbc0b4 + (k + 1)) ∧
                          s.getReg .x11=word (0xfbc470 + 24 * (k + 1))
 | .l4Tail,s,_=>s.getReg .x10=word 0x50∧s.getReg .x13=word 0xfbd0c0 ∧
                     s.getReg .x15=word 0x84f∧s.getReg .x29=word 0xfbc137 ∧
                     ∃ k,k < 131∧s.getReg .x12=word (0xfbc0b4 + k) ∧
                          s.getReg .x11=word (0xfbc470 + 24 * k)
 | .l5A0,s,_=>s.getReg .x10=word 0x50∧s.getReg .x13=word 0xfbd0c0∧s.getReg .x15=word 0x84f
 | .l5A1,s,_=>s.getReg .x10=word 0x820∧s.getReg .x13=word 0xfbd0c0∧s.getReg .x15=word 0x84f
 | .l5A2,s,_=>s.getReg .x10=word 0x820∧s.getReg .x11=word 0xa28∧s.getReg .x13=word 0xfbd0c0
 | .l5Body,s,_=>s.getReg .x11=word 0xa28∧s.getReg .x13=word 0xfbd0c0 ∧
                     ∃ k,k < 65∧s.getReg .x10=word (0x820 + 8 * k) ∧
                          s.getReg .x12=word (0xfbd0c0 + 8 * k)
 | .l5IncA0,s,_=>s.getReg .x11=word 0xa28∧s.getReg .x13=word 0xfbd0c0 ∧
                     ∃ k,k < 65∧s.getReg .x10=word (0x820 + 8 * k) ∧
                          s.getReg .x12=word (0xfbd0c0 + 8 * k)
 | .l5IncA2,s,_=>s.getReg .x11=word 0xa28∧s.getReg .x13=word 0xfbd0c0 ∧
                     ∃ k,k < 65∧s.getReg .x10=word (0x820 + 8 * (k + 1)) ∧
                          s.getReg .x12=word (0xfbd0c0 + 8 * k)
 | .l5Br,s,_=>s.getReg .x11=word 0xa28∧s.getReg .x13=word 0xfbd0c0 ∧
                     ∃ k,k < 65∧s.getReg .x10=word (0x820 + 8 * (k + 1)) ∧
                          s.getReg .x12=word (0xfbd0c0 + 8 * (k + 1))
 | .epi1,s,_=>s.getReg .x13=word 0xfbd0c0
 | .epi2,_,_=>True
private theorem word_add_small {a b : Nat} (_ha : a + b < 2 ^ 64) :
    word a + word b=word (a + b):=by
  apply BitVec.eq_of_toNat_eq
  rw [word,word,word,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega
private theorem word_sub4 {a : Nat} (h4 : 4 ≤ a) (ha : a < 2 ^ 64) :
    word a + signExtend12 (BitVec.ofNat 12 (4096 - 4))=word (a - 4):=by
  apply BitVec.eq_of_toNat_eq
  rw [word,word,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    show (signExtend12 (BitVec.ofNat 12 (4096 - 4))).toNat=2 ^ 64 - 4 by decide]
  omega
private theorem word_sub238 {a : Nat} (h238 : 238 ≤ a) (ha : a < 2 ^ 64) :
    word a + signExtend12 (BitVec.ofNat 12 (4096 - 0xee))=word (a - 238):=by
  apply BitVec.eq_of_toNat_eq
  rw [word,word,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    show (signExtend12 (BitVec.ofNat 12 (4096 - 0xee))).toNat=2 ^ 64 - 238 by decide]
  omega
private theorem word_srl6 {a : Nat} (ha : a < 2 ^ 64) :
    BinOp.srl.eval (word a) 6#64=word (a / 64):=by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.eval,word,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
  change (a % 2 ^ 64) / 64=(a / 64) % 2 ^ 64
  omega
private theorem word_and_neg4 {m : Nat} (_hm : m < 2 ^ 64) :
    BinOp.and.eval (word m) (signExtend12 (BitVec.ofNat 12 (4096 - 4)))=word (4 * (m / 4)):=by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((word m) &&& signExtend12 (BitVec.ofNat 12 (4096 - 4))).getLsbD i=(word (4 * (m / 4))).getLsbD i
  rw [BitVec.getLsbD_and,word,word,BitVec.getLsbD_ofNat,BitVec.getLsbD_ofNat]
  by_cases h2 : i < 2
  · have hmask : (signExtend12 (BitVec.ofNat 12 (4096 - 4))).getLsbD i=false:=by
      interval_cases i <;> decide
    have hlow : (4 * (m / 4)).testBit i=false:=by
      interval_cases i <;> simp [Nat.testBit,Nat.shiftRight_eq_div_pow] <;> omega
    simp [hmask,hlow]
  · have hmask : (signExtend12 (BitVec.ofNat 12 (4096 - 4))).getLsbD i=true:=by
      have : i < 64:=hi
      interval_cases i <;> decide
    have hhi : (4 * (m / 4)).testBit i=m.testBit i:=by
      simp only [Nat.testBit,Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ i=4 * 2 ^ (i - 2):=by
        have h1 : i=(i - 2) + 2:=by omega
        conv_lhs=>rw [h1,Nat.pow_add,Nat.mul_comm]
      rw [hpow,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,Nat.mul_div_cancel_left _ (by decide)]
    simp [hmask,hhi,hi]
private theorem word_sll2 {k : Nat} (_hk : 4 * k < 2 ^ 64) :
    BinOp.sll.eval (word k) 2#64=word (4 * k):=by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.eval,word,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  change (k % 2 ^ 64 * 4) % 2 ^ 64=(4 * k) % 2 ^ 64
  omega
private theorem word_ne_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.ne.eval (word a) (word b)=decide (a ≠ b):=by
  simp only [CmpOp.eval]
  by_cases h : a=b
  · subst h; simp
  · have hne : word a ≠ word b:=by
      intro he; have hv:=congrArg BitVec.toNat he
      rw [word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at hv; omega
    simp [h,hne]
private theorem word_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.eq.eval (word a) (word b)=decide (a=b):=by
  simp only [CmpOp.eval]
  by_cases h : a=b
  · subst h; simp
  · have hne : word a ≠ word b:=by
      intro he; have hv:=congrArg BitVec.toNat he
      rw [word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at hv; omega
    simp [h,hne]
private theorem base_of_reg {u t : MachineState} {P : Reg→ Prop}
    (hb : Base u) (hreg : ∀ r,P r→ t.getReg r=u.getReg r)
    (h7 : P .x7) (h10 : P .x10) (h11 : P .x11)
    (h13 : P .x13) (h15 : P .x15) : Base t :=
  ⟨(hreg .x7 h7).trans hb.1,(hreg .x10 h10).trans hb.2.1,
   (hreg .x11 h11).trans hb.2.2.1,(hreg .x13 h13).trans hb.2.2.2.1,
   (hreg .x15 h15).trans hb.2.2.2.2⟩
private theorem base_of_alu {u t : MachineState} {rd : Reg} {v : Word}
    (hb : Base u) (hreg : ∀ r,t.getReg r=if rd=r then v else u.getReg r)
    (h7 : rd ≠ .x7) (h10 : rd ≠ .x10) (h11 : rd ≠ .x11)
    (h13 : rd ≠ .x13) (h15 : rd ≠ .x15) : Base t :=
  ⟨by rw [hreg .x7, if_neg h7]; exact hb.1,
   by rw [hreg .x10,if_neg h10]; exact hb.2.1,
   by rw [hreg .x11,if_neg h11]; exact hb.2.2.1,
   by rw [hreg .x13,if_neg h13]; exact hb.2.2.2.1,
   by rw [hreg .x15,if_neg h15]; exact hb.2.2.2.2⟩
private theorem base4_of_reg {u t : MachineState} {P : Reg→ Prop}
    (hb : Base4 u) (hreg : ∀ r,P r→ t.getReg r=u.getReg r)
    (h10 : P .x10) (h11 : P .x11) (h13 : P .x13) (h15 : P .x15) : Base4 t :=
  ⟨(hreg .x10 h10).trans hb.1,(hreg .x11 h11).trans hb.2.1,
   (hreg .x13 h13).trans hb.2.2.1,(hreg .x15 h15).trans hb.2.2.2⟩
private theorem base4_of_alu {u t : MachineState} {rd : Reg} {v : Word}
    (hb : Base4 u) (hreg : ∀ r,t.getReg r=if rd=r then v else u.getReg r)
    (h10 : rd ≠ .x10) (h11 : rd ≠ .x11) (h13 : rd ≠ .x13) (h15 : rd ≠ .x15) : Base4 t :=
  ⟨by rw [hreg .x10, if_neg h10]; exact hb.1,
   by rw [hreg .x11,if_neg h11]; exact hb.2.1,
   by rw [hreg .x13,if_neg h13]; exact hb.2.2.1,
   by rw [hreg .x15,if_neg h15]; exact hb.2.2.2⟩
private theorem l2base_of_reg {u t : MachineState} {k : Nat} {P : Reg→ Prop}
    (hb : L2Base u k) (hreg : ∀ r,P r→ t.getReg r=u.getReg r)
    (h7 : P .x7) (h8 : P .x8) (h10 : P .x10) (h11 : P .x11)
    (h12 : P .x12) (h13 : P .x13) (h15 : P .x15)
    (h16 : P .x16) (h17 : P .x17) (h18 : P .x18) : L2Base t k :=
  ⟨base_of_reg hb.1 hreg h7 h10 h11 h13 h15,hb.2.1,
   (hreg .x8 h8).trans hb.2.2.1,(hreg .x16 h16).trans hb.2.2.2.1,
   (hreg .x18 h18).trans hb.2.2.2.2.1,(hreg .x12 h12).trans hb.2.2.2.2.2.1,
   (hreg .x17 h17).trans hb.2.2.2.2.2.2⟩
private theorem l2base_of_alu {u t : MachineState} {k : Nat} {rd : Reg} {v : Word}
    (hb : L2Base u k) (hreg : ∀ r,t.getReg r=if rd=r then v else u.getReg r)
    (h7 : rd ≠ .x7) (h8 : rd ≠ .x8) (h10 : rd ≠ .x10) (h11 : rd ≠ .x11)
    (h12 : rd ≠ .x12) (h13 : rd ≠ .x13) (h15 : rd ≠ .x15)
    (h16 : rd ≠ .x16) (h17 : rd ≠ .x17) (h18 : rd ≠ .x18) : L2Base t k :=
  ⟨base_of_alu hb.1 hreg h7 h10 h11 h13 h15,hb.2.1,
   by rw [hreg .x8,if_neg h8]; exact hb.2.2.1,
   by rw [hreg .x16,if_neg h16]; exact hb.2.2.2.1,
   by rw [hreg .x18,if_neg h18]; exact hb.2.2.2.2.1,
   by rw [hreg .x12,if_neg h12]; exact hb.2.2.2.2.2.1,
   by rw [hreg .x17,if_neg h17]; exact hb.2.2.2.2.2.2⟩
theorem holds (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2740)
   (h : Hash) {s : MachineState} {layer : Nat}
   (hr : Reach h verifyImage (Data.start key sign m pk sig) s layer) :
   inv (mark s.pc) s layer:=by
 have pc0 : (Data.start key sign m pk sig).pc=4096 :=
   entry_pc (submitted (impl key sign verifyImage)) (m,pk,sig)
 refine reach_mplan_inv plan checked inv rfl pc0 (by rw [pc0]; trivial) ?_ hr
 intro u t _ hru hu act
 dsimp only [plan] at hu act ⊢
 cases hq : mark u.pc <;>
   simp only [rule,hq,MRule.holds,List.mem_cons,List.not_mem_nil,or_false] at act hu
 case out =>
   rcases act.1 with hm | hm <;> (rw [hm]; trivial)
 case cA0 =>
   rw [act.1]; dsimp only [inv]
   rw [act.2.1 .x10,if_pos rfl,Src.eval,Src.eval,show u.getReg .x0=0 from rfl]; decide
 case cA1 =>
   rw [act.1]; dsimp only [inv]
   have hpc:=mark_cA1 hq
   have hsp : u.getReg .x2=word 0xfbc250:=by
     have h0:=SP.inv_holds key sign m pk sig h hru; rw [hpc] at h0; exact h0
   refine ⟨by rw [act.2.1 .x10,if_neg (by decide)]; exact hu,?_⟩
   rw [act.2.1 .x11,if_pos rfl,Src.eval,Src.eval,hsp]; decide
 case cCall =>
   rcases act.1 with hm | hm <;>
     (rw [hm]; exact ⟨(act.2.1 .x10 (by simp)).trans hu.1,(act.2.1 .x11 (by simp)).trans hu.2⟩)
 case pro0 =>
   rw [act.1]; exact ⟨(act.2.1 .x10 (by simp)).trans hu.1,(act.2.1 .x11 (by simp)).trans hu.2⟩
 case pro =>
   rcases act.1 with hm | hm <;>
     (rw [hm]; exact ⟨(act.2.1 .x10 (by simp)).trans hu.1,(act.2.1 .x11 (by simp)).trans hu.2⟩)
 case dT2 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨?_, by rw [act.2.1 .x10, if_neg (by decide)]; exact hu.1,
               by rw [act.2.1 .x11,if_neg (by decide)]; exact hu.2⟩
   rw [act.2.1 .x7,if_pos rfl,Src.eval,Src.eval,hu.2]; decide
 case dA3 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨by rw [act.2.1 .x7, if_neg (by decide)]; exact hu.1,
           by rw [act.2.1 .x10,if_neg (by decide)]; exact hu.2.1,
           by rw [act.2.1 .x11,if_neg (by decide)]; exact hu.2.2,?_⟩
   rw [act.2.1 .x13,if_pos rfl,Src.eval,Src.eval,hu.1]; decide
 case dA5 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨by rw [act.2.1 .x7, if_neg (by decide)]; exact hu.1,
           by rw [act.2.1 .x10,if_neg (by decide)]; exact hu.2.1,
           by rw [act.2.1 .x11,if_neg (by decide)]; exact hu.2.2.1,
           by rw [act.2.1 .x13,if_neg (by decide)]; exact hu.2.2.2,?_⟩
   rw [act.2.1 .x15,if_pos rfl,Src.eval,Src.eval,hu.2.1]; decide
 case dA4 =>
   rw [act.1]; exact base_of_reg hu act.2.1 (by simp) (by simp) (by simp) (by simp) (by simp)
 case dA2 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨base_of_alu hu act.2.1 (by decide) (by decide) (by decide) (by decide) (by decide),?_⟩
   rw [act.2.1 .x12,if_pos rfl,Src.eval,Src.eval,hu.2.2.2.2]; decide
 case dA6 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨base_of_alu hu.1 act.2.1 (by decide) (by decide) (by decide) (by decide) (by decide),
           by rw [act.2.1 .x12,if_neg (by decide)]; exact hu.2,?_⟩
   rw [act.2.1 .x16,if_pos rfl,Src.eval,Src.eval,hu.1.2.2.2.2]; decide
 case dA7 =>
   rw [act.1]; dsimp only [inv]
   have hbd := mark_in_decBody (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
     (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hsp : u.getReg .x2=word 0xfbc0b0:=sp_dec key sign m pk sig h hru (Or.inl hbd)
   refine ⟨base_of_alu hu.1 act.2.1 (by decide) (by decide) (by decide) (by decide) (by decide),
           by rw [act.2.1 .x16,if_neg (by decide)]; exact hu.2.2,
           0,by decide,by rw [act.2.1 .x12,if_neg (by decide)]; exact hu.2.1,?_⟩
   rw [act.2.1 .x17,if_pos rfl,Src.eval,Src.eval,hsp]; decide
 case l1Body =>
   obtain ⟨hb,h16,k,hk,h12,h17⟩:=hu
   rcases act.1 with hm | hm <;>
     (rw [hm]; exact ⟨base_of_reg hb act.2.1 (by simp) (by simp) (by simp) (by simp) (by simp),
       (act.2.1 .x16 (by simp)).trans h16,k,hk,
       (act.2.1 .x12 (by simp)).trans h12,(act.2.1 .x17 (by simp)).trans h17⟩)
 case l1A2 =>
   obtain ⟨hb,h16,k,hk,h12,h17⟩:=hu
   rw [act.1]; dsimp only [inv]
   refine ⟨base_of_alu hb act.2.1 (by decide) (by decide) (by decide) (by decide) (by decide),
           by rw [act.2.1 .x16,if_neg (by decide)]; exact h16,
           k,hk,?_,by rw [act.2.1 .x17,if_neg (by decide)]; exact h17⟩
   rw [act.2.1 .x12,if_pos rfl,Src.eval,Src.eval,h12]
   change word (0xa64 + 4 * k) + word 4=word (0xa64 + 4 * (k + 1))
   exact word_add_small (by omega)
 case l1A7 =>
   obtain ⟨hb,h16,k,hk,h12,h17⟩:=hu
   rw [act.1]; dsimp only [inv]
   refine ⟨base_of_alu hb act.2.1 (by decide) (by decide) (by decide) (by decide) (by decide),
           by rw [act.2.1 .x16,if_neg (by decide)]; exact h16,
           k,hk,by rw [act.2.1 .x12,if_neg (by decide)]; exact h12,?_⟩
   rw [act.2.1 .x17,if_pos rfl,Src.eval,Src.eval,h17]
   change word (0xfbc15c + 4 * k) + word 4=word (0xfbc15c + 4 * (k + 1))
   exact word_add_small (by omega)
 case l1Br =>
   obtain ⟨hb,h16,k,hk,h12,h17⟩:=hu
   obtain ⟨hm,hreg,_⟩:=act
   rw [h12,h16,word_ne_iff (by omega) (by decide)] at hm
   by_cases hne : 0xa64 + 4 * (k + 1) ≠ 0xb08
   · rw [if_pos (decide_eq_true hne)] at hm; rw [hm]; dsimp only [inv]
     refine ⟨⟨(hreg .x7).trans hb.1,(hreg .x10).trans hb.2.1,(hreg .x11).trans hb.2.2.1,
              (hreg .x13).trans hb.2.2.2.1,(hreg .x15).trans hb.2.2.2.2⟩,
             (hreg .x16).trans h16,k + 1,by omega,(hreg .x12).trans h12,(hreg .x17).trans h17⟩
   · rw [if_neg (by simp [hne])] at hm; rw [hm]; dsimp only [inv]
     exact ⟨(hreg .x7).trans hb.1,(hreg .x10).trans hb.2.1,(hreg .x11).trans hb.2.2.1,
            (hreg .x13).trans hb.2.2.2.1,(hreg .x15).trans hb.2.2.2.2⟩
 case l2Mid0 =>
   rw [act.1]; exact base_of_reg hu act.2.1 (by simp) (by simp) (by simp) (by simp) (by simp)
 case l2A2 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨base_of_alu hu act.2.1 (by decide) (by decide) (by decide) (by decide) (by decide),?_⟩
   rw [act.2.1 .x12,if_pos rfl,Src.eval,Src.eval,show u.getReg .x0=0 from rfl]; decide
 case l2Mid1 =>
   rcases act.1 with hm | hm <;>
     (rw [hm]; exact ⟨base_of_reg hu.1 act.2.1 (by simp) (by simp) (by simp) (by simp) (by simp),
       (act.2.1 .x12 (by simp)).trans hu.2⟩)
 case l2A6 =>
   rw [act.1]; dsimp only [inv]
   have hbd := mark_in_decBody (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
     (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hsp : u.getReg .x2=word 0xfbc0b0:=sp_dec key sign m pk sig h hru (Or.inl hbd)
   refine ⟨base_of_alu hu.1 act.2.1 (by decide) (by decide) (by decide) (by decide) (by decide),
           by rw [act.2.1 .x12,if_neg (by decide)]; exact hu.2,?_⟩
   rw [act.2.1 .x16,if_pos rfl,Src.eval,Src.eval,hsp]; decide
 case l2A7h =>
   rw [act.1]; dsimp only [inv]
   refine ⟨base_of_alu hu.1 act.2.1 (by decide) (by decide) (by decide) (by decide) (by decide),
           by rw [act.2.1 .x12,if_neg (by decide)]; exact hu.2.1,
           by rw [act.2.1 .x16,if_neg (by decide)]; exact hu.2.2,?_⟩
   rw [act.2.1 .x17,if_pos rfl,Src.eval,Src.eval]; decide
 case l2A7l =>
   rw [act.1]; dsimp only [inv]
   refine ⟨base_of_alu hu.1 act.2.1 (by decide) (by decide) (by decide) (by decide) (by decide),
           by rw [act.2.1 .x12,if_neg (by decide)]; exact hu.2.1,
           by rw [act.2.1 .x16,if_neg (by decide)]; exact hu.2.2.1,?_⟩
   rw [act.2.1 .x17,if_pos rfl,Src.eval,Src.eval,hu.2.2.2]; decide
 case l2Mid2 =>
   rcases act.1 with hm | hm <;>
     (rw [hm]; exact ⟨base_of_reg hu.1 act.2.1 (by simp) (by simp) (by simp) (by simp) (by simp),
       (act.2.1 .x12 (by simp)).trans hu.2.1,(act.2.1 .x16 (by simp)).trans hu.2.2.1,
       (act.2.1 .x17 (by simp)).trans hu.2.2.2⟩)
 case l2S0 =>
   rw [act.1]; dsimp only [inv]
   have hbd := mark_in_decBody (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
     (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hsp : u.getReg .x2=word 0xfbc0b0:=sp_dec key sign m pk sig h hru (Or.inl hbd)
   refine ⟨base_of_alu hu.1 act.2.1 (by decide) (by decide) (by decide) (by decide) (by decide),
           by rw [act.2.1 .x12,if_neg (by decide)]; exact hu.2.1,
           by rw [act.2.1 .x16,if_neg (by decide)]; exact hu.2.2.1,
           by rw [act.2.1 .x17,if_neg (by decide)]; exact hu.2.2.2,?_⟩
   rw [act.2.1 .x8,if_pos rfl,Src.eval,Src.eval,hsp]; decide
 case l2Mid3 =>
   rcases act.1 with hm | hm <;>
     (rw [hm]; exact ⟨base_of_reg hu.1 act.2.1 (by simp) (by simp) (by simp) (by simp) (by simp),
       (act.2.1 .x12 (by simp)).trans hu.2.1,(act.2.1 .x16 (by simp)).trans hu.2.2.1,
       (act.2.1 .x17 (by simp)).trans hu.2.2.2.1,(act.2.1 .x8 (by simp)).trans hu.2.2.2.2⟩)
 case l2S2 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨0, base_of_alu hu.1 act.2.1 (by decide) (by decide) (by decide) (by decide) (by decide),
           by decide,
           by rw [act.2.1 .x8,if_neg (by decide)]; exact hu.2.2.2.2,
           by rw [act.2.1 .x16,if_neg (by decide)]; exact hu.2.2.1,
           ?_,
           by rw [act.2.1 .x12,if_neg (by decide)]; exact hu.2.1,
           by rw [act.2.1 .x17,if_neg (by decide)]; exact hu.2.2.2.1⟩
   rw [act.2.1 .x18,if_pos rfl,Src.eval,Src.eval,show u.getReg .x0=0 from rfl]; decide
 case l2Pre =>
   obtain ⟨k,hb⟩:=hu
   rw [act.1]; exact ⟨k,l2base_of_reg hb act.2.1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)⟩
 case l2S4a =>
   obtain ⟨k,hb⟩:=hu
   rw [act.1]; dsimp only [inv]
   refine ⟨k, l2base_of_alu hb act.2.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
           (10650 - 238 * k) / 64,by have:=hb.2.1; omega,by have:=hb.2.1; omega,?_⟩
   rw [act.2.1 .x20,if_pos rfl,Src.eval,Src.eval,hb.2.2.2.2.2.2]
   exact word_srl6 (by omega)
 case l2S4b =>
   obtain ⟨k,hb,m,hm1,hm2,h20⟩:=hu
   rw [act.1]; dsimp only [inv]
   refine ⟨k, l2base_of_alu hb act.2.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
           m / 4,by omega,by omega,?_⟩
   rw [act.2.1 .x20,if_pos rfl,Src.eval,Src.eval,h20]
   exact word_and_neg4 (by omega)
 case l2S4c =>
   obtain ⟨k,hb,j,hj1,hj2,h20⟩:=hu
   rw [act.1]; dsimp only [inv]
   refine ⟨k, l2base_of_alu hb act.2.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
           j,hj1,hj2,?_⟩
   rw [act.2.1 .x20,if_pos rfl,Src.eval,Src.eval,hb.2.2.2.1,h20]
   exact word_add_small (by omega)
 case l2In =>
   obtain ⟨k,hb,j,hj1,hj2,h20⟩:=hu
   rcases act.1 with hm | hm <;>
     (rw [hm]; exact ⟨k, l2base_of_reg hb act.2.1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
       j,hj1,hj2,(act.2.1 .x20 (by simp)).trans h20⟩)
 case l2InDec =>
   obtain ⟨k,hb,j,hj1,hj2,h20⟩:=hu
   rw [act.1]; dsimp only [inv]
   refine ⟨k, l2base_of_alu hb act.2.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
           j - 1,by omega,?_⟩
   rw [act.2.1 .x20,if_pos rfl,Src.eval,Src.eval,h20]
   change word (0xfbc158 + 4 * j) + signExtend12 (BitVec.ofNat 12 (4096 - 4))=word (0xfbc158 + 4 * (j - 1))
   rw [word_sub4 (by omega) (by omega)]; congr 1; omega
 case l2InSub =>
   obtain ⟨k,hb,j,hj,h20⟩:=hu
   rw [act.1]; exact ⟨k, l2base_of_reg hb act.2.1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
     j,hj,(act.2.1 .x20 (by simp)).trans h20⟩
 case l2InBr =>
   obtain ⟨k,hb,j,hj,h20⟩:=hu
   obtain ⟨hm,hreg,_⟩:=act
   rw [h20,hb.2.2.2.1,word_ne_iff (by omega) (by decide)] at hm
   have hb' : L2Base t k := ⟨⟨(hreg .x7).trans hb.1.1, (hreg .x10).trans hb.1.2.1,
     (hreg .x11).trans hb.1.2.2.1,(hreg .x13).trans hb.1.2.2.2.1,(hreg .x15).trans hb.1.2.2.2.2⟩,
     hb.2.1,(hreg .x8).trans hb.2.2.1,(hreg .x16).trans hb.2.2.2.1,(hreg .x18).trans hb.2.2.2.2.1,
     (hreg .x12).trans hb.2.2.2.2.2.1,(hreg .x17).trans hb.2.2.2.2.2.2⟩
   by_cases hne : 0xfbc158 + 4 * j ≠ 0xfbc158
   · rw [if_pos (decide_eq_true hne)] at hm; rw [hm]; dsimp only [inv]
     exact ⟨k,hb',j,by omega,by omega,(hreg .x20).trans h20⟩
   · rw [if_neg (by simp [hne])] at hm; rw [hm]; dsimp only [inv]
     exact ⟨k,hb'⟩
 case l2Post1 =>
   obtain ⟨k,hb⟩:=hu
   rcases act.1 with hm | hm <;>
     (rw [hm]; exact ⟨k,l2base_of_reg hb act.2.1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)⟩)
 case l2S7a =>
   obtain ⟨k,hb⟩:=hu
   rw [act.1]; dsimp only [inv]
   refine ⟨k,l2base_of_alu hb act.2.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),?_⟩
   rw [act.2.1 .x23,if_pos rfl,Src.eval,Src.eval,hb.2.2.2.2.2.1]
   exact word_sll2 (by have:=hb.2.1; omega)
 case l2Post2 =>
   obtain ⟨k,hb,h23⟩:=hu
   rcases act.1 with hm | hm <;>
     (rw [hm]; exact ⟨k, l2base_of_reg hb act.2.1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
       (act.2.1 .x23 (by simp)).trans h23⟩)
 case l2S7b =>
   obtain ⟨k,hb,h23⟩:=hu
   rw [act.1]; dsimp only [inv]
   refine ⟨k,l2base_of_alu hb act.2.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),?_⟩
   rw [act.2.1 .x23,if_pos rfl,Src.eval,Src.eval,hb.2.2.1,h23]
   exact word_add_small (by have:=hb.2.1; omega)
 case l2Sb =>
   obtain ⟨k,hb,h23⟩:=hu
   rcases act.1 with hm | hm <;>
     (rw [hm]; exact ⟨k, l2base_of_reg hb act.2.1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
       (act.2.1 .x23 (by simp)).trans h23⟩)
 case l2IncA2 =>
   obtain ⟨k,hb,_⟩:=hu
   rw [act.1]; dsimp only [inv]
   refine ⟨base_of_alu hb.1 act.2.1 (by decide) (by decide) (by decide) (by decide) (by decide),
           by rw [act.2.1 .x8,if_neg (by decide)]; exact hb.2.2.1,
           by rw [act.2.1 .x16,if_neg (by decide)]; exact hb.2.2.2.1,
           by rw [act.2.1 .x18,if_neg (by decide)]; exact hb.2.2.2.2.1,
           k,hb.2.1,?_,
           by rw [act.2.1 .x17,if_neg (by decide)]; exact hb.2.2.2.2.2.2⟩
   rw [act.2.1 .x12,if_pos rfl,Src.eval,Src.eval,hb.2.2.2.2.2.1]
   change word k + word 1=word (k + 1)
   exact word_add_small (by have:=hb.2.1; omega)
 case l2DecA7 =>
   obtain ⟨hb,h8,h16,h18,k,hk,h12,h17⟩:=hu
   rw [act.1]; dsimp only [inv]
   refine ⟨base_of_alu hb act.2.1 (by decide) (by decide) (by decide) (by decide) (by decide),
           by rw [act.2.1 .x8,if_neg (by decide)]; exact h8,
           by rw [act.2.1 .x16,if_neg (by decide)]; exact h16,
           by rw [act.2.1 .x18,if_neg (by decide)]; exact h18,
           k,hk,by rw [act.2.1 .x12,if_neg (by decide)]; exact h12,?_⟩
   rw [act.2.1 .x17,if_pos rfl,Src.eval,Src.eval,h17]
   change word (10650 - 238 * k) + signExtend12 (BitVec.ofNat 12 (4096 - 0xee))=word (10650 - 238 * (k + 1))
   rw [word_sub238 (by omega) (by omega)]; exact congrArg word (by omega)
 case l2Br =>
   obtain ⟨hb,h8,h16,h18,k,hk,h12,h17⟩:=hu
   obtain ⟨hm,hreg,_⟩:=act
   rw [h12,h18,word_ne_iff (by omega) (by decide)] at hm
   have hb' : Base t := ⟨(hreg .x7).trans hb.1, (hreg .x10).trans hb.2.1,
     (hreg .x11).trans hb.2.2.1,(hreg .x13).trans hb.2.2.2.1,(hreg .x15).trans hb.2.2.2.2⟩
   by_cases hne : k + 1 ≠ 42
   · rw [if_pos (decide_eq_true hne)] at hm; rw [hm]; dsimp only [inv]
     exact ⟨k + 1, hb', by omega, (hreg .x8).trans h8, (hreg .x16).trans h16,
            (hreg .x18).trans h18,(hreg .x12).trans h12,(hreg .x17).trans h17⟩
   · rw [if_neg (by simp [hne])] at hm; rw [hm]; dsimp only [inv]
     exact hb'
 case midA3 =>
   rcases act.1 with hm | hm | hm
   · rw [hm]; exact base_of_reg hu act.2.1 (by simp) (by simp) (by simp) (by simp) (by simp)
   · rw [hm]; exact base_of_reg hu act.2.1 (by simp) (by simp) (by simp) (by simp) (by simp)
   · rw [hm]; trivial
 case l3T3 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨base_of_alu hu act.2.1 (by decide) (by decide) (by decide) (by decide) (by decide),?_⟩
   rw [act.2.1 .x28,if_pos rfl,Src.eval,Src.eval,hu.2.2.2.1]; decide
 case l3T4 =>
   rw [act.1]; exact ⟨base_of_reg hu.1 act.2.1 (by simp) (by simp) (by simp) (by simp) (by simp),
     (act.2.1 .x28 (by simp)).trans hu.2⟩
 case l3T2 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨⟨by rw [act.2.1 .x10, if_neg (by decide)]; exact hu.1.2.1,
            by rw [act.2.1 .x11,if_neg (by decide)]; exact hu.1.2.2.1,
            by rw [act.2.1 .x13,if_neg (by decide)]; exact hu.1.2.2.2.1,
            by rw [act.2.1 .x15,if_neg (by decide)]; exact hu.1.2.2.2.2⟩,?_,
           0,by decide,by rw [act.2.1 .x28,if_neg (by decide)]; exact hu.2⟩
   rw [act.2.1 .x7,if_pos rfl,Src.eval,Src.eval,hu.1.1]; decide
 case l3Body =>
   obtain ⟨hb,h7,k,hk,h28⟩:=hu
   rcases act.1 with hm | hm <;>
     (rw [hm]; exact ⟨base4_of_reg hb act.2.1 (by simp) (by simp) (by simp) (by simp),
       (act.2.1 .x7 (by simp)).trans h7,k,hk,(act.2.1 .x28 (by simp)).trans h28⟩)
 case l3Inc =>
   obtain ⟨hb,h7,k,hk,h28⟩:=hu
   rw [act.1]; dsimp only [inv]
   refine ⟨base4_of_alu hb act.2.1 (by decide) (by decide) (by decide) (by decide),
           by rw [act.2.1 .x7,if_neg (by decide)]; exact h7,k,hk,?_⟩
   rw [act.2.1 .x28,if_pos rfl,Src.eval,Src.eval,h28]
   change word (0xfbd2d0 + k) + word 1=word (0xfbd2d0 + (k + 1))
   exact word_add_small (by omega)
 case l3Mid =>
   obtain ⟨hb,h7,k,hk,h28⟩:=hu
   rw [act.1]; exact ⟨base4_of_reg hb act.2.1 (by simp) (by simp) (by simp) (by simp),
     (act.2.1 .x7 (by simp)).trans h7,k,hk,(act.2.1 .x28 (by simp)).trans h28⟩
 case l3Br =>
   obtain ⟨hb,h7,k,hk,h28⟩:=hu
   obtain ⟨hm,hreg,_⟩:=act
   rw [h28,h7,word_ne_iff (by omega) (by decide)] at hm
   have hb' : Base4 t := ⟨(hreg .x10).trans hb.1, (hreg .x11).trans hb.2.1,
     (hreg .x13).trans hb.2.2.1,(hreg .x15).trans hb.2.2.2⟩
   by_cases hne : 0xfbd2d0 + (k + 1) ≠ 0xfbd2f4
   · rw [if_pos (decide_eq_true hne)] at hm; rw [hm]; dsimp only [inv]
     exact ⟨hb',(hreg .x7).trans h7,k + 1,by omega,(hreg .x28).trans h28⟩
   · rw [if_neg (by simp [hne])] at hm; rw [hm]; dsimp only [inv]
     exact hb'
 case l4Pre =>
   rcases act.1 with hm | hm <;>
     (rw [hm]; exact base4_of_reg hu act.2.1 (by simp) (by simp) (by simp) (by simp))
 case l4A1 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨by rw [act.2.1 .x10, if_neg (by decide)]; exact hu.1,
           by rw [act.2.1 .x13,if_neg (by decide)]; exact hu.2.2.1,
           by rw [act.2.1 .x15,if_neg (by decide)]; exact hu.2.2.2,?_⟩
   rw [act.2.1 .x11,if_pos rfl,Src.eval,Src.eval,hu.2.1]; decide
 case l4A2 =>
   rw [act.1]; dsimp only [inv]
   have hbd := mark_in_decBody (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
     (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hsp : u.getReg .x2=word 0xfbc0b0:=sp_dec key sign m pk sig h hru (Or.inl hbd)
   refine ⟨by rw [act.2.1 .x10, if_neg (by decide)]; exact hu.1,
           by rw [act.2.1 .x13,if_neg (by decide)]; exact hu.2.1,
           by rw [act.2.1 .x15,if_neg (by decide)]; exact hu.2.2.1,
           by rw [act.2.1 .x11,if_neg (by decide)]; exact hu.2.2.2,?_⟩
   rw [act.2.1 .x12,if_pos rfl,Src.eval,Src.eval,hsp]; decide
 case l4Mid =>
   rw [act.1]; exact ⟨(act.2.1 .x10 (by simp)).trans hu.1, (act.2.1 .x13 (by simp)).trans hu.2.1,
     (act.2.1 .x15 (by simp)).trans hu.2.2.1,(act.2.1 .x11 (by simp)).trans hu.2.2.2.1,
     (act.2.1 .x12 (by simp)).trans hu.2.2.2.2⟩
 case l4T4 =>
   rw [act.1]; dsimp only [inv]
   have hbd := mark_in_decBody (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
     (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hsp : u.getReg .x2=word 0xfbc0b0:=sp_dec key sign m pk sig h hru (Or.inl hbd)
   refine ⟨by rw [act.2.1 .x10, if_neg (by decide)]; exact hu.1,
           by rw [act.2.1 .x13,if_neg (by decide)]; exact hu.2.1,
           by rw [act.2.1 .x15,if_neg (by decide)]; exact hu.2.2.1,
           by rw [act.2.1 .x11,if_neg (by decide)]; exact hu.2.2.2.1,
           by rw [act.2.1 .x12,if_neg (by decide)]; exact hu.2.2.2.2,?_⟩
   rw [act.2.1 .x29,if_pos rfl,Src.eval,Src.eval,hsp]; decide
 case l4Jmp =>
   rcases act.1 with hm | hm
   · rw [hm]; exact ⟨(act.2.1 .x10 (by simp)).trans hu.1, (act.2.1 .x13 (by simp)).trans hu.2.1,
       (act.2.1 .x15 (by simp)).trans hu.2.2.1,(act.2.1 .x11 (by simp)).trans hu.2.2.2.1,
       (act.2.1 .x12 (by simp)).trans hu.2.2.2.2.1,(act.2.1 .x29 (by simp)).trans hu.2.2.2.2.2⟩
   · rw [hm]; exact ⟨(act.2.1 .x10 (by simp)).trans hu.1, (act.2.1 .x13 (by simp)).trans hu.2.1,
       (act.2.1 .x15 (by simp)).trans hu.2.2.1,(act.2.1 .x29 (by simp)).trans hu.2.2.2.2.2,
       0,by decide,(act.2.1 .x12 (by simp)).trans hu.2.2.2.2.1,
       (act.2.1 .x11 (by simp)).trans hu.2.2.2.1⟩
 case l4Body =>
   obtain ⟨h10,h13,h15,h29,k,hk,h12,h11⟩:=hu
   rcases act.1 with hm | hm <;>
     (rw [hm]; exact ⟨(act.2.1 .x10 (by simp)).trans h10, (act.2.1 .x13 (by simp)).trans h13,
       (act.2.1 .x15 (by simp)).trans h15,(act.2.1 .x29 (by simp)).trans h29,
       k,hk,(act.2.1 .x12 (by simp)).trans h12,(act.2.1 .x11 (by simp)).trans h11⟩)
 case l4IncA2 =>
   obtain ⟨h10,h13,h15,h29,k,hk,h12,h11⟩:=hu
   rw [act.1]; dsimp only [inv]
   refine ⟨by rw [act.2.1 .x10, if_neg (by decide)]; exact h10,
           by rw [act.2.1 .x13,if_neg (by decide)]; exact h13,
           by rw [act.2.1 .x15,if_neg (by decide)]; exact h15,
           by rw [act.2.1 .x29,if_neg (by decide)]; exact h29,
           k,hk,?_,by rw [act.2.1 .x11,if_neg (by decide)]; exact h11⟩
   rw [act.2.1 .x12,if_pos rfl,Src.eval,Src.eval,h12]
   change word (0xfbc0b4 + k) + word 1=word (0xfbc0b4 + (k + 1))
   exact word_add_small (by omega)
 case l4IncA1 =>
   obtain ⟨h10,h13,h15,h29,k,hk,h12,h11⟩:=hu
   rw [act.1]; dsimp only [inv]
   refine ⟨by rw [act.2.1 .x10, if_neg (by decide)]; exact h10,
           by rw [act.2.1 .x13,if_neg (by decide)]; exact h13,
           by rw [act.2.1 .x15,if_neg (by decide)]; exact h15,
           by rw [act.2.1 .x29,if_neg (by decide)]; exact h29,
           k,hk,by rw [act.2.1 .x12,if_neg (by decide)]; exact h12,?_⟩
   rw [act.2.1 .x11,if_pos rfl,Src.eval,Src.eval,h11]
   change word (0xfbc470 + 24 * k) + word 24=word (0xfbc470 + 24 * (k + 1))
   exact word_add_small (by omega)
 case l4IncT3 =>
   obtain ⟨h10,h13,h15,h29,k,hk,h12,h11⟩:=hu
   rw [act.1]; exact ⟨(act.2.1 .x10 (by simp)).trans h10, (act.2.1 .x13 (by simp)).trans h13,
     (act.2.1 .x15 (by simp)).trans h15,(act.2.1 .x29 (by simp)).trans h29,
     k,hk,(act.2.1 .x12 (by simp)).trans h12,(act.2.1 .x11 (by simp)).trans h11⟩
 case l4Br =>
   obtain ⟨h10,h13,h15,h29,k,hk,h12,h11⟩:=hu
   obtain ⟨hm,hreg,_⟩:=act
   rw [h12,h29,word_eq_iff (by omega) (by decide)] at hm
   by_cases heq : 0xfbc0b4 + (k + 1)=0xfbc137
   · rw [if_pos (decide_eq_true heq)] at hm; rw [hm]; dsimp only [inv]
     exact ⟨(hreg .x10).trans h10,(hreg .x13).trans h13,(hreg .x15).trans h15⟩
   · rw [if_neg (by simp [heq])] at hm; rw [hm]; dsimp only [inv]
     exact ⟨(hreg .x10).trans h10,(hreg .x13).trans h13,(hreg .x15).trans h15,
            (hreg .x29).trans h29,k + 1,by omega,(hreg .x12).trans h12,(hreg .x11).trans h11⟩
 case l4Tail =>
   obtain ⟨h10,h13,h15,h29,k,hk,h12,h11⟩:=hu
   rcases act.1 with hm | hm <;>
     (rw [hm]; exact ⟨(act.2.1 .x10 (by simp)).trans h10, (act.2.1 .x13 (by simp)).trans h13,
       (act.2.1 .x15 (by simp)).trans h15,(act.2.1 .x29 (by simp)).trans h29,
       k,hk,(act.2.1 .x12 (by simp)).trans h12,(act.2.1 .x11 (by simp)).trans h11⟩)
 case l5A0 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨?_, by rw [act.2.1 .x13, if_neg (by decide)]; exact hu.2.1,
               by rw [act.2.1 .x15,if_neg (by decide)]; exact hu.2.2⟩
   rw [act.2.1 .x10,if_pos rfl,Src.eval,Src.eval,hu.1]; decide
 case l5A1 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨by rw [act.2.1 .x10, if_neg (by decide)]; exact hu.1, ?_,
           by rw [act.2.1 .x13,if_neg (by decide)]; exact hu.2.1⟩
   rw [act.2.1 .x11,if_pos rfl,Src.eval,Src.eval,hu.2.2]; decide
 case l5A2 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨by rw [act.2.1 .x11, if_neg (by decide)]; exact hu.2.1,
           by rw [act.2.1 .x13,if_neg (by decide)]; exact hu.2.2,
           0,by decide,by rw [act.2.1 .x10,if_neg (by decide)]; exact hu.1,?_⟩
   rw [act.2.1 .x12,if_pos rfl,Src.eval,Src.eval,hu.2.2]; decide
 case l5Body =>
   obtain ⟨h11,h13,k,hk,h10,h12⟩:=hu
   rcases act.1 with hm | hm <;>
     (rw [hm]; exact ⟨(act.2.1 .x11 (by simp)).trans h11, (act.2.1 .x13 (by simp)).trans h13,
       k,hk,(act.2.1 .x10 (by simp)).trans h10,(act.2.1 .x12 (by simp)).trans h12⟩)
 case l5IncA0 =>
   obtain ⟨h11,h13,k,hk,h10,h12⟩:=hu
   rw [act.1]; dsimp only [inv]
   refine ⟨by rw [act.2.1 .x11, if_neg (by decide)]; exact h11,
           by rw [act.2.1 .x13,if_neg (by decide)]; exact h13,
           k,hk,?_,by rw [act.2.1 .x12,if_neg (by decide)]; exact h12⟩
   rw [act.2.1 .x10,if_pos rfl,Src.eval,Src.eval,h10]
   change word (0x820 + 8 * k) + word 8=word (0x820 + 8 * (k + 1))
   exact word_add_small (by omega)
 case l5IncA2 =>
   obtain ⟨h11,h13,k,hk,h10,h12⟩:=hu
   rw [act.1]; dsimp only [inv]
   refine ⟨by rw [act.2.1 .x11, if_neg (by decide)]; exact h11,
           by rw [act.2.1 .x13,if_neg (by decide)]; exact h13,
           k,hk,by rw [act.2.1 .x10,if_neg (by decide)]; exact h10,?_⟩
   rw [act.2.1 .x12,if_pos rfl,Src.eval,Src.eval,h12]
   change word (0xfbd0c0 + 8 * k) + word 8=word (0xfbd0c0 + 8 * (k + 1))
   exact word_add_small (by omega)
 case l5Br =>
   obtain ⟨h11,h13,k,hk,h10,h12⟩:=hu
   obtain ⟨hm,hreg,_⟩:=act
   rw [h10,h11,word_ne_iff (by omega) (by decide)] at hm
   by_cases hne : 0x820 + 8 * (k + 1) ≠ 0xa28
   · rw [if_pos (decide_eq_true hne)] at hm; rw [hm]; dsimp only [inv]
     exact ⟨(hreg .x11).trans h11, (hreg .x13).trans h13, k + 1, by omega,
            (hreg .x10).trans h10,(hreg .x12).trans h12⟩
   · rw [if_neg (by simp [hne])] at hm; rw [hm]; dsimp only [inv]
     exact (hreg .x13).trans h13
 case epi1 =>
   rcases act.1 with hm | hm
   · rw [hm]; exact (act.2.1 .x13 (by simp)).trans hu
   · rw [hm]; trivial
 case epi2 =>
   rcases act.1 with hm | hm <;> (rw [hm]; trivial)
private theorem markPart1_ne {a : Nat} {z : Tag}
    (hz : z = .out∨z = .cA0∨z = .cA1∨z = .cCall) : markPart1 a ≠ z:=by
  rcases hz with rfl | rfl | rfl | rfl
  · unfold markPart1; repeat (apply cond_ne (by decide))
    decide
  · unfold markPart1; repeat (apply cond_ne (by decide))
    decide
  · unfold markPart1; repeat (apply cond_ne (by decide))
    decide
  · unfold markPart1; repeat (apply cond_ne (by decide))
    decide
private theorem markPart2_ne {a : Nat} {z : Tag}
    (hz : z = .out∨z = .cA0∨z = .cA1∨z = .cCall) : markPart2 a ≠ z:=by
  rcases hz with rfl | rfl | rfl | rfl
  · unfold markPart2; repeat (apply cond_ne (by decide))
    decide
  · unfold markPart2; repeat (apply cond_ne (by decide))
    decide
  · unfold markPart2; repeat (apply cond_ne (by decide))
    decide
  · unfold markPart2; repeat (apply cond_ne (by decide))
    decide
private theorem markPart3_ne {a : Nat} {z : Tag}
    (hz : z = .out∨z = .cA0∨z = .cA1∨z = .cCall) : markPart3 a ≠ z:=by
  rcases hz with rfl | rfl | rfl | rfl
  · unfold markPart3; repeat (apply cond_ne (by decide))
    decide
  · unfold markPart3; repeat (apply cond_ne (by decide))
    decide
  · unfold markPart3; repeat (apply cond_ne (by decide))
    decide
  · unfold markPart3; repeat (apply cond_ne (by decide))
    decide
private theorem mark_not_outside {p : Word}
    (hpc : 0x34fc ≤ p.toNat∧p.toNat ≤ 0x3b08) (h4 : p.toNat % 4=0) :
    mark p ≠ .out∧mark p ≠ .cA0∧mark p ≠ .cA1∧mark p ≠ .cCall:=by
  unfold mark; dsimp only
  cases h1 : decide (p.toNat < 0x3500)
  · simp only [cond_false]
    cases h2 : decide (0x3b08 < p.toNat)
    · simp only [cond_false]
      cases h3 : decide (0x3ad8 ≤ p.toNat)
      · simp only [cond_false]
        cases h4b : decide (p.toNat ≤ 0x35c4)
        · simp only [cond_false]
          cases h5 : decide (p.toNat ≤ 0x366c)
          · simp only [cond_false]
            exact ⟨markPart3_ne (Or.inl rfl),markPart3_ne (Or.inr (Or.inl rfl)),
              markPart3_ne (Or.inr (Or.inr (Or.inl rfl))),markPart3_ne (Or.inr (Or.inr (Or.inr rfl)))⟩
          · simp only [cond_true]
            exact ⟨markPart2_ne (Or.inl rfl),markPart2_ne (Or.inr (Or.inl rfl)),
              markPart2_ne (Or.inr (Or.inr (Or.inl rfl))),markPart2_ne (Or.inr (Or.inr (Or.inr rfl)))⟩
        · simp only [cond_true]
          exact ⟨markPart1_ne (Or.inl rfl),markPart1_ne (Or.inr (Or.inl rfl)),
            markPart1_ne (Or.inr (Or.inr (Or.inl rfl))),markPart1_ne (Or.inr (Or.inr (Or.inr rfl)))⟩
      · simp only [cond_true]; decide
    · simp only [decide_eq_true_eq] at h2; omega
  · simp only [decide_eq_true_eq] at h1
    have heq : (p.toNat == 0x34fc)=true:=beq_iff_eq.mpr (by omega)
    rw [heq]; simp only [cond_true]; decide
private theorem fetch_pc_mod4 {im : Image} {s : MachineState} {i : Instruction}
    (hf : fetch im s=some i) : s.pc.toNat % 4=0:=by
  unfold fetch at hf
  split at hf
  · next h=>omega
  · contradiction
private theorem store_outside_dec {u : MachineState} {k : StoreKind} {addr v a : Word}
    (hval : accessValid addr k.width=true) (hal : alignToDword a=a)
    (ha : a.toNat < 0xfbc0b0∨0xfbd680 ≤ a.toNat)
    (haddr : 0xfbc0b0 ≤ addr.toNat∧addr.toNat + k.width ≤ 0xfbd680) :
    ((k.write u addr v).setPC (u.pc + 4)).getMem a=u.getMem a:=by
  rw [MachineState.getMem_setPC]
  have h8 : a.toNat % 8=0:=by
    have:=congrArg BitVec.toNat hal; rw [alignToDword_toNat] at this; omega
  exact store_getMem_outside u k addr v a hval h8 (by
    rcases ha with hlo | hhi
    · right; have hk : 1 ≤ k.width := by cases k <;> decide
      omega
    · left; have hk : 1 ≤ k.width := by cases k <;> decide
      omega)
private theorem noStore_mem_eq {u t : MachineState}
    (hmem : (∀ a,t.getMem a=u.getMem a) ∨
      (∃ k rs1 rs2 off,noStore k rs1 off=true ∧
        accessValid (u.getReg rs1 + off) k.width=true ∧
        t=(k.write u (u.getReg rs1 + off) (u.getReg rs2)).setPC (u.pc + 4)) ∨
      (false=true ∧ ∃ ans,t=writeHash u ans)) (a : Word) :
    t.getMem a=u.getMem a:=by
  rcases hmem with h | ⟨_,_,_,_,hs,_,_⟩ | ⟨hf,_⟩
  · exact h a
  · simp [noStore] at hs
  · cases hf
end DecodeSafe
theorem decode_step_preserves (key sign : Image) (m : ShrincsGolf.Message)
   (pk : PublicKey) (sig : Bytes 2740) (h : Hash) {u t : MachineState} {layer : Nat}
   (hru : Reach h verifyImage (Data.start key sign m pk sig) u layer)
   (hpc : 0x34fc ≤ u.pc.toNat∧u.pc.toNat ≤ 0x3b08)
   (hstep : (∃ i,fetch verifyImage u=some i∧ordinaryStep u i=some t) ∨
     (fetch verifyImage u=some (.base .ECALL)∧u.getReg .x5=0 ∧
       hashArgumentsValid u=true∧t=writeHash u (h (hashInput u)))) :
   ∀ a : Word,alignToDword a=a→ (a.toNat < 0xfbc0b0∨0xfbd680 ≤ a.toNat)→
     t.getMem a=u.getMem a:=by
 intro a hal ha
 have hmod : u.pc.toNat % 4=0:=by
   rcases hstep with ⟨_,hf,_⟩ | ⟨hf,_,_,_⟩ <;> exact DecodeSafe.fetch_pc_mod4 hf
 have hnot:=DecodeSafe.mark_not_outside hpc hmod
 have hu:=DecodeSafe.holds key sign m pk sig h hru
 have hrdy:=reach_ready rfl (entry_pc (submitted (impl key sign verifyImage)) (m,pk,sig)) hru
 have act : (DecodeSafe.rule (DecodeSafe.mark u.pc)).holds u t (DecodeSafe.mark t.pc):=by
   rcases hstep with ⟨i,hf,ho⟩ | ⟨hf,hz,_,rfl⟩
   · exact MPlan.ordinary DecodeSafe.plan (MPlan.fetched DecodeSafe.plan DecodeSafe.checked hf) ho
   · exact MPlan.hashed DecodeSafe.plan (MPlan.fetched DecodeSafe.plan DecodeSafe.checked hf) hrdy hz _
 cases hq : DecodeSafe.mark u.pc <;>
   simp only [DecodeSafe.rule,hq,MRule.holds] at act hu
 · exact absurd hq hnot.1
 · exact absurd hq hnot.2.1
 · exact absurd hq hnot.2.2.1
 · exact absurd hq hnot.2.2.2
 · exact DecodeSafe.noStore_mem_eq act.2.2 a
 ·
   rcases act.2.2 with hs | ⟨k,rs1,rs2,off,hok,hval,rfl⟩ | ⟨hf,_⟩
   · exact hs a
   · simp only [DecodeSafe.spDecStore,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hok
     rcases hok with ⟨rfl,hoff⟩
     have hbd := DecodeSafe.mark_in_decBody (by rw [hq]; decide) (by rw [hq]; decide)
       (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
     have hsp:=sp_dec key sign m pk sig h hru (Or.inl hbd)
     have haddr : (u.getReg .x2 + off).toNat=0xfbc0b0 + off.toNat:=by
       rw [hsp,word,BitVec.toNat_add,BitVec.toNat_ofNat]; omega
     have hkw : k.width ≤ 8:=by cases k <;> decide
     exact DecodeSafe.store_outside_dec hval hal ha (by omega)
   · cases hf
 · exact act.2.2 a
 · exact act.2.2 a
 · exact act.2.2 a
 · exact DecodeSafe.noStore_mem_eq act.2.2 a
 · exact act.2.2 a
 · exact act.2.2 a
 · exact act.2.2 a
 ·
   rcases act.2.2 with hs | ⟨k,rs1,rs2,off,hok,hval,rfl⟩ | ⟨hf,_⟩
   · exact hs a
   · simp only [DecodeSafe.a7ZeroStore,Bool.and_eq_true,beq_iff_eq] at hok
     rcases hok with ⟨⟨rfl,rfl⟩,rfl⟩
     obtain ⟨_,_,k0,hk0,_,h17⟩:=hu
     have haddr : (u.getReg .x17 + 0).toNat=0xfbc15c + 4 * k0:=by
       rw [h17,word,BitVec.toNat_add,BitVec.toNat_ofNat]
       change ((0xfbc15c + 4 * k0) % 2 ^ 64 + 0) % 2 ^ 64=_; omega
     exact DecodeSafe.store_outside_dec hval hal ha (by change 0xfbc0b0 ≤ _∧_ + 4 ≤ _; omega)
   · cases hf
 · exact act.2.2 a
 · exact act.2.2 a
 · exact act.2.2 a
 · exact DecodeSafe.noStore_mem_eq act.2.2 a
 · exact act.2.2 a
 ·
   rcases act.2.2 with hs | ⟨k,rs1,rs2,off,hok,hval,rfl⟩ | ⟨hf,_⟩
   · exact hs a
   · simp only [DecodeSafe.spDecStore,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hok
     rcases hok with ⟨rfl,hoff⟩
     have hbd := DecodeSafe.mark_in_decBody (by rw [hq]; decide) (by rw [hq]; decide)
       (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
     have hsp:=sp_dec key sign m pk sig h hru (Or.inl hbd)
     have haddr : (u.getReg .x2 + off).toNat=0xfbc0b0 + off.toNat:=by
       rw [hsp,word,BitVec.toNat_add,BitVec.toNat_ofNat]; omega
     have hkw : k.width ≤ 8:=by cases k <;> decide
     exact DecodeSafe.store_outside_dec hval hal ha (by omega)
   · cases hf
 · exact act.2.2 a
 · exact act.2.2 a
 · exact act.2.2 a
 · exact DecodeSafe.noStore_mem_eq act.2.2 a
 · exact act.2.2 a
 · exact DecodeSafe.noStore_mem_eq act.2.2 a
 · exact act.2.2 a
 · exact DecodeSafe.noStore_mem_eq act.2.2 a
 · exact act.2.2 a
 · exact act.2.2 a
 · exact act.2.2 a
 ·
   rcases act.2.2 with hs | ⟨k,rs1,rs2,off,hok,hval,rfl⟩ | ⟨hf,_⟩
   · exact hs a
   · simp only [DecodeSafe.s4ZeroStore,Bool.and_eq_true,beq_iff_eq] at hok
     rcases hok with ⟨⟨rfl,rfl⟩,rfl⟩
     obtain ⟨_,_,j,hj1,hj2,h20⟩:=hu
     have haddr : (u.getReg .x20 + 0).toNat=0xfbc158 + 4 * j:=by
       rw [h20,word,BitVec.toNat_add,BitVec.toNat_ofNat]
       change ((0xfbc158 + 4 * j) % 2 ^ 64 + 0) % 2 ^ 64=_; omega
     exact DecodeSafe.store_outside_dec hval hal ha (by change 0xfbc0b0 ≤ _∧_ + 4 ≤ _; omega)
   · cases hf
 · exact act.2.2 a
 · exact DecodeSafe.noStore_mem_eq act.2.2 a
 · exact act.2.2 a
 · exact DecodeSafe.noStore_mem_eq act.2.2 a
 · exact act.2.2 a
 · exact DecodeSafe.noStore_mem_eq act.2.2 a
 · exact act.2.2 a
 ·
   rcases act.2.2 with hs | ⟨k,rs1,rs2,off,hok,hval,rfl⟩ | ⟨hf,_⟩
   · exact hs a
   · simp only [DecodeSafe.s7SbStore,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hok
     rcases hok with ⟨⟨rfl,rfl⟩,hoff⟩
     obtain ⟨k0,hb,h23⟩:=hu
     have hk0:=hb.2.1
     have haddr : (u.getReg .x23 + off).toNat=0xfbc0b4 + 4 * k0 + off.toNat:=by
       rw [h23,word,BitVec.toNat_add,BitVec.toNat_ofNat]; omega
     exact DecodeSafe.store_outside_dec hval hal ha (by change 0xfbc0b0 ≤ _∧_ + 1 ≤ _; omega)
   · cases hf
 · exact act.2.2 a
 · exact act.2.2 a
 · exact act.2.2 a
 ·
   rcases act.2.2 with hs | ⟨k,rs1,rs2,off,hok,hval,rfl⟩ | ⟨hf,_⟩
   · exact hs a
   · simp only [DecodeSafe.a3DecStore,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hok
     rcases hok with ⟨rfl,hlo,hhi⟩
     have h13:=hu.2.2.2.1
     have haddr : (u.getReg .x13 + off).toNat=0xfbd0c0 + off.toNat:=by
       rw [h13,word,BitVec.toNat_add,BitVec.toNat_ofNat]; omega
     have hkw : k.width ≤ 8:=by cases k <;> decide
     exact DecodeSafe.store_outside_dec hval hal ha (by omega)
   · cases hf
 · exact act.2.2 a
 · exact DecodeSafe.noStore_mem_eq act.2.2 a
 · exact act.2.2 a
 ·
   rcases act.2.2 with hs | ⟨k,rs1,rs2,off,hok,hval,rfl⟩ | ⟨hf,_⟩
   · exact hs a
   · simp only [DecodeSafe.t3SbStore,Bool.and_eq_true,beq_iff_eq] at hok
     rcases hok with ⟨⟨rfl,rfl⟩,rfl⟩
     obtain ⟨_,_,k0,hk0,h28⟩:=hu
     have haddr : (u.getReg .x28 + 0).toNat=0xfbd2d0 + k0:=by
       rw [h28,word,BitVec.toNat_add,BitVec.toNat_ofNat]
       change ((0xfbd2d0 + k0) % 2 ^ 64 + 0) % 2 ^ 64=_; omega
     exact DecodeSafe.store_outside_dec hval hal ha (by change 0xfbc0b0 ≤ _∧_ + 1 ≤ _; omega)
   · cases hf
 · exact act.2.2 a
 · exact DecodeSafe.noStore_mem_eq act.2.2 a
 · exact act.2.2 a
 ·
   rcases act.2.2 with hs | ⟨k,rs1,rs2,off,hok,hval,rfl⟩ | ⟨hf,_⟩
   · exact hs a
   · simp only [DecodeSafe.a1InitStore,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hok
     rcases hok with ⟨⟨rfl,rfl⟩,rfl | rfl⟩
     · have haddr : (u.getReg .x11 + 0).toNat = 0xfbc450 := by rw [hu.2.1]; decide
       exact DecodeSafe.store_outside_dec hval hal ha (by change 0xfbc0b0 ≤ _∧_ + 8 ≤ _; omega)
     · have haddr : (u.getReg .x11 + 8).toNat = 0xfbc458 := by rw [hu.2.1]; decide
       exact DecodeSafe.store_outside_dec hval hal ha (by change 0xfbc0b0 ≤ _∧_ + 8 ≤ _; omega)
   · cases hf
 · exact act.2.2 a
 · exact act.2.2 a
 · exact DecodeSafe.noStore_mem_eq act.2.2 a
 · exact act.2.2 a
 · exact DecodeSafe.noStore_mem_eq act.2.2 a
 ·
   rcases act.2.2 with hs | ⟨k,rs1,rs2,off,hok,hval,rfl⟩ | ⟨hf,_⟩
   · exact hs a
   · simp only [DecodeSafe.a1LoopStore,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hok
     obtain ⟨_,_,_,_,k0,hk0,_,h11⟩:=hu
     rcases hok with ⟨⟨rfl,rfl⟩,(rfl | rfl) | rfl⟩
     · have haddr : (u.getReg .x11 + 0).toNat=0xfbc470 + 24 * k0:=by
         rw [h11,word,BitVec.toNat_add,BitVec.toNat_ofNat]
         change ((0xfbc470 + 24 * k0) % 2 ^ 64 + 0) % 2 ^ 64=_; omega
       exact DecodeSafe.store_outside_dec hval hal ha (by change 0xfbc0b0 ≤ _∧_ + 8 ≤ _; omega)
     · have haddr : (u.getReg .x11 + signExtend12 (BitVec.ofNat 12 (4096 - 8))).toNat =
           0xfbc468 + 24 * k0:=by
         rw [h11,word,BitVec.toNat_add,BitVec.toNat_ofNat,
           show (signExtend12 (BitVec.ofNat 12 (4096 - 8))).toNat=2 ^ 64 - 8 by decide]; omega
       exact DecodeSafe.store_outside_dec hval hal ha (by change 0xfbc0b0 ≤ _∧_ + 8 ≤ _; omega)
     · have haddr : (u.getReg .x11 + signExtend12 (BitVec.ofNat 12 (4096 - 16))).toNat =
           0xfbc460 + 24 * k0:=by
         rw [h11,word,BitVec.toNat_add,BitVec.toNat_ofNat,
           show (signExtend12 (BitVec.ofNat 12 (4096 - 16))).toNat=2 ^ 64 - 16 by decide]; omega
       exact DecodeSafe.store_outside_dec hval hal ha (by change 0xfbc0b0 ≤ _∧_ + 8 ≤ _; omega)
   · cases hf
 · exact act.2.2 a
 · exact act.2.2 a
 · exact DecodeSafe.noStore_mem_eq act.2.2 a
 · exact act.2.2 a
 · exact DecodeSafe.noStore_mem_eq act.2.2 a
 · exact act.2.2 a
 · exact act.2.2 a
 · exact act.2.2 a
 ·
   rcases act.2.2 with hs | ⟨k,rs1,rs2,off,hok,hval,rfl⟩ | ⟨hf,_⟩
   · exact hs a
   · simp only [DecodeSafe.a2ZeroStore,Bool.and_eq_true,beq_iff_eq] at hok
     rcases hok with ⟨⟨rfl,rfl⟩,rfl⟩
     obtain ⟨_,_,k0,hk0,_,h12⟩:=hu
     have haddr : (u.getReg .x12 + 0).toNat=0xfbd0c0 + 8 * k0:=by
       rw [h12,word,BitVec.toNat_add,BitVec.toNat_ofNat]
       change ((0xfbd0c0 + 8 * k0) % 2 ^ 64 + 0) % 2 ^ 64=_; omega
     exact DecodeSafe.store_outside_dec hval hal ha (by change 0xfbc0b0 ≤ _∧_ + 8 ≤ _; omega)
   · cases hf
 · exact act.2.2 a
 · exact act.2.2 a
 · exact act.2.2 a
 ·
   rcases act.2.2 with hs | ⟨k,rs1,rs2,off,hok,hval,rfl⟩ | ⟨hf,_⟩
   · exact hs a
   · simp only [DecodeSafe.a3DecStore,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hok
     rcases hok with ⟨rfl,hlo,hhi⟩
     have haddr : (u.getReg .x13 + off).toNat=0xfbd0c0 + off.toNat:=by
       rw [hu,word,BitVec.toNat_add,BitVec.toNat_ofNat]; omega
     have hkw : k.width ≤ 8:=by cases k <;> decide
     exact DecodeSafe.store_outside_dec hval hal ha (by omega)
   · cases hf
 · exact DecodeSafe.noStore_mem_eq act.2.2 a
end A156.EntryReads
end
section
namespace A156.EntryReads
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter A156.Yukon
open A156.Clock A156.Clock.Ratio A156.Clock.Local A156.Clock.Local.Data
open ShrincsGolfCandidate.M167_2832.Machine.Rv
namespace NonLayerSafe
inductive Tag
 | out
 | pro0 | proStore | proPost
 | noMem
 | early
 | ecA2 | ecPost
 | mid | lpStore | ownerEc
 | tail
 deriving DecidableEq,Repr
private def isOwnerEc (a : Nat) : Bool :=
 a == 0x1c78 || a == 0x1edc || a == 0x1fb8 ||
 a == 0x2094 || a == 0x21a4 || a == 0x226c || a == 0x234c || a == 0x23f8 || a == 0x25b4
def mark (p : Word) : Tag :=
 let a:=p.toNat
 bif (0x26cc ≤ a && a ≤ 0x3364) || 0x34fc ≤ a then .out
 else bif a < 0x1014 then .pro0
 else bif a ≤ 0x1044 then .proStore
 else bif a < 0x1050 then .proPost
 else bif a < 0x10b4 then .noMem
 else bif a == 0x1248 || a == 0x33c4 then .ecA2
 else bif a == 0x124c || a == 0x1250 || a == 0x33c8 || a == 0x33cc then .ecPost
 else bif a < 0x14e0 then .early
 else bif a == 0x1670 then .lpStore
 else bif isOwnerEc a then .ownerEc
 else bif a ≤ 0x33d8 then .mid
 else .tail
private def noStore (_ : StoreKind) (_ : Reg) (_ : Word) : Bool:=false
private def allStore (_ : StoreKind) (_ : Reg) (_ : Word) : Bool:=true
private def proSpStore (_ : StoreKind) (rs1 : Reg) (off : Word) : Bool :=
 rs1 == .x2 && (0x788 ≤ off.toNat && off.toNat ≤ 0x7e8)
private def mainSpStore (_ : StoreKind) (rs1 : Reg) (off : Word) : Bool :=
 rs1 == .x2 && off.toNat < 0x7f0
private def midStore (_ : StoreKind) (rs1 : Reg) (off : Word) : Bool :=
 (rs1 == .x2 && off.toNat < 0x7f0) || (rs1 == .x13 && off.toNat ≤ 0x290)
private def a7HalfStore (k : StoreKind) (rs1 : Reg) (off : Word) : Bool :=
 k == .h && rs1 == .x17 && off == 0
def rule : Tag→ MRule Tag
 | .out => .pass [] allStore true [.out,.noMem,.mid,.tail]
 | .pro0 => .pass [] noStore false [.pro0,.proStore]
 | .proStore => .pass [] proSpStore false [.proStore,.proPost]
 | .proPost => .pass [] noStore false [.proPost,.noMem]
 | .noMem => .pass [] noStore false [.noMem,.pro0,.early,.out]
 | .early => .pass [] mainSpStore false [.early,.ecA2,.mid,.noMem]
 | .ecA2 => .alu .x12 .add (.reg .x2) (.imm (signExtend12 (BitVec.ofNat 12 0x1a0))) .ecPost
 | .ecPost => .pass [.x12] noStore true [.ecPost,.early,.mid]
 | .mid => .pass [] midStore false [.mid,.lpStore,.ownerEc,.ecA2,.tail,.out,.noMem]
 | .lpStore => .pass [] a7HalfStore false [.mid]
 | .ownerEc => .pass [] noStore true [.mid]
 | .tail => .pass [] mainSpStore false [.tail,.noMem]
def plan : MPlan Tag:=⟨mark,rule⟩
theorem checked : plan.scan 4096 verifyImage.code=true:=by decide +kernel
private theorem cond_ne {α : Type} {b : Bool} {x y z : α}
    (hx : x ≠ z) (hy : y ≠ z) : cond b x y ≠ z:=by
  cases b <;> assumption
private theorem mark_ecA2 {p : Word} (h : mark p = .ecA2) : p.toNat=0x1248∨p.toNat=0x33c4:=by
  unfold mark at h; dsimp only at h
  cases h1 : (decide (0x26cc ≤ p.toNat) && decide (p.toNat ≤ 0x3364)) || decide (0x34fc ≤ p.toNat) <;> rw [h1] at h
  · cases h2 : decide (p.toNat < 0x1014) <;> rw [h2] at h
    · cases h3 : decide (p.toNat ≤ 0x1044) <;> rw [h3] at h
      · cases h4 : decide (p.toNat < 0x1050) <;> rw [h4] at h
        · cases h5 : decide (p.toNat < 0x10b4) <;> rw [h5] at h
          · cases h6 : (p.toNat == 0x1248) || (p.toNat == 0x33c4) <;> rw [h6] at h
            · exfalso; revert h; simp only [cond_false]; (repeat (apply cond_ne (by decide))); decide
            · simp only [Bool.or_eq_true,beq_iff_eq] at h6; exact h6
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h
private theorem mark_proStore {p : Word} (h : mark p = .proStore) : 0x1014 ≤ p.toNat∧p.toNat ≤ 0x1044:=by
  unfold mark at h; dsimp only at h
  cases h1 : (decide (0x26cc ≤ p.toNat) && decide (p.toNat ≤ 0x3364)) || decide (0x34fc ≤ p.toNat) <;> rw [h1] at h
  · cases h2 : decide (p.toNat < 0x1014) <;> rw [h2] at h
    · cases h3 : decide (p.toNat ≤ 0x1044) <;> rw [h3] at h
      · exfalso; revert h; simp only [cond_false]; (repeat (apply cond_ne (by decide))); decide
      · simp only [decide_eq_false_iff_not,decide_eq_true_eq] at h2 h3; omega
    · cases h
  · cases h
private theorem mark_early {p : Word} (h : mark p = .early) : 0x10b4 ≤ p.toNat∧p.toNat ≤ 0x34fc:=by
  unfold mark at h; dsimp only at h
  cases h1 : (decide (0x26cc ≤ p.toNat) && decide (p.toNat ≤ 0x3364)) || decide (0x34fc ≤ p.toNat) <;> rw [h1] at h
  · cases h2 : decide (p.toNat < 0x1014) <;> rw [h2] at h
    · cases h3 : decide (p.toNat ≤ 0x1044) <;> rw [h3] at h
      · cases h4 : decide (p.toNat < 0x1050) <;> rw [h4] at h
        · cases h5 : decide (p.toNat < 0x10b4) <;> rw [h5] at h
          · cases h6 : (p.toNat == 0x1248) || (p.toNat == 0x33c4) <;> rw [h6] at h
            · cases h7 : (p.toNat == 0x124c) || (p.toNat == 0x1250) || (p.toNat == 0x33c8) || (p.toNat == 0x33cc) <;> rw [h7] at h
              · cases h8 : decide (p.toNat < 0x14e0) <;> rw [h8] at h
                · exfalso; revert h; simp only [cond_false]; (repeat (apply cond_ne (by decide))); decide
                · simp only [decide_eq_false_iff_not,decide_eq_true_eq] at h5 h8; omega
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h
private theorem mark_mid {p : Word} (h : mark p = .mid) : 0x14e0 ≤ p.toNat∧p.toNat ≤ 0x33d8:=by
  unfold mark at h; dsimp only at h
  cases h1 : (decide (0x26cc ≤ p.toNat) && decide (p.toNat ≤ 0x3364)) || decide (0x34fc ≤ p.toNat) <;> rw [h1] at h
  · cases h2 : decide (p.toNat < 0x1014) <;> rw [h2] at h
    · cases h3 : decide (p.toNat ≤ 0x1044) <;> rw [h3] at h
      · cases h4 : decide (p.toNat < 0x1050) <;> rw [h4] at h
        · cases h5 : decide (p.toNat < 0x10b4) <;> rw [h5] at h
          · cases h6 : (p.toNat == 0x1248) || (p.toNat == 0x33c4) <;> rw [h6] at h
            · cases h7 : (p.toNat == 0x124c) || (p.toNat == 0x1250) || (p.toNat == 0x33c8) || (p.toNat == 0x33cc) <;> rw [h7] at h
              · cases h8 : decide (p.toNat < 0x14e0) <;> rw [h8] at h
                · cases h9 : (p.toNat == 0x1670) <;> rw [h9] at h
                  · cases h10 : isOwnerEc p.toNat <;> rw [h10] at h
                    · cases h11 : decide (p.toNat ≤ 0x33d8) <;> rw [h11] at h
                      · cases h
                      · simp only [decide_eq_false_iff_not,decide_eq_true_eq] at h8 h11; omega
                    · cases h
                  · cases h
                · cases h
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h
private theorem mark_tail {p : Word} (h : mark p = .tail) : 0x10b4 ≤ p.toNat∧p.toNat ≤ 0x34fc:=by
  unfold mark at h; dsimp only at h
  cases h1 : (decide (0x26cc ≤ p.toNat) && decide (p.toNat ≤ 0x3364)) || decide (0x34fc ≤ p.toNat) <;> rw [h1] at h
  · simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not] at h1
    cases h2 : decide (p.toNat < 0x1014) <;> rw [h2] at h
    · cases h3 : decide (p.toNat ≤ 0x1044) <;> rw [h3] at h
      · cases h4 : decide (p.toNat < 0x1050) <;> rw [h4] at h
        · cases h5 : decide (p.toNat < 0x10b4) <;> rw [h5] at h
          · simp only [decide_eq_false_iff_not] at h5; omega
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h
private theorem mark_lpStore {p : Word} (h : mark p = .lpStore) : p=word 0x1670:=by
  unfold mark at h; dsimp only at h
  cases h1 : (decide (0x26cc ≤ p.toNat) && decide (p.toNat ≤ 0x3364)) || decide (0x34fc ≤ p.toNat) <;> rw [h1] at h
  · cases h2 : decide (p.toNat < 0x1014) <;> rw [h2] at h
    · cases h3 : decide (p.toNat ≤ 0x1044) <;> rw [h3] at h
      · cases h4 : decide (p.toNat < 0x1050) <;> rw [h4] at h
        · cases h5 : decide (p.toNat < 0x10b4) <;> rw [h5] at h
          · cases h6 : (p.toNat == 0x1248) || (p.toNat == 0x33c4) <;> rw [h6] at h
            · cases h7 : (p.toNat == 0x124c) || (p.toNat == 0x1250) || (p.toNat == 0x33c8) || (p.toNat == 0x33cc) <;> rw [h7] at h
              · cases h8 : decide (p.toNat < 0x14e0) <;> rw [h8] at h
                · cases h9 : (p.toNat == 0x1670) <;> rw [h9] at h
                  · exfalso; revert h; simp only [cond_false]; (repeat (apply cond_ne (by decide))); decide
                  · exact BitVec.eq_of_toNat_eq (beq_iff_eq.mp h9)
                · cases h
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h
private theorem mark_ownerEc {p : Word} (h : mark p = .ownerEc) : isOwnerEc p.toNat=true:=by
  unfold mark at h; dsimp only at h
  cases h1 : (decide (0x26cc ≤ p.toNat) && decide (p.toNat ≤ 0x3364)) || decide (0x34fc ≤ p.toNat) <;> rw [h1] at h
  · cases h2 : decide (p.toNat < 0x1014) <;> rw [h2] at h
    · cases h3 : decide (p.toNat ≤ 0x1044) <;> rw [h3] at h
      · cases h4 : decide (p.toNat < 0x1050) <;> rw [h4] at h
        · cases h5 : decide (p.toNat < 0x10b4) <;> rw [h5] at h
          · cases h6 : (p.toNat == 0x1248) || (p.toNat == 0x33c4) <;> rw [h6] at h
            · cases h7 : (p.toNat == 0x124c) || (p.toNat == 0x1250) || (p.toNat == 0x33c8) || (p.toNat == 0x33cc) <;> rw [h7] at h
              · cases h8 : decide (p.toNat < 0x14e0) <;> rw [h8] at h
                · cases h9 : (p.toNat == 0x1670) <;> rw [h9] at h
                  · cases h10 : isOwnerEc p.toNat <;> rw [h10] at h
                    · exfalso; revert h; simp only [cond_false]; (repeat (apply cond_ne (by decide))); decide
                  · cases h
                · cases h
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h
private theorem mark_ne_out {p : Word}
    (hn1 : ¬(0x26cc ≤ p.toNat∧p.toNat ≤ 0x3364)) (hn2 : p.toNat < 0x34fc) :
    mark p ≠ .out:=by
  unfold mark; dsimp only
  have hf : ((decide (0x26cc ≤ p.toNat) && decide (p.toNat ≤ 0x3364)) || decide (0x34fc ≤ p.toNat))=false:=by
    simp only [Bool.or_eq_false_iff,Bool.and_eq_false_iff,decide_eq_false_iff_not]; omega
  rw [hf]; simp only [cond_false]
  repeat (apply cond_ne (by decide))
  decide
private theorem ownerEc_mark {p : Word} (h : isOwnerEc p.toNat=true) :
    OwnerSite.mark p = .ecPost:=by
  unfold isOwnerEc at h
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with (((((((h|h)|h)|h)|h)|h)|h)|h)|h <;>
    (unfold OwnerSite.mark; dsimp only; rw [h]; decide)
def inv : Tag→ MachineState→ Nat→ Prop
 | .ecPost,s,_=>s.getReg .x12=word 0xfbc3f0
 | _,_,_=>True
theorem holds (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2740)
   (h : Hash) {s : MachineState} {layer : Nat}
   (hr : Reach h verifyImage (Data.start key sign m pk sig) s layer) :
   inv (mark s.pc) s layer:=by
 have pc0 : (Data.start key sign m pk sig).pc=4096 :=
   entry_pc (submitted (impl key sign verifyImage)) (m,pk,sig)
 refine reach_mplan_inv plan checked inv rfl pc0 (by rw [pc0]; trivial) ?_ hr
 intro u t _ hru hu act
 dsimp only [plan] at hu act ⊢
 cases hq : mark u.pc <;>
   simp only [rule,hq,MRule.holds,List.mem_cons,List.not_mem_nil,or_false] at act hu
 case out=>rcases act.1 with hm | hm | hm | hm <;> (rw [hm]; trivial)
 case pro0=>rcases act.1 with hm | hm <;> (rw [hm]; trivial)
 case proStore=>rcases act.1 with hm | hm <;> (rw [hm]; trivial)
 case proPost=>rcases act.1 with hm | hm <;> (rw [hm]; trivial)
 case noMem=>rcases act.1 with hm | hm | hm | hm <;> (rw [hm]; trivial)
 case early=>rcases act.1 with hm | hm | hm | hm <;> (rw [hm]; trivial)
 case ecA2 =>
   rw [act.1]; dsimp only [inv]
   have hpc:=mark_ecA2 hq
   have hsp : u.getReg .x2=word 0xfbc250:=sp_main key sign m pk sig h hru (by omega)
   rw [act.2.1 .x12,if_pos rfl,Src.eval,Src.eval,hsp]; decide
 case ecPost =>
   rcases act.1 with hm | hm | hm
   · rw [hm]; exact (act.2.1 .x12 rfl).trans hu
   · rw [hm]; trivial
   · rw [hm]; trivial
 case mid=>rcases act.1 with hm | hm | hm | hm | hm | hm | hm <;> (rw [hm]; trivial)
 case lpStore=>rw [act.1]; trivial
 case ownerEc=>rw [act.1]; trivial
 case tail=>rcases act.1 with hm | hm <;> (rw [hm]; trivial)
private theorem store_outside_range {u : MachineState} {k : StoreKind} {addr v a : Word}
    (hval : accessValid addr k.width=true) (hal : alignToDword a=a)
    (ha : a.toNat < 0xfbc0b0∨0xfbd680 ≤ a.toNat)
    (haddr : 0xfbc0b0 ≤ addr.toNat∧addr.toNat + k.width ≤ 0xfbd680) :
    ((k.write u addr v).setPC (u.pc + 4)).getMem a=u.getMem a:=by
  rw [MachineState.getMem_setPC]
  have h8 : a.toNat % 8=0:=by
    have:=congrArg BitVec.toNat hal; rw [alignToDword_toNat] at this; omega
  exact store_getMem_outside u k addr v a hval h8 (by
    have hk : 1 ≤ k.width:=by cases k <;> decide
    rcases ha with hlo | hhi <;> omega)
private theorem noStore_mem_eq {u t : MachineState}
    (hmem : (∀ a,t.getMem a=u.getMem a) ∨
      (∃ k rs1 rs2 off,noStore k rs1 off=true ∧
        accessValid (u.getReg rs1 + off) k.width=true ∧
        t=(k.write u (u.getReg rs1 + off) (u.getReg rs2)).setPC (u.pc + 4)) ∨
      (false=true ∧ ∃ ans,t=writeHash u ans)) (a : Word) :
    t.getMem a=u.getMem a:=by
  rcases hmem with h | ⟨_,_,_,_,hs,_,_⟩ | ⟨hf,_⟩
  · exact h a
  · simp [noStore] at hs
  · cases hf
private theorem hash_outside_range {u : MachineState} {a : Word}
    (hal : alignToDword a=a) (ha : a.toNat < 0xfbc0b0∨0xfbd680 ≤ a.toNat)
    {dst : BitVec 256} (hlo : 0xfbc0b0 ≤ (u.getReg .x12).toNat)
    (hhi : (u.getReg .x12).toNat + 32 ≤ 0xfbd680) :
    (writeHash u dst).getMem a=u.getMem a:=by
  have h8 : a.toNat % 8=0:=by
    have:=congrArg BitVec.toNat hal; rw [alignToDword_toNat] at this; omega
  exact writeHash_getMem_outside u dst a (by omega) (by
    rcases ha with h1 | h2
    · left; omega
    · right; omega)
private def wingMap (p : Word) : Bool:=decide (0x3b08 < p.toNat)
private def wingRule : Bool→ MRule Bool
 | true => .pass [] noStore false [true,false]
 | false => .pass [] allStore true [true,false]
private def wingPlan : MPlan Bool:=⟨wingMap,wingRule⟩
private theorem wing_checked : wingPlan.scan 4096 verifyImage.code=true:=by decide +kernel
theorem wing_preserves (key sign : Image) (m : ShrincsGolf.Message)
   (pk : PublicKey) (sig : Bytes 2740) (h : Hash) {u t : MachineState} {layer : Nat}
   (hru : Reach h verifyImage (Data.start key sign m pk sig) u layer)
   (hhi : 0x3b08 < u.pc.toNat)
   (hstep : (∃ i,fetch verifyImage u=some i∧ordinaryStep u i=some t) ∨
     (fetch verifyImage u=some (.base .ECALL)∧u.getReg .x5=0 ∧
       hashArgumentsValid u=true∧t=writeHash u (h (hashInput u)))) :
   ∀ a : Word,t.getMem a=u.getMem a:=by
   have hrdy:=reach_ready rfl (entry_pc (submitted (impl key sign verifyImage)) (m,pk,sig)) hru
   have act : (wingRule (wingMap u.pc)).holds u t (wingMap t.pc):=by
     rcases hstep with ⟨i,hf,ho⟩ | ⟨hf,hz,_,rfl⟩
     · exact MPlan.ordinary wingPlan (MPlan.fetched wingPlan wing_checked hf) ho
     · exact MPlan.hashed wingPlan (MPlan.fetched wingPlan wing_checked hf) hrdy hz _
   have hm : wingMap u.pc=true:=decide_eq_true hhi
   simp only [hm,wingRule,MRule.holds] at act
   exact noStore_mem_eq act.2.2
end NonLayerSafe
theorem nonlayer_step_preserves (key sign : Image) (m : ShrincsGolf.Message)
   (pk : PublicKey) (sig : Bytes 2740) (h : Hash) {u t : MachineState} {layer : Nat}
   (hru : Reach h verifyImage (Data.start key sign m pk sig) u layer)
   (hout : ¬(0x26cc ≤ u.pc.toNat∧u.pc.toNat ≤ 0x3364))
   (hstep : (∃ i,fetch verifyImage u=some i∧ordinaryStep u i=some t) ∨
     (fetch verifyImage u=some (.base .ECALL)∧u.getReg .x5=0 ∧
       hashArgumentsValid u=true∧t=writeHash u (h (hashInput u)))) :
   ∀ a : Word,alignToDword a=a→ (a.toNat < 0xfbc0b0∨0xfbd680 ≤ a.toNat)→
     t.getMem a=u.getMem a:=by
 intro a hal ha
 by_cases hdec : 0x34fc ≤ u.pc.toNat
 · by_cases hhi : u.pc.toNat ≤ 0x3b08
   · exact decode_step_preserves key sign m pk sig h hru ⟨hdec,hhi⟩ hstep a hal ha
   · exact NonLayerSafe.wing_preserves key sign m pk sig h hru (by omega) hstep a
 · have hlt : u.pc.toNat < 0x34fc := by omega
   have hnot:=NonLayerSafe.mark_ne_out hout hlt
   have hu:=NonLayerSafe.holds key sign m pk sig h hru
   have hrdy:=reach_ready rfl (entry_pc (submitted (impl key sign verifyImage)) (m,pk,sig)) hru
   have act : (NonLayerSafe.rule (NonLayerSafe.mark u.pc)).holds u t (NonLayerSafe.mark t.pc):=by
     rcases hstep with ⟨i,hf,ho⟩ | ⟨hf,hz,_,rfl⟩
     · exact MPlan.ordinary NonLayerSafe.plan (MPlan.fetched NonLayerSafe.plan NonLayerSafe.checked hf) ho
     · exact MPlan.hashed NonLayerSafe.plan (MPlan.fetched NonLayerSafe.plan NonLayerSafe.checked hf) hrdy hz _
   cases hq : NonLayerSafe.mark u.pc <;>
     simp only [NonLayerSafe.rule,hq,MRule.holds] at act hu
   · exact absurd hq hnot
   · exact NonLayerSafe.noStore_mem_eq act.2.2 a
   ·
     rcases act.2.2 with hs | ⟨k,rs1,rs2,off,hok,hval,rfl⟩ | ⟨hf,_⟩
     · exact hs a
     · simp only [NonLayerSafe.proSpStore,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hok
       rcases hok with ⟨rfl,hlo,hhi⟩
       have hpc:=NonLayerSafe.mark_proStore hq
       have hsp : u.getReg .x2=word 0xfbce90:=by
         have h0:=SP.inv_holds key sign m pk sig h hru
         have hm : SP.mark u.pc = .mid1:=by
           unfold SP.mark; dsimp only
           rw [if_neg (by omega),if_pos hpc]
         rw [hm] at h0; exact h0
       have haddr : (u.getReg .x2 + off).toNat=0xfbce90 + off.toNat:=by
         rw [hsp,word,BitVec.toNat_add,BitVec.toNat_ofNat]; omega
       have hkw : k.width ≤ 8:=by cases k <;> decide
       exact NonLayerSafe.store_outside_range hval hal ha (by omega)
     · cases hf
   · exact NonLayerSafe.noStore_mem_eq act.2.2 a
   · exact NonLayerSafe.noStore_mem_eq act.2.2 a
   ·
     rcases act.2.2 with hs | ⟨k,rs1,rs2,off,hok,hval,rfl⟩ | ⟨hf,_⟩
     · exact hs a
     · simp only [NonLayerSafe.mainSpStore,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hok
       rcases hok with ⟨rfl,hoff⟩
       have hsp:=sp_main key sign m pk sig h hru (NonLayerSafe.mark_early hq)
       have haddr : (u.getReg .x2 + off).toNat=0xfbc250 + off.toNat:=by
         rw [hsp,word,BitVec.toNat_add,BitVec.toNat_ofNat]; omega
       have hkw : k.width ≤ 8:=by cases k <;> decide
       exact NonLayerSafe.store_outside_range hval hal ha (by omega)
     · cases hf
   · exact act.2.2 a
   ·
     rcases act.2.2 with hs | ⟨_,_,_,_,hok,_,_⟩ | ⟨_,ans,rfl⟩
     · exact hs a
     · simp [NonLayerSafe.noStore] at hok
     · exact NonLayerSafe.hash_outside_range hal ha (by rw [hu]; decide) (by rw [hu]; decide)
   ·
     rcases act.2.2 with hs | ⟨k,rs1,rs2,off,hok,hval,rfl⟩ | ⟨hf,_⟩
     · exact hs a
     · simp only [NonLayerSafe.midStore,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hok
       have hpc:=NonLayerSafe.mark_mid hq
       have hkw : k.width ≤ 8:=by cases k <;> decide
       rcases hok with ⟨rfl,hoff⟩ | ⟨rfl,hoff⟩
       · have hsp := sp_main key sign m pk sig h hru (by omega)
         have haddr : (u.getReg .x2 + off).toNat=0xfbc250 + off.toNat:=by
           rw [hsp,word,BitVec.toNat_add,BitVec.toNat_ofNat]; omega
         exact NonLayerSafe.store_outside_range hval hal ha (by omega)
       · have ha3:=a3_main key sign m pk sig h hru hpc
         have haddr : (u.getReg .x13 + off).toNat=0xfbd360 + off.toNat:=by
           rw [ha3,word,BitVec.toNat_add,BitVec.toNat_ofNat]; omega
         exact NonLayerSafe.store_outside_range hval hal ha (by omega)
     · cases hf
   ·
     rcases act.2.2 with hs | ⟨k,rs1,rs2,off,hok,hval,rfl⟩ | ⟨hf,_⟩
     · exact hs a
     · simp only [NonLayerSafe.a7HalfStore,Bool.and_eq_true,beq_iff_eq] at hok
       rcases hok with ⟨⟨rfl,rfl⟩,rfl⟩
       have hpc:=NonLayerSafe.mark_lpStore hq
       have ho:=OwnerSite.holds key sign m pk sig h hru
       rw [hpc] at ho
       obtain ⟨k0,hk0,_,h17,_,_⟩:=ho
       have haddr : (u.getReg .x17 + 0).toNat=0xfbc398 + 2 * k0:=by
         rw [h17,word,BitVec.toNat_add,BitVec.toNat_ofNat]
         change ((0xfbc398 + 2 * k0) % 2 ^ 64 + 0) % 2 ^ 64=_; omega
       exact NonLayerSafe.store_outside_range hval hal ha (by change 0xfbc0b0 ≤ _∧_ + 2 ≤ _; omega)
     · cases hf
   ·
     rcases act.2.2 with hs | ⟨_,_,_,_,hok,_,_⟩ | ⟨_,ans,rfl⟩
     · exact hs a
     · simp [NonLayerSafe.noStore] at hok
     · have ho:=OwnerSite.holds key sign m pk sig h hru
       rw [NonLayerSafe.ownerEc_mark (NonLayerSafe.mark_ownerEc hq)] at ho
       exact NonLayerSafe.hash_outside_range hal ha (by rw [ho.2]; decide) (by rw [ho.2]; decide)
   ·
     rcases act.2.2 with hs | ⟨k,rs1,rs2,off,hok,hval,rfl⟩ | ⟨hf,_⟩
     · exact hs a
     · simp only [NonLayerSafe.mainSpStore,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hok
       rcases hok with ⟨rfl,hoff⟩
       have hsp:=sp_main key sign m pk sig h hru (NonLayerSafe.mark_tail hq)
       have haddr : (u.getReg .x2 + off).toNat=0xfbc250 + off.toNat:=by
         rw [hsp,word,BitVec.toNat_add,BitVec.toNat_ofNat]; omega
       have hkw : k.width ≤ 8:=by cases k <;> decide
       exact NonLayerSafe.store_outside_range hval hal ha (by omega)
     · cases hf
end A156.EntryReads
end
section
namespace A156.Clock.Local.Layer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Ratio A156.DirectMeter
open A156.EntryReads A156.Clock.Local.Flow
def Room (s : MachineState) : Prop :=
 ∀ rs off,(s.pc.toNat,rs,off) ∈ dynamic→
  0xfbc2e0 ≤ (s.getReg rs + off).toNat∧(s.getReg rs + off).toNat < 0xfbd680
def Transition (h : Hash) (u t : MachineState) : Prop :=
 (∃ i,fetch verifyImage u=some i∧ordinaryStep u i=some t) ∨
  (fetch verifyImage u=some (.base .ECALL)∧u.getReg .x5=0 ∧
   hashArgumentsValid u=true∧t=writeHash u (h (hashInput u)))
def Safe (s t : MachineState) : Prop :=
 Keeps (mark s.pc) s t∧(Data.Records s→ Data.Records t)
theorem unmoved {s t : MachineState} (eq : ∀ a,t.getMem a=s.getMem a) :
    Safe s t :=
  ⟨fun _ _=>eq _,fun old l j hl hj=>(eq _).trans (old l j hl hj)⟩
theorem record_address (l j : Nat) (hl : l < 4) (hj : j < 6) :
   alignToDword (Data.address l j)=Data.address l j ∧
   0xfbd680 ≤ (Data.address l j).toNat :=
 (by decide +kernel : ∀ x : Fin 4, ∀ y : Fin 6,
   alignToDword (Data.address x.val y.val)=Data.address x.val y.val ∧
   0xfbd680 ≤ (Data.address x.val y.val).toNat) ⟨l,hl⟩ ⟨j,hj⟩
theorem stack_address (q : Tag) :
  ∀ off ∈ cells q,(stack + word off).toNat ≤ 0xfbc2d8:=by
 cases q <;> decide +kernel
theorem variable_clear {pc a : Word}
    (inBand : 0xfbc2e0 ≤ a.toNat∧a.toNat < 0xfbd680) : avoids pc a=true:=by
  rw [avoids,Bool.and_eq_true]
  refine ⟨decide_eq_true inBand.2,List.all_eq_true.mpr ?_⟩
  intro j mem
  apply decide_eq_true
  intro eq
  have he:=congrArg BitVec.toNat eq
  rw [alignToDword_toNat] at he
  have small:=stack_address (mark pc) j mem
  omega
theorem safe_store {s : MachineState} {a v : Word} {k : StoreKind}
    (valid : accessValid a k.width=true) (av : avoids s.pc a=true) :
    Safe s ((k.write s a v).setPC (s.pc + 4)):=by
  rw [avoids,Bool.and_eq_true,decide_eq_true_eq] at av
  constructor
  · intro off mem
    rw [MachineState.getMem_setPC]
    exact store_getMem_ne _ _ _ _ _ valid (of_decide_eq_true (List.all_eq_true.mp av.2 off mem))
  intro old l j hl hj
  rw [MachineState.getMem_setPC]
  refine (store_getMem_ne _ _ _ _ _ valid ?_).trans (old l j hl hj)
  intro heq
  have ge:=(record_address l j hl hj).2
  rw [heq,alignToDword_toNat] at ge
  omega
theorem safe_hash {s : MachineState}
    (range : 0xfbc3f0 ≤ (s.getReg .x12).toNat∧(s.getReg .x12).toNat + 32 ≤ 0xfbd680)
    (ans : BitVec 256) : Safe s (writeHash s ans):=by
  have valid : (s.getReg .x12).toNat + 32 ≤ 2^64:=by omega
  constructor
  · intro off mem
    exact writeHash_getMem_outside _ _ _ valid
      (Or.inl (lt_of_le_of_lt (stack_address _ _ mem) (lt_of_lt_of_le (by decide) range.1)))
  intro old l j hl hj
  exact (writeHash_getMem_outside _ _ _ valid
    (Or.inr (le_trans range.2 (record_address l j hl hj).2))).trans (old l j hl hj)
variable (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey)
  (sig : Bytes 2740) (h : Hash) {s t : MachineState} {l : Nat}
theorem protected_store
   (path : Reach h verifyImage (Data.start key sign m pk sig) s l)
   (room : Room s) {rs : Reg} {off : Word} (ok : storeOK s.pc rs off=true) :
   avoids s.pc (s.getReg rs + off)=true:=by
 unfold storeOK at ok
 split at ok
 · next hr =>
     rw [hr,sp_at_pc key sign m pk sig h path]
     exact ok
 split at ok
 · next hr =>
     simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
     rw [hr,a3_main key sign m pk sig h path ok.1]
     exact ok.2
 exact variable_clear (room rs off (of_decide_eq_true ok))
theorem safe_ordinary {i : Instruction}
    (path : Reach h verifyImage (Data.start key sign m pk sig) s l)
    (room : Room s)
    (normal : ordinaryStep s i=some t)
    (hc : plan.check s.pc i=true)
    (acts : action s.pc (classify i)=true) : Safe s t:=by
  have ex : ∃ u,classify i=some u:=by
    simp only [MPlan.check] at hc
    split at hc
    · contradiction
    split at hc
    · contradiction
    next u hu=>exact ⟨u,hu⟩
  obtain ⟨u,hu⟩:=ex
  rw [classify_sound hu] at normal
  rcases Classical.em (∃ k rs rt off,u = .store k rs rt off) with isStore|noStore
  · obtain ⟨k,rs,rt,off,rfl⟩:=isStore
    rw [hu,action] at acts
    simp only [Micro.exec] at normal
    split at normal
    · next hv =>
        cases Option.some.inj normal
        exact safe_store hv (protected_store key sign m pk sig h path room acts)
    contradiction
  exact unmoved (mem_preserved_nonstore u normal (fun k rs rt off he=>noStore ⟨k,rs,rt,off,he⟩))
theorem preserve {i : Instruction}
    (path : Reach h verifyImage (Data.start key sign m pk sig) s l)
    (room : Room s)
    (step : Transition h s t)
    (run : ordinaryStep s i=some t∨(i = .base .ECALL∧t=writeHash s (h (hashInput s))))
    (hc : plan.check s.pc i=true)
    (hw : writes s.pc i=true) : Safe s t:=by
  unfold writes at hw
  split at hw
  · obtain ⟨he,ha⟩:=Bool.and_eq_true_iff.mp hw
    rcases run with normal|⟨rfl,rfl⟩
    · exact safe_ordinary key sign m pk sig h path room normal hc ha
    simp only [ecallOK,decide_eq_true_eq,calls,List.mem_cons,List.not_mem_nil,or_false] at he
    exact safe_hash (layer_ecall_a2 key sign m pk sig h path he) _
  next outside =>
    constructor
    · intro off mem
      rw [of_decide_eq_true hw] at mem
      contradiction
    intro recd l j hl hj
    have ar:=record_address l j hl hj
    exact (nonlayer_step_preserves key sign m pk sig h path (fun h => outside (.inl h)) step _ ar.1
      (.inr ar.2)).trans (recd l j hl hj)
end A156.Clock.Local.Layer
end
section
namespace A156.Clock.Local.Layer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Ratio A156.DirectMeter
open A156.EntryReads A156.Clock.Local.Flow
def Invariant (s : MachineState) (l : Nat) : Prop:=Data.Records s∧hold (mark s.pc) l s
variable (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey)
  (sig : Bytes 2740) (h : Hash) {s t : MachineState} {l : Nat}
def StoreBound (key sign : Image) : Prop :=
 ∀ m pk sig h s l,Reach h verifyImage (Data.start key sign m pk sig) s l→ Room s
theorem push {i : Instruction}
    (path : Reach h verifyImage (Data.start key sign m pk sig) s l)
    (room : Room s) (ih : Invariant s l)
    (hf : fetch verifyImage s=some i) (hs : Transition h s t)
    (run : ordinaryStep s i=some t∨(i = .base .ECALL∧t=writeHash s (h (hashInput s))))
    (act : plan.check s.pc i=true→ (rule (mark s.pc)).holds s t (mark t.pc)) :
    Invariant t (follow l s):=by
  have hg:=Layer.fetched Layer.checked hf
  simp only [gate,Bool.and_eq_true,decide_eq_true_eq] at hg
  obtain ⟨⟨hp,hw⟩,pc,sp,w⟩:=hg
  obtain ⟨mem,table⟩:=preserve key sign m pk sig h path room hs run hp hw
  have aux : Aux (mark s.pc) s :=
    ⟨fun need=>(sp_at_pc key sign m pk sig h path).trans (sp need),
     fun mul=>(layer_regs key sign m pk sig h path (w mul)).2.1⟩
  have hop : shift (mark s.pc) l s=follow l s:=by simp only [shift,follow,pc]
  refine ⟨table ih.1,?_⟩
  rw [← hop]
  exact step _ ih.2 aux mem (act hp)
theorem layers (bound : StoreBound key sign)
  (path : Reach h verifyImage (Data.start key sign m pk sig) s l) :
  Invariant s l:=by
 have pc : (Data.start key sign m pk sig).pc=4096 :=
  entry_pc (submitted (impl key sign verifyImage)) (m,pk,sig)
 induction path with
 | init =>
  refine ⟨Data.initial_records key sign m pk sig,?_⟩
  rw [pc]
  rfl
 | ordinary prev hf ho ih =>
  apply push key sign m pk sig h prev (bound m pk sig h _ _ prev) ih hf
   (.inl ⟨_,hf,ho⟩) (.inl ho)
  exact fun hp=>plan.ordinary hp ho
 | hash prev hf hz hv ih =>
  apply push key sign m pk sig h prev (bound m pk sig h _ _ prev) ih hf
   (.inr ⟨hf,hz,hv,rfl⟩) (.inr ⟨rfl,rfl⟩)
  exact fun hp=>plan.hashed hp (reach_ready rfl pc prev) hz _
theorem owned (path : Reach h verifyImage (Data.start key sign m pk sig) s l)
  (pc : s.pc=0x25e4) : Owner s:=by
 have inv:=OwnerSite.holds key sign m pk sig h path
 rw [pc] at inv
 have v : 4 ≤ (s.getWord32 (word 0xfbc32c)).toNat ∧
   (s.getWord32 (word 0xfbc32c)).toNat ≤ 6:=inv.1
 refine ⟨⟨(s.getWord32 (word 0xfbc32c)).toNat - 4,by omega⟩,?_⟩
 apply BitVec.eq_of_toNat_eq
 change (s.getWord32 (word 0xfbc32c)).toNat =
  (BitVec.ofNat 32 (4 + ((s.getWord32 (word 0xfbc32c)).toNat-4))).toNat
 rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
 omega
end A156.Clock.Local.Layer
end
section
namespace A156.Clock.Local.Layer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Ratio A156.DirectMeter
open A156.EntryReads A156.Clock.Local.Flow
variable (key sign : Image)
theorem frame (bound : StoreBound key sign)
   (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2740) (h : Hash)
   {s : MachineState} {l : Nat}
   (path : Reach h verifyImage (Data.start key sign m pk sig) s l) : Frame s l:=by
 obtain ⟨recData,h⟩:=layers key sign m pk sig h bound path
 constructor
 · intro pc
   exact ⟨sp_main key sign m pk sig _ path (by rw [pc];decide),owned key sign m pk sig _ path pc⟩
 · intro pc
   rw [pc,show mark 0x27c8 = .g5 from rfl,hold] at h
   exact ⟨h.2.2.2,h.1,recData⟩
 · intro pc
   rw [pc,show mark 0x295c = .g9 from rfl,hold] at h
   exact ⟨h.2.2.2.2,h.1,recData⟩
 · intro pc
   rw [pc,show mark 0x2a04 = .g10 from rfl,hold] at h
   exact ⟨h.2.2.2.2,h.1,recData⟩
 · intro pc
   rw [pc,show mark 0x2a9c = .g10 from rfl,hold] at h
   exact ⟨h.2.2.2.2,h.1,recData⟩
 · intro pc
   rw [pc,show mark 0x3098 = .g13 from rfl,hold] at h
   exact ⟨h.2.2.2.2,h.1,recData⟩
 · intro pc
   rw [pc,show mark 0x3274 = .m3274 from rfl,hold] at h
   exact ⟨sp_main key sign m pk sig _ path (by rw [pc];decide),h.2.2.1⟩
 · intro pc
   rw [pc,show mark 0x32ec = .m32ec from rfl,hold] at h
   exact ⟨sp_main key sign m pk sig _ path (by rw [pc];decide),h.2.2.1⟩
theorem frame_contract (bound : StoreBound key sign) :
  FrameContract (submitted (impl key sign verifyImage)):=by
 intro h x s l path
 obtain ⟨m,pk,sig⟩:=x
 exact frame key sign bound m pk sig h path
theorem local_contract (bound : StoreBound key sign) :
  ReadContract (submitted (impl key sign verifyImage)) :=
 contract rfl (fun h x s l path=>(frame_contract key sign bound h x s l path).observed)
end A156.Clock.Local.Layer
end


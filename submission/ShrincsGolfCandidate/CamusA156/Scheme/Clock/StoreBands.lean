-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.EntryContract
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.DirectMeter
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.EntryScan
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.LocalFlow
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
section
namespace A156.EntryReads
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter A156.Yukon
open A156.Clock A156.Clock.Ratio A156.Clock.Local A156.Clock.Local.Data
open ShrincsGolfCandidate.M167_2832.Machine.Rv
namespace IvyLayerStoreBands
inductive Tag
 | preOut | postOut
 | pInitT3 | pPre1 | pS6h | pS6l | pPre2 | pSd20
 | bHead | bSd88 | bMul | bAddS6 | bMid1 | bSd80
 | bMid2 | bLd80a | bMid3 | bLd88 | bIncT2 | bMid4 | bSd38 | bMid5
 | bLdDig | bShrA7 | bMid6 | bAddS8 | bShrS2 | bMid7 | bT6 | bSd60 | bMid8
 | u1T5 | u1S6 | u1Dec | u1Body | u1IncT5 | u1Sub | u1Br | u1End
 | u2Ld80 | u2W | u2Ld60 | u2AddS9 | u2Dec | u2Body | u2IncS9 | u2Sub | u2Br
 | fPre | fA0 | fMid1 | fShl | fShr | fMid2 | fZero | c1S6 | c1Jmp
 | c1Mul | c1Add | c1Store | c1IncS6 | c1IncT3 | c1Br | c1Work
 | c2Init1 | c2S6 | c2Jmp | c2Sub | c2Mul | c2Mid | c2Add | c2Store | c2IncS6 | c2Mid2 | c2Br | c2Work
 | tMid1 | tLd20 | tMid2 | tLd80 | tHt | tMid3 | tLd38 | tTail | tLi4 | tBr
 deriving DecidableEq,Repr
private def markL1 (a : Nat) : Tag :=
 bif a == 0x26cc then .pInitT3
 else bif a ≤ 0x2710 then .pPre1
 else bif a == 0x2714 then .pS6h
 else bif a == 0x2718 then .pS6l
 else bif a ≤ 0x2740 then .pPre2
 else bif a == 0x2744 then .pSd20
 else bif a ≤ 0x27b8 then .bHead
 else bif a == 0x27bc then .bSd88
 else bif a == 0x27c0 then .bMul
 else bif a == 0x27c4 then .bAddS6
 else bif a ≤ 0x27d4 then .bMid1
 else bif a == 0x27d8 then .bSd80
 else bif a ≤ 0x287c then .bMid2
 else bif a == 0x2880 then .bLd80a
 else bif a ≤ 0x2890 then .bMid3
 else bif a == 0x2894 then .bLd88
 else bif a == 0x2898 then .bIncT2
 else bif a ≤ 0x2950 then .bMid4
 else bif a == 0x2954 then .bSd38
 else .bMid5
private def markL2 (a : Nat) : Tag :=
 bif a == 0x295c then .bLdDig
 else bif a == 0x2960 then .bShrA7
 else bif a ≤ 0x29a0 then .bMid6
 else bif a == 0x29a4 then .bAddS8
 else bif a == 0x29a8 then .bShrS2
 else bif a ≤ 0x29f4 then .bMid7
 else bif a == 0x29f8 then .bT6
 else bif a == 0x29fc then .bSd60
 else bif a ≤ 0x2a04 then .bMid8
 else bif a == 0x2a08 then .u1T5
 else bif a == 0x2a0c then .u1S6
 else bif a == 0x2a10 then .u1Dec
 else bif a ≤ 0x2a80 then .u1Body
 else bif a == 0x2a84 then .u1IncT5
 else bif a == 0x2a88 then .u1Sub
 else bif a == 0x2a8c then .u1Br
 else bif a ≤ 0x2a94 then .u1End
 else bif a == 0x2a98 then .u2Ld80
 else bif a == 0x2a9c then .u2W
 else bif a == 0x2aa0 then .u2Ld60
 else bif a == 0x2aa4 then .u2AddS9
 else bif a == 0x2aa8 then .u2Dec
 else bif a ≤ 0x2b18 then .u2Body
 else bif a == 0x2b1c then .u2IncS9
 else bif a == 0x2b20 then .u2Sub
 else bif a == 0x2b24 then .u2Br
 else bif a ≤ 0x2b2c then .fPre
 else bif a == 0x2b30 then .fA0
 else bif a == 0x2b34 then .fMid1
 else bif a == 0x2b38 then .fShl
 else .fShr
private def markL3 (a : Nat) : Tag :=
 bif a < 0x2b70 then .fMid2
 else bif a ≤ 0x2b7c then .fZero
 else bif a ≤ 0x2b8c then .fMid2
 else bif a == 0x2b90 then .c1S6
 else bif a == 0x2b94 then .c1Jmp
 else bif a == 0x2b98 then .c1Mul
 else bif a == 0x2b9c then .c1Add
 else bif a ≤ 0x2ba8 then .c1Store
 else bif a == 0x2bac then .c1IncS6
 else bif a == 0x2bb0 then .c1IncT3
 else bif a == 0x2bb4 then .c1Br
 else bif a ≤ 0x2ca4 then .c1Work
 else bif a == 0x2ca8 then .c2Init1
 else bif a == 0x2cac then .c2S6
 else bif a == 0x2cb0 then .c2Jmp
 else bif a == 0x2cb4 then .c2Sub
 else bif a == 0x2cb8 then .c2Mul
 else bif a ≤ 0x2cc4 then .c2Mid
 else bif a == 0x2cc8 then .c2Add
 else bif a ≤ 0x2cd4 then .c2Store
 else bif a == 0x2cd8 then .c2IncS6
 else bif a ≤ 0x2ce0 then .c2Mid2
 else bif a == 0x2ce4 then .c2Br
 else .c2Work
private def markL4 (a : Nat) : Tag :=
 bif a ≤ 0x2fbc then .tMid1
 else bif a == 0x2fc0 then .tLd20
 else bif a ≤ 0x3090 then .tMid2
 else bif a == 0x3094 then .tLd80
 else bif a == 0x3098 then .tHt
 else bif a ≤ 0x3270 then .tMid3
 else bif a == 0x3274 then .tLd38
 else bif a == 0x3278 then .tTail
 else bif a ≤ 0x32e8 then .tMid3
 else bif a == 0x32ec then .tLd38
 else bif a ≤ 0x335c then .tTail
 else bif a == 0x3360 then .tLi4
 else .tBr
def mark (p : Word) : Tag :=
 let a:=p.toNat
 bif (0x3368 ≤ a && a ≤ 0x34f8) || (0x1070 ≤ a && a ≤ 0x10b0) || a == 0x1008 || a == 0x100c then .postOut
 else bif a < 0x26cc || 0x3364 < a then
  (bif 0x3b0c ≤ a && a < 0x3b5c then .c2Work else bif 0x3b5c ≤ a && a < 0x3bc8 then .tMid1 else bif 0x3bc8 ≤ a && a < 0x3c58 then .fMid2 else .preOut)
 else bif a ≤ 0x2958 then markL1 a
 else bif a ≤ 0x2b3c then markL2 a
 else bif a ≤ 0x2e20 then markL3 a
 else markL4 a
private def noStore (_ : StoreKind) (_ : Reg) (_ : Word) : Bool:=false
private def allStore (_ : StoreKind) (_ : Reg) (_ : Word) : Bool:=true
private def safeLayerStore (k : StoreKind) (rs1 : Reg) (off : Word) : Bool :=
 (k == .d && rs1 == .x2 &&
   (off == word 0x10 || off == word 0x18 || off == word 0x28 || off == word 0x30 ||
    off == word 0x40 || off == word 0x48 || off == word 0x50 || off == word 0x58 ||
    off == word 0x68 || off == word 0x70 || off == word 0x90 || off == word 0x98 ||
    off == word 0xa0)) ||
 (rs1 == .x13 &&
   (off.toNat ≤ 0x290 ||
    off == signExtend12 (BitVec.ofNat 12 (4096 - 8)) ||
    off == signExtend12 (BitVec.ofNat 12 (4096 - 16))))
private def u1Store (k : StoreKind) (rs1 : Reg) (off : Word) : Bool :=
 (k == .b && rs1 == .x30 && off == 0) || safeLayerStore k rs1 off
private def u2Store (k : StoreKind) (rs1 : Reg) (off : Word) : Bool :=
 (k == .b && rs1 == .x25 && off == 0) || safeLayerStore k rs1 off
private def a1ZeroStore (k : StoreKind) (rs1 : Reg) (off : Word) : Bool :=
 k == .d && rs1 == .x11 && (off == 0 || off == 8 || off == 16)
private def a5TripleStore (k : StoreKind) (rs1 : Reg) (off : Word) : Bool :=
 k == .d && rs1 == .x15 && (off == 0 || off == 8 || off == 16)
def rule : Tag→ MRule Tag
 | .preOut => .pass [] allStore true [.preOut,.postOut,.pInitT3]
 | .postOut => .pass [] allStore true [.postOut]
 | .pInitT3 => .alu .x28 .add (.reg .x0) (.imm 0) .pPre1
 | .pPre1 => .pass [.x28] safeLayerStore false [.pPre1,.pS6h]
 | .pS6h => .alu .x10 .add (.imm (luiVal (BitVec.ofNat 20 0xfbd))) (.imm 0) .pS6l
 | .pS6l => .alu .x22 .add (.reg .x10) (.imm (signExtend12 (BitVec.ofNat 12 0x768))) .pPre2
 | .pPre2 => .pass [.x22,.x28] safeLayerStore false [.pPre2,.pSd20]
 | .pSd20 => .store .d .x2 .x22 (word 0x20) .bHead
 | .bHead => .pass [.x22,.x28] safeLayerStore true [.bHead,.bSd88]
 | .bSd88 => .store .d .x2 .x28 (word 0x88) .bMul
 | .bMul => .alu .x10 .mul (.reg .x28) (.reg .x20) .bAddS6
 | .bAddS6 => .alu .x22 .add (.reg .x22) (.reg .x10) .bMid1
 | .bMid1 => .pass [.x22] safeLayerStore false [.bMid1,.bSd80]
 | .bSd80 => .store .d .x2 .x22 (word 0x80) .bMid2
 | .bMid2 => .pass [] safeLayerStore false [.bMid2,.bLd80a]
 | .bLd80a => .load .d .x30 .x2 (word 0x80) .bMid3
 | .bMid3 => .pass [.x30] safeLayerStore false [.bMid3,.bLd88,.postOut]
 | .bLd88 => .load .d .x17 .x2 (word 0x88) .bIncT2
 | .bIncT2 => .alu .x7 .add (.reg .x17) (.imm 1) .bMid4
 | .bMid4 => .pass [.x7,.x30] safeLayerStore false [.bMid4,.bSd38,.postOut]
 | .bSd38 => .store .d .x2 .x7 (word 0x38) .bMid5
 | .bMid5 => .pass [.x30] safeLayerStore false [.bLdDig]
 | .bLdDig => .load .wu .x24 .x30 (word 4) .bShrA7
 | .bShrA7 => .alu .x17 .srl (.reg .x24) (.imm 1) .bMid6
 | .bMid6 => .pass [.x17,.x24,.x30] safeLayerStore false [.bMid6,.bAddS8,.postOut]
 | .bAddS8 => .alu .x11 (.w .add) (.reg .x24) (.imm 1) .bShrS2
 | .bShrS2 => .alu .x18 (.w .srl) (.reg .x11) (.imm 1) .bMid7
 | .bMid7 => .pass [.x17,.x18,.x24,.x30] safeLayerStore false [.bMid7,.bT6]
 | .bT6 => .alu .x31 .add (.reg .x2) (.imm (signExtend12 (BitVec.ofNat 12 0xaa))) .bSd60
 | .bSd60 => .store .d .x2 .x18 (word 0x60) .bMid8
 | .bMid8 => .pass [.x17,.x18,.x24,.x30,.x31] safeLayerStore false [.bMid8,.u1T5,.u1End]
 | .u1T5 => .alu .x30 .add (.reg .x2) (.imm (signExtend12 (BitVec.ofNat 12 0xaa))) .u1S6
 | .u1S6 => .alu .x22 .add (.reg .x18) (.imm 0) .u1Dec
 | .u1Dec => .alu .x22 (.w .add) (.reg .x22) (.imm (signExtend12 (BitVec.ofNat 12 (4096 - 1)))) .u1Body
 | .u1Body => .pass [.x17,.x22,.x24,.x30,.x31] u1Store false [.u1Body,.u1IncT5,.postOut]
 | .u1IncT5 => .alu .x30 .add (.reg .x30) (.imm 1) .u1Sub
 | .u1Sub => .pass [.x17,.x22,.x24,.x30,.x31] noStore false [.u1Br]
 | .u1Br => .branch .ne .x22 .x0 .u1Dec .u1End
 | .u1End => .pass [.x17,.x24,.x31] noStore false [.u1End,.u2Ld80,.postOut]
 | .u2Ld80 => .load .d .x30 .x2 (word 0x80) .u2W
 | .u2W => .pass [.x17,.x24,.x30,.x31] noStore false [.u2Ld60]
 | .u2Ld60 => .load .d .x25 .x2 (word 0x60) .u2AddS9
 | .u2AddS9 => .alu .x25 .add (.reg .x31) (.reg .x25) .u2Dec
 | .u2Dec => .alu .x17 (.w .add) (.reg .x17) (.imm (signExtend12 (BitVec.ofNat 12 (4096 - 1)))) .u2Body
 | .u2Body => .pass [.x17,.x24,.x25] u2Store false [.u2Body,.u2IncS9,.postOut]
 | .u2IncS9 => .alu .x25 .add (.reg .x25) (.imm 1) .u2Sub
 | .u2Sub => .pass [.x17,.x24,.x25] noStore false [.u2Br]
 | .u2Br => .branch .ne .x17 .x0 .u2Dec .fPre
 | .fPre => .pass [.x24] noStore false [.fPre,.fA0,.postOut]
 | .fA0 => .alu .x10 (.w .add) (.reg .x24) (.imm (signExtend12 (BitVec.ofNat 12 (4096 - 7)))) .fMid1
 | .fMid1 => .pass [.x10,.x24] noStore false [.fShl]
 | .fShl => .alu .x12 .sll (.reg .x10) (.imm 0x20) .fShr
 | .fShr => .alu .x6 .srl (.reg .x12) (.imm 0x20) .fMid2
 | .fMid2 => .pass [.x6,.x24] noStore false [.fMid2,.fZero,.c1S6,.c2Init1,.postOut]
 | .fZero => .pass [.x6,.x24] a1ZeroStore false [.fZero,.fMid2]
 | .c1S6 => .alu .x22 .add (.reg .x0) (.imm 0) .c1Jmp
 | .c1Jmp => .pass [.x6,.x22,.x24] noStore false [.c1Work]
 | .c1Mul => .alu .x15 .mul (.reg .x22) (.reg .x27) .c1Add
 | .c1Add => .alu .x15 .add (.reg .x19) (.reg .x15) .c1Store
 | .c1Store => .pass [.x6,.x15,.x22,.x24] a5TripleStore false [.c1Store,.c1IncS6]
 | .c1IncS6 => .alu .x22 .add (.reg .x22) (.imm 1) .c1IncT3
 | .c1IncT3 => .pass [.x6,.x22,.x24] noStore false [.c1Br]
 | .c1Br => .branch .eq .x22 .x6 .c2Init1 .c1Work
 | .c1Work => .pass [.x6,.x22,.x24] safeLayerStore true [.c1Work,.c1Mul]
 | .c2Init1 => .pass [.x6,.x24] noStore false [.c2S6]
 | .c2S6 => .alu .x22 .add (.reg .x6) (.imm 0) .c2Jmp
 | .c2Jmp => .pass [.x6,.x22,.x24] noStore false [.c2Work]
 | .c2Sub => .alu .x15 .sub (.reg .x22) (.reg .x6) .c2Mul
 | .c2Mul => .alu .x15 .mul (.reg .x15) (.reg .x27) .c2Mid
 | .c2Mid => .pass [.x6,.x15,.x22,.x24] noStore false [.c2Mid,.c2Add]
 | .c2Add => .alu .x15 .add (.reg .x5) (.reg .x15) .c2Store
 | .c2Store => .pass [.x6,.x15,.x22,.x24] a5TripleStore false [.c2Store,.c2IncS6]
 | .c2IncS6 => .alu .x22 .add (.reg .x22) (.imm 1) .c2Mid2
 | .c2Mid2 => .pass [.x6,.x22,.x24] noStore false [.c2Mid2,.c2Br]
 | .c2Br => .branch .geu .x22 .x24 .tMid1 .c2Work
 | .c2Work => .pass [.x6,.x22,.x24] safeLayerStore true [.c2Work,.c2Sub]
 | .tMid1 => .pass [] safeLayerStore true [.tMid1,.tLd20]
 | .tLd20 => .load .d .x22 .x2 (word 0x20) .tMid2
 | .tMid2 => .pass [.x22] safeLayerStore true [.tMid2,.tLd80]
 | .tLd80 => .load .d .x10 .x2 (word 0x80) .tHt
 | .tHt => .pass [.x22] noStore false [.tMid3]
 | .tMid3 => .pass [.x22] safeLayerStore true [.tMid3,.tLd38]
 | .tLd38 => .load .d .x28 .x2 (word 0x38) .tTail
 | .tTail => .pass [.x22,.x28] safeLayerStore false [.tTail,.tLi4]
 | .tLi4 => .alu .x10 .add (.reg .x0) (.imm 4) .tBr
 | .tBr => .branch .ne .x28 .x10 .bHead .postOut
def plan : MPlan Tag:=⟨mark,rule⟩
theorem checked : plan.scan 4096 verifyImage.code=true:=by decide +kernel
private def layerEcallScan : Nat→ List (BitVec 32)→ Bool
 | _,[]=>true
 | a,w :: ws =>
  (if 0x26cc ≤ a∧a ≤ 0x3364 then
   match decodeInstruction w with
   | some (.base .ECALL) =>
    a == 0x27b8 || a == 0x2c64 || a == 0x2de0 || a == 0x2f54 || a == 0x306c || a == 0x313c
   | _=>true
  else true) && layerEcallScan (a + 4) ws
theorem ecall_scan_ok : layerEcallScan 4096 verifyImage.code=true:=by decide +kernel
private theorem layerEcallScan_at {ws : List (BitVec 32)} {a n : Nat} {w : BitVec 32}
    (hs : layerEcallScan a ws=true) (hg : ws[n]? = some w)
    (hd : decodeInstruction w=some (.base .ECALL))
    (hin : 0x26cc ≤ a + 4 * n∧a + 4 * n ≤ 0x3364) :
    let p:=a + 4 * n
    p=0x27b8∨p=0x2c64∨p=0x2de0∨p=0x2f54∨p=0x306c∨p=0x313c:=by
  induction ws generalizing a n with
  | nil=>simp at hg
  | cons u us ih =>
    simp only [layerEcallScan,Bool.and_eq_true] at hs
    cases n with
    | zero =>
      simp at hg; subst u
      have h1:=hs.1
      rw [if_pos (by omega),hd] at h1
      simp only [Bool.or_eq_true,beq_iff_eq] at h1
      rcases h1 with (((((h|h)|h)|h)|h)|h) <;> [exact Or.inl (by omega); exact Or.inr (Or.inl (by omega));
        exact Or.inr (Or.inr (Or.inl (by omega))); exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))));
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))]
    | succ n =>
      have h' := ih hs.2 hg (by omega)
      rwa [show a + 4 + 4 * n=a + 4 * (n + 1) by omega] at h'
private theorem ecall_in_layer_pcs {u : MachineState}
    (hf : fetch verifyImage u=some (.base .ECALL))
    (hin : 0x26cc ≤ u.pc.toNat∧u.pc.toNat ≤ 0x3364) :
    u.pc.toNat=0x27b8∨u.pc.toNat=0x2c64∨u.pc.toNat=0x2de0 ∨
    u.pc.toNat=0x2f54∨u.pc.toNat=0x306c∨u.pc.toNat=0x313c:=by
  unfold fetch at hf
  split at hf
  · next ha =>
    cases hg : verifyImage.code[(u.pc.toNat - 0x1000) / 4]? with
    | none=>rw [hg] at hf; contradiction
    | some w =>
      rw [hg] at hf
      have heq : 4096 + 4 * ((u.pc.toNat - 0x1000) / 4)=u.pc.toNat:=by omega
      have h0:=layerEcallScan_at ecall_scan_ok hg hf (by omega)
      simpa only [heq] using h0
  · contradiction
private theorem cond_ne {α : Type} {b : Bool} {x y z : α}
    (hx : x ≠ z) (hy : y ≠ z) : cond b x y ≠ z:=by
  cases b <;> assumption
private theorem markL1_ne_tBr (a : Nat) : markL1 a ≠ .tBr:=by
 unfold markL1; repeat (apply cond_ne (by decide))
 decide
private theorem markL2_ne_tBr (a : Nat) : markL2 a ≠ .tBr:=by
 unfold markL2; repeat (apply cond_ne (by decide))
 decide
private theorem markL3_ne_tBr (a : Nat) : markL3 a ≠ .tBr:=by
 unfold markL3; repeat (apply cond_ne (by decide))
 decide
private theorem markL1_ne_out (a : Nat) : markL1 a ≠ .preOut∧markL1 a ≠ .postOut:=by
 constructor <;> (unfold markL1; (repeat (apply cond_ne (by decide))); decide)
private theorem markL2_ne_out (a : Nat) : markL2 a ≠ .preOut∧markL2 a ≠ .postOut:=by
 constructor <;> (unfold markL2; (repeat (apply cond_ne (by decide))); decide)
private theorem markL3_ne_out (a : Nat) : markL3 a ≠ .preOut∧markL3 a ≠ .postOut:=by
 constructor <;> (unfold markL3; (repeat (apply cond_ne (by decide))); decide)
private theorem markL4_ne_out (a : Nat) : markL4 a ≠ .preOut∧markL4 a ≠ .postOut:=by
 constructor <;> (unfold markL4; (repeat (apply cond_ne (by decide))); decide)
private theorem mark_in_layer_low {p : Word} (h1 : mark p ≠ .preOut) (h2 : mark p ≠ .postOut) (hh : p.toNat ≤ 0x3b08) :
    0x26cc ≤ p.toNat∧p.toNat ≤ 0x3364:=by
  unfold mark at h1 h2; dsimp only at h1 h2
  cases ha : (decide (0x3368 ≤ p.toNat) && decide (p.toNat ≤ 0x34f8)) ||
             (decide (0x1070 ≤ p.toNat) && decide (p.toNat ≤ 0x10b0)) ||
             (p.toNat == 0x1008) || (p.toNat == 0x100c) <;> rw [ha] at h1 h2
  · cases hb : decide (p.toNat < 0x26cc) || decide (0x3364 < p.toNat) <;> rw [hb] at h1 h2
    · simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not] at hb; omega
    · simp [show ¬ 0x3b0c ≤ p.toNat by omega, show ¬ 0x3b5c ≤ p.toNat by omega, show ¬ 0x3bc8 ≤ p.toNat by omega] at h1
  · exact absurd rfl h2
private theorem mark_in_layer {p : Word} (h1 : mark p ≠ .preOut) (h2 : mark p ≠ .postOut)
    (h3 : mark p ≠ .c2Work) (h4 : mark p ≠ .tMid1) (h5 : mark p ≠ .fMid2) :
    0x26cc ≤ p.toNat∧p.toNat ≤ 0x3364:=by
  unfold mark at h1 h2 h3 h4 h5; dsimp only at h1 h2 h3 h4 h5
  cases ha : (decide (0x3368 ≤ p.toNat) && decide (p.toNat ≤ 0x34f8)) ||
             (decide (0x1070 ≤ p.toNat) && decide (p.toNat ≤ 0x10b0)) ||
             (p.toNat == 0x1008) || (p.toNat == 0x100c) <;> rw [ha] at h1 h2 h3 h4 h5
  · cases hb : decide (p.toNat < 0x26cc) || decide (0x3364 < p.toNat) <;> rw [hb] at h1 h2 h3 h4 h5
    · simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not] at hb; omega
    · cases hc : decide (0x3b0c ≤ p.toNat) && decide (p.toNat < 0x3b5c) <;> rw [hc] at h1 h3 h4 h5
      · cases hd : decide (0x3b5c ≤ p.toNat) && decide (p.toNat < 0x3bc8) <;> rw [hd] at h1 h4 h5
        · cases he : decide (0x3bc8 ≤ p.toNat) && decide (p.toNat < 0x3c58) <;> rw [he] at h1 h5
          · exact absurd rfl h1
          · exact absurd rfl h5
        · exact absurd rfl h4
      · exact absurd rfl h3
  · exact absurd rfl h2
private theorem mark_outside_layer {p : Word} (h : mark p = .preOut∨mark p = .postOut) :
    ¬(0x26cc ≤ p.toNat∧p.toNat ≤ 0x3364):=by
  intro hin
  unfold mark at h; dsimp only at h
  have ha : ((decide (0x3368 ≤ p.toNat) && decide (p.toNat ≤ 0x34f8)) ||
             (decide (0x1070 ≤ p.toNat) && decide (p.toNat ≤ 0x10b0)) ||
             (p.toNat == 0x1008) || (p.toNat == 0x100c))=false:=by
    simp only [Bool.or_eq_false_iff,Bool.and_eq_false_iff,decide_eq_false_iff_not,beq_eq_false_iff_ne]; omega
  have hb : (decide (p.toNat < 0x26cc) || decide (0x3364 < p.toNat))=false:=by
    simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not]; omega
  rw [ha,hb] at h; simp only [cond_false] at h
  cases hc : decide (p.toNat ≤ 0x2958) <;> rw [hc] at h
  · cases hd : decide (p.toNat ≤ 0x2b3c) <;> rw [hd] at h
    · cases he : decide (p.toNat ≤ 0x2e20) <;> rw [he] at h
      · simp only [cond_false] at h
        rcases h with h | h
        · exact (markL4_ne_out _).1 h
        · exact (markL4_ne_out _).2 h
      · simp only [cond_true] at h
        rcases h with h | h
        · exact (markL3_ne_out _).1 h
        · exact (markL3_ne_out _).2 h
    · simp only [cond_true] at h
      rcases h with h | h
      · exact (markL2_ne_out _).1 h
      · exact (markL2_ne_out _).2 h
  · simp only [cond_true] at h
    rcases h with h | h
    · exact (markL1_ne_out _).1 h
    · exact (markL1_ne_out _).2 h
private theorem mark_ne_tBr_pc {p : Word} (h : mark p ≠ .tBr) : p ≠ 0x3364:=by
  intro he; subst he; exact h rfl
private theorem mark_eq_tBr_pc {p : Word} (h : mark p = .tBr) (h4 : p.toNat % 4=0) : p=0x3364:=by
  have hin:=mark_in_layer (by rw [h]; decide) (by rw [h]; decide) (by rw [h]; decide) (by rw [h]; decide) (by rw [h]; decide)
  unfold mark at h; dsimp only at h
  have ha : ((decide (0x3368 ≤ p.toNat) && decide (p.toNat ≤ 0x34f8)) ||
             (decide (0x1070 ≤ p.toNat) && decide (p.toNat ≤ 0x10b0)) ||
             (p.toNat == 0x1008) || (p.toNat == 0x100c))=false:=by
    simp only [Bool.or_eq_false_iff,Bool.and_eq_false_iff,decide_eq_false_iff_not,beq_eq_false_iff_ne]; omega
  have hb : (decide (p.toNat < 0x26cc) || decide (0x3364 < p.toNat))=false:=by
    simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not]; omega
  rw [ha,hb] at h; simp only [cond_false] at h
  cases hc : decide (p.toNat ≤ 0x2958) <;> rw [hc] at h
  · cases hd : decide (p.toNat ≤ 0x2b3c) <;> rw [hd] at h
    · cases he : decide (p.toNat ≤ 0x2e20) <;> rw [he] at h
      · simp only [cond_false] at h
        unfold markL4 at h
        cases h1 : decide (p.toNat ≤ 0x2fbc) <;> rw [h1] at h
        · cases h2 : (p.toNat == 0x2fc0) <;> rw [h2] at h
          · cases h3 : decide (p.toNat ≤ 0x3090) <;> rw [h3] at h
            · cases h4b : (p.toNat == 0x3094) <;> rw [h4b] at h
              · cases h5 : (p.toNat == 0x3098) <;> rw [h5] at h
                · cases h6 : decide (p.toNat ≤ 0x3270) <;> rw [h6] at h
                  · cases h7 : (p.toNat == 0x3274) <;> rw [h7] at h
                    · cases h8 : (p.toNat == 0x3278) <;> rw [h8] at h
                      · cases h9 : decide (p.toNat ≤ 0x32e8) <;> rw [h9] at h
                        · cases h10 : (p.toNat == 0x32ec) <;> rw [h10] at h
                          · cases h11 : decide (p.toNat ≤ 0x335c) <;> rw [h11] at h
                            · cases h12 : (p.toNat == 0x3360) <;> rw [h12] at h
                              · simp only [decide_eq_false_iff_not,beq_eq_false_iff_ne] at h11 h12
                                exact BitVec.eq_of_toNat_eq (by change p.toNat=0x3364; omega)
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
          · cases h
        · cases h
      · exact absurd h (markL3_ne_tBr _)
    · exact absurd h (markL2_ne_tBr _)
  · exact absurd h (markL1_ne_tBr _)
private theorem markL1_ne_L3 (a : Nat) :
  markL1 a ≠ .fZero∧markL1 a ≠ .c1Mul∧markL1 a ≠ .c1Add∧markL1 a ≠ .c2Mul∧markL1 a ≠ .c2Add:=by
 refine ⟨?_,?_,?_,?_,?_⟩ <;> (unfold markL1; (repeat (apply cond_ne (by decide))); decide)
private theorem markL2_ne_L3 (a : Nat) :
  markL2 a ≠ .fZero∧markL2 a ≠ .c1Mul∧markL2 a ≠ .c1Add∧markL2 a ≠ .c2Mul∧markL2 a ≠ .c2Add:=by
 refine ⟨?_,?_,?_,?_,?_⟩ <;> (unfold markL2; (repeat (apply cond_ne (by decide))); decide)
private theorem markL4_ne_L3 (a : Nat) :
  markL4 a ≠ .fZero∧markL4 a ≠ .c1Mul∧markL4 a ≠ .c1Add∧markL4 a ≠ .c2Mul∧markL4 a ≠ .c2Add:=by
 refine ⟨?_,?_,?_,?_,?_⟩ <;> (unfold markL4; (repeat (apply cond_ne (by decide))); decide)
private theorem mark_in_L3 {p : Word}
    (h : mark p = .fZero∨mark p = .c1Mul∨mark p = .c1Add∨mark p = .c2Mul∨mark p = .c2Add) :
    0x2b3d ≤ p.toNat∧p.toNat ≤ 0x2e20∧mark p=markL3 p.toNat:=by
  have hin : 0x26cc ≤ p.toNat∧p.toNat ≤ 0x3364:=by
    apply mark_in_layer <;> (rcases h with h|h|h|h|h <;> rw [h] <;> decide)
  have hm : mark p=(bif decide (p.toNat ≤ 0x2958) then markL1 p.toNat
      else bif decide (p.toNat ≤ 0x2b3c) then markL2 p.toNat
      else bif decide (p.toNat ≤ 0x2e20) then markL3 p.toNat else markL4 p.toNat):=by
    unfold mark; dsimp only
    have ha : ((decide (0x3368 ≤ p.toNat) && decide (p.toNat ≤ 0x34f8)) ||
               (decide (0x1070 ≤ p.toNat) && decide (p.toNat ≤ 0x10b0)) ||
               (p.toNat == 0x1008) || (p.toNat == 0x100c))=false:=by
      simp only [Bool.or_eq_false_iff,Bool.and_eq_false_iff,decide_eq_false_iff_not,beq_eq_false_iff_ne]; omega
    have hb : (decide (p.toNat < 0x26cc) || decide (0x3364 < p.toNat))=false:=by
      simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not]; omega
    rw [ha,hb]; rfl
  cases hc : decide (p.toNat ≤ 0x2958)
  · cases hd : decide (p.toNat ≤ 0x2b3c)
    · cases he : decide (p.toNat ≤ 0x2e20)
      · rw [hc,hd,he] at hm; simp only [cond_false] at hm
        exfalso; rcases h with h|h|h|h|h
        · exact (markL4_ne_L3 _).1 (hm.symm.trans h)
        · exact (markL4_ne_L3 _).2.1 (hm.symm.trans h)
        · exact (markL4_ne_L3 _).2.2.1 (hm.symm.trans h)
        · exact (markL4_ne_L3 _).2.2.2.1 (hm.symm.trans h)
        · exact (markL4_ne_L3 _).2.2.2.2 (hm.symm.trans h)
      · rw [hc,hd,he] at hm; simp only [cond_false,cond_true] at hm
        simp only [decide_eq_false_iff_not,decide_eq_true_eq] at hd he
        exact ⟨by omega,he,hm⟩
    · rw [hc,hd] at hm; simp only [cond_false,cond_true] at hm
      exfalso; rcases h with h|h|h|h|h
      · exact (markL2_ne_L3 _).1 (hm.symm.trans h)
      · exact (markL2_ne_L3 _).2.1 (hm.symm.trans h)
      · exact (markL2_ne_L3 _).2.2.1 (hm.symm.trans h)
      · exact (markL2_ne_L3 _).2.2.2.1 (hm.symm.trans h)
      · exact (markL2_ne_L3 _).2.2.2.2 (hm.symm.trans h)
  · rw [hc] at hm; simp only [cond_true] at hm
    exfalso; rcases h with h|h|h|h|h
    · exact (markL1_ne_L3 _).1 (hm.symm.trans h)
    · exact (markL1_ne_L3 _).2.1 (hm.symm.trans h)
    · exact (markL1_ne_L3 _).2.2.1 (hm.symm.trans h)
    · exact (markL1_ne_L3 _).2.2.2.1 (hm.symm.trans h)
    · exact (markL1_ne_L3 _).2.2.2.2 (hm.symm.trans h)
private theorem mark_fZero_pc {p : Word} (h : mark p = .fZero) :
    0x2b70 ≤ p.toNat∧p.toNat ≤ 0x2b7c:=by
  have ⟨_,_,hm⟩:=mark_in_L3 (Or.inl h)
  rw [h] at hm; symm at hm; unfold markL3 at hm
  cases h1 : decide (p.toNat < 0x2b70) <;> rw [h1] at hm
  · cases h2 : decide (p.toNat ≤ 0x2b7c) <;> rw [h2] at hm
    · exfalso; revert hm; simp only [cond_false]; (repeat (apply cond_ne (by decide))); decide
    · simp only [decide_eq_false_iff_not,decide_eq_true_eq] at h1 h2; omega
  · cases hm
private theorem mark_c2Add_pc {p : Word} (h : mark p = .c2Add) : p=word 0x2cc8:=by
  have ⟨_,_,hm⟩:=mark_in_L3 (Or.inr (Or.inr (Or.inr (Or.inr h))))
  rw [h] at hm; symm at hm; unfold markL3 at hm
  by_cases he : (p.toNat == 0x2cc8)=true
  · exact BitVec.eq_of_toNat_eq (beq_iff_eq.mp he)
  · exfalso
    have hf : (p.toNat == 0x2cc8)=false:=Bool.eq_false_iff.mpr he
    rw [hf] at hm; revert hm; simp only [cond_false]
    (repeat (apply cond_ne (by decide))); decide
private theorem mark_bMul_ge {p : Word} (h : mark p = .bMul) : 0x2730 ≤ p.toNat∧p.toNat ≤ 0x3364:=by
  have hin:=mark_in_layer (by rw [h]; decide) (by rw [h]; decide) (by rw [h]; decide) (by rw [h]; decide) (by rw [h]; decide)
  by_cases hlo : 0x2730 ≤ p.toNat
  · exact ⟨hlo,hin.2⟩
  · exfalso
    unfold mark at h; dsimp only at h
    have ha : ((decide (0x3368 ≤ p.toNat) && decide (p.toNat ≤ 0x34f8)) ||
               (decide (0x1070 ≤ p.toNat) && decide (p.toNat ≤ 0x10b0)) ||
               (p.toNat == 0x1008) || (p.toNat == 0x100c))=false:=by
      simp only [Bool.or_eq_false_iff,Bool.and_eq_false_iff,decide_eq_false_iff_not,beq_eq_false_iff_ne]; omega
    have hb : (decide (p.toNat < 0x26cc) || decide (0x3364 < p.toNat))=false:=by
      simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not]; omega
    have hc : decide (p.toNat ≤ 0x2958)=true:=decide_eq_true (by omega)
    rw [ha,hb,hc] at h; simp only [cond_false,cond_true] at h
    unfold markL1 at h
    have hd : decide (p.toNat ≤ 0x2740)=true:=decide_eq_true (by omega)
    cases h1 : (p.toNat == 0x26cc) <;> rw [h1] at h
    · cases h2 : decide (p.toNat ≤ 0x2710) <;> rw [h2] at h
      · cases h3 : (p.toNat == 0x2714) <;> rw [h3] at h
        · cases h4 : (p.toNat == 0x2718) <;> rw [h4] at h
          · rw [hd] at h; cases h
          · cases h
        · cases h
      · cases h
    · cases h
def protectedAddr (a : Word) : Prop :=
 alignToDword a=a ∧
 (a=word 0xfbc270∨a=word 0xfbc288∨a=word 0xfbc2b0 ∨
  a=word 0xfbc2d0∨a=word 0xfbc2d8∨0xfbd680 ≤ a.toNat)
def Slot20 (s : MachineState) : Prop:=s.getMem (word 0xfbc270)=Data.address 0 0
def Slot88 (s : MachineState) (l : Nat) : Prop:=s.getMem (word 0xfbc2d8)=word l
def Slot80 (s : MachineState) (l : Nat) : Prop:=s.getMem (word 0xfbc2d0)=Data.address l 0
def Slot38 (s : MachineState) (l : Nat) : Prop:=s.getMem (word 0xfbc288)=word (l + 1)
def Slot60 (s : MachineState) : Prop:=s.getMem (word 0xfbc2b0)=word 11
private theorem records_of_prot {u t : MachineState} (hr : Data.Records u)
    (hp : ∀ a,protectedAddr a→ t.getMem a=u.getMem a) : Data.Records t:=by
  intro l j hl hj
  have hpa : protectedAddr (Data.address l j):=by
    have hal : ∀ i : Fin 4,∀ q : Fin 6,
        alignToDword (Data.address i.val q.val)=Data.address i.val q.val ∧
        0xfbd680 ≤ (Data.address i.val q.val).toNat:=by decide +kernel
    have h0:=hal ⟨l,hl⟩ ⟨j,hj⟩
    exact ⟨h0.1,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h0.2))))⟩
  rw [hp _ hpa]; exact hr l j hl hj
private theorem slot20_of_prot {u t : MachineState} (h : Slot20 u)
    (hp : ∀ a,protectedAddr a→ t.getMem a=u.getMem a) : Slot20 t:=by
  unfold Slot20; rw [hp _ ⟨by decide,Or.inl rfl⟩]; exact h
private theorem slot88_of_prot {u t : MachineState} {l : Nat} (h : Slot88 u l)
    (hp : ∀ a,protectedAddr a→ t.getMem a=u.getMem a) : Slot88 t l:=by
  unfold Slot88; rw [hp _ ⟨by decide,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩]; exact h
private theorem slot80_of_prot {u t : MachineState} {l : Nat} (h : Slot80 u l)
    (hp : ∀ a,protectedAddr a→ t.getMem a=u.getMem a) : Slot80 t l:=by
  unfold Slot80; rw [hp _ ⟨by decide,Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩]; exact h
private theorem slot38_of_prot {u t : MachineState} {l : Nat} (h : Slot38 u l)
    (hp : ∀ a,protectedAddr a→ t.getMem a=u.getMem a) : Slot38 t l:=by
  unfold Slot38; rw [hp _ ⟨by decide,Or.inr (Or.inl rfl)⟩]; exact h
private theorem slot60_of_prot {u t : MachineState} (h : Slot60 u)
    (hp : ∀ a,protectedAddr a→ t.getMem a=u.getMem a) : Slot60 t:=by
  unfold Slot60; rw [hp _ ⟨by decide,Or.inr (Or.inr (Or.inl rfl))⟩]; exact h
private theorem prot_of_all_mem {u t : MachineState} (h : ∀ a,t.getMem a=u.getMem a) :
    ∀ a,protectedAddr a→ t.getMem a=u.getMem a:=fun a _=>h a
private theorem prot_of_band_store {u : MachineState} {k : StoreKind} {addr v : Word}
    (hval : accessValid addr k.width=true)
    (hband : 0xfbc2e0 ≤ addr.toNat∧addr.toNat + k.width ≤ 0xfbd680) :
    ∀ a,protectedAddr a→ ((k.write u addr v).setPC (u.pc + 4)).getMem a=u.getMem a:=by
  intro a ⟨hal,hcase⟩
  rw [MachineState.getMem_setPC]
  have h8 : a.toNat % 8=0:=by
    have:=congrArg BitVec.toNat hal; rw [alignToDword_toNat] at this; omega
  have hkw : 1 ≤ k.width:=by cases k <;> decide
  exact store_getMem_outside u k addr v a hval h8 (by
    rcases hcase with rfl | rfl | rfl | rfl | rfl | hhi
    · right; change 0xfbc270 + 8 ≤ addr.toNat; omega
    · right; change 0xfbc288 + 8 ≤ addr.toNat; omega
    · right; change 0xfbc2b0 + 8 ≤ addr.toNat; omega
    · right; change 0xfbc2d0 + 8 ≤ addr.toNat; omega
    · right; change 0xfbc2d8 + 8 ≤ addr.toNat; omega
    · left; omega)
private theorem prot_of_safeLayerStore (key sign : Image) (m : ShrincsGolf.Message)
   (pk : PublicKey) (sig : Bytes 2740) (h : Hash) {u : MachineState} {layer : Nat}
   (hru : Reach h verifyImage (Data.start key sign m pk sig) u layer)
   (hin : 0x26cc ≤ u.pc.toNat∧u.pc.toNat ≤ 0x3364)
   {k : StoreKind} {rs1 : Reg} {off v : Word}
   (hok : safeLayerStore k rs1 off=true)
   (hval : accessValid (u.getReg rs1 + off) k.width=true) :
   ∀ a,protectedAddr a→ ((k.write u (u.getReg rs1 + off) v).setPC (u.pc + 4)).getMem a=u.getMem a:=by
 simp only [safeLayerStore,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hok
 rcases hok with ⟨⟨rfl,rfl⟩,hoff⟩ | ⟨rfl,hoff⟩
 · have hsp := sp_main key sign m pk sig h hru (by omega)
   intro a ⟨hal,hcase⟩
   rw [MachineState.getMem_setPC]
   have h8 : a.toNat % 8=0:=by
     have:=congrArg BitVec.toNat hal; rw [alignToDword_toNat] at this; omega
   have hne : u.getReg .x2 + off ≠ a:=by
     intro he; rw [hsp] at he
     rcases hcase with rfl | rfl | rfl | rfl | rfl | hhi
     · rcases hoff with (((((((((((rfl|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl <;> exact absurd he (by decide)
     · rcases hoff with (((((((((((rfl|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl <;> exact absurd he (by decide)
     · rcases hoff with (((((((((((rfl|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl <;> exact absurd he (by decide)
     · rcases hoff with (((((((((((rfl|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl <;> exact absurd he (by decide)
     · rcases hoff with (((((((((((rfl|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl <;> exact absurd he (by decide)
     · have hlt : (word 0xfbc250 + off).toNat < 0xfbd680:=by
         rcases hoff with (((((((((((rfl|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl <;> decide
       rw [he] at hlt; omega
   unfold StoreKind.write; exact MachineState.getMem_setMem_ne hne.symm
 · have ha3 := a3_main key sign m pk sig h hru (by omega)
   have hkw : k.width ≤ 8:=by cases k <;> decide
   have hband : 0xfbc2e0 ≤ (u.getReg .x13 + off).toNat∧(u.getReg .x13 + off).toNat + k.width ≤ 0xfbd680:=by
     rcases hoff with (hlo | rfl) | rfl
     · have haddr : (u.getReg .x13 + off).toNat=0xfbd360 + off.toNat:=by
         rw [ha3,word,BitVec.toNat_add,BitVec.toNat_ofNat]; omega
       omega
     · have haddr : (u.getReg .x13 + signExtend12 (BitVec.ofNat 12 (4096 - 8))).toNat=0xfbd358:=by
         rw [ha3]; decide
       omega
     · have haddr : (u.getReg .x13 + signExtend12 (BitVec.ofNat 12 (4096 - 16))).toNat=0xfbd350:=by
         rw [ha3]; decide
       omega
   exact prot_of_band_store hval hband
private theorem prot_of_layer_hash (key sign : Image) (m : ShrincsGolf.Message)
   (pk : PublicKey) (sig : Bytes 2740) (h : Hash) {u : MachineState} {layer : Nat}
   (hru : Reach h verifyImage (Data.start key sign m pk sig) u layer)
   (hin : 0x26cc ≤ u.pc.toNat∧u.pc.toNat ≤ 0x3364)
   (hf : fetch verifyImage u=some (.base .ECALL)) (ans : BitVec 256) :
   ∀ a,protectedAddr a→ (writeHash u ans).getMem a=u.getMem a:=by
 have ha2:=layer_ecall_a2 key sign m pk sig h hru (ecall_in_layer_pcs hf hin)
 intro a ⟨hal,hcase⟩
 have h8 : a.toNat % 8=0:=by
   have:=congrArg BitVec.toNat hal; rw [alignToDword_toNat] at this; omega
 exact writeHash_getMem_outside u ans a (by omega) (by
   rcases hcase with rfl | rfl | rfl | rfl | rfl | hhi
   · left; change 0xfbc270 < _; omega
   · left; change 0xfbc288 < _; omega
   · left; change 0xfbc2b0 < _; omega
   · left; change 0xfbc2d0 < _; omega
   · left; change 0xfbc2d8 < _; omega
   · right; omega)
private def PassMem (storeOk : StoreKind→ Reg→ Word→ Bool) (u t : MachineState) : Prop :=
 (∀ a,t.getMem a=u.getMem a) ∨
 (∃ k rs1 rs2 off,storeOk k rs1 off=true ∧
  accessValid (u.getReg rs1 + off) k.width=true ∧
  t=(k.write u (u.getReg rs1 + off) (u.getReg rs2)).setPC (u.pc + 4)) ∨
 (fetch verifyImage u=some (.base .ECALL) ∧ ∃ ans,t=writeHash u ans)
private theorem passMem_of_step {u t : MachineState} {live : List Reg}
    {storeOk : StoreKind→ Reg→ Word→ Bool} {ec : Bool} {dest : List Tag}
    (hrule : rule (mark u.pc) = .pass live storeOk ec dest)
    {ans : BitVec 256}
    (hstep : (∃ i,fetch verifyImage u=some i∧ordinaryStep u i=some t) ∨
      (fetch verifyImage u=some (.base .ECALL)∧u.getReg .x5=0 ∧
        hashArgumentsValid u=true∧t=writeHash u ans)) :
    PassMem storeOk u t:=by
  rcases hstep with ⟨i,hf,ho⟩ | ⟨hf,_,_,rfl⟩
  · have hc:=MPlan.fetched plan checked hf
    simp only [MPlan.check,plan,hrule] at hc
    split at hc
    · simp [ordinaryStep] at ho
    · cases hcl : classify i with
      | none=>rw [hcl] at hc; contradiction
      | some m =>
        rw [hcl] at hc
        simp only [MRule.valid,Bool.and_eq_true] at hc
        rw [classify_sound hcl] at ho
        cases hm : m with
        | store k rs1 rs2 off =>
          rw [hm] at ho hc
          simp only [Micro.exec] at ho
          split at ho
          · next hval =>
            cases Option.some.inj ho
            exact Or.inr (Or.inl ⟨k,rs1,rs2,off,hc.1.2,hval,rfl⟩)
          · contradiction
        | _ =>
          rw [hm] at ho
          exact Or.inl (mem_preserved_nonstore _ ho (by intro _ _ _ _ h; cases h))
  · exact Or.inr (Or.inr ⟨hf,ans,rfl⟩)
private theorem prot_of_safe_pass (key sign : Image) (m : ShrincsGolf.Message)
   (pk : PublicKey) (sig : Bytes 2740) (h : Hash) {u t : MachineState} {layer : Nat}
   (hru : Reach h verifyImage (Data.start key sign m pk sig) u layer)
   (hin : 0x26cc ≤ u.pc.toNat∧u.pc.toNat ≤ 0x3364)
   (hmem : PassMem safeLayerStore u t) :
   ∀ a,protectedAddr a→ t.getMem a=u.getMem a:=by
 rcases hmem with hsame | ⟨k,rs1,rs2,off,hok,hval,rfl⟩ | ⟨hf,ans,rfl⟩
 · exact prot_of_all_mem hsame
 · exact prot_of_safeLayerStore key sign m pk sig h hru hin hok hval
 · exact prot_of_layer_hash key sign m pk sig h hru hin hf ans
private theorem prot_of_noStore_pass (key sign : Image) (m : ShrincsGolf.Message)
   (pk : PublicKey) (sig : Bytes 2740) (h : Hash) {u t : MachineState} {layer : Nat}
   (hru : Reach h verifyImage (Data.start key sign m pk sig) u layer)
   (hin : 0x26cc ≤ u.pc.toNat∧u.pc.toNat ≤ 0x3364)
   (hmem : PassMem noStore u t) :
   ∀ a,protectedAddr a→ t.getMem a=u.getMem a:=by
 rcases hmem with hsame | ⟨_,_,_,_,hok,_,_⟩ | ⟨hf,ans,rfl⟩
 · exact prot_of_all_mem hsame
 · simp [noStore] at hok
 · exact prot_of_layer_hash key sign m pk sig h hru hin hf ans
private theorem slot_digits_read : ∀ i : Fin 4,
  accessValid (Data.address i.val 0 + word 4) LoadKind.wu.width=true ∧
  alignToDword (Data.address i.val 0 + word 4)=Data.address i.val 0 ∧
  LoadKind.wu.fromWord (Data.record i.val 0) (byteOffset (Data.address i.val 0 + word 4)) =
   word (digits i.val):=by decide +kernel
private theorem addiw_sub1 : ∀ n : Fin 30,
  BinOp.eval (.w .add) (word (n.val + 1)) (signExtend12 (BitVec.ofNat 12 (4096 - 1))) =
   word n.val:=by decide +kernel
private theorem mul_24_small : ∀ k : Fin 20,
  BinOp.mul.eval (word k.val) (word 0x18)=word (24 * k.val):=by decide +kernel
private theorem sub_small : ∀ b : Fin 20,∀ k : Fin 8,
  BinOp.sub.eval (word (b.val + k.val)) (word b.val)=word k.val:=by decide +kernel
private theorem cmp_ne_zero : ∀ n : Fin 20,
  CmpOp.ne.eval (word n.val) 0=decide (n.val ≠ 0):=by decide +kernel
private theorem cmp_eq_small : ∀ a b : Fin 20,
  CmpOp.eq.eval (word a.val) (word b.val)=decide (a.val=b.val):=by decide +kernel
private theorem cmp_geu_small : ∀ a b : Fin 30,
  CmpOp.geu.eval (word a.val) (word b.val)=decide (b.val ≤ a.val):=by decide +kernel
private theorem word_add_small {a b : Nat} (_ha : a + b < 2 ^ 64) :
    word a + word b=word (a + b):=by
  apply BitVec.eq_of_toNat_eq
  rw [word,word,word,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega
private theorem layer_addr_mul : ∀ l : Fin 4,
  BinOp.mul.eval (word l.val) (word 0x30)=word (48 * l.val) ∧
  Data.address 0 0 + word (48 * l.val)=Data.address l.val 0:=by decide +kernel
private theorem layer_digits_ops_fin : ∀ l : Fin 4,
  BinOp.srl.eval (word (digits l.val)) 1#64=word (right l.val) ∧
  BinOp.eval (.w .add) (word (digits l.val)) 1#64=word (digits l.val + 1) ∧
  BinOp.eval (.w .srl) (word (digits l.val + 1)) 1#64=word 11 ∧
  BinOp.eval (.w .add) (word (digits l.val)) (signExtend12 (BitVec.ofNat 12 (4096 - 7))) =
   word (basic l.val) ∧
  BinOp.sll.eval (word (basic l.val)) 0x20#64=word (basic l.val * 2 ^ 32) ∧
  BinOp.srl.eval (word (basic l.val * 2 ^ 32)) 0x20#64=word (basic l.val) ∧
  1 ≤ right l.val∧right l.val ≤ 11∧1 ≤ basic l.val∧basic l.val ≤ 15 ∧
  basic l.val + 7=digits l.val:=by decide +kernel
theorem layer_digits_ops {l : Nat} (hl : l < 4) :
    BinOp.srl.eval (word (digits l)) 1#64=word (right l) ∧
    BinOp.eval (.w .add) (word (digits l)) 1#64=word (digits l + 1) ∧
    BinOp.eval (.w .srl) (word (digits l + 1)) 1#64=word 11 ∧
    BinOp.eval (.w .add) (word (digits l)) (signExtend12 (BitVec.ofNat 12 (4096 - 7))) =
      word (basic l) ∧
    BinOp.sll.eval (word (basic l)) 0x20#64=word (basic l * 2 ^ 32) ∧
    BinOp.srl.eval (word (basic l * 2 ^ 32)) 0x20#64=word (basic l) ∧
    1 ≤ right l∧right l ≤ 11∧1 ≤ basic l∧basic l ≤ 15 ∧
    basic l + 7=digits l :=
  layer_digits_ops_fin ⟨l,hl⟩
private theorem sd_slot_preserves_other {u : MachineState} {addr v a : Word}
    (hne : addr ≠ a) : ((StoreKind.d.write u addr v).setPC (u.pc + 4)).getMem a=u.getMem a:=by
  rw [MachineState.getMem_setPC]; unfold StoreKind.write
  exact MachineState.getMem_setMem_ne hne.symm
private theorem sd_slot_writes_self {u : MachineState} {addr v : Word} :
    ((StoreKind.d.write u addr v).setPC (u.pc + 4)).getMem addr=v:=by
  rw [MachineState.getMem_setPC]; unfold StoreKind.write
  exact MachineState.getMem_setMem_eq
private theorem sd_spill_preserves_records {u : MachineState} {addr v : Word}
    (hlo : addr.toNat < 0xfbd680) (hr : Data.Records u) :
    Data.Records ((StoreKind.d.write u addr v).setPC (u.pc + 4)):=by
  intro l j hl hj
  have hge : ∀ i : Fin 4,∀ q : Fin 6,0xfbd680 ≤ (Data.address i.val q.val).toNat:=by decide +kernel
  have hne : addr ≠ Data.address l j:=by
    intro he; have:=hge ⟨l,hl⟩ ⟨j,hj⟩; rw [← he] at this; omega
  rw [sd_slot_preserves_other hne]; exact hr l j hl hj
def LBase (s : MachineState) (l : Nat) : Prop :=
 l < 4∧Data.Records s∧Slot20 s∧Slot80 s l∧Slot38 s l
private theorem lbase_of_prot {u t : MachineState} {l : Nat} (hb : LBase u l)
    (hp : ∀ a,protectedAddr a→ t.getMem a=u.getMem a) : LBase t l :=
  ⟨hb.1,records_of_prot hb.2.1 hp,slot20_of_prot hb.2.2.1 hp,
   slot80_of_prot hb.2.2.2.1 hp,slot38_of_prot hb.2.2.2.2 hp⟩
def inv : Tag→ MachineState→ Nat→ Prop
 | .preOut,s,l=>Data.Records s∧l=0
 | .postOut,s,_=>Data.Records s
 | .pInitT3,s,l=>Data.Records s∧l=0
 | .pPre1,s,l=>Data.Records s∧l=0∧s.getReg .x28=word 0
 | .pS6h,s,l=>Data.Records s∧l=0∧s.getReg .x28=word 0
 | .pS6l,s,l=>Data.Records s∧l=0∧s.getReg .x28=word 0∧s.getReg .x10=word 0xfbd000
 | .pPre2,s,l=>Data.Records s∧l=0∧s.getReg .x28=word 0∧s.getReg .x22=Data.address 0 0
 | .pSd20,s,l=>Data.Records s∧l=0∧s.getReg .x28=word 0∧s.getReg .x22=Data.address 0 0
 | .bHead,s,l=>l < 4∧Data.Records s∧Slot20 s∧s.getReg .x28=word l∧s.getReg .x22=Data.address 0 0
 | .bSd88,s,l=>l < 4∧Data.Records s∧Slot20 s∧s.getReg .x28=word l∧s.getReg .x22=Data.address 0 0
 | .bMul,s,l=>l < 4∧Data.Records s∧Slot20 s∧Slot88 s l∧s.getReg .x28=word l∧s.getReg .x22=Data.address 0 0
 | .bAddS6,s,l=>l < 4∧Data.Records s∧Slot20 s∧Slot88 s l∧s.getReg .x10=word (48 * l)∧s.getReg .x22=Data.address 0 0
 | .bMid1,s,l=>l < 4∧Data.Records s∧Slot20 s∧Slot88 s l∧s.getReg .x22=Data.address l 0
 | .bSd80,s,l=>l < 4∧Data.Records s∧Slot20 s∧Slot88 s l∧s.getReg .x22=Data.address l 0
 | .bMid2,s,l=>l < 4∧Data.Records s∧Slot20 s∧Slot88 s l∧Slot80 s l
 | .bLd80a,s,l=>l < 4∧Data.Records s∧Slot20 s∧Slot88 s l∧Slot80 s l
 | .bMid3,s,l=>l < 4∧Data.Records s∧Slot20 s∧Slot88 s l∧Slot80 s l∧s.getReg .x30=Data.address l 0
 | .bLd88,s,l=>l < 4∧Data.Records s∧Slot20 s∧Slot88 s l∧Slot80 s l∧s.getReg .x30=Data.address l 0
 | .bIncT2,s,l=>l < 4∧Data.Records s∧Slot20 s∧Slot80 s l∧s.getReg .x30=Data.address l 0∧s.getReg .x17=word l
 | .bMid4,s,l=>l < 4∧Data.Records s∧Slot20 s∧Slot80 s l∧s.getReg .x30=Data.address l 0∧s.getReg .x7=word (l + 1)
 | .bSd38,s,l=>l < 4∧Data.Records s∧Slot20 s∧Slot80 s l∧s.getReg .x30=Data.address l 0∧s.getReg .x7=word (l + 1)
 | .bMid5,s,l=>LBase s l∧s.getReg .x30=Data.address l 0
 | .bLdDig,s,l=>LBase s l∧s.getReg .x30=Data.address l 0
 | .bShrA7,s,l=>LBase s l∧s.getReg .x30=Data.address l 0∧s.getReg .x24=word (digits l)
 | .bMid6,s,l=>LBase s l∧s.getReg .x30=Data.address l 0∧s.getReg .x24=word (digits l)∧s.getReg .x17=word (right l)
 | .bAddS8,s,l=>LBase s l∧s.getReg .x30=Data.address l 0∧s.getReg .x24=word (digits l)∧s.getReg .x17=word (right l)
 | .bShrS2,s,l=>LBase s l∧s.getReg .x30=Data.address l 0∧s.getReg .x24=word (digits l)∧s.getReg .x17=word (right l)∧s.getReg .x11=word (digits l + 1)
 | .bMid7,s,l=>LBase s l∧s.getReg .x30=Data.address l 0∧s.getReg .x24=word (digits l)∧s.getReg .x17=word (right l)∧s.getReg .x18=word 11
 | .bT6,s,l=>LBase s l∧s.getReg .x30=Data.address l 0∧s.getReg .x24=word (digits l)∧s.getReg .x17=word (right l)∧s.getReg .x18=word 11
 | .bSd60,s,l=>LBase s l∧s.getReg .x30=Data.address l 0∧s.getReg .x24=word (digits l)∧s.getReg .x17=word (right l)∧s.getReg .x18=word 11∧s.getReg .x31=word 0xfbc2fa
 | .bMid8,s,l=>LBase s l∧Slot60 s∧s.getReg .x30=Data.address l 0∧s.getReg .x24=word (digits l)∧s.getReg .x17=word (right l)∧s.getReg .x18=word 11∧s.getReg .x31=word 0xfbc2fa
 | .u1T5,s,l=>LBase s l∧Slot60 s∧s.getReg .x24=word (digits l)∧s.getReg .x17=word (right l)∧s.getReg .x18=word 11∧s.getReg .x31=word 0xfbc2fa
 | .u1S6,s,l=>LBase s l∧Slot60 s∧s.getReg .x24=word (digits l)∧s.getReg .x17=word (right l)∧s.getReg .x18=word 11∧s.getReg .x31=word 0xfbc2fa∧s.getReg .x30=word 0xfbc2fa
 | .u1Dec,s,l=>LBase s l∧Slot60 s∧s.getReg .x24=word (digits l)∧s.getReg .x17=word (right l)∧s.getReg .x31=word 0xfbc2fa ∧
           ∃ k,k < 11∧s.getReg .x22=word (11 - k)∧s.getReg .x30=word (0xfbc2fa + k)
 | .u1Body,s,l=>LBase s l∧Slot60 s∧s.getReg .x24=word (digits l)∧s.getReg .x17=word (right l)∧s.getReg .x31=word 0xfbc2fa ∧
           ∃ k,k < 11∧s.getReg .x22=word (10 - k)∧s.getReg .x30=word (0xfbc2fa + k)
 | .u1IncT5,s,l=>LBase s l∧Slot60 s∧s.getReg .x24=word (digits l)∧s.getReg .x17=word (right l)∧s.getReg .x31=word 0xfbc2fa ∧
           ∃ k,k < 11∧s.getReg .x22=word (10 - k)∧s.getReg .x30=word (0xfbc2fa + k)
 | .u1Sub,s,l=>LBase s l∧Slot60 s∧s.getReg .x24=word (digits l)∧s.getReg .x17=word (right l)∧s.getReg .x31=word 0xfbc2fa ∧
           ∃ k,k < 11∧s.getReg .x22=word (10 - k)∧s.getReg .x30=word (0xfbc2fa + (k + 1))
 | .u1Br,s,l=>LBase s l∧Slot60 s∧s.getReg .x24=word (digits l)∧s.getReg .x17=word (right l)∧s.getReg .x31=word 0xfbc2fa ∧
           ∃ k,k < 11∧s.getReg .x22=word (10 - k)∧s.getReg .x30=word (0xfbc2fa + (k + 1))
 | .u1End,s,l=>LBase s l∧Slot60 s∧s.getReg .x24=word (digits l)∧s.getReg .x17=word (right l)∧s.getReg .x31=word 0xfbc2fa
 | .u2Ld80,s,l=>LBase s l∧Slot60 s∧s.getReg .x24=word (digits l)∧s.getReg .x17=word (right l)∧s.getReg .x31=word 0xfbc2fa
 | .u2W,s,l=>LBase s l∧Slot60 s∧s.getReg .x24=word (digits l)∧s.getReg .x17=word (right l)∧s.getReg .x31=word 0xfbc2fa∧s.getReg .x30=Data.address l 0
 | .u2Ld60,s,l=>LBase s l∧Slot60 s∧s.getReg .x24=word (digits l)∧s.getReg .x17=word (right l)∧s.getReg .x31=word 0xfbc2fa
 | .u2AddS9,s,l=>LBase s l∧s.getReg .x24=word (digits l)∧s.getReg .x17=word (right l)∧s.getReg .x31=word 0xfbc2fa∧s.getReg .x25=word 11
 | .u2Dec,s,l=>LBase s l∧s.getReg .x24=word (digits l) ∧
           ∃ k,k < right l∧s.getReg .x17=word (right l - k)∧s.getReg .x25=word (0xfbc305 + k)
 | .u2Body,s,l=>LBase s l∧s.getReg .x24=word (digits l) ∧
           ∃ k,k < right l∧s.getReg .x17=word (right l - 1 - k)∧s.getReg .x25=word (0xfbc305 + k)
 | .u2IncS9,s,l=>LBase s l∧s.getReg .x24=word (digits l) ∧
           ∃ k,k < right l∧s.getReg .x17=word (right l - 1 - k)∧s.getReg .x25=word (0xfbc305 + k)
 | .u2Sub,s,l=>LBase s l∧s.getReg .x24=word (digits l) ∧
           ∃ k,k < right l∧s.getReg .x17=word (right l - 1 - k)∧s.getReg .x25=word (0xfbc305 + (k + 1))
 | .u2Br,s,l=>LBase s l∧s.getReg .x24=word (digits l) ∧
           ∃ k,k < right l∧s.getReg .x17=word (right l - 1 - k)∧s.getReg .x25=word (0xfbc305 + (k + 1))
 | .fPre,s,l=>LBase s l∧s.getReg .x24=word (digits l)
 | .fA0,s,l=>LBase s l∧s.getReg .x24=word (digits l)
 | .fMid1,s,l=>LBase s l∧s.getReg .x24=word (digits l)∧s.getReg .x10=word (basic l)
 | .fShl,s,l=>LBase s l∧s.getReg .x24=word (digits l)∧s.getReg .x10=word (basic l)
 | .fShr,s,l=>LBase s l∧s.getReg .x24=word (digits l)∧s.getReg .x12=word (basic l * 2 ^ 32)
 | .fMid2,s,l=>LBase s l∧s.getReg .x24=word (digits l)∧s.getReg .x6=word (basic l)
 | .fZero,s,l=>LBase s l∧s.getReg .x24=word (digits l)∧s.getReg .x6=word (basic l)
 | .c1S6,s,l=>LBase s l∧s.getReg .x24=word (digits l)∧s.getReg .x6=word (basic l)
 | .c1Jmp,s,l=>LBase s l∧s.getReg .x24=word (digits l)∧s.getReg .x6=word (basic l)∧s.getReg .x22=word 0
 | .c1Mul,s,l=>LBase s l∧s.getReg .x24=word (digits l)∧s.getReg .x6=word (basic l) ∧
           ∃ k,k < basic l∧s.getReg .x22=word k
 | .c1Add,s,l=>LBase s l∧s.getReg .x24=word (digits l)∧s.getReg .x6=word (basic l) ∧
           ∃ k,k < basic l∧s.getReg .x22=word k∧s.getReg .x15=word (24 * k)
 | .c1Store,s,l=>LBase s l∧s.getReg .x24=word (digits l)∧s.getReg .x6=word (basic l) ∧
           ∃ k,k < basic l∧s.getReg .x22=word k∧s.getReg .x15=word (0xfbd3f8 + 24 * k)
 | .c1IncS6,s,l=>LBase s l∧s.getReg .x24=word (digits l)∧s.getReg .x6=word (basic l) ∧
           ∃ k,k < basic l∧s.getReg .x22=word k
 | .c1IncT3,s,l=>LBase s l∧s.getReg .x24=word (digits l)∧s.getReg .x6=word (basic l) ∧
           ∃ k,k < basic l∧s.getReg .x22=word (k + 1)
 | .c1Br,s,l=>LBase s l∧s.getReg .x24=word (digits l)∧s.getReg .x6=word (basic l) ∧
           ∃ k,k < basic l∧s.getReg .x22=word (k + 1)
 | .c1Work,s,l=>LBase s l∧s.getReg .x24=word (digits l)∧s.getReg .x6=word (basic l) ∧
           ∃ k,k < basic l∧s.getReg .x22=word k
 | .c2Init1,s,l=>LBase s l∧s.getReg .x24=word (digits l)∧s.getReg .x6=word (basic l)
 | .c2S6,s,l=>LBase s l∧s.getReg .x24=word (digits l)∧s.getReg .x6=word (basic l)
 | .c2Jmp,s,l=>LBase s l∧s.getReg .x24=word (digits l)∧s.getReg .x6=word (basic l)∧s.getReg .x22=word (basic l)
 | .c2Sub,s,l=>LBase s l∧s.getReg .x24=word (digits l)∧s.getReg .x6=word (basic l) ∧
           ∃ k,k < 7∧s.getReg .x22=word (basic l + k)
 | .c2Mul,s,l=>LBase s l∧s.getReg .x24=word (digits l)∧s.getReg .x6=word (basic l) ∧
           ∃ k,k < 7∧s.getReg .x22=word (basic l + k)∧s.getReg .x15=word k
 | .c2Mid,s,l=>LBase s l∧s.getReg .x24=word (digits l)∧s.getReg .x6=word (basic l) ∧
           ∃ k,k < 7∧s.getReg .x22=word (basic l + k)∧s.getReg .x15=word (24 * k)
 | .c2Add,s,l=>LBase s l∧s.getReg .x24=word (digits l)∧s.getReg .x6=word (basic l) ∧
           ∃ k,k < 7∧s.getReg .x22=word (basic l + k)∧s.getReg .x15=word (24 * k)
 | .c2Store,s,l=>LBase s l∧s.getReg .x24=word (digits l)∧s.getReg .x6=word (basic l) ∧
           ∃ k,k < 7∧s.getReg .x22=word (basic l + k)∧s.getReg .x15=word (0xfbd350 + 24 * k)
 | .c2IncS6,s,l=>LBase s l∧s.getReg .x24=word (digits l)∧s.getReg .x6=word (basic l) ∧
           ∃ k,k < 7∧s.getReg .x22=word (basic l + k)
 | .c2Mid2,s,l=>LBase s l∧s.getReg .x24=word (digits l)∧s.getReg .x6=word (basic l) ∧
           ∃ k,k < 7∧s.getReg .x22=word (basic l + (k + 1))
 | .c2Br,s,l=>LBase s l∧s.getReg .x24=word (digits l)∧s.getReg .x6=word (basic l) ∧
           ∃ k,k < 7∧s.getReg .x22=word (basic l + (k + 1))
 | .c2Work,s,l=>LBase s l∧s.getReg .x24=word (digits l)∧s.getReg .x6=word (basic l) ∧
           ∃ k,k < 7∧s.getReg .x22=word (basic l + k)
 | .tMid1,s,l=>LBase s l
 | .tLd20,s,l=>LBase s l
 | .tMid2,s,l=>LBase s l∧s.getReg .x22=Data.address 0 0
 | .tLd80,s,l=>LBase s l∧s.getReg .x22=Data.address 0 0
 | .tHt,s,l=>LBase s l∧s.getReg .x22=Data.address 0 0∧s.getReg .x10=Data.address l 0
 | .tMid3,s,l=>LBase s l∧s.getReg .x22=Data.address 0 0
 | .tLd38,s,l=>LBase s l∧s.getReg .x22=Data.address 0 0
 | .tTail,s,l=>l < 4∧Data.Records s∧Slot20 s∧s.getReg .x22=Data.address 0 0∧s.getReg .x28=word (l + 1)
 | .tLi4,s,l=>l < 4∧Data.Records s∧Slot20 s∧s.getReg .x22=Data.address 0 0∧s.getReg .x28=word (l + 1)
 | .tBr,s,l=>l < 4∧Data.Records s∧Slot20 s∧s.getReg .x22=Data.address 0 0∧s.getReg .x28=word (l + 1)∧s.getReg .x10=word 4
private theorem fetch_pc_mod4 {s : MachineState} {i : Instruction}
    (hf : fetch verifyImage s=some i) : s.pc.toNat % 4=0:=by
  unfold fetch at hf; split at hf
  · omega
  · contradiction
private theorem step_inv (key sign : Image) (m : ShrincsGolf.Message)
   (pk : PublicKey) (sig : Bytes 2740) (h : Hash) {u t : MachineState} {l : Nat}
   (hru : Reach h verifyImage (Data.start key sign m pk sig) u l)
   (hu : inv (mark u.pc) u l)
   (hstep : (∃ i,fetch verifyImage u=some i∧ordinaryStep u i=some t) ∨
     (fetch verifyImage u=some (.base .ECALL)∧u.getReg .x5=0 ∧
       hashArgumentsValid u=true∧t=writeHash u (h (hashInput u)))) :
   inv (mark t.pc) t (follow l u):=by
 have hrdy:=reach_ready rfl (entry_pc (submitted (impl key sign verifyImage)) (m,pk,sig)) hru
 have hmod : u.pc.toNat % 4=0:=by
   rcases hstep with ⟨_,hf,_⟩ | ⟨hf,_,_,_⟩ <;> exact fetch_pc_mod4 hf
 have act : (rule (mark u.pc)).holds u t (mark t.pc):=by
   rcases hstep with ⟨i,hf,ho⟩ | ⟨hf,hz,_,rfl⟩
   · exact MPlan.ordinary plan (MPlan.fetched plan checked hf) ho
   · exact MPlan.hashed plan (MPlan.fetched plan checked hf) hrdy hz _
 cases hq : mark u.pc <;>
   simp only [rule,hq,MRule.holds,List.mem_cons,List.not_mem_nil,or_false] at act hu
 case preOut =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   rw [hf0]
   have hrec' : Data.Records t := by
     intro i j hi hj
     have hal : ∀ a : Fin 4,∀ b : Fin 6,
         alignToDword (Data.address a.val b.val)=Data.address a.val b.val ∧
         0xfbd680 ≤ (Data.address a.val b.val).toNat:=by decide +kernel
     have h0:=hal ⟨i,hi⟩ ⟨j,hj⟩
     rw [nonlayer_step_preserves key sign m pk sig h hru (mark_outside_layer (Or.inl hq)) hstep
       (Data.address i j) h0.1 (Or.inr h0.2)]
     exact hu.1 i j hi hj
   rcases act.1 with hm | hm | hm
   · rw [hm]; exact ⟨hrec',hu.2⟩
   · rw [hm]; exact hrec'
   · rw [hm]; exact ⟨hrec',hu.2⟩
 case postOut =>
   have hrec' : Data.Records t := by
     intro i j hi hj
     have hal : ∀ a : Fin 4,∀ b : Fin 6,
         alignToDword (Data.address a.val b.val)=Data.address a.val b.val ∧
         0xfbd680 ≤ (Data.address a.val b.val).toNat:=by decide +kernel
     have h0:=hal ⟨i,hi⟩ ⟨j,hj⟩
     rw [nonlayer_step_preserves key sign m pk sig h hru (mark_outside_layer (Or.inr hq)) hstep
       (Data.address i j) h0.1 (Or.inr h0.2)]
     exact hu i j hi hj
   rw [act.1]; exact hrec'
 case pInitT3 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   rw [hf0,act.1]; dsimp only [inv]
   refine ⟨records_of_prot hu.1 (prot_of_all_mem act.2.2),hu.2,?_⟩
   rw [act.2.1 .x28,if_pos rfl,Src.eval,Src.eval,show u.getReg .x0=0 from rfl]; decide
 case pPre1 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hp:=prot_of_safe_pass key sign m pk sig h hru hin (passMem_of_step (by rw [hq]; rfl) hstep)
   rw [hf0]
   rcases act.1 with hm | hm <;>
     (rw [hm]; exact ⟨records_of_prot hu.1 hp,hu.2.1,(act.2.1 .x28 rfl).trans hu.2.2⟩)
 case pS6h =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   rw [hf0,act.1]; dsimp only [inv]
   refine ⟨records_of_prot hu.1 (prot_of_all_mem act.2.2),hu.2.1,
     by rw [act.2.1 .x28,if_neg (by decide)]; exact hu.2.2,?_⟩
   rw [act.2.1 .x10,if_pos rfl,Src.eval,Src.eval]; decide
 case pS6l =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   rw [hf0,act.1]; dsimp only [inv]
   refine ⟨records_of_prot hu.1 (prot_of_all_mem act.2.2),hu.2.1,
     by rw [act.2.1 .x28,if_neg (by decide)]; exact hu.2.2.1,?_⟩
   rw [act.2.1 .x22,if_pos rfl,Src.eval,Src.eval,hu.2.2.2]; decide
 case pPre2 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hp:=prot_of_safe_pass key sign m pk sig h hru hin (passMem_of_step (by rw [hq]; rfl) hstep)
   rw [hf0]
   rcases act.1 with hm | hm <;>
     (rw [hm]; exact ⟨records_of_prot hu.1 hp,hu.2.1,
       (act.2.1 .x28 (by simp)).trans hu.2.2.1,(act.2.1 .x22 (by simp)).trans hu.2.2.2⟩)
 case pSd20 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hsp:=sp_main key sign m pk sig h hru (by omega)
   obtain ⟨hm,_,ht,hreg⟩:=act
   have haddr : u.getReg .x2 + word 0x20=word 0xfbc270:=by rw [hsp]; decide
   rw [hf0,hm]; dsimp only [inv]
   refine ⟨by have:=hu.2.1; omega,?_,?_,(hreg .x28).trans (by rw [hu.2.1]; exact hu.2.2.1),(hreg .x22).trans hu.2.2.2⟩
   · rw [ht,haddr]; exact sd_spill_preserves_records (by decide) hu.1
   · rw [ht,haddr]; unfold Slot20; rw [sd_slot_writes_self]; exact hu.2.2.2
 case bHead =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hp:=prot_of_safe_pass key sign m pk sig h hru hin (passMem_of_step (by rw [hq]; rfl) hstep)
   rw [hf0]
   rcases act.1 with hm | hm <;>
     (rw [hm]; exact ⟨hu.1,records_of_prot hu.2.1 hp,slot20_of_prot hu.2.2.1 hp,
       (act.2.1 .x28 (by simp)).trans hu.2.2.2.1,(act.2.1 .x22 (by simp)).trans hu.2.2.2.2⟩)
 case bSd88 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hsp:=sp_main key sign m pk sig h hru (by omega)
   obtain ⟨hm,_,ht,hreg⟩:=act
   have haddr : u.getReg .x2 + word 0x88=word 0xfbc2d8:=by rw [hsp]; decide
   rw [hf0,hm]; dsimp only [inv]
   refine ⟨hu.1,?_,?_,?_,(hreg .x28).trans hu.2.2.2.1,(hreg .x22).trans hu.2.2.2.2⟩
   · rw [ht,haddr]; exact sd_spill_preserves_records (by decide) hu.2.1
   · rw [ht,haddr]; unfold Slot20; rw [sd_slot_preserves_other (by decide)]; exact hu.2.2.1
   · rw [ht,haddr]; unfold Slot88; rw [sd_slot_writes_self]; exact hu.2.2.2.1
 case bMul =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hge:=mark_bMul_ge hq
   have h20:=(layer_regs key sign m pk sig h hru hge).2.1
   have hp:=prot_of_all_mem act.2.2
   rw [hf0,act.1]; dsimp only [inv]
   refine ⟨hu.1,records_of_prot hu.2.1 hp,slot20_of_prot hu.2.2.1 hp,slot88_of_prot hu.2.2.2.1 hp,?_,
     by rw [act.2.1 .x22,if_neg (by decide)]; exact hu.2.2.2.2.2⟩
   rw [act.2.1 .x10,if_pos rfl,Src.eval,Src.eval,hu.2.2.2.2.1,h20]
   exact (layer_addr_mul ⟨l,hu.1⟩).1
 case bAddS6 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hp:=prot_of_all_mem act.2.2
   rw [hf0,act.1]; dsimp only [inv]
   refine ⟨hu.1,records_of_prot hu.2.1 hp,slot20_of_prot hu.2.2.1 hp,slot88_of_prot hu.2.2.2.1 hp,?_⟩
   rw [act.2.1 .x22,if_pos rfl,Src.eval,Src.eval,hu.2.2.2.2.2,hu.2.2.2.2.1]
   exact (layer_addr_mul ⟨l,hu.1⟩).2
 case bMid1 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hp:=prot_of_safe_pass key sign m pk sig h hru hin (passMem_of_step (by rw [hq]; rfl) hstep)
   rw [hf0]
   rcases act.1 with hm | hm <;>
     (rw [hm]; exact ⟨hu.1,records_of_prot hu.2.1 hp,slot20_of_prot hu.2.2.1 hp,
       slot88_of_prot hu.2.2.2.1 hp,(act.2.1 .x22 rfl).trans hu.2.2.2.2⟩)
 case bSd80 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hsp:=sp_main key sign m pk sig h hru (by omega)
   obtain ⟨hm,_,ht,_⟩:=act
   have haddr : u.getReg .x2 + word 0x80=word 0xfbc2d0:=by rw [hsp]; decide
   rw [hf0,hm]; dsimp only [inv]
   refine ⟨hu.1,?_,?_,?_,?_⟩
   · rw [ht,haddr]; exact sd_spill_preserves_records (by decide) hu.2.1
   · rw [ht,haddr]; unfold Slot20; rw [sd_slot_preserves_other (by decide)]; exact hu.2.2.1
   · rw [ht,haddr]; unfold Slot88; rw [sd_slot_preserves_other (by decide)]; exact hu.2.2.2.1
   · rw [ht,haddr]; unfold Slot80; rw [sd_slot_writes_self]; exact hu.2.2.2.2
 case bMid2 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hp:=prot_of_safe_pass key sign m pk sig h hru hin (passMem_of_step (by rw [hq]; rfl) hstep)
   rw [hf0]
   rcases act.1 with hm | hm <;>
     (rw [hm]; exact ⟨hu.1,records_of_prot hu.2.1 hp,slot20_of_prot hu.2.2.1 hp,
       slot88_of_prot hu.2.2.2.1 hp,slot80_of_prot hu.2.2.2.2 hp⟩)
 case bLd80a =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hsp:=sp_main key sign m pk sig h hru (by omega)
   obtain ⟨hm,_,hreg,hmem⟩:=act
   have hp:=prot_of_all_mem hmem
   rw [hf0,hm]; dsimp only [inv]
   refine ⟨hu.1,records_of_prot hu.2.1 hp,slot20_of_prot hu.2.2.1 hp,
     slot88_of_prot hu.2.2.2.1 hp,slot80_of_prot hu.2.2.2.2 hp,?_⟩
   rw [hreg .x30,if_pos rfl,hsp]; change u.getMem (word 0xfbc250 + word 0x80)=Data.address l 0
   rw [show word 0xfbc250 + word 0x80=word 0xfbc2d0 by decide]; exact hu.2.2.2.2
 case bMid3 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hp:=prot_of_safe_pass key sign m pk sig h hru hin (passMem_of_step (by rw [hq]; rfl) hstep)
   rw [hf0]
   rcases act.1 with hm | hm | hm
   · rw [hm]; exact ⟨hu.1,records_of_prot hu.2.1 hp,slot20_of_prot hu.2.2.1 hp,
       slot88_of_prot hu.2.2.2.1 hp,slot80_of_prot hu.2.2.2.2.1 hp,(act.2.1 .x30 rfl).trans hu.2.2.2.2.2⟩
   · rw [hm]; exact ⟨hu.1,records_of_prot hu.2.1 hp,slot20_of_prot hu.2.2.1 hp,
       slot88_of_prot hu.2.2.2.1 hp,slot80_of_prot hu.2.2.2.2.1 hp,(act.2.1 .x30 rfl).trans hu.2.2.2.2.2⟩
   · rw [hm]; exact records_of_prot hu.2.1 hp
 case bLd88 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hsp:=sp_main key sign m pk sig h hru (by omega)
   obtain ⟨hm,_,hreg,hmem⟩:=act
   have hp:=prot_of_all_mem hmem
   rw [hf0,hm]; dsimp only [inv]
   refine ⟨hu.1,records_of_prot hu.2.1 hp,slot20_of_prot hu.2.2.1 hp,slot80_of_prot hu.2.2.2.2.1 hp,
     by rw [hreg .x30,if_neg (by decide)]; exact hu.2.2.2.2.2,?_⟩
   rw [hreg .x17,if_pos rfl,hsp]; change u.getMem (word 0xfbc250 + word 0x88)=word l
   rw [show word 0xfbc250 + word 0x88=word 0xfbc2d8 by decide]; exact hu.2.2.2.1
 case bIncT2 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hp:=prot_of_all_mem act.2.2
   rw [hf0,act.1]; dsimp only [inv]
   refine ⟨hu.1,records_of_prot hu.2.1 hp,slot20_of_prot hu.2.2.1 hp,slot80_of_prot hu.2.2.2.1 hp,
     by rw [act.2.1 .x30,if_neg (by decide)]; exact hu.2.2.2.2.1,?_⟩
   rw [act.2.1 .x7,if_pos rfl,Src.eval,Src.eval,hu.2.2.2.2.2]
   change word l + word 1=word (l + 1)
   exact word_add_small (by have:=hu.1; omega)
 case bMid4 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hp:=prot_of_safe_pass key sign m pk sig h hru hin (passMem_of_step (by rw [hq]; rfl) hstep)
   rw [hf0]
   rcases act.1 with hm | hm | hm
   · rw [hm]; exact ⟨hu.1,records_of_prot hu.2.1 hp,slot20_of_prot hu.2.2.1 hp,slot80_of_prot hu.2.2.2.1 hp,
       (act.2.1 .x30 (by simp)).trans hu.2.2.2.2.1,(act.2.1 .x7 (by simp)).trans hu.2.2.2.2.2⟩
   · rw [hm]; exact ⟨hu.1,records_of_prot hu.2.1 hp,slot20_of_prot hu.2.2.1 hp,slot80_of_prot hu.2.2.2.1 hp,
       (act.2.1 .x30 (by simp)).trans hu.2.2.2.2.1,(act.2.1 .x7 (by simp)).trans hu.2.2.2.2.2⟩
   · rw [hm]; exact records_of_prot hu.2.1 hp
 case bSd38 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hsp:=sp_main key sign m pk sig h hru (by omega)
   obtain ⟨hm,_,ht,hreg⟩:=act
   have haddr : u.getReg .x2 + word 0x38=word 0xfbc288:=by rw [hsp]; decide
   rw [hf0,hm]; dsimp only [inv]
   refine ⟨⟨hu.1,?_,?_,?_,?_⟩,(hreg .x30).trans hu.2.2.2.2.1⟩
   · rw [ht,haddr]; exact sd_spill_preserves_records (by decide) hu.2.1
   · rw [ht,haddr]; unfold Slot20; rw [sd_slot_preserves_other (by decide)]; exact hu.2.2.1
   · rw [ht,haddr]; unfold Slot80; rw [sd_slot_preserves_other (by decide)]; exact hu.2.2.2.1
   · rw [ht,haddr]; unfold Slot38; rw [sd_slot_writes_self]; exact hu.2.2.2.2.2
 case bMid5 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hp:=prot_of_safe_pass key sign m pk sig h hru hin (passMem_of_step (by rw [hq]; rfl) hstep)
   rw [hf0,act.1]; exact ⟨lbase_of_prot hu.1 hp,(act.2.1 .x30 rfl).trans hu.2⟩
 case bLdDig =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   obtain ⟨hm,_,hreg,hmem⟩:=act
   have hp:=prot_of_all_mem hmem
   rw [hf0,hm]; dsimp only [inv]
   refine ⟨lbase_of_prot hu.1 hp,by rw [hreg .x30,if_neg (by decide)]; exact hu.2,?_⟩
   rw [hreg .x24,if_pos rfl,hu.2,LoadKind.read_sub _ _ _ (by decide)]
   obtain ⟨_,ha,hv⟩:=slot_digits_read ⟨l,hu.1.1⟩
   rw [ha,hu.1.2.1 l 0 hu.1.1 (by decide)]; exact hv
 case bShrA7 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hp:=prot_of_all_mem act.2.2
   rw [hf0,act.1]; dsimp only [inv]
   refine ⟨lbase_of_prot hu.1 hp,
     by rw [act.2.1 .x30,if_neg (by decide)]; exact hu.2.1,
     by rw [act.2.1 .x24,if_neg (by decide)]; exact hu.2.2,?_⟩
   rw [act.2.1 .x17,if_pos rfl,Src.eval,Src.eval,hu.2.2]
   exact (layer_digits_ops hu.1.1).1
 case bMid6 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hp:=prot_of_safe_pass key sign m pk sig h hru hin (passMem_of_step (by rw [hq]; rfl) hstep)
   rw [hf0]
   rcases act.1 with hm | hm | hm
   · rw [hm]; exact ⟨lbase_of_prot hu.1 hp, (act.2.1 .x30 (by simp)).trans hu.2.1,
       (act.2.1 .x24 (by simp)).trans hu.2.2.1,(act.2.1 .x17 (by simp)).trans hu.2.2.2⟩
   · rw [hm]; exact ⟨lbase_of_prot hu.1 hp, (act.2.1 .x30 (by simp)).trans hu.2.1,
       (act.2.1 .x24 (by simp)).trans hu.2.2.1,(act.2.1 .x17 (by simp)).trans hu.2.2.2⟩
   · rw [hm]; exact records_of_prot hu.1.2.1 hp
 case bAddS8 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hp:=prot_of_all_mem act.2.2
   rw [hf0,act.1]; dsimp only [inv]
   refine ⟨lbase_of_prot hu.1 hp,
     by rw [act.2.1 .x30,if_neg (by decide)]; exact hu.2.1,
     by rw [act.2.1 .x24,if_neg (by decide)]; exact hu.2.2.1,
     by rw [act.2.1 .x17,if_neg (by decide)]; exact hu.2.2.2,?_⟩
   rw [act.2.1 .x11,if_pos rfl,Src.eval,Src.eval,hu.2.2.1]
   exact (layer_digits_ops hu.1.1).2.1
 case bShrS2 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hp:=prot_of_all_mem act.2.2
   rw [hf0,act.1]; dsimp only [inv]
   refine ⟨lbase_of_prot hu.1 hp,
     by rw [act.2.1 .x30,if_neg (by decide)]; exact hu.2.1,
     by rw [act.2.1 .x24,if_neg (by decide)]; exact hu.2.2.1,
     by rw [act.2.1 .x17,if_neg (by decide)]; exact hu.2.2.2.1,?_⟩
   rw [act.2.1 .x18,if_pos rfl,Src.eval,Src.eval,hu.2.2.2.2]
   exact (layer_digits_ops hu.1.1).2.2.1
 case bMid7 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hp:=prot_of_safe_pass key sign m pk sig h hru hin (passMem_of_step (by rw [hq]; rfl) hstep)
   rw [hf0]
   rcases act.1 with hm | hm <;>
     (rw [hm]; exact ⟨lbase_of_prot hu.1 hp, (act.2.1 .x30 (by simp)).trans hu.2.1,
       (act.2.1 .x24 (by simp)).trans hu.2.2.1,(act.2.1 .x17 (by simp)).trans hu.2.2.2.1,
       (act.2.1 .x18 (by simp)).trans hu.2.2.2.2⟩)
 case bT6 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hsp:=sp_main key sign m pk sig h hru (by omega)
   have hp:=prot_of_all_mem act.2.2
   rw [hf0,act.1]; dsimp only [inv]
   refine ⟨lbase_of_prot hu.1 hp,
     by rw [act.2.1 .x30,if_neg (by decide)]; exact hu.2.1,
     by rw [act.2.1 .x24,if_neg (by decide)]; exact hu.2.2.1,
     by rw [act.2.1 .x17,if_neg (by decide)]; exact hu.2.2.2.1,
     by rw [act.2.1 .x18,if_neg (by decide)]; exact hu.2.2.2.2,?_⟩
   rw [act.2.1 .x31,if_pos rfl,Src.eval,Src.eval,hsp]; decide
 case bSd60 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hsp:=sp_main key sign m pk sig h hru (by omega)
   obtain ⟨hm,_,ht,hreg⟩:=act
   have haddr : u.getReg .x2 + word 0x60=word 0xfbc2b0:=by rw [hsp]; decide
   rw [hf0,hm]; dsimp only [inv]
   refine ⟨⟨hu.1.1,?_,?_,?_,?_⟩,?_,
     (hreg .x30).trans hu.2.1,(hreg .x24).trans hu.2.2.1,(hreg .x17).trans hu.2.2.2.1,
     (hreg .x18).trans hu.2.2.2.2.1,(hreg .x31).trans hu.2.2.2.2.2⟩
   · rw [ht,haddr]; exact sd_spill_preserves_records (by decide) hu.1.2.1
   · rw [ht,haddr]; unfold Slot20; rw [sd_slot_preserves_other (by decide)]; exact hu.1.2.2.1
   · rw [ht,haddr]; unfold Slot80; rw [sd_slot_preserves_other (by decide)]; exact hu.1.2.2.2.1
   · rw [ht,haddr]; unfold Slot38; rw [sd_slot_preserves_other (by decide)]; exact hu.1.2.2.2.2
   · rw [ht,haddr]; unfold Slot60; rw [sd_slot_writes_self]; exact hu.2.2.2.2.1
 case bMid8 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hp:=prot_of_safe_pass key sign m pk sig h hru hin (passMem_of_step (by rw [hq]; rfl) hstep)
   rw [hf0]
   rcases act.1 with hm | hm | hm
   · rw [hm]; exact ⟨lbase_of_prot hu.1 hp,slot60_of_prot hu.2.1 hp,
       (act.2.1 .x30 (by simp)).trans hu.2.2.1,(act.2.1 .x24 (by simp)).trans hu.2.2.2.1,
       (act.2.1 .x17 (by simp)).trans hu.2.2.2.2.1,(act.2.1 .x18 (by simp)).trans hu.2.2.2.2.2.1,
       (act.2.1 .x31 (by simp)).trans hu.2.2.2.2.2.2⟩
   · rw [hm]; exact ⟨lbase_of_prot hu.1 hp,slot60_of_prot hu.2.1 hp,
       (act.2.1 .x24 (by simp)).trans hu.2.2.2.1,(act.2.1 .x17 (by simp)).trans hu.2.2.2.2.1,
       (act.2.1 .x18 (by simp)).trans hu.2.2.2.2.2.1,(act.2.1 .x31 (by simp)).trans hu.2.2.2.2.2.2⟩
   · rw [hm]; exact ⟨lbase_of_prot hu.1 hp,slot60_of_prot hu.2.1 hp,
       (act.2.1 .x24 (by simp)).trans hu.2.2.2.1,(act.2.1 .x17 (by simp)).trans hu.2.2.2.2.1,
       (act.2.1 .x31 (by simp)).trans hu.2.2.2.2.2.2⟩
 case u1T5 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hsp:=sp_main key sign m pk sig h hru (by omega)
   have hp:=prot_of_all_mem act.2.2
   rw [hf0,act.1]; dsimp only [inv]
   refine ⟨lbase_of_prot hu.1 hp,slot60_of_prot hu.2.1 hp,
     by rw [act.2.1 .x24,if_neg (by decide)]; exact hu.2.2.1,
     by rw [act.2.1 .x17,if_neg (by decide)]; exact hu.2.2.2.1,
     by rw [act.2.1 .x18,if_neg (by decide)]; exact hu.2.2.2.2.1,
     by rw [act.2.1 .x31,if_neg (by decide)]; exact hu.2.2.2.2.2,?_⟩
   rw [act.2.1 .x30,if_pos rfl,Src.eval,Src.eval,hsp]; decide
 case u1S6 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hp:=prot_of_all_mem act.2.2
   rw [hf0,act.1]; dsimp only [inv]
   refine ⟨lbase_of_prot hu.1 hp,slot60_of_prot hu.2.1 hp,
     by rw [act.2.1 .x24,if_neg (by decide)]; exact hu.2.2.1,
     by rw [act.2.1 .x17,if_neg (by decide)]; exact hu.2.2.2.1,
     by rw [act.2.1 .x31,if_neg (by decide)]; exact hu.2.2.2.2.2.1,
     0,by decide,?_,by rw [act.2.1 .x30,if_neg (by decide)]; exact hu.2.2.2.2.2.2⟩
   rw [act.2.1 .x22,if_pos rfl,Src.eval,Src.eval,hu.2.2.2.2.1]; decide
 case u1Dec =>
   obtain ⟨hb,h60,h24,h17,h31,k,hk,h22,h30⟩:=hu
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hp:=prot_of_all_mem act.2.2
   rw [hf0,act.1]; dsimp only [inv]
   refine ⟨lbase_of_prot hb hp,slot60_of_prot h60 hp,
     by rw [act.2.1 .x24,if_neg (by decide)]; exact h24,
     by rw [act.2.1 .x17,if_neg (by decide)]; exact h17,
     by rw [act.2.1 .x31,if_neg (by decide)]; exact h31,
     k,hk,?_,by rw [act.2.1 .x30,if_neg (by decide)]; exact h30⟩
   rw [act.2.1 .x22,if_pos rfl,Src.eval,Src.eval,h22]
   have heq : 11 - k=(10 - k) + 1:=by omega
   rw [heq]; exact addiw_sub1 ⟨10 - k,by omega⟩
 case u1Body =>
   obtain ⟨hb,h60,h24,h17,h31,k,hk,h22,h30⟩:=hu
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hpm:=passMem_of_step (by rw [hq]; rfl) hstep
   have hp : ∀ a,protectedAddr a→ t.getMem a=u.getMem a:=by
     rcases hpm with hs | ⟨sk,rs1,rs2,off,hok,hval,rfl⟩ | ⟨hf,ans,rfl⟩
     · exact prot_of_all_mem hs
     · simp only [u1Store,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hok
       rcases hok with ⟨⟨rfl,rfl⟩,rfl⟩ | hsafe
       · have haddr : (u.getReg .x30 + 0).toNat=0xfbc2fa + k:=by
           rw [h30,word,BitVec.toNat_add,BitVec.toNat_ofNat]
           change ((0xfbc2fa + k) % 2 ^ 64 + 0) % 2 ^ 64=_; omega
         exact prot_of_band_store hval (by change 0xfbc2e0 ≤ _∧_ + 1 ≤ _; omega)
       · exact prot_of_safeLayerStore key sign m pk sig h hru hin hsafe hval
     · exact prot_of_layer_hash key sign m pk sig h hru hin hf ans
   rw [hf0]
   rcases act.1 with hm | hm | hm
   · rw [hm]; exact ⟨lbase_of_prot hb hp,slot60_of_prot h60 hp,
       (act.2.1 .x24 (by simp)).trans h24,(act.2.1 .x17 (by simp)).trans h17,
       (act.2.1 .x31 (by simp)).trans h31,k,hk,
       (act.2.1 .x22 (by simp)).trans h22,(act.2.1 .x30 (by simp)).trans h30⟩
   · rw [hm]; exact ⟨lbase_of_prot hb hp,slot60_of_prot h60 hp,
       (act.2.1 .x24 (by simp)).trans h24,(act.2.1 .x17 (by simp)).trans h17,
       (act.2.1 .x31 (by simp)).trans h31,k,hk,
       (act.2.1 .x22 (by simp)).trans h22,(act.2.1 .x30 (by simp)).trans h30⟩
   · rw [hm]; exact records_of_prot hb.2.1 hp
 case u1IncT5 =>
   obtain ⟨hb,h60,h24,h17,h31,k,hk,h22,h30⟩:=hu
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hp:=prot_of_all_mem act.2.2
   rw [hf0,act.1]; dsimp only [inv]
   refine ⟨lbase_of_prot hb hp,slot60_of_prot h60 hp,
     by rw [act.2.1 .x24,if_neg (by decide)]; exact h24,
     by rw [act.2.1 .x17,if_neg (by decide)]; exact h17,
     by rw [act.2.1 .x31,if_neg (by decide)]; exact h31,
     k,hk,by rw [act.2.1 .x22,if_neg (by decide)]; exact h22,?_⟩
   rw [act.2.1 .x30,if_pos rfl,Src.eval,Src.eval,h30]
   change word (0xfbc2fa + k) + word 1=word (0xfbc2fa + (k + 1))
   exact word_add_small (by omega)
 case u1Sub =>
   obtain ⟨hb,h60,h24,h17,h31,k,hk,h22,h30⟩:=hu
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hp:=prot_of_noStore_pass key sign m pk sig h hru hin (passMem_of_step (by rw [hq]; rfl) hstep)
   rw [hf0,act.1]; exact ⟨lbase_of_prot hb hp,slot60_of_prot h60 hp,
     (act.2.1 .x24 (by simp)).trans h24,(act.2.1 .x17 (by simp)).trans h17,
     (act.2.1 .x31 (by simp)).trans h31,k,hk,
     (act.2.1 .x22 (by simp)).trans h22,(act.2.1 .x30 (by simp)).trans h30⟩
 case u1Br =>
   obtain ⟨hb,h60,h24,h17,h31,k,hk,h22,h30⟩:=hu
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   obtain ⟨hm,hreg,hmem⟩:=act
   have hp:=prot_of_all_mem hmem
   rw [h22,show u.getReg .x0=0 from rfl,cmp_ne_zero ⟨10 - k,by omega⟩] at hm
   rw [hf0]
   by_cases hne : 10 - k ≠ 0
   · rw [if_pos (decide_eq_true hne)] at hm; rw [hm]; dsimp only [inv]
     refine ⟨lbase_of_prot hb hp,slot60_of_prot h60 hp,
       (hreg .x24).trans h24,(hreg .x17).trans h17,(hreg .x31).trans h31,
       k + 1,by omega,?_,(hreg .x30).trans h30⟩
     rw [hreg .x22,h22]; exact congrArg word (by omega)
   · rw [if_neg (by simp [hne])] at hm; rw [hm]; dsimp only [inv]
     exact ⟨lbase_of_prot hb hp,slot60_of_prot h60 hp,
       (hreg .x24).trans h24,(hreg .x17).trans h17,(hreg .x31).trans h31⟩
 case u1End =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hp:=prot_of_noStore_pass key sign m pk sig h hru hin (passMem_of_step (by rw [hq]; rfl) hstep)
   rw [hf0]
   rcases act.1 with hm | hm | hm
   · rw [hm]; exact ⟨lbase_of_prot hu.1 hp,slot60_of_prot hu.2.1 hp,
       (act.2.1 .x24 (by simp)).trans hu.2.2.1,(act.2.1 .x17 (by simp)).trans hu.2.2.2.1,
       (act.2.1 .x31 (by simp)).trans hu.2.2.2.2⟩
   · rw [hm]; exact ⟨lbase_of_prot hu.1 hp,slot60_of_prot hu.2.1 hp,
       (act.2.1 .x24 (by simp)).trans hu.2.2.1,(act.2.1 .x17 (by simp)).trans hu.2.2.2.1,
       (act.2.1 .x31 (by simp)).trans hu.2.2.2.2⟩
   · rw [hm]; exact records_of_prot hu.1.2.1 hp
 case u2Ld80 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hsp:=sp_main key sign m pk sig h hru (by omega)
   obtain ⟨hm,_,hreg,hmem⟩:=act
   have hp:=prot_of_all_mem hmem
   rw [hf0,hm]; dsimp only [inv]
   refine ⟨lbase_of_prot hu.1 hp,slot60_of_prot hu.2.1 hp,
     by rw [hreg .x24,if_neg (by decide)]; exact hu.2.2.1,
     by rw [hreg .x17,if_neg (by decide)]; exact hu.2.2.2.1,
     by rw [hreg .x31,if_neg (by decide)]; exact hu.2.2.2.2,?_⟩
   rw [hreg .x30,if_pos rfl,hsp]; change u.getMem (word 0xfbc250 + word 0x80)=Data.address l 0
   rw [show word 0xfbc250 + word 0x80=word 0xfbc2d0 by decide]; exact hu.1.2.2.2.1
 case u2W =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hp:=prot_of_noStore_pass key sign m pk sig h hru hin (passMem_of_step (by rw [hq]; rfl) hstep)
   rw [hf0,act.1]; exact ⟨lbase_of_prot hu.1 hp,slot60_of_prot hu.2.1 hp,
     (act.2.1 .x24 (by simp)).trans hu.2.2.1,(act.2.1 .x17 (by simp)).trans hu.2.2.2.1,
     (act.2.1 .x31 (by simp)).trans hu.2.2.2.2.1⟩
 case u2Ld60 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hsp:=sp_main key sign m pk sig h hru (by omega)
   obtain ⟨hm,_,hreg,hmem⟩:=act
   have hp:=prot_of_all_mem hmem
   rw [hf0,hm]; dsimp only [inv]
   refine ⟨lbase_of_prot hu.1 hp,
     by rw [hreg .x24,if_neg (by decide)]; exact hu.2.2.1,
     by rw [hreg .x17,if_neg (by decide)]; exact hu.2.2.2.1,
     by rw [hreg .x31,if_neg (by decide)]; exact hu.2.2.2.2,?_⟩
   rw [hreg .x25,if_pos rfl,hsp]; change u.getMem (word 0xfbc250 + word 0x60)=word 11
   rw [show word 0xfbc250 + word 0x60=word 0xfbc2b0 by decide]; exact hu.2.1
 case u2AddS9 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hp:=prot_of_all_mem act.2.2
   have hr_pos:=(layer_digits_ops hu.1.1).2.2.2.2.2.2.1
   rw [hf0,act.1]; dsimp only [inv]
   refine ⟨lbase_of_prot hu.1 hp,
     by rw [act.2.1 .x24,if_neg (by decide)]; exact hu.2.1,
     0,hr_pos,by rw [act.2.1 .x17,if_neg (by decide)]; exact hu.2.2.1,?_⟩
   rw [act.2.1 .x25,if_pos rfl,Src.eval,Src.eval,hu.2.2.2.1,hu.2.2.2.2]; decide
 case u2Dec =>
   obtain ⟨hb,h24,k,hk,h17,h25⟩:=hu
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hp:=prot_of_all_mem act.2.2
   have hr_le:=(layer_digits_ops hb.1).2.2.2.2.2.2.2.1
   rw [hf0,act.1]; dsimp only [inv]
   refine ⟨lbase_of_prot hb hp,
     by rw [act.2.1 .x24,if_neg (by decide)]; exact h24,
     k,hk,?_,by rw [act.2.1 .x25,if_neg (by decide)]; exact h25⟩
   rw [act.2.1 .x17,if_pos rfl,Src.eval,Src.eval,h17]
   have heq : right l - k=(right l - 1 - k) + 1:=by omega
   rw [heq]; exact addiw_sub1 ⟨right l - 1 - k,by omega⟩
 case u2Body =>
   obtain ⟨hb,h24,k,hk,h17,h25⟩:=hu
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hr_le:=(layer_digits_ops hb.1).2.2.2.2.2.2.2.1
   have hpm:=passMem_of_step (by rw [hq]; rfl) hstep
   have hp : ∀ a,protectedAddr a→ t.getMem a=u.getMem a:=by
     rcases hpm with hs | ⟨sk,rs1,rs2,off,hok,hval,rfl⟩ | ⟨hf,ans,rfl⟩
     · exact prot_of_all_mem hs
     · simp only [u2Store,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hok
       rcases hok with ⟨⟨rfl,rfl⟩,rfl⟩ | hsafe
       · have haddr : (u.getReg .x25 + 0).toNat=0xfbc305 + k:=by
           rw [h25,word,BitVec.toNat_add,BitVec.toNat_ofNat]
           change ((0xfbc305 + k) % 2 ^ 64 + 0) % 2 ^ 64=_; omega
         exact prot_of_band_store hval (by change 0xfbc2e0 ≤ _∧_ + 1 ≤ _; omega)
       · exact prot_of_safeLayerStore key sign m pk sig h hru hin hsafe hval
     · exact prot_of_layer_hash key sign m pk sig h hru hin hf ans
   rw [hf0]
   rcases act.1 with hm | hm | hm
   · rw [hm]; exact ⟨lbase_of_prot hb hp, (act.2.1 .x24 (by simp)).trans h24,
       k,hk,(act.2.1 .x17 (by simp)).trans h17,(act.2.1 .x25 (by simp)).trans h25⟩
   · rw [hm]; exact ⟨lbase_of_prot hb hp, (act.2.1 .x24 (by simp)).trans h24,
       k,hk,(act.2.1 .x17 (by simp)).trans h17,(act.2.1 .x25 (by simp)).trans h25⟩
   · rw [hm]; exact records_of_prot hb.2.1 hp
 case u2IncS9 =>
   obtain ⟨hb,h24,k,hk,h17,h25⟩:=hu
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hp:=prot_of_all_mem act.2.2
   have hr_le:=(layer_digits_ops hb.1).2.2.2.2.2.2.2.1
   rw [hf0,act.1]; dsimp only [inv]
   refine ⟨lbase_of_prot hb hp, by rw [act.2.1 .x24, if_neg (by decide)]; exact h24,
     k,hk,by rw [act.2.1 .x17,if_neg (by decide)]; exact h17,?_⟩
   rw [act.2.1 .x25,if_pos rfl,Src.eval,Src.eval,h25]
   change word (0xfbc305 + k) + word 1=word (0xfbc305 + (k + 1))
   exact word_add_small (by omega)
 case u2Sub =>
   obtain ⟨hb,h24,k,hk,h17,h25⟩:=hu
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hp:=prot_of_noStore_pass key sign m pk sig h hru hin (passMem_of_step (by rw [hq]; rfl) hstep)
   rw [hf0, act.1]; exact ⟨lbase_of_prot hb hp, (act.2.1 .x24 (by simp)).trans h24,
     k,hk,(act.2.1 .x17 (by simp)).trans h17,(act.2.1 .x25 (by simp)).trans h25⟩
 case u2Br =>
   obtain ⟨hb,h24,k,hk,h17,h25⟩:=hu
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   obtain ⟨hm,hreg,hmem⟩:=act
   have hp:=prot_of_all_mem hmem
   have hr_le:=(layer_digits_ops hb.1).2.2.2.2.2.2.2.1
   rw [h17,show u.getReg .x0=0 from rfl,cmp_ne_zero ⟨right l - 1 - k,by omega⟩] at hm
   rw [hf0]
   by_cases hne : right l - 1 - k ≠ 0
   · rw [if_pos (decide_eq_true hne)] at hm; rw [hm]; dsimp only [inv]
     refine ⟨lbase_of_prot hb hp,(hreg .x24).trans h24,
       k + 1,by omega,?_,(hreg .x25).trans h25⟩
     rw [hreg .x17,h17]; exact congrArg word (by omega)
   · rw [if_neg (by simp [hne])] at hm; rw [hm]; dsimp only [inv]
     exact ⟨lbase_of_prot hb hp,(hreg .x24).trans h24⟩
 case fPre =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hp:=prot_of_noStore_pass key sign m pk sig h hru hin (passMem_of_step (by rw [hq]; rfl) hstep)
   rw [hf0]
   rcases act.1 with hm | hm | hm
   · rw [hm]; exact ⟨lbase_of_prot hu.1 hp,(act.2.1 .x24 rfl).trans hu.2⟩
   · rw [hm]; exact ⟨lbase_of_prot hu.1 hp,(act.2.1 .x24 rfl).trans hu.2⟩
   · rw [hm]; exact records_of_prot hu.1.2.1 hp
 case fA0 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hp:=prot_of_all_mem act.2.2
   rw [hf0,act.1]; dsimp only [inv]
   refine ⟨lbase_of_prot hu.1 hp,by rw [act.2.1 .x24,if_neg (by decide)]; exact hu.2,?_⟩
   rw [act.2.1 .x10,if_pos rfl,Src.eval,Src.eval,hu.2]
   exact (layer_digits_ops hu.1.1).2.2.2.1
 case fMid1 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hp:=prot_of_noStore_pass key sign m pk sig h hru hin (passMem_of_step (by rw [hq]; rfl) hstep)
   rw [hf0, act.1]; exact ⟨lbase_of_prot hu.1 hp, (act.2.1 .x24 (by simp)).trans hu.2.1,
     (act.2.1 .x10 (by simp)).trans hu.2.2⟩
 case fShl =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hp:=prot_of_all_mem act.2.2
   rw [hf0,act.1]; dsimp only [inv]
   refine ⟨lbase_of_prot hu.1 hp,by rw [act.2.1 .x24,if_neg (by decide)]; exact hu.2.1,?_⟩
   rw [act.2.1 .x12,if_pos rfl,Src.eval,Src.eval,hu.2.2]
   exact (layer_digits_ops hu.1.1).2.2.2.2.1
 case fShr =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hp:=prot_of_all_mem act.2.2
   rw [hf0,act.1]; dsimp only [inv]
   refine ⟨lbase_of_prot hu.1 hp,by rw [act.2.1 .x24,if_neg (by decide)]; exact hu.2.1,?_⟩
   rw [act.2.1 .x6,if_pos rfl,Src.eval,Src.eval,hu.2.2]
   exact (layer_digits_ops hu.1.1).2.2.2.2.2.1
 case fMid2 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hp : ∀ a,protectedAddr a→ t.getMem a=u.getMem a:=by
     by_cases high : 0x3b08 < u.pc.toNat
     · exact prot_of_all_mem (NonLayerSafe.wing_preserves key sign m pk sig h hru high hstep)
     have hin:=mark_in_layer_low (by rw [hq]; decide) (by rw [hq]; decide) (Nat.le_of_not_lt high)
     exact prot_of_noStore_pass key sign m pk sig h hru hin (passMem_of_step (by rw [hq]; rfl) hstep)
   rw [hf0]
   rcases act.1 with hm | hm | hm | hm | hm
   · rw [hm]; exact ⟨lbase_of_prot hu.1 hp,(act.2.1 .x24 (by simp)).trans hu.2.1,(act.2.1 .x6 (by simp)).trans hu.2.2⟩
   · rw [hm]; exact ⟨lbase_of_prot hu.1 hp,(act.2.1 .x24 (by simp)).trans hu.2.1,(act.2.1 .x6 (by simp)).trans hu.2.2⟩
   · rw [hm]; exact ⟨lbase_of_prot hu.1 hp,(act.2.1 .x24 (by simp)).trans hu.2.1,(act.2.1 .x6 (by simp)).trans hu.2.2⟩
   · rw [hm]; exact ⟨lbase_of_prot hu.1 hp,(act.2.1 .x24 (by simp)).trans hu.2.1,(act.2.1 .x6 (by simp)).trans hu.2.2⟩
   · rw [hm]; exact records_of_prot hu.1.2.1 hp
 case fZero =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have ha1:=layer_a1_2b70 key sign m pk sig h hru (mark_fZero_pc hq)
   have hpm:=passMem_of_step (by rw [hq]; rfl) hstep
   have hp : ∀ a,protectedAddr a→ t.getMem a=u.getMem a:=by
     rcases hpm with hs | ⟨sk,rs1,rs2,off,hok,hval,rfl⟩ | ⟨hf,ans,rfl⟩
     · exact prot_of_all_mem hs
     · simp only [a1ZeroStore,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hok
       rcases hok with ⟨⟨rfl,rfl⟩,(rfl | rfl) | rfl⟩ <;>
         (apply prot_of_band_store hval; rw [ha1]; decide)
     · exact prot_of_layer_hash key sign m pk sig h hru hin hf ans
   rw [hf0]
   rcases act.1 with hm | hm <;>
     (rw [hm]; exact ⟨lbase_of_prot hu.1 hp,(act.2.1 .x24 (by simp)).trans hu.2.1,(act.2.1 .x6 (by simp)).trans hu.2.2⟩)
 case c1S6 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hp:=prot_of_all_mem act.2.2
   rw [hf0,act.1]; dsimp only [inv]
   refine ⟨lbase_of_prot hu.1 hp,
     by rw [act.2.1 .x24,if_neg (by decide)]; exact hu.2.1,
     by rw [act.2.1 .x6,if_neg (by decide)]; exact hu.2.2,?_⟩
   rw [act.2.1 .x22,if_pos rfl,Src.eval,Src.eval,show u.getReg .x0=0 from rfl]; decide
 case c1Jmp =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hp:=prot_of_noStore_pass key sign m pk sig h hru hin (passMem_of_step (by rw [hq]; rfl) hstep)
   have hb_pos:=(layer_digits_ops hu.1.1).2.2.2.2.2.2.2.2.1
   rw [hf0, act.1]; exact ⟨lbase_of_prot hu.1 hp, (act.2.1 .x24 (by simp)).trans hu.2.1,
     (act.2.1 .x6 (by simp)).trans hu.2.2.1,0,hb_pos,(act.2.1 .x22 (by simp)).trans hu.2.2.2⟩
 case c1Mul =>
   obtain ⟨hb,h24,h6,k,hk,h22⟩:=hu
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hge:=mark_in_L3 (Or.inr (Or.inl hq))
   have h27:=(layer_regs key sign m pk sig h hru (by omega)).2.2
   have hb_le:=(layer_digits_ops hb.1).2.2.2.2.2.2.2.2.2.1
   have hp:=prot_of_all_mem act.2.2
   rw [hf0,act.1]; dsimp only [inv]
   refine ⟨lbase_of_prot hb hp,
     by rw [act.2.1 .x24,if_neg (by decide)]; exact h24,
     by rw [act.2.1 .x6,if_neg (by decide)]; exact h6,
     k,hk,by rw [act.2.1 .x22,if_neg (by decide)]; exact h22,?_⟩
   rw [act.2.1 .x15,if_pos rfl,Src.eval,Src.eval,h22,h27]
   exact mul_24_small ⟨k,by omega⟩
 case c1Add =>
   obtain ⟨hb,h24,h6,k,hk,h22,h15⟩:=hu
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hge:=mark_in_L3 (Or.inr (Or.inr (Or.inl hq)))
   have h19:=(layer_regs key sign m pk sig h hru (by omega)).1
   have hb_le:=(layer_digits_ops hb.1).2.2.2.2.2.2.2.2.2.1
   have hp:=prot_of_all_mem act.2.2
   rw [hf0,act.1]; dsimp only [inv]
   refine ⟨lbase_of_prot hb hp,
     by rw [act.2.1 .x24,if_neg (by decide)]; exact h24,
     by rw [act.2.1 .x6,if_neg (by decide)]; exact h6,
     k,hk,by rw [act.2.1 .x22,if_neg (by decide)]; exact h22,?_⟩
   rw [act.2.1 .x15,if_pos rfl,Src.eval,Src.eval,h19,h15]
   exact word_add_small (by omega)
 case c1Store =>
   obtain ⟨hb,h24,h6,k,hk,h22,h15⟩:=hu
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hb_le:=(layer_digits_ops hb.1).2.2.2.2.2.2.2.2.2.1
   have hpm:=passMem_of_step (by rw [hq]; rfl) hstep
   have hp : ∀ a,protectedAddr a→ t.getMem a=u.getMem a:=by
     rcases hpm with hs | ⟨sk,rs1,rs2,off,hok,hval,rfl⟩ | ⟨hf,ans,rfl⟩
     · exact prot_of_all_mem hs
     · simp only [a5TripleStore,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hok
       rcases hok with ⟨⟨rfl,rfl⟩,(rfl | rfl) | rfl⟩
       · have haddr : (u.getReg .x15 + 0).toNat=0xfbd3f8 + 24 * k:=by
           rw [h15,word,BitVec.toNat_add,BitVec.toNat_ofNat]
           change ((0xfbd3f8 + 24 * k) % 2 ^ 64 + 0) % 2 ^ 64=_; omega
         exact prot_of_band_store hval (by change 0xfbc2e0 ≤ _∧_ + 8 ≤ _; omega)
       · have haddr : (u.getReg .x15 + 8).toNat=0xfbd3f8 + 24 * k + 8:=by
           rw [h15,word,BitVec.toNat_add,BitVec.toNat_ofNat]
           change ((0xfbd3f8 + 24 * k) % 2 ^ 64 + 8) % 2 ^ 64=_; omega
         exact prot_of_band_store hval (by change 0xfbc2e0 ≤ _∧_ + 8 ≤ _; omega)
       · have haddr : (u.getReg .x15 + 16).toNat=0xfbd3f8 + 24 * k + 16:=by
           rw [h15,word,BitVec.toNat_add,BitVec.toNat_ofNat]
           change ((0xfbd3f8 + 24 * k) % 2 ^ 64 + 16) % 2 ^ 64=_; omega
         exact prot_of_band_store hval (by change 0xfbc2e0 ≤ _∧_ + 8 ≤ _; omega)
     · exact prot_of_layer_hash key sign m pk sig h hru hin hf ans
   rw [hf0]
   rcases act.1 with hm | hm
   · rw [hm]; exact ⟨lbase_of_prot hb hp, (act.2.1 .x24 (by simp)).trans h24,
       (act.2.1 .x6 (by simp)).trans h6,k,hk,
       (act.2.1 .x22 (by simp)).trans h22,(act.2.1 .x15 (by simp)).trans h15⟩
   · rw [hm]; exact ⟨lbase_of_prot hb hp, (act.2.1 .x24 (by simp)).trans h24,
       (act.2.1 .x6 (by simp)).trans h6,k,hk,(act.2.1 .x22 (by simp)).trans h22⟩
 case c1IncS6 =>
   obtain ⟨hb,h24,h6,k,hk,h22⟩:=hu
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hb_le:=(layer_digits_ops hb.1).2.2.2.2.2.2.2.2.2.1
   have hp:=prot_of_all_mem act.2.2
   rw [hf0,act.1]; dsimp only [inv]
   refine ⟨lbase_of_prot hb hp,
     by rw [act.2.1 .x24,if_neg (by decide)]; exact h24,
     by rw [act.2.1 .x6,if_neg (by decide)]; exact h6,k,hk,?_⟩
   rw [act.2.1 .x22,if_pos rfl,Src.eval,Src.eval,h22]
   change word k + word 1=word (k + 1)
   exact word_add_small (by omega)
 case c1IncT3 =>
   obtain ⟨hb,h24,h6,k,hk,h22⟩:=hu
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hp:=prot_of_noStore_pass key sign m pk sig h hru hin (passMem_of_step (by rw [hq]; rfl) hstep)
   rw [hf0, act.1]; exact ⟨lbase_of_prot hb hp, (act.2.1 .x24 (by simp)).trans h24,
     (act.2.1 .x6 (by simp)).trans h6,k,hk,(act.2.1 .x22 (by simp)).trans h22⟩
 case c1Br =>
   obtain ⟨hb,h24,h6,k,hk,h22⟩:=hu
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   obtain ⟨hm,hreg,hmem⟩:=act
   have hp:=prot_of_all_mem hmem
   have hb_le:=(layer_digits_ops hb.1).2.2.2.2.2.2.2.2.2.1
   rw [h22,h6,cmp_eq_small ⟨k + 1,by omega⟩ ⟨basic l,by omega⟩] at hm
   rw [hf0]
   by_cases heq : k + 1=basic l
   · rw [if_pos (decide_eq_true heq)] at hm; rw [hm]; dsimp only [inv]
     exact ⟨lbase_of_prot hb hp,(hreg .x24).trans h24,(hreg .x6).trans h6⟩
   · rw [if_neg (by simp [heq])] at hm; rw [hm]; dsimp only [inv]
     exact ⟨lbase_of_prot hb hp,(hreg .x24).trans h24,(hreg .x6).trans h6,
       k + 1,by omega,(hreg .x22).trans h22⟩
 case c1Work =>
   obtain ⟨hb,h24,h6,k,hk,h22⟩:=hu
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hp:=prot_of_safe_pass key sign m pk sig h hru hin (passMem_of_step (by rw [hq]; rfl) hstep)
   rw [hf0]
   rcases act.1 with hm | hm <;>
     (rw [hm]; exact ⟨lbase_of_prot hb hp, (act.2.1 .x24 (by simp)).trans h24,
       (act.2.1 .x6 (by simp)).trans h6,k,hk,(act.2.1 .x22 (by simp)).trans h22⟩)
 case c2Init1 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hp:=prot_of_noStore_pass key sign m pk sig h hru hin (passMem_of_step (by rw [hq]; rfl) hstep)
   rw [hf0, act.1]; exact ⟨lbase_of_prot hu.1 hp, (act.2.1 .x24 (by simp)).trans hu.2.1,
     (act.2.1 .x6 (by simp)).trans hu.2.2⟩
 case c2S6 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hp:=prot_of_all_mem act.2.2
   rw [hf0,act.1]; dsimp only [inv]
   refine ⟨lbase_of_prot hu.1 hp,
     by rw [act.2.1 .x24,if_neg (by decide)]; exact hu.2.1,
     by rw [act.2.1 .x6,if_neg (by decide)]; exact hu.2.2,?_⟩
   rw [act.2.1 .x22,if_pos rfl,Src.eval,Src.eval,hu.2.2]
   have hb_le:=(layer_digits_ops hu.1.1).2.2.2.2.2.2.2.2.2.1
   change word (basic l) + word 0=word (basic l)
   exact word_add_small (by omega)
 case c2Jmp =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hp:=prot_of_noStore_pass key sign m pk sig h hru hin (passMem_of_step (by rw [hq]; rfl) hstep)
   rw [hf0, act.1]; exact ⟨lbase_of_prot hu.1 hp, (act.2.1 .x24 (by simp)).trans hu.2.1,
     (act.2.1 .x6 (by simp)).trans hu.2.2.1,0,by decide,(act.2.1 .x22 (by simp)).trans hu.2.2.2⟩
 case c2Sub =>
   obtain ⟨hb,h24,h6,k,hk,h22⟩:=hu
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hb_le:=(layer_digits_ops hb.1).2.2.2.2.2.2.2.2.2.1
   have hp:=prot_of_all_mem act.2.2
   rw [hf0,act.1]; dsimp only [inv]
   refine ⟨lbase_of_prot hb hp,
     by rw [act.2.1 .x24,if_neg (by decide)]; exact h24,
     by rw [act.2.1 .x6,if_neg (by decide)]; exact h6,
     k,hk,by rw [act.2.1 .x22,if_neg (by decide)]; exact h22,?_⟩
   rw [act.2.1 .x15,if_pos rfl,Src.eval,Src.eval,h22,h6]
   exact sub_small ⟨basic l,by omega⟩ ⟨k,by omega⟩
 case c2Mul =>
   obtain ⟨hb,h24,h6,k,hk,h22,h15⟩:=hu
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hge:=mark_in_L3 (Or.inr (Or.inr (Or.inr (Or.inl hq))))
   have h27:=(layer_regs key sign m pk sig h hru (by omega)).2.2
   have hp:=prot_of_all_mem act.2.2
   rw [hf0,act.1]; dsimp only [inv]
   refine ⟨lbase_of_prot hb hp,
     by rw [act.2.1 .x24,if_neg (by decide)]; exact h24,
     by rw [act.2.1 .x6,if_neg (by decide)]; exact h6,
     k,hk,by rw [act.2.1 .x22,if_neg (by decide)]; exact h22,?_⟩
   rw [act.2.1 .x15,if_pos rfl,Src.eval,Src.eval,h15,h27]
   exact mul_24_small ⟨k,by omega⟩
 case c2Mid =>
   obtain ⟨hb,h24,h6,k,hk,h22,h15⟩:=hu
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hp:=prot_of_noStore_pass key sign m pk sig h hru hin (passMem_of_step (by rw [hq]; rfl) hstep)
   rw [hf0]
   rcases act.1 with hm | hm <;>
     (rw [hm]; exact ⟨lbase_of_prot hb hp, (act.2.1 .x24 (by simp)).trans h24,
       (act.2.1 .x6 (by simp)).trans h6,k,hk,
       (act.2.1 .x22 (by simp)).trans h22,(act.2.1 .x15 (by simp)).trans h15⟩)
 case c2Add =>
   obtain ⟨hb,h24,h6,k,hk,h22,h15⟩:=hu
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have ht0:=layer_t0_2cc8 key sign m pk sig h hru (mark_c2Add_pc hq)
   have hp:=prot_of_all_mem act.2.2
   rw [hf0,act.1]; dsimp only [inv]
   refine ⟨lbase_of_prot hb hp,
     by rw [act.2.1 .x24,if_neg (by decide)]; exact h24,
     by rw [act.2.1 .x6,if_neg (by decide)]; exact h6,
     k,hk,by rw [act.2.1 .x22,if_neg (by decide)]; exact h22,?_⟩
   rw [act.2.1 .x15,if_pos rfl,Src.eval,Src.eval,ht0,h15]
   exact word_add_small (by omega)
 case c2Store =>
   obtain ⟨hb,h24,h6,k,hk,h22,h15⟩:=hu
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hpm:=passMem_of_step (by rw [hq]; rfl) hstep
   have hp : ∀ a,protectedAddr a→ t.getMem a=u.getMem a:=by
     rcases hpm with hs | ⟨sk,rs1,rs2,off,hok,hval,rfl⟩ | ⟨hf,ans,rfl⟩
     · exact prot_of_all_mem hs
     · simp only [a5TripleStore,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hok
       rcases hok with ⟨⟨rfl,rfl⟩,(rfl | rfl) | rfl⟩
       · have haddr : (u.getReg .x15 + 0).toNat=0xfbd350 + 24 * k:=by
           rw [h15,word,BitVec.toNat_add,BitVec.toNat_ofNat]
           change ((0xfbd350 + 24 * k) % 2 ^ 64 + 0) % 2 ^ 64=_; omega
         exact prot_of_band_store hval (by change 0xfbc2e0 ≤ _∧_ + 8 ≤ _; omega)
       · have haddr : (u.getReg .x15 + 8).toNat=0xfbd350 + 24 * k + 8:=by
           rw [h15,word,BitVec.toNat_add,BitVec.toNat_ofNat]
           change ((0xfbd350 + 24 * k) % 2 ^ 64 + 8) % 2 ^ 64=_; omega
         exact prot_of_band_store hval (by change 0xfbc2e0 ≤ _∧_ + 8 ≤ _; omega)
       · have haddr : (u.getReg .x15 + 16).toNat=0xfbd350 + 24 * k + 16:=by
           rw [h15,word,BitVec.toNat_add,BitVec.toNat_ofNat]
           change ((0xfbd350 + 24 * k) % 2 ^ 64 + 16) % 2 ^ 64=_; omega
         exact prot_of_band_store hval (by change 0xfbc2e0 ≤ _∧_ + 8 ≤ _; omega)
     · exact prot_of_layer_hash key sign m pk sig h hru hin hf ans
   rw [hf0]
   rcases act.1 with hm | hm
   · rw [hm]; exact ⟨lbase_of_prot hb hp, (act.2.1 .x24 (by simp)).trans h24,
       (act.2.1 .x6 (by simp)).trans h6,k,hk,
       (act.2.1 .x22 (by simp)).trans h22,(act.2.1 .x15 (by simp)).trans h15⟩
   · rw [hm]; exact ⟨lbase_of_prot hb hp, (act.2.1 .x24 (by simp)).trans h24,
       (act.2.1 .x6 (by simp)).trans h6,k,hk,(act.2.1 .x22 (by simp)).trans h22⟩
 case c2IncS6 =>
   obtain ⟨hb,h24,h6,k,hk,h22⟩:=hu
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hb_le:=(layer_digits_ops hb.1).2.2.2.2.2.2.2.2.2.1
   have hp:=prot_of_all_mem act.2.2
   rw [hf0,act.1]; dsimp only [inv]
   refine ⟨lbase_of_prot hb hp,
     by rw [act.2.1 .x24,if_neg (by decide)]; exact h24,
     by rw [act.2.1 .x6,if_neg (by decide)]; exact h6,k,hk,?_⟩
   rw [act.2.1 .x22,if_pos rfl,Src.eval,Src.eval,h22]
   change word (basic l + k) + word 1=word (basic l + (k + 1))
   exact word_add_small (by omega)
 case c2Mid2 =>
   obtain ⟨hb,h24,h6,k,hk,h22⟩:=hu
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hp:=prot_of_noStore_pass key sign m pk sig h hru hin (passMem_of_step (by rw [hq]; rfl) hstep)
   rw [hf0]
   rcases act.1 with hm | hm <;>
     (rw [hm]; exact ⟨lbase_of_prot hb hp, (act.2.1 .x24 (by simp)).trans h24,
       (act.2.1 .x6 (by simp)).trans h6,k,hk,(act.2.1 .x22 (by simp)).trans h22⟩)
 case c2Br =>
   obtain ⟨hb,h24,h6,k,hk,h22⟩:=hu
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   obtain ⟨hm,hreg,hmem⟩:=act
   have hp:=prot_of_all_mem hmem
   have hbd:=(layer_digits_ops hb.1).2.2.2.2.2.2.2.2.2
   have hb_le:=hbd.1; have hsum:=hbd.2
   rw [h22,h24,cmp_geu_small ⟨basic l + (k + 1),by omega⟩ ⟨digits l,by omega⟩] at hm
   rw [hf0]
   by_cases hge : digits l ≤ basic l + (k + 1)
   · rw [if_pos (decide_eq_true hge)] at hm; rw [hm]; dsimp only [inv]
     exact lbase_of_prot hb hp
   · rw [if_neg (by simp [hge])] at hm; rw [hm]; dsimp only [inv]
     exact ⟨lbase_of_prot hb hp,(hreg .x24).trans h24,(hreg .x6).trans h6,
       k + 1,by omega,(hreg .x22).trans h22⟩
 case c2Work =>
   obtain ⟨hb,h24,h6,k,hk,h22⟩:=hu
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hp : ∀ a,protectedAddr a→ t.getMem a=u.getMem a:=by
     by_cases high : 0x3b08 < u.pc.toNat
     · exact prot_of_all_mem (NonLayerSafe.wing_preserves key sign m pk sig h hru high hstep)
     have hin:=mark_in_layer_low (by rw [hq]; decide) (by rw [hq]; decide) (Nat.le_of_not_lt high)
     exact prot_of_safe_pass key sign m pk sig h hru hin (passMem_of_step (by rw [hq]; rfl) hstep)
   rw [hf0]
   rcases act.1 with hm | hm <;>
     (rw [hm]; exact ⟨lbase_of_prot hb hp, (act.2.1 .x24 (by simp)).trans h24,
       (act.2.1 .x6 (by simp)).trans h6,k,hk,(act.2.1 .x22 (by simp)).trans h22⟩)
 case tMid1 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hp : ∀ a,protectedAddr a→ t.getMem a=u.getMem a:=by
     by_cases high : 0x3b08 < u.pc.toNat
     · exact prot_of_all_mem (NonLayerSafe.wing_preserves key sign m pk sig h hru high hstep)
     have hin:=mark_in_layer_low (by rw [hq]; decide) (by rw [hq]; decide) (Nat.le_of_not_lt high)
     exact prot_of_safe_pass key sign m pk sig h hru hin (passMem_of_step (by rw [hq]; rfl) hstep)
   rw [hf0]
   rcases act.1 with hm | hm <;> (rw [hm]; exact lbase_of_prot hu hp)
 case tLd20 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hsp:=sp_main key sign m pk sig h hru (by omega)
   obtain ⟨hm,_,hreg,hmem⟩:=act
   have hp:=prot_of_all_mem hmem
   rw [hf0,hm]; dsimp only [inv]
   refine ⟨lbase_of_prot hu hp,?_⟩
   rw [hreg .x22,if_pos rfl,hsp]; change u.getMem (word 0xfbc250 + word 0x20)=Data.address 0 0
   rw [show word 0xfbc250 + word 0x20=word 0xfbc270 by decide]; exact hu.2.2.1
 case tMid2 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hp:=prot_of_safe_pass key sign m pk sig h hru hin (passMem_of_step (by rw [hq]; rfl) hstep)
   rw [hf0]
   rcases act.1 with hm | hm <;> (rw [hm]; exact ⟨lbase_of_prot hu.1 hp,(act.2.1 .x22 rfl).trans hu.2⟩)
 case tLd80 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hsp:=sp_main key sign m pk sig h hru (by omega)
   obtain ⟨hm,_,hreg,hmem⟩:=act
   have hp:=prot_of_all_mem hmem
   rw [hf0,hm]; dsimp only [inv]
   refine ⟨lbase_of_prot hu.1 hp,by rw [hreg .x22,if_neg (by decide)]; exact hu.2,?_⟩
   rw [hreg .x10,if_pos rfl,hsp]; change u.getMem (word 0xfbc250 + word 0x80)=Data.address l 0
   rw [show word 0xfbc250 + word 0x80=word 0xfbc2d0 by decide]; exact hu.1.2.2.2.1
 case tHt =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hp:=prot_of_noStore_pass key sign m pk sig h hru hin (passMem_of_step (by rw [hq]; rfl) hstep)
   rw [hf0,act.1]; exact ⟨lbase_of_prot hu.1 hp,(act.2.1 .x22 rfl).trans hu.2.1⟩
 case tMid3 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hp:=prot_of_safe_pass key sign m pk sig h hru hin (passMem_of_step (by rw [hq]; rfl) hstep)
   rw [hf0]
   rcases act.1 with hm | hm <;> (rw [hm]; exact ⟨lbase_of_prot hu.1 hp,(act.2.1 .x22 rfl).trans hu.2⟩)
 case tLd38 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hsp:=sp_main key sign m pk sig h hru (by omega)
   obtain ⟨hm,_,hreg,hmem⟩:=act
   have hp:=prot_of_all_mem hmem
   rw [hf0,hm]; dsimp only [inv]
   refine ⟨hu.1.1,records_of_prot hu.1.2.1 hp,slot20_of_prot hu.1.2.2.1 hp,
     by rw [hreg .x22,if_neg (by decide)]; exact hu.2,?_⟩
   rw [hreg .x28,if_pos rfl,hsp]; change u.getMem (word 0xfbc250 + word 0x38)=word (l + 1)
   rw [show word 0xfbc250 + word 0x38=word 0xfbc288 by decide]; exact hu.1.2.2.2.2
 case tTail =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hin:=mark_in_layer (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)
   have hp:=prot_of_safe_pass key sign m pk sig h hru hin (passMem_of_step (by rw [hq]; rfl) hstep)
   rw [hf0]
   rcases act.1 with hm | hm <;>
     (rw [hm]; exact ⟨hu.1,records_of_prot hu.2.1 hp,slot20_of_prot hu.2.2.1 hp,
       (act.2.1 .x22 (by simp)).trans hu.2.2.2.1,(act.2.1 .x28 (by simp)).trans hu.2.2.2.2⟩)
 case tLi4 =>
   have hf0 : follow l u=l:=by unfold follow; rw [if_neg (mark_ne_tBr_pc (by rw [hq]; decide))]
   have hp:=prot_of_all_mem act.2.2
   rw [hf0,act.1]; dsimp only [inv]
   refine ⟨hu.1,records_of_prot hu.2.1 hp,slot20_of_prot hu.2.2.1 hp,
     by rw [act.2.1 .x22,if_neg (by decide)]; exact hu.2.2.2.1,
     by rw [act.2.1 .x28,if_neg (by decide)]; exact hu.2.2.2.2,?_⟩
   rw [act.2.1 .x10,if_pos rfl,Src.eval,Src.eval,show u.getReg .x0=0 from rfl]; decide
 case tBr =>
   obtain ⟨hl,hrec,h20,h22,h28,h10⟩:=hu
   obtain ⟨hm,hreg,hmem⟩:=act
   have hp:=prot_of_all_mem hmem
   have hpc : u.pc=0x3364:=mark_eq_tBr_pc hq hmod
   have hfol : follow l u=l + 1:=by
     unfold follow; rw [if_pos hpc,h28,word,BitVec.toNat_ofNat]; omega
   have hcmp : CmpOp.ne.eval (u.getReg .x28) (u.getReg .x10)=decide (l + 1 ≠ 4):=by
     rw [h28,h10]; simp only [CmpOp.eval]
     by_cases he : l + 1=4
     · rw [he]; simp
     · have hne : word (l + 1) ≠ word 4:=by
         intro heq; have hv:=congrArg BitVec.toNat heq
         rw [word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at hv; omega
       simp [he,hne]
   rw [hcmp] at hm; rw [hfol]
   by_cases hne : l + 1 ≠ 4
   · rw [if_pos (decide_eq_true hne)] at hm; rw [hm]; dsimp only [inv]
     exact ⟨by omega, records_of_prot hrec hp, slot20_of_prot h20 hp,
       (hreg .x28).trans h28,(hreg .x22).trans h22⟩
   · rw [if_neg (by simp [hne])] at hm; rw [hm]; dsimp only [inv]
     exact records_of_prot hrec hp
theorem holds (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2740)
  (h : Hash) {s : MachineState} {layer : Nat}
  (hr : Reach h verifyImage (Data.start key sign m pk sig) s layer) :
  inv (mark s.pc) s layer:=by
 induction hr with
 | init =>
  have pc0 : (Data.start key sign m pk sig).pc=4096 :=
   entry_pc (submitted (impl key sign verifyImage)) (m,pk,sig)
  rw [pc0]; exact ⟨Data.initial_records key sign m pk sig,rfl⟩
 | ordinary prev hf ho ih =>
  exact step_inv key sign m pk sig h prev ih (Or.inl ⟨_,hf,ho⟩)
 | hash prev hf hz hv ih =>
  exact step_inv key sign m pk sig h prev ih (Or.inr ⟨hf,hz,hv,rfl⟩)
end IvyLayerStoreBands
theorem band_2a80 (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2740)
  (h : Hash) {s : MachineState} {layer : Nat}
  (hr : Reach h verifyImage (Data.start key sign m pk sig) s layer)
  (hpc : s.pc=0x2a80) :
  0xfbc2e0 ≤ (s.getReg .x30 + 0).toNat∧(s.getReg .x30 + 0).toNat + 1 ≤ 0xfbd680:=by
 have hi:=IvyLayerStoreBands.holds key sign m pk sig h hr
 rw [hpc] at hi
 obtain ⟨_,_,_,_,_,k,hk,_,h30⟩:=hi
 have haddr : (s.getReg .x30 + 0).toNat=0xfbc2fa + k:=by
  rw [h30,word,BitVec.toNat_add,BitVec.toNat_ofNat]
  change ((0xfbc2fa + k) % 2 ^ 64 + 0) % 2 ^ 64=_; omega
 omega
theorem band_2b18 (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2740)
  (h : Hash) {s : MachineState} {layer : Nat}
  (hr : Reach h verifyImage (Data.start key sign m pk sig) s layer)
  (hpc : s.pc=0x2b18) :
  0xfbc2e0 ≤ (s.getReg .x25 + 0).toNat∧(s.getReg .x25 + 0).toNat + 1 ≤ 0xfbd680:=by
 have hi:=IvyLayerStoreBands.holds key sign m pk sig h hr
 rw [hpc] at hi
 obtain ⟨hb,_,k,hk,_,h25⟩:=hi
 have hr_le:=(IvyLayerStoreBands.layer_digits_ops hb.1).2.2.2.2.2.2.2.1
 have haddr : (s.getReg .x25 + 0).toNat=0xfbc305 + k:=by
  rw [h25,word,BitVec.toNat_add,BitVec.toNat_ofNat]
  change ((0xfbc305 + k) % 2 ^ 64 + 0) % 2 ^ 64=_; omega
 omega
theorem band_2b70 (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2740)
  (h : Hash) {s : MachineState} {layer : Nat}
  (hr : Reach h verifyImage (Data.start key sign m pk sig) s layer)
  (hpc : s.pc=0x2b70) :
  0xfbc2e0 ≤ (s.getReg .x11 + 16).toNat∧(s.getReg .x11 + 16).toNat + 8 ≤ 0xfbd680:=by
 have ha1:=layer_a1_2b70 key sign m pk sig h hr (by rw [hpc]; decide)
 rw [ha1]; decide
theorem band_2b78 (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2740)
  (h : Hash) {s : MachineState} {layer : Nat}
  (hr : Reach h verifyImage (Data.start key sign m pk sig) s layer)
  (hpc : s.pc=0x2b78) :
  0xfbc2e0 ≤ (s.getReg .x11 + 8).toNat∧(s.getReg .x11 + 8).toNat + 8 ≤ 0xfbd680:=by
 have ha1:=layer_a1_2b70 key sign m pk sig h hr (by rw [hpc]; decide)
 rw [ha1]; decide
theorem band_2b7c (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2740)
  (h : Hash) {s : MachineState} {layer : Nat}
  (hr : Reach h verifyImage (Data.start key sign m pk sig) s layer)
  (hpc : s.pc=0x2b7c) :
  0xfbc2e0 ≤ (s.getReg .x11 + 0).toNat∧(s.getReg .x11 + 0).toNat + 8 ≤ 0xfbd680:=by
 have ha1:=layer_a1_2b70 key sign m pk sig h hr (by rw [hpc]; decide)
 rw [ha1]; decide
theorem band_2ba0 (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2740)
  (h : Hash) {s : MachineState} {layer : Nat}
  (hr : Reach h verifyImage (Data.start key sign m pk sig) s layer)
  (hpc : s.pc=0x2ba0) :
  0xfbc2e0 ≤ (s.getReg .x15 + 0).toNat∧(s.getReg .x15 + 0).toNat + 8 ≤ 0xfbd680:=by
 have hi:=IvyLayerStoreBands.holds key sign m pk sig h hr
 rw [hpc] at hi
 obtain ⟨hb,_,_,k,hk,_,h15⟩:=hi
 have hb_le:=(IvyLayerStoreBands.layer_digits_ops hb.1).2.2.2.2.2.2.2.2.2.1
 have haddr : (s.getReg .x15 + 0).toNat=0xfbd3f8 + 24 * k:=by
  rw [h15,word,BitVec.toNat_add,BitVec.toNat_ofNat]
  change ((0xfbd3f8 + 24 * k) % 2 ^ 64 + 0) % 2 ^ 64=_; omega
 omega
theorem band_2ba4 (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2740)
  (h : Hash) {s : MachineState} {layer : Nat}
  (hr : Reach h verifyImage (Data.start key sign m pk sig) s layer)
  (hpc : s.pc=0x2ba4) :
  0xfbc2e0 ≤ (s.getReg .x15 + 8).toNat∧(s.getReg .x15 + 8).toNat + 8 ≤ 0xfbd680:=by
 have hi:=IvyLayerStoreBands.holds key sign m pk sig h hr
 rw [hpc] at hi
 obtain ⟨hb,_,_,k,hk,_,h15⟩:=hi
 have hb_le:=(IvyLayerStoreBands.layer_digits_ops hb.1).2.2.2.2.2.2.2.2.2.1
 have haddr : (s.getReg .x15 + 8).toNat=0xfbd3f8 + 24 * k + 8:=by
  rw [h15,word,BitVec.toNat_add,BitVec.toNat_ofNat]
  change ((0xfbd3f8 + 24 * k) % 2 ^ 64 + 8) % 2 ^ 64=_; omega
 omega
theorem band_2ba8 (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2740)
  (h : Hash) {s : MachineState} {layer : Nat}
  (hr : Reach h verifyImage (Data.start key sign m pk sig) s layer)
  (hpc : s.pc=0x2ba8) :
  0xfbc2e0 ≤ (s.getReg .x15 + 16).toNat∧(s.getReg .x15 + 16).toNat + 8 ≤ 0xfbd680:=by
 have hi:=IvyLayerStoreBands.holds key sign m pk sig h hr
 rw [hpc] at hi
 obtain ⟨hb,_,_,k,hk,_,h15⟩:=hi
 have hb_le:=(IvyLayerStoreBands.layer_digits_ops hb.1).2.2.2.2.2.2.2.2.2.1
 have haddr : (s.getReg .x15 + 16).toNat=0xfbd3f8 + 24 * k + 16:=by
  rw [h15,word,BitVec.toNat_add,BitVec.toNat_ofNat]
  change ((0xfbd3f8 + 24 * k) % 2 ^ 64 + 16) % 2 ^ 64=_; omega
 omega
theorem band_2ccc (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2740)
  (h : Hash) {s : MachineState} {layer : Nat}
  (hr : Reach h verifyImage (Data.start key sign m pk sig) s layer)
  (hpc : s.pc=0x2ccc) :
  0xfbc2e0 ≤ (s.getReg .x15 + 0).toNat∧(s.getReg .x15 + 0).toNat + 8 ≤ 0xfbd680:=by
 have hi:=IvyLayerStoreBands.holds key sign m pk sig h hr
 rw [hpc] at hi
 obtain ⟨_,_,_,k,hk,_,h15⟩:=hi
 have haddr : (s.getReg .x15 + 0).toNat=0xfbd350 + 24 * k:=by
  rw [h15,word,BitVec.toNat_add,BitVec.toNat_ofNat]
  change ((0xfbd350 + 24 * k) % 2 ^ 64 + 0) % 2 ^ 64=_; omega
 omega
theorem band_2cd0 (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2740)
  (h : Hash) {s : MachineState} {layer : Nat}
  (hr : Reach h verifyImage (Data.start key sign m pk sig) s layer)
  (hpc : s.pc=0x2cd0) :
  0xfbc2e0 ≤ (s.getReg .x15 + 8).toNat∧(s.getReg .x15 + 8).toNat + 8 ≤ 0xfbd680:=by
 have hi:=IvyLayerStoreBands.holds key sign m pk sig h hr
 rw [hpc] at hi
 obtain ⟨_,_,_,k,hk,_,h15⟩:=hi
 have haddr : (s.getReg .x15 + 8).toNat=0xfbd350 + 24 * k + 8:=by
  rw [h15,word,BitVec.toNat_add,BitVec.toNat_ofNat]
  change ((0xfbd350 + 24 * k) % 2 ^ 64 + 8) % 2 ^ 64=_; omega
 omega
theorem band_2cd4 (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2740)
  (h : Hash) {s : MachineState} {layer : Nat}
  (hr : Reach h verifyImage (Data.start key sign m pk sig) s layer)
  (hpc : s.pc=0x2cd4) :
  0xfbc2e0 ≤ (s.getReg .x15 + 16).toNat∧(s.getReg .x15 + 16).toNat + 8 ≤ 0xfbd680:=by
 have hi:=IvyLayerStoreBands.holds key sign m pk sig h hr
 rw [hpc] at hi
 obtain ⟨_,_,_,k,hk,_,h15⟩:=hi
 have haddr : (s.getReg .x15 + 16).toNat=0xfbd350 + 24 * k + 16:=by
  rw [h15,word,BitVec.toNat_add,BitVec.toNat_ofNat]
  change ((0xfbd350 + 24 * k) % 2 ^ 64 + 16) % 2 ^ 64=_; omega
 omega
theorem layer_dynamic_store_bands (key sign : Image) (m : ShrincsGolf.Message)
   (pk : PublicKey) (sig : Bytes 2740) (h : Hash) {s : MachineState} {layer : Nat}
   (hr : Reach h verifyImage (Data.start key sign m pk sig) s layer) :
   (s.pc=0x2a80→ 0xfbc2e0 ≤ (s.getReg .x30 + 0).toNat∧(s.getReg .x30 + 0).toNat + 1 ≤ 0xfbd680) ∧
   (s.pc=0x2b18→ 0xfbc2e0 ≤ (s.getReg .x25 + 0).toNat∧(s.getReg .x25 + 0).toNat + 1 ≤ 0xfbd680) ∧
   (s.pc=0x2b70→ 0xfbc2e0 ≤ (s.getReg .x11 + 16).toNat∧(s.getReg .x11 + 16).toNat + 8 ≤ 0xfbd680) ∧
   (s.pc=0x2b78→ 0xfbc2e0 ≤ (s.getReg .x11 + 8).toNat∧(s.getReg .x11 + 8).toNat + 8 ≤ 0xfbd680) ∧
   (s.pc=0x2b7c→ 0xfbc2e0 ≤ (s.getReg .x11 + 0).toNat∧(s.getReg .x11 + 0).toNat + 8 ≤ 0xfbd680) ∧
   (s.pc=0x2ba0→ 0xfbc2e0 ≤ (s.getReg .x15 + 0).toNat∧(s.getReg .x15 + 0).toNat + 8 ≤ 0xfbd680) ∧
   (s.pc=0x2ba4→ 0xfbc2e0 ≤ (s.getReg .x15 + 8).toNat∧(s.getReg .x15 + 8).toNat + 8 ≤ 0xfbd680) ∧
   (s.pc=0x2ba8→ 0xfbc2e0 ≤ (s.getReg .x15 + 16).toNat∧(s.getReg .x15 + 16).toNat + 8 ≤ 0xfbd680) ∧
   (s.pc=0x2ccc→ 0xfbc2e0 ≤ (s.getReg .x15 + 0).toNat∧(s.getReg .x15 + 0).toNat + 8 ≤ 0xfbd680) ∧
   (s.pc=0x2cd0→ 0xfbc2e0 ≤ (s.getReg .x15 + 8).toNat∧(s.getReg .x15 + 8).toNat + 8 ≤ 0xfbd680) ∧
   (s.pc=0x2cd4→ 0xfbc2e0 ≤ (s.getReg .x15 + 16).toNat∧(s.getReg .x15 + 16).toNat + 8 ≤ 0xfbd680) :=
 ⟨band_2a80 key sign m pk sig h hr,band_2b18 key sign m pk sig h hr,
  band_2b70 key sign m pk sig h hr,band_2b78 key sign m pk sig h hr,
  band_2b7c key sign m pk sig h hr,band_2ba0 key sign m pk sig h hr,
  band_2ba4 key sign m pk sig h hr,band_2ba8 key sign m pk sig h hr,
  band_2ccc key sign m pk sig h hr,band_2cd0 key sign m pk sig h hr,
  band_2cd4 key sign m pk sig h hr⟩
end A156.EntryReads
end


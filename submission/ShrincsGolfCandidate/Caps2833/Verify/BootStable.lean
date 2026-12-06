import ShrincsGolfCandidate.Caps2833.Verify.CarryControl
import ShrincsGolfCandidate.Caps2833.Logical.Count
import ShrincsGolfCandidate.F5_2871.Machine.Base

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Verify.HtStart
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
def outside (q:Word):Prop:=q.toNat<sp.toNat ∨ caller.toNat≤q.toNat
private theorem blocked (q:Word) (h:outside q) (o:Word) (less:o.toNat<400):q≠sp+o:=by
 intro e;have eq:=congrArg BitVec.toNat e
 change q.toNat<14679664 ∨14680064≤q.toNat at h
 rw [BitVec.toNat_add,show sp.toNat=14679664 from rfl,Nat.mod_eq_of_lt (by omega)] at eq
 omega
theorem frame_stack (s:MachineState) (ss:s.getReg .x2=caller):(frame s).getReg .x2=sp:=by
 change s.getReg .x2+0xfffffffffffffe70#64=sp;rw [ss];rfl

private theorem keep1464 (s:MachineState) (stack:s.getReg .x2=caller) (q:Word) (out:outside q):
    (b1464 s).getMem q=s.getMem q:=by
  rw [memory1464 s stack];repeat' rw [if_neg (blocked q out _ (by decide))]
private theorem keep1494 (s:MachineState) (stack:s.getReg .x2=sp) (q:Word) (out:outside q):
    (b1494 s).getMem q=s.getMem q:=by
  rw [memory1494 s stack];repeat' rw [if_neg (blocked q out _ (by decide))]
private theorem keep14c4 (s:MachineState) (stack:s.getReg .x2=sp) (q:Word) (out:outside q):
    (b14c4 s).getMem q=s.getMem q:=by
  rw [memory14c4 s stack];repeat' rw [if_neg (blocked q out _ (by decide))]
private theorem keep14f4 (s:MachineState) (stack:s.getReg .x2=sp) (q:Word) (out:outside q):
    (b14f4 s).getMem q=s.getMem q:=by
  rw [memory14f4 s stack];repeat' rw [if_neg (blocked q out _ (by decide))]
private theorem keep1524 (s:MachineState) (stack:s.getReg .x2=sp) (q:Word) (out:outside q):
    (b1524 s).getMem q=s.getMem q:=by
  rw [memory1524 s stack];repeat' rw [if_neg (blocked q out _ (by decide))]
private theorem keep1554 (s:MachineState) (stack:s.getReg .x2=sp) (q:Word) (out:outside q):
    (b1554 s).getMem q=s.getMem q:=by
  rw [memory1554 s stack];repeat' rw [if_neg (blocked q out _ (by decide))]
theorem stable (s:MachineState) (ss:s.getReg .x2=caller) (a:Word) (out:outside a):
    (copied s).getMem a=s.getMem a ∧ (start s).getMem a=s.getMem a:=by
  have fp:=frame_stack s ss
  have f:=keep1464 s ss a out
  have c:=(keep1494 (frame s) fp a out).trans f
  have d:=(keep14c4 (copied s) fp a out).trans c
  have e:=(keep14f4 (routed s) fp a out).trans d
  have g:=(keep1524 (pointers s) fp a out).trans e
  exact ⟨c,(keep1554 (table s) fp a out).trans g⟩
#print axioms stable
end ShrincsGolfCandidate.Caps2833.Verify.HtStart
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.HtStart
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
theorem cell1554_8 (s:MachineState) (hs:s.getReg .x2=sp):
    (b1554 s).getMem (sp+8#64)=s.getMem (sp+8#64):=by
  rw [memory1554 s hs] <;>rfl
theorem cell1524_8 (s:MachineState) (hs:s.getReg .x2=sp):
    (b1524 s).getMem (sp+8#64)=s.getMem (sp+8#64):=by
  rw [memory1524 s hs] <;>rfl
theorem cell14f4_8 (s:MachineState) (hs:s.getReg .x2=sp):
    (b14f4 s).getMem (sp+8#64)=s.getReg .x14:=by
  rw [memory14f4 s hs] <;>rfl
theorem cell1554_16 (s:MachineState) (hs:s.getReg .x2=sp):
    (b1554 s).getMem (sp+16#64)=s.getReg .x10:=by
  rw [memory1554 s hs] <;>rfl
theorem cell1554_24 (s:MachineState) (hs:s.getReg .x2=sp):
    (b1554 s).getMem (sp+24#64)=s.getMem (sp+24#64):=by
  rw [memory1554 s hs] <;>rfl
theorem cell1524_24 (s:MachineState) (hs:s.getReg .x2=sp):
    (b1524 s).getMem (sp+24#64)=0xffc578#64:=by
  rw [memory1524 s hs] <;>rfl
theorem cell1554_32 (s:MachineState) (hs:s.getReg .x2=sp):
    (b1554 s).getMem (sp+32#64)=s.getMem (sp+32#64):=by
  rw [memory1554 s hs] <;>rfl
theorem cell1524_32 (s:MachineState) (hs:s.getReg .x2=sp):
    (b1524 s).getMem (sp+32#64)=s.getMem (sp+32#64):=by
  rw [memory1524 s hs] <;>rfl
theorem cell14f4_32 (s:MachineState) (hs:s.getReg .x2=sp):
    (b14f4 s).getMem (sp+32#64)=s.getReg .x14<<<2:=by
  rw [memory14f4 s hs] <;>rfl
theorem cell1554_40 (s:MachineState) (hs:s.getReg .x2=sp):
    (b1554 s).getMem (sp+40#64)=s.getMem (sp+40#64):=by
  rw [memory1554 s hs] <;>rfl
theorem cell1524_40 (s:MachineState) (hs:s.getReg .x2=sp):
    (b1524 s).getMem (sp+40#64)=s.getReg .x10+s.getReg .x14:=by
  rw [memory1524 s hs] <;>rfl
theorem cell1554_48 (s:MachineState) (hs:s.getReg .x2=sp):
    (b1554 s).getMem (sp+48#64)=s.getMem (sp+48#64):=by
  rw [memory1554 s hs] <;>rfl
theorem cell1524_48 (s:MachineState) (hs:s.getReg .x2=sp):
    (b1524 s).getMem (sp+48#64)=s.getMem (sp+48#64):=by
  rw [memory1524 s hs] <;>rfl
theorem cell14f4_48 (s:MachineState) (hs:s.getReg .x2=sp):
    (b14f4 s).getMem (sp+48#64)=s.getReg .x11 ^^^ 0xffffffffffffffff#64:=by
  rw [memory14f4 s hs] <;>rfl
theorem cell1554_104 (s:MachineState) (hs:s.getReg .x2=sp):
    (b1554 s).getMem (sp+104#64)=s.getMem (sp+104#64):=by
  rw [memory1554 s hs] <;>rfl
theorem cell1524_104 (s:MachineState) (hs:s.getReg .x2=sp):
    (b1524 s).getMem (sp+104#64)=s.getMem (sp+104#64):=by
  rw [memory1524 s hs] <;>rfl
theorem cell14f4_104 (s:MachineState) (hs:s.getReg .x2=sp):
    (b14f4 s).getMem (sp+104#64)=s.getReg .x14<<<4:=by
  rw [memory14f4 s hs] <;>rfl
theorem cell1554_112 (s:MachineState) (hs:s.getReg .x2=sp):
    (b1554 s).getMem (sp+112#64)=0x1800000000#64:=by
  rw [memory1554 s hs] <;>rfl
theorem cell1554_392 (s:MachineState) (hs:s.getReg .x2=sp):
    (b1554 s).getMem (sp+392#64)=s.getMem (sp+392#64):=by
  rw [memory1554 s hs] <;>rfl
theorem cell1524_392 (s:MachineState) (hs:s.getReg .x2=sp):
    (b1524 s).getMem (sp+392#64)=s.getMem (sp+392#64):=by
  rw [memory1524 s hs] <;>rfl
theorem cell14f4_392 (s:MachineState) (hs:s.getReg .x2=sp):
    (b14f4 s).getMem (sp+392#64)=s.getMem (sp+392#64):=by
  rw [memory14f4 s hs] <;>rfl
theorem cell14c4_392 (s:MachineState) (hs:s.getReg .x2=sp):
    (b14c4 s).getMem (sp+392#64)=s.getMem (sp+392#64):=by
  rw [memory14c4 s hs] <;>rfl
theorem cell1494_392 (s:MachineState) (hs:s.getReg .x2=sp):
    (b1494 s).getMem (sp+392#64)=s.getMem (sp+392#64):=by
  rw [memory1494 s hs] <;>rfl
theorem cell1464_392 (s:MachineState) (hs:s.getReg .x2=caller):
    (b1464 s).getMem (sp+392#64)=s.getReg .x1:=by
  rw [memory1464 s hs] <;>rfl
theorem cell1554_192 (s:MachineState) (hs:s.getReg .x2=sp):
    (b1554 s).getMem (sp+192#64)=s.getMem (sp+192#64):=by
  rw [memory1554 s hs] <;>rfl
theorem cell1524_192 (s:MachineState) (hs:s.getReg .x2=sp):
    (b1524 s).getMem (sp+192#64)=s.getMem (sp+192#64):=by
  rw [memory1524 s hs] <;>rfl
theorem cell14f4_192 (s:MachineState) (hs:s.getReg .x2=sp):
    (b14f4 s).getMem (sp+192#64)=s.getMem (sp+192#64):=by
  rw [memory14f4 s hs] <;>rfl
theorem cell14c4_192 (s:MachineState) (hs:s.getReg .x2=sp):
    (b14c4 s).getMem (sp+192#64)=s.getMem (sp+192#64):=by
  rw [memory14c4 s hs] <;>rfl
theorem cell1494_192 (s:MachineState) (hs:s.getReg .x2=sp):
    (b1494 s).getMem (sp+192#64)=s.getMem 0x1080#64:=by
  rw [memory1494 s hs] <;>rfl
theorem cell1554_184 (s:MachineState) (hs:s.getReg .x2=sp):
    (b1554 s).getMem (sp+184#64)=s.getMem (sp+184#64):=by
  rw [memory1554 s hs] <;>rfl
theorem cell1524_184 (s:MachineState) (hs:s.getReg .x2=sp):
    (b1524 s).getMem (sp+184#64)=s.getMem (sp+184#64):=by
  rw [memory1524 s hs] <;>rfl
theorem cell14f4_184 (s:MachineState) (hs:s.getReg .x2=sp):
    (b14f4 s).getMem (sp+184#64)=s.getMem (sp+184#64):=by
  rw [memory14f4 s hs] <;>rfl
theorem cell14c4_184 (s:MachineState) (hs:s.getReg .x2=sp):
    (b14c4 s).getMem (sp+184#64)=s.getMem (sp+184#64):=by
  rw [memory14c4 s hs] <;>rfl
theorem cell1494_184 (s:MachineState) (hs:s.getReg .x2=sp):
    (b1494 s).getMem (sp+184#64)=s.getMem 0x1088#64:=by
  rw [memory1494 s hs] <;>rfl
theorem cell1554_176 (s:MachineState) (hs:s.getReg .x2=sp):
    (b1554 s).getMem (sp+176#64)=s.getMem (sp+176#64):=by
  rw [memory1554 s hs] <;>rfl
theorem cell1524_176 (s:MachineState) (hs:s.getReg .x2=sp):
    (b1524 s).getMem (sp+176#64)=s.getMem (sp+176#64):=by
  rw [memory1524 s hs] <;>rfl
theorem cell14f4_176 (s:MachineState) (hs:s.getReg .x2=sp):
    (b14f4 s).getMem (sp+176#64)=s.getMem (sp+176#64):=by
  rw [memory14f4 s hs] <;>rfl
theorem cell14c4_176 (s:MachineState) (hs:s.getReg .x2=sp):
    (b14c4 s).getMem (sp+176#64)=s.getMem (sp+176#64):=by
  rw [memory14c4 s hs] <;>rfl
theorem cell1494_176 (s:MachineState) (hs:s.getReg .x2=sp):
    (b1494 s).getMem (sp+176#64)=s.getMem 0x1090#64:=by
  rw [memory1494 s hs] <;>rfl
theorem cell1554_168 (s:MachineState) (hs:s.getReg .x2=sp):
    (b1554 s).getMem (sp+168#64)=s.getMem (sp+168#64):=by
  rw [memory1554 s hs] <;>rfl
theorem cell1524_168 (s:MachineState) (hs:s.getReg .x2=sp):
    (b1524 s).getMem (sp+168#64)=s.getMem (sp+168#64):=by
  rw [memory1524 s hs] <;>rfl
theorem cell14f4_168 (s:MachineState) (hs:s.getReg .x2=sp):
    (b14f4 s).getMem (sp+168#64)=s.getMem (sp+168#64):=by
  rw [memory14f4 s hs] <;>rfl
theorem cell14c4_168 (s:MachineState) (hs:s.getReg .x2=sp):
    (b14c4 s).getMem (sp+168#64)=s.getReg .x11:=by
  rw [memory14c4 s hs] <;>rfl
#print axioms cell1464_392
end ShrincsGolfCandidate.Caps2833.Verify.HtStart
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Projection
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxHeartbeats 1500000

def residue (c d : Word) : Word :=
  rv64_remu ((rv64_remu c 36079#64) + ((rv64_remu d 36079#64) * 22193#64)) 36079#64

theorem rem_value (x : Word) : (rv64_remu x 36079#64).toNat=x.toNat%36079 := by
  simp [rv64_remu, BitVec.toNat_umod]

theorem residue_value (c d : Word) : (residue c d).toNat=(c.toNat+2^64*d.toNat)%36079 := by
  unfold residue
  rw [rem_value,BitVec.toNat_add]
  have prod : (((rv64_remu d 36079#64) * 22193#64)).toNat=d.toNat%36079*22193 := by
    change ((rv64_remu d 36079#64)*22193#64).toNat=_
    rw [BitVec.toNat_mul,rem_value,show (22193#64).toNat=22193 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  rw [prod,rem_value]
  have small : c.toNat%36079+d.toNat%36079*22193<2^64 := by omega
  rw [Nat.mod_eq_of_lt small]
  conv_rhs => rw [Nat.add_mod,Nat.mul_mod]
  rw [show (2^64)%36079=22193 by decide,Nat.mul_comm 22193]
  omega

def wordAt (raw : BitVec 256) (i : Nat) : Word := raw.extractLsb' (64*i) 64

theorem high_halves (raw : BitVec 256) :
    (wordAt raw 2).toNat+2^64*(wordAt raw 3).toNat=raw.toNat/2^128 := by
  have high:=raw.isLt
  simp only [wordAt,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  norm_num at *;omega

def triple (bits : Nat) (raw : BitVec 256) : Word × Word × Word :=
  (wordAt raw 0,(wordAt raw 1 <<< (64-bits)) >>> (64-bits),residue (wordAt raw 2) (wordAt raw 3))

def value (bits : Nat) (a : Word × Word × Word) := a.1.toNat+2^64*a.2.1.toNat+2^(64+bits)*a.2.2.toNat

theorem project_eq (bits : Nat) (hb : bits=48 ∨ bits=49) (raw : BitVec 256) :
    value bits (triple bits raw)=Logical.project (64+bits) raw := by
  obtain rfl|rfl := hb <;>
    simp only [value,triple,residue_value,high_halves,Logical.project] <;>
    rw [ShrincsGolfCandidate.F5_2871.Machine.Base.bv_shl_shr_toNat _ _ (by decide)] <;>
    simp only [wordAt,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow] <;>
    norm_num <;> omega

#print axioms residue_value
#print axioms project_eq
end ShrincsGolfCandidate.Caps2833.Verify.Projection
end

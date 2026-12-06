import ShrincsGolfCandidate.Caps2833.Signer.KGLayerLeafLength
import ShrincsGolfCandidate.Caps2833.Signer.KGLayerLeafState
import ShrincsGolfCandidate.Caps2833.Signer.DigestOutput

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafPrologue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

private theorem first_format (s:MachineState) (stack:s.getReg .x2=caller) (q:Word):
    (b1670 s).getMem q=
      if q=sp+520#64 then s.getReg .x26 else
      if q=sp+528#64 then s.getReg .x25 else
      if q=sp+536#64 then s.getReg .x24 else
      if q=sp+544#64 then s.getReg .x23 else
      if q=sp+552#64 then s.getReg .x22 else
      if q=sp+560#64 then s.getReg .x21 else
      if q=sp+568#64 then s.getReg .x20 else
      if q=sp+576#64 then s.getReg .x19 else
      if q=sp+584#64 then s.getReg .x18 else
      if q=sp+592#64 then s.getReg .x9 else
      if q=sp+600#64 then s.getReg .x8 else
      s.getMem q:=by
  simp only [b1670,b1670Sym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval,stack]
  rfl

private theorem first_saved (s:MachineState) (stack:s.getReg .x2=caller) (r:Reg) (off:Nat)
    (slot:LeafHash.slot r=some off) (earlier:off≠512):
    (b1670 s).getMem (sp+.ofNat 64 off)=s.getReg r:=by
  rw [first_format s stack]
  cases r <;>simp [LeafHash.slot] at slot <;>subst off <;>first | contradiction | rfl

private theorem second_format (s:MachineState) (stack:s.getReg .x2=sp) (q:Word):
    (b16a0 s).getMem q=
       if q=sp+408#64 then 0#64 else if q=sp+400#64 then 0#64 else
       if q=sp+392#64 then 0#64 else if q=sp+384#64 then 0#64 else
       if q=sp+376#64 then 0#64 else if q=sp+368#64 then 0#64 else
       if q=sp+360#64 then 0#64 else if q=sp+512#64 then s.getReg .x27 else s.getMem q:=by
  simp only [b16a0,b16a0Sym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval,stack]

private theorem range (s:MachineState) (stack:s.getReg .x2=caller):
    (b1670 s).getReg .x2=sp:=by
  change s.getReg .x2+0xfffffffffffffda0#64=sp;rw [stack];rfl

theorem saved (s:MachineState) (stack:s.getReg .x2=caller) : LeafHash.Saved s (lengthState s) :=by
  intro r o ho
  change (b16a0 (b1670 s)).getMem (sp+.ofNat 64 o)=s.getReg r
  let a:=b1670 s
  rw [second_format _ (range s stack)]
  by_cases last:o=512
  · subst o
    have reg:r=.x27:=by cases r <;>simp_all [LeafHash.slot]
    subst r;rfl
  · have size:520≤o ∧ o≤600:=by cases r <;>simp [LeafHash.slot] at ho <;>omega
    have no (value:Word) (h:value.toNat≤512):sp+.ofNat 64 o≠sp+value:=by
      intro e
      have eq:=congrArg BitVec.toNat e
      rw [BitVec.toNat_add,BitVec.toNat_add,show sp.toNat=14679168 from rfl,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at eq
      omega
    repeat' rw [if_neg (no _ (by decide))]
    exact first_saved s stack r o ho last

theorem initialized (s:MachineState) (stack:s.getReg .x2=caller) (off:Nat)
    (inside:360≤off ∧ off≤408) (aligned:off%8=0):
    (lengthState s).getMem (sp+.ofNat 64 off)=0#64:=by
  change (b16a0 (b1670 s)).getMem (sp+.ofNat 64 off)=0#64
  rw [second_format _ (range s stack)]
  have possibilities:off=360 ∨off=368 ∨off=376 ∨off=384 ∨off=392 ∨off=400 ∨off=408:=by omega
  rcases possibilities with e|e|e|e|e|e|e <;>subst off <;>rfl

theorem outside (s:MachineState) (ss:s.getReg .x2=caller) (a:Word) (out:a.toNat<sp.toNat ∨ caller.toNat≤a.toNat) :
    (lengthState s).getMem a=s.getMem a:=by
  rcases out with small|high
  · have B (off:Word) (h:off.toNat<608) : a≠sp+off:=by
      intro e;rw [e] at small
      rw [BitVec.toNat_add,show sp.toNat=14679168 from rfl,Nat.mod_eq_of_lt (by omega)] at small
      omega
    have base:caller+0xfffffffffffffda0#64=sp:=rfl
    change (head s).getMem a=_
    simp only [head,b16d0,b16a0,b1670,Result.toState_getMem,Result.toState_getReg,
      b16d0Sym.res,b16a0Sym.res,b1670Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,RegFile.get,ss,base]
    have C (off:Word) (h:sp.toNat≤(caller+off).toNat):a≠caller+off:=by intro e;rw [e] at small;omega
    repeat' first | rw [if_neg (B _ (by decide))] | rw [if_neg (C _ (by decide))] | rfl
  · exact memory_high s ss a high
#check saved
#check outside
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafPrologue
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer.Digest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Verify.Projection
open ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The signer packs the two high node components into its high 64-bit register. -/
theorem packed_value (raw : BitVec 256) :
    (ShrincsGolfCandidate.Caps2833.Verify.Projection.wordAt raw 0).toNat+2^64*(packedHi raw).toNat = Logical.project 112 raw := by
  have p := project_eq 48 (Or.inl rfl) raw
  change (ShrincsGolfCandidate.Caps2833.Verify.Projection.wordAt raw 0).toNat+2^64*(packedHi raw).toNat = Logical.project (64+48) raw
  rw [←p]
  let y := (triple 48 raw).2.1
  let q := (triple 48 raw).2.2
  have low : y.toNat<2^48 := by
    change (((ShrincsGolfCandidate.Caps2833.Verify.Projection.wordAt raw 1) <<< 16) >>> 16).toNat<2^48
    rw [bv_shl_shr_toNat _ _ (by decide)]
    exact Nat.mod_lt _ (by decide)
  have high : q.toNat<36079 := by
    change (residue (ShrincsGolfCandidate.Caps2833.Verify.Projection.wordAt raw 2) (ShrincsGolfCandidate.Caps2833.Verify.Projection.wordAt raw 3)).toNat<36079
    rw [residue_value];omega
  have e : ((q <<< 48)|||y).toNat=q.toNat*2^48+y.toNat := by
    rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
    simpa [Nat.shiftLeft_eq] using (Nat.shiftLeft_add_eq_or_of_lt (i:=48) (b:=y.toNat) low q.toNat).symm
  change (ShrincsGolfCandidate.Caps2833.Verify.Projection.wordAt raw 0).toNat+2^64*((q <<< 48)|||y).toNat =
    (ShrincsGolfCandidate.Caps2833.Verify.Projection.wordAt raw 0).toNat+2^64*y.toNat+2^(64+48)*q.toNat
  rw [e];omega

#print axioms packed_value
end ShrincsGolfCandidate.Caps2833.Signer.Digest
end

import ShrincsGolfCandidate.Caps2833.Signer.SignLeafLeafSaved
import ShrincsGolfCandidate.Caps2833.Signer.SignLeafLeafState
import ShrincsGolfCandidate.Caps2833.Signer.KGLayerLeafSpills

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafPrologue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

private theorem first_format (s:MachineState) (stack:s.getReg .x2=caller) (q:Word):
    (b2298 s).getMem q=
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
  simp only [b2298,b2298Sym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval,stack]
  rfl

private theorem first_saved (s:MachineState) (stack:s.getReg .x2=caller) (r:Reg) (off:Nat)
    (slot:LeafHash.slot r=some off) (earlier:off≠512):
    (b2298 s).getMem (sp+.ofNat 64 off)=s.getReg r:=by
  rw [first_format s stack]
  cases r <;>simp [LeafHash.slot] at slot <;>subst off <;>first | contradiction | rfl

private theorem second_format (s:MachineState) (stack:s.getReg .x2=sp) (q:Word):
    (b22c8 s).getMem q=
       if q=sp+408#64 then 0#64 else if q=sp+400#64 then 0#64 else
       if q=sp+392#64 then 0#64 else if q=sp+384#64 then 0#64 else
       if q=sp+376#64 then 0#64 else if q=sp+368#64 then 0#64 else
       if q=sp+360#64 then 0#64 else if q=sp+512#64 then s.getReg .x27 else s.getMem q:=by
  simp only [b22c8,b22c8Sym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval,stack]

private theorem range (s:MachineState) (stack:s.getReg .x2=caller):
    (b2298 s).getReg .x2=sp:=by
  change s.getReg .x2+0xfffffffffffffda0#64=sp;rw [stack];rfl

theorem saved (s:MachineState) (stack:s.getReg .x2=caller) : LeafHash.Saved s (lengthState s) :=by
  intro r o ho
  change (b22c8 (b2298 s)).getMem (sp+.ofNat 64 o)=s.getReg r
  let a:=b2298 s
  rw [second_format _ (range s stack)]
  by_cases last:o=512
  · subst o
    have reg:r=.x27:=by cases r <;>simp_all [LeafHash.slot]
    subst r;rfl
  · have size:520≤o ∧ o≤600:=by cases r <;>simp [LeafHash.slot] at ho <;>omega
    have no (value:Word) (h:value.toNat≤512):sp+.ofNat 64 o≠sp+value:=by
      intro e
      have eq:=congrArg BitVec.toNat e
      rw [BitVec.toNat_add,BitVec.toNat_add,show sp.toNat=14678832 from rfl,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at eq
      omega
    repeat' rw [if_neg (no _ (by decide))]
    exact first_saved s stack r o ho last

theorem initialized (s:MachineState) (stack:s.getReg .x2=caller) (off:Nat)
    (inside:360≤off ∧ off≤408) (aligned:off%8=0):
    (lengthState s).getMem (sp+.ofNat 64 off)=0#64:=by
  change (b22c8 (b2298 s)).getMem (sp+.ofNat 64 off)=0#64
  rw [second_format _ (range s stack)]
  have possibilities:off=360 ∨off=368 ∨off=376 ∨off=384 ∨off=392 ∨off=400 ∨off=408:=by omega
  rcases possibilities with e|e|e|e|e|e|e <;>subst off <;>rfl

theorem outside (s:MachineState) (ss:s.getReg .x2=caller) (a:Word) (out:a.toNat<sp.toNat ∨ caller.toNat≤a.toNat) :
    (lengthState s).getMem a=s.getMem a:=by
  rcases out with small|high
  · have B (off:Word) (h:off.toNat<608) : a≠sp+off:=by
      intro e;rw [e] at small
      rw [BitVec.toNat_add,show sp.toNat=14678832 from rfl,Nat.mod_eq_of_lt (by omega)] at small
      omega
    have base:caller+0xfffffffffffffda0#64=sp:=rfl
    change (head s).getMem a=_
    simp only [head,b22f8,b22c8,b2298,Result.toState_getMem,Result.toState_getReg,
      b22f8Sym.res,b22c8Sym.res,b2298Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,RegFile.get,ss,base]
    have C (off:Word) (h:sp.toNat≤(caller+off).toNat):a≠caller+off:=by intro e;rw [e] at small;omega
    repeat' first | rw [if_neg (B _ (by decide))] | rw [if_neg (C _ (by decide))] | rfl
  · exact memory_high s ss a high
#check saved
#check outside
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafPrologue
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.TreeNodes
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Base
open Verify.Projection
set_option autoImplicit false
set_option maxHeartbeats 1300000
abbrev arena (index : Nat) : Word := .ofNat 64 (0x20000+24*index)

def has (s : MachineState) (index : Nat) (raw : BitVec 256) : Prop :=
  (s.getMem (arena index),s.getMem (arena index+8),s.getMem (arena index+16))=triple 48 raw

theorem words (raw : BitVec 256) :
    (triple 48 raw).1=BitVec.ofNat 64 (Logical.project 112 raw) ∧
    ((triple 48 raw).2.2 <<< 48 ||| (triple 48 raw).2.1)=BitVec.ofNat 64 ((Logical.project 112 raw)/2^64) := by
  have full:=Digest.packed_value raw
  have small:=(ShrincsGolfCandidate.Caps2833.Verify.Projection.wordAt raw 0).isLt
  have high:=(Digest.packedHi raw).isLt
  constructor
  · change ShrincsGolfCandidate.Caps2833.Verify.Projection.wordAt raw 0=_
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  · change Digest.packedHi raw=_
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega

theorem nodeWords (s : MachineState) (i : Nat) (raw : BitVec 256) (r : has s i raw) :
    s.getMem (arena i)=BitVec.ofNat 64 (Logical.project 112 raw) ∧
    (s.getMem (arena i+16) <<< 48 ||| s.getMem (arena i+8))=
       BitVec.ofNat 64 ((Logical.project 112 raw)/2^64) := by
  unfold has at r
  have e0:=congrArg Prod.fst r
  have e1:=congrArg (fun p : Word×Word×Word=>p.2.1) r
  have e2:=congrArg (fun p : Word×Word×Word=>p.2.2) r
  dsimp only at e0 e1 e2
  rw [e0,e1,e2]
  exact words raw

theorem span (i : Fin 2048) (k : Fin 3) : accessValid (arena i+BitVec.ofNat 64 (8*k.val)) 8=true ∧
    (arena i+BitVec.ofNat 64 (8*k.val)).toNat<0x30000 := by
  have a:=i.isLt
  have b:=k.isLt
  have val:(arena i+BitVec.ofNat 64 (8*k.val)).toNat=0x20000+24*i.val+8*k.val := by
    simp only [arena,BitVec.toNat_add,BitVec.toNat_ofNat];omega
  simp [accessValid,rangeValid,val,MEMORY_BYTES];omega

#print axioms nodeWords
#print axioms span
end ShrincsGolfCandidate.Caps2833.Signer.TreeNodes
end

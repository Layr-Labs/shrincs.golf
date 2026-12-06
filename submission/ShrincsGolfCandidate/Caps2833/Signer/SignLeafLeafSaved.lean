import ShrincsGolfCandidate.Caps2833.Signer.KGLayerLeafLength

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafPrologue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open Logical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem memory_high (s : MachineState) (ss:s.getReg .x2=caller) (a : Word) (high:caller.toNat≤a.toNat) :
    (head s).getMem a=s.getMem a := by
  have below (o : Nat) (ho:o<608) : a≠sp+BitVec.ofNat 64 o := by
    intro e
    have q:=congrArg BitVec.toNat e
    change 0xdffd90≤a.toNat at high
    rw [BitVec.toNat_add,show sp.toNat=0xdffb30 from rfl,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at q
    omega
  have B (off : Word) (h:off.toNat<608) : a≠sp+off:=by simpa using below off.toNat h
  have base : caller+0xfffffffffffffda0#64=sp:=rfl
  simp only [head,b22f8,b22c8,b2298,Result.toState_getMem,Result.toState_getReg,
    b22f8Sym.res,b22c8Sym.res,b2298Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,RegFile.get,ss,base]
  have C (off:Word) (lo:(caller+off).toNat<caller.toNat) : a≠caller+off:=by
    intro e;rw [e] at high;omega
  repeat' first | rw [if_neg (B _ (by decide))] | rw [if_neg (C _ (by decide))] | rfl

#check memory_high
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafPrologue
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafPrologue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open Logical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem read_length (s : MachineState) (r : Bool) (l : Fin 4) (ss:s.getReg .x2=caller)
    (rom:(s.getWord32 (lenSlot r l)).toNat=(params r l.val).len) (addr:(head s).getReg .x10=lenSlot r l) :
    (lengthState s).getReg .x28=.ofNat 64 (params r l.val).len := by
  have same:(head s).getWord32 (lenSlot r l)=s.getWord32 (lenSlot r l):=by
    unfold MachineState.getWord32
    rw [memory_high s ss _ (inData r l).2.2]
  change LoadKind.read (head s) ((head s).getReg .x10+signExtend12 0#12) .wu=_
  have noOffset (x:Word) : x+signExtend12 0#12=x:=by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,show (signExtend12 0#12).toNat=0 from rfl,Nat.add_zero,Nat.mod_eq_of_lt x.isLt]
  rw [noOffset,addr]
  change ((head s).getWord32 (lenSlot r l)).zeroExtend 64=_
  rw [same]
  apply BitVec.eq_of_toNat_eq
  have obs: (s.getWord32 (lenSlot r l)).toNat=(params r l.val).len:=rom
  simp [BitVec.toNat_setWidth,BitVec.toNat_ofNat,obs]

#check read_length
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafPrologue
end

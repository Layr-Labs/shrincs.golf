import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Loaded

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine
open Memory ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem addrValue (op : Bool) (off : Nat) (inside : off≤sizeFor op) :
    (baseFor op+BitVec.ofNat 64 off).toNat=(baseFor op).toNat+off := by
  have t : sizeFor op≤440000 := by cases op <;> decide
  have b : (baseFor op).toNat≤16777216 := by cases op <;> decide
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem location (op : Bool) (off : Nat) (inside : off≤sizeFor op) :
    alignToDword (baseFor op+BitVec.ofNat 64 off) = baseFor op+BitVec.ofNat 64 (8*(off/8)) ∧
    byteOffset (baseFor op+BitVec.ofNat 64 off) = off%8 := by
  have a : (baseFor op).toNat%8=0 := by cases op <;> decide
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,addrValue op off inside,addrValue op _ (by omega)]
    omega
  · rw [byteOffset_eq,addrValue op off inside]
    omega

theorem Loaded.subword {op : Bool} {s : MachineState} (rom : Loaded op s) (off : Nat)
    (inside : off<sizeFor op) :
    s.getMem (alignToDword (baseFor op+BitVec.ofNat 64 off))=packed op (8*(off/8)) 64 := by
  rw [(location op off (by omega)).1]
  apply rom.word _ (by omega)
  have t : sizeFor op%8=0 := by cases op <;> decide
  omega

theorem Loaded.word32 {op : Bool} {s : MachineState} (rom : Loaded op s) (off : Nat)
    (aligned : off%4=0) (inside : off+4≤sizeFor op) :
    s.getWord32 (baseFor op+BitVec.ofNat 64 off)=packed op off 32 := by
  rw [MachineState.getWord32,rom.subword off (by omega),(location op off (by omega)).2]
  let p:=packed op (8*(off/8)) 64
  have slice : extractWord32 p (off%8/4)=p.extractLsb' (8*(off%8)) 32 := by
    have e : off%8/4*32=8*(off%8) := by omega
    change (p >>> (off%8/4*32)).truncate 32=_
    rw [e]; rfl
  rw [slice,show p.extractLsb' (8*(off%8)) 32=packed op (8*(off/8)+off%8) 32 from
    packed_slice op (by omega) (by omega),show 8*(off/8)+off%8=off by omega]

theorem Loaded.halfword {op : Bool} {s : MachineState} (rom : Loaded op s) (off : Nat)
    (aligned : off%2=0) (inside : off+2≤sizeFor op) :
    s.getHalfword (baseFor op+BitVec.ofNat 64 off)=packed op off 16 := by
  rw [MachineState.getHalfword,rom.subword off (by omega),(location op off (by omega)).2]
  let p:=packed op (8*(off/8)) 64
  have slice : extractHalfword p (off%8/2)=p.extractLsb' (8*(off%8)) 16 := by
    have e : off%8/2*16=8*(off%8) := by omega
    change (p >>> (off%8/2*16)).truncate 16=_
    rw [e]; rfl
  rw [slice,show p.extractLsb' (8*(off%8)) 16=packed op (8*(off/8)+off%8) 16 from
    packed_slice op (by omega) (by omega),show 8*(off/8)+off%8=off by omega]

#print axioms Loaded.word32
#print axioms Loaded.halfword
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine

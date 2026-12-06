import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.Cell
import ShrincsGolfCandidate.F5_2871.Machine.Base

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine
open Memory ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000

def dataFor (op : Bool) := if op then signData else verifyData
def sizeFor (op : Bool) : Nat := if op then 439936 else 440000
def baseFor (op : Bool) : Word := if op then 16337280#64 else 16337216#64

def packed (op : Bool) (off bits : Nat) : BitVec bits :=
  .ofNat bits ((chunkFor op (off/256)) >>> (8*(off%256)))

theorem packed_toNat (op : Bool) (off bits : Nat) :
    (packed op off bits).toNat = readSmall (chunkFor op) off bits := rfl

def Loaded (op : Bool) (s : MachineState) := ∀ i<sizeFor op,
  s.getByte (baseFor op+BitVec.ofNat 64 i)=(dataFor op).getD i 0

theorem data_byte (op : Bool) (i : Nat) (hi : i<sizeFor op) :
    (dataFor op).getD i 0=packed op i 8 := by
  cases op
  · change i<440000 at hi
    change verifyData.getD i 0=_
    have h : i<verifyData.length := by rwa [verifyData_length]
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
    simp only [Option.getD_some,verifyData_literal,sectionWords_getElem,packed,chunkFor]
    rw [show 2048/8=256 by decide,verifyChunk_eq _ (by omega)]
    rfl
  · change i<439936 at hi
    change signData.getD i 0=_
    have h : i<signData.length := by rwa [signData_length]
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
    simp only [Option.getD_some,signData_literal,sectionWords_getElem,packed,chunkFor]
    rw [show 2048/8=256 by decide,signChunk_eq _ (by omega)]
    rfl

theorem packed_slice (op : Bool) {off i width len : Nat}
    (single : off%256+i<256) (room : 8*i+len≤width) :
    (packed op off width).extractLsb' (8*i) len=packed op (off+i) len := by
  have q : (off+i)/256=off/256 := by omega
  have rem : (off+i)%256=off%256+i := by omega
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [packed,BitVec.getLsbD_extractLsb',BitVec.getLsbD_ofNat,Nat.testBit_shiftRight,
    hk,show 8*i+k<width by omega,decide_true,Bool.true_and,q,rem,
    show 8*(off%256)+(8*i+k)=8*(off%256+i)+k by omega]

theorem Loaded.word {op : Bool} {s : MachineState} (rom : Loaded op s) (off : Nat)
    (aligned : off%8=0) (inside : off+8≤sizeFor op) :
    s.getMem (baseFor op+BitVec.ofNat 64 off)=packed op off 64 := by
  let addr:=baseFor op+BitVec.ofNat 64 off
  have sizeBound : sizeFor op≤440000 := by cases op <;> decide
  have baseBound : (baseFor op).toNat≤16777216 := by cases op <;> decide
  have baseAlign : (baseFor op).toNat%8=0 := by cases op <;> decide
  have av : addr.toNat=(baseFor op).toNat+off := by
    change (_+BitVec.ofNat 64 off).toNat=_
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have bytesEq (i : Nat) (hi : i<8) : s.getByte (addr+BitVec.ofNat 64 i)=
      (packed op off 64).extractLsb' (8*i) 8 := by
    have a : addr+BitVec.ofNat 64 i=baseFor op+BitVec.ofNat 64 (off+i) := by
      change baseFor op+BitVec.ofNat 64 off+BitVec.ofNat 64 i=_
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    rw [a,rom _ (by omega),data_byte op _ (by omega),packed_slice op (by omega) (by omega)]
  have h:=getMem_of_getByte (n:=8) s addr (packed op off 64) (by rw [av]; omega)
    (by rw [av]; omega) bytesEq 0 (by decide)
  change s.getMem (addr+0#64) = (packed op off 64).extractLsb' 0 64 at h
  have z : addr+0#64=addr := by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [z,BitVec.extractLsb'_eq_self] at h
  exact h

#print axioms Loaded.word
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine

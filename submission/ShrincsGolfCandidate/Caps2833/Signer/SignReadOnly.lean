import ShrincsGolfCandidate.Caps2833.Signer.KGLayerLeafLength
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Loaded
import ShrincsGolfCandidate.Caps2833.Logical.GateMass

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Signer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open WotsRank.Machine
set_option autoImplicit false
set_option maxHeartbeats 1300000

theorem rodata_loaded (s : MachineState) (ro : rodata s) : Loaded true s := by
  intro i hi
  change i<439936 at hi
  let base : Word := 16337280#64
  let installed:=initialMachine.writeBytesAsWords base signData
  have I : i<signData.length:=by rw [signData_length];exact hi
  have atByte : installed.getByte (base+BitVec.ofNat 64 i)=signData.getD i 0 := by
    change (initialMachine.writeBytesAsWords base signData).getByte _=_
    rw [getByte_writeBytesAsWords_eq initialMachine base signData (by decide)
      (by rw [signData_length];decide) i I]
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem I];rfl
  change s.getByte (base+BitVec.ofNat 64 i)=signData.getD i 0
  rw [←atByte]
  unfold MachineState.getByte
  have ad: (alignToDword (base+BitVec.ofNat 64 i)).toNat=(16337280+i)/8*8 := by
    rw [alignToDword_toNat,BitVec.toNat_add,show base.toNat=16337280 from rfl,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i<2^64),Nat.mod_eq_of_lt (by omega)]
    omega
  have mem:=ro (alignToDword (base+BitVec.ofNat 64 i)) (by rw [sign_dataBase,ad];omega)
    (by rw [ad];change (16337280+i)/8*8<16777216;omega)
  rw [sign_dataBase] at mem
  rw [mem]
  rfl

#check rodata_loaded
end ShrincsGolfCandidate.Caps2833.Signer
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Parameters
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical WotsRank.Memory WotsRank.Machine
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def layer (r : Bool) (l : Fin 4) := (if r then 4 else 0)+l.val
def rom (off bits : Nat) := readSmall signChunk off bits
theorem loaded {s : MachineState} (h : rodata s) : Loaded true s := rodata_loaded s h
abbrev LL_offset : Nat := 424884
abbrev HH_offset : Nat := 424980
abbrev DD_offset : Nat := 425012
abbrev LLBASE_offset : Nat := 424788
abbrev HHBASE_offset : Nat := 424852
abbrev layerCount_offset : Nat := 425048
abbrev BOUND_offset : Nat := 424948
abbrev CAP_offset : Nat := 428552

theorem layout (r : Bool) (l : Fin 4) : let z:=params r l.val;let id:=layer r l
    rom (LL_offset+4*id) 32=z.len ∧ rom (HH_offset+4*id) 32=z.height ∧
    rom (DD_offset+4*id) 32=z.divisor ∧
    rom (layerCount_offset+16*id) 64+2^64*rom (layerCount_offset+16*id+8) 64=z.words ∧
    rom (BOUND_offset+4*id) 32=z.block ∧
    rom (LLBASE_offset+4*id) 32=((List.range l.val).map fun i=>(params r i).len).sum ∧
    rom (HHBASE_offset+4*id) 32=((List.range l.val).map fun i=>(params r i).height).sum := by
  cases r <;> fin_cases l <;> decide +kernel

theorem cap (r : Bool) (l : Fin 4) (j : Fin 23) (inside : j.val<(params r l.val).len) :
    rom (CAP_offset+4*(23*(layer r l)+j.val)) 32=(params r l.val).cap j.val := by
  have check (r : Bool) (l : Fin 4) : ∀ i : Fin 23, i.val<(params r l.val).len →
      rom (CAP_offset+4*(23*(layer r l)+i.val)) 32=(params r l.val).cap i.val := by
    cases r <;> fin_cases l <;> decide +kernel
  exact check r l j inside

#print axioms layout
#print axioms cap
end ShrincsGolfCandidate.Caps2833.Signer.Parameters
end

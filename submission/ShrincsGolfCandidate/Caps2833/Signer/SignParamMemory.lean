import ShrincsGolfCandidate.Caps2833.Signer.SignReadOnly
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.LoadAccess

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.Parameters
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical WotsRank.Memory WotsRank.Machine
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev address (off : Nat) := baseFor true + BitVec.ofNat 64 off

theorem get32 {s : MachineState} (ro : rodata s) (off : Nat) (multiple : off%4=0)
    (endAt : off+4≤439936) : (s.getWord32 (address off)).toNat=rom off 32 := by
  rw [(loaded ro).word32 off multiple endAt,packed_toNat];rfl

theorem get64 {s : MachineState} (ro : rodata s) (off : Nat) (multiple : off%8=0)
    (endAt : off+8≤439936) : (s.getMem (address off)).toNat=rom off 64 := by
  rw [(loaded ro).word off multiple endAt,packed_toNat];rfl

theorem cap_loaded {s : MachineState} (ro : rodata s) (r : Bool) (l : Fin 4)
    (j : Fin 23) (inside : j.val<(params r l.val).len) :
    (s.getWord32 (address (CAP_offset+4*(23*(layer r l)+j.val)))).toNat=(params r l.val).cap j.val := by
  have lay : layer r l<8:=by cases r <;> simp [layer] <;> omega
  rw [get32 ro _ (by unfold CAP_offset;omega) (by unfold CAP_offset;omega),cap r l j inside]

theorem layout_loaded {s : MachineState} (ro : rodata s) (r : Bool) (l : Fin 4) :
    let id:=layer r l
    let read4 := fun off=>(s.getWord32 (address (off+4*id))).toNat
    let read16 := fun off=>(s.getMem (address (off+16*id))).toNat+
      2^64*(s.getMem (address (off+16*id+8))).toNat
    let z:=params r l.val
    read4 LL_offset=z.len ∧ read4 HH_offset=z.height ∧ read4 DD_offset=z.divisor ∧
    read16 layerCount_offset=z.words ∧ read4 BOUND_offset=z.block ∧
    read4 LLBASE_offset=((List.range l.val).map fun i=>(params r i).len).sum ∧
    read4 HHBASE_offset=((List.range l.val).map fun i=>(params r i).height).sum := by
  have lay : layer r l<8:=by cases r <;> simp [layer] <;> omega
  dsimp only
  rw [get32 ro (LL_offset+4*layer r l) (by unfold LL_offset;omega) (by unfold LL_offset;omega)]
  rw [get32 ro (HH_offset+4*layer r l) (by unfold HH_offset;omega) (by unfold HH_offset;omega)]
  rw [get32 ro (DD_offset+4*layer r l) (by unfold DD_offset;omega) (by unfold DD_offset;omega)]
  rw [get32 ro (LLBASE_offset+4*layer r l) (by unfold LLBASE_offset;omega) (by unfold LLBASE_offset;omega)]
  rw [get32 ro (HHBASE_offset+4*layer r l) (by unfold HHBASE_offset;omega) (by unfold HHBASE_offset;omega)]
  rw [get64 ro (layerCount_offset+16*layer r l) (by unfold layerCount_offset;omega) (by unfold layerCount_offset;omega)]
  rw [get64 ro (layerCount_offset+16*layer r l+8) (by unfold layerCount_offset;omega) (by unfold layerCount_offset;omega)]
  rw [get32 ro (BOUND_offset+4*layer r l) (by unfold BOUND_offset;omega) (by unfold BOUND_offset;omega)]
  exact layout r l

#check cap_loaded
#check layout_loaded
end ShrincsGolfCandidate.Caps2833.Signer.Parameters

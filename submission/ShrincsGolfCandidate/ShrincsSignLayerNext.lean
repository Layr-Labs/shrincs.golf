import ShrincsGolfCandidate.ShrincsSignLayerInvariant

/-! Advance the layer index, leaf index, and signature pointers. -/
namespace ShrincsGolfCandidate.ShrincsSignLayerNext
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv ShrincsSignLayerInvariant
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def current (layer : Fin 4) : Fin 5 := ⟨layer.val,by omega⟩
def next (layer : Fin 4) : Fin 5 := ⟨layer.val+1,by omega⟩
def result (s : MachineState) : MachineState := ShrincsSignLayerControl.advance.res.toState s

theorem signature_slot (s : MachineState) : (result s).getMem 16776168 = s.getMem 16776168+704 := rfl
theorem path_slot (s : MachineState) : (result s).getMem 16776144 = s.getMem 16776144+704 := rfl
theorem path_pointer (s : MachineState) : (result s).getReg .x19 = s.getMem 16776144+704 := rfl
theorem return_slot (s : MachineState) : (result s).getMem 16777208 = s.getMem 16777208 := rfl

theorem context (layer : Fin 4) (s : MachineState) (hs : Context (current layer) s) :
    Context (next layer) (result s) := by
  refine ⟨rfl,?_,hs.base,hs.heightLimit,hs.wotsLimit,hs.chainLimit,?_,?_,(return_slot s).trans hs.returnSlot⟩
  · change ((s.getReg .x18).setWidth 32+1#32).signExtend 64 = _
    rw [hs.layerIndex]
    fin_cases layer <;> rfl
  · rw [signature_slot, hs.signatureSlot]
    fin_cases layer <;> rfl
  · rw [path_slot, hs.pathSlot]
    fin_cases layer <;> rfl

theorem invariant (layer : Fin 4) (s : MachineState) (hs : Context (current layer) s) :
    Invariant (next layer) (result s) := by
  refine ⟨context layer s hs,?_,rfl⟩
  refine ⟨rfl,rfl,?_,hs.heightLimit,rfl,?_,rfl⟩
  · rw [path_pointer, hs.pathSlot]
    fin_cases layer <;> rfl
  · intro _; rfl

end ShrincsGolfCandidate.ShrincsSignLayerNext
#print axioms ShrincsGolfCandidate.ShrincsSignLayerNext.invariant

import ShrincsGolfCandidate.BigRung.Image.Data

namespace ShrincsGolfCandidate.BigRung.Image

open ShrincsGolf RiscvZkvm.Rv64

/-- The seven layer fields read by the tree-building instructions. -/
def LayerLoaded (i : Fin Spec.LAYERS) (s : MachineState) : Prop :=
  ∀ j < 116, (∃ k : Fin 12, 12 * i.val + k.val = j ∧ k.val ∈ [0, 1, 2, 3, 6, 7, 8]) →
    s.getMem (BitVec.ofNat 64 (Rv.DATA.base + 8 * j)) = dataDw j

theorem Loaded.layer {s : MachineState} (h : Loaded s) (i : Fin Spec.LAYERS) : LayerLoaded i s :=
  fun j hj _ => h j hj

end ShrincsGolfCandidate.BigRung.Image

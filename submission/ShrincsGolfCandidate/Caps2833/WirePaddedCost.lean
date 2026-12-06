import ShrincsGolfCandidate.Caps2833.WireAppend

set_option Elab.async false
namespace F5Caps2833.Wire.Cost
set_option autoImplicit false
set_option maxHeartbeats 130000

def loadedCharge (width raw : Nat) : List Nat → Nat
  | [] => 0
  | d::ds => width+charge (raw/d) ds

theorem loaded_le (ds : List Nat) (width raw upper : Nat) (hu : raw≤upper) (hw : width≤limbs upper) :
    loadedCharge width raw ds≤charge upper ds := by
  cases ds with
  | nil=>rfl
  | cons d ds=>exact Nat.add_le_add hw (charge_mono ds (Nat.div_le_div_right hu))

theorem loaded_caps (g : Fin 4 → Nat) (z : Nat) (hg : ∀ i,g i<2^545) (hz : z<2^587) :
    loadedCharge 18 (g 0) groups + loadedCharge 18 (g 1) groups +
    loadedCharge 18 (g 2) groups + loadedCharge 18 (g 3) groups + loadedCharge 19 z tail≤866 := by
  have W : limbs (2^545-1)=18 := by decide +kernel
  have T : limbs (2^587-1)=19 := by decide +kernel
  have group (i : Fin 4) : loadedCharge 18 (g i) groups≤171 := by
    rw [←group_max];apply loaded_le
    · have h:=hg i;omega
    · rw [W]
  have last : loadedCharge 19 z tail≤182 := by
    rw [←tail_max];apply loaded_le
    · omega
    · rw [T]
  have a:=group 0;have b:=group 1;have c:=group 2;have d:=group 3;omega
#print axioms loaded_caps
end F5Caps2833.Wire.Cost

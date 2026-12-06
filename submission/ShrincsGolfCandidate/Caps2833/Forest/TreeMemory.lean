import ShrincsGolfCandidate.Caps2833.Forest.SignerRowsBranch
import ShrincsGolfCandidate.Caps2833.Forest.TreeGuardPrepare

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeInputs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000

def Static (a : Word) : Prop :=
  (0x1b0000≤a.toNat ∧ a.toNat<0x700000) ∨ 0xf00000≤a.toNat
instance (a : Word) : Decidable (Static a) := by unfold Static; infer_instance

abbrev Pinned (s t : MachineState) := ∀a:Word,Static a → t.getMem a=s.getMem a

theorem byte_eq {s t : MachineState} (mem : Pinned s t) (a : Word) (p : Static (alignToDword a)) :
    t.getByte a=s.getByte a:=by unfold MachineState.getByte; rw [mem _ p]
theorem word_eq {s t : MachineState} (mem : Pinned s t) (a : Word) (p : Static (alignToDword a)) :
    t.getWord32 a=s.getWord32 a:=by unfold MachineState.getWord32; rw [mem _ p]

theorem material_keep {s t : MachineState} {d : Decoded} (mat : TreeTable.Material s d) (keep : Pinned s t) :
    TreeTable.Material t d:=by
  constructor
  · constructor
    · exact (word_eq keep _ (by decide)).trans mat.height
    · exact (word_eq keep _ (by decide)).trans mat.owner
    · exact (word_eq keep _ (by decide)).trans mat.route
    · intro j;exact (word_eq keep _ ((show ∀j:Fin 12,Static (alignToDword (0x1b000c#64+w (4*j.val))) by decide +kernel) j)).trans (mat.owners j)
    · intro j;exact (word_eq keep _ ((show ∀j:Fin 12,Static (alignToDword (0x1b003c#64+w (4*j.val))) by decide +kernel) j)).trans (mat.leaves j)
    · intro j;exact (word_eq keep _ ((show ∀j:Fin 12,Static (alignToDword (0x1b006c#64+w (4*j.val))) by decide +kernel) j)).trans (mat.offsets j)
    · intro j k;exact (byte_eq keep _ ((show ∀(j:Fin 12)(k:Fin 5),Static (alignToDword (0x1b009c#64+w (5*j.val+k.val))) by decide +kernel) j k)).trans (mat.digits j k)
    · exact (keep _ (by decide)).trans mat.position
  · intro j;exact (byte_eq keep _ ((show ∀(b:Bool)(j:Fin 12),Static (alignToDword (TreeTable.shapeAddr b j)) by decide +kernel) d.route j)).trans (mat.shape j)
  · intro j k;exact (byte_eq keep _ ((show ∀(b:Bool)(j:Fin 12)(k:Fin 5),Static (alignToDword (TreeTable.capAddr b j+w k.val)) by decide +kernel) d.route j k)).trans (mat.caps j k)

private theorem region (a z : Nat) (lo : 0x1b0000≤a) (hi : a+z<0x700000) :
    Static (w a+w z):=by
  left
  rw [←BitVec.ofNat_add]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a+z<2^64)]
  omega

theorem Input.keep {s t : MachineState} {d : Decoded} {r : Fin 12} {next guards : Array Nat}
    (input : Input s d r next guards) (mem : Pinned s t) : Input t d r next guards:=by
  refine ⟨material_keep input.data mem,?_,?_,input.guardBound⟩
  · intro o ho j hj hn
    obtain ⟨A,B,C⟩:=input.prev o ho j hj hn
    have size:=TreeLeafChild.indices r
    have mod16:=Nat.mod_lt o (by decide : 0<16)
    have parity:=Nat.mod_lt (r.val+1) (by decide : 0<2)
    have lim:childId o j<256:=by unfold childId;omega
    have keep (k:Nat) (hk:k≤16) : Static (previous r (childId o j)+w k):=region _ _ (by omega) (by omega)
    exact ⟨(mem _ (by simpa only [BitVec.add_zero] using keep 0 (by decide))).trans A,
      (mem _ (keep 8 (by decide))).trans B,(mem _ (keep 16 (by decide))).trans C⟩
  · intro o ho j hj h
    obtain ⟨A,B,C⟩:=input.guard o ho j hj h
    have os:=TreeLeafChild.owners d r
    have js:=TreeLeafChild.indices r
    have lim:guardId r o j<4096:=by
      have hh:=Nat.mul_le_mul_left o js
      unfold guardId;omega
    have keep (k:Nat) (hk:k≤16) : Static (guardAddr (guardId r o j)+w k):=region _ _ (by omega) (by omega)
    exact ⟨(mem _ (by simpa only [BitVec.add_zero] using keep 0 (by decide))).trans A,
      (mem _ (keep 8 (by decide))).trans B,(mem _ (keep 16 (by decide))).trans C⟩

private theorem stack_bounds : ∀n:Fin 5,0x700000≤(TreeFrame.frameSp n).toNat ∧ (TreeFrame.entrySp n).toNat<0xf00000 ∧
    0x700000≤(TreeCall.dest n).toNat ∧ (TreeCall.dest n).toNat+24<0xf00000:=by decide +kernel

theorem static_outside (n : Fin 5) {a:Word} (p:Static a) : TreeFrame.Outside n a:=by
  have b:=stack_bounds n
  rcases p with h|h
  · left;omega
  · right;omega

theorem static_frame {s t : MachineState} (n : Fin 5) (frame : MemEqOutside (TreeCall.writes n) s t) : Pinned s t:=by
  intro a ha
  apply frame
  intro p hp
  have B:=stack_bounds n
  simp only [TreeCall.writes,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl <;> dsimp only <;> rcases ha with h|h <;> omega
#print axioms Input.keep
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeInputs

import ShrincsGolfCandidate.Wct5.Machine.GroupedNormalize

namespace ShrincsGolfCandidate.Wct5.Machine.GroupedNormalize
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Wct5 ShrincsGolfCandidate.Wct5.Machine.Rv
open ShrincsGolfCandidate.Wct5.Machine.Helpers
open private jump nodeBit from ShrincsGolfCandidate.Wct5.Machine.UnpackEntry
set_option maxRecDepth 16000

def pre (s : MachineState) : MachineState :=
  (normalized (s.setPC 0x1a24#64) 0x1a24#64).setPC 0x17d8#64

theorem pre_sp (s : MachineState) : (pre s).getReg .x2 = s.getReg .x2 := by
  simp only [pre,MachineState.getReg_setPC,sp_eq]

theorem pre_mem (s : MachineState) (u : Word) :
    (pre s).getMem u =
      if u = 0xdb8#64 then word2 (s.getMem 0xdb0#64) (s.getMem 0xdb8#64)
      else if u = 0xdb0#64 then word1 (s.getMem 0xda8#64) (s.getMem 0xdb0#64)
      else if u = 0xda8#64 then word0 (s.getMem 0xda8#64)
      else s.getMem u := by
  simp only [pre,MachineState.getMem_setPC,mem_eq]

theorem entrySteps {img : Image}
    (hs : CodeAt img 0x1000#64 [0x2250006f#32])
    (hn : CodeAt img 0x1a24#64 normCode)
    (hr : CodeAt img 0x1ac8#64 [0xd11ff06f#32])
    (hc : CodeAt img 0x17d8#64 Unpack.unpackCode)
    (he : CodeAt img 0x18b8#64 [0xf4cff06f#32])
    (s : MachineState) (hp : s.pc=0x1000#64) :
    Steps img s 100 130 (UnpackEntry.post (pre s)) := by
  have j0 := jump hs (off:=2596#21) rfl (t:=0x1a24#64) (by decide) s hp
  have st := steps hn (s.setPC 0x1a24#64) rfl
  have j1 := jump hr (off:=2096400#21) rfl (t:=0x17d8#64) (by decide)
    (normalized (s.setPC 0x1a24#64) 0x1a24#64) ((pc_eq ..).trans (by decide))
  have up := Unpack.steps hc (pre s) rfl
  have j2 := jump he (off:=2094924#21) rfl (t:=0x1004#64) (by decide)
    (Unpack.unpacked (pre s) 0x17d8#64) ((Unpack.pc_eq ..).trans (by decide))
  exact Steps.of_eq ((((j0.trans st).trans j1).trans up).trans j2) rfl rfl

theorem pre_below (s : MachineState) (i : Nat) (hi : i < 3496) :
    (pre s).getMem (BitVec.ofNat 64 i) = s.getMem (BitVec.ofNat 64 i) := by
  have hn : ∀ x : Nat, 3496 ≤ x → x < 3514 → BitVec.ofNat 64 i ≠ BitVec.ofNat 64 x := by
    intro x hx hu eqv
    have he := congrArg (fun v : Word => v.toNat) eqv
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
      Nat.mod_eq_of_lt (show x < 2^64 by omega)] at he
    omega
  simp only [pre_mem, if_neg (hn 3512 (by decide) (by decide)), if_neg (hn 3504 (by decide) (by decide)),
    if_neg (hn 3496 (by decide) (by decide))]

theorem pre_node (s : MachineState) (k : Fin TOTAL_NODES) (nd : Node)
    (h : SigNodeAt s k.val nd) : SigNodeAt (pre s) k.val nd := by
  obtain ⟨h0,h1,h2⟩ := h
  have hk : k.val < 211 := k.isLt
  refine ⟨(pre_below _ _ (by change 80+16+16*k.val < 3496; omega)).trans h0,
    (pre_below _ _ (by change 80+16+16*k.val+8 < 3496; omega)).trans h1, ?_⟩
  rw [nodeBit] at h2 ⊢
  by_cases hj : k.val / 64 < 3
  · rw [pre_below _ _ (by omega)]; exact h2
  · have he : k.val / 64 = 3 := by omega
    rw [he] at h2 ⊢
    change ((pre s).getMem 0xda8#64).getLsbD _ = _
    rw [pre_mem]; simp only [BitVec.reduceEq, ↓reduceIte]
    have hkbit : k.val%64 < 19 := by omega
    rw [word0, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
    simpa only [show 1+k.val%64<64 by omega,show ¬1+k.val%64<1 by omega,
      decide_true,decide_false,Bool.not_false,Bool.true_and,show 1+k.val%64-1=k.val%64 by omega] using h2

end ShrincsGolfCandidate.Wct5.Machine.GroupedNormalize

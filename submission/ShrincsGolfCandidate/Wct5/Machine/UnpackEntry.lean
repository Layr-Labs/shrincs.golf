import ShrincsGolfCandidate.Wct5.Machine.Unpack
import ShrincsGolfCandidate.Wct5.Machine.UnpackFields

namespace ShrincsGolfCandidate.Wct5.Machine.UnpackEntry

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Wct5 ShrincsGolfCandidate.Wct5.Machine.Rv
open ShrincsGolfCandidate.Wct5.Machine.Helpers
open ShrincsGolfCandidate.Wct5.Machine.Unpack

def post (s : MachineState) : MachineState :=
  (unpacked (s.setPC 0x17d4#64) 0x17d4#64).setPC 0x1004#64

theorem pc (s : MachineState) : (post s).pc = 0x1004#64 := rfl

theorem base (s : MachineState) : (post s).getReg .x5 = 0x1000#64 := by
  simp only [post, MachineState.getReg_setPC, Unpack.base_eq]

theorem sp (s : MachineState) : (post s).getReg .x2 = s.getReg .x2 := by
  simp only [post, MachineState.getReg_setPC, Unpack.sp_eq]

private theorem jump {img : Image} {a t : Word} {w : BitVec 32} {off : BitVec 21}
    (hc : CodeAt img a [w]) (hd : decodeInstruction w = some (.base (.JAL .x0 off)))
    (ht : a + signExtend21 off = t) (s : MachineState) (hp : s.pc = a) :
    Steps img s 1 1 (s.setPC t) := by
  have hf : fetch img s = some (.base (.JAL .x0 off)) := by rw [CodeAt.fetch hc s hp, hd]
  have hs : ordinaryStep s (.base (.JAL .x0 off)) = some (s.setPC t) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, hp, ht]
  exact Steps.step hf hs (Steps.refl _)

theorem run {img : Image} (hs : CodeAt img 0x1000#64 [0x7d40006f#32])
    (hc : CodeAt img 0x17d4#64 unpackCode) (he : CodeAt img 0x18b4#64 [0xf50ff06f#32])
    (s : MachineState) (hp : s.pc = 0x1000#64) :
    Steps img s 58 88 (post s) := by
  have h1 := jump hs (off := 2004#21) rfl (t := 0x17d4#64) (by decide) s hp
  have h2 := steps hc (s.setPC 0x17d4#64) rfl
  have h3 := jump he (off := 2094928#21) rfl (t := 0x1004#64) (by decide)
    (unpacked (s.setPC 0x17d4#64) 0x17d4#64) ((pc_eq _ _).trans (by decide))
  exact Steps.of_eq ((h1.trans h2).trans h3) rfl rfl

theorem mem (s : MachineState) (u : Word) : (post s).getMem u =
    if u = 0xdb8#64 then legacy2 (s.getMem 0xda8#64) (s.getMem 0xdb8#64)
    else if u = 0xdb0#64 then legacy1 (s.getMem 0xda8#64) (s.getMem 0xdb0#64) (s.getMem 0xdb8#64)
    else if u = 0xda8#64 then legacy0 (s.getMem 0xda8#64) (s.getMem 0xdb0#64)
    else s.getMem u := by
  simp only [post, MachineState.getMem_setPC, mem_eq]

theorem below (s : MachineState) (i : Nat) (hi : i < 3496) :
    (post s).getMem (BitVec.ofNat 64 i) = s.getMem (BitVec.ofNat 64 i) := by
  have hn : ∀ x : Nat, 3496 ≤ x → x < 3514 → BitVec.ofNat 64 i ≠ BitVec.ofNat 64 x := by
    intro x hx hu eqv
    have he := congrArg (fun v : Word => v.toNat) eqv
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
      Nat.mod_eq_of_lt (show x < 2^64 by omega)] at he
    omega
  simp only [mem, if_neg (hn 3512 (by decide) (by decide)), if_neg (hn 3504 (by decide) (by decide)),
    if_neg (hn 3496 (by decide) (by decide))]

private theorem nodeBit (s : MachineState) (k : Fin TOTAL_NODES) :
    (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + k.val/8))).getLsbD (k.val%8) =
    (s.getMem (BitVec.ofNat 64 (3472 + 8 * (k.val / 64)))).getLsbD (k.val%64) := by
  have hk : k.val < 211 := k.isLt
  have h := getByte_aligned_eq s 3472#64 (by decide) (k.val/64) ((k.val/8)%8)
    (by omega) (by change 3472 + _ + _ < _; omega)
  rw [show (3472#64 : Word).toNat + (8*(k.val/64)+(k.val/8)%8) = LAYOUT_SIG+OFF_HI+k.val/8 by
    change 3472+_ = 3472+_; omega] at h
  rw [h, extractByte_getLsbD, ← bv_ofNat_add]
  simp only [show k.val % 8 < 8 by omega, decide_true, Bool.true_and]
  congr 1; omega

theorem node_preserved (s : MachineState) (k : Fin TOTAL_NODES) (nd : Node)
    (h : SigNodeAt s k.val nd) : SigNodeAt (post s) k.val nd := by
  obtain ⟨h0,h1,h2⟩ := h
  have hk : k.val < 211 := k.isLt
  refine ⟨(below _ _ (by change 80+16+16*k.val < 3496; omega)).trans h0,
    (below _ _ (by change 80+16+16*k.val+8 < 3496; omega)).trans h1, ?_⟩
  rw [nodeBit] at h2 ⊢
  by_cases hj : k.val / 64 < 3
  · rw [below _ _ (by omega)]; exact h2
  · have he : k.val / 64 = 3 := by omega
    rw [he] at h2 ⊢
    change ((post s).getMem 0xda8#64).getLsbD _ = _
    rw [mem]; simp only [BitVec.reduceEq, ↓reduceIte]
    have hbit := congrArg (fun v : BitVec 19 => v.getLsbD (k.val%64))
      (UnpackFields.low19_legacy0 (s.getMem 0xda8#64) (s.getMem 0xdb0#64))
    simp only [BitVec.getLsbD_extractLsb', show k.val%64 < 19 by omega, decide_true, Bool.true_and, Nat.zero_add] at hbit
    exact hbit.trans h2

end ShrincsGolfCandidate.Wct5.Machine.UnpackEntry

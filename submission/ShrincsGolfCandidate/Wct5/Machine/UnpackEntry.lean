import ShrincsGolfCandidate.Wct5.Machine.Unpack

namespace ShrincsGolfCandidate.Wct5.Machine.UnpackEntry

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Wct5 ShrincsGolfCandidate.Wct5.Machine.Rv
open ShrincsGolfCandidate.Wct5.Machine.Helpers
open ShrincsGolfCandidate.Wct5.Machine.Unpack

def post (s : MachineState) : MachineState :=
  (unpacked (s.setPC 0x17d8#64) 0x17d8#64).setPC 0x1004#64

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

theorem run {img : Image} (hs : CodeAt img 0x1000#64 [0x7d80006f#32])
    (hc : CodeAt img 0x17d8#64 unpackCode) (he : CodeAt img 0x18b8#64 [0xf4cff06f#32])
    (s : MachineState) (hp : s.pc = 0x1000#64) :
    Steps img s 58 88 (post s) := by
  have h1 := jump hs (off := 2008#21) rfl (t := 0x17d8#64) (by decide) s hp
  have h2 := steps hc (s.setPC 0x17d8#64) rfl
  have h3 := jump he (off := 2094924#21) rfl (t := 0x1004#64) (by decide)
    (unpacked (s.setPC 0x17d8#64) 0x17d8#64) ((pc_eq _ _).trans (by decide))
  exact Steps.of_eq ((h1.trans h2).trans h3) rfl rfl

theorem mem (s : MachineState) (u : Word) : (post s).getMem u =
    if u = 0xdc8#64 then legacy2 (s.getMem 0xdb8#64) (s.getMem 0xdc8#64)
    else if u = 0xdc0#64 then legacy1 (s.getMem 0xdb8#64) (s.getMem 0xdc0#64) (s.getMem 0xdc8#64)
    else if u = 0xdb8#64 then legacy0 (s.getMem 0xdb8#64) (s.getMem 0xdc0#64)
    else s.getMem u := by
  simp only [post, MachineState.getMem_setPC, mem_eq]

theorem below (s : MachineState) (i : Nat) (hi : i < 3512) :
    (post s).getMem (BitVec.ofNat 64 i) = s.getMem (BitVec.ofNat 64 i) := by
  have hn : ∀ x : Nat, 3512 ≤ x → x < 3530 → BitVec.ofNat 64 i ≠ BitVec.ofNat 64 x := by
    intro x hx hu eqv
    have he := congrArg (fun v : Word => v.toNat) eqv
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
      Nat.mod_eq_of_lt (show x < 2^64 by omega)] at he
    omega
  simp only [mem, if_neg (hn 3528 (by decide) (by decide)), if_neg (hn 3520 (by decide) (by decide)),
    if_neg (hn 3512 (by decide) (by decide))]

private theorem nodeBit (s : MachineState) (k : Fin TOTAL_NODES) :
    (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + k.val/8))).getLsbD (k.val%8) =
    (s.getMem (BitVec.ofNat 64 (3488 + 8 * (k.val / 64)))).getLsbD (k.val%64) := by
  have hk : k.val < 212 := k.isLt
  have h := getByte_aligned_eq s 3488#64 (by decide) (k.val/64) ((k.val/8)%8)
    (by omega) (by change 3488 + _ + _ < _; omega)
  rw [show (3488#64 : Word).toNat + (8*(k.val/64)+(k.val/8)%8) = LAYOUT_SIG+OFF_HI+k.val/8 by
    change 3488+_ = 3488+_; omega] at h
  rw [h, extractByte_getLsbD, ← bv_ofNat_add]
  simp only [show k.val % 8 < 8 by omega, decide_true, Bool.true_and]
  congr 1; omega

theorem node_preserved (s : MachineState) (k : Fin TOTAL_NODES) (nd : Node)
    (h : SigNodeAt s k.val nd) : SigNodeAt (post s) k.val nd := by
  obtain ⟨h0,h1,h2⟩ := h
  have hk : k.val < 212 := k.isLt
  refine ⟨(below _ _ (by change 80+16+16*k.val < 3512; omega)).trans h0,
    (below _ _ (by change 80+16+16*k.val+8 < 3512; omega)).trans h1, ?_⟩
  rw [nodeBit] at h2 ⊢
  by_cases hj : k.val / 64 < 3
  · rw [below _ _ (by omega)]; exact h2
  · have he : k.val / 64 = 3 := by omega
    rw [he] at h2 ⊢
    change ((post s).getMem 0xdb8#64).getLsbD _ = _
    rw [mem]; simp only [BitVec.reduceEq, ↓reduceIte]
    have hlow : ∀ a m : Word, (legacy0 a m).extractLsb' 0 20 = a.extractLsb' 0 20 := by
      intro a m; unfold legacy0 lowBits; generalize hiQuot a 5 = q; bv_decide
    have hbit := congrArg (fun v : BitVec 20 => v.getLsbD (k.val%64)) (hlow (s.getMem 0xdb8#64) (s.getMem 0xdc0#64))
    simp only [BitVec.getLsbD_extractLsb', show k.val%64 < 20 by omega, decide_true, Bool.true_and, Nat.zero_add] at hbit
    exact hbit.trans h2

end ShrincsGolfCandidate.Wct5.Machine.UnpackEntry

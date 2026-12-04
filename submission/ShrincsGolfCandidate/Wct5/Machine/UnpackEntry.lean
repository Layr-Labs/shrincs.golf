import ShrincsGolfCandidate.Wct5.Machine.Unpack
import ShrincsGolfCandidate.Wct5.Machine.UnpackFields
import ShrincsGolfCandidate.Wct5.Machine.GridVerifyLoop

namespace ShrincsGolfCandidate.Wct5.Machine.UnpackEntry

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Machine.Rv ShrincsGolfCandidate.Wct5.Machine.Images
open ShrincsGolfCandidate.Wct5.Machine.Helpers ShrincsGolfCandidate.Wct5.Machine.GridVerifyBlocks
open ShrincsGolfCandidate.Wct5.Machine.GridVerifyFrame

set_option maxRecDepth 16000

/-- The verifier is resumed after its original first instruction with the expanded tail in memory. -/
structure Done (s t : MachineState) : Prop where
  pc : t.pc = 0x1004#64
  base : t.getReg .x5 = 0x1000#64
  sp : t.getReg .x2 = s.getReg .x2
  mem (u : Word) : t.getMem u =
    if u = 0xdc8#64 then GridWords.legacy2 (s.getMem 0xdb8#64) (s.getMem 0xdc0#64) (s.getMem 0xdc8#64)
    else if u = 0xdc0#64 then GridWords.legacy1 (s.getMem 0xdb8#64) (s.getMem 0xdc0#64) (s.getMem 0xdc8#64)
    else if u = 0xdb8#64 then GridWords.legacy0 (s.getMem 0xdb8#64) (s.getMem 0xdc0#64) (s.getMem 0xdc8#64)
    else s.getMem u

theorem run_bad (s : MachineState) (hp : s.pc = 0x1000#64)
    (bad : ¬ R117CounterCodec.validHigh (publicHigh s)) :
    ∃ (t : MachineState) (steps cycles : Nat), Steps verifyImage s steps cycles t ∧
      steps ≤ 50000 ∧ cycles ≤ 100000 ∧ fetch verifyImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 1#64 := by
  have hw : highRaw s = (publicHigh s).setWidth 64 := (UnpackFields.wireHigh_word _ _).symm
  have hf : (front s).pc = 0x1270#64 := by rw [front_pc s hw, if_neg bad]
  exact ⟨_, _, _, (front_steps s hp).trans (rejectSteps _ hf), by decide, by decide, reject_result _⟩

theorem run_good (s : MachineState) (hp : s.pc = 0x1000#64)
    (valid : R117CounterCodec.validHigh (publicHigh s)) :
    ∃ (t : MachineState) (steps cycles : Nat), Steps verifyImage s steps cycles t ∧
      steps ≤ 50000 ∧ cycles ≤ 100000 ∧ Done s t := by
  have hw : highRaw s = (publicHigh s).setWidth 64 := (UnpackFields.wireHigh_word _ _).symm
  have hf : (front s).pc = 0x17c8#64 := by rw [front_pc s hw, if_pos valid]
  obtain ⟨hd,hip,h21,h22,h20,h23⟩ := startup_words s hw
  obtain ⟨t,k,c,hst,hk,hc,htpc,ht20,htregs,htmem⟩ :=
    GridVerifyLoop.loop_spec (startup s) (rankOf s) hip ((rank_test _).2 valid) h21 h22 h20 h23
  have hload : Loaded s t := Unpack.keep_loaded hd htregs htmem
  have hgap : ((gapsState t).getReg .x20).setWidth 40 = (GridWords.hiBytes (publicHigh s)).setWidth 40 := by
    rw [Unpack.gap_word, ht20]
    exact GridUnrankMath.finish_hiBytes (publicHigh s) valid
  have hout := Unpack.outSteps htpc hload
  have whole := (((front_steps s hp).trans (initSteps _ hf)).trans hst).trans hout
  have hctrl := Unpack.out_control hload
  refine ⟨_, _, _, whole, ?_, ?_, ⟨hctrl.1,hctrl.2.1,hctrl.2.2,?_⟩⟩
  · change 23+k+53 ≤ 50000
    omega
  · have hc1 : entrySym.res.cycles+frontSym.res.cycles+initSym.res.cycles ≤ 100 := by decide
    have hc2 : gapsSym.res.cycles+writeSym.res.cycles ≤ 100 := by decide
    omega
  · intro u
    rw [Unpack.out_mem hload u]
    rw [UnpackFields.verify2_congr_low40 _ _ _ _ _ _ hgap,
      UnpackFields.verify1_congr_low40 _ _ _ _ _ _ hgap]
    simp only [GridWords.legacy0, GridWords.legacy1, GridWords.legacy2, GridWords.verify0, publicHigh]

theorem Done.below {s t : MachineState} (h : Done s t) (i : Nat) (hi : i < 3512) :
    t.getMem (BitVec.ofNat 64 i) = s.getMem (BitVec.ofNat 64 i) := by
  have hn : ∀ x : Nat, 3512 ≤ x → x < 3530 → BitVec.ofNat 64 i ≠ BitVec.ofNat 64 x := by
    intro x hx hu eqv
    have he := congrArg (fun v : Word => v.toNat) eqv
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
      Nat.mod_eq_of_lt (show x < 2^64 by omega)] at he
    omega
  simp only [h.mem, if_neg (hn 3528 (by decide) (by decide)), if_neg (hn 3520 (by decide) (by decide)),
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

theorem Done.node_preserved {s t : MachineState} (fin : Done s t) (k : Fin TOTAL_NODES) (nd : Node)
    (h : SigNodeAt s k.val nd) : SigNodeAt t k.val nd := by
  obtain ⟨h0,h1,h2⟩ := h
  have hk : k.val < 212 := k.isLt
  refine ⟨(fin.below _ (by change 80+16+16*k.val < 3512; omega)).trans h0,
    (fin.below _ (by change 80+16+16*k.val+8 < 3512; omega)).trans h1, ?_⟩
  rw [nodeBit] at h2 ⊢
  by_cases hj : k.val / 64 < 3
  · rw [fin.below _ (by omega)]; exact h2
  · have he : k.val / 64 = 3 := by omega
    rw [he] at h2 ⊢
    change (t.getMem 0xdb8#64).getLsbD _ = _
    rw [fin.mem]; simp only [BitVec.reduceEq, ↓reduceIte]
    have hbit := congrArg (fun v : BitVec 20 => v.getLsbD (k.val%64))
      (UnpackFields.low20_legacy0 (s.getMem 0xdb8#64) (s.getMem 0xdc0#64) (s.getMem 0xdc8#64))
    simp only [BitVec.getLsbD_extractLsb', show k.val%64 < 20 by omega, decide_true, Bool.true_and, Nat.zero_add] at hbit
    exact hbit.trans h2

end ShrincsGolfCandidate.Wct5.Machine.UnpackEntry

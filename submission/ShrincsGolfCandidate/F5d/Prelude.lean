import ShrincsGolfCandidate.F5d.CountBuild
import ShrincsGolfCandidate.F5d.SplitBuild

/-!
# F5d · the program preludes: entry shim, count-table build, `DenseAt`

The verify loader writes only the split tables as image data, the sign loader none of the tables; the count
tables below the data are zero after loading (sign then builds its split tables too, `SplitBuild`). The entry shim (`lui sp; addi sp; jal zero, drv`) sets
`sp = DATA_BASE` and jumps to the image's count-build driver (`CountBuild.sg_cb_run`, `CountBuild.vf_cb_run`),
which writes every count row the data does not carry and tail-jumps to the original word-0 callee (sign `gc_tb`,
verify `unpack_sig`) with `ra = 0x1004`.

* `SplitAt s`: the split-prefix half of `DenseAt`.
* `splitAt_write`: what the loader's write puts in memory, over variable lists with their lengths
  as hypotheses (no closed data term ever meets a decision procedure).
* `sign_prelude`, `verify_prelude`: from pc `0x1000` to the callee's first word with `ra = 0x1004`,
  `sp = DATA_BASE`, `DenseAt`, and memory unchanged outside the count-table region.
* `sign_prelude_init`, `verify_prelude_init`: the preconditions in the loader's initial states.
-/

namespace ShrincsGolfCandidate.F5d.Prelude

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5d.CountBuild
open ShrincsGolfCandidate.F5d.SplitBuild

set_option maxRecDepth 8000

/-! ### `DenseAt` from its two halves -/

theorem fin4_cases : ∀ l : Fin 4, l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by decide


/-- The split-prefix half of `DenseAt`. -/
def SplitAt (s : MachineState) : Prop :=
  ∀ l : Fin 4, ∀ u : Nat, splitLo l ≤ u → u ≤ splitHi l →
    s.getMem (BitVec.ofNat 64 (denseSplitBase l + 16 * (u - splitLo l))) =
        BitVec.ofNat 64 (splitPrefix l u) ∧
      s.getMem (BitVec.ofNat 64 (denseSplitBase l + 16 * (u - splitLo l) + 8)) =
        BitVec.ofNat 64 (splitPrefix l u / 2 ^ 64)

theorem DenseAt.of_parts {s : MachineState} (hc : ∀ l : Fin 4, CbDone l s (denseB l + 1)) (hs : SplitAt s) :
    DenseAt s := by
  intro l
  refine ⟨fun i j hi hj => ?_, hs l⟩
  have e : denseCountBase l + 8 * ((denseU l + 1) * i + j) = denseCountBase l + cbS l * i + 8 * j := by
    unfold cbS; ring
  rw [e]; exact hc l i (by omega) j hj

/-! ### Reading the loader's write -/

/-- The aligned word at `base + off` of a loader write. -/
theorem data_word (s : MachineState) (base : Word) (D : List Byte) (hb : base.toNat + D.length + 8 < 2 ^ 64)
    (off : Nat) (h8 : off % 8 = 0) (hoff : off + 8 ≤ D.length) :
    (s.writeBytesAsWords base D).getMem (BitVec.ofNat 64 (base.toNat + off)) =
      bytesToWordLE ((D.drop off).take 8) := by
  have hk := getMem_writeBytesAsWords_word s base D hb (off / 8) (by omega)
  have haddr : base + BitVec.ofNat 64 (8 * (off / 8)) = BitVec.ofNat 64 (base.toNat + off) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have : 8 * (off / 8) = off := by omega
    rw [this, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
  have hoff8 : 8 * (off / 8) = off := by omega
  rw [haddr, hoff8] at hk
  exact hk

/-- The eight bytes at `r` (`r = 0` or `8`) of split entry `splitLo l + k` in layer `l`'s split block. -/
theorem denseSplitBlock_window (l : Fin 4) {k r : Nat} (hk : k < splitHi l + 1 - splitLo l) (hr : r + 8 ≤ 16) :
    ((denseSplitBlock l).drop (16 * k + r)).take 8 =
      ((leBytes 16 (splitPrefix l (splitLo l + k))).drop r).take 8 := by
  rw [denseSplitBlock]
  exact DenseList.flatMap_range_window (fun k => leBytes 16 (splitPrefix l (splitLo l + k))) 16
    (fun _ => leBytes_length _ _) (splitHi l + 1 - splitLo l) k r 8 hk hr

/-- Offset of layer `l`'s split block in `splitTables`. -/
def splitOff (l : Fin 4) : Nat := denseSplitBase l - 0xff8d80

theorem split_facts : ∀ l : Fin 4,
    denseSplitBase l = 0xff8d80 + splitOff l ∧ splitOff l + 16 * (splitHi l + 1 - splitLo l) ≤ 27872 ∧
      splitOff l % 8 = 0 ∧ splitLo l ≤ splitHi l := by
  decide

private theorem splitTables_window_0 (o c : Nat) (h : o + c ≤ (denseSplitBlock 0).length) :
    (splitTables.drop (0 + o)).take c = ((denseSplitBlock 0).drop o).take c := by
  rw [Nat.zero_add]
  unfold splitTables
  rw [DenseList.take_drop_append_left _ _
      (DenseList.le_length_append (B := denseSplitBlock 2)
        (DenseList.le_length_append (B := denseSplitBlock 1) h)),
    DenseList.take_drop_append_left _ _ (DenseList.le_length_append (B := denseSplitBlock 1) h),
    DenseList.take_drop_append_left _ _ h]

private theorem splitTables_window_1 (o c : Nat) (h : o + c ≤ (denseSplitBlock 1).length) :
    (splitTables.drop ((denseSplitBlock 0).length + o)).take c = ((denseSplitBlock 1).drop o).take c := by
  have h01 := DenseList.add_le_length_append (A := denseSplitBlock 0) h
  unfold splitTables
  rw [DenseList.take_drop_append_left _ _ (DenseList.le_length_append (B := denseSplitBlock 2) h01),
    DenseList.take_drop_append_left _ _ h01,
    DenseList.take_drop_append_right _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private theorem splitTables_window_2 (o c : Nat) (h : o + c ≤ (denseSplitBlock 2).length) :
    (splitTables.drop ((denseSplitBlock 0 ++ denseSplitBlock 1).length + o)).take c =
      ((denseSplitBlock 2).drop o).take c := by
  have h012 := DenseList.add_le_length_append (A := denseSplitBlock 0 ++ denseSplitBlock 1) h
  unfold splitTables
  rw [DenseList.take_drop_append_left _ _ h012,
    DenseList.take_drop_append_right _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private theorem splitTables_window_3 (o c : Nat) :
    (splitTables.drop ((denseSplitBlock 0 ++ denseSplitBlock 1 ++ denseSplitBlock 2).length + o)).take c =
      ((denseSplitBlock 3).drop o).take c := by
  unfold splitTables
  rw [DenseList.take_drop_append_right _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem splitTables_window (l : Fin 4) (o c : Nat) (h : o + c ≤ (denseSplitBlock l).length) :
    (splitTables.drop (splitOff l + o)).take c = ((denseSplitBlock l).drop o).take c := by
  rcases fin4_cases l with rfl | rfl | rfl | rfl
  · have e : splitOff 0 = 0 := by decide
    rw [e]; exact splitTables_window_0 o c h
  · have e : splitOff 1 = (denseSplitBlock 0).length := by
      rw [denseSplitBlock_length_0]; decide
    rw [e]; exact splitTables_window_1 o c h
  · have e : splitOff 2 = (denseSplitBlock 0 ++ denseSplitBlock 1).length := by
      rw [List.length_append, denseSplitBlock_length_0, denseSplitBlock_length_1]; decide
    rw [e]; exact splitTables_window_2 o c h
  · have e : splitOff 3 = (denseSplitBlock 0 ++ denseSplitBlock 1 ++ denseSplitBlock 2).length := by
      rw [List.length_append, List.length_append, denseSplitBlock_length_0, denseSplitBlock_length_1,
        denseSplitBlock_length_2]; decide
    rw [e]; exact splitTables_window_3 o c

/-- The loader's write of `P ++ splitTables ++ Z` with the split tables at `0xff8d80` puts every split entry at
its address. -/
theorem splitAt_write (s : MachineState) (base : Word) (P Z : List Byte) (hb : base.toNat + P.length = 0xff8d80)
    (hP8 : P.length % 8 = 0) (hZ : Z.length ≤ 2 ^ 20) : SplitAt (s.writeBytesAsWords base (P ++ splitTables ++ Z)) := by
  intro l u h1 h2
  obtain ⟨hsb, hend, hal, -⟩ := split_facts l
  have hsbl : (denseSplitBlock l).length = 16 * (splitHi l + 1 - splitLo l) := by
    rw [denseSplitBlock_length, Nat.mul_comm]
  have hk : u - splitLo l < splitHi l + 1 - splitLo l := by omega
  have hlen : (P ++ splitTables ++ Z).length = P.length + 27872 + Z.length := by
    rw [List.length_append, List.length_append, splitTables_length]
  have hPT : (P ++ splitTables).length = P.length + 27872 := by
    rw [List.length_append, splitTables_length]
  have hoff : ∀ r : Nat, r % 8 = 0 → r + 8 ≤ 16 →
      (s.writeBytesAsWords base (P ++ splitTables ++ Z)).getMem
        (BitVec.ofNat 64 (denseSplitBase l + 16 * (u - splitLo l) + r)) =
      BitVec.ofNat 64 (splitPrefix l u / 2 ^ (8 * r)) := by
    intro r hr8 hr
    have haddr : denseSplitBase l + 16 * (u - splitLo l) + r =
        base.toNat + (P.length + (splitOff l + (16 * (u - splitLo l) + r))) := by omega
    have hw := data_word s base (P ++ splitTables ++ Z) (by rw [hlen]; omega)
      (P.length + (splitOff l + (16 * (u - splitLo l) + r))) (by omega) (by rw [hlen]; omega)
    rw [haddr, hw, DenseList.take_drop_append_left _ _ (by rw [hPT]; omega),
      DenseList.take_drop_append_right _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      splitTables_window l _ 8 (by rw [hsbl]; omega), denseSplitBlock_window l hk hr,
      bytesToWordLE_leBytes_window 16 _ r (by omega), Nat.add_sub_cancel' h1]
  refine ⟨?_, ?_⟩
  · have h0 := hoff 0 (by decide) (by decide)
    rw [Nat.add_zero, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at h0
    exact h0
  · exact hoff 8 (by decide) (by decide)

/-! ### Verify's data: the split blocks of layers 2, 3 -/

/-- The split entries of layers 2, 3 (verify's loader data). -/
def SplitAtV (s : MachineState) : Prop :=
  ∀ l : Fin 4, 2 ≤ l.val → ∀ u : Nat, splitLo l ≤ u → u ≤ splitHi l →
    s.getMem (BitVec.ofNat 64 (denseSplitBase l + 16 * (u - splitLo l))) =
        BitVec.ofNat 64 (splitPrefix l u) ∧
      s.getMem (BitVec.ofNat 64 (denseSplitBase l + 16 * (u - splitLo l) + 8)) =
        BitVec.ofNat 64 (splitPrefix l u / 2 ^ 64)

/-- Offset of layer `l`'s split block in `splitTables23` (`2 ≤ l`). -/
def splitOffV (l : Fin 4) : Nat := denseSplitBase l - 0xffbda0

theorem split_factsV : ∀ l : Fin 4, 2 ≤ l.val →
    denseSplitBase l = 0xffbda0 + splitOffV l ∧ splitOffV l + 16 * (splitHi l + 1 - splitLo l) ≤ 15552 ∧
      splitOffV l % 8 = 0 ∧ splitLo l ≤ splitHi l := by
  decide

private theorem splitTables23_window_2 (o c : Nat) (h : o + c ≤ (denseSplitBlock 2).length) :
    (splitTables23.drop (0 + o)).take c = ((denseSplitBlock 2).drop o).take c := by
  rw [Nat.zero_add]
  unfold splitTables23
  rw [DenseList.take_drop_append_left _ _ h]

private theorem splitTables23_window_3 (o c : Nat) :
    (splitTables23.drop ((denseSplitBlock 2).length + o)).take c =
      ((denseSplitBlock 3).drop o).take c := by
  unfold splitTables23
  rw [DenseList.take_drop_append_right _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem splitTables23_window (l : Fin 4) (hl : 2 ≤ l.val) (o c : Nat) (h : o + c ≤ (denseSplitBlock l).length) :
    (splitTables23.drop (splitOffV l + o)).take c = ((denseSplitBlock l).drop o).take c := by
  rcases fin4_cases l with rfl | rfl | rfl | rfl
  · exact absurd hl (by decide)
  · exact absurd hl (by decide)
  · have e : splitOffV 2 = 0 := by decide
    rw [e]; exact splitTables23_window_2 o c h
  · have e : splitOffV 3 = (denseSplitBlock 2).length := by
      rw [denseSplitBlock_length_2]; decide
    rw [e]; exact splitTables23_window_3 o c

/-- The loader's write of `splitTables23 ++ Z` at `0xffbda0` puts every split entry of layers 2, 3 at its
address. -/
theorem splitAtV_write (s : MachineState) (base : Word) (Z : List Byte) (hb : base.toNat = 0xffbda0)
    (hZ : Z.length ≤ 2 ^ 20) : SplitAtV (s.writeBytesAsWords base (splitTables23 ++ Z)) := by
  intro l hl u h1 h2
  obtain ⟨hsb, hend, hal, -⟩ := split_factsV l hl
  have hsbl : (denseSplitBlock l).length = 16 * (splitHi l + 1 - splitLo l) := by
    rw [denseSplitBlock_length, Nat.mul_comm]
  have hk : u - splitLo l < splitHi l + 1 - splitLo l := by omega
  have hlen : (splitTables23 ++ Z).length = 15552 + Z.length := by
    rw [List.length_append, splitTables23_length]
  have hoff : ∀ r : Nat, r % 8 = 0 → r + 8 ≤ 16 →
      (s.writeBytesAsWords base (splitTables23 ++ Z)).getMem
        (BitVec.ofNat 64 (denseSplitBase l + 16 * (u - splitLo l) + r)) =
      BitVec.ofNat 64 (splitPrefix l u / 2 ^ (8 * r)) := by
    intro r hr8 hr
    have haddr : denseSplitBase l + 16 * (u - splitLo l) + r =
        base.toNat + (splitOffV l + (16 * (u - splitLo l) + r)) := by omega
    have hw := data_word s base (splitTables23 ++ Z) (by rw [hlen]; omega)
      (splitOffV l + (16 * (u - splitLo l) + r)) (by omega) (by rw [hlen]; omega)
    rw [haddr, hw, DenseList.take_drop_append_left _ _ (by rw [splitTables23_length]; omega),
      splitTables23_window l hl _ 8 (by rw [hsbl]; omega), denseSplitBlock_window l hk hr,
      bytesToWordLE_leBytes_window 16 _ r (by omega), Nat.add_sub_cancel' h1]
  refine ⟨?_, ?_⟩
  · have h0 := hoff 0 (by decide) (by decide)
    rw [Nat.add_zero, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at h0
    exact h0
  · exact hoff 8 (by decide) (by decide)

theorem splitAtV_of_getMem_eq {s t : MachineState} (h : SplitAtV s)
    (heq : ∀ a : Word, 0xffbda0 ≤ a.toNat → t.getMem a = s.getMem a) : SplitAtV t := by
  intro l hl u h1 h2
  obtain ⟨hsb, hend, -, -⟩ := split_factsV l hl
  obtain ⟨hlo, hhi⟩ := h l hl u h1 h2
  refine ⟨?_, ?_⟩
  · rw [heq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact hlo
  · rw [heq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact hhi

/-! ### The entry shims -/

private theorem shim_step {image : Image} {s : MachineState} {i : Instr}
    (hf : fetch image s = some (.base i)) (hs : ordinaryStep s (.base i) = some (execInstrBr s i))
    (hc : instructionCycles (.base i) = 1) :
    Steps image s 1 1 (execInstrBr s i) :=
  Steps.of_eq (Steps.step hf hs (Steps.refl _)) rfl (by rw [hc])

private theorem getReg_jal (t : MachineState) (rd : Reg) (off : BitVec 21) (r : Reg) (h : rd ≠ r) :
    (execInstrBr t (.JAL rd off)).getReg r = t.getReg r := by
  show ((t.setReg rd (t.pc + 4)).setPC (t.pc + signExtend21 off)).getReg r = _
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h]

private theorem getReg_jal_x0 (t : MachineState) (off : BitVec 21) (r : Reg) :
    (execInstrBr t (.JAL .x0 off)).getReg r = t.getReg r := by
  show ((t.setReg .x0 (t.pc + 4)).setPC (t.pc + signExtend21 off)).getReg r = _
  rw [MachineState.getReg_setPC]; rfl

private theorem getReg_jal_self (t : MachineState) (rd : Reg) (off : BitVec 21) (h : rd ≠ .x0) :
    (execInstrBr t (.JAL rd off)).getReg rd = t.pc + 4 := by
  show ((t.setReg rd (t.pc + 4)).setPC (t.pc + signExtend21 off)).getReg rd = _
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq h]

private theorem getReg_lui (t : MachineState) (rd : Reg) (imm : BitVec 20) (r : Reg) (h : rd ≠ r) :
    (execInstrBr t (.LUI rd imm)).getReg r = t.getReg r := by
  show ((t.setReg rd ((imm.zeroExtend 32 <<< 12 : BitVec 32).signExtend 64)).setPC (t.pc + 4)).getReg r = _
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h]

private theorem getReg_lui_self (t : MachineState) (rd : Reg) (imm : BitVec 20) (h : rd ≠ .x0) :
    (execInstrBr t (.LUI rd imm)).getReg rd = (imm.zeroExtend 32 <<< 12 : BitVec 32).signExtend 64 := by
  show ((t.setReg rd ((imm.zeroExtend 32 <<< 12 : BitVec 32).signExtend 64)).setPC (t.pc + 4)).getReg rd = _
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq h]

private theorem getReg_addi (t : MachineState) (rd rs : Reg) (imm : BitVec 12) (r : Reg) (h : rd ≠ r) :
    (execInstrBr t (.ADDI rd rs imm)).getReg r = t.getReg r := by
  show ((t.setReg rd (t.getReg rs + signExtend12 imm)).setPC (t.pc + 4)).getReg r = _
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h]

private theorem getReg_addi_self (t : MachineState) (rd rs : Reg) (imm : BitVec 12) (h : rd ≠ .x0) :
    (execInstrBr t (.ADDI rd rs imm)).getReg rd = t.getReg rs + signExtend12 imm := by
  show ((t.setReg rd (t.getReg rs + signExtend12 imm)).setPC (t.pc + 4)).getReg rd = _
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq h]

/-- The sign image's entry shim: four instructions from pc `0x1000` reach the count-build driver with
`ra = 0x1004`, `sp = DATA_BASE`; no other register and no memory word changes. -/
theorem sign_entry_shim (s : MachineState) (hpc : s.pc = 0x1000#64) :
    ∃ t, Steps signImage s 4 4 t ∧ t.pc = SG_PC_cb_drv ∧ t.getReg .x1 = 0x1004#64 ∧
      t.getReg .x2 = DATA_BASE ∧ RegsPreserved [.x1, .x2] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hp1 : (execInstrBr s (.JAL .x1 1380#21)).pc = SG_PC_sg_entry_shim + BitVec.ofNat 64 (4 * 0) := by
    show s.pc + signExtend21 1380#21 = _; rw [hpc]; decide
  have hp2 : (execInstrBr (execInstrBr s (.JAL .x1 1380#21)) (.LUI .x2 0x1000#20)).pc =
      SG_PC_sg_entry_shim + BitVec.ofNat 64 (4 * 1) := by
    show s.pc + signExtend21 1380#21 + 4 = _; rw [hpc]; decide
  have hp3 : (execInstrBr (execInstrBr (execInstrBr s (.JAL .x1 1380#21)) (.LUI .x2 0x1000#20))
      (.ADDI .x2 .x2 0xb50#12)).pc = SG_PC_sg_entry_shim + BitVec.ofNat 64 (4 * 2) := by
    show s.pc + signExtend21 1380#21 + 4 + 4 = _; rw [hpc]; decide
  have h1 := shim_step (image := signImage) (s := s) (i := .JAL .x1 1380#21) (by
    rw [CodeAt.fetch_at codeAt_SG_start 0 _ rfl s (by rw [hpc]; decide)]; rfl) rfl rfl
  have h2 := shim_step (image := signImage) (i := .LUI .x2 0x1000#20) (by
    rw [CodeAt.fetch_at codeAt_SG_sg_entry_shim 0 _ rfl _ hp1]; rfl) rfl rfl
  have h3 := shim_step (image := signImage) (i := .ADDI .x2 .x2 0xb50#12) (by
    rw [CodeAt.fetch_at codeAt_SG_sg_entry_shim 1 _ rfl _ hp2]; rfl) rfl rfl
  have h4 := shim_step (image := signImage) (i := .JAL .x0 6196#21) (by
    rw [CodeAt.fetch_at codeAt_SG_sg_entry_shim 2 _ rfl _ hp3]; rfl) rfl rfl
  refine ⟨_, Steps.of_eq (h1.trans (h2.trans (h3.trans h4))) rfl rfl, ?_, ?_, ?_, ?_, fun _ => rfl⟩
  · show s.pc + signExtend21 1380#21 + 4 + 4 + signExtend21 6196#21 = _; rw [hpc]; decide
  · rw [getReg_jal_x0, getReg_addi _ _ _ _ _ (by decide), getReg_lui _ _ _ _ (by decide),
      getReg_jal_self _ _ _ (by decide), hpc]
    decide
  · rw [getReg_jal_x0, getReg_addi_self _ _ _ _ (by decide), getReg_lui_self _ _ _ (by decide)]
    decide
  · intro r hr
    have h1 : Reg.x1 ≠ r := fun h => hr (by simp [← h])
    have h2 : Reg.x2 ≠ r := fun h => hr (by simp [← h])
    rw [getReg_jal_x0, getReg_addi _ _ _ _ _ h2, getReg_lui _ _ _ _ h2, getReg_jal _ _ _ _ h1]

/-- The verify image's entry shim (as the sign image's). -/
theorem verify_entry_shim (s : MachineState) (hpc : s.pc = 0x1000#64) :
    ∃ t, Steps verifyImage s 4 4 t ∧ t.pc = VF_PC_cb_drv ∧ t.getReg .x1 = 0x1004#64 ∧
      t.getReg .x2 = DATA_BASE ∧ RegsPreserved [.x1, .x2] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hp1 : (execInstrBr s (.JAL .x1 1272#21)).pc = VF_PC_vf_entry_shim + BitVec.ofNat 64 (4 * 0) := by
    show s.pc + signExtend21 1272#21 = _; rw [hpc]; decide
  have hp2 : (execInstrBr (execInstrBr s (.JAL .x1 1272#21)) (.LUI .x2 0x1000#20)).pc =
      VF_PC_vf_entry_shim + BitVec.ofNat 64 (4 * 1) := by
    show s.pc + signExtend21 1272#21 + 4 = _; rw [hpc]; decide
  have hp3 : (execInstrBr (execInstrBr (execInstrBr s (.JAL .x1 1272#21)) (.LUI .x2 0x1000#20))
      (.ADDI .x2 .x2 0xb50#12)).pc = VF_PC_vf_entry_shim + BitVec.ofNat 64 (4 * 2) := by
    show s.pc + signExtend21 1272#21 + 4 + 4 = _; rw [hpc]; decide
  have h1 := shim_step (image := verifyImage) (s := s) (i := .JAL .x1 1272#21) (by
    rw [CodeAt.fetch_at codeAt_VF_start 0 _ rfl s (by rw [hpc]; decide)]; rfl) rfl rfl
  have h2 := shim_step (image := verifyImage) (i := .LUI .x2 0x1000#20) (by
    rw [CodeAt.fetch_at codeAt_VF_vf_entry_shim 0 _ rfl _ hp1]; rfl) rfl rfl
  have h3 := shim_step (image := verifyImage) (i := .ADDI .x2 .x2 0xb50#12) (by
    rw [CodeAt.fetch_at codeAt_VF_vf_entry_shim 1 _ rfl _ hp2]; rfl) rfl rfl
  have h4 := shim_step (image := verifyImage) (i := .JAL .x0 4488#21) (by
    rw [CodeAt.fetch_at codeAt_VF_vf_entry_shim 2 _ rfl _ hp3]; rfl) rfl rfl
  refine ⟨_, Steps.of_eq (h1.trans (h2.trans (h3.trans h4))) rfl rfl, ?_, ?_, ?_, ?_, fun _ => rfl⟩
  · show s.pc + signExtend21 1272#21 + 4 + 4 + signExtend21 4488#21 = _; rw [hpc]; decide
  · rw [getReg_jal_x0, getReg_addi _ _ _ _ _ (by decide), getReg_lui _ _ _ _ (by decide),
      getReg_jal_self _ _ _ (by decide), hpc]
    decide
  · rw [getReg_jal_x0, getReg_addi_self _ _ _ _ (by decide), getReg_lui_self _ _ _ (by decide)]
    decide
  · intro r hr
    have h1 : Reg.x1 ≠ r := fun h => hr (by simp [← h])
    have h2 : Reg.x2 ≠ r := fun h => hr (by simp [← h])
    rw [getReg_jal_x0, getReg_addi _ _ _ _ _ h2, getReg_lui _ _ _ _ h2, getReg_jal _ _ _ _ h1]

/-! ### The preludes -/

/-- Steps of the sign prelude: shim, four count layers, four split layers, final jump. -/
def SG_PRELUDE_STEPS : Nat := 4 + (cbChainSteps + 1) + sbChainSteps
/-- Cycles of the sign prelude (`mul`/`mulhu` cost more than one cycle). -/
def SG_PRELUDE_CYCLES : Nat := 4 + (cbChainSteps + 1) + sbChainCycles
/-- Steps of the verify prelude: shim, four count layers, layer 0's split table, final jump. -/
def VF_PRELUDE_STEPS : Nat := 4 + (cbChainSteps + 1) + vfSbSteps
/-- Cycles of the verify prelude. -/
def VF_PRELUDE_CYCLES : Nat := 4 + (cbChainSteps + 1) + vfSbCycles

theorem splitAt_of_getMem_eq {s t : MachineState} (h : SplitAt s)
    (heq : ∀ a : Word, 0xff8d80 ≤ a.toNat → t.getMem a = s.getMem a) : SplitAt t := by
  intro l u h1 h2
  obtain ⟨hsb, hend, -, -⟩ := split_facts l
  obtain ⟨hlo, hhi⟩ := h l u h1 h2
  refine ⟨?_, ?_⟩
  · rw [heq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact hlo
  · rw [heq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact hhi

theorem sign_prelude (s : MachineState) (hpc : s.pc = 0x1000#64)
    (hz : ∀ a : Word, 0xfc70b8 ≤ a.toNat → a.toNat < 0xff8d80 → s.getMem a = 0) :
    ∃ t, Steps signImage s SG_PRELUDE_STEPS SG_PRELUDE_CYCLES t ∧ t.pc = SG_PC_gc_tb ∧
      t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = DATA_BASE ∧ MemEqOutside [(0xfc71d8, 0xfffa60)] s t ∧
      DenseAt t := by
  obtain ⟨u, hs1, hpc1, hx1, hx2, hr1, hm1⟩ := sign_entry_shim s hpc
  obtain ⟨t, hs2, hpc2, D0, D1, D2, D3, hf, hr2⟩ := sg_cb_run u hpc1
    (fun a h1 h2 => by rw [hm1]; exact hz a h1 (by omega))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, B0, B1, B2, B3⟩ := cbVals
  rw [← B0] at D0; rw [← B1] at D1; rw [← B2] at D2; rw [← B3] at D3
  obtain ⟨w, hs3, hpc3, E0, E1, E2, E3, S0, S1, S2, S3, hf3, hr3⟩ := sg_sb_run t hpc2 D0 D1 D2 D3
  have hfr : ∀ a : Word, (a.toNat < 0xfc71d8 ∨ 0xfffa60 ≤ a.toNat) → w.getMem a = s.getMem a := by
    intro a ha; rw [hf3 a (by omega), hf a (by omega), hm1]
  refine ⟨w, Steps.of_eq ((hs1.trans hs2).trans hs3) (by unfold SG_PRELUDE_STEPS; omega)
    (by unfold SG_PRELUDE_CYCLES; omega), hpc3, ?_, ?_, fun a ha => hfr a ?_, ?_⟩
  · rw [hr3 _ (by decide), hr2 _ (by decide), hx1]
  · rw [hr3 _ (by decide), hr2 _ (by decide), hx2]
  · have := ha _ List.mem_cons_self; simp only at this; omega
  · refine DenseAt.of_parts (fun l => ?_) (fun l => ?_)
    · rcases fin4_cases l with rfl | rfl | rfl | rfl
      · exact E0
      · exact E1
      · exact E2
      · exact E3
    · rcases fin4_cases l with rfl | rfl | rfl | rfl
      · exact S0
      · exact S1
      · exact S2
      · exact S3

theorem verify_prelude (s : MachineState) (hpc : s.pc = 0x1000#64)
    (hz : ∀ a : Word, 0xfc70b8 ≤ a.toNat → a.toNat < 0xff8d80 → s.getMem a = 0) (hs : SplitAtV s) :
    ∃ t, Steps verifyImage s VF_PRELUDE_STEPS VF_PRELUDE_CYCLES t ∧ t.pc = VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = DATA_BASE ∧ MemEqOutside [(0xfc71d8, 0xffbda0)] s t ∧
      DenseAt t := by
  obtain ⟨u, hs1, hpc1, hx1, hx2, hr1, hm1⟩ := verify_entry_shim s hpc
  obtain ⟨t, hs2, hpc2, D0, D1, D2, D3, hf, hr2⟩ := vf_cb_run u hpc1
    (fun a h1 h2 => by rw [hm1]; exact hz a h1 (by omega))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, B0, B1, B2, B3⟩ := cbVals
  rw [← B0] at D0; rw [← B1] at D1; rw [← B2] at D2; rw [← B3] at D3
  obtain ⟨w, hs3, hpc3, S0, S1, hf3, hr3⟩ := vf_sb_run t hpc2 D0 D1
  have hfr : ∀ a : Word, (a.toNat < 0xfc71d8 ∨ 0xffbda0 ≤ a.toNat) → w.getMem a = s.getMem a := by
    intro a ha; rw [hf3 a (by omega), hf a (by omega), hm1]
  refine ⟨w, Steps.of_eq ((hs1.trans hs2).trans hs3) (by unfold VF_PRELUDE_STEPS; omega)
    (by unfold VF_PRELUDE_CYCLES; omega), hpc3, ?_, ?_, fun a ha => hfr a ?_, ?_⟩
  · rw [hr3 _ (by decide), hr2 _ (by decide), hx1]
  · rw [hr3 _ (by decide), hr2 _ (by decide), hx2]
  · have := ha _ List.mem_cons_self; simp only at this; omega
  · have hV := splitAtV_of_getMem_eq hs fun a ha => hfr a (Or.inr ha)
    have hkeep : ∀ a : Word, a.toNat < 0xff8d80 → w.getMem a = t.getMem a := fun a ha => hf3 a (Or.inl ha)
    refine DenseAt.of_parts (fun l => ?_) (fun l => ?_)
    · rcases fin4_cases l with rfl | rfl | rfl | rfl
      · exact cbDone_keep' 0 t w D0 hkeep
      · exact cbDone_keep' 1 t w D1 hkeep
      · exact cbDone_keep' 2 t w D2 hkeep
      · exact cbDone_keep' 3 t w D3 hkeep
    · rcases fin4_cases l with rfl | rfl | rfl | rfl
      · exact S0
      · exact S1
      · exact hV 2 (by decide)
      · exact hV 3 (by decide)

/-! ### The preconditions in the loader's initial states -/

theorem getMem_writeBytesAsWords_below (s : MachineState) (base : Word) (bs : List Byte) (a : Word)
    (hb : base.toNat + bs.length + 8 < 2 ^ 64) (ha : a.toNat < base.toNat) :
    (s.writeBytesAsWords base bs).getMem a = s.getMem a :=
  getMem_writeBytesAsWords_ne s base bs a fun k hk heq => by
    have h1 := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)] at h1
    omega

theorem getMem_writeBytesAsWords_above (s : MachineState) (base : Word) (bs : List Byte) (a : Word)
    (hb : base.toNat + bs.length + 8 < 2 ^ 64) (ha : base.toNat + bs.length ≤ a.toNat) :
    (s.writeBytesAsWords base bs).getMem a = s.getMem a :=
  getMem_writeBytesAsWords_ne s base bs a fun k hk heq => by
    have h1 := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)] at h1
    omega

theorem sign_prelude_init (sk : SecretKey) (msg : Message) :
    let s := initialState submission .sign (sk, msg)
    (∀ a : Word, 0xfc70b8 ≤ a.toNat → a.toNat < 0xff8d80 → s.getMem a = 0) := by
  intro s
  have hfold : s = (((Riscv.initialMachine.writeBytesAsWords SG_IMAGE_DATA_BASE signData).writeBytesAsWords
      0#64 (bytes sk)).writeBytesAsWords 48#64 (bytes msg)).setReg .x2 SG_IMAGE_DATA_BASE :=
    initialState_sign_eq sk msg
  have hsk : (bytes sk).length = 32 := by simp [bytes]
  have hmsg : (bytes msg).length = 32 := by simp [bytes]
  have hlow : ∀ (u : MachineState) (a : Word), 0x1000 ≤ a.toNat →
      ((((u.writeBytesAsWords 0#64 (bytes sk)).writeBytesAsWords 48#64 (bytes msg)).setReg .x2
        SG_IMAGE_DATA_BASE).getMem a = u.getMem a) := by
    intro u a ha
    rw [MachineState.getMem_setReg, getMem_writeBytesAsWords_above _ _ _ _ (by rw [hmsg]; decide)
      (by rw [hmsg]; simp only [BitVec.toNat_ofNat]; omega),
      getMem_writeBytesAsWords_above _ _ _ _ (by rw [hsk]; decide)
      (by rw [hsk]; simp only [BitVec.toNat_ofNat]; omega)]
  have hdlen : signData.length = 1440 := signData_length
  have hS : SG_IMAGE_DATA_BASE.toNat = 0xfffa60 := SG_IMAGE_DATA_BASE_toNat
  intro a h1 h2
  rw [hfold, hlow _ a (by omega), getMem_writeBytesAsWords_below _ _ _ _ (by rw [hS, hdlen]; decide)
    (by rw [hS]; omega)]
  rfl

theorem verify_prelude_init (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    let s := initialState submission .verify (msg, pk, raw)
    (∀ a : Word, 0xfc70b8 ≤ a.toNat → a.toNat < 0xff8d80 → s.getMem a = 0) ∧ SplitAtV s := by
  intro s
  have hfold : s = ((((Riscv.initialMachine.writeBytesAsWords VF_IMAGE_DATA_BASE verifyData).writeBytesAsWords
      48#64 (bytes msg)).writeBytesAsWords 32#64 (bytes pk)).writeBytesAsWords
      80#64 (bytes raw)).setReg .x2 VF_IMAGE_DATA_BASE :=
    initialState_verify_eq msg pk raw
  have hmsg : (bytes msg).length = 32 := by simp [bytes]
  have hpk : (bytes pk).length = 16 := by simp [bytes]
  have hraw : (bytes raw).length = SIG_BYTES := by simp [bytes]
  have hlow : ∀ (u : MachineState) (a : Word), 0x1000 ≤ a.toNat →
      (((((u.writeBytesAsWords 48#64 (bytes msg)).writeBytesAsWords 32#64 (bytes pk)).writeBytesAsWords
        80#64 (bytes raw)).setReg .x2 VF_IMAGE_DATA_BASE).getMem a = u.getMem a) := by
    intro u a ha
    rw [MachineState.getMem_setReg, getMem_writeBytesAsWords_above _ _ _ _ (by rw [hraw]; decide)
      (by rw [hraw]; simp only [BitVec.toNat_ofNat, SIG_BYTES]; omega),
      getMem_writeBytesAsWords_above _ _ _ _ (by rw [hpk]; decide)
      (by rw [hpk]; simp only [BitVec.toNat_ofNat]; omega),
      getMem_writeBytesAsWords_above _ _ _ _ (by rw [hmsg]; decide)
      (by rw [hmsg]; simp only [BitVec.toNat_ofNat]; omega)]
  have hdlen : verifyData.length = 16992 := verifyData_length
  have hV : VF_IMAGE_DATA_BASE.toNat = 0xffbda0 := VF_IMAGE_DATA_BASE_toNat
  refine ⟨fun a h1 h2 => ?_, ?_⟩
  · rw [hfold, hlow _ a (by omega), getMem_writeBytesAsWords_below _ _ _ _ (by rw [hV, hdlen]; decide)
      (by rw [hV]; omega)]
    rfl
  · have hw := splitAtV_write Riscv.initialMachine VF_IMAGE_DATA_BASE (stackRoom ++ rodataBytes) hV
      (by rw [List.length_append, stackRoom_length, rodataBytes_length]; decide)
    have e : splitTables23 ++ (stackRoom ++ rodataBytes) = verifyData := by
      rw [← List.append_assoc]; rfl
    rw [e] at hw
    rw [hfold]
    exact splitAtV_of_getMem_eq hw fun a ha => hlow _ a (by omega)

end ShrincsGolfCandidate.F5d.Prelude

#print axioms ShrincsGolfCandidate.F5d.Prelude.sign_prelude
#print axioms ShrincsGolfCandidate.F5d.Prelude.verify_prelude
#print axioms ShrincsGolfCandidate.F5d.Prelude.sign_prelude_init
#print axioms ShrincsGolfCandidate.F5d.Prelude.verify_prelude_init

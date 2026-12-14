import ShrincsGolfCandidate.S2795.Machine.Base

set_option compiler.extract_closed false

/-!
The ordinal-zero predictor uses an existing signed byte load as a marker.
A hit can come from the register, tag or immediate tree. In the last two
cases the caller ignores x14. The read is safe on every path.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Predict

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base

set_option Elab.async false
set_option maxHeartbeats 320000
set_option linter.unusedVariables false

def valid (h : MachineState) : Prop :=
  accessValid (h.getReg .x8 + signExtend12 4089#12) 1 = true

def prior (h : MachineState) : Byte :=
  h.getByte (h.getReg .x8 + signExtend12 4089#12)

theorem transport {h s : MachineState} (hx : s.getReg .x8 = h.getReg .x8)
    (hm : ∀ a, s.getMem a = h.getMem a) : prior s = prior h := by
  simp only [prior, MachineState.getByte, hx, hm]

theorem safe {h s : MachineState} (hx : s.getReg .x8 = h.getReg .x8)
    (hv : valid h) : valid s := by unfold valid; rw [hx]; exact hv

/-- Check each interval in the canonical prefix tree. Its total width
    includes all the unused counts in the shared table suffix. -/
def marks (test : Byte → Nat → Bool) : List Byte → Nat → Bool
  | [], _ => true
  | n :: ns, pos =>
    (List.range n.toNat).all (fun i => test n (pos+i) == decide (pos+i = 0)) &&
    marks test ns (pos + n.toNat)

theorem marker {test : Byte → Nat → Bool} {n : Byte} {ns : List Byte} {pos i : Nat}
    (h : marks test (n :: ns) pos = true) (hi : i < n.toNat) :
    test n (pos + i) = true ↔ pos + i = 0 := by
  simp only [marks, Bool.and_eq_true] at h
  have he := List.all_eq_true.mp h.1 i (List.mem_range.mpr hi)
  rw [beq_iff_eq.mp he, decide_eq_true_eq]

theorem suffix {test : Byte → Nat → Bool} {n : Byte} {ns : List Byte} {pos : Nat}
    (h : marks test (n :: ns) pos = true) : marks test ns (pos + n.toNat) = true := by
  simp only [marks, Bool.and_eq_true] at h
  exact h.2

def result (h : MachineState) (r : Reg) : Word :=
  if h.getReg .x10 = h.getReg r then (prior h).zeroExtend 64 else h.getReg .x13 <<< (3 : Nat)

def At (image : Image) (pc : Word) (i : Instruction) : Prop :=
  ∀ s : MachineState, s.pc = pc → fetch image s = some i

def Start (image : Image) (pc q : Word) : Prop :=
  ∀ s : MachineState, s.pc = pc → ∃ k ≤ 2,
    Steps image s k k ((s.setReg .x14 (s.getReg .x13 <<< (3 : Nat))).setPC q)

theorem shift {image : Image} {pc : Word}
    (hf : At image pc (.base (.SLLI .x14 .x13 3#6))) {s : MachineState} (hp : s.pc = pc) :
    Steps image s 1 1 ((s.setReg .x14 (s.getReg .x13 <<< (3 : Nat))).setPC (pc + 4#64)) := by
  subst pc
  exact Steps.step (hf s rfl)
    ((classify_sound (i := .base (.SLLI .x14 .x13 3#6)) (m := .alu .x14 .sll (.reg .x13) (.imm 3#64)) rfl s).trans rfl) (Steps.refl _)

theorem skip {image : Image} {pc : Word} {off : BitVec 21}
    (hf : At image pc (.base (.SLLI .x14 .x13 3#6)))
    (hj : At image (pc + 4#64) (.base (.JAL .x0 off))) :
    Start image pc (pc + 4#64 + signExtend21 off) := by
  intro s hp
  let t := (s.setReg .x14 (s.getReg .x13 <<< (3 : Nat))).setPC (pc + 4#64)
  have st : Steps image t 1 1 (t.setPC (pc + 4#64 + signExtend21 off)) :=
    Steps.step (hj t rfl)
      ((classify_sound (i := .base (.JAL .x0 off)) (m := .jal .x0 (signExtend21 off)) rfl t).trans rfl) (Steps.refl _)
  exact ⟨2, le_rfl, (shift hf hp).trans st⟩

private theorem ret {image : Image} {pc ra : Word} {s : MachineState}
    (hf : At image pc (.base (.JALR .x0 .x1 0#12))) (hp : s.pc = pc)
    (hra : s.getReg .x1 = ra) (hal : ra &&& 0xfffffffffffffffe#64 = ra) :
    Steps image s 1 1 (s.setPC ra) := by
  have he : (Micro.jalr .x0 .x1 0#64).exec s = some (s.setPC ra) := by
    change some (s.setPC ((s.getReg .x1 + 0#64) &&& 0xfffffffffffffffe#64)) = _
    rw [hra, BitVec.add_zero, hal]
  exact Steps.step (hf s hp) ((classify_sound (i := .base (.JALR .x0 .x1 0#12)) (m := .jalr .x0 .x1 0#64) rfl s).trans he) (Steps.refl _)

private theorem overwrite (h : MachineState) (a b : Word) :
    (h.setReg .x14 a).setReg .x14 b = h.setReg .x14 b := by
  simp only [MachineState.setReg, MachineState.mk.injEq, and_true]
  funext r
  cases r <;> rfl

private theorem load_ret {image : Image} {q ra : Word} {s : MachineState}
    (hl : At image q (.base (.LBU .x14 .x8 4089#12)))
    (hy : At image (q + 4#64) (.base (.JALR .x0 .x1 0#12)))
    (hp : s.pc = q) (hv : valid s) (hra : s.getReg .x1 = ra)
    (hal : ra &&& 0xfffffffffffffffe#64 = ra) :
    Steps image s 2 2 ((s.setReg .x14 ((prior s).zeroExtend 64)).setPC ra) := by
  let v := (s.setReg .x14 ((prior s).zeroExtend 64)).setPC (q + 4#64)
  have he : (Micro.load .bu .x14 .x8 (signExtend12 4089#12)).exec s = some v := by
    unfold valid at hv
    simp only [Micro.exec, LoadKind.width, hv, ↓reduceIte, hp]
    rfl
  have sl : Steps image s 1 1 v :=
    Steps.step (hl s hp) ((classify_sound (i := .base (.LBU .x14 .x8 4089#12))
      (m := .load .bu .x14 .x8 (signExtend12 4089#12)) rfl s).trans he) (Steps.refl _)
  have sy := ret hy (s := v) rfl (ra := ra) hra hal
  exact sl.trans sy

private theorem branch {image : Image} {q : Word} {s : MachineState} {r : Reg} {off : BitVec 13}
    (hb : At image q (.base (.BNE .x10 r off))) (hp : s.pc = q) :
    Steps image s 1 1
      (s.setPC (if s.getReg .x10 = s.getReg r then q + 4#64 else q + signExtend13 off)) := by
  have he : (Micro.branch .ne .x10 r (signExtend13 off)).exec s =
      some (s.setPC (if s.getReg .x10 = s.getReg r then q + 4#64 else q + signExtend13 off)) := by
    by_cases he : s.getReg .x10 = s.getReg r <;> simp [Micro.exec, CmpOp.eval, hp, he]
  exact Steps.step (hb s hp) ((classify_sound (i := .base (.BNE .x10 r off))
    (m := .branch .ne .x10 r (signExtend13 off)) rfl s).trans he) (Steps.refl _)

private theorem nextpc (q : Word) : q + 4#64 + 4#64 = q + 8#64 := by
  rw [BitVec.add_assoc]; rfl

theorem run {image : Image} {pc q : Word} {r : Reg} {off : BitVec 13}
    (start : Start image pc q) (hr : r ≠ .x14)
    (hb : At image q (.base (.BNE .x10 r off)))
    (hn : At image (q + signExtend13 off) (.base (.JALR .x0 .x1 0#12)))
    (hl : At image (q + 4#64) (.base (.LBU .x14 .x8 4089#12)))
    (hy : At image (q + 8#64) (.base (.JALR .x0 .x1 0#12)))
    {h : MachineState} {ra : Word} (hp : h.pc = pc) (hv : valid h)
    (hra : h.getReg .x1 = ra) (hal : ra &&& 0xfffffffffffffffe#64 = ra) :
    ∃ k ≤ 5, Steps image h k k ((h.setReg .x14 (result h r)).setPC ra) := by
  obtain ⟨k, hk, hs⟩ := start h hp
  let a := h.getReg .x13 <<< (3 : Nat)
  let t := (h.setReg .x14 a).setPC q
  have hr' : t.getReg r = h.getReg r := by
    exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)
  have sb := branch hb (s := t) rfl
  have ha : t.getReg .x10 = h.getReg .x10 := rfl
  rw [ha, hr'] at sb
  by_cases eq : h.getReg .x10 = h.getReg r
  · rw [if_pos eq] at sb
    have hc : At image (q + 4#64 + 4#64) (.base (.JALR .x0 .x1 0#12)) := by
      rw [nextpc]; exact hy
    have sr := load_ret hl hc (s := t.setPC (q + 4#64)) rfl hv (ra := ra) hra hal
    have sr' : Steps image (t.setPC (q + 4#64)) 2 2
        (((h.setReg .x14 a).setReg .x14 ((prior h).zeroExtend 64)).setPC ra) := sr
    rw [overwrite h a] at sr'
    have hval : result h r = (prior h).zeroExtend 64 := if_pos eq
    rw [hval]
    exact ⟨k+3, Nat.add_le_add_right hk 3, hs.trans (sb.trans sr')⟩
  · rw [if_neg eq] at sb
    have sr := ret hn (s := t.setPC (q + signExtend13 off)) rfl (ra := ra) hra hal
    have hval : result h r = a := if_neg eq
    rw [hval]
    exact ⟨k+2, Nat.le_trans (Nat.add_le_add_right hk 2) (by decide), hs.trans (sb.trans sr)⟩

private theorem addr (i : Nat) :
    0xfd0000#64 + BitVec.ofNat 64 (8*i) + signExtend12 4089#12 =
      BitVec.ofNat 64 (0xfcfff9 + 8*i) := by
  rw [add_right_comm, show 0xfd0000#64 + signExtend12 4089#12 = 0xfcfff9#64 from by decide]
  rw [BitVec.ofNat_add]

/-- The preceding byte lies outside the word currently being assembled. -/
theorem valid_at {h : MachineState} {i : Nat} (hi : i ≤ 3567)
    (hx : h.getReg .x8 = 0xfd0000#64 + BitVec.ofNat 64 (8*i)) : valid h := by
  unfold valid
  rw [hx, addr]
  apply accessValid_of_nat _ 1 _ (Nat.mod_one _)
  simp only [BitVec.toNat_ofNat, MEMORY_BYTES]
  omega

theorem slot {s : MachineState} {i : Nat} (hi : i ≤ 3567)
    (hx : s.getReg .x8 = 0xfd0000#64 + BitVec.ofNat 64 (8*i)) :
    prior s = (s.getMem (BitVec.ofNat 64 (0xfcfff8 + 8*i))).extractLsb' 8 8 := by
  unfold prior MachineState.getByte
  have ha : s.getReg .x8 + signExtend12 4089#12 = BitVec.ofNat 64 (0xfcfff8 + 8*i + 1) := by
    rw [hx, addr, show 0xfcfff8 + 8*i + 1 = 0xfcfff9 + 8*i from by omega]
  have hal : alignToDword (BitVec.ofNat 64 (0xfcfff8 + 8*i + 1)) = BitVec.ofNat 64 (0xfcfff8 + 8*i) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  have hb : byteOffset (BitVec.ofNat 64 (0xfcfff8 + 8*i + 1)) = 1 := by
    unfold byteOffset
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show (7 : Nat) % 2 ^ 64 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [ha, hal, hb]
  generalize s.getMem _ = w
  unfold extractByte
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem unmodified {h s : MachineState} {i : Nat} (hi : i ≤ 3567)
    (hx : s.getReg .x8 = 0xfd0000#64 + BitVec.ofNat 64 (8*i))
    (hm : ∀ a, a ≠ 0xfd0000#64 + BitVec.ofNat 64 (8*i) → s.getMem a = h.getMem a) :
    prior s = (h.getMem (BitVec.ofNat 64 (0xfcfff8 + 8*i))).extractLsb' 8 8 := by
  rw [slot hi hx, hm]
  intro eq
  have he := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at he
  omega

theorem preceding (i : Nat) :
    BitVec.ofNat 64 (0xfcfff8 + 8*(i+1)) = 0xfd0000#64 + BitVec.ofNat 64 (8*i) := by
  rw [show 0xfcfff8 + 8*(i+1) = 0xfd0000 + 8*i from by omega, BitVec.ofNat_add]

end ShrincsGolfCandidate.S2769.Machine.Predict

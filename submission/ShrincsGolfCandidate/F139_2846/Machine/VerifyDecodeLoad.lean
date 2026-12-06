import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeRead
import ShrincsGolfCandidate.F139_2846.Machine.VerifyTailValue

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeLoad

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeFrame
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeRead
open ShrincsGolfCandidate.F139_2846.Machine.VerifyInputs (Loaded)

set_option maxRecDepth 8000

private def ptrCode := verify_block_14e4.take 1
private def nextCode := verify_block_14e4.drop 2
shrincs_block prep := symRun {} verify_block_14b0 0x14b0#64 7
shrincs_block ptr := symRun {} ptrCode 0x14e4#64 2
shrincs_block next := symRun {} nextCode 0x14ec#64 3

private theorem codeAtPtr : CodeAt verifyImage 0x14e4#64 ptrCode :=
  verify_codeAt_slice 313 1 (by rw [verifyCode_length]; decide)
private theorem codeAtNext : CodeAt verifyImage 0x14ec#64 nextCode :=
  verify_codeAt_slice 315 2 (by rw [verifyCode_length]; decide)

structure LoadAt (s : MachineState) (i : Nat) : Prop where
  index : s.getReg .x10 = BitVec.ofNat 64 i
  stop : s.getReg .x12 = 43#64
  endByte : s.getReg .x11 = -1#64
  lowMask : s.getReg .x20 = 0xffffffff#64
  buffer : s.getReg .x13 = limbs
  sp : s.getReg .x2 = stack

def wordAddr (i : Nat) : Word := limbs + BitVec.ofNat 64 (4 * i)
def inputAddr (i : Nat) : Word := BitVec.ofNat 64 (2752 + 4 * i)

def assembled (s : MachineState) (p : Word) : BitVec 32 :=
  (appendByte (appendByte (appendByte (appendByte 0#64 (s.getByte (p + 3#64)))
    (s.getByte (p + 2#64))) (s.getByte (p + 1#64))) (s.getByte p)).truncate 32

private theorem prepare (s : MachineState) (i : Nat) (hi : i < 43)
    (hpc : s.pc = 0x14b0#64) (h : LoadAt s i) :
    let t := prep.res.toState s
    Steps verifyImage s 6 6 t ∧ t.pc = 0x14c8#64 ∧ t.getReg .x16 = inputAddr i ∧
      t.getReg .x15 = BitVec.ofNat 64 (4 * i) ∧ t.getReg .x14 = 0#64 ∧
      t.getReg .x17 = 3#64 ∧ LoadAt t i ∧ t.mem = s.mem := by
  let t := prep.res.toState s
  have hp := symRun_sound prep codeAt_verify_block_14b0 s hpc (by simp [prep.res, Result.obligs, Oblig.all])
  have hiShift : t.getReg .x15 = BitVec.ofNat 64 (4 * i) := by
    change s.getReg .x10 <<< 2 = _
    rw [h.index]
    apply BitVec.eq_of_toNat_eq
    rw [bv_shl_ofNat_toNat i 2 (by decide) (by omega), bv_ofNat_toNat_of_lt (by omega)]
    omega
  refine ⟨hp, ?_, ?_, hiShift, rfl, rfl, ⟨h.index,h.stop,h.endByte,h.lowMask,h.buffer,h.sp⟩, rfl⟩
  · change (if (3#64 : Word) == s.getReg .x11 then 0x14e4#64 else 0x14c8#64) = _
    rw [h.endByte]
    rfl
  · change t.getReg .x15 + 2752#64 = _
    rw [hiShift, BitVec.add_comm]
    exact bv_ofNat_add 2752 (4 * i)

private theorem store (s : MachineState) (i : Nat) (hi : i < 43)
    (hpc : s.pc = 0x14e4#64)
    (h : LoadAt s i) (hp : s.getReg .x15 = BitVec.ofNat 64 (4 * i)) :
    ∃ t, Steps verifyImage s 4 4 t ∧
      t.pc = (if i + 1 = 43 then 0x14f4#64 else 0x14b0#64) ∧ LoadAt t (i + 1) ∧
      t.mem = (s.setWord32 (wordAddr i) ((s.getReg .x14).truncate 32)).mem := by
  let u := ptr.res.toState s
  have hsu := symRun_sound ptr codeAtPtr s hpc (by simp [Result.obligs, ptr.res, Oblig.all])
  have huAddr : u.getReg .x15 = wordAddr i := by
    change s.getReg .x13 + s.getReg .x15 = _
    rw [h.buffer, hp]
    rfl
  have ha : (wordAddr i).toNat = limbs.toNat + 4 * i := by
    change (0xfded68#64 + BitVec.ofNat 64 (4 * i)).toNat = 0xfded68 + 4 * i
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hv : accessValid (wordAddr i) 4 = true := by
    apply accessValid_of_nat
    · rw [ha]
      change 0xfded68 + 4 * i + 4 ≤ 16777216
      omega
    · rw [ha]
      change (0xfded68 + 4 * i) % 4 = 0
      omega
  let v := (u.setWord32 (wordAddr i) ((u.getReg .x14).truncate 32)).setPC 0x14ec#64
  have huv : Steps verifyImage u 1 1 v := by
    have hf : fetch verifyImage u = some (.base (.SW .x15 .x14 0#12)) :=
      (CodeAt.fetch_at codeAt_verify_block_14e4 1 _ rfl u rfl).trans rfl
    refine Steps.step hf ?_ (Steps.refl _)
    rw [classify_sound (show classify (.base (.SW .x15 .x14 0#12)) =
      some (.store .w .x15 .x14 0#64) from rfl)]
    simp [Micro.exec, StoreKind.write, StoreKind.width, huAddr, hv, v, show u.pc = 0x14e8#64 by rfl]
  let t := next.res.toState v
  have hvt := symRun_sound next codeAtNext v rfl (by simp [Result.obligs, next.res, Oblig.all])
  have htIndex : t.getReg .x10 = BitVec.ofNat 64 (i + 1) := by
    change s.getReg .x10 + 1#64 = _
    rw [h.index]
    exact bv_ofNat_add i 1
  refine ⟨t, (hsu.trans huv).trans hvt, ?_, ⟨htIndex,h.stop,h.endByte,h.lowMask,h.buffer,h.sp⟩, rfl⟩
  change (if t.getReg .x10 != s.getReg .x12 then 0x14b0#64 else 0x14f4#64) = _
  rw [htIndex, h.stop]
  have he : BitVec.ofNat 64 (i + 1) = 43#64 ↔ i + 1 = 43 := by
    constructor
    · intro he
      have hn := congrArg BitVec.toNat he
      rw [bv_ofNat_toNat_of_lt (by omega)] at hn
      exact hn
    · rintro he
      rw [he]
  simp only [bne, Bool.not_eq_true', Bool.eq_false_iff, beq_iff_eq, he, ite_not]

/-- Load and store one complete 32-bit limb of the tail. -/
theorem one (s : MachineState) (i : Nat) (hi : i < 43)
    (hpc : s.pc = 0x14b0#64) (h : LoadAt s i) :
    ∃ t, Steps verifyImage s 38 38 t ∧
      t.pc = (if i + 1 = 43 then 0x14f4#64 else 0x14b0#64) ∧ LoadAt t (i + 1) ∧
      t.mem = (s.setWord32 (wordAddr i) (assembled s (inputAddr i))).mem := by
  let u := prep.res.toState s
  obtain ⟨hsu, huPc, huInput, huOut, hu0, hu3, hu, huMem⟩ := prepare s i hi hpc h
  have huMemory : u.mem = s.mem := huMem
  have hv (j : Fin 4) : accessValid (inputAddr i + BitVec.ofNat 64 j.val) 1 = true := by
    apply accessValid_of_nat
    · have := j.isLt
      simp only [inputAddr, BitVec.toNat_ofNat, BitVec.toNat_add, MEMORY_BYTES]
      omega
    · exact Nat.mod_one _
  obtain ⟨v, huv, hvPc, hvMem, hvRegs, hvAcc⟩ :=
    readFour u (inputAddr i) huPc huInput hu0 hu3 hu.endByte hu.lowMask hv
  have hvLoad : LoadAt v i := ⟨(hvRegs .x10 (by decide)).trans hu.index, (hvRegs .x12 (by decide)).trans hu.stop,
    (hvRegs .x11 (by decide)).trans hu.endByte, (hvRegs .x20 (by decide)).trans hu.lowMask,
    (hvRegs .x13 (by decide)).trans hu.buffer, (hvRegs .x2 (by decide)).trans hu.sp⟩
  obtain ⟨t, hvt, htPc, htLoad, htMem⟩ :=
    store v i hi hvPc hvLoad ((hvRegs .x15 (by decide)).trans huOut)
  have he : (v.getReg .x14).truncate 32 = assembled s (inputAddr i) := by
    rw [hvAcc]
    simp only [assembled, MachineState.getByte, MachineState.getMem, huMemory]
  exact ⟨t, (hsu.trans huv).trans hvt, htPc, htLoad, by
    simp only [htMem, he, MachineState.setWord32, MachineState.setMem, MachineState.getMem, hvMem, huMemory]⟩

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeLoad

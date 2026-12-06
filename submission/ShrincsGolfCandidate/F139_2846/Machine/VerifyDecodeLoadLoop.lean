import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeLoad

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeLoadLoop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeFrame
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeLoad
open ShrincsGolfCandidate.F139_2846.Machine.VerifyTailMemory
open ShrincsGolfCandidate.F139_2846.Machine.VerifyInputs (Loaded)

set_option maxRecDepth 8000

abbrev loadRanges : List (Nat × Nat) := [(limbs.toNat, limbs.toNat + 176)]

theorem wordAddr_nat (i : Nat) (hi : i < 44) : (wordAddr i).toNat = limbs.toNat + 4 * i := by
  change (0xfded68#64 + BitVec.ofNat 64 (4 * i)).toNat = 0xfded68 + 4 * i
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem wordAddr_aligned (i : Nat) (hi : i < 44) : (wordAddr i).toNat % 4 = 0 := by
  rw [wordAddr_nat i hi]
  change (0xfded68 + 4 * i) % 4 = 0
  omega

theorem update_frame (s t : MachineState) (i : Nat) (hi : i < 44) (w : BitVec 32)
    (hm : t.mem = (s.setWord32 (wordAddr i) w).mem) : MemEqOutside loadRanges s t := by
  intro p hOut
  have hn := wordAddr_nat i hi
  rw [MachineState.getMem, hm]
  change (s.setWord32 (wordAddr i) w).getMem p = _
  unfold MachineState.setWord32
  apply MachineState.getMem_setMem_ne
  intro he
  have h := hOut (limbs.toNat, limbs.toNat + 176) (by simp)
  have heN : p.toNat = (alignToDword (wordAddr i)).toNat := congrArg BitVec.toNat he
  rw [alignToDword_toNat, hn] at heN
  change p.toNat < 0xfded68 ∨ 0xfded68 + 176 ≤ p.toNat at h
  change p.toNat = 0xfded68 + 4 * i - (0xfded68 + 4 * i) % 8 at heN
  omega

private theorem assembled_of_frame {s t : MachineState} (hm : MemEqOutside loadRanges s t)
    (i : Nat) (hi : i < 44) : assembled t (inputAddr i) = assembled s (inputAddr i) := by
  have hb (j : Nat) (hj : j ≤ 3) : t.getByte (inputAddr i + BitVec.ofNat 64 j) =
      s.getByte (inputAddr i + BitVec.ofNat 64 j) := by
    apply hm.getByte (by decide)
    intro r hr
    have hr' : r = (limbs.toNat, limbs.toNat + 176) := List.mem_singleton.mp hr
    subst r
    left
    change (inputAddr i + BitVec.ofNat 64 j).toNat < 0xfded68
    simp only [inputAddr, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  unfold assembled
  rw [hb 3 (by decide), hb 2 (by decide), hb 1 (by decide)]
  simpa only [BitVec.add_zero] using congrArg (fun b =>
    (VerifyDecodeRead.appendByte
      (VerifyDecodeRead.appendByte
        (VerifyDecodeRead.appendByte
          (VerifyDecodeRead.appendByte 0#64 (s.getByte (inputAddr i + 3#64)))
          (s.getByte (inputAddr i + 2#64))) (s.getByte (inputAddr i + 1#64))) b).truncate 32)
    (hb 0 (by decide))

private theorem runWords (i k : Nat) (hEnd : i + k = 43) (s : MachineState)
    (hpc : s.pc = if k = 0 then 0x14f4#64 else 0x14b0#64) (hs : LoadAt s i) :
    ∃ t, Steps verifyImage s (38 * k) (38 * k) t ∧ t.pc = 0x14f4#64 ∧ LoadAt t 43 ∧
      MemEqOutside loadRanges s t ∧
      (∀ j, i ≤ j → j < 43 → t.getWord32 (wordAddr j) = assembled s (inputAddr j)) ∧
      ∀ p : Word, p.toNat % 4 = 0 →
        (∀ j, i ≤ j → j < 43 → p ≠ wordAddr j) → t.getWord32 p = s.getWord32 p := by
  induction k generalizing i s with
  | zero =>
    simp only [Nat.add_zero] at hEnd
    subst i
    exact ⟨s, Steps.refl s, hpc, hs, MemEqOutside.refl _ _, fun _ h h' => (Nat.not_lt_of_ge h h').elim,
      fun _ _ _ => rfl⟩
  | succ k ih =>
    rw [if_neg (Nat.succ_ne_zero _)] at hpc
    have hi : i < 43 := by omega
    obtain ⟨u, hsu, huPc, huLoad, huMem⟩ := one s i hi hpc hs
    have du : i + 1 + k = 43 := by omega
    have huPc' : u.pc = if k = 0 then 0x14f4#64 else 0x14b0#64 := by
      have he : i + 1 = 43 ↔ k = 0 := by omega
      simp only [huPc, he]
    obtain ⟨t, hut, htPc, htLoad, htFrame, htVal, htWord⟩ := ih (i + 1) du u huPc' huLoad
    have huFrame := update_frame s u i (by omega) _ huMem
    refine ⟨t, (hsu.trans hut).of_eq (by omega) (by omega), htPc, htLoad,
      huFrame.trans htFrame, ?_, ?_⟩
    · intro j hj hj'
      by_cases he : j = i
      · subst j
        rw [htWord _ (wordAddr_aligned _ (by omega))]
        · exact word32_same s u _ _ huMem
        · intro j hj hj' hEq
          have h := congrArg BitVec.toNat hEq
          rw [wordAddr_nat _ (by omega), wordAddr_nat _ (by omega)] at h
          omega
      · rw [htVal j (by omega) hj', assembled_of_frame huFrame j (by omega)]
    · intro p hA hp
      rw [htWord p hA (fun j hj hj' => hp j (by omega) hj')]
      exact word32_other s u _ _ huMem p hA (wordAddr_aligned _ (by omega)) (hp i (by omega) hi)

/-- Load all full 32-bit wire words. The two high bytes are loaded by
    the following block before the first radix division. -/
theorem fullWords (s : MachineState) (hpc : s.pc = 0x14b0#64) (hs : LoadAt s 0) :
    ∃ t, Steps verifyImage s 1634 1634 t ∧ t.pc = 0x14f4#64 ∧ LoadAt t 43 ∧
      MemEqOutside loadRanges s t ∧
      (∀ j < 43, t.getWord32 (wordAddr j) = assembled s (inputAddr j)) ∧
      ∀ p : Word, p.toNat % 4 = 0 →
        (∀ j < 43, p ≠ wordAddr j) → t.getWord32 p = s.getWord32 p := by
  obtain ⟨t, hst, htPc, htLoad, htFrame, htVal, htWord⟩ :=
    runWords 0 43 (by decide) s hpc hs
  exact ⟨t, hst, htPc, htLoad, htFrame, fun j hj => htVal j (Nat.zero_le _) hj,
    fun p ha hp => htWord p ha (fun j _ hj => hp j hj)⟩

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeLoadLoop

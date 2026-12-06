import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSimplexStep

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSimplex

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeFrame
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSimplexSchedule
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSimplexStep (counter CountersAt ranges counter_frame)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSearchFrame (At)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeCodec (remainder)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyInputs (Loaded)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyTailMemory (word32_same word32_other)

set_option maxRecDepth 8000

private abbrev word := BitVec.ofNat 64

private theorem bars (s : MachineState) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES)
    (rank : Fin Simplex.simplexCard) (k : Fin 4)
    (hs : At s k (limit rank k) (residual rank k)) (hl : Loaded s msg pk raw)
    (hc : CountersAt s raw rank (k.val + 1)) :
    ∃ steps cycles t, steps ≤ cycles ∧ cycles ≤ 478 * (k.val + 1) ∧ Steps verifyImage s steps cycles t ∧
      t.pc = 0x184c#64 ∧ t.getReg .x15 = word (bar rank 0) ∧ CountersAt t raw rank 0 ∧
      MemEqOutside ranges s t ∧ RegsPreserved VerifyDecodeSimplexStep.clobbers s t := by
  obtain ⟨a, b, u, hab, hb, hsu, huPc, hu15, huNext, huCounters, huMem, huReg⟩ :=
    VerifyDecodeSimplexStep.one s raw rank k hs hl.data hc
  by_cases hk : k.val = 0
  · have he : k = 0 := Fin.ext hk
    subst k
    exact ⟨a, b, u, hab, hb, hsu, huPc, hu15, huCounters, huMem, huReg⟩
  · have hpos : 0 < k.val := by omega
    let j : Fin 4 := ⟨k.val - 1, by omega⟩
    have hj : j.val + 1 = k.val := by change k.val - 1 + 1 = k.val; omega
    have huLoaded := hl.of_frame huMem (by decide) (by decide) (by decide)
    obtain ⟨c, d, t, hcd, hd, hut, htPc, ht15, htCounters, htMem, htReg⟩ :=
      bars u msg pk raw rank j (huNext hpos) huLoaded (hj.symm ▸ huCounters)
    exact ⟨a + c, b + d, t, by omega, by omega, hsu.trans hut, htPc, ht15, htCounters,
      huMem.trans htMem, huReg.trans htReg (fun _ h => h) (fun _ h => h)⟩
termination_by k.val
decreasing_by change k.val - 1 < k.val; omega

abbrev clobbers : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
  .x20, .x21, .x28, .x29, .x30, .x31]

/-- Recover the four counters from the normalized rank and the stored
    mixed-radix remainders, then enter chain-node unpacking. -/
theorem run (s : MachineState) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES)
    (rank : Fin Simplex.simplexCard) (hpc : s.pc = 0x16f0#64)
    (hsp : s.getReg .x2 = stack) (h11 : s.getReg .x11 = word rank.val) (hl : Loaded s msg pk raw)
    (hc : VerifyDecodeRemainderLoop.Stored s raw 4) :
    ∃ steps cycles t, steps ≤ cycles ∧ cycles ≤ 1944 ∧ Steps verifyImage s steps cycles t ∧
      VerifyDecodeBarCounter.ChainStart t ∧ MemEqOutside ranges s t ∧ RegsPreserved clobbers s t ∧
      ∀ i, t.getWord32 (WireSlots.counterAddr i) = BitVec.ofNat 32 (counter raw rank i) := by
  obtain ⟨u, hsu, huAt, huMem, huReg⟩ := VerifyDecodeSearchFrame.setup s rank.val hpc h11
  have huCounters : CountersAt u raw rank 4 := by
    intro i
    rw [if_neg (by have := i.isLt; omega)]
    simpa only [MachineState.getWord32, MachineState.getMem, huMem] using hc i i.isLt
  obtain ⟨a, b, v, hab, hb, huv, hvPc, hv15, hvCounters, hvMem, hvReg⟩ :=
    bars u msg pk raw rank 3 huAt (hl.of_mem huMem) huCounters
  have hvSp := (hvReg .x2 (by decide)).trans ((huReg .x2 (by decide)).trans hsp)
  have hv0 : v.getWord32 (WireSlots.counterAddr 0) = BitVec.ofNat 32 (remainder raw 0) := hvCounters 0
  have hrem : remainder raw 0 < 2 ^ 31 := (VerifyDecodeRemainderLoop.remainder_lt raw 0).trans (by decide)
  obtain ⟨t, hvt, htStart, htMem, htReg⟩ :=
    VerifyDecodeBarCounter.low v (bar rank 0) (remainder raw 0) hrem hvPc hvSp hv15 hv0
  have hvalue : bar rank 0 * Simplex.step 0 + remainder raw 0 = counter raw rank 0 := by
    rw [counter, qOf_low]
  rw [hvalue] at htMem
  have hf := counter_frame v t 0 _ htMem
  refine ⟨10 + a + 19, 10 + b + 22, t, by omega, by omega, (hsu.trans huv).trans hvt, htStart, ?_, ?_, ?_⟩
  · intro p hp
    exact (hf p hp).trans ((hvMem p hp).trans (congrFun huMem p))
  · have h1 := huReg.mono (c₂ := clobbers) (by decide)
    have h2 := hvReg.mono (c₂ := clobbers) (by decide)
    have h3 := htReg.mono (c₂ := clobbers) (by decide)
    exact (h1.trans h2 (fun _ h => h) (fun _ h => h)).trans h3 (fun _ h => h) (fun _ h => h)
  · intro i
    by_cases h : i = 0
    · subst i
      exact word32_same v t _ _ htMem
    · have hAnn : WireSlots.counterAddr i ≠ WireSlots.counterAddr 0 := by
        fin_cases i <;> first | decide | exact (h rfl).elim
      have hpos : 0 < i.val := by
        have hn : i.val ≠ 0 := fun h' => h (Fin.ext h')
        omega
      rw [word32_other v t _ _ htMem _ (by fin_cases i <;> decide) (by decide) hAnn,
        hvCounters i, if_pos hpos]

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSimplex

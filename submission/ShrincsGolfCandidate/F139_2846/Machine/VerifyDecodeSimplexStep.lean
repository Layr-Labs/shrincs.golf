import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeBarCounter
import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeRemainderLoop
import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSimplexSchedule

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSimplexStep

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeCodec (remainder)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSimplexSchedule
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeRemainderLoop (remainder_lt)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeBarCounter (slot gapClobbers)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeTables
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSearchFrame (At)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyTailMemory (word32_same word32_other)
open private qOf from ShrincsGolfCandidate.F139_2846.Wire

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

private abbrev word := BitVec.ofNat 64

def counter (raw : Bytes SIG_BYTES) (rank : Fin Simplex.simplexCard) (i : Fin 4) : Nat :=
  qOf (Simplex.unrankSimplex4 rank) i * Simplex.step i + remainder raw i

def CountersAt (s : MachineState) (raw : Bytes SIG_BYTES) (rank : Fin Simplex.simplexCard) (cut : Nat) : Prop :=
  ∀ j : Fin 4, s.getWord32 (WireSlots.counterAddr j) =
    BitVec.ofNat 32 (if cut < j.val then counter raw rank j else remainder raw j)

abbrev ranges : List (Nat × Nat) := [(0x2f70, 0x2f80)]

private theorem step_small (i : Fin 4) : Simplex.step i < 2 ^ 31 := by fin_cases i <;> decide

private theorem counter_aligned (i : Fin 4) : (WireSlots.counterAddr i).toNat % 4 = 0 := by
  fin_cases i <;> decide

private theorem counter_ne (i j : Fin 4) (h : i ≠ j) : WireSlots.counterAddr i ≠ WireSlots.counterAddr j := by
  fin_cases i <;> fin_cases j <;> first | decide | exact (h rfl).elim

theorem counter_frame (s t : MachineState) (i : Fin 4) (q : BitVec 32)
    (hm : t.mem = (s.setWord32 (WireSlots.counterAddr i) q).mem) :
    MemEqOutside ranges s t := by
  intro a ha
  have hh := ha (0x2f70, 0x2f80) (by simp)
  have hpos : 0x2f70 ≤ (alignToDword (WireSlots.counterAddr i)).toNat ∧
      (alignToDword (WireSlots.counterAddr i)).toNat < 0x2f80 := by fin_cases i <;> decide
  have hne : a ≠ alignToDword (WireSlots.counterAddr i) := by
    intro he
    rw [he] at hh
    omega
  simp only [MachineState.getMem, hm, MachineState.setWord32, MachineState.setMem, beq_iff_eq, hne, if_false]

private theorem update (s : MachineState) (raw : Bytes SIG_BYTES) (rank : Fin Simplex.simplexCard) (k : Fin 4)
    (hp : s.pc = (if k.val = 3 then 0x1838#64 else 0x180c#64))
    (h5 : s.getReg .x5 = word (k.val + 1)) (h7 : s.getReg .x7 = word (bar rank k))
    (h15 : s.getReg .x15 = word (limit rank k))
    (h16 : s.getReg .x16 = 0xfdefd8#64) (h17 : s.getReg .x17 = 0x3000#64)
    (hro : RodataAt verifyImage s) (hCounters : CountersAt s raw rank (k.val + 1)) :
    ∃ a b t, a ≤ b ∧ b ≤ 14 ∧ Steps verifyImage s a b t ∧ t.pc = 0x1838#64 ∧
      CountersAt t raw rank k.val ∧ MemEqOutside ranges s t ∧ RegsPreserved gapClobbers s t ∧
      t.getReg .x16 = 0xfdefd8#64 ∧ t.getReg .x17 = 0x3000#64 := by
  by_cases hk : k.val = 3
  · rw [if_pos hk] at hp
    refine ⟨0, 0, s, le_rfl, by decide, Steps.refl s, hp, ?_, MemEqOutside.refl _ s,
      RegsPreserved.refl _ s, h16, h17⟩
    intro j
    rw [hCounters j, if_neg (by have := j.isLt; omega), if_neg (by have := j.isLt; omega)]
  · rw [if_neg hk] at hp
    have hk' : k.val < 3 := by omega
    let j : Fin 3 := ⟨k.val, hk'⟩
    let i := slot j
    have hi : i.val = k.val + 1 := rfl
    have hrem : remainder raw i < 2 ^ 31 :=
      (remainder_lt raw i).trans (step_small i)
    have hAt : s.getWord32 (WireSlots.counterAddr i) = BitVec.ofNat 32 (remainder raw i) := by
      rw [hCounters i, if_neg (by omega)]
    obtain ⟨t, hst, htPc, htMem, htReg, ht16, ht17⟩ := VerifyDecodeBarCounter.gap s j
      (bar rank k) (limit rank k) (remainder raw i) (limits rank k).2.1 (limits rank k).2.2
      hrem hp h5 h7 h15 h16 h17 hro hAt
    have he : (limit rank k - bar rank k - 1) * Simplex.step i + remainder raw i = counter raw rank i := by
      unfold counter
      rw [qOf_gap rank k hk']
    rw [he] at htMem
    refine ⟨11, 14, t, by decide, le_rfl, hst, htPc, ?_, counter_frame s t i _ htMem, htReg, ht16, ht17⟩
    intro z
    by_cases hz : z = i
    · subst z
      rw [if_pos (by omega)]
      exact word32_same s t _ _ htMem
    · rw [word32_other s t _ _ htMem _ (counter_aligned z) (counter_aligned i) (counter_ne z i hz), hCounters z]
      have hDiff : z.val ≠ i.val := fun he => hz (Fin.ext he)
      by_cases h : k.val < z.val
      · rw [if_pos h, if_pos (by omega : k.val + 1 < z.val)]
      · rw [if_neg h, if_neg (by omega : ¬k.val + 1 < z.val)]

abbrev clobbers : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
  .x20, .x21, .x28, .x29, .x30, .x31]

/-- Search one bar, subtract its coefficient, and update the next
    counter slot when one is present. -/
theorem one (s : MachineState) (raw : Bytes SIG_BYTES) (rank : Fin Simplex.simplexCard) (k : Fin 4)
    (hs : At s k (limit rank k) (residual rank k)) (hro : RodataAt verifyImage s)
    (hCounters : CountersAt s raw rank (k.val + 1)) :
    ∃ a b t, a ≤ b ∧ b ≤ 478 ∧ Steps verifyImage s a b t ∧
      t.pc = (if k.val = 0 then 0x184c#64 else 0x1718#64) ∧ t.getReg .x15 = word (bar rank k) ∧
      (∀ hk : 0 < k.val, let j : Fin 4 := ⟨k.val - 1, by omega⟩; At t j (limit rank j) (residual rank j)) ∧
      CountersAt t raw rank k.val ∧ MemEqOutside ranges s t ∧ RegsPreserved clobbers s t := by
  have hr32 : residual rank k < 2 ^ 32 := (residual_bound rank k).trans (by decide)
  have hr64 : residual rank k < 2 ^ 64 := hr32.trans (by decide)
  obtain ⟨u, hsu, huAt, hu6, huMem, huReg⟩ := VerifyDecodeSearchFrame.search s k _ _ hs hr32
  obtain ⟨a, b, v, hab, hb, huv, hvPc, hv7, hvMem, hvReg⟩ :=
    VerifyDecodeSearchLoop.loop u k k.val (limit rank k) (residual rank k) 9 le_rfl
      (by have h := limits rank k; omega) (limits rank k).2.2 hr64
      (by have h := (limits rank k).2.2; omega) huAt
  rw [selected] at hv7
  obtain ⟨c, d, w, hcd, hd, hvw, hwPc, hw28, hwMem, hwReg, hw5, hw10, hw12, hw13, hw14⟩ :=
    VerifyDecodeSearchFinal.run v k _ (by have h := limits rank k; omega) hvPc hv7
      ((hvReg .x5 (by decide)).trans huAt.order) ((hvReg .x10 (by decide)).trans huAt.factors)
      ((hvReg .x12 (by decide)).trans huAt.one) ((hvReg .x13 (by decide)).trans huAt.two)
      ((hvReg .x14 (by decide)).trans huAt.three)
  have hwFrom (r : Reg) (h₁ : r ∉ VerifyDecodeSearchFinal.clobbers)
      (h₂ : r ∉ VerifyDecodeSearchLoop.clobbers) (h₃ : r ∉ [.x6, .x7, .x28, .x29, .x30]) :
      w.getReg r = s.getReg r := (hwReg r h₁).trans ((hvReg r h₂).trans (huReg r h₃))
  have hwAllMem := hwMem.trans (hvMem.trans huMem)
  have hwCounters : CountersAt w raw rank (k.val + 1) := fun j => by
    simpa only [MachineState.getWord32, MachineState.getMem, hwAllMem] using hCounters j
  obtain ⟨e, f, x, hef, hf, hwx, hxPc, hxCounters, hxMem, hxReg, hx16, hx17⟩ :=
    update w raw rank k hwPc hw5 ((hwReg .x7 (by decide)).trans hv7)
      ((hwFrom .x15 (by decide) (by decide) (by decide)).trans hs.upper)
      ((hwFrom .x16 (by decide) (by decide) (by decide)).trans hs.steps)
      ((hwFrom .x17 (by decide) (by decide) (by decide)).trans hs.base)
      (hro.of_getMem_eq (fun a => congrFun hwAllMem a)) hwCounters
  obtain ⟨t, hxt, htPc, ht11, ht15, ht5, ht10, htMem, htRegs⟩ :=
    VerifyDecodeSearchFrame.next x k _ _ _ (subtract rank k) hr64 hxPc
      ((hxReg .x6 (by decide)).trans ((hwReg .x6 (by decide)).trans ((hvReg .x6 (by decide)).trans hu6)))
      ((hxReg .x7 (by decide)).trans ((hwReg .x7 (by decide)).trans hv7))
      ((hxReg .x10 (by decide)).trans hw10)
      ((hxReg .x11 (by decide)).trans ((hwFrom .x11 (by decide) (by decide) (by decide)).trans hs.residual))
      ((hxReg .x28 (by decide)).trans hw28)
  refine ⟨5 + a + c + e + 5, 5 + b + d + f + 5, t, by omega, by omega,
    ((((hsu.trans huv).trans hvw).trans hwx).trans hxt), htPc, ht15, ?_, ?_, ?_, ?_⟩
  · intro hk j
    have hNext := next rank k hk
    have hJ : j.val + 1 = k.val := by change k.val - 1 + 1 = k.val; omega
    refine ⟨htPc.trans (if_neg (by omega)), ?_, ht10 hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hJ, ht5]
    · exact (htRegs .x12 (by decide)).trans ((hxReg .x12 (by decide)).trans hw12)
    · exact (htRegs .x13 (by decide)).trans ((hxReg .x13 (by decide)).trans hw13)
    · exact (htRegs .x14 (by decide)).trans ((hxReg .x14 (by decide)).trans hw14)
    · exact ht11.trans (congrArg word hNext.2.symm)
    · exact ht15.trans (congrArg word hNext.1.symm)
    · exact (htRegs .x16 (by decide)).trans hx16
    · exact (htRegs .x17 (by decide)).trans hx17
  · intro j
    simpa only [MachineState.getWord32, MachineState.getMem, htMem] using hxCounters j
  · intro p hp
    exact (congrFun htMem p).trans ((hxMem p hp).trans (congrFun hwAllMem p))
  · intro r hr
    have hmem {cs : List Reg} (h : ∀ q ∈ cs, q ∈ clobbers) : r ∉ cs :=
      fun hm => hr (h r hm)
    exact (htRegs r (hmem (by decide))).trans
      ((hxReg r (hmem (by decide))).trans (hwFrom r (hmem (by decide)) (hmem (by decide)) (hmem (by decide))))

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSimplexStep

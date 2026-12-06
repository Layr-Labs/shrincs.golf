import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunEntry

namespace ShrincsGolfCandidate.F139_2846.Machine.SignPackRunFrame

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
abbrev limbRange : List (Nat × Nat) := [(0xfff4d0, 0xfff580)]

abbrev Outside (ranges : List (Nat × Nat)) (a : Word) : Prop :=
  ∀ r ∈ ranges, a.toNat < r.1 ∨ r.2 ≤ a.toNat

/-- Equality of every byte outside the stated half-open ranges. -/
def ByteFrame (ranges : List (Nat × Nat)) (s t : MachineState) : Prop :=
  ∀ a : Word, Outside ranges a → t.getByte a = s.getByte a

theorem ByteFrame.trans {ranges : List (Nat × Nat)} {s t u : MachineState}
    (h₁ : ByteFrame ranges s t) (h₂ : ByteFrame ranges t u) : ByteFrame ranges s u :=
  fun a ha => (h₂ a ha).trans (h₁ a ha)

theorem ByteFrame.mono {r₁ r₂ : List (Nat × Nat)} {s t : MachineState}
    (h : ByteFrame r₁ s t) (hsub : ∀ a, Outside r₂ a → Outside r₁ a) :
    ByteFrame r₂ s t := fun a ha => h a (hsub a ha)

theorem ByteFrame.of_frame {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside ranges s t)
    (hal : ∀ r ∈ ranges, r.1 % 8 = 0 ∧ r.2 % 8 = 0) : ByteFrame ranges s t :=
  h.getByte hal

theorem ByteFrame.getMem {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : ByteFrame ranges s t) (a : Word) (hal : a.toNat % 8 = 0)
    (ha : ∀ j < 8, Outside ranges (a + BitVec.ofNat 64 j)) :
    t.getMem a = s.getMem a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let j := i / 8
  let b := i % 8
  have hj : j < 8 := by dsimp [j]; omega
  have hb : b < 8 := by dsimp [b]; omega
  have hadd := aligned_add a (BitVec.ofNat 64 j) hal
  have hj0 : alignToDword (BitVec.ofNat 64 j) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]
    change j - j % 8 = 0
    omega
  have he := h _ (ha j hj)
  unfold MachineState.getByte at he
  rw [hadd.1, hadd.2, hj0, BitVec.add_zero, byteOffset_eq,
    bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hj] at he
  have hh := congrArg (fun w : Byte => w.getLsbD b) he
  rw [extractByte_getLsbD, extractByte_getLsbD] at hh
  simpa only [hb, decide_true, Bool.true_and, show j * 8 + b = i by dsimp [j, b]; omega] using hh

private theorem eq_of_halves {x y : Word}
    (h₁ : extractWord32 x 0 = extractWord32 y 0)
    (h₂ : extractWord32 x 1 = extractWord32 y 1) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < 32
  · have hh := congrArg (fun w : BitVec 32 => w.getLsbD i) h₁
    simpa [extractWord32, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, h] using hh
  · have hh := congrArg (fun w : BitVec 32 => w.getLsbD (i - 32)) h₂
    simpa [extractWord32, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega] using hh

theorem getMem_of_word32 {s t : MachineState} (a : Word) (hal : a.toNat % 8 = 0)
    (h₀ : t.getWord32 a = s.getWord32 a)
    (h₁ : t.getWord32 (a + 4#64) = s.getWord32 (a + 4#64)) :
    t.getMem a = s.getMem a := by
  have ha : alignToDword a = a := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, hal, Nat.sub_zero]
  have hb : byteOffset a = 0 := by rw [byteOffset_eq, hal]
  have hc := aligned_add a 4#64 hal
  rw [show alignToDword 4#64 = 0#64 by decide, BitVec.add_zero] at hc
  apply eq_of_halves
  · simpa only [MachineState.getWord32, ha, hb, Nat.zero_div] using h₀
  · simpa only [MachineState.getWord32, hc.1, hc.2,
      show byteOffset 4#64 / 4 = 1 by decide] using h₁

private theorem checked {b : Bool} {u t : MachineState}
    (h : (if b = true then some u else none) = some t) : b = true ∧ u = t := by
  cases b <;> simp_all

private theorem unaligned_ordinary {s t : MachineState} {i : Instruction}
    (h : ordinaryStep s i = some t) (a : Word) (ha : a.toNat % 8 ≠ 0) :
    t.getMem a = s.getMem a := by
  have hn (p : Word) : a ≠ alignToDword p := by
    intro he
    rw [he, alignToDword_toNat] at ha
    exact ha (by omega)
  have regMem (r : Reg) (v : Word) : (s.setReg r v).getMem a = s.getMem a := by
    cases r <;> rfl
  cases i with
  | word op rd rs1 rs2 => cases h; exact regMem _ _
  | sraiw rd rs shift => cases h; exact regMem _ _
  | base i =>
    cases i <;> simp only [ordinaryStep, memoryArgumentsValid, memAccess, reduceCtorEq,
      Option.some.injEq, ↓reduceIte] at h
    all_goals first | subst t | (obtain ⟨hv, he⟩ := checked h; subst t)
    all_goals simp only [execInstrBr, MachineState.getMem_setPC, regMem]
    all_goals first
      | (simp only [MachineState.getMem, MachineState.setPC, MachineState.setByte,
          MachineState.setHalfword, MachineState.setWord32, MachineState.setMem, beq_iff_eq]
         rw [if_neg (hn _)])
      | (simp only [accessValid, Bool.and_eq_true, decide_eq_true_eq] at hv
         simp only [MachineState.getMem, MachineState.setMem, beq_iff_eq]
         split
         · rename_i he
           exact False.elim (ha (by first | rw [he]; exact hv.2 | rw [← he]; exact hv.2))
         · rfl)
      | (split <;> rfl)

theorem unaligned {s t : MachineState} {k c : Nat} (hs : Steps signImage s k c t)
    (a : Word) (ha : a.toNat % 8 ≠ 0) : t.getMem a = s.getMem a := by
  induction hs with
  | refl => rfl
  | step _ h _ ih => exact ih.trans (unaligned_ordinary h a ha)

theorem ByteFrame.to_frame {ranges : List (Nat × Nat)} {s t : MachineState} {k c : Nat}
    (h : ByteFrame ranges s t) (hs : Steps signImage s k c t)
    (hal : ∀ r ∈ ranges, r.1 % 8 = 0 ∧ r.2 % 8 = 0) : MemEqOutside ranges s t := by
  intro a ha
  by_cases hA : a.toNat % 8 = 0
  · apply h.getMem a hA
    intro j hj r hr
    have hu := hal r hr
    have hdis := ha r hr
    have haa := a.isLt
    have hsum : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsum]
    omega
  · exact unaligned hs a hA

theorem singleFrame {s t : MachineState} {a : Word} {b : Byte}
    (h : t.mem = (s.setByte a b).mem) (n : Nat) (ha : a.toNat = n) :
    ByteFrame [(n, n + 1)] s t := by
  intro x hx
  have hne : x ≠ a := by
    intro he
    have hh := hx (n, n + 1) (by simp)
    rw [he, ha] at hh
    omega
  have he : t.getByte x = (s.setByte a b).getByte x := by
    simp only [MachineState.getByte, MachineState.getMem, h]
  rw [he, getByte_setByte_ne _ _ _ _ hne]

theorem limbWordFrame {s t : MachineState} {k c : Nat} (hs : Steps signImage s k c t)
    (h : ∀ a : Word, a.toNat % 4 = 0 →
      (a.toNat < 0xfff4d0 ∨ 0xfff4d0 + 176 ≤ a.toNat) →
      t.getWord32 a = s.getWord32 a) :
    MemEqOutside limbRange s t := by
  intro a ha
  by_cases hal : a.toNat % 8 = 0
  · have hdis := ha (0xfff4d0, 0xfff580) (by simp [limbRange])
    have hc : (a + 4#64).toNat = a.toNat + 4 := by
      rw [BitVec.toNat_add]
      change (a.toNat + 4) % 2 ^ 64 = _
      have hlt : a.toNat < 2 ^ 64 := a.isLt
      exact Nat.mod_eq_of_lt (by omega)
    exact getMem_of_word32 a hal (h a (by omega) (by omega)) (h _ (by omega) (by omega))
  · exact unaligned hs a hal

/-- The aligned-word frame of the tail multiply suffices for arbitrary byte reads. -/
theorem limbFrame {s t : MachineState}
    (h : ∀ a : Word, a.toNat % 4 = 0 →
      (a.toNat < 0xfff4d0 ∨ 0xfff4d0 + 176 ≤ a.toNat) →
      t.getWord32 a = s.getWord32 a) :
    ByteFrame limbRange s t := by
  intro a ha
  have hdis := ha (0xfff4d0, 0xfff580) (by simp [limbRange])
  have ha' := alignToDword_toNat a
  let b := alignToDword a
  have hb : b.toNat % 8 = 0 := by change (alignToDword a).toNat % 8 = 0; rw [ha']; omega
  have hc : (b + 4#64).toNat = b.toNat + 4 := by
    rw [BitVec.toNat_add]
    change (b.toNat + 4) % 2 ^ 64 = _
    have hlt : b.toNat < 2 ^ 64 := b.isLt
    exact Nat.mod_eq_of_lt (by omega)
  have he : b.toNat = a.toNat - a.toNat % 8 := ha'
  have hm := getMem_of_word32 b hb
    (h b (by omega) (by omega)) (h _ (by omega) (by omega))
  unfold MachineState.getByte
  rw [hm]

end ShrincsGolfCandidate.F139_2846.Machine.SignPackRunFrame

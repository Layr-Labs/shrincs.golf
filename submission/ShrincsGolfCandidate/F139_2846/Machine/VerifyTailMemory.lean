import ShrincsGolfCandidate.F139_2846.Machine.VerifyTailLoop

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyTailMemory

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyTailLoop

private theorem extract_replace (word : Word) (value : BitVec 32) (i j : Nat)
    (hi : i < 2) (hj : j < 2) :
    extractWord32 (replaceWord32 word i value) j = (if i = j then value else extractWord32 word j) := by
  interval_cases i <;> interval_cases j <;> apply BitVec.eq_of_getLsbD_eq <;> intro b hb <;>
    simp [extractWord32, replaceWord32, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, hb]
  · intro _
    interval_cases b <;> rfl
  · intro _
    change (4294967295#32).getLsbD b = true
    interval_cases b <;> decide
  · have hm : (4294967295#64).getLsbD (32 + b) = false := by interval_cases b <;> decide
    simp [show 32 + b < 64 by omega, show b < 64 by omega]
    intro _ h
    change (4294967295#64).getLsbD (32 + b) = true at h
    rw [hm] at h
    cases h

private theorem word32_frame (s t : MachineState) (p : Word) (q : BitVec 32)
    (hm : t.mem = (s.setWord32 p q).mem) (a : Word) :
    t.getWord32 a =
      if alignToDword a = alignToDword p ∧ byteOffset a / 4 = byteOffset p / 4
        then q else s.getWord32 a := by
  unfold MachineState.getWord32
  simp only [MachineState.getMem, hm, MachineState.setWord32, MachineState.setMem, beq_iff_eq]
  by_cases he : alignToDword a = alignToDword p
  · rw [if_pos he]
    simp only [he, true_and]
    rw [extract_replace _ _ _ _ (by have := byteOffset_lt_8 p; omega) (by have := byteOffset_lt_8 a; omega)]
    by_cases h : byteOffset p / 4 = byteOffset a / 4
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
  · simp only [he, false_and, if_false]

theorem word32_same (s t : MachineState) (p : Word) (q : BitVec 32)
    (hm : t.mem = (s.setWord32 p q).mem) : t.getWord32 p = q := by
  rw [word32_frame s t p q hm]
  simp

theorem word32_other (s t : MachineState) (p : Word) (q : BitVec 32)
    (hm : t.mem = (s.setWord32 p q).mem) (a : Word)
    (ha : a.toNat % 4 = 0) (hp : p.toNat % 4 = 0) (hne : a ≠ p) :
    t.getWord32 a = s.getWord32 a := by
  rw [word32_frame s t p q hm, if_neg]
  intro ⟨hb, hslot⟩
  apply hne
  apply BitVec.eq_of_toNat_eq
  have he := congrArg BitVec.toNat hb
  have h₀ := alignToDword_add_byteOffset a
  have h₁ := alignToDword_add_byteOffset p
  rw [byteOffset_eq] at h₀ h₁
  rw [byteOffset_eq, byteOffset_eq] at hslot
  omega

def limbAddr (past i : Nat) : Word := BitVec.ofNat 64 (past - 4 * (i + 1))

def LimbsAt (s : MachineState) (past : Nat) (digits : List (BitVec 32)) : Prop :=
  ∀ i : Fin digits.length, s.getWord32 (limbAddr past i.val) = digits[i.val]

theorem limb_succ (past i : Nat) : limbAddr (past - 4) i = limbAddr past (i + 1) := by
  unfold limbAddr
  congr 1
  omega

theorem limb_nat (past i : Nat) (hp : past ≤ MEMORY_BYTES) :
    (limbAddr past i).toNat = past - 4 * (i + 1) := by
  unfold limbAddr
  have hmem : MEMORY_BYTES < 2 ^ 64 := by decide
  exact bv_ofNat_toNat_of_lt (by omega)

theorem limb_aligned (past i : Nat) (hp : past ≤ MEMORY_BYTES) (ha : past % 4 = 0)
    (hi : 4 * (i + 1) ≤ past) : (limbAddr past i).toNat % 4 = 0 := by
  rw [limb_nat past i hp]
  omega

/-- Process the active limbs of a tail division in descending address order,
    preserving every other aligned word. -/
theorem loop (digits : List (BitVec 32)) (s : MachineState) (past radix carry : Nat)
    (hlen : digits.length ≤ 44) (hr : 0 < radix) (hR : radix < 2 ^ 31) (hcarry : carry < radix)
    (hp : 4 * digits.length ≤ past) (hmem : past ≤ MEMORY_BYTES) (ha : past % 4 = 0)
    (hpc : s.pc = 0x28a4#64) (hAddr : s.getReg .x15 = BitVec.ofNat 64 past)
    (hCnt : s.getReg .x14 = BitVec.ofNat 64 digits.length)
    (hRadix : s.getReg .x12 = BitVec.ofNat 64 radix)
    (hCarry : s.getReg .x13 = BitVec.ofNat 64 carry) (hDigits : LimbsAt s past digits) :
    let ans := TailLimbs.divideLimbs radix carry digits
    ∃ t, Steps verifyImage s (11 * digits.length + 2) (17 * digits.length + 2) t ∧
      t.pc = 0x28d0#64 ∧ t.getReg .x13 = BitVec.ofNat 64 ans.1 ∧ t.getReg .x14 = 0#64 ∧
      LimbsAt t past ans.2 ∧ RegsPreserved loopClobbers s t ∧
      (∀ a : Word, a.toNat % 4 = 0 →
        (a.toNat < past - 4 * digits.length ∨ past ≤ a.toNat) → t.getWord32 a = s.getWord32 a) ∧
      (∀ a : Word, (a.toNat < 8 * ((past - 4 * digits.length) / 8) ∨ past ≤ a.toNat) →
        t.getMem a = s.getMem a) := by
  induction digits generalizing s past carry with
  | nil =>
    obtain ⟨t, hst, htPc, _, htRegs, htMem⟩ := head s hpc
    have hz : s.getReg .x14 = 0#64 := hCnt
    rw [hz, if_pos rfl] at htPc
    refine ⟨t, hst, htPc, (htRegs _ (by decide)).trans hCarry, (htRegs _ (by decide)).trans hz,
      ?_, ?_, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · exact htRegs.mono (by intro r h; simp only [loopClobbers, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)
    · intro a _ _
      simp only [MachineState.getWord32, MachineState.getMem, htMem]
    · intro a _
      simp only [MachineState.getMem, htMem]
  | cons digit rest ih =>
    let p := limbAddr past 0
    have hpN : p.toNat = past - 4 := limb_nat past 0 hmem
    have hpAlign : p.toNat % 4 = 0 := limb_aligned past 0 hmem ha (by simp only [List.length_cons] at hp; omega)
    have hvalid : accessValid p 4 = true := accessValid_of_nat p 4 (by rw [hpN]; simp only [List.length_cons] at hp; omega) hpAlign
    have haddr : s.getReg .x15 = p + 4#64 := by
      rw [hAddr]
      change BitVec.ofNat 64 past = BitVec.ofNat 64 (past - 4) + BitVec.ofNat 64 4
      rw [bv_ofNat_add, Nat.sub_add_cancel (by simp only [List.length_cons] at hp; omega)]
    have hlenLt : (digit :: rest).length < 2 ^ 64 := by omega
    have hn0 : BitVec.ofNat 64 (digit :: rest).length ≠ 0#64 := by
      intro he
      have hh := congrArg BitVec.toNat he
      rw [bv_ofNat_toNat_of_lt hlenLt, show (0#64 : Word).toNat = 0 from rfl, List.length_cons] at hh
      omega
    obtain ⟨u, hsu, huPc, huCarry, huCnt, huAddr, huRegs, huMem⟩ :=
      step s p radix carry _ hpc haddr hr hR hcarry hRadix hCarry hCnt hn0 hvalid
    have hd : s.getWord32 p = digit := hDigits ⟨0, by simp⟩
    rw [hd] at huCarry huMem
    let wide := carry * 2 ^ 32 + digit.toNat
    have hcnt' : u.getReg .x14 = BitVec.ofNat 64 rest.length := by
      rw [huCnt, ← show BitVec.ofNat 64 1 = 1#64 from rfl,
        bv_ofNat_sub (a := (digit :: rest).length) (b := 1) (by simp) hlenLt]
      simp
    have pRest : 4 * rest.length ≤ past - 4 := by simp only [List.length_cons] at hp; omega
    have hrest (i : Fin rest.length) :
        u.getWord32 (limbAddr (past - 4) i.val) = rest[i.val] := by
      have hi := i.isLt
      have he : 4 * (i.val + 1) ≤ past - 4 := by omega
      have htri := limb_nat (past - 4) i.val (by omega : past - 4 ≤ MEMORY_BYTES)
      rw [word32_other s u p _ huMem _ (limb_aligned _ _ (by omega) (by omega) he)
        hpAlign (by intro e; have h := congrArg BitVec.toNat e; rw [htri, hpN] at h; omega)]
      rw [limb_succ]
      exact hDigits ⟨i.val + 1, by simp⟩
    obtain ⟨t, hut, htPc, htCarry, htCount, htDigits, htRegs, htFrame, htMemFrame⟩ :=
      ih u (past - 4) (wide % radix) (by simp only [List.length_cons] at hlen; omega) (Nat.mod_lt _ hr)
        pRest (by omega) (by omega) huPc huAddr hcnt' ((huRegs _ (by decide)).trans hRadix) huCarry hrest
    refine ⟨t, (hsu.trans hut).of_eq (by simp; omega) (by simp; omega), htPc, htCarry, htCount,
      ?_, huRegs.trans htRegs (fun _ h => h) (fun _ h => h), ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change t.getWord32 p = BitVec.ofNat 32 (wide / radix)
        exact (htFrame p hpAlign (.inr hpN.ge)).trans (word32_same s u p _ huMem)
      · change t.getWord32 (limbAddr past (j.val + 1)) =
          (TailLimbs.divideLimbs radix (wide % radix) rest).2[j.val]'j.isLt
        rw [← limb_succ]
        exact htDigits j
    · intro a haa hOutside
      have hp4 : 4 ≤ past := by simp only [List.length_cons] at hp; omega
      have hne : a ≠ p := by
        intro he
        rw [he, hpN, List.length_cons] at hOutside
        omega
      have hNext : a.toNat < past - 4 - 4 * rest.length ∨ past - 4 ≤ a.toNat := by
        simp only [List.length_cons] at hOutside
        omega
      exact (htFrame a haa hNext).trans (word32_other s u p _ huMem a haa hpAlign hne)
    · intro a hOutside
      have hAlign := alignToDword_toNat p
      simp only [List.length_cons] at hp
      have hPast : 4 ≤ past := by omega
      have hne : a ≠ alignToDword p := by
        intro he
        rw [he, hAlign, hpN, List.length_cons] at hOutside
        omega
      have hNext : a.toNat < 8 * ((past - 4 - 4 * rest.length) / 8) ∨ past - 4 ≤ a.toNat := by
        simp only [List.length_cons] at hOutside
        omega
      rw [htMemFrame a hNext]
      change u.mem a = s.mem a
      rw [huMem]
      exact MachineState.getMem_setMem_ne hne

end ShrincsGolfCandidate.F139_2846.Machine.VerifyTailMemory

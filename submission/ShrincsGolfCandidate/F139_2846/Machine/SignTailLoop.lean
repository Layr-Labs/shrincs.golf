import ShrincsGolfCandidate.F139_2846.Machine.SignTailPush
import ShrincsGolfCandidate.F139_2846.Machine.VerifyTailMemory

namespace ShrincsGolfCandidate.F139_2846.Machine.SignTailLoop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignTailLimbs
open ShrincsGolfCandidate.F139_2846.Machine.SignTailPush (loopClobbers)

set_option maxRecDepth 8000

private abbrev address (start i : Nat) : Word := BitVec.ofNat 64 (start + 4 * i)

def LimbsAt (s : MachineState) (start : Nat) (digits : List (BitVec 32)) : Prop :=
  ∀ i : Fin digits.length, s.getWord32 (address start i.val) = digits[i.val]

private theorem address_succ (start i : Nat) : address (start + 4) i = address start (i + 1) := by
  simp only [address, Nat.mul_add]; congr 1; omega

private theorem address_val (start i : Nat) (h : start + 4 * i ≤ MEMORY_BYTES) :
    (address start i).toNat = start + 4 * i :=
  bv_ofNat_toNat_of_lt (h.trans_lt (by decide))

open ShrincsGolfCandidate.F139_2846.Machine.VerifyTailMemory (word32_other word32_same) in
/-- Update the remaining tail limbs in order, preserving all other aligned
    words and the caller's registers. -/
theorem loop (digits : List (BitVec 32)) (s : MachineState) (start radix carry : Nat)
    (hlen : digits.length ≤ 44) (hr : radix ≤ base) (hc : carry < radix)
    (hmem : start + 4 * digits.length ≤ MEMORY_BYTES) (halign : start % 4 = 0)
    (hpc : s.pc = if digits.isEmpty then 0x3754#64 else 0x3734#64)
    (hptr : s.getReg .x10 = address start 0) (hD : s.getReg .x11 = BitVec.ofNat 64 radix)
    (hCount : s.getReg .x12 = BitVec.ofNat 64 digits.length)
    (hCarry : s.getReg .x13 = BitVec.ofNat 64 carry) (hDigits : LimbsAt s start digits) :
    let result := push radix carry digits
    ∃ t, Steps signImage s (8 * digits.length) (11 * digits.length) t ∧ t.pc = 0x3754#64 ∧
      t.getReg .x13 = BitVec.ofNat 64 result.1 ∧ LimbsAt t start result.2 ∧
      RegsPreserved loopClobbers s t ∧ ∀ a : Word, a.toNat % 4 = 0 →
        (a.toNat < start ∨ start + 4 * digits.length ≤ a.toNat) →
          t.getWord32 a = s.getWord32 a := by
  induction digits generalizing s start carry with
  | nil =>
    exact ⟨s, Steps.refl s, hpc, hCarry, fun i => Fin.elim0 i, fun _ _ => rfl, fun _ _ _ => rfl⟩
  | cons x xs ih =>
    let p := address start 0
    simp only [List.length_cons] at hmem hlen
    have hp : p.toNat = start := address_val start 0 (by simp; omega)
    have hvalid : accessValid p 4 = true := accessValid_of_nat p 4 (by rw [hp]; omega) (by rwa [hp])
    let count := BitVec.ofNat 64 (xs.length + 1)
    have hlen64 : xs.length + 1 < 2 ^ 64 := by omega
    obtain ⟨u, hsu, huPc, huPtr, huCount, huCarry, huRegs, huMem⟩ :=
      SignTailPush.step s p radix carry count hpc hptr hvalid hr hc hD hCount hCarry
    have hx : s.getWord32 p = x := hDigits ⟨0, by simp⟩
    rw [hx] at huCarry huMem
    have huCnt : u.getReg .x12 = BitVec.ofNat 64 xs.length := by
      rw [huCount]
      exact bv_ofNat_sub (by omega) hlen64
    have huP : u.getReg .x10 = address (start + 4) 0 := by
      rw [huPtr]
      exact bv_ofNat_add start 4
    have huPc' : u.pc = if xs.isEmpty then 0x3754#64 else 0x3734#64 := by
      have hCountOne : count = 1#64 ↔ xs = [] := by
        constructor
        · intro h
          have hh := congrArg BitVec.toNat h
          change (BitVec.ofNat 64 (xs.length + 1)).toNat = 1 at hh
          rw [bv_ofNat_toNat_of_lt hlen64] at hh
          exact List.length_eq_zero_iff.mp (by omega)
        · intro h
          change BitVec.ofNat 64 (xs.length + 1) = _
          rw [h]
          rfl
      rw [huPc]
      simp only [hCountOne]
      cases xs <;> simp
    have huDigits : LimbsAt u (start + 4) xs := by
      intro i
      have hn := i.isLt
      have ha := address_val (start + 4) i.val (by omega)
      have hd : (address (start + 4) i.val).toNat % 4 = 0 := by rw [ha]; omega
      rw [word32_other s u p _ huMem _ hd (by rwa [hp]) (by
        intro he
        have hh := congrArg BitVec.toNat he
        rw [ha, hp] at hh
        omega), address_succ]
      exact hDigits ⟨i.val + 1, by simp⟩
    let wide := x.toNat * radix + carry
    obtain ⟨t, hut, htPc, htCarry, htDigits, htRegs, htFrame⟩ :=
      ih u (start + 4) (wide / base) (by omega) (nextCarry_lt radix carry x hc)
        (by omega) (by omega) huPc' huP ((huRegs _ (by decide)).trans hD)
        huCnt huCarry huDigits
    refine ⟨t, (hsu.trans hut).of_eq (by simp; omega) (by simp; omega), htPc, htCarry,
      ?_, fun r h => (htRegs r h).trans (huRegs r h), ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change t.getWord32 p = BitVec.ofNat 32 wide
        exact (htFrame _ (by rwa [hp]) (.inl (by rw [hp]; omega))).trans (word32_same s u p _ huMem)
      · change t.getWord32 (address start (j.val + 1)) = (push radix (wide / base) xs).2[j.val]'j.isLt
        rw [← address_succ]
        exact htDigits j
    · intro a ha hOutside
      simp only [List.length_cons] at hOutside
      have hn : a ≠ p := by
        intro he
        rw [he, hp] at hOutside
        omega
      have hOutside' : a.toNat < start + 4 ∨ start + 4 + 4 * xs.length ≤ a.toNat := by omega
      exact (htFrame _ ha hOutside').trans (word32_other s u p _ huMem _ ha (by rwa [hp]) hn)

/-- The fixed-size subroutine realizes one exact mixed-radix insertion,
    including its return to the signature packer. -/
theorem run (s : MachineState) (digits : List (BitVec 32)) (start radix digit : Nat)
    (hpc : s.pc = sign_pc_tail_push) (hp : s.getReg .x10 = address start 0)
    (hlen : digits.length = 44) (hmem : start + 176 ≤ MEMORY_BYTES) (halign : start % 4 = 0)
    (hr : radix < base) (hd : digit < radix) (hfit : value digits * radix + digit < base ^ 44)
    (hR : s.getReg .x11 = BitVec.ofNat 64 radix) (hD : s.getReg .x12 = BitVec.ofNat 64 digit)
    (hDigits : LimbsAt s start digits) :
    ∃ t, Steps signImage s 359 491 t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ t.getReg .x13 = 0#64 ∧
      LimbsAt t start (push radix digit digits).2 ∧
      value (push radix digit digits).2 = value digits * radix + digit ∧
      RegsPreserved (.x11 :: loopClobbers) s t ∧
      ∀ a : Word, a.toNat % 4 = 0 →
        (a.toNat < start ∨ start + 176 ≤ a.toNat) → t.getWord32 a = s.getWord32 a := by
  obtain ⟨u, hsu, huPc, huPtr, huR, huCnt, huCarry, huRegs, huMem⟩ :=
    SignTailPush.enter s _ radix digit hpc hp hr hd hR hD
  have huv : LimbsAt u start digits := by
    intro i
    simpa only [MachineState.getWord32, MachineState.getMem, huMem] using hDigits i
  have hf : digits.isEmpty = false := by cases digits <;> simp_all
  obtain ⟨v, huv', hvPc, hvCarry, hvDigits, hvRegs, hvFrame⟩ :=
    loop digits u start radix digit (by omega) hr.le hd (by omega) halign
      (by rw [hf]; exact huPc) huPtr huR (by rw [hlen]; exact huCnt) huCarry huv
  have hret := Steps.of_ret codeAt_sign_block_3754 0 rfl v hvPc
  have ⟨hz, hval⟩ := push_exact radix digit digits hd (by rwa [hlen])
  refine ⟨_, (hsu.trans (huv'.trans hret)).of_eq (by omega) (by omega), ?_, ?_,
    hvDigits, hval, ?_, ?_⟩
  · change v.getReg .x1 &&& ~~~1#64 = _
    rw [hvRegs .x1 (by decide), huRegs .x1 (by decide)]
  · simpa only [MachineState.getReg_setPC, hz] using hvCarry
  · intro r hr'
    exact (hvRegs r (by
      intro hm; exact hr' (List.mem_cons_of_mem _ hm))).trans (huRegs r (by
        intro hm; exact hr' (reg_mem_of_subset (by decide) hm)))
  · intro a ha hOutside
    exact (hvFrame _ ha (by simpa only [hlen] using hOutside)).trans (by
      simp only [MachineState.getWord32, MachineState.getMem, huMem])

end ShrincsGolfCandidate.F139_2846.Machine.SignTailLoop

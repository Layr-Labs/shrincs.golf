import ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep

namespace ShrincsGolfCandidate.F139_2846.Machine.WireSlots

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Wire
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt)

abbrev base : Word := 0x2000#64
abbrev saltAddr : Word := 0x2cc0#64

def chainAddr (i : Fin N_CHAIN) : Word := base + BitVec.ofNat 64 (24 * i.val)
def merkleAddr (i : Fin N_MERKLE) : Word := 0x2cd8#64 + BitVec.ofNat 64 (16 * i.val)
def quotientAddr (i : Fin 5) : Word := 0x2f20#64 + BitVec.ofNat 64 (16 * i.val)
def counterAddr (i : Fin 4) : Word := 0x2f70#64 + BitVec.ofNat 64 (4 * i.val)

def quotient (p : Parts) (i : Fin 5) : BitVec 128 :=
  BitVec.ofNat 128 (if h : i.val < 4 then (p.authQuot ⟨i.val, h⟩).val else p.topQuot.val)

/-- Word-aligned scratch representation filled by unpacking and read by packing. -/
structure At (s : MachineState) (p : Parts) : Prop where
  chains : ∀ i, SlotAt s (chainAddr i) (p.chains i)
  merkles : ∀ i, s.getMem (merkleAddr i) = (packNodeM (p.merkles i)).1 ∧
    s.getMem (merkleAddr i + 8#64) = (packNodeM (p.merkles i)).2
  salt : s.getMem saltAddr = saltLo p.salt ∧ s.getMem (saltAddr + 8#64) = saltHi p.salt ∧
    s.getMem (saltAddr + 16#64) = BitVec.ofNat 64 (saltTop1 p.salt)
  quotients : ∀ i, s.getMem (quotientAddr i) = (quotient p i).extractLsb' 0 64 ∧
    s.getMem (quotientAddr i + 8#64) = (quotient p i).extractLsb' 64 64
  counters : ∀ i, s.getWord32 (counterAddr i) = BitVec.ofNat 32 (p.ctr i)

theorem At.of_mem {s t : MachineState} {p : Parts} (h : At s p)
    (he : ∀ a : Word, 0x2000 ≤ a.toNat → a.toNat < 0x2f80 → t.getMem a = s.getMem a) :
    At t p := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hi : i.val < 136 := i.isLt
    obtain ⟨h0, h1, h2⟩ := h.chains i
    have hword (off : Word) (hoff : off.toNat ≤ 16) :
        t.getMem (chainAddr i + off) = s.getMem (chainAddr i + off) := by
      have hBits : chainAddr i = BitVec.ofNat 64 (0x2000 + 24 * i.val) := bv_ofNat_add _ _
      have hNat : (chainAddr i + off).toNat = 0x2000 + 24 * i.val + off.toNat := by
        rw [BitVec.toNat_add, hBits, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      apply he <;> rw [hNat] <;> omega
    have hfirst : t.getMem (chainAddr i) = s.getMem (chainAddr i) := by
      simpa only [BitVec.add_zero] using hword 0#64 (by decide : (0#64 : Word).toNat ≤ 16)
    exact ⟨hfirst.trans h0, (hword 8#64 (by decide)).trans h1, (hword 16#64 (by decide)).trans h2⟩
  · intro i
    have hi : i.val < 36 := i.isLt
    obtain ⟨h0, h1⟩ := h.merkles i
    refine ⟨?_, ?_⟩
    · exact (he _ (by simp only [merkleAddr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (by simp only [merkleAddr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).trans h0
    · exact (he _ (by simp only [merkleAddr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (by simp only [merkleAddr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).trans h1
  · exact ⟨(he _ (by decide) (by decide)).trans h.salt.1, (he _ (by decide) (by decide)).trans h.salt.2.1,
      (he _ (by decide) (by decide)).trans h.salt.2.2⟩
  · intro i
    obtain ⟨h0, h1⟩ := h.quotients i
    exact ⟨(he _ (by fin_cases i <;> decide) (by fin_cases i <;> decide)).trans h0,
      (he _ (by fin_cases i <;> decide) (by fin_cases i <;> decide)).trans h1⟩
  · intro i
    have hf : t.getWord32 (counterAddr i) = s.getWord32 (counterAddr i) := by
      unfold MachineState.getWord32
      rw [he _ (by fin_cases i <;> decide) (by fin_cases i <;> decide)]
    exact hf.trans (h.counters i)

theorem At.of_frame {s t : MachineState} {p : Parts} {ranges : List (Nat × Nat)}
    (h : At s p) (frame : MemEqOutside ranges s t)
    (disjoint : ∀ r ∈ ranges, r.2 ≤ 0x2000 ∨ 0x2f80 ≤ r.1) : At t p := by
  apply h.of_mem
  intro a hlo hhi
  apply frame
  intro r hr
  rcases disjoint r hr with h | h <;> omega

end ShrincsGolfCandidate.F139_2846.Machine.WireSlots

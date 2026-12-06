import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeDigit

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeDigitLoop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.OccOwner
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeModel
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeDigit

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

private theorem scan_rank_le (ways : Nat → Nat) (sum fuel digit value : Nat) :
    (RankedWords.scan ways sum fuel digit value).2 ≤ value := by
  induction fuel generalizing digit value with
  | zero => rfl
  | succ fuel ih =>
    rw [RankedWords.scan]
    split
    · exact le_rfl
    · exact (ih (digit + 1) (value - ways (sum - digit))).trans (Nat.sub_le ..)

theorem addr_nat (r k : Nat) (hr : r < 12) (hk : k < 5) :
    (digitAddr r k).toNat = 0xfdeec8 + 36 + 5 * r + k := by
  unfold digitAddr
  rw [show VerifyAccBgsDecodeEntry.digest = BitVec.ofNat 64 0xfdeec8 by rfl, bv_ofNat_add,
    bv_ofNat_toNat_of_lt (by omega)]
  omega

private theorem distinct (r k j : Nat) (hr : r < 12) (hk : k < 5) (hj : j < 5)
    (hne : j ≠ k) : digitAddr r j ≠ digitAddr r k := by
  intro h
  have hn := congrArg BitVec.toNat h
  rw [addr_nat r j hr hj, addr_nat r k hr hk] at hn
  omega

private theorem align_in_range (r k : Nat) (hr : r < 12) (hk : k < 5) :
    0xfdeee8 ≤ (alignToDword (digitAddr r k)).toNat ∧
      (alignToDword (digitAddr r k)).toNat < 0xfdef28 := by
  rw [alignToDword_toNat, addr_nat r k hr hk]
  omega

theorem digits_length (sh : Shape) (k sum value n : Nat) :
    (digits sh k sum value n).length = n := by
  induction n generalizing k sum value with
  | zero => rfl
  | succ n ih =>
    let pick := RankedWords.pick (ways sh (k + 1)) (cap sh k) sum value
    change (digits sh (k + 1) (sum - pick.1) pick.2 n).length + 1 = n + 1
    rw [ih]

/-- Decode the remaining coordinates of one round. The memory postcondition
records every generated digit and preserves the other bytes in the HMsg
record, even when they share an aligned word with a digit. -/
theorem run (s : MachineState) (r k sum value remaining : Nat)
    (hr : r < 12) (hlen : k + remaining = width (shape r))
    (hpc : s.pc = if remaining = 0 then 0x1d1c#64 else 0x1ccc#64)
    (hf : Fields s r k sum value) (hs : sum ≤ weight (shape r))
    (hv : value < ways (shape r) k sum) (hv' : value < 2353)
    (hdata : RodataAt verifyImage s) :
    let ds := digits (shape r) k sum value remaining
    ∃ t n cyc, Steps verifyImage s n cyc t ∧ cyc ≤ 23 * remaining + 10 * sum ∧
      t.pc = 0x1d1c#64 ∧ RegsPreserved digitClobbers s t ∧
      MemEqOutside [(0xfdeee8, 0xfdef28)] s t ∧
      (∀ j < remaining, t.getByte (digitAddr r (k + j)) = BitVec.ofNat 8 (ds.getD j 0)) ∧
      (∀ a, (∀ j < remaining, a ≠ digitAddr r (k + j)) → t.getByte a = s.getByte a) := by
  have hw : width (shape r) ≤ 5 := by generalize shape r = x; fin_cases x <;> decide
  induction remaining generalizing s k sum value with
  | zero =>
    exact ⟨s, 0, 0, Steps.refl s, Nat.zero_le _, hpc, RegsPreserved.refl digitClobbers s,
      MemEqOutside.refl _ s, fun j hj => by omega, fun _ _ => rfl⟩
  | succ left ih =>
    let sh := shape r
    let pick := RankedWords.pick (ways sh (k + 1)) (cap sh k) sum value
    have hk : k < width (shape r) := by omega
    have he : k + 1 = width (shape r) ↔ left = 0 := by omega
    have hok : k < 5 := by omega
    have hpicked := pick_valid sh k sum value hk hs hv
    obtain ⟨u, n, hstep, hn, hpc', hfields, hregs, hmem⟩ :=
      step s r k sum value (by simpa using hpc) hf hr hk hs hv hv' hdata
    change n + 3 = 23 + 10 * pick.1 at hn
    have hpickBound : pick.1 ≤ sum := hpicked.1
    have hnext : u.pc = if left = 0 then 0x1d1c#64 else 0x1ccc#64 := by
      simpa only [he] using hpc'
    have hval : pick.2 < 2353 :=
      (scan_rank_le (ways sh (k + 1)) sum (min (cap sh k) sum) 0 value).trans_lt hv'
    have hframe : MemEqOutside [(0xfdeee8, 0xfdef28)] s u := by
      intro a ha
      rw [hmem, getMem_setByte_ne]
      intro h
      have hh := ha (0xfdeee8, 0xfdef28) (by simp)
      rw [h] at hh
      have hb := align_in_range r k hr hok
      omega
    have hdata' : RodataAt verifyImage u := by
      intro j hj
      rw [← hdata j hj, dataBase_verify]
      apply hframe.getByte (by simp)
      intro rg hrg
      simp only [List.mem_singleton] at hrg
      subst rg
      right
      have hj' : j < 135271 := by simpa only [verifyImage, verifyRodataBytes_length] using hj
      change 0xfdef28 ≤ (BitVec.ofNat 64 (0xfdef90 + j)).toNat
      rw [bv_ofNat_toNat_of_lt (by omega)]
      omega
    obtain ⟨t, m, c, ht, hc, hp, hregs', hframe', hbytes, hremain⟩ :=
      ih u (k + 1) (sum - pick.1) pick.2 (by omega) hnext hfields
        (by omega) hpicked.2.2 hval hdata'
    have hb (a : Word) :
        u.getByte a = (s.setByte (digitAddr r k) (BitVec.ofNat 8 pick.1)).getByte a := by
      simp only [MachineState.getByte, hmem, pick, sh]
    refine ⟨t, n + m, n + 3 + c, hstep.trans ht, by omega, hp,
      fun reg hx => (hregs' reg hx).trans (hregs reg hx), hframe.trans hframe', ?_, ?_⟩
    · intro j hj
      cases j with
      | zero =>
        rw [Nat.add_zero, hremain _ (fun j hj => distinct r _ _ hr (by omega) hok (by omega)),
          hb, getByte_setByte_eq]
        rfl
      | succ j =>
        rw [show k + (j + 1) = k + 1 + j by omega, hbytes j (by omega)]
        rfl
    · intro a ha
      rw [hremain a (fun j hj => by
        rw [show k + 1 + j = k + (j + 1) by omega]
        exact ha (j + 1) (by omega)), hb, getByte_setByte_ne _ _ _ _]
      exact ha 0 (by omega)

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeDigitLoop

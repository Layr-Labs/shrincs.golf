import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankStep

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankRun

set_option maxRecDepth 8000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankWords
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankStep

private theorem next_shift (modulus k : Nat) :
    modulus * 2 ^ (k + 1) / 2 = modulus * 2 ^ k := by
  rw [pow_succ, ← Nat.mul_assoc]
  omega

/-- At each iteration the divisor is the modulus times the current quotient bit. -/
private theorem loop (s : MachineState) (modulus n k : Nat) (hk : k < 17)
    (hn : n < 2 ^ 128) (hm : modulus * 2 ^ k < 2 ^ 128)
    (hpc : s.pc = 0x2490#64) (hc : s.getReg .x12 = BitVec.ofNat 64 (k + 1))
    (hnum : dividend s = BitVec.ofNat 128 n)
    (hdiv : divisor s = BitVec.ofNat 128 (modulus * 2 ^ k)) :
    ∃ c ≤ 16 * (k + 1), ∃ t, Steps verifyImage s c c t ∧ t.pc = 0x24d4#64 ∧
      dividend t = BitVec.ofNat 128 (WotsRank.reduceRank modulus (k + 1) n) ∧
      t.mem = s.mem ∧ RegsPreserved clobbers s t := by
  induction k generalizing s n with
  | zero =>
    obtain ⟨c, hcost, t, hs, hp, hsub, _, _, hmem, hregs⟩ := step s 0 hk hpc hc
    rw [hnum, hdiv, reduceOnce_ofNat n _ hn hm] at hsub
    exact ⟨c, hcost, t, hs, by simpa using hp, hsub, hmem, hregs⟩
  | succ k ih =>
    obtain ⟨c, hcost, t, hs, hp, hsub, hshift, hcounter, hmem, hregs⟩ := step s (k + 1) hk hpc hc
    let m := modulus * 2 ^ (k + 1)
    let r := if m ≤ n then n - m else n
    have hr : r < 2 ^ 128 := lt_of_le_of_lt (by dsimp only [r]; split <;> omega) hn
    have hmk : modulus * 2 ^ k < 2 ^ 128 := by
      rw [← next_shift]
      change m / 2 < 2 ^ 128
      change m < 2 ^ 128 at hm
      omega
    rw [hnum, hdiv, reduceOnce_ofNat n _ hn hm] at hsub
    rw [hdiv, shift_right_ofNat _ hm, next_shift] at hshift
    simp only [Nat.succ_ne_zero, if_false] at hp
    obtain ⟨d, hd, u, htu, hup, hu, hum, hureg⟩ :=
      ih t r (by omega) hr hmk hp hcounter hsub hshift
    refine ⟨c + d, by omega, u, hs.trans htu, hup, hu, hum.trans hmem, ?_⟩
    exact hregs.trans hureg (fun _ h => h) (fun _ h => h)

/-- The subroutine's 17 shifted subtractions compute the remainder of an input
    already admitted by the caller's rank gate. -/
theorem run (s : MachineState) (l : Fin 4) (a : BitVec 256)
    (hpc : s.pc = verify_pc_reduce_rank)
    (hnum : dividend s = BitVec.ofNat 128 (lo128 a))
    (hdiv : pair s .x12 .x13 = BitVec.ofNat 128 (layerCount l))
    (hrank : lo128 a < htKr l * layerCount l) :
    ∃ c ≤ 279, ∃ t, Steps verifyImage s c c t ∧ t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      dividend t = BitVec.ofNat 128 (wotsRank l a).val ∧
      t.mem = s.mem ∧ RegsPreserved clobbers s t := by
  obtain ⟨u, hinit, hup, hun, hud, huc, hum, hur⟩ := init s hpc
  rw [hnum] at hun
  rw [hdiv, shift_left_ofNat] at hud
  have hn : lo128 a < 2 ^ 128 := (a.extractLsb' 0 128).isLt
  obtain ⟨c, hc, v, huv, hvp, hvn, hvm, hvr⟩ :=
    loop u (layerCount l) (lo128 a) 16 (by decide) hn (WotsRank.shifted_divisor_fits l)
      hup huc hun hud
  have hkr : htKr l ≤ 2 ^ 17 := by fin_cases l <;> decide
  have hbound : lo128 a < layerCount l * 2 ^ 17 := by
    exact hrank.trans_le (by rw [Nat.mul_comm (htKr l)]; exact Nat.mul_le_mul_left _ hkr)
  rw [WotsRank.reduceRank_eq_mod _ _ _ hbound] at hvn
  have hret := Steps.of_ret codeAt_verify_block_24d4 0 rfl v hvp
  have hr := hur.trans hvr (fun _ h => h) (fun _ h => h)
  refine ⟨6 + c + 1, by omega, _, (hinit.trans huv).trans hret, ?_, hvn, hvm.trans hum, ?_⟩
  · change v.getReg .x1 &&& ~~~1#64 = _
    rw [hr .x1 (by decide)]
  · exact hr

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankRun

import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankInit

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankCompare

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankWords
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankInit (stack rankLow)

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

shrincs_block subtractBlock := symRun {} verify_block_23cc 0x23cc#64 6
shrincs_block highBlock := symRun {} verify_block_23e0 0x23e0#64 3
shrincs_block lowBlock := symRun {} verify_block_23f0 0x23f0#64 4

abbrev clobbers : List Reg := [.x10, .x11, .x12]

/-- Subtract the midpoint CDF from the base CDF, then select the binary
    search branch using the 128-bit rank. -/
theorem run (s : MachineState) (rank base mid : BitVec 128)
    (hpc : s.pc = 0x23cc#64) (hsp : s.getReg .x2 = stack)
    (hrank : s.getReg .x19 ++ s.getMem rankLow = rank)
    (hbase : pair s .x22 .x23 = base) (hmid : pair s .x10 .x11 = mid) :
    ∃ k ≤ 8, ∃ t, Steps verifyImage s k k t ∧
      t.pc = (if rank.ult (base - mid) then 0x23e8#64 else 0x23fc#64) ∧
      pair t .x10 .x11 = base - mid ∧ t.mem = s.mem ∧ RegsPreserved clobbers s t := by
  let u := subtractBlock.res.toState s
  have hs := symRun_sound subtractBlock codeAt_verify_block_23cc s hpc (by
    simp [subtractBlock.res, Result.obligs, Oblig.all])
  have hu : pair u .x10 .x11 = base - mid := by
    rw [← hbase, ← hmid]
    exact sub_pair (s.getReg .x22) (s.getReg .x23) (s.getReg .x10) (s.getReg .x11)
  have hur : RegsPreserved clobbers s u :=
    SymState.regsPreserved (st := subtractBlock.res.st) rfl s _
  have hRankLo : u.getMem (u.getReg .x2 + 16#64) = s.getMem rankLow := by
    rw [hur .x2 (by decide), hsp]
    rfl
  have hp : u.pc = if u.getReg .x19 = u.getReg .x11 then 0x23f0#64 else 0x23e0#64 := by
    change (if u.getReg .x19 == u.getReg .x11 then 0x23f0#64 else 0x23e0#64) = _
    simp only [beq_iff_eq]
  have hcmp : less (u.getMem (u.getReg .x2 + 16#64)) (u.getReg .x19)
      (u.getReg .x10) (u.getReg .x11) = rank.ult (base - mid) := by
    rw [less_eq, hRankLo, hur .x19 (by decide), hrank]
    exact congrArg (BitVec.ult rank) hu
  by_cases he : u.getReg .x19 = u.getReg .x11
  · have ho : lowBlock.res.obligs u := by
      have h := (hur .x2 (by decide)).trans hsp
      simp [lowBlock.res, Result.obligs, Oblig.all, Oblig.holds, E.eval, Addr.eval, h] <;> decide
    let t := lowBlock.res.toState u
    have hut := symRun_sound lowBlock codeAt_verify_block_23f0 u (hp.trans (if_pos he)) ho
    have hc : (u.getMem (u.getReg .x2 + 16#64)).ult (u.getReg .x10) = rank.ult (base - mid) := by
      simpa only [less, if_pos he] using hcmp
    have ht : t.pc = (if rank.ult (base - mid) then 0x23e8#64 else 0x23fc#64) := by
      change (if (if (u.getMem (u.getReg .x2 + 16#64)).ult (u.getReg .x10) then 1#64 else 0#64) !=
        0#64 then 0x23e8#64 else 0x23fc#64) = _
      rw [hc]
      split <;> rfl
    exact ⟨8, le_rfl, t, hs.trans hut, ht, hu, rfl,
      hur.trans (SymState.regsPreserved (st := lowBlock.res.st) rfl u _) (fun _ x => x) (fun _ x => x)⟩
  · let t := highBlock.res.toState u
    have hut := symRun_sound highBlock codeAt_verify_block_23e0 u (hp.trans (if_neg he)) (by
      simp [highBlock.res, Result.obligs, Oblig.all])
    have hc : (u.getReg .x19).ult (u.getReg .x11) = rank.ult (base - mid) := by
      simpa only [less, if_neg he] using hcmp
    have ht : t.pc = (if rank.ult (base - mid) then 0x23e8#64 else 0x23fc#64) := by
      change (if (if (u.getReg .x19).ult (u.getReg .x11) then 1#64 else 0#64) ==
        0#64 then 0x23fc#64 else 0x23e8#64) = _
      rw [hc]
      split <;> rfl
    exact ⟨7, by decide, t, hs.trans hut, ht, hu, rfl,
      hur.trans (SymState.regsPreserved (st := highBlock.res.st) rfl u _) (fun _ x => x) (fun _ x => x)⟩

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankCompare

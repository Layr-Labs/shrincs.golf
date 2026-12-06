import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeFrame
import ShrincsGolfCandidate.F139_2846.Machine.VerifyTailRadix
import ShrincsGolfCandidate.F139_2846.Machine.VerifyTailMemory

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeRankGate

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.TailLimbs
open ShrincsGolfCandidate.F139_2846.Machine.VerifyTailMemory
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeFrame

set_option maxRecDepth 8000

private def frameState : SymState := { SymState.init with regs := RegFile.init.set .x2 (.c stack) }
abbrev clobbers : List Reg := [.x2, .x10, .x11, .x12]

shrincs_block countGate := symRunAux {} verify_block_16d0 0x16d0#64 5 frameState
shrincs_block rankGate := symRunAux {} verify_block_16e0 0x16e0#64 5 frameState

private theorem frame_eq (s : MachineState) (pc : Word) (hpc : s.pc = pc) (hsp : s.getReg .x2 = stack) :
    frameState.toState s pc = s := by
  refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact hsp.symm

private theorem count_check (s : MachineState) (n : Nat) (hn : n ≤ 44)
    (hpc : s.pc = 0x16d0#64) (hsp : s.getReg .x2 = stack)
    (hcount : s.getWord32 count = BitVec.ofNat 32 n) :
    ∃ t, Steps verifyImage s 4 4 t ∧ t.pc = (if n = 1 then 0x16e0#64 else 0x1a24#64) ∧
      t.getReg .x2 = stack ∧ t.getReg .x10 = 0#64 ∧ t.mem = s.mem ∧ RegsPreserved clobbers s t := by
  let t := countGate.res.toState s
  have ho : ∀ o ∈ countGate.res.st.obl, o.holds s := by simp [countGate.res]
  have hs := (symRunAux_sound {} verifyImage s verify_block_16d0 0x16d0#64 5 frameState countGate.res
    countGate codeAt_verify_block_16d0 ho).1
  rw [frame_eq s _ hpc hsp] at hs
  refine ⟨t, hs, ?_, rfl, rfl, rfl, SymState.regsPreserved (st := countGate.res.st) rfl s _⟩
  change (if (s.getWord32 count).signExtend 64 != 1#64 then 0x1a24#64 else 0x16e0#64) = _
  rw [hcount]
  interval_cases n <;> rfl

private theorem rank_check (s : MachineState) (rank : BitVec 32)
    (hpc : s.pc = 0x16e0#64) (hsp : s.getReg .x2 = stack) (ha0 : s.getReg .x10 = 0#64)
    (hrank : s.getWord32 limbs = rank) :
    ∃ t, Steps verifyImage s 4 4 t ∧
      t.pc = (if rank.toNat < Simplex.simplexCard then 0x16f0#64 else 0x1a24#64) ∧
      t.getReg .x2 = stack ∧ t.getReg .x10 = 0#64 ∧ t.mem = s.mem ∧
      RegsPreserved clobbers s t ∧
      (rank.toNat < Simplex.simplexCard → t.getReg .x11 = BitVec.ofNat 64 rank.toNat) := by
  let t := rankGate.res.toState s
  have ho : ∀ o ∈ rankGate.res.st.obl, o.holds s := by simp [rankGate.res]
  have hs := (symRunAux_sound {} verifyImage s verify_block_16e0 0x16e0#64 5 frameState rankGate.res
    rankGate codeAt_verify_block_16e0 ho).1
  rw [frame_eq s _ hpc hsp] at hs
  have he : t.getReg .x11 = rank.signExtend 64 := hrank ▸ rfl
  have hb (h : rank.toNat < 2 ^ 31) : rank.msb = false := by
    rw [BitVec.msb_eq_decide]
    exact decide_eq_false (by omega)
  have hc : (213338250#64 : Word).ult (rank.signExtend 64) ↔ ¬ rank.toNat < Simplex.simplexCard := by
    rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_signExtend]
    by_cases h : rank.toNat < 2 ^ 31
    · rw [if_neg]
      · change 213338250 < rank.toNat ↔ ¬ rank.toNat < 213338251
        omega
      · simp [hb h]
    · have hmsb : rank.msb = true := by
        rw [BitVec.msb_eq_decide]
        exact decide_eq_true (by omega)
      rw [if_pos (show rank.msb from hmsb)]
      change 213338250 < (rank.setWidth 64).toNat + (2 ^ 64 - 2 ^ 32) ↔ ¬ rank.toNat < 213338251
      have := rank.isLt
      omega
  refine ⟨t, hs, ?_, rfl, ha0, rfl, SymState.regsPreserved (st := rankGate.res.st) rfl s _, ?_⟩
  · change (if (213338250#64 : Word).ult (t.getReg .x11) then 0x1a24#64 else 0x16f0#64) = _
    rw [he]
    simp only [hc, ite_not]
  · intro h
    rw [he, BitVec.signExtend_eq_setWidth_of_msb_false (hb (by change rank.toNat < 213338251 at h; omega))]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

/-- Check the final quotient with the decoder's count and signed word
    loads. A multi-limb normal form exceeds the simplex rank range. -/
theorem run (s : MachineState) (ds : List (BitVec 32))
    (hpc : s.pc = 0x16d0#64) (hsp : s.getReg .x2 = stack) (hmax : ds.length ≤ 44)
    (hne : ds ≠ []) (hnorm : VerifyTailValue.Normalized ds)
    (hc : s.getWord32 count = BitVec.ofNat 32 ds.length)
    (hd : LimbsAt s (limbs.toNat + 4 * ds.length) ds) :
    ∃ k t, k ≤ 8 ∧ Steps verifyImage s k k t ∧
      t.pc = (if limbValue ds < Simplex.simplexCard then 0x16f0#64 else 0x1a24#64) ∧
      t.getReg .x2 = stack ∧ t.getReg .x10 = 0#64 ∧ t.mem = s.mem ∧
      RegsPreserved clobbers s t ∧
      (limbValue ds < Simplex.simplexCard → t.getReg .x11 = BitVec.ofNat 64 (limbValue ds)) := by
  obtain ⟨u, hsu, huPc, huSp, hu0, huMem, huReg⟩ := count_check s ds.length hmax hpc hsp hc
  by_cases h : ds.length = 1
  · rw [if_pos h] at huPc
    obtain ⟨rank, rfl⟩ := List.length_eq_one_iff.mp h
    have hrank : s.getWord32 limbs = rank := hd ⟨0, by simp⟩
    have huRank : u.getWord32 limbs = rank := by
      simpa only [MachineState.getWord32, MachineState.getMem, huMem] using hrank
    obtain ⟨t, hut, htPc, htSp, ht0, htMem, htReg, htRank⟩ := rank_check u rank huPc huSp hu0 huRank
    simpa [limbValue] using
      (show ∃ k t, k ≤ 8 ∧ Steps verifyImage s k k t ∧
        t.pc = (if rank.toNat < Simplex.simplexCard then 0x16f0#64 else 0x1a24#64) ∧
        t.getReg .x2 = stack ∧ t.getReg .x10 = 0#64 ∧ t.mem = s.mem ∧
        RegsPreserved clobbers s t ∧
        (rank.toNat < Simplex.simplexCard → t.getReg .x11 = BitVec.ofNat 64 rank.toNat) from
        ⟨8, t, le_rfl, hsu.trans hut, htPc, htSp, ht0, htMem.trans huMem,
          huReg.trans htReg (fun _ h => h) (fun _ h => h), htRank⟩)
  · have hbig : ¬ limbValue ds < Simplex.simplexCard := by
      intro hlt
      have hlen := VerifyTailValue.length_le_of_lt ds 1 (by decide) hnorm
        (hlt.trans_le (by decide : Simplex.simplexCard ≤ (2 ^ 32) ^ 1))
      have hp := List.length_pos_iff.mpr hne
      omega
    rw [if_neg h] at huPc
    exact ⟨4, u, by decide, hsu, if_neg hbig ▸ huPc, huSp, hu0, huMem, huReg, fun hv => (hbig hv).elim⟩

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeRankGate

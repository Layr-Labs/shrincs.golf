-- Chain the signer boot initializer and NTT generator and reenter the unchanged program.
import ShrincsGolfCandidate.Match.Machine.DpInstall

/-! # Chain the two signer initializers and reenter the unchanged program -/

namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

def entry := 0x77d0606f#32
def rear := 0x8b1f906f#32

/-- Replace the entry word and preserve the PC of the NTT code. -/
def program (im : Image) (_pre : List Byte) : Image :=
  ⟨entry :: (im.code.drop 1 ++ driver rear ++ synthCode), disk⟩

variable {im : Image} {pre : List Byte}

theorem code_at {p : Word} {ws : List (BitVec 32)}
    (hc : CodeAt im p ws) (lo : 0x1004 ≤ p.toNat) : CodeAt (program im pre) p ws := by
  have h := packed_code (entry := entry) (back := rear) (suffix := pre) hc lo
  obtain ⟨l, a, e, f⟩ := h
  refine ⟨l, a, e, ?_⟩
  change ws <+: ((entry :: (im.code.drop 1 ++ driver rear)) ++ synthCode).drop _
  rw [List.drop_append]
  exact f.trans (List.prefix_append _ _)

theorem program_length (len : im.code.length = 6801) :
    (program im pre).code.length = 7221 := by
  simp only [program, List.length_cons, List.length_append, List.length_drop,
    len, driver_length, synth_length]

theorem program_at (len : im.code.length = 6801) :
    CodeAt (program im pre) 0x1000 [entry] ∧
    CodeAt (program im pre) 0x7a44 (driver rear) ∧ Schedule (program im pre) := by
  have body : (entry :: im.code.drop 1).length = 6801 := by
    rw [List.length_cons, List.length_drop, len]
  refine ⟨?_, ?_, schedule ?_⟩
  · apply CodeAt.of_append (pre := []) (post := im.code.drop 1 ++ driver rear ++ synthCode)
    · rfl
    · rfl
    · decide
  · apply CodeAt.of_append (pre := entry :: im.code.drop 1) (post := synthCode)
    · simp only [program, List.cons_append, List.append_assoc]
    · rw [body]; rfl
    · rw [body, driver_length]; decide
  · apply CodeAt.of_append (pre := (entry :: im.code.drop 1) ++ driver rear) (post := [])
    · simp only [program, List.append_nil, List.cons_append]
    · rw [List.length_append, body, driver_length]; rfl
    · rw [List.length_append, body, driver_length, synth_length]; decide

private theorem jump {s : MachineState} {p : Word} {d : BitVec 21}
    (hf : fetch im s = some (.base (.JAL .x0 d)))
    (hp : s.pc + signExtend21 d = p) :
    Steps im s 1 1 (s.setPC p) := by
  have hs : ordinaryStep s (.base (.JAL .x0 d)) = some (s.setPC p) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, hp]
  exact Steps.step hf hs (Steps.refl _)

abbrev setupSteps := NttBoot.bootSteps + synthSteps
abbrev setupCycles := NttBoot.bootCycles + synthCycles

theorem startup {s : MachineState} (len : im.code.length = 6801)
    (hpre : pre = Lz0.evalOps [] Lz0Data.preOps)
    (hp : s.pc = 0x1000) (hr : s.getReg .x2 = W 0xfff6a0)
    (empty : Blank s) (ld : DataAt disk 0xfff6a0 s) :
    ∃ t steps cost, Steps (program im pre) s steps cost t ∧
      steps ≤ setupSteps ∧ cost ≤ setupCycles ∧
      t.pc = 0x13dc ∧ t.getReg .x2 = W 0xfe05f0 ∧
      DataAt (Ntt.data ++ List.replicate 8 0 ++ (pre ++ folds ++ tables ++ fixedTail)) 0xfe05f0 t ∧
      MemEqOutside [(0xfe05f0, 0x1000000)] s t := by
  obtain ⟨hf, hc, h⟩ := program_at (pre := pre) len
  let u := s.setPC 0x7f7c
  have dec : decodeInstruction entry = some (.base (.JAL .x0 28540#21)) := rfl
  have su : Steps (program im pre) s 1 1 u :=
    jump ((CodeAt.fetch_at hf 0 entry rfl s hp).trans dec) (by rw [hp]; rfl)
  obtain ⟨v, uv, vp, vr, vz, vd, vm⟩ := restore (s := u) h rfl hr empty ld hpre
  have np : pre.length = 4896 := by rw [hpre, Lz0Data.pre_meta.2.2.2.1]
  obtain ⟨x, i, c, vx, hi, hc', xp, xr, xd, xm⟩ :=
    install (s := v) (a := 0xfe05f0) (suffix := pre ++ folds ++ tables ++ fixedTail) hc sg_jumps.rear vp vr (by decide)
      (by rw [List.length_append, List.length_append, List.length_append, np, folds_len, table_bytes, tail_len]; decide) vz vd
  refine ⟨x, _, _, (su.trans uv).trans vx, ?_, ?_, xp, xr, xd, ?_⟩
  · unfold setupSteps synthSteps bootSteps; omega
  · unfold setupCycles synthCycles bootCycles; omega
  · intro q hq
    exact (xm q (by simp at hq ⊢; omega)).trans (vm q hq)

end ShrincsGolfCandidate.S2769.Machine.DpBoot

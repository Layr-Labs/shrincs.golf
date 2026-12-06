import ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeFrame

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeStep

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeFrame (acc)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsWords

open private sub_limb from ShrincsGolfCandidate.F139_2846.Machine.SignWotsRankRun

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

abbrev termBits (s : MachineState) : BitVec 128 := s.getReg .x29 ++ s.getReg .x30

shrincs_block negBlock := symRun {} sign_block_3690 0x3690#64 4
shrincs_block addBlock := symRun {} sign_block_36a0 0x36a0#64 5
shrincs_block testBlock := symRun {} sign_block_36b4 0x36b4#64 1
shrincs_block nextBlock := symRun {} sign_block_36b8 0x36b8#64 4

theorem negate (s : MachineState) (hpc : s.pc = 0x3690#64) :
    ∃ t, Steps signImage s 4 4 t ∧ t.pc = 0x36a0#64 ∧ termBits t = -termBits s ∧
      RegsPreserved [.x29, .x30, .x31] s t ∧ t.mem = s.mem := by
  let t := negBlock.res.toState s
  refine ⟨t, symRun_sound negBlock codeAt_sign_block_3690 s hpc (by simp [Result.obligs, negBlock.res, Oblig.all]),
    rfl, ?_, SymState.regsPreserved (st := negBlock.res.st) rfl s _, rfl⟩
  let a := s.getReg .x29
  let b := s.getReg .x30
  have h : ((0#64 - a - (if (0#64 : Word).ult b then 1#64 else 0#64)) ++ (0#64 - b)) = -(a ++ b) := by
    have hh := sub_limb 0#64 0#64 a b
    change _ = 0#128 - (a ++ b) at hh
    simpa [BitVec.zero_sub] using hh
  change (((0#64 - (if (0#64 : Word).ult b then 1#64 else 0#64)) - a) ++ (0#64 - b)) = -(a ++ b)
  rw [← h]
  congr 1
  simp only [BitVec.sub_sub]
  rw [BitVec.add_comm]

/-- Add one signed inclusion-exclusion term to the accumulator. -/
theorem add (s : MachineState) (hpc : s.pc = 0x36a0#64) :
    ∃ t, Steps signImage s 5 5 t ∧
      t.pc = (if s.getReg .x16 = s.getReg .x15 then 0x36c8#64 else 0x36b4#64) ∧
      acc t = acc s + termBits s ∧ RegsPreserved [.x13, .x14, .x30] s t ∧ t.mem = s.mem := by
  let t := addBlock.res.toState s
  refine ⟨t, symRun_sound addBlock codeAt_sign_block_36a0 s hpc (by simp [Result.obligs, addBlock.res, Oblig.all]),
    ?_, ?_, SymState.regsPreserved (st := addBlock.res.st) rfl s _, rfl⟩
  · change (if CmpOp.eval .eq (s.getReg .x16) (s.getReg .x15) then _ else _) = _
    simp [CmpOp.eval, E.eval]
  · let a := s.getReg .x14
    let b := s.getReg .x13
    let c := s.getReg .x29
    let d := s.getReg .x30
    change ((c + a + (if (d + b).ult d then 1#64 else 0#64)) ++ (d + b)) = (a ++ b) + (c ++ d)
    rw [BitVec.add_comm c a, BitVec.add_comm d b]
    exact add_limbs a b c d

/-- If another term can contribute, advance to its binomial table entry
    with the remaining sum reduced by one width. -/
theorem advance (s : MachineState) (w b j : Nat) (ptr : Word) (hb : b ≤ 506) (hw : w ≤ 70)
    (hpc : s.pc = 0x36b4#64) (hW : s.getReg .x10 = BitVec.ofNat 64 w) (hB : s.getReg .x12 = BitVec.ofNat 64 b)
    (hJ : s.getReg .x15 = BitVec.ofNat 64 j) (hPtr : s.getReg .x6 = ptr) :
    ∃ n t, n ≤ 5 ∧ Steps signImage s n n t ∧
      t.pc = (if b < w then 0x36c8#64 else 0x35f4#64) ∧ RegsPreserved [.x6, .x12, .x15] s t ∧ t.mem = s.mem ∧
      (w ≤ b → t.getReg .x12 = BitVec.ofNat 64 (b - w) ∧ t.getReg .x15 = BitVec.ofNat 64 (j + 1) ∧
        t.getReg .x6 = ptr + 4#64) := by
  let u := testBlock.res.toState s
  have hsu := symRun_sound testBlock codeAt_sign_block_36b4 s hpc (by simp [Result.obligs, testBlock.res, Oblig.all])
  have huPc : u.pc = (if b < w then 0x36c8#64 else 0x36b8#64) := by
    change (if CmpOp.eval .ltu (s.getReg .x12) (s.getReg .x10) then _ else _) = _
    rw [hB, hW]
    have hlt : (BitVec.ofNat 64 b).ult (BitVec.ofNat 64 w) = true ↔ b < w := by
      simp only [BitVec.ult, decide_eq_true_eq, bv_ofNat_toNat_of_lt (by omega : b < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : w < 2 ^ 64)]
    simp only [CmpOp.eval, E.eval, hlt]
  have huReg : RegsPreserved [] s u := SymState.regsPreserved (st := testBlock.res.st) rfl s _
  by_cases h : b < w
  · rw [if_pos h] at huPc ⊢
    exact ⟨1, u, by decide, hsu, huPc, huReg.mono (by simp), rfl, fun hw => False.elim (by omega)⟩
  · rw [if_neg h] at huPc ⊢
    let t := nextBlock.res.toState u
    have hut := symRun_sound nextBlock codeAt_sign_block_36b8 u huPc
      (by simp [Result.obligs, nextBlock.res, Oblig.all])
    have htReg : RegsPreserved [.x6, .x12, .x15] u t :=
      SymState.regsPreserved (st := nextBlock.res.st) rfl u _
    refine ⟨5, t, le_rfl, hsu.trans hut, rfl, huReg.trans htReg (by simp) (fun _ x => x), rfl, fun hw => ⟨?_, ?_, ?_⟩⟩
    · change BinOp.eval (.w .sub) (u.getReg .x12) (u.getReg .x10) = _
      rw [huReg _ (by decide), huReg _ (by decide), hB, hW]
      exact SignWotsUnrankLoop.subw_ofNat b w hw hb
    · change u.getReg .x15 + 1#64 = _
      rw [huReg _ (by decide), hJ]
      exact bv_ofNat_add _ _
    · change u.getReg .x6 + 4#64 = _
      rw [huReg _ (by decide), hPtr]

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeStep

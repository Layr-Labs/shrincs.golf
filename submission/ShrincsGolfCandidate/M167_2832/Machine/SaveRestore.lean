import ShrincsGolfCandidate.M167_2832.Machine.Base

/-!
# `M167_2832` Outlined Save/Restore Calls (`SaveRestore.lean`)

Prologue/epilogue register spills are outlined into two shared straight-line routines
(`sd`/`ld` runs ending in `jr t0`), entered with `jal t0, routine + 4·e`.
`outlined_call` turns such a call into one `Steps` fact over the symbolic run of the routine
suffix, so function proofs reuse their existing `symRun_reloc`-style reasoning.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SaveRestore

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout

set_option maxRecDepth 8000

/-- Spill order of the shared routines: `ra, s0, s1, …, s11` at `sp + 8k`. -/
def stdRegs : List Reg := [.x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

theorem addL_iff (x a b : Word) : x + a = x + b ↔ a = b := by
  constructor <;> intro h <;> bv_omega

theorem decode_jr_t0 : decodeInstruction 0x00028067#32 = some (.base (.JALR .x0 .x5 0#12)) := rfl

theorem Steps.of_jr_t0 {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (hw : code[idx]? = some 0x00028067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 (s.setPC (s.getReg .x5 &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 .x5 0#12)) := by
    rw [CodeAt.fetch_at hcode idx _ hw s hpc, decode_jr_t0]
  have hs : ordinaryStep s (.base (.JALR .x0 .x5 0#12)) =
      some (s.setPC (s.getReg .x5 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

theorem Steps.of_jal_t0 {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x5 off))) :
    Steps image s 1 1 ((s.setReg .x5 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x5 off)) =
      some ((s.setReg .x5 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

/-- State on entry to the routine after `jal t0, routine`. -/
abbrev callEntry (s : MachineState) (imm : BitVec 21) : MachineState :=
  (s.setReg .x5 (s.pc + 4#64)).setPC (s.pc + signExtend21 imm)

/-- One outlined call: `jal t0` at `code[idx]`, the straight-line routine suffix `sub`, then
`jr t0` back to the next instruction. -/
theorem outlined_call {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : code[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x5 imm)))
    {sub : List (BitVec 32)} {fuel : Nat} {r : Result}
    (hR : CodeAt image (base + BitVec.ofNat 64 (4 * idx) + signExtend21 imm) (sub ++ [0x00028067#32]))
    (hrun : symRun {} sub 0x1000#64 fuel = some r) (hindep : allPcIndep sub = true)
    (hrpc : ∀ t : MachineState, r.pc.eval t = 0x1000#64 + BitVec.ofNat 64 (4 * sub.length))
    (hx5 : ∀ t : MachineState, (r.st.regs.get .x5).eval t = t.getReg .x5)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx))
    (halign : (s.pc + 4#64) &&& ~~~1#64 = s.pc + 4#64)
    (hobl : r.obligs (callEntry s imm)) :
    Steps image s (r.steps + 2) (r.cycles + 2) (r.st.toState (callEntry s imm) (s.pc + 4#64)) := by
  have hjal : Steps image s 1 1 (callEntry s imm) :=
    Steps.of_jal_t0 (by rw [CodeAt.fetch_at hcode idx w hw s hpc, hdec])
  have hRsub : CodeAt image (base + BitVec.ofNat 64 (4 * idx) + signExtend21 imm) sub := by
    have h := CodeAt.sub hR 0 sub.length (by simp)
    simpa using h
  have hentry : (callEntry s imm).pc = base + BitVec.ofNat 64 (4 * idx) + signExtend21 imm := by
    show s.pc + signExtend21 imm = _; rw [hpc]
  have hblk := symRun_reloc hrun hindep hRsub (callEntry s imm) hentry hobl
  set u := r.st.toState (callEntry s imm)
    (r.pc.eval (callEntry s imm) + (base + BitVec.ofNat 64 (4 * idx) + signExtend21 imm - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * idx) + signExtend21 imm + BitVec.ofNat 64 (4 * sub.length) := by
    rw [hu, SymState.toState_pc, hrpc]
    rw [show ∀ a b c : Word, a + b + (c - a) = c + b from fun a b c => by bv_omega]
  have hjr := Steps.of_jr_t0 hR sub.length (by simp) u hupc
  have hux5 : u.getReg .x5 = s.pc + 4#64 := by
    rw [hu, SymState.toState_getReg, hx5]
    show ((s.setReg .x5 (s.pc + 4#64)).setPC _).getReg .x5 = _
    rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide)
  rw [hux5, halign] at hjr
  have hend : u.setPC (s.pc + 4#64) = r.st.toState (callEntry s imm) (s.pc + 4#64) := by
    rw [hu, SymState.toState_setPC]
  rw [hend] at hjr
  exact Steps.of_eq (hjal.trans (hblk.trans hjr)) (by omega) (by omega)


/-! ### 4-register spill (`jal t0, SAVE + 4·9` / `RESTORE + 4·9`) -/

def svSub4 : List (BitVec 32) := (CODE_sr_save.drop 9).take 4
def rsSub4 : List (BitVec 32) := (CODE_sr_restore.drop 9).take 4
shrincs_block svSym4 := symRun {} svSub4 0x1000#64 6
shrincs_block rsSym4 := symRun {} rsSub4 0x1000#64 6
theorem svIndep4 : allPcIndep svSub4 = true := rfl
theorem rsIndep4 : allPcIndep rsSub4 = true := rfl
theorem svPres4 : regFilePreserved [] svSym4.res.st.regs = true := rfl
theorem rsPres4 : regFilePreserved [.x5, .x1, .x8, .x9, .x18] rsSym4.res.st.regs = true := rfl
theorem rsMem4 : rsSym4.res.st.mem = [] := rfl
theorem svSuffix4 : (CODE_sr_save.drop 9).take 5 = svSub4 ++ [0x00028067#32] := by decide
theorem rsSuffix4 : (CODE_sr_restore.drop 9).take 5 = rsSub4 ++ [0x00028067#32] := by decide

theorem save_call4 {image : Image} {base : Word} {code : List (BitVec 32)} {Sv : Word}
    (hcode : CodeAt image base code) (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : code[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x5 imm)))
    (hsv : CodeAt image Sv CODE_sr_save)
    (htgt : base + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = Sv + BitVec.ofNat 64 (4 * 9))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx))
    (halign : (s.pc + 4#64) &&& ~~~1#64 = s.pc + 4#64)
    (sp : Word) (hsp : s.getReg .x2 = sp)
    (hv : ∀ k < 4, accessValid (sp + BitVec.ofNat 64 (8 * k)) 8 = true) :
    ∃ t : MachineState, Steps image s 6 6 t ∧ t.pc = s.pc + 4#64 ∧
      RegsPreserved [.x5] s t ∧
      (∀ k < 4, t.getMem (sp + BitVec.ofNat 64 (8 * k)) = s.getReg (stdRegs.getD k .x0)) ∧
      (∀ a : Word, (∀ k < 4, a ≠ sp + BitVec.ofNat 64 (8 * k)) → t.getMem a = s.getMem a) := by
  have hR : CodeAt image (base + BitVec.ofNat 64 (4 * idx) + signExtend21 imm) (svSub4 ++ [0x00028067#32]) := by
    rw [htgt, ← svSuffix4]; exact CodeAt.sub hsv 9 5 (by decide)
  have h2 : (callEntry s imm).getReg .x2 = sp := by
    simp only [callEntry, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne s .x5 .x2 _ (by decide)]; exact hsp
  have hobl : svSym4.res.obligs (callEntry s imm) := by
    dsimp only [Result.obligs, Oblig.all, svSym4.res, Oblig.holds, Addr.eval, E.eval]
    rw [h2]
    exact ⟨hv 0 (by decide), hv 1 (by decide), hv 2 (by decide), hv 3 (by decide)⟩
  have hst := outlined_call hcode idx w imm hw hdec hR svSym4 svIndep4 (fun _ => rfl) (fun _ => rfl)
    s hpc halign hobl
  refine ⟨_, Steps.of_eq hst rfl rfl, rfl, ?_, ?_, ?_⟩
  · intro r hr
    rw [SymState.regsPreserved svPres4 (callEntry s imm) _ r (by simp)]
    simp only [callEntry, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne s .x5 r _ (fun h => hr (by simp [h]))
  · intro k hk
    have hreg : ∀ r : Reg, r ≠ .x5 → (callEntry s imm).getReg r = s.getReg r := fun r hr => by
      simp only [callEntry, MachineState.getReg_setPC]
      exact MachineState.getReg_setReg_ne s .x5 r _ (fun h => hr h.symm)
    interval_cases k <;>
      (simp only [SymState.toState_getMem, svSym4.res, memEval, Addr.eval, E.eval, h2, addL_iff, stdRegs,
          List.getD_cons_succ, List.getD_cons_zero]
       simp (config := {decide := true}) only [ite_true, ite_false, Nat.reduceMul]
       exact hreg _ (by decide))
  · intro a ha
    simp only [SymState.toState_getMem, svSym4.res, memEval, Addr.eval, E.eval, h2]
    have hk0 : a ≠ sp + 0#64 := ha 0 (by decide)
    have hk1 : a ≠ sp + 8#64 := ha 1 (by decide)
    have hk2 : a ≠ sp + 16#64 := ha 2 (by decide)
    have hk3 : a ≠ sp + 24#64 := ha 3 (by decide)
    simp only [hk0, hk1, hk2, hk3, ite_false]
    rfl

theorem restore_call4 {image : Image} {base : Word} {code : List (BitVec 32)} {Rs : Word}
    (hcode : CodeAt image base code) (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : code[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x5 imm)))
    (hrs : CodeAt image Rs CODE_sr_restore)
    (htgt : base + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = Rs + BitVec.ofNat 64 (4 * 9))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx))
    (halign : (s.pc + 4#64) &&& ~~~1#64 = s.pc + 4#64)
    (sp : Word) (hsp : s.getReg .x2 = sp)
    (hv : ∀ k < 4, accessValid (sp + BitVec.ofNat 64 (8 * k)) 8 = true) :
    ∃ t : MachineState, Steps image s 6 6 t ∧ t.pc = s.pc + 4#64 ∧
      RegsPreserved [.x5, .x1, .x8, .x9, .x18] s t ∧
      (∀ k < 4, t.getReg (stdRegs.getD k .x0) = s.getMem (sp + BitVec.ofNat 64 (8 * k))) ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  have hR : CodeAt image (base + BitVec.ofNat 64 (4 * idx) + signExtend21 imm) (rsSub4 ++ [0x00028067#32]) := by
    rw [htgt, ← rsSuffix4]; exact CodeAt.sub hrs 9 5 (by decide)
  have h2 : (callEntry s imm).getReg .x2 = sp := by
    simp only [callEntry, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne s .x5 .x2 _ (by decide)]; exact hsp
  have hobl : rsSym4.res.obligs (callEntry s imm) := by
    dsimp only [Result.obligs, Oblig.all, rsSym4.res, Oblig.holds, Addr.eval, E.eval]
    rw [h2]
    exact ⟨hv 0 (by decide), hv 1 (by decide), hv 2 (by decide), hv 3 (by decide)⟩
  have hst := outlined_call hcode idx w imm hw hdec hR rsSym4 rsIndep4 (fun _ => rfl) (fun _ => rfl)
    s hpc halign hobl
  refine ⟨_, Steps.of_eq hst rfl rfl, rfl, ?_, ?_, ?_⟩
  · intro r hr
    rw [SymState.regsPreserved rsPres4 (callEntry s imm) _ r (fun h => hr h)]
    simp only [callEntry, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne s .x5 r _ (fun h => hr (by simp [h]))
  · intro k hk
    interval_cases k <;>
      (rw [SymState.toState_getReg, ← hsp]
       first | rfl | (rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]; rfl))
  · intro a
    exact SymState.memEq_of_nil rsMem4 (callEntry s imm) _ a

/-! ### 7-register spill (`jal t0, SAVE + 4·6` / `RESTORE + 4·6`) -/

def svSub7 : List (BitVec 32) := (CODE_sr_save.drop 6).take 7
def rsSub7 : List (BitVec 32) := (CODE_sr_restore.drop 6).take 7
shrincs_block svSym7 := symRun {} svSub7 0x1000#64 9
shrincs_block rsSym7 := symRun {} rsSub7 0x1000#64 9
theorem svIndep7 : allPcIndep svSub7 = true := rfl
theorem rsIndep7 : allPcIndep rsSub7 = true := rfl
theorem svPres7 : regFilePreserved [] svSym7.res.st.regs = true := rfl
theorem rsPres7 : regFilePreserved [.x5, .x1, .x8, .x9, .x18, .x19, .x20, .x21] rsSym7.res.st.regs = true := rfl
theorem rsMem7 : rsSym7.res.st.mem = [] := rfl
theorem svSuffix7 : (CODE_sr_save.drop 6).take 8 = svSub7 ++ [0x00028067#32] := by decide
theorem rsSuffix7 : (CODE_sr_restore.drop 6).take 8 = rsSub7 ++ [0x00028067#32] := by decide

theorem save_call7 {image : Image} {base : Word} {code : List (BitVec 32)} {Sv : Word}
    (hcode : CodeAt image base code) (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : code[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x5 imm)))
    (hsv : CodeAt image Sv CODE_sr_save)
    (htgt : base + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = Sv + BitVec.ofNat 64 (4 * 6))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx))
    (halign : (s.pc + 4#64) &&& ~~~1#64 = s.pc + 4#64)
    (sp : Word) (hsp : s.getReg .x2 = sp)
    (hv : ∀ k < 7, accessValid (sp + BitVec.ofNat 64 (8 * k)) 8 = true) :
    ∃ t : MachineState, Steps image s 9 9 t ∧ t.pc = s.pc + 4#64 ∧
      RegsPreserved [.x5] s t ∧
      (∀ k < 7, t.getMem (sp + BitVec.ofNat 64 (8 * k)) = s.getReg (stdRegs.getD k .x0)) ∧
      (∀ a : Word, (∀ k < 7, a ≠ sp + BitVec.ofNat 64 (8 * k)) → t.getMem a = s.getMem a) := by
  have hR : CodeAt image (base + BitVec.ofNat 64 (4 * idx) + signExtend21 imm) (svSub7 ++ [0x00028067#32]) := by
    rw [htgt, ← svSuffix7]; exact CodeAt.sub hsv 6 8 (by decide)
  have h2 : (callEntry s imm).getReg .x2 = sp := by
    simp only [callEntry, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne s .x5 .x2 _ (by decide)]; exact hsp
  have hobl : svSym7.res.obligs (callEntry s imm) := by
    dsimp only [Result.obligs, Oblig.all, svSym7.res, Oblig.holds, Addr.eval, E.eval]
    rw [h2]
    exact ⟨hv 0 (by decide), hv 1 (by decide), hv 2 (by decide), hv 3 (by decide), hv 4 (by decide), hv 5 (by decide), hv 6 (by decide)⟩
  have hst := outlined_call hcode idx w imm hw hdec hR svSym7 svIndep7 (fun _ => rfl) (fun _ => rfl)
    s hpc halign hobl
  refine ⟨_, Steps.of_eq hst rfl rfl, rfl, ?_, ?_, ?_⟩
  · intro r hr
    rw [SymState.regsPreserved svPres7 (callEntry s imm) _ r (by simp)]
    simp only [callEntry, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne s .x5 r _ (fun h => hr (by simp [h]))
  · intro k hk
    have hreg : ∀ r : Reg, r ≠ .x5 → (callEntry s imm).getReg r = s.getReg r := fun r hr => by
      simp only [callEntry, MachineState.getReg_setPC]
      exact MachineState.getReg_setReg_ne s .x5 r _ (fun h => hr h.symm)
    interval_cases k <;>
      (simp only [SymState.toState_getMem, svSym7.res, memEval, Addr.eval, E.eval, h2, addL_iff, stdRegs,
          List.getD_cons_succ, List.getD_cons_zero]
       simp (config := {decide := true}) only [ite_true, ite_false, Nat.reduceMul]
       exact hreg _ (by decide))
  · intro a ha
    simp only [SymState.toState_getMem, svSym7.res, memEval, Addr.eval, E.eval, h2]
    have hk0 : a ≠ sp + 0#64 := ha 0 (by decide)
    have hk1 : a ≠ sp + 8#64 := ha 1 (by decide)
    have hk2 : a ≠ sp + 16#64 := ha 2 (by decide)
    have hk3 : a ≠ sp + 24#64 := ha 3 (by decide)
    have hk4 : a ≠ sp + 32#64 := ha 4 (by decide)
    have hk5 : a ≠ sp + 40#64 := ha 5 (by decide)
    have hk6 : a ≠ sp + 48#64 := ha 6 (by decide)
    simp only [hk0, hk1, hk2, hk3, hk4, hk5, hk6, ite_false]
    rfl

theorem restore_call7 {image : Image} {base : Word} {code : List (BitVec 32)} {Rs : Word}
    (hcode : CodeAt image base code) (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : code[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x5 imm)))
    (hrs : CodeAt image Rs CODE_sr_restore)
    (htgt : base + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = Rs + BitVec.ofNat 64 (4 * 6))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx))
    (halign : (s.pc + 4#64) &&& ~~~1#64 = s.pc + 4#64)
    (sp : Word) (hsp : s.getReg .x2 = sp)
    (hv : ∀ k < 7, accessValid (sp + BitVec.ofNat 64 (8 * k)) 8 = true) :
    ∃ t : MachineState, Steps image s 9 9 t ∧ t.pc = s.pc + 4#64 ∧
      RegsPreserved [.x5, .x1, .x8, .x9, .x18, .x19, .x20, .x21] s t ∧
      (∀ k < 7, t.getReg (stdRegs.getD k .x0) = s.getMem (sp + BitVec.ofNat 64 (8 * k))) ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  have hR : CodeAt image (base + BitVec.ofNat 64 (4 * idx) + signExtend21 imm) (rsSub7 ++ [0x00028067#32]) := by
    rw [htgt, ← rsSuffix7]; exact CodeAt.sub hrs 6 8 (by decide)
  have h2 : (callEntry s imm).getReg .x2 = sp := by
    simp only [callEntry, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne s .x5 .x2 _ (by decide)]; exact hsp
  have hobl : rsSym7.res.obligs (callEntry s imm) := by
    dsimp only [Result.obligs, Oblig.all, rsSym7.res, Oblig.holds, Addr.eval, E.eval]
    rw [h2]
    exact ⟨hv 0 (by decide), hv 1 (by decide), hv 2 (by decide), hv 3 (by decide), hv 4 (by decide), hv 5 (by decide), hv 6 (by decide)⟩
  have hst := outlined_call hcode idx w imm hw hdec hR rsSym7 rsIndep7 (fun _ => rfl) (fun _ => rfl)
    s hpc halign hobl
  refine ⟨_, Steps.of_eq hst rfl rfl, rfl, ?_, ?_, ?_⟩
  · intro r hr
    rw [SymState.regsPreserved rsPres7 (callEntry s imm) _ r (fun h => hr h)]
    simp only [callEntry, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne s .x5 r _ (fun h => hr (by simp [h]))
  · intro k hk
    interval_cases k <;>
      (rw [SymState.toState_getReg, ← hsp]
       first | rfl | (rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]; rfl))
  · intro a
    exact SymState.memEq_of_nil rsMem7 (callEntry s imm) _ a

/-! ### 9-register spill (`jal t0, SAVE + 4·4` / `RESTORE + 4·4`) -/

def svSub9 : List (BitVec 32) := (CODE_sr_save.drop 4).take 9
def rsSub9 : List (BitVec 32) := (CODE_sr_restore.drop 4).take 9
shrincs_block svSym9 := symRun {} svSub9 0x1000#64 11
shrincs_block rsSym9 := symRun {} rsSub9 0x1000#64 11
theorem svIndep9 : allPcIndep svSub9 = true := rfl
theorem rsIndep9 : allPcIndep rsSub9 = true := rfl
theorem svPres9 : regFilePreserved [] svSym9.res.st.regs = true := rfl
theorem rsPres9 : regFilePreserved [.x5, .x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] rsSym9.res.st.regs = true := rfl
theorem rsMem9 : rsSym9.res.st.mem = [] := rfl
theorem svSuffix9 : (CODE_sr_save.drop 4).take 10 = svSub9 ++ [0x00028067#32] := by decide
theorem rsSuffix9 : (CODE_sr_restore.drop 4).take 10 = rsSub9 ++ [0x00028067#32] := by decide

theorem save_call9 {image : Image} {base : Word} {code : List (BitVec 32)} {Sv : Word}
    (hcode : CodeAt image base code) (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : code[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x5 imm)))
    (hsv : CodeAt image Sv CODE_sr_save)
    (htgt : base + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = Sv + BitVec.ofNat 64 (4 * 4))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx))
    (halign : (s.pc + 4#64) &&& ~~~1#64 = s.pc + 4#64)
    (sp : Word) (hsp : s.getReg .x2 = sp)
    (hv : ∀ k < 9, accessValid (sp + BitVec.ofNat 64 (8 * k)) 8 = true) :
    ∃ t : MachineState, Steps image s 11 11 t ∧ t.pc = s.pc + 4#64 ∧
      RegsPreserved [.x5] s t ∧
      (∀ k < 9, t.getMem (sp + BitVec.ofNat 64 (8 * k)) = s.getReg (stdRegs.getD k .x0)) ∧
      (∀ a : Word, (∀ k < 9, a ≠ sp + BitVec.ofNat 64 (8 * k)) → t.getMem a = s.getMem a) := by
  have hR : CodeAt image (base + BitVec.ofNat 64 (4 * idx) + signExtend21 imm) (svSub9 ++ [0x00028067#32]) := by
    rw [htgt, ← svSuffix9]; exact CodeAt.sub hsv 4 10 (by decide)
  have h2 : (callEntry s imm).getReg .x2 = sp := by
    simp only [callEntry, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne s .x5 .x2 _ (by decide)]; exact hsp
  have hobl : svSym9.res.obligs (callEntry s imm) := by
    dsimp only [Result.obligs, Oblig.all, svSym9.res, Oblig.holds, Addr.eval, E.eval]
    rw [h2]
    exact ⟨hv 0 (by decide), hv 1 (by decide), hv 2 (by decide), hv 3 (by decide), hv 4 (by decide), hv 5 (by decide), hv 6 (by decide), hv 7 (by decide), hv 8 (by decide)⟩
  have hst := outlined_call hcode idx w imm hw hdec hR svSym9 svIndep9 (fun _ => rfl) (fun _ => rfl)
    s hpc halign hobl
  refine ⟨_, Steps.of_eq hst rfl rfl, rfl, ?_, ?_, ?_⟩
  · intro r hr
    rw [SymState.regsPreserved svPres9 (callEntry s imm) _ r (by simp)]
    simp only [callEntry, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne s .x5 r _ (fun h => hr (by simp [h]))
  · intro k hk
    have hreg : ∀ r : Reg, r ≠ .x5 → (callEntry s imm).getReg r = s.getReg r := fun r hr => by
      simp only [callEntry, MachineState.getReg_setPC]
      exact MachineState.getReg_setReg_ne s .x5 r _ (fun h => hr h.symm)
    interval_cases k <;>
      (simp only [SymState.toState_getMem, svSym9.res, memEval, Addr.eval, E.eval, h2, addL_iff, stdRegs,
          List.getD_cons_succ, List.getD_cons_zero]
       simp (config := {decide := true}) only [ite_true, ite_false, Nat.reduceMul]
       exact hreg _ (by decide))
  · intro a ha
    simp only [SymState.toState_getMem, svSym9.res, memEval, Addr.eval, E.eval, h2]
    have hk0 : a ≠ sp + 0#64 := ha 0 (by decide)
    have hk1 : a ≠ sp + 8#64 := ha 1 (by decide)
    have hk2 : a ≠ sp + 16#64 := ha 2 (by decide)
    have hk3 : a ≠ sp + 24#64 := ha 3 (by decide)
    have hk4 : a ≠ sp + 32#64 := ha 4 (by decide)
    have hk5 : a ≠ sp + 40#64 := ha 5 (by decide)
    have hk6 : a ≠ sp + 48#64 := ha 6 (by decide)
    have hk7 : a ≠ sp + 56#64 := ha 7 (by decide)
    have hk8 : a ≠ sp + 64#64 := ha 8 (by decide)
    simp only [hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8, ite_false]
    rfl

theorem restore_call9 {image : Image} {base : Word} {code : List (BitVec 32)} {Rs : Word}
    (hcode : CodeAt image base code) (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : code[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x5 imm)))
    (hrs : CodeAt image Rs CODE_sr_restore)
    (htgt : base + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = Rs + BitVec.ofNat 64 (4 * 4))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx))
    (halign : (s.pc + 4#64) &&& ~~~1#64 = s.pc + 4#64)
    (sp : Word) (hsp : s.getReg .x2 = sp)
    (hv : ∀ k < 9, accessValid (sp + BitVec.ofNat 64 (8 * k)) 8 = true) :
    ∃ t : MachineState, Steps image s 11 11 t ∧ t.pc = s.pc + 4#64 ∧
      RegsPreserved [.x5, .x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] s t ∧
      (∀ k < 9, t.getReg (stdRegs.getD k .x0) = s.getMem (sp + BitVec.ofNat 64 (8 * k))) ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  have hR : CodeAt image (base + BitVec.ofNat 64 (4 * idx) + signExtend21 imm) (rsSub9 ++ [0x00028067#32]) := by
    rw [htgt, ← rsSuffix9]; exact CodeAt.sub hrs 4 10 (by decide)
  have h2 : (callEntry s imm).getReg .x2 = sp := by
    simp only [callEntry, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne s .x5 .x2 _ (by decide)]; exact hsp
  have hobl : rsSym9.res.obligs (callEntry s imm) := by
    dsimp only [Result.obligs, Oblig.all, rsSym9.res, Oblig.holds, Addr.eval, E.eval]
    rw [h2]
    exact ⟨hv 0 (by decide), hv 1 (by decide), hv 2 (by decide), hv 3 (by decide), hv 4 (by decide), hv 5 (by decide), hv 6 (by decide), hv 7 (by decide), hv 8 (by decide)⟩
  have hst := outlined_call hcode idx w imm hw hdec hR rsSym9 rsIndep9 (fun _ => rfl) (fun _ => rfl)
    s hpc halign hobl
  refine ⟨_, Steps.of_eq hst rfl rfl, rfl, ?_, ?_, ?_⟩
  · intro r hr
    rw [SymState.regsPreserved rsPres9 (callEntry s imm) _ r (fun h => hr h)]
    simp only [callEntry, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne s .x5 r _ (fun h => hr (by simp [h]))
  · intro k hk
    interval_cases k <;>
      (rw [SymState.toState_getReg, ← hsp]
       first | rfl | (rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]; rfl))
  · intro a
    exact SymState.memEq_of_nil rsMem9 (callEntry s imm) _ a

/-! ### 10-register spill (`jal t0, SAVE + 4·3` / `RESTORE + 4·3`) -/

def svSub10 : List (BitVec 32) := (CODE_sr_save.drop 3).take 10
def rsSub10 : List (BitVec 32) := (CODE_sr_restore.drop 3).take 10
shrincs_block svSym10 := symRun {} svSub10 0x1000#64 12
shrincs_block rsSym10 := symRun {} rsSub10 0x1000#64 12
theorem svIndep10 : allPcIndep svSub10 = true := rfl
theorem rsIndep10 : allPcIndep rsSub10 = true := rfl
theorem svPres10 : regFilePreserved [] svSym10.res.st.regs = true := rfl
theorem rsPres10 : regFilePreserved [.x5, .x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24] rsSym10.res.st.regs = true := rfl
theorem rsMem10 : rsSym10.res.st.mem = [] := rfl
theorem svSuffix10 : (CODE_sr_save.drop 3).take 11 = svSub10 ++ [0x00028067#32] := by decide
theorem rsSuffix10 : (CODE_sr_restore.drop 3).take 11 = rsSub10 ++ [0x00028067#32] := by decide

theorem save_call10 {image : Image} {base : Word} {code : List (BitVec 32)} {Sv : Word}
    (hcode : CodeAt image base code) (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : code[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x5 imm)))
    (hsv : CodeAt image Sv CODE_sr_save)
    (htgt : base + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = Sv + BitVec.ofNat 64 (4 * 3))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx))
    (halign : (s.pc + 4#64) &&& ~~~1#64 = s.pc + 4#64)
    (sp : Word) (hsp : s.getReg .x2 = sp)
    (hv : ∀ k < 10, accessValid (sp + BitVec.ofNat 64 (8 * k)) 8 = true) :
    ∃ t : MachineState, Steps image s 12 12 t ∧ t.pc = s.pc + 4#64 ∧
      RegsPreserved [.x5] s t ∧
      (∀ k < 10, t.getMem (sp + BitVec.ofNat 64 (8 * k)) = s.getReg (stdRegs.getD k .x0)) ∧
      (∀ a : Word, (∀ k < 10, a ≠ sp + BitVec.ofNat 64 (8 * k)) → t.getMem a = s.getMem a) := by
  have hR : CodeAt image (base + BitVec.ofNat 64 (4 * idx) + signExtend21 imm) (svSub10 ++ [0x00028067#32]) := by
    rw [htgt, ← svSuffix10]; exact CodeAt.sub hsv 3 11 (by decide)
  have h2 : (callEntry s imm).getReg .x2 = sp := by
    simp only [callEntry, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne s .x5 .x2 _ (by decide)]; exact hsp
  have hobl : svSym10.res.obligs (callEntry s imm) := by
    dsimp only [Result.obligs, Oblig.all, svSym10.res, Oblig.holds, Addr.eval, E.eval]
    rw [h2]
    exact ⟨hv 0 (by decide), hv 1 (by decide), hv 2 (by decide), hv 3 (by decide), hv 4 (by decide), hv 5 (by decide), hv 6 (by decide), hv 7 (by decide), hv 8 (by decide), hv 9 (by decide)⟩
  have hst := outlined_call hcode idx w imm hw hdec hR svSym10 svIndep10 (fun _ => rfl) (fun _ => rfl)
    s hpc halign hobl
  refine ⟨_, Steps.of_eq hst rfl rfl, rfl, ?_, ?_, ?_⟩
  · intro r hr
    rw [SymState.regsPreserved svPres10 (callEntry s imm) _ r (by simp)]
    simp only [callEntry, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne s .x5 r _ (fun h => hr (by simp [h]))
  · intro k hk
    have hreg : ∀ r : Reg, r ≠ .x5 → (callEntry s imm).getReg r = s.getReg r := fun r hr => by
      simp only [callEntry, MachineState.getReg_setPC]
      exact MachineState.getReg_setReg_ne s .x5 r _ (fun h => hr h.symm)
    interval_cases k <;>
      (simp only [SymState.toState_getMem, svSym10.res, memEval, Addr.eval, E.eval, h2, addL_iff, stdRegs,
          List.getD_cons_succ, List.getD_cons_zero]
       simp (config := {decide := true}) only [ite_true, ite_false, Nat.reduceMul]
       exact hreg _ (by decide))
  · intro a ha
    simp only [SymState.toState_getMem, svSym10.res, memEval, Addr.eval, E.eval, h2]
    have hk0 : a ≠ sp + 0#64 := ha 0 (by decide)
    have hk1 : a ≠ sp + 8#64 := ha 1 (by decide)
    have hk2 : a ≠ sp + 16#64 := ha 2 (by decide)
    have hk3 : a ≠ sp + 24#64 := ha 3 (by decide)
    have hk4 : a ≠ sp + 32#64 := ha 4 (by decide)
    have hk5 : a ≠ sp + 40#64 := ha 5 (by decide)
    have hk6 : a ≠ sp + 48#64 := ha 6 (by decide)
    have hk7 : a ≠ sp + 56#64 := ha 7 (by decide)
    have hk8 : a ≠ sp + 64#64 := ha 8 (by decide)
    have hk9 : a ≠ sp + 72#64 := ha 9 (by decide)
    simp only [hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8, hk9, ite_false]
    rfl

theorem restore_call10 {image : Image} {base : Word} {code : List (BitVec 32)} {Rs : Word}
    (hcode : CodeAt image base code) (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : code[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x5 imm)))
    (hrs : CodeAt image Rs CODE_sr_restore)
    (htgt : base + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = Rs + BitVec.ofNat 64 (4 * 3))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx))
    (halign : (s.pc + 4#64) &&& ~~~1#64 = s.pc + 4#64)
    (sp : Word) (hsp : s.getReg .x2 = sp)
    (hv : ∀ k < 10, accessValid (sp + BitVec.ofNat 64 (8 * k)) 8 = true) :
    ∃ t : MachineState, Steps image s 12 12 t ∧ t.pc = s.pc + 4#64 ∧
      RegsPreserved [.x5, .x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24] s t ∧
      (∀ k < 10, t.getReg (stdRegs.getD k .x0) = s.getMem (sp + BitVec.ofNat 64 (8 * k))) ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  have hR : CodeAt image (base + BitVec.ofNat 64 (4 * idx) + signExtend21 imm) (rsSub10 ++ [0x00028067#32]) := by
    rw [htgt, ← rsSuffix10]; exact CodeAt.sub hrs 3 11 (by decide)
  have h2 : (callEntry s imm).getReg .x2 = sp := by
    simp only [callEntry, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne s .x5 .x2 _ (by decide)]; exact hsp
  have hobl : rsSym10.res.obligs (callEntry s imm) := by
    dsimp only [Result.obligs, Oblig.all, rsSym10.res, Oblig.holds, Addr.eval, E.eval]
    rw [h2]
    exact ⟨hv 0 (by decide), hv 1 (by decide), hv 2 (by decide), hv 3 (by decide), hv 4 (by decide), hv 5 (by decide), hv 6 (by decide), hv 7 (by decide), hv 8 (by decide), hv 9 (by decide)⟩
  have hst := outlined_call hcode idx w imm hw hdec hR rsSym10 rsIndep10 (fun _ => rfl) (fun _ => rfl)
    s hpc halign hobl
  refine ⟨_, Steps.of_eq hst rfl rfl, rfl, ?_, ?_, ?_⟩
  · intro r hr
    rw [SymState.regsPreserved rsPres10 (callEntry s imm) _ r (fun h => hr h)]
    simp only [callEntry, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne s .x5 r _ (fun h => hr (by simp [h]))
  · intro k hk
    interval_cases k <;>
      (rw [SymState.toState_getReg, ← hsp]
       first | rfl | (rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]; rfl))
  · intro a
    exact SymState.memEq_of_nil rsMem10 (callEntry s imm) _ a

/-! ### 13-register spill (`jal t0, SAVE + 4·0` / `RESTORE + 4·0`) -/

def svSub13 : List (BitVec 32) := (CODE_sr_save.drop 0).take 13
def rsSub13 : List (BitVec 32) := (CODE_sr_restore.drop 0).take 13
shrincs_block svSym13 := symRun {} svSub13 0x1000#64 15
shrincs_block rsSym13 := symRun {} rsSub13 0x1000#64 15
theorem svIndep13 : allPcIndep svSub13 = true := rfl
theorem rsIndep13 : allPcIndep rsSub13 = true := rfl
theorem svPres13 : regFilePreserved [] svSym13.res.st.regs = true := rfl
theorem rsPres13 : regFilePreserved [.x5, .x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] rsSym13.res.st.regs = true := rfl
theorem rsMem13 : rsSym13.res.st.mem = [] := rfl
theorem svSuffix13 : (CODE_sr_save.drop 0).take 14 = svSub13 ++ [0x00028067#32] := by decide
theorem rsSuffix13 : (CODE_sr_restore.drop 0).take 14 = rsSub13 ++ [0x00028067#32] := by decide

theorem save_call13 {image : Image} {base : Word} {code : List (BitVec 32)} {Sv : Word}
    (hcode : CodeAt image base code) (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : code[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x5 imm)))
    (hsv : CodeAt image Sv CODE_sr_save)
    (htgt : base + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = Sv + BitVec.ofNat 64 (4 * 0))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx))
    (halign : (s.pc + 4#64) &&& ~~~1#64 = s.pc + 4#64)
    (sp : Word) (hsp : s.getReg .x2 = sp)
    (hv : ∀ k < 13, accessValid (sp + BitVec.ofNat 64 (8 * k)) 8 = true) :
    ∃ t : MachineState, Steps image s 15 15 t ∧ t.pc = s.pc + 4#64 ∧
      RegsPreserved [.x5] s t ∧
      (∀ k < 13, t.getMem (sp + BitVec.ofNat 64 (8 * k)) = s.getReg (stdRegs.getD k .x0)) ∧
      (∀ a : Word, (∀ k < 13, a ≠ sp + BitVec.ofNat 64 (8 * k)) → t.getMem a = s.getMem a) := by
  have hR : CodeAt image (base + BitVec.ofNat 64 (4 * idx) + signExtend21 imm) (svSub13 ++ [0x00028067#32]) := by
    rw [htgt, ← svSuffix13]; exact CodeAt.sub hsv 0 14 (by decide)
  have h2 : (callEntry s imm).getReg .x2 = sp := by
    simp only [callEntry, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne s .x5 .x2 _ (by decide)]; exact hsp
  have hobl : svSym13.res.obligs (callEntry s imm) := by
    dsimp only [Result.obligs, Oblig.all, svSym13.res, Oblig.holds, Addr.eval, E.eval]
    rw [h2]
    exact ⟨hv 0 (by decide), hv 1 (by decide), hv 2 (by decide), hv 3 (by decide), hv 4 (by decide), hv 5 (by decide), hv 6 (by decide), hv 7 (by decide), hv 8 (by decide), hv 9 (by decide), hv 10 (by decide), hv 11 (by decide), hv 12 (by decide)⟩
  have hst := outlined_call hcode idx w imm hw hdec hR svSym13 svIndep13 (fun _ => rfl) (fun _ => rfl)
    s hpc halign hobl
  refine ⟨_, Steps.of_eq hst rfl rfl, rfl, ?_, ?_, ?_⟩
  · intro r hr
    rw [SymState.regsPreserved svPres13 (callEntry s imm) _ r (by simp)]
    simp only [callEntry, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne s .x5 r _ (fun h => hr (by simp [h]))
  · intro k hk
    have hreg : ∀ r : Reg, r ≠ .x5 → (callEntry s imm).getReg r = s.getReg r := fun r hr => by
      simp only [callEntry, MachineState.getReg_setPC]
      exact MachineState.getReg_setReg_ne s .x5 r _ (fun h => hr h.symm)
    interval_cases k <;>
      (simp only [SymState.toState_getMem, svSym13.res, memEval, Addr.eval, E.eval, h2, addL_iff, stdRegs,
          List.getD_cons_succ, List.getD_cons_zero]
       simp (config := {decide := true}) only [ite_true, ite_false, Nat.reduceMul]
       exact hreg _ (by decide))
  · intro a ha
    simp only [SymState.toState_getMem, svSym13.res, memEval, Addr.eval, E.eval, h2]
    have hk0 : a ≠ sp + 0#64 := ha 0 (by decide)
    have hk1 : a ≠ sp + 8#64 := ha 1 (by decide)
    have hk2 : a ≠ sp + 16#64 := ha 2 (by decide)
    have hk3 : a ≠ sp + 24#64 := ha 3 (by decide)
    have hk4 : a ≠ sp + 32#64 := ha 4 (by decide)
    have hk5 : a ≠ sp + 40#64 := ha 5 (by decide)
    have hk6 : a ≠ sp + 48#64 := ha 6 (by decide)
    have hk7 : a ≠ sp + 56#64 := ha 7 (by decide)
    have hk8 : a ≠ sp + 64#64 := ha 8 (by decide)
    have hk9 : a ≠ sp + 72#64 := ha 9 (by decide)
    have hk10 : a ≠ sp + 80#64 := ha 10 (by decide)
    have hk11 : a ≠ sp + 88#64 := ha 11 (by decide)
    have hk12 : a ≠ sp + 96#64 := ha 12 (by decide)
    simp only [hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8, hk9, hk10, hk11, hk12, ite_false]
    rfl

theorem restore_call13 {image : Image} {base : Word} {code : List (BitVec 32)} {Rs : Word}
    (hcode : CodeAt image base code) (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : code[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x5 imm)))
    (hrs : CodeAt image Rs CODE_sr_restore)
    (htgt : base + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = Rs + BitVec.ofNat 64 (4 * 0))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx))
    (halign : (s.pc + 4#64) &&& ~~~1#64 = s.pc + 4#64)
    (sp : Word) (hsp : s.getReg .x2 = sp)
    (hv : ∀ k < 13, accessValid (sp + BitVec.ofNat 64 (8 * k)) 8 = true) :
    ∃ t : MachineState, Steps image s 15 15 t ∧ t.pc = s.pc + 4#64 ∧
      RegsPreserved [.x5, .x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] s t ∧
      (∀ k < 13, t.getReg (stdRegs.getD k .x0) = s.getMem (sp + BitVec.ofNat 64 (8 * k))) ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  have hR : CodeAt image (base + BitVec.ofNat 64 (4 * idx) + signExtend21 imm) (rsSub13 ++ [0x00028067#32]) := by
    rw [htgt, ← rsSuffix13]; exact CodeAt.sub hrs 0 14 (by decide)
  have h2 : (callEntry s imm).getReg .x2 = sp := by
    simp only [callEntry, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne s .x5 .x2 _ (by decide)]; exact hsp
  have hobl : rsSym13.res.obligs (callEntry s imm) := by
    dsimp only [Result.obligs, Oblig.all, rsSym13.res, Oblig.holds, Addr.eval, E.eval]
    rw [h2]
    exact ⟨hv 0 (by decide), hv 1 (by decide), hv 2 (by decide), hv 3 (by decide), hv 4 (by decide), hv 5 (by decide), hv 6 (by decide), hv 7 (by decide), hv 8 (by decide), hv 9 (by decide), hv 10 (by decide), hv 11 (by decide), hv 12 (by decide)⟩
  have hst := outlined_call hcode idx w imm hw hdec hR rsSym13 rsIndep13 (fun _ => rfl) (fun _ => rfl)
    s hpc halign hobl
  refine ⟨_, Steps.of_eq hst rfl rfl, rfl, ?_, ?_, ?_⟩
  · intro r hr
    rw [SymState.regsPreserved rsPres13 (callEntry s imm) _ r (fun h => hr h)]
    simp only [callEntry, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne s .x5 r _ (fun h => hr (by simp [h]))
  · intro k hk
    interval_cases k <;>
      (rw [SymState.toState_getReg, ← hsp]
       first | rfl | (rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]; rfl))
  · intro a
    exact SymState.memEq_of_nil rsMem13 (callEntry s imm) _ a

end ShrincsGolfCandidate.M167_2832.Machine.SaveRestore

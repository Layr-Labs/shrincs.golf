/-
M.Lib.Table (MLIB). The startup code of the sign and verify images. Word 0 of each image jumps to it; it sits
after the image's routines, runs the displaced word 0 and jumps back to 0x1004:

    lui t0, 0x1000; addi a0, t0, -512
    CP: ld t1, 0(a0); sd t1, -512(a0); sd zero, 0(a0); addi a0, a0, 8; bne a0, t0, CP
    addi sp, t0, -928                                   sp = DATA.base
    addi t1, zero, 1; sd t1, 416(sp); sd t1, 608(sp)    CNTA and CNTB row 0
    addi t2, zero, -1; srli t3, t2, 48; divu t2, t2, t3  t2 = K = 0x0001000100010001
    addi a0, sp, 480; addi a3, zero, 6; addi a5, zero, 0
    ROW: addi t4, zero, 0; addi t5, zero, 8
    DW:  ld t1, -64(a0); bltu a5, t5, NS; ld t3, -96(a0); sub t1, t1, t3
    NS:  add t1, t1, t4; mul t1, t1, t2; sd t1, 0(a0); srli t4, t1, 48
         addi a0, a0, 8; addi t5, t5, -1; bne t5, zero, DW
         addi a3, a3, -1; addi t3, zero, 4; bne a3, t3, NX; addi a0, a0, 64; addi a5, zero, 4
    NX:  bne a3, zero, ROW
         <word 0>; jal zero, 0x1004

The copy loop moves the stored table (`Image.tableData`, at the data base 0xFFFE60) down to `DATA.base` and clears
0xFFFE00..2^24. Each count-table row is then a packed prefix sum of the row above, one doubleword (four
halfwords) at a time: `cur = (prev - prev[e - 16] + carry) * K`, where the carry is the top halfword of the
previous doubleword of the row; CNTB (`a5 = 4`) subtracts `prev[e - 16]` from its fifth doubleword on.

Every address is a constant, so the symbolic executor runs the whole code (`tableRef`, through the sign image):
it writes 128 doublewords (`tableList`). `mem s` is memory after it, from memory `s` before.
`frame`: below 0xFFFC00 nothing changes. `loaded`: if `s` holds the stored table at 0xFFFE60, then `Image.Loaded`.
-/
import ShrincsGolfCandidate.BigRung.Image.Sign
import ShrincsGolfCandidate.BigRung.Image.Data
import ShrincsGolfCandidate.BigRung.M.Lib.Block

namespace ShrincsGolfCandidate.BigRung.M.Lib.Table

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384

shrincs_block tableRef := pathRun {} Image.signImage 0x1004 900 0x1000 SymState.init

/-- The doublewords the startup code writes, as its symbolic run records them. -/
def tableList : SymMem := tableRef.res.st.mem

/-- Memory after the startup code, from memory `s` before. -/
def mem (s : MachineState) (a : Word) : Word := memEval s tableList a

/-- Every written address is a constant at or above 0xFFFC00. -/
theorem keys_high : ∀ p ∈ tableList, p.1.base.isNone = true ∧ 16776192 ≤ p.1.off.toNat := by
  decide +kernel

/-- Below 0xFFFC00 the startup code changes nothing. -/
theorem frame (s : MachineState) (a : Word) (ha : a.toNat < 16776192) : mem s a = s.getMem a := by
  apply memEval_frame
  intro p hp heq
  obtain ⟨hb, hk⟩ := keys_high p hp
  rcases p with ⟨⟨b, off⟩, v⟩
  cases b with
  | some _ => simp at hb
  | none =>
    have e : a = off := heq
    subst e
    simp only at hk
    omega

/-- The constant a recorded run leaves at a constant address. -/
def constAt : SymMem → Word → Option Word
  | [], _ => none
  | (k, v) :: ws, a =>
    match k.base with
    | some _ => none
    | none => if a = k.off then (match v with | .c x => some x | _ => none) else constAt ws a

/-- The constant address a recorded run copied to a constant address. -/
def ldAt : SymMem → Word → Option Word
  | [], _ => none
  | (k, v) :: ws, a =>
    match k.base with
    | some _ => none
    | none => if a = k.off then (match v with | .ld (.c b) => some b | _ => none) else ldAt ws a

theorem constAt_eval (s : MachineState) : ∀ (ws : SymMem) (a x : Word), constAt ws a = some x →
    memEval s ws a = x
  | [], a, x, h => by simp [constAt] at h
  | (⟨b, off⟩, v) :: ws, a, x, h => by
    cases b with
    | some _ => simp [constAt] at h
    | none =>
      rw [memEval_cons]
      by_cases e : a = off
      · simp only [constAt, if_pos e] at h
        rw [if_pos (by rw [e]; rfl)]
        cases v <;> simp at h
        subst h; rfl
      · simp only [constAt, if_neg e] at h
        rw [if_neg (by exact e)]
        exact constAt_eval s ws a x h

theorem ldAt_eval (s : MachineState) : ∀ (ws : SymMem) (a b : Word), ldAt ws a = some b →
    memEval s ws a = s.getMem b
  | [], a, b, h => by simp [ldAt] at h
  | (⟨k, off⟩, v) :: ws, a, b, h => by
    cases k with
    | some _ => simp [ldAt] at h
    | none =>
      rw [memEval_cons]
      by_cases e : a = off
      · simp only [ldAt, if_pos e] at h
        rw [if_pos (by rw [e]; rfl)]
        rcases v with _ | _ | ⟨_ | _ | _ | _ | _ | _⟩ | _ | _ | _ <;> simp at h
        subst h; rfl
      · simp only [ldAt, if_neg e] at h
        rw [if_neg (by exact e)]
        exact ldAt_eval s ws a b h

set_option maxRecDepth 100000 in
/-- The upper 64 doublewords of the table (the count tables) are written as constants. -/
theorem consts : ∀ j < 116, 52 ≤ j →
    constAt tableList (BitVec.ofNat 64 (Rv.DATA.base + 8 * j)) = some (Image.dataDw j) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The lower 52 doublewords are copied from 512 bytes higher. -/
theorem moved : ∀ j < 52,
    ldAt tableList (BitVec.ofNat 64 (Rv.DATA.base + 8 * j)) = some (BitVec.ofNat 64 (16776800 + 8 * j)) := by
  decide +kernel

/-- **The table is loaded** after the startup code, if the stored table was at 0xFFFE60. -/
theorem loaded (s t : MachineState)
    (stored : ∀ j < 52, s.getMem (BitVec.ofNat 64 (16776800 + 8 * j)) = Image.dataDw j)
    (ht : ∀ j < 116, t.getMem (BitVec.ofNat 64 (Rv.DATA.base + 8 * j)) =
      mem s (BitVec.ofNat 64 (Rv.DATA.base + 8 * j))) : Image.Loaded t := by
  intro j hj
  rw [ht j hj]
  by_cases hlo : j < 52
  · rw [mem, ldAt_eval s _ _ _ (moved j hlo)]
    exact stored j hlo
  · exact constAt_eval s _ _ _ (consts j hj (by omega))

end ShrincsGolfCandidate.BigRung.M.Lib.Table

#print axioms ShrincsGolfCandidate.BigRung.M.Lib.Table.frame
#print axioms ShrincsGolfCandidate.BigRung.M.Lib.Table.loaded

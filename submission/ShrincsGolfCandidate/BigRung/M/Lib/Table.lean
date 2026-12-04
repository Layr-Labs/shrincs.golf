import ShrincsGolfCandidate.BigRung.M.Lib.ZeroReset
/-
M.Lib.Table (MLIB). The startup code of the sign and verify images. Word 0 of each image jumps to it; it sits
after the image's routines and writes the whole data table (`Image.dataBytes`) at `DATA.base`. The signer's copy then
runs the displaced word 0 and jumps back to 0x1004; the verifier's copy jumps to its signature expansion.

    lui t0, 0x1000; addi sp, t0, -928; addi a0, sp, 384          sp = DATA.base, a0 = end of the layer entries
    ZL: addi t0, t0, -8; sd zero, 0(t0); bne t0, a0, ZL           clear a0..2^24 (constants and count tables)
    t1 = 3 (index), a1 = 30 (offset), a2 = 4800 (slot), a3 = 230 (extra bit), a4..a7, s2 = 9, 24, 31, 360, 448
    (layer 3), t3 = 12 (split), t4 = 2^23 (cutoff)
    EL: store the twelve fields of layer t1 at a0 - 96 (counter bit = extra bit - 136); step the index, offset,
        slot and extra bit down; a0 -= 96; set a4..a7, s2 to 10, 23, 37, 414, 384 (layers 0-2); loop while t1 >= 0
    TAU, CODEWORDS and the digest cutoff (2^25) at 384, 392 and 400
    srli t3, t1, 48; divu t2, t1, t3                      t1 = -1 here, so t2 = K = 0x0001000100010001
    addi t1, zero, 1; sd t1, 416(sp); sd t1, 608(sp)       CNTA and CNTB row 0
    addi a0, sp, 480; addi a3, zero, 6; addi a5, zero, 0
    ROW: addi t4, zero, 0; addi t5, zero, 8
    DW:  ld t1, -64(a0); bltu a5, t5, NS; ld t3, -96(a0); sub t1, t1, t3
    NS:  add t1, t1, t4; mul t1, t1, t2; sd t1, 0(a0); srli t4, t1, 48
         addi a0, a0, 8; addi t5, t5, -1; bne t5, zero, DW
         addi a3, a3, -1; addi t3, zero, 4; bne a3, t3, NX; addi a0, a0, 64; addi a5, zero, 4
    NX:  bne a3, zero, ROW

Each count-table row is a packed prefix sum of the row above, one doubleword (four halfwords) at a time:
`cur = (prev - prev[e - 16] + carry) * K`, where the carry is the top halfword of the previous doubleword of the
row; CNTB (`a5 = 4`) subtracts `prev[e - 16]` from its fifth doubleword on.

Every address and value is a constant, so the symbolic executor runs the whole code (`tableRef`, through the sign
image): it writes the 116 doublewords of the table (`tableList`). `mem s` is memory after it, from memory `s`
before. `frame`: below 0xFFFC00 nothing changes. `loaded`: afterwards `Image.Loaded` holds. `mem_congr`: `mem s a`
depends on `s` only through `s.getMem a`.
-/
import ShrincsGolfCandidate.BigRung.Image.Sign
import ShrincsGolfCandidate.BigRung.Image.Data
import ShrincsGolfCandidate.BigRung.M.Lib.Block

namespace ShrincsGolfCandidate.BigRung.M.Lib.Table

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384

shrincs_block tableRef := pathRun {} Image.signImage 0x1004 900 0x1000 ZeroReset.state

/-- The doublewords the startup code writes, as its symbolic run records them. -/
def tableList : SymMem := tableRef.res.st.mem

/-- Memory after the startup code, from memory `s` before. -/
def mem (s : MachineState) (a : Word) : Word := memEval s tableList a

/-- Every written address is a constant at or above `DATA.base`. -/
theorem keys_high : ∀ p ∈ tableList, p.1.base.isNone = true ∧ 16776288 ≤ p.1.off.toNat := by
  decide +kernel

/-- Below `DATA.base` the startup code changes nothing. -/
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

/-- A recorded value that is a constant. -/
def isConstE : E → Bool
  | .c _ => true
  | _ => false

/-- Every write is a constant to a constant address. -/
theorem keys_vals : ∀ p ∈ tableList, p.1.base.isNone = true ∧ isConstE p.2 = true := by
  decide +kernel

theorem memEval_congr (ws : SymMem) (hw : ∀ p ∈ ws, p.1.base.isNone = true ∧ isConstE p.2 = true)
    (s t : MachineState) (a : Word) (h : s.getMem a = t.getMem a) : memEval s ws a = memEval t ws a := by
  induction ws with
  | nil => exact h
  | cons p ws ih =>
    obtain ⟨hb, hv⟩ := hw p (List.mem_cons_self ..)
    have ih' := ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))
    rcases p with ⟨⟨b, off⟩, v⟩
    cases b with
    | some _ => simp at hb
    | none =>
      cases v <;> simp only [isConstE, Bool.false_eq_true] at hv
      simp only [memEval_cons, Addr.eval, E.eval]
      split <;> first | rfl | exact ih'

/-- `mem s a` depends on `s` only through `s.getMem a`. -/
theorem mem_congr (s t : MachineState) (a : Word) (h : s.getMem a = t.getMem a) : mem s a = mem t a :=
  memEval_congr tableList keys_vals s t a h

/-- The constant a recorded run leaves at a constant address. -/
def constAt : SymMem → Word → Option Word
  | [], _ => none
  | (k, v) :: ws, a =>
    match k.base with
    | some _ => none
    | none => if a = k.off then (match v with | .c x => some x | _ => none) else constAt ws a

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

set_option maxRecDepth 100000 in
/-- The startup code writes every doubleword of the table as a constant. -/
theorem consts : ∀ j < 116,
    constAt tableList (BitVec.ofNat 64 (Rv.DATA.base + 8 * j)) = some (Image.dataDw j) := by
  decide +kernel

/-- **The table is loaded** after the startup code. -/
theorem loaded (s t : MachineState)
    (ht : ∀ j < 116, t.getMem (BitVec.ofNat 64 (Rv.DATA.base + 8 * j)) =
      mem s (BitVec.ofNat 64 (Rv.DATA.base + 8 * j))) : Image.Loaded t := by
  intro j hj
  rw [ht j hj]
  exact constAt_eval s _ _ _ (consts j hj)

end ShrincsGolfCandidate.BigRung.M.Lib.Table

#print axioms ShrincsGolfCandidate.BigRung.M.Lib.Table.frame
#print axioms ShrincsGolfCandidate.BigRung.M.Lib.Table.loaded

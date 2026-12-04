/-
M.Tree.ReduceLoop (KEYGEN-M). REDUCE's contract: from the leaves in LV[0 .. 2^h), the inputs of
`Spec.climbAll word 0 h leaves` in order, the root at LV[0], and (a3 ≠ 0) the authentication path of leaf
`s11` at a3, a3 + 16, ... The node word is abstract (`word e y`, a hypothesis on the code's
`((a4 >> e) + y) << a7 | e << a6 | a5`), so the same contract serves the hypertree trees (keygen, sign) and the
forest trees (sign).
-/
import ShrincsGolfCandidate.BigRung.M.Tree.Reduce

namespace ShrincsGolfCandidate.BigRung.M.Tree.REDUCE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches Routine RegsPreserved Region NB read128 lo64 hi64)
open ShrincsGolfCandidate.BigRung.M.Tree.OTSKEY (ofNat_ne contains_ofNat add_ofNat regs_mono read128_ofNat)

set_option maxRecDepth 8192

/-- Height `h = s8`, selected leaf `s11`. -/
def hh (s : MachineState) : ℕ := (s.getReg .x24).toNat
def sel (s : MachineState) : ℕ := (s.getReg .x27).toNat
/-- LV slot `j`. -/
def lvAddr (j : ℕ) : Word := BitVec.ofNat 64 (8192 + 16 * j)
/-- The leaves REDUCE starts from. -/
def leavesOf (s : MachineState) : List (BitVec 128) := (List.range (2 ^ hh s)).map fun y => read128 s (lvAddr y)
/-- The node word the code forms at height `e`, index `y`, with s's registers. -/
def mword (s : MachineState) (e y : ℕ) : Word :=
  ((((s.getReg .x14 >>> e) + BitVec.ofNat 64 y) <<< ((s.getReg .x17).toNat % 64)) |||
    (BitVec.ofNat 64 e <<< ((s.getReg .x16).toNat % 64))) ||| s.getReg .x15

structure Pre (word : ℕ → ℕ → ℕ) (s : MachineState) : Prop where
  h : hh s ≤ 10
  word : ∀ e y, 1 ≤ e → e ≤ hh s → y < 2 ^ (hh s - e) → (mword s e y).toNat = word e y
  nb5 : s.getMem 232 = 0
  nb6 : s.getMem 240 = 0
  nb7 : s.getMem 248 = 0
  path : s.getReg .x13 ≠ 0 → 2048 ≤ (s.getReg .x13).toNat ∧ (s.getReg .x13).toNat + 16 * hh s ≤ 5328 ∧
    (s.getReg .x13).toNat % 8 = 0 ∧ sel s < 2 ^ hh s
  link : (s.getReg .x4).toNat % 2 = 0

def prog (word : ℕ → ℕ → ℕ) (s : MachineState) : Prog (List (List (BitVec 128))) :=
  climbAll word 0 (hh s) (leavesOf s)

def pp (s : MachineState) : ℕ := if s.getReg .x13 = 0 then 0 else 9
def steps (s : MachineState) : ℕ := 3 + hh s * (10 + pp s) + 38 * (2 ^ hh s - 1)
def cycles (s : MachineState) : ℕ := 3 + hh s * (10 + pp s) + 167 * (2 ^ hh s - 1)

def clob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x25, .x26, .x27, .x28, .x29, .x31]

/-- Memory REDUCE may write: NB[0..39], LV[0 .. 2^h), the path slots. -/
def Wr (s : MachineState) (a : Word) : Prop :=
  (NB.sub 0 40).contains a ∨ (8192 ≤ a.toNat ∧ a.toNat < 8192 + 16 * 2 ^ hh s) ∨
    (s.getReg .x13 ≠ 0 ∧ (s.getReg .x13).toNat ≤ a.toNat ∧ a.toNat < (s.getReg .x13).toNat + 16 * hh s)

structure Post (H : Hash) (word : ℕ → ℕ → ℕ) (s t : MachineState) : Prop where
  root : read128 t (lvAddr 0) = (lev H word (leavesOf s) (hh s)).getD 0 0
  path : s.getReg .x13 ≠ 0 → ∀ e < hh s, read128 t (s.getReg .x13 + BitVec.ofNat 64 (16 * e)) =
    (lev H word (leavesOf s) e).getD ((sel s / 2 ^ e) ^^^ 1) 0
  frame : ∀ a, ¬ Wr s a → t.getMem a = s.getMem a
  regs : RegsPreserved s t clob

/-- A node input read from NB. -/
theorem query_node (w : Word) (a b : BitVec 128) :
    queryOfWords 0 [w, lo64 a, hi64 a, lo64 b, hi64 b, 0, 0, 0] = nodeQuery w.toNat a b := by
  unfold nodeQuery leQuery queryOfWords
  congr 2
  simp only [wordsToNat, lo64, hi64, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    show (0 : Word).toNat = 0 from rfl]
  have := a.isLt; have := b.isLt
  omega

/-- The invariant at the inner head (+0x38) of outer iteration `k` (computing level `k + 1`), after `y`
nodes. -/
structure Inner (H : Hash) (word : ℕ → ℕ → ℕ) (s : MachineState) (k y : ℕ) (t : MachineState) : Prop where
  x25 : t.getReg .x25 = BitVec.ofNat 64 (k + 1)
  x26 : t.getReg .x26 = BitVec.ofNat 64 y
  x27 : t.getReg .x27 = BitVec.ofNat 64 (sel s / 2 ^ (k + 1))
  x13 : t.getReg .x13 = if s.getReg .x13 = 0 then 0 else s.getReg .x13 + BitVec.ofNat 64 (16 * (k + 1))
  regs : RegsPreserved s t clob
  lv : ∀ j < 2 ^ (hh s - k), read128 t (lvAddr j) =
    if j < y then (lev H word (leavesOf s) (k + 1)).getD j 0 else (lev H word (leavesOf s) k).getD j 0
  frame : ∀ a, ¬ Wr s a → t.getMem a = s.getMem a
  path : s.getReg .x13 ≠ 0 → ∀ e < k + 1, read128 t (s.getReg .x13 + BitVec.ofNat 64 (16 * e)) =
    (lev H word (leavesOf s) e).getD ((sel s / 2 ^ e) ^^^ 1) 0

end ShrincsGolfCandidate.BigRung.M.Tree.REDUCE

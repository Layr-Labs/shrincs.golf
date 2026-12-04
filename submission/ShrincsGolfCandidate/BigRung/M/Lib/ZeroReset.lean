import ShrincsGolfCandidate.BigRung.Image.Loaded
import ShrincsGolfCandidate.BigRung.M.Lib.Block

namespace ShrincsGolfCandidate.BigRung.M.Lib.ZeroReset

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv

/-- This is the first of the 68 high words left zero by the loader. -/
def address (j : Nat) : Word := BitVec.ofNat 64 (16776672 + 8 * j)

def cleared (s : MachineState) : Prop :=
  s.getReg .x2 = 0x1000000 ∧ ∀ j < 68, s.getMem (address j) = 0

def cell (j : Nat) : Addr × E := (⟨none, address j⟩, .c 0)

/-- Supply the concrete loader facts to the symbolic execution of table setup. -/
def state : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c 0x1000000), mem := (List.range 68).map cell }

private theorem mem_eq (s : MachineState) (hs : cleared s) (js : List Nat)
    (hj : ∀ j ∈ js, j < 68) (a : Word) : memEval s (js.map cell) a = s.getMem a := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons, memEval_cons]
    by_cases h : a = address j
    · subst a
      rw [if_pos (show address j = (cell j).1.eval s from rfl)]
      exact (hs.2 j (hj j (by simp))).symm
    · rw [if_neg (show a ≠ (cell j).1.eval s from h)]
      exact ih (fun i hi => hj i (by simp [hi]))

theorem state_eq (s : MachineState) (pc : Word) (hp : s.pc = pc) (hs : cleared s) : state.toState s pc = s := by
  rw [← hp]
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact hs.1.symm
  · funext a
    exact mem_eq s hs _ (fun j hj => List.mem_range.mp hj) a

/-- Fresh inputs write only the low public buffers. -/
theorem of_initial (sub : Submission) (p : Program) (input : Input sub.sizes p)
    (hd : (sub.image p).data = [])
    (hb : ∀ x ∈ inputBuffers sub.sizes sub.layout p input, x.1 + 8 * ((x.2.length + 7) / 8) ≤ 5360) :
    cleared (initialState sub p input) := by
  have base : dataBase (sub.image p) = MEMORY_BYTES := by unfold dataBase; rw [hd]; decide
  have empty : initialMachine.writeBytesAsWords (BitVec.ofNat 64 MEMORY_BYTES) [] = initialMachine := by
    rw [MachineState.writeBytesAsWords]
  constructor
  · simp only [initialState, Image.getReg_setReg_x2, base] <;> rfl
  · intro j hj
    have away : 5360 ≤ (address j).toNat := by
      unfold address
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [initialState, Image.getMem_setReg, hd, base, empty]
    rw [Image.foldl_frame _ _ hb _ away]
    rfl

theorem block {cfg : Config} {im : Image} {stop pc : Word} {fuel : Nat} {r : Result}
    (exactCode : pathRun cfg im stop fuel pc state = some r)
    (s : MachineState) (hp : s.pc = pc) (hs : cleared s)
    (hob : ∀ o ∈ r.st.obl, o.holds s) : Steps im s r.steps r.cycles (r.toState s) := by
  have run := pathRun_sound cfg im stop s _ _ _ _ exactCode hob
  rw [state_eq s pc hp hs] at run
  exact run.1

end ShrincsGolfCandidate.BigRung.M.Lib.ZeroReset

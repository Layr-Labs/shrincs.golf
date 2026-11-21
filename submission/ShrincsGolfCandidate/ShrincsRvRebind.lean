import ShrincsGolfCandidate.ShrincsRvRelocate
/-! Reuse symbolic value proofs by substituting registers and constant memory reads. -/
namespace ShrincsGolfCandidate.ShrincsRvRebind
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsRelocatedReads (constantReads)

def rebind (regs : Reg → E) (mem : Word → E) : E → E
  | .c v => .c v
  | .reg .x0 => .c 0
  | .reg r => regs r
  | .ld (.c a) => mem a
  | .ld a => .ld a
  | .un op a => mkUn op (rebind regs mem a)
  | .bin op a b => mkBin op (rebind regs mem a) (rebind regs mem b)
  | .ite op x y a b => mkIte op (rebind regs mem x) (rebind regs mem y)
      (rebind regs mem a) (rebind regs mem b)

def view (regs : Reg → E) (mem : Word → E) (s : MachineState) : MachineState :=
  { s with regs := fun r => (regs r).eval s, mem := fun a => (mem a).eval s }

theorem view_mem (regs : Reg → E) (mem : Word → E) (s : MachineState) (a : Word) :
    (view regs mem s).getMem a = (mem a).eval s := rfl

theorem eval_rebind (regs : Reg → E) (mem : Word → E) (s : MachineState) (e : E)
    (h : constantReads e = true) :
    (rebind regs mem e).eval s = e.eval (view regs mem s) := by
  induction e with
  | c v => rfl
  | reg r => cases r <;> rfl
  | ld a ih => cases a <;> simp_all [constantReads, rebind, E.eval, view, MachineState.getMem]
  | un op a ih =>
    simp only [constantReads] at h
    simp only [rebind, mkUn_eval, E.eval, ih h]
  | bin op a b iha ihb =>
    simp only [constantReads, Bool.and_eq_true] at h
    simp only [rebind, mkBin_eval, E.eval, iha h.1, ihb h.2]
  | ite op x y a b ihx ihy iha ihb =>
    simp only [constantReads, Bool.and_eq_true] at h
    simp only [rebind, mkIte_eval, E.eval, ihx h.1.1.1, ihy h.1.1.2, iha h.1.2, ihb h.2]

end ShrincsGolfCandidate.ShrincsRvRebind
#print axioms ShrincsGolfCandidate.ShrincsRvRebind.eval_rebind

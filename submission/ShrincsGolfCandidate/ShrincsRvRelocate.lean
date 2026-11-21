import ShrincsGolfCandidate.ShrincsRelocatedReads

/-! Reuse symbolic value proofs after relocating constant memory addresses. -/
namespace ShrincsGolfCandidate.ShrincsRvRelocate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv

open ShrincsRelocatedReads (constantReads)

def remapLoads (f : Word → Word) : E → E
  | .c v => .c v
  | .reg r => .reg r
  | .ld (.c a) => .ld (.c (f a))
  | .ld a => .ld a
  | .un op a => .un op (remapLoads f a)
  | .bin op a b => .bin op (remapLoads f a) (remapLoads f b)
  | .ite op x y a b => .ite op (remapLoads f x) (remapLoads f y) (remapLoads f a) (remapLoads f b)

def view (f : Word → Word) (s : MachineState) : MachineState :=
  { s with mem := fun a => s.getMem (f a) }

@[simp] theorem view_reg (f : Word → Word) (s : MachineState) (r : Reg) :
    (view f s).getReg r = s.getReg r := rfl

@[simp] theorem view_mem (f : Word → Word) (s : MachineState) (a : Word) :
    (view f s).getMem a = s.getMem (f a) := rfl

theorem eval_remap (f : Word → Word) (s : MachineState) (e : E)
    (h : constantReads e = true) :
    (remapLoads f e).eval s = e.eval (view f s) := by
  induction e with
  | c v => rfl
  | reg r => rfl
  | ld a ih => cases a <;> simp_all [constantReads, remapLoads, E.eval]
  | un op a ih => simp only [constantReads] at h; simp only [remapLoads, E.eval, ih h]
  | bin op a b iha ihb =>
    simp only [constantReads, Bool.and_eq_true] at h
    simp only [remapLoads, E.eval, iha h.1, ihb h.2]
  | ite op x y a b ihx ihy iha ihb =>
    simp only [constantReads, Bool.and_eq_true] at h
    simp only [remapLoads, E.eval, ihx h.1.1.1, ihy h.1.1.2, iha h.1.2, ihb h.2]

end ShrincsGolfCandidate.ShrincsRvRelocate
#print axioms ShrincsGolfCandidate.ShrincsRvRelocate.eval_remap

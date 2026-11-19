import ShrincsGolfCandidate.ShrincsRv
/-! Relocating constant-address reads in symbolic expressions. -/
namespace ShrincsGolfCandidate.ShrincsRelocatedReads
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option maxHeartbeats 1000000

def constantReads : E → Bool
  | .c _ | .reg _ => true
  | .ld (.c _) => true
  | .ld _ => false
  | .un _ a => constantReads a
  | .bin _ a b => constantReads a && constantReads b
  | .ite _ x y a b => constantReads x && constantReads y && constantReads a && constantReads b

def relocate (offset : Word) : E → E
  | .c x => .c x
  | .reg r => .reg r
  | .ld (.c a) => .ld (.c (a+offset))
  | .ld a => .ld a
  | .un op a => .un op (relocate offset a)
  | .bin op a b => .bin op (relocate offset a) (relocate offset b)
  | .ite op x y a b => .ite op (relocate offset x) (relocate offset y)
      (relocate offset a) (relocate offset b)

def shifted (s : MachineState) (offset : Word) : MachineState :=
  { s with mem := fun addr => s.getMem (addr+offset) }

theorem relocate_eval (e : E) (s : MachineState) (offset : Word)
    (h : constantReads e = true) :
    (relocate offset e).eval s = e.eval (shifted s offset) := by
  induction e with
  | c x => rfl
  | reg r => rfl
  | ld a ih => cases a <;> simp_all [constantReads, relocate, E.eval, shifted, MachineState.getMem]
  | un op a ih => simp_all [constantReads, relocate, E.eval]
  | bin op a b iha ihb => simp_all [constantReads, relocate, E.eval]
  | ite op x y a b ihx ihy iha ihb => simp_all [constantReads, relocate, E.eval]
end ShrincsGolfCandidate.ShrincsRelocatedReads
#print axioms ShrincsGolfCandidate.ShrincsRelocatedReads.relocate_eval

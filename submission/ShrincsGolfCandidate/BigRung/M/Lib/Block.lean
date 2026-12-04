/-
M.Lib.Block (MLIB). The bridge between a generated path block (`shrincs_block seg := pathRun cfg image stop
fuel pc SymState.init`) and the image-independent block specifications that the shared routine contracts
of `M.Lib` / `M.Dig` are stated over.

Pattern. A shared routine `R` declares `R.Blocks image`: its entry address and one field per straight-line
segment, each saying "from any state at `entry + off`, exactly `k` steps and `c` cycles reach a state with
these registers and this memory" (plus fetch facts for the `ecall`, branch and return instructions). Its
contract `R.contract (B : R.Blocks image)` is proved ONCE from these fields. The generated files
`M/Lib/Blocks/<Image>.lean` (`calc/mlib/gen_lib.py`) instantiate `R.Blocks` for every image containing `R`:
the only place where code addresses appear.
-/
import ShrincsGolfCandidate.BigRung.Rv.Loop
import ShrincsGolfCandidate.BigRung.Rv.Hoare
import ShrincsGolfCandidate.BigRung.Rv.Words
import ShrincsGolfCandidate.ShrincsRvTactic

namespace ShrincsGolfCandidate.BigRung.M.Lib

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv

/-- A generated block from its start address, given its obligations. -/
theorem block {cfg : Config} {image : Image} {stop pc : Word} {fuel : ℕ} {r : Result}
    (h : pathRun cfg image stop fuel pc SymState.init = some r) (s : MachineState) (hpc : s.pc = pc)
    (hobl : ∀ o ∈ r.st.obl, o.holds s) :
    Steps image s r.steps r.cycles (r.toState s) ∧
      (r.stop = .ecall → fetch image (r.toState s) = some (.base .ECALL)) := by
  have := pathRun_sound cfg image stop s _ _ _ _ h hobl
  rw [← hpc, SymState.init_toState] at this
  exact ⟨this.1, this.2.2⟩

/-- The eight doublewords of the chain buffer CB. -/
def cbWords (s : MachineState) : List Word := s.readWords 0x80 8

theorem cbWords_eq (s : MachineState) : cbWords s =
    [s.getMem 0x80, s.getMem 0x88, s.getMem 0x90, s.getMem 0x98, s.getMem 0xa0, s.getMem 0xa8,
      s.getMem 0xb0, s.getMem 0xb8] := rfl

/-- `x + (-1)` on a nonzero doubleword is the predecessor. -/
theorem toNat_sub_one (x : Word) (h : x ≠ 0) : (x + 0xffffffffffffffff).toNat = x.toNat - 1 := by
  have hx : x.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
  have hlt := x.isLt
  rw [BitVec.toNat_add, show (0xffffffffffffffff : Word).toNat = 2 ^ 64 - 1 from rfl]
  omega

end ShrincsGolfCandidate.BigRung.M.Lib

#print axioms ShrincsGolfCandidate.BigRung.M.Lib.block

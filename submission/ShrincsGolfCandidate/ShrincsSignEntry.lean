import ShrincsGolfCandidate.ShrincsMachine
import ShrincsGolfCandidate.ShrincsRvTactic

/-! The signing entry reserves its frame and calls the top XMSS tree. -/
namespace ShrincsGolfCandidate.ShrincsSignEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def entry : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c 16777216) }
shrincs_block setup := pathRun {} ShrincsMachine.signImage 8512 30 4096 entry

theorem setup_steps (s : MachineState) :
    Steps ShrincsMachine.signImage (entry.toState s 4096) 22 22 (setup.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.signImage 8512 s _ _ _ _ setup
    (by simp [setup.res, Oblig.holds])).1

theorem setup_arguments (s : MachineState) :
    (setup.res.toState s).getReg .x10 = 4 ∧
    (setup.res.toState s).getReg .x11 = 0 ∧
    (setup.res.toState s).getReg .x12 = 9 ∧
    (setup.res.toState s).getReg .x13 = 0 ∧
    (setup.res.toState s).getReg .x2 = 16776128 ∧
    (setup.res.toState s).getReg .x1 = 4192 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem saved_return (s : MachineState) :
    (setup.res.toState s).getMem 16777208#64 = 4104 := rfl

theorem input_memory (s : MachineState) (addr : Word) (ha : addr.toNat < 16777112) :
    (setup.res.toState s).getMem addr = s.getMem addr := by
  have hn (n : Nat) (h : 16777112 ≤ n) (hn : n < 2^64) : addr ≠ BitVec.ofNat 64 n := by
    intro he
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this
    omega
  simp [Result.toState, SymState.toState, setup.res, memEval, MachineState.getMem, Addr.eval,
    hn 16777208 (by decide) (by decide), hn 16777200 (by decide) (by decide),
    hn 16777192 (by decide) (by decide), hn 16777184 (by decide) (by decide),
    hn 16777176 (by decide) (by decide), hn 16777168 (by decide) (by decide),
    hn 16777160 (by decide) (by decide), hn 16777152 (by decide) (by decide),
    hn 16777144 (by decide) (by decide), hn 16777136 (by decide) (by decide),
    hn 16777128 (by decide) (by decide), hn 16777120 (by decide) (by decide),
    hn 16777112 (by decide) (by decide)]

end ShrincsGolfCandidate.ShrincsSignEntry
#print axioms ShrincsGolfCandidate.ShrincsSignEntry.setup_steps
#print axioms ShrincsGolfCandidate.ShrincsSignEntry.input_memory

-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Signer.Engine
import ShrincsGolfCandidate.CamusA156.Scheme.Security.SecurityTransport
import ShrincsGolfCandidate.CamusA156.Scheme.Security.SignBasics
import ShrincsGolfCandidate.CamusA156.Signer.Shapes
import ShrincsGolfCandidate.CamusText.MathBlocks

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

namespace A156.Sign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv (execute_ordinary execute_hash)
open A156.Yukon (log log_map log_query log_pure log_bind)

open A156.Images A156.Assembly A156.Early.CoinsLift
open A156.Frozen (signFull)
open A156.Trace (play)
open A156.OracleCost (signBlocks)

attribute [local irreducible] play A156.Frozen.Wire.pack signFull Riscv.execute evalWithAnswerFn
  log A156.Paid.blocks
def first (im : Image) (sk : SecretKey) (m : Message) : MachineState :=
  initialState (candidate im) .sign (sk,m)

theorem first_pc (im : Image) (sk : SecretKey) (m : Message) :
    (first im sk m).pc = addr 0 := by
  simp only [first,initialState,inputBuffers,List.foldl_cons,List.foldl_nil,MachineState.pc_setReg,
    MachineState.pc_writeBytesAsWords]
  rfl

def result (s : MachineState) := if done s = .success then some (readBuffer s 80 2738) else none

def Actual (im : Image) (sk : SecretKey) (m : Message) (h : Hash) :=
  view im h (first im sk m) CYCLE_LIMIT

theorem observed (im : Image) (sk : SecretKey) (m : Message) (h : Hash) :
    let v := Actual im sk m h
    let r := evalWithAnswerFn h ((candidate im).run .sign (sk,m))
    r.cycles = v.cycles ∧ r.compressions = v.blocks ∧
    r.output = (if v.exit = .success then some (readBuffer v.state 80 2738) else none) ∧
    calls h (machinePrograms (candidate im) .sign (sk,m)) = v.calls := by
  dsimp only [Actual,first,view,machinePrograms]
  rw [calls_eq_log_length, log_map]
  unfold Submission.run
  rw [log_bind,evalWithAnswerFn_bind]
  simp only [log_pure,List.append_nil,evalWithAnswerFn_pure]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- The remaining obligation on the emitter involves no fuel parameter.
A full logical path can be proved for every input even if its price is high. -/
def Implements (im : Image) (body : Code) : Prop :=
  ∀ sk m h, ∃ t c,
    Runs h body (first im sk m) t 0 0 c (signBlocks sk m h)
      (play h (signFull A156.Frozen.Wire.pack sk m)).1.length ∧
    c ≤ overhead + fuelPrice * signBlocks sk m h ∧
    result t = (play h (signFull A156.Frozen.Wire.pack sk m)).2

theorem read_eq {s t : MachineState} (hm : s.mem = t.mem) :
    readBuffer s 80 2738 = readBuffer t 80 2738 := by
  simp only [readBuffer,MachineState.getByte,MachineState.getMem,hm]

end A156.Sign


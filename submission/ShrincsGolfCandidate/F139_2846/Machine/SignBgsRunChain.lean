import ShrincsGolfCandidate.F139_2846.Machine.SignChainLoop
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsSchedule

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunChain

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotValid SlotAt)
open ShrincsGolfCandidate.F139_2846.Machine.SignChainLoop (LoopState)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

abbrev guardStride : Word := 0x1000000#64
abbrev edgeStride : Word := 0x10000000#64

private theorem guard_step (r o l i : Nat) (hi : i < 32) :
    w0BgsGuard r o l i = w0BgsGuard r o l 0 + guardStride * BitVec.ofNat 64 i := by
  unfold w0BgsGuard
  rw [Nat.mod_eq_of_lt hi]
  change BitVec.ofNat 64 _ = BitVec.ofNat 64 _ + BitVec.ofNat 64 (2 ^ 24) * BitVec.ofNat 64 i
  rw [← BitVec.ofNat_mul, bv_ofNat_add]
  simp

private theorem edge_step (r o d i k : Nat) (hk : k < 32) :
    w0BgsEdge r o d i k = w0BgsEdge r o d i 0 + edgeStride * BitVec.ofNat 64 k := by
  unfold w0BgsEdge
  rw [Nat.mod_eq_of_lt hk]
  change BitVec.ofNat 64 _ = BitVec.ofNat 64 _ + BitVec.ofNat 64 (2 ^ 28) * BitVec.ofNat 64 k
  rw [← BitVec.ofNat_mul, bv_ofNat_add]
  simp

private theorem guard_small (r o l i : Nat) : (w0BgsGuard r o l i).toNat < 2 ^ 60 := by
  unfold w0BgsGuard
  have hr := Nat.mod_lt r (by decide : 0 < 16)
  have ho := Nat.mod_lt o (by decide : 0 < 256)
  have hl := Nat.mod_lt l (by decide : 0 < 16)
  have hi := Nat.mod_lt i (by decide : 0 < 32)
  rw [bv_ofNat_toNat_of_lt (by omega)]
  omega

private theorem edge_small (r o d i k : Nat) : (w0BgsEdge r o d i k).toNat < 2 ^ 60 := by
  unfold w0BgsEdge
  have hr := Nat.mod_lt r (by decide : 0 < 16)
  have ho := Nat.mod_lt o (by decide : 0 < 256)
  have hd := Nat.mod_lt d (by decide : 0 < 8)
  have hi := Nat.mod_lt i (by decide : 0 < 32)
  have hk := Nat.mod_lt k (by decide : 0 < 32)
  rw [bv_ofNat_toNat_of_lt (by omega)]
  omega

def ChainPost (s t : MachineState) (p : Word) (node : NodeC) (length : Nat) (c : ExecCost) : Prop :=
  t.pc = 0x32d8#64 ∧ SlotAt t p node ∧
  RegsPreserved SignChainLoop.clobbers s t ∧ MemEqOutside (SignChainLoop.workRanges p) s t ∧
  c = ⟨35 * length, 173 * length, length, length⟩

/-- Run the body of one addressed BGS guard-chain segment up to the
shared chain return block. -/
theorem guard_run (s : MachineState) (p ta : Word) (r o l start length : Nat) (node : NodeC)
    (hp : SlotValid p) (hstop : start + length ≤ 12)
    (hpc : s.pc = if length = 0 then 0x32d8#64 else 0x324c#64)
    (hin : LoopState s p (w0BgsGuard r o l start) guardStride ta (BitVec.ofNat 64 length) node) :
    SimRun signImage s (VerifyBgsRound.chain (fun i => reqBgsGuard r o l i ta) start node length)
      (35 * length) (fun t x c => ChainPost s t p x length c) := by
  refine SignChainLoop.loop p ta guardStride (w0BgsGuard r o l) length start node s hp
    (by omega) (fun i _ _ => guard_small r o l i) ?_ hpc hin
  intro i _ hi
  rw [guard_step r o l i (by omega), guard_step r o l (i + 1) (by omega), BitVec.add_assoc,
    ← bv_ofNat_add i 1, BitVec.mul_add]
  simp

/-- Run the body of one addressed BGS sibling-edge chain segment. -/
theorem edge_run (s : MachineState) (p ta : Word) (r o d i start length : Nat) (node : NodeC)
    (hp : SlotValid p) (hstop : start + length ≤ 12)
    (hpc : s.pc = if length = 0 then 0x32d8#64 else 0x324c#64)
    (hin : LoopState s p (w0BgsEdge r o d i start) edgeStride ta (BitVec.ofNat 64 length) node) :
    SimRun signImage s (VerifyBgsRound.chain (fun k => reqBgsEdge r o d i k ta) start node length)
      (35 * length) (fun t x c => ChainPost s t p x length c) := by
  refine SignChainLoop.loop p ta edgeStride (w0BgsEdge r o d i) length start node s hp
    (by omega) (fun k _ _ => edge_small r o d i k) ?_ hpc hin
  intro k _ hk
  rw [edge_step r o d i k (by omega), edge_step r o d i (k + 1) (by omega), BitVec.add_assoc,
    ← bv_ofNat_add k 1, BitVec.mul_add]
  simp

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunChain

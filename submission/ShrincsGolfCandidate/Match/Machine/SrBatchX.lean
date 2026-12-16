-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.Machine.SrBatchNeed

/-! Join and tip hash interfaces for the calls in SrAll. The packed
walk uses the full modulus and the scheduler in KeygenTopOk. -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

variable {image : Image} {b : Word} {T : Tab}

/-- Register contract shared by the tree-3 calls into the lazy walker. -/
def batchHashRegs : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

def JoinHashAt (image : Image) (b : Word) (T : Tab) (cost : Nat) : Prop :=
  TabOK T → ∀ (s : MachineState), s.pc = ad b 381 → Env T s →
    ∀ {i : Nat}, T.Nd i → i.log2 < 2 + T.extra → AtN T s i →
    ∀ {q : Node → Node → Query}, IsAsk q (T.hdJ i) T.x2 → ∀ {x y : Node} {pa pb : Nat},
    s.getReg .x10 = BitVec.ofNat 64 pa → s.getReg .x11 = BitVec.ofNat 64 pb →
    (pa % 8 = 0 ∧ 0x1060 ≤ pa ∧ pa + 16 ≤ T.F) →
    (pb % 8 = 0 ∧ 0x1060 ≤ pb ∧ pb + 16 ≤ T.F) → Val s pa x → Val s pb y →
    Amt image s (hQuery (q x y)) cost fun t a _ m => m = 1 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧ t.getReg .x12 = 0#64 ∧ RegsPreserved batchHashRegs s t ∧ MemEqOutside [(0x1000, 0x1060), (T.F + 120, T.F + 128)] s t

/-- Keygen enters the join directly. The signer may spend three more
cycles on the detour that distinguishes HT from F. -/
def BatchJoinHash (image : Image) (b : Word) : Prop := ∀ {T}, JoinHashAt image b T 50

theorem BatchJoinHash.bound (h : BatchJoinHash image b) : JoinHashAt image b T 53 := by
  intro ht s pc e i hi hd ha q hq x y pa pb h10 h11 hl hr vx vy
  exact (h ht s pc e hi hd ha hq h10 h11 hl hr vx vy).mono (by decide) fun _ _ _ _ _ a => a

end ShrincsGolfCandidate.S2769.Machine.Sr

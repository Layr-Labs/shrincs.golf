-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.Machine.SrLazyEnd
import ShrincsGolfCandidate.Match.Machine.SrBatchX
import ShrincsGolfCandidate.Match.Machine.SrRead
import ShrincsGolfCandidate.Match.Machine.SrSum

/-! A missing half-step produces no partners. The packed fallback uses
this result together with the modular prefix read from SrBatchNeed. -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

/-- The partners that `ms_read` finds. -/
theorem newP_read {β nl nr st : Nat} {X Y : List PEnt} (hl : nl ≤ X.length) (hr : nr ≤ Y.length) (h : st / 2 < if st % 2 = 0 then nl else nr) :
    newP (2 ^ β) (X.take nl) (Y.take nr) st = (inB β (if st % 2 = 0 then Y else X) (List.range (if st % 2 = 0 then min (st / 2) nr else min (st / 2 + 1) nl))
      (((if st % 2 = 0 then X else Y).getD (st / 2) default).v.toNat % 2 ^ β)).map fun k => if st % 2 = 0 then (st / 2, k) else (k, st / 2) :=
  newP_read_mod (m := 2 ^ β) hl hr h

theorem newP_skip {β nl nr st : Nat} {X Y : List PEnt} (h : ¬ st / 2 < if st % 2 = 0 then nl else nr) : newP β (X.take nl) (Y.take nr) st = [] := by
  unfold newP
  by_cases c : st % 2 = 0
  · simp only [if_pos c] at h ⊢
    rw [List.getElem?_eq_none (by rw [List.length_take]; omega)]
  · simp only [if_neg c] at h ⊢
    rw [List.getElem?_eq_none (by rw [List.length_take]; omega)]

/-- `m2_nonce`: the nonces that are left. -/
def BatchTipHash (image : Image) (b : Word) : Prop :=
  ∀ {T : Tab}, TabOK T → ∀ (s : MachineState), s.pc = ad b 396 → Env T s →
    ∀ {i n : Nat}, T.tip0 ≤ i → i < 2 * T.tip0 → i.log2 < 2 + T.extra → AtN T s i →
    s.getReg .x25 = BitVec.ofNat 64 n → ∀ {q : Node → Node → Query}, TipAsk T i n q →
    Amt image s (hQuery (q (T.inp i).1 (T.inp i).2)) 66 fun t a _ m =>
      m = 1 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧ t.getReg .x12 = 0#64 ∧ RegsPreserved batchHashRegs s t ∧
      MemEqOutside [(0x1000, 0x1060), (T.F + 120, T.F + 128)] s t

variable {image : Image} {b : Word}

/-- The physical mask walk needs the same conversion at every recursive join. -/
def MaskWalk (image : Image) (b : Word) : Prop :=
  SrAt image b → TipStmt image b → (∀ T, JoinAtWith (Z.maskMod T) image b T) →
    ∀ {cL : Nat}, cL ≤ cEnt + cHlf → BatchTopAt Z.maskMod image b cL (Wk.wT cL)

theorem maskWalk : MaskWalk image b :=
  @Wk.batchMask image b

end ShrincsGolfCandidate.S2769.Machine.Sr

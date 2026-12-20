-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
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

theorem newP_skip {β nl nr st : Nat} {X Y : List PEnt} (h : ¬ st / 2 < if st % 2 = 0 then nl else nr) : newP β (X.take nl) (Y.take nr) st = [] := by
  unfold newP
  by_cases c : st % 2 = 0
  · simp only [if_pos c] at h ⊢
    rw [List.getElem?_eq_none (by rw [List.length_take]; omega)]
  · simp only [if_neg c] at h ⊢
    rw [List.getElem?_eq_none (by rw [List.length_take]; omega)]

variable {image : Image} {b : Word}

end ShrincsGolfCandidate.S2769.Machine.Sr

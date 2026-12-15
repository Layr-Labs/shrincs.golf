import ShrincsGolfCandidate.Match.Machine.HtVerChains
import ShrincsGolfCandidate.Match.Machine.TreeLeafFrame

section
/-! # `ht_verify`: 3w radix check of the sibling leaf (PR 898: single leaf hash, `DBL = false` on all layers, shift 56) -/

namespace ShrincsGolfCandidate.S2769.Machine.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block radCheck := symRun { noAlias := true } (sl 54 3) (pcv 54) 60

/-! ### The range check of the sibling leaf (3 words, unconditional `>> 56` on `x16`) -/

theorem hi_ltk {V : Nat} (k : Nat) (h : V < 2 ^ 128) : (BitVec.ofNat 64 (V / 2 ^ 64) >>> k).ult 135#64 = decide (V < 135 * 2 ^ (64 + k)) := by
  rw [bv_shr_ofNat_eq _ _ (by omega), bv_ult_eq, bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)), show (135#64 : Word).toNat = 135 from rfl]
  refine decide_eq_decide.2 ?_
  rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity), pow_add]

/-- The 3-word radix check at `pcv 54`: checks `x16 >>> 56 < 135` (`V < LEAF_RADIX l`), preserving `x29`/`x30`. -/
theorem rad_stub {s : MachineState} {l V : Nat} (hl : l < 4) (hV : V < 2 ^ 128)
    (hpc : s.pc = pcv 54)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (V / 2 ^ 64)) :
    ∃ t, Steps verifyImage s 3 3 t ∧ t.pc = (if V < LEAF_RADIX l then pcv 57 else 0xffc#64) ∧
      RegsPreserved [.x6, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hs := stp radCheck (by decide) s hpc (by simp [Result.obligs, radCheck.res, Oblig.all])
  refine ⟨_, hs, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  have hrad : 135 * 2 ^ (64 + 56) = LEAF_RADIX l := by rw [leafRadix_eq]; rfl
  change (if (!BitVec.ult (s.getReg .x16 >>> 56) 135#64) = true then 0xffc#64 else pcv 57) = _
  rw [h16, hi_ltk 56 hV, hrad]
  by_cases h : V < LEAF_RADIX l <;> simp [h]

theorem dblN_le (l : Nat) : dblN l ≤ 1 := by unfold dblN; decide

end ShrincsGolfCandidate.S2769.Machine.HtVer
end

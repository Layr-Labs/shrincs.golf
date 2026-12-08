import ShrincsGolfCandidate.M167_2832.Machine.W2826Unrank
import ShrincsGolfCandidate.M167_2832.Machine.W2826Rodata
import ShrincsGolfCandidate.M167_2832.OccLocalWCut0
import ShrincsGolfCandidate.M167_2832.OccLocalWCutM
import ShrincsGolfCandidate.M167_2832.OccLocalWCutL

/-!
# `M167_2832` Weighted-Rank Search: Row Tables and Image Facts (`W2826Images.lean`)

The cumulative tables in RODATA (`DATA_BASE + 0x418`, 312 entries over `OccLocalWCut0.wt0`;
`DATA_BASE + 0x688`, 168 entries over `OccLocalWCutM.wtM`;
`DATA_BASE + 0x7d8`, 144 entries over `OccLocalWCutL.wtL`), and the per-image code facts of the
search wrapper: body at `0x28a4` (verify) / `0x3368` (sign) and its tail jump to `unrank_cw`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.W2826Images

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.W2826Search
open ShrincsGolfCandidate.M167_2832.Machine.W2826Rodata
open ShrincsGolfCandidate.M167_2832.Machine.W2826Unrank

set_option maxRecDepth 40000

/-- Cumulative weights: entry `k` of shape `sh`'s table (`sh = 0`: r0, `sh = 1`: mid, `sh = 2`: r11). -/
def wsCum (sh k : Nat) : Nat :=
  if sh = 0 then (OccLocalWCut0.wt0.take k).sum
  else if sh = 1 then (OccLocalWCutM.wtM.take k).sum
  else (OccLocalWCutL.wtL.take k).sum

theorem cum_table_0 : CumTableAt 0x418 311 (wsCum 0) := by
  unfold CumTableAt; decide +kernel

theorem cum_table_M : CumTableAt 0x688 167 (wsCum 1) := by
  unfold CumTableAt; decide +kernel

theorem cum_table_L : CumTableAt 0x7d8 143 (wsCum 2) := by
  unfold CumTableAt; decide +kernel

theorem wsTab_eq (sh : Nat) (hsh : sh < 3) :
    wsTab sh = DATA_BASE + BitVec.ofNat 64 (if sh = 0 then 0x418 else if sh = 1 then 0x688 else 0x7d8) := by
  rcases (show sh = 0 ∨ sh = 1 ∨ sh = 2 by omega) with rfl | rfl | rfl <;> decide

/-- The table facts consumed by `cwWSearch_spec` / `wUnrankCw_spec`. -/
theorem rodata_wsTab {s : MachineState} (h : RodataAt s) (sh : Nat) (hsh : sh < 3) :
    ∀ k ≤ wsN sh, (s.getHalfword (wsTab sh + BitVec.ofNat 64 (2 * k))).toNat = wsCum sh k := by
  intro k hk
  rw [wsTab_eq sh hsh, BitVec.add_assoc, bv_ofNat_add]
  rcases (show sh = 0 ∨ sh = 1 ∨ sh = 2 by omega) with rfl | rfl | rfl
  · exact RodataAt.cum h cum_table_0 (by decide) k hk
  · exact RodataAt.cum h cum_table_M (by decide) k hk
  · exact RodataAt.cum h cum_table_L (by decide) k hk

theorem wsCum_lt (sh : Nat) (hsh : sh < 3) : ∀ k ≤ wsN sh, wsCum sh k < 2 ^ 16 := by
  rcases (show sh = 0 ∨ sh = 1 ∨ sh = 2 by omega) with rfl | rfl | rfl <;> decide

theorem wsCum_zero (sh : Nat) : wsCum sh 0 = 0 := by unfold wsCum; split <;> (try split) <;> rfl

theorem wsCum_top (sh : Nat) (hsh : sh < 3) :
    wsCum sh (wsN sh) = (if sh = 0 then 512 else if sh = 1 then 2048 else 512) := by
  rcases (show sh = 0 ∨ sh = 1 ∨ sh = 2 by omega) with rfl | rfl | rfl <;> decide

/-! ### Image code facts -/

theorem codeAt_VF_wsearch_body : CodeAt verifyImage 0x1c18#64 CODE_cw_wsearch_body := by
  have h := CodeAt.sub codeAt_VF_cw_wsearch 0 25 (by decide)
  have he : (CODE_cw_wsearch_VF.drop 0).take 25 = CODE_cw_wsearch_body := by decide
  rw [he, show (0x1c18#64 : Word) + BitVec.ofNat 64 (4 * 0) = 0x1c18#64 from rfl] at h
  exact h

theorem codeAt_SG_wsearch_body : CodeAt signImage 0x3368#64 CODE_cw_wsearch_body := by
  have h := CodeAt.sub codeAt_SG_cw_wsearch 0 25 (by decide)
  have he : (CODE_cw_wsearch_SG.drop 0).take 25 = CODE_cw_wsearch_body := by decide
  rw [he, show (0x3368#64 : Word) + BitVec.ofNat 64 (4 * 0) = 0x3368#64 from rfl] at h
  exact h

theorem vf_wsearch_jmp : ∀ u : MachineState, u.pc = 0x1c18#64 + BitVec.ofNat 64 (4 * 25) →
    Steps verifyImage u 1 1 (u.setPC 0x1384#64) := by
  intro u hu
  have hf : fetch verifyImage u = some (.base (.JAL .x0 0x1ff708#21)) := by
    rw [CodeAt.fetch_at codeAt_VF_cw_wsearch 25 0xf08ff06f#32 rfl u hu]; rfl
  have hs := Steps.of_jal_zero hf
  rwa [hu, show (0x1c18#64 + BitVec.ofNat 64 (4 * 25)) + signExtend21 0x1ff708#21 = 0x1384#64 by decide] at hs

theorem sg_wsearch_jmp : ∀ u : MachineState, u.pc = 0x3368#64 + BitVec.ofNat 64 (4 * 25) →
    Steps signImage u 1 1 (u.setPC 0x19ec#64) := by
  intro u hu
  have hf : fetch signImage u = some (.base (.JAL .x0 0x1fe620#21)) := by
    rw [CodeAt.fetch_at codeAt_SG_cw_wsearch 25 0xe20fe06f#32 rfl u hu]; rfl
  have hs := Steps.of_jal_zero hf
  rwa [hu, show (0x3368#64 + BitVec.ofNat 64 (4 * 25)) + signExtend21 0x1fe620#21 = 0x19ec#64 by decide] at hs

/-- Base-relative forms for `VfBgsVerifyProof.bgsVerify_spec` (`CODE_bgs_verify` at `0x2074`). -/
theorem vf_ws_body : CodeAt verifyImage (0x2074#64 + 0xfffffffffffffba4#64) CODE_cw_wsearch_body := by
  rw [show (0x2074#64 : Word) + 0xfffffffffffffba4#64 = 0x1c18#64 from rfl]; exact codeAt_VF_wsearch_body

theorem vf_ws_jmp : ∀ u : MachineState, u.pc = (0x2074#64 + 0xfffffffffffffba4#64) + BitVec.ofNat 64 (4 * 25) →
    Steps verifyImage u 1 1 (u.setPC (0x2074#64 - 0xcf0#64)) := by
  intro u hu
  rw [show (0x2074#64 : Word) - 0xcf0#64 = 0x1384#64 from rfl]
  exact vf_wsearch_jmp u (by rw [hu]; rfl)

end ShrincsGolfCandidate.M167_2832.Machine.W2826Images

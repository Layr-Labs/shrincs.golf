import ShrincsGolfCandidate.M167_2832.Machine.W2826Unrank
import ShrincsGolfCandidate.M167_2832.Machine.W2826Rodata
import ShrincsGolfCandidate.M167_2832.OccLocalWCut0
import ShrincsGolfCandidate.M167_2832.OccLocalWCutM

/-!
# `M167_2832` Weighted-Rank Search: Row Tables and Image Facts (`W2826Images.lean`)

The cumulative tables in RODATA (`DATA_BASE + 0x410`, 403 entries over `OccLocalWCut0.wt0`;
`DATA_BASE + 0x736`, 212 searchable entries over `OccLocalWCutM.wtM`), and the per-image code facts of the
search wrapper: body at `0x2740` (verify) / `0x31b0` (sign) and its tail jump to `unrank_cw`.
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

/-- Cumulative weights: entry `k` of shape `sh`'s table (`sh = 0`: round 0, `sh = 1`: middle rounds). -/
def wsCum (sh k : Nat) : Nat :=
  if sh = 0 then (OccLocalWCut0.wt0.take k).sum else (OccLocalWCutM.wtM.take k).sum

theorem cum_table_0 : CumTableAt 0x410 402 (wsCum 0) := by
  unfold CumTableAt; decide +kernel

theorem cum_table_M : CumTableAt 0x736 211 (wsCum 1) := by
  unfold CumTableAt; decide +kernel

theorem wsTab_eq (sh : Nat) (hsh : sh < 2) :
    wsTab sh = DATA_BASE + BitVec.ofNat 64 (if sh = 0 then 0x410 else 0x736) := by
  rcases (show sh = 0 ∨ sh = 1 by omega) with rfl | rfl <;> decide

/-- The table facts consumed by `cwWSearch_spec` / `wUnrankCw_spec`. -/
theorem rodata_wsTab {s : MachineState} (h : RodataAt s) (sh : Nat) (hsh : sh < 2) :
    ∀ k < wsN sh, (s.getHalfword (wsTab sh + BitVec.ofNat 64 (2 * k))).toNat = wsCum sh k := by
  intro k hk
  rw [wsTab_eq sh hsh, BitVec.add_assoc, bv_ofNat_add]
  rcases (show sh = 0 ∨ sh = 1 by omega) with rfl | rfl
  · exact RodataAt.cum h cum_table_0 (by decide) k (Nat.le_of_lt hk)
  · exact RodataAt.cum h cum_table_M (by decide) k (Nat.le_of_lt_succ hk)

theorem wsCum_lt (sh : Nat) (hsh : sh < 2) : ∀ k ≤ wsN sh, wsCum sh k < 2 ^ 16 := by
  rcases (show sh = 0 ∨ sh = 1 by omega) with rfl | rfl <;> decide

theorem wsCum_zero (sh : Nat) : wsCum sh 0 = 0 := by unfold wsCum; split <;> rfl

theorem wsCum_top (sh : Nat) (hsh : sh < 2) : wsCum sh (wsN sh) = (if sh = 0 then 512 else 2000) := by
  rcases (show sh = 0 ∨ sh = 1 by omega) with rfl | rfl <;> decide

/-! ### Image code facts -/

theorem codeAt_VF_wsearch_body : CodeAt verifyImage 0x2740#64 CODE_cw_wsearch_body := by
  have h := CodeAt.sub codeAt_VF_cw_wsearch 0 23 (by decide)
  have he : (CODE_cw_wsearch_VF.drop 0).take 23 = CODE_cw_wsearch_body := by decide
  rw [he, show (0x2740#64 : Word) + BitVec.ofNat 64 (4 * 0) = 0x2740#64 from rfl] at h
  exact h

theorem codeAt_SG_wsearch_body : CodeAt signImage 0x31b0#64 CODE_cw_wsearch_body := by
  have h := CodeAt.sub codeAt_SG_cw_wsearch 0 23 (by decide)
  have he : (CODE_cw_wsearch_SG.drop 0).take 23 = CODE_cw_wsearch_body := by decide
  rw [he, show (0x31b0#64 : Word) + BitVec.ofNat 64 (4 * 0) = 0x31b0#64 from rfl] at h
  exact h

theorem vf_wsearch_jmp : ∀ u : MachineState, u.pc = 0x2740#64 + BitVec.ofNat 64 (4 * 23) →
    Steps verifyImage u 1 1 (u.setPC 0x1354#64) := by
  intro u hu
  have hf : fetch verifyImage u = some (.base (.JAL .x0 0x1febb8#21)) := by
    rw [CodeAt.fetch_at codeAt_VF_cw_wsearch 23 0xbb9fe06f#32 rfl u hu]; rfl
  have hs := Steps.of_jal_zero hf
  rwa [hu, show (0x2740#64 + BitVec.ofNat 64 (4 * 23)) + signExtend21 0x1febb8#21 = 0x1354#64 by decide] at hs

theorem sg_wsearch_jmp : ∀ u : MachineState, u.pc = 0x31b0#64 + BitVec.ofNat 64 (4 * 23) →
    Steps signImage u 1 1 (u.setPC 0x1908#64) := by
  intro u hu
  have hf : fetch signImage u = some (.base (.JAL .x0 0x1fe6fc#21)) := by
    rw [CodeAt.fetch_at codeAt_SG_cw_wsearch 23 0xefcfe06f#32 rfl u hu]; rfl
  have hs := Steps.of_jal_zero hf
  rwa [hu, show (0x31b0#64 + BitVec.ofNat 64 (4 * 23)) + signExtend21 0x1fe6fc#21 = 0x1908#64 by decide] at hs

/-- Base-relative forms for `VfBgsVerifyProof.bgsVerify_spec` (`CODE_bgs_verify` at `0x1f94`). -/
theorem vf_ws_body : CodeAt verifyImage (0x1f94#64 + 0x7ac#64) CODE_cw_wsearch_body := by
  rw [show (0x1f94#64 : Word) + 0x7ac#64 = 0x2740#64 from rfl]; exact codeAt_VF_wsearch_body

theorem vf_ws_jmp : ∀ u : MachineState, u.pc = (0x1f94#64 + 0x7ac#64) + BitVec.ofNat 64 (4 * 23) →
    Steps verifyImage u 1 1 (u.setPC (0x1f94#64 - 0xc40#64)) := by
  intro u hu
  rw [show (0x1f94#64 : Word) - 0xc40#64 = 0x1354#64 from rfl]
  exact vf_wsearch_jmp u (by rw [hu]; rfl)

end ShrincsGolfCandidate.M167_2832.Machine.W2826Images

import ShrincsGolfCandidate.Bgs4.Machine.SignHt
import ShrincsGolfCandidate.Bgs4.Machine.SignTrial

/-!
# Gate carry, stage 2 (U-T): the hypertree-phase interface (`GcHtIface.lean`)

`SignTrial.HtSpecHyp` is what `SignTrial` / `SignProofG` consume from the hypertree phase of the gate-carry signer:
from sign word `227` (`pc = 0x138c`) with the signer statics, the top table in `TBL` (`GcTable.TblAt`), `tp = pos` and
the merged forest children in `CHILD`, the machine lockstep-simulates `Scheme.signHtLoopEG skSeed tbl` and ends at
`memo_reject` (a layer's counter range is exhausted) or at `call pack_sig` (`0x14c0`, with the HT nodes in `NARR` and
the full counters in `CTRS[1..4]`), keeping `KeepRegion` (which includes `TBL`). Stage 2 (U-T): each layer searches
for an `H_wots` answer whose carry equals `htTgt` (read from `TBL` by `gtgt`), then unranks the codeword
(`wots_unrank`); `HT2` and the WOTS DP tables come from `SignStatic.ht2` / `SignStatic.wdp`.

`htSpecHyp` discharges it with `SignHt.ht_specG` at the gate-carry constants `HT_STEPS_G` / `HT_CYCLES_G` /
`HT_FAIL_CYCLES_G` (layer `3` = the `gtree` auth copy from `TBL` + one `leafSkipM` leaf, `gl3`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.GcHtIface

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.SignStart
open ShrincsGolfCandidate.Bgs4.Machine.SignTrial

/-- `KeepRegion` (`RSTATE`, memo, `NARR` slots outside the HT ones, `TBL`) is disjoint from the HT footprint. -/
theorem keep_outside_htMem (a : Word) (h : KeepRegion a) :
    ∀ rng ∈ SignHt.htMem, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
  intro rng hr
  simp only [SignHt.htMem, SignHt.narrRng, SEL_LO, List.mem_cons, List.mem_nil_iff, or_false] at hr
  unfold KeepRegion at h
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)

/-- **The hypertree hypothesis of the gate-carry signer**, discharged by `SignHt.ht_specG`. -/
theorem htSpecHyp (sk : SecretKey) (msg : Message) :
    HtSpecHyp sk msg SignHt.HT_STEPS_G SignHt.HT_CYCLES_G SignHt.HT_FAIL_CYCLES_G := by
  intro s pos cur tbl hpc hstat htbl htp hpos hch
  refine (SignHt.ht_specG sk msg pos cur tbl hpos s hpc hstat htbl htp hch).conseq le_rfl ?_
  rintro t res c ⟨⟨hstat', hmem, _, hres⟩, hcs, hcc⟩ _
  refine ⟨?_, hstat', fun a ha => hmem a (keep_outside_htMem a ha), hcs, hcc⟩
  rcases res with l | ⟨s1s, oths, auths, ctrs⟩
  · exact hres
  · obtain ⟨hpc', h1, h2, h3, h4, hs1, hoth, hauth, hctr⟩ := hres
    exact ⟨hpc', ⟨⟨h1, h2, h3, h4⟩, hs1, hoth, hauth, fun l hl => by rw [SignHt.ctrs_cell l]; exact hctr l hl⟩⟩

/-! ### The stage-2 HT constants (values: `HT_STEPS_G = 403,933,079`, `HT_CYCLES_G = 1,624,312,167`,
`HT_FAIL_CYCLES_G = 1,623,993,530`; stage 1: `2,345,494,331` / `3,884,780,363` / `3,884,466,123`) fit `SignProofG`'s
reference budget (`HS, HC, HCF ≤ 3,890,000,000`). -/

theorem ht_steps_le : SignHt.HT_STEPS_G ≤ 3890000000 := by decide
theorem ht_cycles_le : SignHt.HT_CYCLES_G ≤ 3890000000 := by decide
theorem ht_fail_cycles_le : SignHt.HT_FAIL_CYCLES_G ≤ 3890000000 := by decide

theorem ht_steps_eq : SignHt.HT_STEPS_G = 403933079 := by decide
theorem ht_cycles_eq : SignHt.HT_CYCLES_G = 1624312167 := by decide
theorem ht_fail_cycles_eq : SignHt.HT_FAIL_CYCLES_G = 1623993530 := by decide

end ShrincsGolfCandidate.Bgs4.Machine.GcHtIface

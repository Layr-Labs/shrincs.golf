import ShrincsGolfCandidate.Match.Machine.SgVmSpec
import ShrincsGolfCandidate.Match.Machine.SrSite

set_option compiler.extract_closed false
set_option maxRecDepth 8000

/-!
# The sign search site inside `emuSignImage` (unit D, PR 898 port)

`SrSite` fixes the sign site words (`sgFix`, `sgPad`, `sgFew`, `sgHtip`, `sgPadCode`, `sgFewCode`, `sgPatch`,
`sgHjoin`, `sgTwins`) without importing the VM image. This file checks them against `natSgCode` and gives the
`CodeAt emuSignImage` facts that `SrAtSign emuSignImage sgB` needs (SRCH units assemble the structure).
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine
open ShrincsGolfCandidate.S2769.Machine.SgVm

theorem sgB_eq : sgB = NAT_PC_ms_search := rfl
theorem sgFix_eq : sgFix = NAT_PC_ms_fix := rfl
theorem sgPad_eq : sgPad = NAT_PC_SG_tip_pad := rfl
theorem sgFew_eq : sgFew = NAT_PC_SG_ms_f := rfl

theorem sgPadCode_eq : sgPadCode = NAT_CODE_SG_tip_pad := by decide +kernel
theorem sgFewCode_eq : sgFewCode = NAT_CODE_SG_ms_f := by decide +kernel
theorem sgHtip_eq : sgHtip = NAT_CODE_ms_htip := by decide +kernel
theorem sgHjoin_eq : sgHjoin = NAT_CODE_ms_hjoin := by decide +kernel

theorem codeAt_sgFix : CodeAt emuSignImage sgFix CODE_ms_fix := codeAt_NAT_ms_fix
theorem codeAt_sgPad : CodeAt emuSignImage sgPad sgPadCode := sgPadCode_eq ▸ codeAt_NAT_SG_tip_pad
theorem codeAt_sgFew : CodeAt emuSignImage sgFew sgFewCode := sgFewCode_eq ▸ codeAt_NAT_SG_ms_f
/-- `ms_htip` sits at word 396 of the site (`ad sgB 396`). -/
theorem codeAt_sgHtip : CodeAt emuSignImage (sgB + BitVec.ofNat 64 (4 * 396)) sgHtip := by
  have h : sgB + BitVec.ofNat 64 (4 * 396) = NAT_PC_ms_htip := by decide
  rw [h, sgHtip_eq]; exact codeAt_NAT_ms_htip
/-- `ms_hjoin` at word 381 of the site. -/
theorem codeAt_sgHjoin : CodeAt emuSignImage (sgB + BitVec.ofNat 64 (4 * 381)) sgHjoin := by
  have h : sgB + BitVec.ofNat 64 (4 * 381) = NAT_PC_ms_hjoin := by decide
  rw [h, sgHjoin_eq]; exact codeAt_NAT_ms_hjoin
/-- The first six words of `ms_twins` (word 495 of the site); our golfed twins body follows. -/
theorem codeAt_sgTwins6 : CodeAt emuSignImage (sgB + BitVec.ofNat 64 (4 * 495)) (sgTwins.take 6) := by
  have h : sgB + BitVec.ofNat 64 (4 * 495) = NAT_PC_ms_twins := by decide
  have e : sgTwins.take 6 = (NAT_CODE_shortTwins.drop 0).take 6 := by decide +kernel
  have c := CodeAt.sub codeAt_NAT_ms_twins 0 6 (by decide)
  rw [show NAT_PC_ms_twins + BitVec.ofNat 64 (4 * 0) = NAT_PC_ms_twins from by decide] at c
  rw [h, e]; exact c
/-- Search words 39..345 (`SearchAt emuSignImage sgB sgSearch`, by `SearchAt.of_body`). -/
theorem codeAt_sgSearch_body : CodeAt emuSignImage (sgB + BitVec.ofNat 64 (4 * 39)) ((sgSearch.drop 39).take 307) := by
  have e : (sgSearch.drop 39).take 307 = (NAT_CODE_ms_search.drop 39).take 307 := by decide +kernel
  rw [e]; exact CodeAt.sub codeAt_NAT_ms_search 39 307 (by decide)
/-- The search prologue (words 0..100 of `NAT_CODE_ms_search`, our frame) is not `CODE_ms_search`'s: only the body is
shared with keygen. -/
theorem codeAt_sgSearch_full : CodeAt emuSignImage sgB NAT_CODE_ms_search := codeAt_NAT_ms_search

end ShrincsGolfCandidate.S2769.Machine.Sr

import ShrincsGolfCandidate.Bgs4.Machine.GcTableCore

/-!
# Gate carry (`S = 2,881 B`): the top-table build proof (`GcTableProof.lean`)

`tableBuild_spec : TableBuildHyp skSeed TTAB_STEPS TTAB_CYCLES`: the sign-image routine `ttab` (sign words
`1606..1673`, pc `0x2918`; leaf mini-call `gleaft` at `1674..1682`, pc `0x2a28`; hook `jal ttab` at word `30`)
lockstep-simulates `Scheme.topTableM`. The proof is `GcTableCore.tableBuild_of` on `signImage`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.GcTableProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.BuildTree
open ShrincsGolfCandidate.Bgs4.Machine.GcTable

set_option maxRecDepth 8000 in
private theorem ttLit_take_eq : (signImage.code.drop ((TT.toNat - 0x1000) / 4)).take ttLit.length = ttLit := by
  change (signCode.drop 1488).take 68 = ttLit
  rfl

set_option maxRecDepth 8000 in
private theorem glLit_take_eq : (signImage.code.drop ((GLB.toNat - 0x1000) / 4)).take glLit.length = glLit := by
  change (signCode.drop 1556).take 9 = glLit
  rfl

set_option maxRecDepth 8000 in
private theorem call_take_eq :
    (signImage.code.drop (((0x1074#64 : Word).toNat - 0x1000) / 4)).take [ttCallWord].length = [ttCallWord] := by
  change (signCode.drop 29).take 1 = [ttCallWord]
  rfl

theorem codeAt_tt : CodeAt signImage TT ttLit := CodeAt.of_take (by decide) (by decide) (by decide) ttLit_take_eq
theorem codeAt_gl : CodeAt signImage GLB glLit := CodeAt.of_take (by decide) (by decide) (by decide) glLit_take_eq
theorem codeAt_call : CodeAt signImage 0x1074#64 [ttCallWord] :=
  CodeAt.of_take (by decide) (by decide) (by decide) call_take_eq

/-- `signImage` carries the table-build code. -/
theorem ttCode_sign : TtCode signImage := ⟨htBuildTreeLayout_sign, codeAt_tt, codeAt_gl, codeAt_call⟩

/-- **The table-build interface, discharged.** -/
theorem tableBuild_spec (skSeed : BitVec 128) : TableBuildHyp skSeed TTAB_STEPS TTAB_CYCLES :=
  fun s hpc hsp hsk hhp => tableBuild_of ttCode_sign skSeed s hpc hsp hsk hhp

end ShrincsGolfCandidate.Bgs4.Machine.GcTableProof

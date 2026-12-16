-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldCoef

/-! # Lane F: `coefs` and `poly_at` -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-- `coefs`: PRF answers of group `g`, then their base-`legacyFieldModulus` digits (long division by `mulmod` with x = 2^32). -/
theorem coefs_spec {image : Image} {b : Word} (hF : FieldAt image b) (s : MachineState) (hpc : s.pc = b + FIELD_coefs)
    (seed : BitVec 128) (l tree g : Nat) (dst : Word) (hl : l < 4) (hg : g < legacyNGrps l) (hdst : CBuf dst)
    (hsp : StackOK s 80) (hseed : SkSeedInMem s seed)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = BitVec.ofNat 64 g)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 (htN l)) (ha4 : s.getReg .x14 = dst) :
    SimRun image s (legacyCoefsM seed l tree g) 210000 (fun t cs c =>
      Ret s t callerClob [(0x1000, 0x1040), (0x4000, 0x41a0), (dst.toNat, dst.toNat + 808), stk s 80] ∧
      CoefAt t dst cs ∧ cs.length = legacyGrpCoefs l g ∧ Cost c 210000 13) := by
  exact FieldRun.coefs_run hF.mulmod hF.coefs rfl s hpc seed l tree g dst hl hg hdst hsp hseed ha0 ha1 ha2 ha3 ha4

/-- `poly_at`: Horner from the last coefficient. -/
theorem polyAt_spec {image : Image} {b : Word} (hF : FieldAt image b) (s : MachineState) (hpc : s.pc = b + FIELD_poly_at)
    (x : Nat) (a : Word) (cs : List Nat) (hx : x < 2 ^ 32) (ha : CBuf a) (hcs : CoefAt s a cs)
    (hsp : StackOK s 32) (ha0 : s.getReg .x10 = BitVec.ofNat 64 x) (ha1 : s.getReg .x11 = a) :
    ∃ t k cyc, k ≤ 1420 ∧ cyc ≤ 2020 ∧ Steps image s k cyc t ∧ NodeRegs t .x10 .x11 .x12 (BitVec.ofNat 129 (legacyPolyAt x cs)) ∧
      Ret s t callerClob [stk s 32] := by
  exact FieldRun.polyAt_run hF.mulmod hF.poly_at rfl s hpc x a cs hx ha hcs hsp ha0 ha1

end ShrincsGolfCandidate.S2769.Machine

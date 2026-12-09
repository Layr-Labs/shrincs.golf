import ShrincsGolfCandidate.Match.Machine.Rod

/-!
# Statements of the routines that the main program calls

`VerifyTop` takes these as hypotheses, so that the routines can be proved apart. Each is one theorem in the end:
`UnpackSpec` in `Unpack.lean`, `HtSpec` in `HtVer.lean`, `PathSpec` in `PathSlots.lean`.
-/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

/-- `unpack_sig`. The signature itself (bytes 80 to 2845) is not changed. A rejected one ends at the failing exit of `vf_start`. -/
def UnpackSpec : Prop :=
  ∀ (s : MachineState) (sig : Sig), s.pc = VF_PC_unpack_sig → RodataAt s → readBuffer s 80 S_BYTES = sig → StackOK s 80 → (s.getReg .x2).toNat ≤ RODATA_LO →
    ∃ t k cyc, k ≤ 58000 ∧ cyc ≤ 58000 ∧ Steps verifyImage s k cyc t ∧
      match decodeSig sig with
      | none => t.pc = 0x1108#64
      | some p => (t.pc = 0x1004#64 ∧ RegsPreserved allClob s t ∧ MemEqOutside [(0x1060, 0x10e0), (0x1800, 0x30a0), stk s 80] s t) ∧ SigInMem t p

/-- `path_slots`: the 36 path nodes. No stream bit is unused, so it has nothing to answer: `padOK` always holds. -/
def PathSpec : Prop :=
  ∀ (s : MachineState) (sig : Sig) (p : ParsedSig) (gd : GoodDigest), s.pc = VF_PC_path_slots → RodataAt s → readBuffer s 80 S_BYTES = sig → decodeSig sig = some p →
    SigInMem s p → DigestInMem s gd →
    ∃ t k cyc, k ≤ 1700 ∧ cyc ≤ 1700 ∧ Steps verifyImage s k cyc t ∧ Ret s t leafClob [(0x30a0, 0x3520)] ∧ padOK gd.pos p = true ∧ SlotsInMem t gd.pos p

end ShrincsGolfCandidate.S2769.Machine

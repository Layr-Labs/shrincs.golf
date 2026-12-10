import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.HtSignNum

/-! # Code blocks of `ht_sign` -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-! ### Blocks of `ht_sign` at their place in the sign program -/

/-- Address of instruction `i` of `ht_sign`. -/
abbrev hsP (i : Nat) : Word := SG_PC_ht_sign + BitVec.ofNat 64 (4 * i)
abbrev hsC (i n : Nat) : List (BitVec 32) := (CODE_ht_sign.drop i).take n

theorem hs_steps (i n : Nat) {r : Result} (h : symRun {} (hsC i n) (hsP i) 60 = some r) (hin : i + n ≤ CODE_ht_sign.length) (s : MachineState)
    (hpc : s.pc = hsP i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_SG_ht_sign i n hin) s hpc ho

/-- Address of instruction `i` of `hs_sib0` (the sibling leaf of layer 0, after `hs_pre0`). -/
abbrev sbP (i : Nat) : Word := SG_PC_hs_sib0 + BitVec.ofNat 64 (4 * i)
abbrev sbC (i n : Nat) : List (BitVec 32) := (CODE_hs_sib0.drop i).take n

theorem sb_steps (i n : Nat) {r : Result} (h : symRun {} (sbC i n) (sbP i) 60 = some r) (hin : i + n ≤ CODE_hs_sib0.length) (s : MachineState)
    (hpc : s.pc = sbP i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_SG_hs_sib0 i n hin) s hpc ho

end ShrincsGolfCandidate.S2769.Machine.HtS

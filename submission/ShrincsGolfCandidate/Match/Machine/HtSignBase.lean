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

/-- Instruction index in R3 `CODE_ht_sign`. -/
def hsIdx (i : Nat) : Nat :=
  if i < 59 then i
  else if i < 86 then i - 12
  else if i < 125 then i - 26
  else i - 36

/-- Address of instruction `i` of `ht_sign` (split around inline `CODE_ht_open3` at `hsIdx = 132`). -/
abbrev hsP (i : Nat) : Word :=
  if hsIdx i < 132 then SG_PC_ht_sign_0 + BitVec.ofNat 64 (4 * hsIdx i)
  else SG_PC_ht_sign_1 + BitVec.ofNat 64 (4 * (hsIdx i - 133))
abbrev hsC (i n : Nat) : List (BitVec 32) := (CODE_ht_sign.drop (hsIdx i)).take n

theorem hsSub (i n : Nat) (hin : (hsIdx i < 132 ∧ hsIdx i + n ≤ 132) ∨ (133 ≤ hsIdx i ∧ hsIdx i + n ≤ CODE_ht_sign.length)) :
    CodeAt signImage (hsP i) (hsC i n) := by
  have hlen : CODE_ht_sign.length = 140 := rfl
  rcases hin with ⟨hlt, h0⟩ | ⟨h1, h2⟩
  · rw [show hsP i = SG_PC_ht_sign_0 + BitVec.ofNat 64 (4 * hsIdx i) by simp only [hsP, if_pos hlt]]
    have hsub := CodeAt.sub codeAt_SG_ht_sign_0 (hsIdx i) n (by simp only [List.length_take]; omega)
    have hlist : ((CODE_ht_sign.take 132).drop (hsIdx i)).take n = hsC i n := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    rwa [hlist] at hsub
  · have hge : ¬ (hsIdx i < 132) := by omega
    rw [show hsP i = SG_PC_ht_sign_1 + BitVec.ofNat 64 (4 * (hsIdx i - 133)) by simp only [hsP, if_neg hge]]
    have hsub := CodeAt.sub codeAt_SG_ht_sign_1 (hsIdx i - 133) n (by simp only [List.length_drop]; omega)
    have hlist : ((CODE_ht_sign.drop 133).drop (hsIdx i - 133)).take n = hsC i n := by
      rw [List.drop_drop, show 133 + (hsIdx i - 133) = hsIdx i by omega]
    rwa [hlist] at hsub

theorem hs_steps (i n : Nat) {r : Result} (h : symRun {} (hsC i n) (hsP i) 60 = some r)
    (hin : (hsIdx i < 132 ∧ hsIdx i + n ≤ 132) ∨ (133 ≤ hsIdx i ∧ hsIdx i + n ≤ CODE_ht_sign.length)) (s : MachineState)
    (hpc : s.pc = hsP i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (hsSub i n hin) s hpc ho

end ShrincsGolfCandidate.S2769.Machine.HtS

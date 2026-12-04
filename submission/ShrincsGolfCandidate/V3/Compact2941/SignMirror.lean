import ShrincsGolfCandidate.V3.Compact2941.PrefixMirror
import ShrincsGolfCandidate.V3.Compact2941.SignImage
import ShrincsGolfCandidate.V3.SignCommon

namespace ShrincsGolfCandidate.V3.Compact2941.SignMirror
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Rv RvCommon PrefixMirror SignCommon

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
def straight : Micro → Bool
  | .alu .. | .load .. | .store .. => true
  | _ => false

private theorem straight_step {s t : MachineState} {m : Micro} (st : straight m = true)
    (hs : m.exec s = some t) : t.pc = s.pc + 4 := by
  cases m with
  | alu rd op a b => exact congrArg MachineState.pc (Option.some.inj hs).symm
  | load _ _ _ _ | store _ _ _ _ =>
    simp only [Micro.exec] at hs
    split at hs
    · exact congrArg MachineState.pc (Option.some.inj hs).symm
    · contradiction
  | branch _ _ _ _ | jal _ _ | jalr _ _ _ => contradiction

private def tailWord (w : BitVec 32) : Bool :=
  match decodeInstruction w with
  | some i => isEcall i || (classify i).any straight
  | none => false

private theorem tail_words : (LongImages.signImage.code.drop 1148).all tailWord = true := by decide +kernel
private theorem code_length : LongImages.signImage.code.length = 1191 := by decide +kernel
private theorem prefix_words : LongImages.signImage.code.take 1148 = SignImage.image.code.take 1148 := by
  decide +kernel

private theorem sharedFetch {s : MachineState} {i : Instruction} (pc : s.pc.toNat < 0x21f0)
    (hf : fetch LongImages.signImage s = some i) : fetch SignImage.image s = some i := by
  unfold fetch at hf ⊢
  split at hf
  · rename_i ha
    rw [if_pos ha]
    let j := (s.pc.toNat-0x1000)/4
    have hj : j < 1148 := by dsimp [j]; omega
    have eq := congrArg (fun xs : List (BitVec 32) => xs[j]?) prefix_words
    simp only [List.getElem?_take_of_lt hj] at eq
    rw [← eq]
    exact hf
  · contradiction

private theorem tail_fetch {s : MachineState} {i : Instruction} (pc : 0x21f0 ≤ s.pc.toNat)
    (hf : fetch LongImages.signImage s = some i) :
    s.pc.toNat < 0x229c ∧ (i = .base .ECALL ∨ ∃ m, classify i = some m ∧ straight m = true) := by
  unfold fetch at hf
  split at hf
  · rename_i ha
    split at hf
    · rename_i w hw
      let j := (s.pc.toNat - 0x1000) / 4
      have hj : 1148 ≤ j := by dsimp [j]; omega
      have high : j < 1191 := by
        rw [← code_length]
        exact (List.getElem?_eq_some_iff.mp hw).1
      have mem : w ∈ LongImages.signImage.code.drop 1148 := by
        apply List.mem_of_getElem? (i := j-1148)
        rw [List.getElem?_drop, Nat.add_sub_of_le hj]
        exact hw
      have te := List.all_eq_true.mp tail_words w mem
      refine ⟨by dsimp [j] at high; omega, ?_⟩
      rw [tailWord, hf] at te
      rcases Bool.or_eq_true_iff.mp te with he | hm
      · exact Or.inl (isEcall_eq he)
      · exact Or.inr (by simpa only [Option.any_eq_true] using hm)
    · contradiction
  · contradiction

private theorem forward {h : Hash} {s t : MachineState} {cy bl ca}
    (go : Next LongImages.signImage h s t cy bl ca) (pc : 0x21f0 ≤ s.pc.toNat) : 0x21f0 < t.pc.toNat := by
  have nextpc (ub : s.pc.toNat < 0x229c) : 0x21f0 < (s.pc+4).toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change s.pc.toNat+4 < 2^64; omega)]
    change 0x21f0 < s.pc.toNat+4
    omega
  cases go with
  | ordinary hf hs =>
    obtain ⟨ub, rest⟩ := tail_fetch pc hf
    rcases rest with rfl | ⟨m,hm,st⟩
    · exact (ordinaryStep_ne_ecall hs rfl).elim
    · rw [classify_sound hm s] at hs
      rw [straight_step st hs]
      exact nextpc ub
  | hash hf _ _ => exact nextpc (tail_fetch pc hf).1

theorem segment {h : Hash} {s t : MachineState} {c : Cost} (donor : Segment h s t c)
    (pc : t.pc.toNat ≤ 0x21f0) (fuel : Nat) :
    evalWithAnswerFn h (execute SignImage.image (fuel+c.steps) s) =
      (evalWithAnswerFn h (execute SignImage.image fuel t)).charge c.cycles c.blocks ∧
    Spec.hashCalls h (execute SignImage.image (fuel+c.steps) s) =
      c.calls + Spec.hashCalls h (execute SignImage.image fuel t) := by
  have endState := donor.eval 0
  have nCalls := donor.calls 0
  simp only [Nat.zero_add, execute, evalWithAnswerFn_pure, Execution.charge, Nat.add_zero,
    Spec.hashCalls_pure] at endState nCalls
  obtain ⟨cy, bl, ca, trace⟩ := of_unfinished LongImages.signImage h c.steps s
    (show _ from congrArg Execution.exit endState)
  rw [endState] at trace
  have charges := trace.evaluate 0
  rw [Nat.zero_add, endState, nCalls] at charges
  simp only [execute,evalWithAnswerFn_pure,Execution.charge,Spec.hashCalls_pure,Nat.add_zero,
    Execution.mk.injEq, true_and] at charges
  obtain ⟨⟨cc,bc⟩,qc⟩ := charges
  rw [cc,bc,qc]
  exact (trace.lift 0x21f0 forward sharedFetch pc).evaluate fuel
end ShrincsGolfCandidate.V3.Compact2941.SignMirror

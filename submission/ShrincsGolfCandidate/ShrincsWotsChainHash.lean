import ShrincsGolfCandidate.ShrincsWotsChainFrame
import ShrincsGolfCandidate.ShrincsWotsChainCall

/-! The WOTS chain helper issues the exact checked HASH request. -/
namespace ShrincsGolfCandidate.ShrincsWotsChainHash
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleComp OracleSpec
open ShrincsWotsChainHelper ShrincsWotsChainFrame
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem word_slices (x : BitVec 512) :
    BitVec.ofNat 512 (wordsToNat (List.ofFn fun i : Fin 8 =>
      x.extractLsb' (64 * i.val) 64)) = x := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  norm_num [List.ofFn_succ, List.ofFn_zero, wordsToNat, BitVec.extractLsb', BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow] at hx ⊢
  omega

theorem frame_query (s : MachineState)
    (hstep : high32 (s.getMem 16777088#64) >>> 7 = 0) :
    hashInput (frame.res.toState s) = chainQuery s := by
  have words : (frame.res.toState s).readWords 16775640 8 =
      List.ofFn (fun i : Fin 8 => (chainQuery s).2.extractLsb' (64 * i.val) 64) := by
    change [
      (frame.res.toState s).getMem 16775640#64,
      (frame.res.toState s).getMem 16775648#64,
      (frame.res.toState s).getMem 16775656#64,
      (frame.res.toState s).getMem 16775664#64,
      (frame.res.toState s).getMem 16775672#64,
      (frame.res.toState s).getMem 16775680#64,
      (frame.res.toState s).getMem 16775688#64,
      (frame.res.toState s).getMem 16775696#64
    ] = [
      (chainQuery s).2.extractLsb' 0 64,
      (chainQuery s).2.extractLsb' 64 64,
      (chainQuery s).2.extractLsb' 128 64,
      (chainQuery s).2.extractLsb' 192 64,
      (chainQuery s).2.extractLsb' 256 64,
      (chainQuery s).2.extractLsb' 320 64,
      (chainQuery s).2.extractLsb' 384 64,
      (chainQuery s).2.extractLsb' 448 64
    ]
    simp only [List.cons.injEq, and_true]
    exact ⟨frame_word s ⟨0, by decide⟩ hstep,
      frame_word s ⟨1, by decide⟩ hstep,
      frame_word s ⟨2, by decide⟩ hstep,
      frame_word s ⟨3, by decide⟩ hstep,
      frame_word s ⟨4, by decide⟩ hstep,
      frame_word s ⟨5, by decide⟩ hstep,
      frame_word s ⟨6, by decide⟩ hstep,
      frame_word s ⟨7, by decide⟩ hstep⟩
  rw [hashInput_eq_words (frame.res.toState s) 0 rfl (by decide)
    (by change 16775640 % 8 = 0; decide)]
  change queryOfWords 0 ((frame.res.toState s).readWords 16775640 8) = chainQuery s
  rw [words]
  change (⟨0, BitVec.ofNat 512 (wordsToNat _)⟩ : Query) = chainQuery s
  rw [word_slices]
  rfl

theorem execute_call (s : MachineState)
    (hstep : high32 ((ShrincsWotsChainCall.callHash.res.toState s).getMem 16777088#64) >>> 7 = 0)
    (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel+67) (ShrincsWotsChainCall.entry.toState s 5400) = (do
      let answer ← OracleSpec.query (spec := HashSpec)
        (chainQuery (ShrincsWotsChainCall.callHash.res.toState s))
      (fun r : Execution => r.charge 366 1) <$>
        execute ShrincsMachine.verifyImage fuel
          (ShrincsWotsChainReturn.returned (ShrincsWotsChainCall.callHash.res.toState s) answer)) := by
  rw [ShrincsWotsChainCall.execute_call, frame_query _ hstep]

end ShrincsGolfCandidate.ShrincsWotsChainHash
#print axioms ShrincsGolfCandidate.ShrincsWotsChainHash.execute_call

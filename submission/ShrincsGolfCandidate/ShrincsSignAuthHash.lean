import ShrincsGolfCandidate.ShrincsSignAuthHashFrame
import ShrincsGolfCandidate.ShrincsRvBytes

/-! The authentication node-pair HASH syscall, with its exact charge. -/
namespace ShrincsGolfCandidate.ShrincsSignAuthHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleComp OracleSpec
open ShrincsSignAuthHashFrame
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private theorem word_slices (x : BitVec 512) :
    BitVec.ofNat 512 (wordsToNat (List.ofFn fun i : Fin 8 =>
      x.extractLsb' (64 * i.val) 64)) = x := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  norm_num [List.ofFn_succ, List.ofFn_zero, wordsToNat, BitVec.extractLsb', BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow] at hx ⊢
  omega

theorem frame_query (s : MachineState) : hashInput (hashFrame.res.toState s) = pairQuery s := by
  have words : (hashFrame.res.toState s).readWords 16775192 8 =
      List.ofFn (fun i : Fin 8 => (pairQuery s).2.extractLsb' (64 * i.val) 64) := by
    change [
      (hashFrame.res.toState s).getMem 16775192#64,
      (hashFrame.res.toState s).getMem 16775200#64,
      (hashFrame.res.toState s).getMem 16775208#64,
      (hashFrame.res.toState s).getMem 16775216#64,
      (hashFrame.res.toState s).getMem 16775224#64,
      (hashFrame.res.toState s).getMem 16775232#64,
      (hashFrame.res.toState s).getMem 16775240#64,
      (hashFrame.res.toState s).getMem 16775248#64
    ] = [
      (pairQuery s).2.extractLsb' 0 64,
      (pairQuery s).2.extractLsb' 64 64,
      (pairQuery s).2.extractLsb' 128 64,
      (pairQuery s).2.extractLsb' 192 64,
      (pairQuery s).2.extractLsb' 256 64,
      (pairQuery s).2.extractLsb' 320 64,
      (pairQuery s).2.extractLsb' 384 64,
      (pairQuery s).2.extractLsb' 448 64
    ]
    simp only [List.cons.injEq, and_true]
    exact ⟨frame_word0 s,
      frame_word1 s,
      frame_word2 s,
      frame_word3 s,
      frame_word4 s,
      frame_word5 s,
      frame_word6 s,
      frame_word7 s⟩
  rw [hashInput_eq_words (hashFrame.res.toState s) 0 rfl (by decide)
    (by change 16775192 % 8 = 0; decide)]
  change queryOfWords 0 ((hashFrame.res.toState s).readWords 16775192 8) = pairQuery s
  rw [words]
  change (⟨0, BitVec.ofNat 512 (wordsToNat _)⟩ : Query) = pairQuery s
  rw [word_slices]
  rfl

/-- This section costs 757 ordinary cycles and one 300-cycle compression. -/
theorem execute_pair (s : MachineState) (fuel : Nat) :
    execute ShrincsMachine.signImage (fuel + 758) (entry.toState s 9564) = (do
      let answer ← HashSpec.query (pairQuery s)
      (fun r : Execution => r.charge 1057 1) <$>
        execute ShrincsMachine.signImage fuel (writeHash (hashFrame.res.toState s) answer)) := by
  have hf := (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _
    hashFrame (by simp [hashFrame.res, Oblig.holds])).2.2 rfl
  have h0 : (hashFrame.res.toState s).getReg .x5 = 0 := rfl
  have hv : hashArgumentsValid (hashFrame.res.toState s) = true := by
    have h10 : (hashFrame.res.toState s).getReg .x10 = 16775192#64 := rfl
    have h11 : (hashFrame.res.toState s).getReg .x11 = 64#64 := rfl
    have h12 : (hashFrame.res.toState s).getReg .x12 = 16775160#64 := rfl
    simp [hashArgumentsValid, h10, h11, h12, rangeValid, MEMORY_BYTES]
  rw [show fuel + 758 = (fuel + 1) + 757 by omega, (frame_steps s).execute,
    execute_hash _ hf h0 hv, frame_query]
  have hb : (pairQuery s).blocks = 1 := rfl
  simp [hb, map_bind, Functor.map_map, charge_charge, ORACLE_QUERY_RISCV_CYCLES]

end ShrincsGolfCandidate.ShrincsSignAuthHash

#print axioms ShrincsGolfCandidate.ShrincsSignAuthHash.execute_pair

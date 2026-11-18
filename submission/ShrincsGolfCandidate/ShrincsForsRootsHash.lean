import ShrincsGolfCandidate.ShrincsForsRootsFrame
import ShrincsGolfCandidate.ShrincsForsRootsReturn

/-! The exact roots request issued by the compiled HASH instruction. -/
namespace ShrincsGolfCandidate.ShrincsForsRootsHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleComp OracleSpec
open ShrincsForsRootsHelper ShrincsForsRootsFrame
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private theorem word_slices (x : BitVec 1536) :
    BitVec.ofNat 1536 (wordsToNat (List.ofFn fun i : Fin 24 =>
      x.extractLsb' (64 * i.val) 64)) = x := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  norm_num [List.ofFn_succ, List.ofFn_zero, wordsToNat, BitVec.extractLsb', BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow] at hx ⊢
  omega

theorem frame_query (s : MachineState) : hashInput (frame.res.toState s) = rootsQuery s := by
  have words : (frame.res.toState s).readWords 16775640 24 =
      List.ofFn (fun i : Fin 24 => (rootsQuery s).2.extractLsb' (64 * i.val) 64) := by
    change [
      (frame.res.toState s).getMem 16775640#64,
      (frame.res.toState s).getMem 16775648#64,
      (frame.res.toState s).getMem 16775656#64,
      (frame.res.toState s).getMem 16775664#64,
      (frame.res.toState s).getMem 16775672#64,
      (frame.res.toState s).getMem 16775680#64,
      (frame.res.toState s).getMem 16775688#64,
      (frame.res.toState s).getMem 16775696#64,
      (frame.res.toState s).getMem 16775704#64,
      (frame.res.toState s).getMem 16775712#64,
      (frame.res.toState s).getMem 16775720#64,
      (frame.res.toState s).getMem 16775728#64,
      (frame.res.toState s).getMem 16775736#64,
      (frame.res.toState s).getMem 16775744#64,
      (frame.res.toState s).getMem 16775752#64,
      (frame.res.toState s).getMem 16775760#64,
      (frame.res.toState s).getMem 16775768#64,
      (frame.res.toState s).getMem 16775776#64,
      (frame.res.toState s).getMem 16775784#64,
      (frame.res.toState s).getMem 16775792#64,
      (frame.res.toState s).getMem 16775800#64,
      (frame.res.toState s).getMem 16775808#64,
      (frame.res.toState s).getMem 16775816#64,
      (frame.res.toState s).getMem 16775824#64
    ] = [
      (rootsQuery s).2.extractLsb' 0 64,
      (rootsQuery s).2.extractLsb' 64 64,
      (rootsQuery s).2.extractLsb' 128 64,
      (rootsQuery s).2.extractLsb' 192 64,
      (rootsQuery s).2.extractLsb' 256 64,
      (rootsQuery s).2.extractLsb' 320 64,
      (rootsQuery s).2.extractLsb' 384 64,
      (rootsQuery s).2.extractLsb' 448 64,
      (rootsQuery s).2.extractLsb' 512 64,
      (rootsQuery s).2.extractLsb' 576 64,
      (rootsQuery s).2.extractLsb' 640 64,
      (rootsQuery s).2.extractLsb' 704 64,
      (rootsQuery s).2.extractLsb' 768 64,
      (rootsQuery s).2.extractLsb' 832 64,
      (rootsQuery s).2.extractLsb' 896 64,
      (rootsQuery s).2.extractLsb' 960 64,
      (rootsQuery s).2.extractLsb' 1024 64,
      (rootsQuery s).2.extractLsb' 1088 64,
      (rootsQuery s).2.extractLsb' 1152 64,
      (rootsQuery s).2.extractLsb' 1216 64,
      (rootsQuery s).2.extractLsb' 1280 64,
      (rootsQuery s).2.extractLsb' 1344 64,
      (rootsQuery s).2.extractLsb' 1408 64,
      (rootsQuery s).2.extractLsb' 1472 64
    ]
    simp only [List.cons.injEq, and_true]
    exact ⟨frame_word s ⟨0, by decide⟩,
      frame_word s ⟨1, by decide⟩,
      frame_word s ⟨2, by decide⟩,
      frame_word s ⟨3, by decide⟩,
      frame_word s ⟨4, by decide⟩,
      frame_word s ⟨5, by decide⟩,
      frame_word s ⟨6, by decide⟩,
      frame_word s ⟨7, by decide⟩,
      frame_word s ⟨8, by decide⟩,
      frame_word s ⟨9, by decide⟩,
      frame_word s ⟨10, by decide⟩,
      frame_word s ⟨11, by decide⟩,
      frame_word s ⟨12, by decide⟩,
      frame_word s ⟨13, by decide⟩,
      frame_word s ⟨14, by decide⟩,
      frame_word s ⟨15, by decide⟩,
      frame_word s ⟨16, by decide⟩,
      frame_word s ⟨17, by decide⟩,
      frame_word s ⟨18, by decide⟩,
      frame_word s ⟨19, by decide⟩,
      frame_word s ⟨20, by decide⟩,
      frame_word s ⟨21, by decide⟩,
      frame_word s ⟨22, by decide⟩,
      frame_word s ⟨23, by decide⟩⟩
  rw [hashInput_eq_words (frame.res.toState s) 2 rfl (by decide)
    (by change 16775640 % 8 = 0; decide)]
  change queryOfWords 2 ((frame.res.toState s).readWords 16775640 24) = rootsQuery s
  rw [words]
  change (⟨2, BitVec.ofNat 1536 (wordsToNat _)⟩ : Query) = rootsQuery s
  rw [word_slices]
  rfl

theorem execute_helper (s : MachineState) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel+2615) (entry.toState s 6908) = (do
      let answer ← OracleSpec.query (spec := HashSpec) (rootsQuery s)
      (fun r : Execution => r.charge 3514 3) <$>
        execute ShrincsMachine.verifyImage fuel (ShrincsForsRootsReturn.returned s answer)) := by
  rw [ShrincsForsRootsReturn.execute_helper, frame_query]

end ShrincsGolfCandidate.ShrincsForsRootsHash
#print axioms ShrincsGolfCandidate.ShrincsForsRootsHash.execute_helper

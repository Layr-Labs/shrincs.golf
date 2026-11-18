import ShrincsGolfCandidate.ShrincsForsLeafHelperFrame

/-! The generic leaf helper issues the exact checked HASH request. -/
namespace ShrincsGolfCandidate.ShrincsForsLeafHelperHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleComp OracleSpec
open ShrincsForsLeafHelper ShrincsForsLeafHelperFrame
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

theorem frame_query (s : MachineState) : hashInput (frame.res.toState s) = leafQuery s := by
  have words : (frame.res.toState s).readWords 16775640 8 =
      List.ofFn (fun i : Fin 8 => (leafQuery s).2.extractLsb' (64 * i.val) 64) := by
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
      (leafQuery s).2.extractLsb' 0 64,
      (leafQuery s).2.extractLsb' 64 64,
      (leafQuery s).2.extractLsb' 128 64,
      (leafQuery s).2.extractLsb' 192 64,
      (leafQuery s).2.extractLsb' 256 64,
      (leafQuery s).2.extractLsb' 320 64,
      (leafQuery s).2.extractLsb' 384 64,
      (leafQuery s).2.extractLsb' 448 64
    ]
    simp only [List.cons.injEq, and_true]
    exact ⟨frame_word s ⟨0, by decide⟩,
      frame_word s ⟨1, by decide⟩,
      frame_word s ⟨2, by decide⟩,
      frame_word s ⟨3, by decide⟩,
      frame_word s ⟨4, by decide⟩,
      frame_word s ⟨5, by decide⟩,
      frame_word s ⟨6, by decide⟩,
      frame_word s ⟨7, by decide⟩⟩
  rw [hashInput_eq_words (frame.res.toState s) 0 rfl (by decide)
    (by change 16775640 % 8 = 0; decide)]
  change queryOfWords 0 ((frame.res.toState s).readWords 16775640 8) = leafQuery s
  rw [words]
  change (⟨0, BitVec.ofNat 512 (wordsToNat _)⟩ : Query) = leafQuery s
  rw [word_slices]
  rfl

/-- This section costs 580 ordinary cycles and one 300-cycle compression. -/
theorem execute_leaf (s : MachineState)
    (hbound : (s.getReg .x11).toNat ≤ 5984) (halign : (s.getReg .x11).toNat % 8 = 0)
    (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel + 581) (entry.toState s 6908) = (do
      let answer ← HashSpec.query (leafQuery s)
      (fun r : Execution => r.charge 880 1) <$>
        execute ShrincsMachine.verifyImage fuel (writeHash (frame.res.toState s) answer)) := by
  have hmem := obligations s hbound halign
  have hf := (pathRun_sound { noAlias := true } ShrincsMachine.verifyImage 0 s _ _ _ _
    frame ((Oblig.all_iff s _).mp hmem)).2.2 rfl
  have h0 : (frame.res.toState s).getReg .x5 = 0 := rfl
  have hv : hashArgumentsValid (frame.res.toState s) = true := by
    have h10 : (frame.res.toState s).getReg .x10 = 16775640#64 := rfl
    have h11 : (frame.res.toState s).getReg .x11 = 64#64 := rfl
    have h12 : (frame.res.toState s).getReg .x12 = 16775608#64 := rfl
    simp [hashArgumentsValid, h10, h11, h12, rangeValid, MEMORY_BYTES]
  rw [show fuel + 581 = (fuel + 1) + 580 by omega, (frame_steps s hmem).execute,
    execute_hash _ hf h0 hv, frame_query]
  have hb : (leafQuery s).blocks = 1 := rfl
  simp [hb, map_bind, Functor.map_map, charge_charge, ORACLE_QUERY_RISCV_CYCLES]

end ShrincsGolfCandidate.ShrincsForsLeafHelperHash
#print axioms ShrincsGolfCandidate.ShrincsForsLeafHelperHash.execute_leaf

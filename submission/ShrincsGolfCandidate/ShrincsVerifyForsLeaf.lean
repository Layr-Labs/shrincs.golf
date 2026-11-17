import ShrincsGolfCandidate.ShrincsVerifyForsLeafFrame
import ShrincsGolfCandidate.ShrincsForsLeafEncoding

/-!
# Compiled first FORS leaf query

The checked frame is used by the interpreter's actual HASH syscall. The exact
execution result retains all 256 answer bits and an arbitrary continuation.
-/
namespace ShrincsGolfCandidate.ShrincsVerifyForsLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleComp OracleSpec
open ShrincsVerifyForsLeafFrame ShrincsForsLeafEncoding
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

theorem first_query (s : MachineState) : hashInput (firstLeaf.res.toState s) = leafQuery s := by
  have words : (firstLeaf.res.toState s).readWords 16775640 8 =
      List.ofFn (fun i : Fin 8 => (leafQuery s).2.extractLsb' (64 * i.val) 64) := by
    change [
      (firstLeaf.res.toState s).getMem 16775640#64,
      (firstLeaf.res.toState s).getMem 16775648#64,
      (firstLeaf.res.toState s).getMem 16775656#64,
      (firstLeaf.res.toState s).getMem 16775664#64,
      (firstLeaf.res.toState s).getMem 16775672#64,
      (firstLeaf.res.toState s).getMem 16775680#64,
      (firstLeaf.res.toState s).getMem 16775688#64,
      (firstLeaf.res.toState s).getMem 16775696#64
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
  rw [hashInput_eq_words (firstLeaf.res.toState s) 0 rfl (by decide)
    (by change 16775640 % 8 = 0; decide)]
  change queryOfWords 0 ((firstLeaf.res.toState s).readWords 16775640 8) = leafQuery s
  rw [words]
  change (⟨0, BitVec.ofNat 512 (wordsToNat _)⟩ : Query) = leafQuery s
  rw [word_slices]
  rfl

/-- This section costs 600 ordinary cycles and one 300-cycle compression. -/
theorem execute_leaf (s : MachineState) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel + 601) (entry.toState s 4896) = (do
      let answer ← HashSpec.query (leafQuery s)
      (fun r : Execution => r.charge 900 1) <$>
        execute ShrincsMachine.verifyImage fuel (writeHash (firstLeaf.res.toState s) answer)) := by
  have hf := (pathRun_sound {} ShrincsMachine.verifyImage 0 s _ _ _ _
    firstLeaf (by simp [firstLeaf.res, Oblig.holds])).2.2 rfl
  have h0 : (firstLeaf.res.toState s).getReg .x5 = 0 := rfl
  have hv : hashArgumentsValid (firstLeaf.res.toState s) = true := by
    have h10 : (firstLeaf.res.toState s).getReg .x10 = 16775640#64 := rfl
    have h11 : (firstLeaf.res.toState s).getReg .x11 = 64#64 := rfl
    have h12 : (firstLeaf.res.toState s).getReg .x12 = 16775608#64 := rfl
    simp [hashArgumentsValid, h10, h11, h12, rangeValid, MEMORY_BYTES]
  rw [show fuel + 601 = (fuel + 1) + 600 by omega, (first_steps s).execute,
    execute_hash _ hf h0 hv, first_query]
  have hb : (leafQuery s).blocks = 1 := rfl
  simp [hb, map_bind, Functor.map_map, charge_charge, ORACLE_QUERY_RISCV_CYCLES]

theorem packed_address (s : MachineState) (tree : BitVec 36) (leaf : BitVec 9)
    (index : BitVec 13) (ht : s.getReg .x8 = tree.setWidth 64)
    (hl : s.getReg .x9 = leaf.setWidth 64)
    (hi : (s.getMem 16776304#64).setWidth 32 = index.setWidth 32) :
    packedAddress s = addressBits tree leaf index := by
  unfold packedAddress indexWord
  rw [ht, hl, hi]
  unfold addressBits
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases j <;> simp [BitVec.getElem_signExtend]

/-- Under the decoded index widths, the actual request is the typed leaf hash. -/
theorem typed_query (s : MachineState) (tree : BitVec 36) (leaf : BitVec 9)
    (index : BitVec 13) (ht : s.getReg .x8 = tree.setWidth 64)
    (hl : s.getReg .x9 = leaf.setWidth 64)
    (hi : (s.getMem 16776304#64).setWidth 32 = index.setWidth 32) :
    leafQuery s = ShrincsRawOracle.request (.publicHash (.thash ShrincsMachine.publicSeed
      (ShrincsRawOracle.addressBytes (leafAddress tree leaf index))
      [ShrincsBytes.unpack (s.getMem 248#64 ++ s.getMem 240#64)])) := by
  rw [single_leaf_request _ (leaf_fits tree leaf index), compact_leaf]
  unfold leafQuery
  rw [packed_address s tree leaf index ht hl hi]

end ShrincsGolfCandidate.ShrincsVerifyForsLeaf

#print axioms ShrincsGolfCandidate.ShrincsVerifyForsLeaf.execute_leaf
#print axioms ShrincsGolfCandidate.ShrincsVerifyForsLeaf.typed_query

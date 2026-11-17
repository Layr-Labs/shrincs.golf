import ShrincsGolfCandidate.ShrincsVerifyForsLeaf
import ShrincsGolfCandidate.ShrincsForsLeafContext

/-!
# First FORS query from loaded inputs

The digest decoder supplies the bounded tree, leaf, and FORS index required by
the leaf-frame proof. Its signature input is the canonical first FORS secret.
-/
namespace ShrincsGolfCandidate.ShrincsFirstForsQuery
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsForsLeafContext ShrincsForsLeafEncoding ShrincsVerifyForsLeafFrame
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def parts (a : BitVec 256) :=
  SLHDSA.splitDigest ShrincsSha2.params (ShrincsBytes.unpack (a.extractLsb' 0 192))
def tree (a : BitVec 256) : BitVec 36 := BitVec.ofNat 36 (parts a).idxTree.val
def leaf (a : BitVec 256) : BitVec 9 := BitVec.ofNat 9 (parts a).idxLeaf.val
def index (a : BitVec 256) : BitVec 13 :=
  BitVec.ofNat 13 (SLHDSA.forsIdx ShrincsSha2.params (parts a).md.toList 0)

theorem tree_bound (a : BitVec 256) : (parts a).idxTree.val < 2^36 := (parts a).idxTree.isLt
theorem leaf_bound (a : BitVec 256) : (parts a).idxLeaf.val < 2^9 := (parts a).idxLeaf.isLt
theorem index_bound (a : BitVec 256) :
    SLHDSA.forsIdx ShrincsSha2.params (parts a).md.toList 0 < 2^13 :=
  SLHDSA.forsIdx_lt _ _ _

theorem tree_reg (s : MachineState) (a : BitVec 256) :
    (decoded s a).getReg .x8 = (tree a).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have h := (ShrincsDigestPosition.positions_after s a).1
  change ((decoded s a).getReg .x8).toNat = (parts a).idxTree.val at h
  simpa only [tree, BitVec.toNat_setWidth_of_le (by decide : 36 ≤ 64),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (tree_bound a)] using h

theorem leaf_reg (s : MachineState) (a : BitVec 256) :
    (decoded s a).getReg .x9 = (leaf a).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have h := (ShrincsDigestPosition.positions_after s a).2
  change ((decoded s a).getReg .x9).toNat = (parts a).idxLeaf.val at h
  simpa only [leaf, BitVec.toNat_setWidth_of_le (by decide : 9 ≤ 64),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (leaf_bound a)] using h

theorem index_word (s : MachineState) (a : BitVec 256) :
    ((decoded s a).getMem 16776304#64).setWidth 32 = (index a).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  have h := ShrincsForsParsing.machine_index s a ⟨0, by decide⟩
  change (((decoded s a).getMem 16776304#64).extractLsb' 0 32).toNat =
    SLHDSA.forsIdx ShrincsSha2.params (parts a).md.toList 0 at h
  simpa only [index, BitVec.toNat_setWidth_of_le (by decide : 13 ≤ 32),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (index_bound a),
    BitVec.extractLsb', BitVec.toNat_setWidth, Nat.shiftRight_zero] using h

theorem leaf_address (a : BitVec 256) :
    leafAddress (tree a) (leaf a) (index a) =
      SLHDSA.forsNodeAdrs (parts a).forsAdrs 0
        (SLHDSA.forsIdx ShrincsSha2.params (parts a).md.toList 0) := by
  simp only [leafAddress, tree, leaf, index, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (tree_bound a), Nat.mod_eq_of_lt (leaf_bound a),
    Nat.mod_eq_of_lt (index_bound a)]
  rfl

def firstQuery (sig : Bytes 5776) (a : BitVec 256) : Query :=
  ShrincsRawOracle.request (.publicHash (.thash ShrincsMachine.publicSeed
    (ShrincsRawOracle.addressBytes (SLHDSA.forsNodeAdrs (parts a).forsAdrs 0
      (SLHDSA.forsIdx ShrincsSha2.params (parts a).md.toList 0)))
    [(ShrincsCompact.signatureWire.symm sig).fors[0].sk]))

theorem query_after (message : Message) (pk : PublicKey) (sig : Bytes 5776) (a : BitVec 256) :
    leafQuery (decoded (ShrincsLoadedInputs.loaded message pk sig) a) = firstQuery sig a := by
  rw [ShrincsVerifyForsLeaf.typed_query _ (tree a) (leaf a) (index a)
    (tree_reg _ a) (leaf_reg _ a) (index_word _ a), leaf_address, secret_words,
    ← ShrincsForsLeafData.signature_secret]
  rfl

theorem entry_eq (s : MachineState) (hpc : s.pc = 4896)
    (hsp : s.getReg .x2 = 16776288) (h20 : s.getReg .x20 = 0) (h21 : s.getReg .x21 = 0) :
    entry.toState s 4896 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> simp_all [entry, SymState.toState, SymState.init,
      RegFile.init, RegFile.get, RegFile.set, E.eval, MachineState.getReg]
  · exact hpc.symm

theorem decoded_entry (s : MachineState) (a : BitVec 256) :
    entry.toState (decoded s a) 4896 = decoded s a := by
  apply entry_eq <;> rfl

theorem execute_decoded (s : MachineState) (a : BitVec 256) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel + 601) (decoded s a) = (do
      let answer ← OracleSpec.query (spec := HashSpec) (leafQuery (decoded s a))
      (fun r : Execution => r.charge 900 1) <$>
        execute ShrincsMachine.verifyImage fuel
          (writeHash (firstLeaf.res.toState (decoded s a)) answer)) := by
  have h := ShrincsVerifyForsLeaf.execute_leaf (decoded s a) fuel
  rw [decoded_entry] at h
  exact h

/-- Startup and both specification queries compose for all inputs and both
arbitrary oracle answers, with the remaining machine computation retained. -/
theorem execute_prefix (message : Message) (pk : PublicKey) (sig : Bytes 5776) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel + 3394)
      (ShrincsLoadedInputs.loaded message pk sig) = (do
      let digest ← OracleSpec.query (spec := HashSpec)
        (ShrincsRawOracle.request (.publicHash (.hmsg
          (ShrincsCompact.signatureWire.symm sig).randomness ShrincsMachine.publicSeed
          (ShrincsBytes.unpack pk) (ShrincsBytes.unpack message).toList)))
      let answer ← OracleSpec.query (spec := HashSpec) (firstQuery sig digest)
      (fun r : Execution => r.charge 4322 3) <$>
        execute ShrincsMachine.verifyImage fuel
          (writeHash (firstLeaf.res.toState
            (decoded (ShrincsLoadedInputs.loaded message pk sig) digest)) answer)) := by
  rw [show fuel + 3394 = (fuel + 601) + 2793 by omega,
    ShrincsVerifyDigest.execute_prefix]
  change (do
    let digest ← OracleSpec.query (spec := HashSpec) _
    (fun r : Execution => r.charge 3422 2) <$>
      execute ShrincsMachine.verifyImage (fuel + 601)
        (decoded (ShrincsLoadedInputs.loaded message pk sig) digest) :
      OracleComp HashSpec Execution) = _
  simp only [execute_decoded, map_bind, Functor.map_map, charge_charge]
  congr 1
  funext digest
  rw [query_after message pk sig digest]

end ShrincsGolfCandidate.ShrincsFirstForsQuery

#print axioms ShrincsGolfCandidate.ShrincsFirstForsQuery.query_after
#print axioms ShrincsGolfCandidate.ShrincsFirstForsQuery.decoded_entry

#print axioms ShrincsGolfCandidate.ShrincsFirstForsQuery.execute_prefix

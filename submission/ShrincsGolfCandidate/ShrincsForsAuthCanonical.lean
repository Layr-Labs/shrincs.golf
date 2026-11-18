import ShrincsGolfCandidate.ShrincsMerkleClimb

/-! Relate the machine's typed hash sequence to canonical Merkle authentication. -/
namespace ShrincsGolfCandidate.ShrincsForsAuthCanonical
open ShrincsGolf OracleComp
open PerfectMerkleTree (climbM)
open ShrincsForsAuthRoot ShrincsMerkleClimb
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 200000

def hashNode (tree : BitVec 36) (leaf : BitVec 9) (height index : Nat)
    (left right : Bytes 16) : OracleComp HashSpec (Bytes 16) := do
  let answer ← OracleSpec.query (spec := HashSpec) (ShrincsRawOracle.request
    (.publicHash (.thash ShrincsMachine.publicSeed
      (ShrincsRawOracle.addressBytes (ShrincsForsNodeAddress.nodeAddress tree leaf
        (BitVec.ofNat 6 height) (BitVec.ofNat 17 index)))
      [ShrincsBytes.unpack left, ShrincsBytes.unpack right])))
  pure (answer.extractLsb' 0 128)

theorem parity (index : BitVec 17) :
    index.setWidth 64 &&& 1 = 0 ↔ index.toNat % 2 = 0 := by
  rw [← BitVec.toNat_inj]
  simp

theorem parent (index : BitVec 17) :
    BitVec.ofNat 17 (index.toNat / 2) = index >>> 1 := by
  apply BitVec.eq_of_toNat_eq
  have hi := index.isLt
  simp only [BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  norm_num
  omega

theorem climb_eq_canonical (tree : BitVec 36) (leaf : BitVec 9)
    (siblings : Nat → Bytes 16) (n level : Nat) (index : BitVec 17) (node : Bytes 16) :
    climb tree leaf siblings n level index node =
      climbM (fun z t => hashNode tree leaf (level+z) t) index.toNat node
        (List.ofFn fun i : Fin n => siblings (level+i.val)) := by
  induction n generalizing level index node with
  | zero => rw [climb, List.ofFn_zero, climb_nil]
  | succ n ih =>
    rw [List.ofFn_succ, climb_cons]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
    rw [climb]
    have hchildren :
        (if index.setWidth 64 &&& 1 = 0 then
          [ShrincsBytes.unpack node, ShrincsBytes.unpack (siblings level)]
         else [ShrincsBytes.unpack (siblings level), ShrincsBytes.unpack node]) =
        (if index.toNat % 2 = 0 then
          [ShrincsBytes.unpack node, ShrincsBytes.unpack (siblings level)]
         else [ShrincsBytes.unpack (siblings level), ShrincsBytes.unpack node]) := by
      simp only [parity]
    have hrequest := congrArg (fun xs : List ShrincsSha2.Node =>
      ShrincsRawOracle.request (.publicHash (.thash ShrincsMachine.publicSeed
        (ShrincsRawOracle.addressBytes (ShrincsForsNodeAddress.nodeAddress tree leaf
          (BitVec.ofNat 6 (level+1)) (index >>> 1))) xs))) hchildren
    change ShrincsRawOracle.request (nodeRequest tree leaf level index node (siblings level)) = _ at hrequest
    by_cases hp : index.toNat % 2 = 0
    · simp only [hp, if_true] at hrequest
      rw [hrequest]
      simp only [hp, if_true, hashNode, bind_assoc, pure_bind]
      rw [parent]
      simp only [ih, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.reducePow]
      simp only [Nat.add_left_comm, Nat.add_comm]
    · simp only [hp, if_false] at hrequest
      rw [hrequest]
      simp only [hp, if_false, hashNode, bind_assoc, pure_bind]
      rw [parent]
      simp only [ih, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.reducePow]
      simp only [Nat.add_left_comm, Nat.add_comm]

theorem machine_root (hash : Hash) (s : RiscvZkvm.Rv64.MachineState) (base : Nat)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 17)
    (h : ShrincsForsAuthInvariant.Invariant base 0 s) (hb : base+208 ≤ 6000)
    (hp : ShrincsForsAuthParameters.Parameters s tree leaf)
    (hi : s.getReg .x14 = index.setWidth 64) :
    ShrincsForsAuthStep.currentNode
        (evalWithAnswerFn hash (ShrincsForsAuthCost.walk 13 s)).state =
      evalWithAnswerFn hash (climbM (hashNode tree leaf) index.toNat
        (ShrincsForsAuthStep.currentNode s)
        (List.ofFn fun i : Fin 13 => inputNode s base i.val)) := by
  rw [thirteen_root hash s base tree leaf index h hb hp hi, climb_eq_canonical]
  simp only [Nat.zero_add]

end ShrincsGolfCandidate.ShrincsForsAuthCanonical
#print axioms ShrincsGolfCandidate.ShrincsForsAuthCanonical.climb_eq_canonical

#print axioms ShrincsGolfCandidate.ShrincsForsAuthCanonical.machine_root

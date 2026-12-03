import ShrincsGolfCandidate.ShrincsMerkleClimbLoop
import ShrincsGolfCandidate.ShrincsBoundedAddress
import ShrincsGolfCandidate.ShrincsForsAuthRoot

/-! Bit-vector authentication loops agree with canonical Merkle recovery.
This applies to arbitrary sibling values, not only honestly generated paths. -/
namespace ShrincsGolfCandidate.ShrincsAuthClimbReference
open LegacyGolf OracleComp OracleSpec
open ShrincsBoundedAddress (address address19)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def AuthenticationKind (kind : BitVec 3) (leaf : BitVec 9) : Prop :=
  (kind = 2 ∧ leaf = 0) ∨ kind = 3

theorem address_key (layer : BitVec 3) (tree : BitVec 36) (kind : BitVec 3)
    (leaf : BitVec 9) (height : BitVec 6) (index : BitVec 17)
    (hk : AuthenticationKind kind leaf) :
    ShrincsSha2.primitives.core.adrsToKey (address layer tree kind leaf height index) =
      ShrincsRawOracle.addressBytes (address layer tree kind leaf height index) := by
  have hl := layer.isLt
  have ht := tree.isLt
  have hf := leaf.isLt
  have hh := height.isLt
  have hi := index.isLt
  apply SLHDSA.Concrete.sha2AdrsKey_eq_compressed
  · rcases hk with ⟨rfl, rfl⟩ | rfl <;>
      simp [address, SLHDSA.Adrs.isCanonical, SLHDSA.Adrs.Fits, SLHDSA.AddrType.ofCode] <;> omega
  all_goals
    simp only [address, SLHDSA.Adrs.Fits]
    have := kind.isLt
    norm_num
    omega

private theorem id_map_apply {α β : Type} (f : α → β) (x : Id α) : f <$> x = f x := rfl

theorem raw_pair (hash : Hash) (adrs : SLHDSA.Adrs) (left right : Bytes 16)
    (hk : ShrincsSha2.primitives.core.adrsToKey adrs = ShrincsRawOracle.addressBytes adrs) :
    (ShrincsWotsSecurity.rawPrimitives hash).H ShrincsMachine.publicSeed adrs
        (ShrincsBytes.unpack left) (ShrincsBytes.unpack right) =
      ShrincsBytes.unpack ((hash (ShrincsRawOracle.request (.publicHash
        (.thash ShrincsMachine.publicSeed (ShrincsRawOracle.addressBytes adrs)
          [ShrincsBytes.unpack left, ShrincsBytes.unpack right])))).extractLsb' 0 128) := by
  simp only [SLHDSA.Primitives.H, ShrincsWotsSecurity.rawPrimitives,
    ShrincsFullOracle.FixedAnswer.primitives, ShrincsRawOracle.answers,
    ShrincsRawOracle.handler, simulateQ_map, simulateQ_HasQuery_query,
    id_map_apply, ShrincsRawOracle.output]
  rw [hk]

def nodeRequest (layer : BitVec 3) (tree : BitVec 36) (kind : BitVec 3)
    (leaf : BitVec 9) (level : Nat) (index : BitVec 17) (value sibling : Bytes 16) :
    ShrincsRawOracle.TypedRequest :=
  .publicHash (.thash ShrincsMachine.publicSeed
    (ShrincsRawOracle.addressBytes
      (address layer tree kind leaf (BitVec.ofNat 6 (level+1)) (index >>> 1)))
    (if index.setWidth 64 &&& 1 = 0 then
      [ShrincsBytes.unpack value, ShrincsBytes.unpack sibling]
     else [ShrincsBytes.unpack sibling, ShrincsBytes.unpack value]))

def climb (layer : BitVec 3) (tree : BitVec 36) (kind : BitVec 3)
    (leaf : BitVec 9) (siblings : Nat → Bytes 16) :
    Nat → Nat → BitVec 17 → Bytes 16 → OracleComp HashSpec (Bytes 16)
  | 0, _, _, value => pure value
  | n+1, level, index, value => do
      let answer ← query (spec := HashSpec)
        (ShrincsRawOracle.request (nodeRequest layer tree kind leaf level index value (siblings level)))
      climb layer tree kind leaf siblings n (level+1) (index >>> 1) (answer.extractLsb' 0 128)

def hashNode (hash : Hash) (layer : BitVec 3) (tree : BitVec 36)
    (kind : BitVec 3) (leaf : BitVec 9) (height index : Nat)
    (left right : ShrincsSha2.Node) : ShrincsSha2.Node :=
  (ShrincsWotsSecurity.rawPrimitives hash).H ShrincsMachine.publicSeed
    (address layer tree kind leaf (BitVec.ofNat 6 height) (BitVec.ofNat 17 index)) left right

theorem parity (index : BitVec 17) :
    (index.setWidth 64 &&& 1 = 0) ↔ index.toNat % 2 = 0 := by
  rw [← BitVec.toNat_inj]
  simp [BitVec.toNat_and, BitVec.toNat_setWidth_of_le (by decide : 17 ≤ 64)]

theorem parent (index : BitVec 17) : (index >>> 1).toNat = index.toNat / 2 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem step_eq (hash : Hash) (layer : BitVec 3) (tree : BitVec 36)
    (kind : BitVec 3) (leaf : BitVec 9) (level : Nat) (index : BitVec 17)
    (value sibling : Bytes 16) (hk : AuthenticationKind kind leaf) :
    ShrincsBytes.unpack ((hash (ShrincsRawOracle.request
      (nodeRequest layer tree kind leaf level index value sibling))).extractLsb' 0 128) =
      if index.toNat % 2 = 0 then
        hashNode hash layer tree kind leaf (level+1) (index.toNat/2)
          (ShrincsBytes.unpack value) (ShrincsBytes.unpack sibling)
      else hashNode hash layer tree kind leaf (level+1) (index.toNat/2)
        (ShrincsBytes.unpack sibling) (ShrincsBytes.unpack value) := by
  have hp : BitVec.ofNat 17 (index.toNat/2) = index >>> 1 := by
    rw [← parent, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp only [hashNode, hp]
  split_ifs with he
  · rw [raw_pair hash _ _ _ (address_key _ _ _ _ _ _ hk)]
    simp only [nodeRequest]
    rw [if_pos ((parity index).mpr he)]
  · rw [raw_pair hash _ _ _ (address_key _ _ _ _ _ _ hk)]
    simp only [nodeRequest]
    rw [if_neg (mt (parity index).mp he)]

def path (siblings : Nat → Bytes 16) : Nat → Nat → List ShrincsSha2.Node
  | 0, _ => []
  | n+1, level => ShrincsBytes.unpack (siblings level) :: path siblings n (level+1)

theorem path_length (siblings : Nat → Bytes 16) (n level : Nat) :
    (path siblings n level).length = n := by
  induction n generalizing level with
  | zero => rfl
  | succ n ih => simp only [path, List.length_cons, ih]

theorem path_eq_ofFn (siblings : Nat → Bytes 16) (n level : Nat) :
    path siblings n level =
      List.ofFn (fun i : Fin n => ShrincsBytes.unpack (siblings (level+i.val))) := by
  induction n generalizing level with
  | zero => rfl
  | succ n ih =>
      rw [path, List.ofFn_succ, ih]
      simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
      congr 2
      funext i
      congr 2
      omega

theorem eval_eq_run (hash : Hash) (layer : BitVec 3) (tree : BitVec 36)
    (kind : BitVec 3) (leaf : BitVec 9) (siblings : Nat → Bytes 16)
    (n level : Nat) (index : BitVec 17) (value : Bytes 16)
    (hk : AuthenticationKind kind leaf) :
    ShrincsBytes.unpack (evalWithAnswerFn hash
      (climb layer tree kind leaf siblings n level index value)) =
    ShrincsMerkleClimbLoop.run (hashNode hash layer tree kind leaf)
      (path siblings n level) level index.toNat (ShrincsBytes.unpack value) := by
  induction n generalizing level index value with
  | zero => rfl
  | succ n ih =>
      simp only [climb, evalWithAnswerFn_bind, evalWithAnswerFn_query]
      rw [ih]
      simp only [path, ShrincsMerkleClimbLoop.run, parent, step_eq hash layer tree kind leaf _ _ _ _ hk]

theorem eval_eq_climb (hash : Hash) (layer : BitVec 3) (tree : BitVec 36)
    (kind : BitVec 3) (leaf : BitVec 9) (siblings : Nat → Bytes 16)
    (n : Nat) (index : BitVec 17) (value : Bytes 16)
    (hk : AuthenticationKind kind leaf) :
    ShrincsBytes.unpack (evalWithAnswerFn hash
      (climb layer tree kind leaf siblings n 0 index value)) =
    PerfectMerkleTree.climb (hashNode hash layer tree kind leaf)
      index.toNat (ShrincsBytes.unpack value) (path siblings n 0) := by
  rw [eval_eq_run hash layer tree kind leaf siblings n 0 index value hk,
    ShrincsMerkleClimbLoop.run_eq_climb]

private theorem run_congr {Y : Type} (f g : Nat → Nat → Y → Y → Y)
    (auth : List Y) (level index : Nat) (value : Y)
    (he : ∀ h i, level < h → h ≤ level+auth.length → i ≤ index →
      ∀ left right, f h i left right = g h i left right) :
    ShrincsMerkleClimbLoop.run f auth level index value =
      ShrincsMerkleClimbLoop.run g auth level index value := by
  induction auth generalizing level index value with
  | nil => rfl
  | cons sibling auth ih =>
      simp only [ShrincsMerkleClimbLoop.run]
      have hs := he (level+1) (index/2) (by omega) (by simp) (Nat.div_le_self _ _)
      simp only [hs]
      apply ih
      intro h i hh hl hi left right
      apply he h i (by omega) (by simp only [List.length_cons]; omega)
        (le_trans hi (Nat.div_le_self _ _))

theorem hashNode_xmss (hash : Hash) (layer : BitVec 3) (tree : BitVec 36)
    (height index : Nat) (hh : height < 64) (hi : index < 131072)
    (left right : ShrincsSha2.Node) :
    hashNode hash layer tree 2 0 height index left right =
      SLHDSA.xmssNodeHash (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed
        (address layer tree 0 0 0 0) height index left right := by
  rw [SLHDSA.xmssNodeHash_eq_h]
  have ha : SLHDSA.xmssNodeAdrs (address layer tree 0 0 0 0) height index =
      address layer tree 2 0 (BitVec.ofNat 6 height) (BitVec.ofNat 17 index) := by
    simp [SLHDSA.xmssNodeAdrs, SLHDSA.Adrs.setTypeAndClear,
      SLHDSA.Adrs.setTreeHeight, SLHDSA.Adrs.setTreeIndex,
      SLHDSA.AddrType.toCode, address, Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt hi]
  rw [ha]
  rfl

theorem address19_key (layer : BitVec 3) (tree : BitVec 36) (kind : BitVec 3)
    (leaf : BitVec 9) (height : BitVec 6) (index : BitVec 19)
    (hk : AuthenticationKind kind leaf) :
    ShrincsSha2.primitives.core.adrsToKey (address19 layer tree kind leaf height index) =
      ShrincsRawOracle.addressBytes (address19 layer tree kind leaf height index) := by
  have hl := layer.isLt
  have ht := tree.isLt
  have hf := leaf.isLt
  have hh := height.isLt
  have hi := index.isLt
  apply SLHDSA.Concrete.sha2AdrsKey_eq_compressed
  · rcases hk with ⟨rfl, rfl⟩ | rfl <;>
      simp [address19, SLHDSA.Adrs.isCanonical, SLHDSA.Adrs.Fits, SLHDSA.AddrType.ofCode] <;> omega
  all_goals
    simp only [address19, SLHDSA.Adrs.Fits]
    have := kind.isLt
    norm_num
    omega

def nodeRequest19 (layer : BitVec 3) (tree : BitVec 36) (kind : BitVec 3)
    (leaf : BitVec 9) (level : Nat) (index : BitVec 19) (value sibling : Bytes 16) :
    ShrincsRawOracle.TypedRequest :=
  .publicHash (.thash ShrincsMachine.publicSeed
    (ShrincsRawOracle.addressBytes
      (address19 layer tree kind leaf (BitVec.ofNat 6 (level+1)) (index >>> 1)))
    (if index.setWidth 64 &&& 1 = 0 then
      [ShrincsBytes.unpack value, ShrincsBytes.unpack sibling]
     else [ShrincsBytes.unpack sibling, ShrincsBytes.unpack value]))

def climb19 (layer : BitVec 3) (tree : BitVec 36) (kind : BitVec 3)
    (leaf : BitVec 9) (siblings : Nat → Bytes 16) :
    Nat → Nat → BitVec 19 → Bytes 16 → OracleComp HashSpec (Bytes 16)
  | 0, _, _, value => pure value
  | n+1, level, index, value => do
      let answer ← query (spec := HashSpec)
        (ShrincsRawOracle.request (nodeRequest19 layer tree kind leaf level index value (siblings level)))
      climb19 layer tree kind leaf siblings n (level+1) (index >>> 1) (answer.extractLsb' 0 128)

def hashNode19 (hash : Hash) (layer : BitVec 3) (tree : BitVec 36)
    (kind : BitVec 3) (leaf : BitVec 9) (height index : Nat)
    (left right : ShrincsSha2.Node) : ShrincsSha2.Node :=
  (ShrincsWotsSecurity.rawPrimitives hash).H ShrincsMachine.publicSeed
    (address19 layer tree kind leaf (BitVec.ofNat 6 height) (BitVec.ofNat 19 index)) left right

theorem parity19 (index : BitVec 19) :
    (index.setWidth 64 &&& 1 = 0) ↔ index.toNat % 2 = 0 := by
  rw [← BitVec.toNat_inj]
  simp [BitVec.toNat_and, BitVec.toNat_setWidth_of_le (by decide : 19 ≤ 64)]

theorem parent19 (index : BitVec 19) : (index >>> 1).toNat = index.toNat / 2 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem step_eq19 (hash : Hash) (layer : BitVec 3) (tree : BitVec 36)
    (kind : BitVec 3) (leaf : BitVec 9) (level : Nat) (index : BitVec 19)
    (value sibling : Bytes 16) (hk : AuthenticationKind kind leaf) :
    ShrincsBytes.unpack ((hash (ShrincsRawOracle.request
      (nodeRequest19 layer tree kind leaf level index value sibling))).extractLsb' 0 128) =
      if index.toNat % 2 = 0 then
        hashNode19 hash layer tree kind leaf (level+1) (index.toNat/2)
          (ShrincsBytes.unpack value) (ShrincsBytes.unpack sibling)
      else hashNode19 hash layer tree kind leaf (level+1) (index.toNat/2)
        (ShrincsBytes.unpack sibling) (ShrincsBytes.unpack value) := by
  have hp : BitVec.ofNat 19 (index.toNat/2) = index >>> 1 := by
    rw [← parent19, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp only [hashNode19, hp]
  split_ifs with he
  · rw [raw_pair hash _ _ _ (address19_key _ _ _ _ _ _ hk)]
    simp only [nodeRequest19]
    rw [if_pos ((parity19 index).mpr he)]
  · rw [raw_pair hash _ _ _ (address19_key _ _ _ _ _ _ hk)]
    simp only [nodeRequest19]
    rw [if_neg (mt (parity19 index).mp he)]

theorem eval_eq_run19 (hash : Hash) (layer : BitVec 3) (tree : BitVec 36)
    (kind : BitVec 3) (leaf : BitVec 9) (siblings : Nat → Bytes 16)
    (n level : Nat) (index : BitVec 19) (value : Bytes 16)
    (hk : AuthenticationKind kind leaf) :
    ShrincsBytes.unpack (evalWithAnswerFn hash
      (climb19 layer tree kind leaf siblings n level index value)) =
    ShrincsMerkleClimbLoop.run (hashNode19 hash layer tree kind leaf)
      (path siblings n level) level index.toNat (ShrincsBytes.unpack value) := by
  induction n generalizing level index value with
  | zero => rfl
  | succ n ih =>
      simp only [climb19, evalWithAnswerFn_bind, evalWithAnswerFn_query]
      rw [ih]
      simp only [path, ShrincsMerkleClimbLoop.run, parent19, step_eq19 hash layer tree kind leaf _ _ _ _ hk]

theorem hashNode_fors (hash : Hash) (tree : BitVec 36) (leaf : BitVec 9)
    (height index : Nat) (hh : height < 64) (hi : index < 524288)
    (left right : ShrincsSha2.Node) :
    hashNode19 hash 0 tree 3 leaf height index left right =
      SLHDSA.forsNodeHash (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed
        (address 0 tree 3 leaf 0 0) height index left right := by
  rw [SLHDSA.forsNodeHash_eq_h]
  have ha : SLHDSA.forsNodeAdrs (address 0 tree 3 leaf 0 0) height index =
      address19 0 tree 3 leaf (BitVec.ofNat 6 height) (BitVec.ofNat 19 index) := by
    simp [SLHDSA.forsNodeAdrs, SLHDSA.Adrs.setTypeAndClear,
      SLHDSA.Adrs.setTreeHeight, SLHDSA.Adrs.setTreeIndex,
      SLHDSA.Adrs.setKeyPairAddress, SLHDSA.Adrs.getKeyPairAddress,
      SLHDSA.AddrType.toCode, address, address19, Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt hi]
  rw [ha]
  rfl

/-- For bounded XMSS paths the bit-vector addresses are the exact reference
addresses; no modular wrap is hidden in the correspondence. -/
theorem xmss_recovery (hash : Hash) (layer : BitVec 3) (tree : BitVec 36)
    (siblings : Nat → Bytes 16) (n : Nat) (hn : n < 64)
    (index : BitVec 17) (value : Bytes 16) :
    ShrincsBytes.unpack (evalWithAnswerFn hash (climb layer tree 2 0 siblings n 0 index value)) =
      PerfectMerkleTree.climb
        (SLHDSA.xmssNodeHash (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed
          (address layer tree 0 0 0 0))
        index.toNat (ShrincsBytes.unpack value) (path siblings n 0) := by
  rw [eval_eq_run hash layer tree 2 0 siblings n 0 index value (Or.inl ⟨rfl, rfl⟩),
    ← ShrincsMerkleClimbLoop.run_eq_climb]
  apply run_congr
  intro h i hh hl hi left right
  rw [path_length] at hl
  exact hashNode_xmss hash layer tree h i (by omega)
    (lt_of_le_of_lt hi index.isLt) left right

theorem fors_recovery (hash : Hash) (tree : BitVec 36) (leaf : BitVec 9)
    (siblings : Nat → Bytes 16) (n : Nat) (hn : n < 64)
    (index : BitVec 19) (value : Bytes 16) :
    ShrincsBytes.unpack (evalWithAnswerFn hash (climb19 0 tree 3 leaf siblings n 0 index value)) =
      PerfectMerkleTree.climb
        (SLHDSA.forsNodeHash (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed
          (address 0 tree 3 leaf 0 0))
        index.toNat (ShrincsBytes.unpack value) (path siblings n 0) := by
  rw [eval_eq_run19 hash 0 tree 3 leaf siblings n 0 index value (Or.inr rfl),
    ← ShrincsMerkleClimbLoop.run_eq_climb]
  apply run_congr
  intro h i hh hl hi left right
  rw [path_length] at hl
  exact hashNode_fors hash tree leaf h i (by omega)
    (lt_of_le_of_lt hi index.isLt) left right

/-- The compiled FORS loop uses this same generic sequence of raw requests. -/
theorem fors_climb (tree : BitVec 36) (leaf : BitVec 9) (siblings : Nat → Bytes 16)
    (n level : Nat) (index : BitVec 19) (value : Bytes 16) :
    ShrincsForsAuthRoot.climb tree leaf siblings n level index value =
      climb19 0 tree 3 leaf siblings n level index value := by
  induction n generalizing level index value with
  | zero => rfl
  | succ n ih =>
      simp only [ShrincsForsAuthRoot.climb, climb19]
      apply bind_congr
      intro answer
      exact ih _ _ _

end ShrincsGolfCandidate.ShrincsAuthClimbReference
#print axioms ShrincsGolfCandidate.ShrincsAuthClimbReference.eval_eq_climb
#print axioms ShrincsGolfCandidate.ShrincsAuthClimbReference.fors_climb
#print axioms ShrincsGolfCandidate.ShrincsAuthClimbReference.xmss_recovery
#print axioms ShrincsGolfCandidate.ShrincsAuthClimbReference.fors_recovery

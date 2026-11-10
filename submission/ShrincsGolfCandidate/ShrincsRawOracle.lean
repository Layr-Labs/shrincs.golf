import ShrincsGolfCandidate.ShrincsCompactOracle
import ShrincsGolfCandidate.ShrincsOracleWire

/-!
# Executable lowering to the contest hash oracle

Every typed primitive issues one framed raw query, with its entire input length
charged by `ShrincsGolf.Query.blocks`. Node answers use the first 16 bytes; H_msg uses
the first 24. This is a new raw-oracle instantiation, not the FIPS SHA2 byte format.

Public seeds remain in every tweakable-hash/secret-PRF request. A checked 10-byte
address representation avoids an extra block on binary hashes. The check decodes
the proposed compact representation and compares all 22 original address bytes;
failure selects a separate domain carrying those original bytes in full. Thus
this optimization never silently truncates an encoded address.

PRF requests serialize structural addresses as 22 SHA2 bytes; public requests
retain the reference's checked address conversion. Security still requires the
representability and domain facts for those encodings. The compact/fallback
codec is lossless for every 22-byte input.

The simulation theorem proves lowering preserves the program's interpretation
for every raw hash function. `ShrincsRawOracleCorrectness` proves honest
correctness for every induced handler, including compact keys and serialization.
`ShrincsRawProgramBounds` proves the functional programs' input-block bounds.
Unforgeability, address-domain security and RISC-V refinement remain separate
obligations.
-/

namespace ShrincsGolfCandidate.ShrincsRawOracle

open SLHDSA OracleComp

abbrev TypedRequest := ShrincsFullOracle.Request ShrincsSha2.primitives.core
abbrev TypedSpec := ShrincsFullOracle.spec ShrincsSha2.primitives.core
abbrev RawProgram := OracleComp ShrincsGolf.HashSpec

def addressBytes (a : Adrs) : SLHDSA.Bytes 22 := ⟨a.compressSha2.toArray, by simp⟩

/-- Field widths (low bits first): 3, 36, 3, 9, 6, 17; six final zero bits. -/
def compactAddress (raw : SLHDSA.Bytes 22) : ShrincsGolf.Bytes 10 :=
  let a := Adrs.fromCompressedSha2 raw.toList
  ((BitVec.ofNat 17 a.word3 ++ (BitVec.ofNat 6 a.word2 ++
    (BitVec.ofNat 9 a.word1 ++ (BitVec.ofNat 3 a.type ++
      (BitVec.ofNat 36 a.tree ++ BitVec.ofNat 3 a.layer)))))).setWidth 80

def expandAddress (small : ShrincsGolf.Bytes 10) : SLHDSA.Bytes 22 :=
  addressBytes
    ⟨(small.extractLsb' 0 3).toNat, (small.extractLsb' 3 36).toNat,
      (small.extractLsb' 39 3).toNat, (small.extractLsb' 42 9).toNat,
      (small.extractLsb' 51 6).toNat, (small.extractLsb' 57 17).toNat⟩

abbrev AddressWire := Sum (ShrincsGolf.Bytes 10) (SLHDSA.Bytes 22)

def encodeAddress (raw : SLHDSA.Bytes 22) : AddressWire :=
  let small := compactAddress raw
  if expandAddress small = raw then .inl small else .inr raw

def decodeAddress : AddressWire → SLHDSA.Bytes 22
  | .inl small => expandAddress small
  | .inr raw => raw

@[simp] theorem decode_encodeAddress (raw : SLHDSA.Bytes 22) :
    decodeAddress (encodeAddress raw) = raw := by
  dsimp only [encodeAddress]
  split <;> simp_all [decodeAddress]

theorem encodeAddress_injective : Function.Injective encodeAddress := by
  intro a b h
  have := congrArg decodeAddress h
  simpa using this

/-- Exact bit ranges admitted by the short address format. -/
def CompactFits (a : Adrs) : Prop :=
  a.layer < 8 ∧ a.tree < 2^36 ∧ a.type < 8 ∧
    a.word1 < 512 ∧ a.word2 < 64 ∧ a.word3 < 2^17

theorem expand_compactAddress (a : Adrs) (h : CompactFits a) :
    expandAddress (compactAddress (addressBytes a)) = addressBytes a := by
  rcases h with ⟨hl, ht, hy, h1, h2, h3⟩
  have hdecode : Adrs.fromCompressedSha2 (addressBytes a).toList = a := by
    simpa [addressBytes] using Adrs.fromCompressedSha2_compressSha2 a
      (by simp [Adrs.Fits]; omega) (by simp [Adrs.Fits]; omega)
      (by simp [Adrs.Fits]; omega) (by simp [Adrs.Fits]; omega)
      (by simp [Adrs.Fits]; omega) (by simp [Adrs.Fits]; omega)
  simp only [compactAddress, hdecode, expandAddress]
  congr 1
  apply Adrs.ext <;>
    simp (disch := omega) only [BitVec.extractLsb'_setWidth_of_le,
      BitVec.extractLsb'_append_eq_of_add_le, BitVec.extractLsb'_append_eq_of_le,
      BitVec.extractLsb'_eq_self, BitVec.toNat_ofNat] <;>
    norm_num only [Nat.reduceAdd, Nat.reduceSub, BitVec.extractLsb'_eq_self,
      BitVec.toNat_ofNat] <;> omega

theorem encodeAddress_compact (a : Adrs) (h : CompactFits a) :
    encodeAddress (addressBytes a) = .inl (compactAddress (addressBytes a)) := by
  simp [encodeAddress, expand_compactAddress a h]

def frame (domain : BitVec 8) (payload : List Byte) : ShrincsGolf.Query :=
  ShrincsOracleWire.encode domain (ShrincsBytes.pack (n := payload.length) ⟨payload.toArray, by simp⟩)

theorem frame_blocks (domain : BitVec 8) (payload : List Byte) :
    (frame domain payload).blocks = ShrincsOracleWire.blocks payload.length :=
  ShrincsOracleWire.encoded_blocks _ _

/-- Domains 0/4 are compact/full public hashes; 1/5 are compact/full secret PRFs. -/
def tweakRequest (smallDomain fullDomain : BitVec 8) (pk : ShrincsSha2.Node)
    (adrs : SLHDSA.Bytes 22) (tail : List Byte) : ShrincsGolf.Query :=
  match encodeAddress adrs with
  | .inl small => frame smallDomain (pk.toList ++ (ShrincsBytes.unpack small).toList ++ tail)
  | .inr full => frame fullDomain (pk.toList ++ full.toList ++ tail)

def request : TypedRequest → ShrincsGolf.Query
  | .publicHash (.thash pk adrs xs) =>
      tweakRequest 0 4 pk adrs (xs.flatMap Vector.toList)
  | .publicHash (.hmsg r pk root message) =>
      frame 3 (r.toList ++ pk.toList ++ root.toList ++ message)
  | .prf pk sk adrs => tweakRequest 1 5 pk (addressBytes adrs) sk.toList
  | .prfmsg sk randomizer message => frame 2 (sk.toList ++ randomizer.toList ++ message)

def output (q : TypedRequest) (raw : BitVec 256) : TypedSpec q :=
  match q with
  | .publicHash (.hmsg _ _ _ _) => ShrincsBytes.unpack (raw.extractLsb' 0 192)
  | .publicHash (.thash _ _ _) => ShrincsBytes.unpack (raw.extractLsb' 0 128)
  | .prf _ _ _ => ShrincsBytes.unpack (raw.extractLsb' 0 128)
  | .prfmsg _ _ _ => ShrincsBytes.unpack (raw.extractLsb' 0 128)

def handler : QueryImpl TypedSpec RawProgram :=
  fun q => output q <$> query (spec := ShrincsGolf.HashSpec) (request q)

def lower {α : Type} (program : OracleComp TypedSpec α) : RawProgram α :=
  simulateQ handler program

def answers (hash : ShrincsGolf.Hash) : QueryImpl TypedSpec Id :=
  fun q => simulateQ hash (handler q)

theorem interpret_lower (hash : ShrincsGolf.Hash) {α : Type} (program : OracleComp TypedSpec α) :
    simulateQ hash (lower program) = simulateQ (answers hash) program := by
  induction program using OracleComp.inductionOn with
  | pure x => rfl
  | query_bind q next ih =>
      simp only [lower, simulateQ_bind, simulateQ_query, answers]
      simp only [lower] at ih
      simp only [simulateQ_map, ih]

theorem handler_calls (q : TypedRequest) : IsTotalQueryBound (handler q) 1 := by
  simp [handler, IsTotalQueryBound]

/-- Each primitive becomes one raw call; input block counts are a different cost. -/
theorem lower_calls {α : Type} (program : OracleComp TypedSpec α) {budget : Nat}
    (h : IsTotalQueryBound program budget) : IsTotalQueryBound (lower program) budget := by
  simpa [lower] using h.simulateQ_of_step_le (step := 1) handler_calls

/-- Structural input-block accounting over every possible raw oracle response. -/
def BlockBound {α : Type} (program : RawProgram α) (budget : Nat) : Prop :=
  IsQueryBound program budget (fun q b => q.blocks ≤ b) (fun q b => b - q.blocks)

/-- Charge each typed primitive by the exact raw request produced by its lowering. -/
def TypedBlockBound {α : Type} (program : OracleComp TypedSpec α) (budget : Nat) : Prop :=
  IsQueryBound program budget (fun q b => (request q).blocks ≤ b)
    (fun q b => b - (request q).blocks)

theorem lower_blocks {α : Type} (program : OracleComp TypedSpec α) {budget : Nat}
    (h : TypedBlockBound program budget) : BlockBound (lower program) budget := by
  induction program using OracleComp.inductionOn generalizing budget with
  | pure x => trivial
  | query_bind q next ih =>
      change (request q).blocks ≤ budget ∧
        (∀ u, TypedBlockBound (next u) (budget - (request q).blocks)) at h
      simp only [lower, simulateQ_bind, simulateQ_query, handler]
      change (request q).blocks ≤ budget ∧
        ∀ raw, BlockBound (lower (next (output q raw))) (budget - (request q).blocks)
      exact ⟨h.1, fun raw => ih (output q raw) (h.2 _)⟩

def keygen (publicSeed : ShrincsSha2.Node) (secret : ShrincsGolf.SecretKey) : RawProgram ShrincsGolf.PublicKey :=
  lower (ShrincsCompactOracle.keygen publicSeed secret)

theorem keygen_calls (publicSeed : ShrincsSha2.Node) (secret : ShrincsGolf.SecretKey) :
    IsTotalQueryBound (keygen publicSeed secret) 287743 := by
  apply lower_calls
  unfold ShrincsCompactOracle.keygen
  exact isTotalQueryBound_bind (n₂ := 0)
    (ShrincsFullOracle.candidate1_keygen_calls (ShrincsCompact.secretSeed secret)
      (ShrincsCompact.randomizerSeed secret) publicSeed)
    (fun keys => show IsTotalQueryBound (pure (ShrincsBytes.pack keys.1.pkRoot) :
      ShrincsCompactOracle.Program _) 0 from trivial)

def sign (publicSeed : ShrincsSha2.Node) (secret : ShrincsGolf.SecretKey) (message : ShrincsGolf.Message) :
    RawProgram ShrincsCompact.Signature :=
  lower (ShrincsCompactOracle.sign publicSeed secret message)

def expand (sig : ShrincsCompact.Signature) : RawProgram ShrincsCompact.Signature :=
  lower (ShrincsCompactOracle.expand sig)

def verify (publicSeed : ShrincsSha2.Node) (message : ShrincsGolf.Message) (root : ShrincsGolf.PublicKey)
    (sig : ShrincsCompact.Signature) : RawProgram Bool :=
  lower (ShrincsCompactOracle.verify publicSeed message root sig)

theorem sign_calls (publicSeed : ShrincsSha2.Node) (secret : ShrincsGolf.SecretKey) (message : ShrincsGolf.Message) :
    IsTotalQueryBound (sign publicSeed secret message) 1974836 :=
  lower_calls _ (ShrincsCompactOracle.sign_calls publicSeed secret message)

theorem expand_calls (sig : ShrincsCompact.Signature) : IsTotalQueryBound (expand sig) 0 :=
  lower_calls _ (ShrincsCompactOracle.expand_calls sig)

theorem tweakRequest_compact_blocks (smallDomain fullDomain : BitVec 8) (pk : ShrincsSha2.Node)
    (adrs : SLHDSA.Bytes 22) (tail : List Byte) (small : ShrincsGolf.Bytes 10)
    (h : encodeAddress adrs = .inl small) :
    (tweakRequest smallDomain fullDomain pk adrs tail).blocks =
      ShrincsOracleWire.blocks (26 + tail.length) := by
  simp [tweakRequest, h, frame_blocks, List.length_append, ← Nat.add_assoc]

theorem tweakRequest_block_cases (smallDomain fullDomain : BitVec 8) (pk : ShrincsSha2.Node)
    (adrs : SLHDSA.Bytes 22) (tail : List Byte) :
    (tweakRequest smallDomain fullDomain pk adrs tail).blocks =
        ShrincsOracleWire.blocks (26 + tail.length) ∨
      (tweakRequest smallDomain fullDomain pk adrs tail).blocks =
        ShrincsOracleWire.blocks (38 + tail.length) := by
  cases h : encodeAddress adrs <;>
    simp [tweakRequest, h, frame_blocks, ← Nat.add_assoc]

/-- Secret PRFs and unary hashes cost one block; T_35 costs ten.
T_10 costs three with a compact address and four with the full-width fallback. -/
theorem tweakRequest_fixed_blocks (smallDomain fullDomain : BitVec 8) (pk : ShrincsSha2.Node)
    (adrs : SLHDSA.Bytes 22) (tail : List Byte) :
    (tail.length = 16 → (tweakRequest smallDomain fullDomain pk adrs tail).blocks = 1) ∧
    (tail.length = 160 → (tweakRequest smallDomain fullDomain pk adrs tail).blocks = 3 ∨
      (tweakRequest smallDomain fullDomain pk adrs tail).blocks = 4) ∧
    (tail.length = 560 → (tweakRequest smallDomain fullDomain pk adrs tail).blocks = 10) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro hlen
    rcases tweakRequest_block_cases smallDomain fullDomain pk adrs tail with h | h
    all_goals
      simp only [hlen, ShrincsOracleWire.blocks, Nat.reduceAdd, Nat.reduceDiv] at h
      omega

theorem topTreeNode_compact (height index : Nat) (hh : height ≤ 9) (hi : index < 512) :
    CompactFits (xmssNodeAdrs (GeneralHypertree.layerAdrs 4 0) height index) := by
  simp [CompactFits, xmssNodeAdrs, GeneralHypertree.layerAdrs, Adrs.zero,
    Adrs.setLayerAddress, Adrs.setTreeAddress, Adrs.setTypeAndClear, AddrType.toCode,
    Adrs.setTreeHeight, Adrs.setTreeIndex]
  omega

theorem topTreeNode_blocks (pk : ShrincsSha2.Node) (height index : Nat)
    (hh : height ≤ 9) (hi : index < 512) (left right : ShrincsSha2.Node) :
    (tweakRequest 0 4 pk
      (addressBytes (xmssNodeAdrs (GeneralHypertree.layerAdrs 4 0) height index))
      (left.toList ++ right.toList)).blocks = 1 := by
  rw [tweakRequest_compact_blocks _ _ _ _ _ _
    (encodeAddress_compact _ (topTreeNode_compact height index hh hi))]
  simp [ShrincsOracleWire.blocks]

example : ShrincsOracleWire.blocks (26 + 16) = 1 ∧
    ShrincsOracleWire.blocks (26 + 32) = 1 ∧
    ShrincsOracleWire.blocks (26 + 16 * 35) = 10 ∧
    ShrincsOracleWire.blocks (26 + 16 * 10) = 3 := by decide

end ShrincsGolfCandidate.ShrincsRawOracle

#print axioms ShrincsGolfCandidate.ShrincsRawOracle.encodeAddress_injective
#print axioms ShrincsGolfCandidate.ShrincsRawOracle.encodeAddress_compact
#print axioms ShrincsGolfCandidate.ShrincsRawOracle.interpret_lower
#print axioms ShrincsGolfCandidate.ShrincsRawOracle.sign_calls
#print axioms ShrincsGolfCandidate.ShrincsRawOracle.topTreeNode_blocks
#print axioms ShrincsGolfCandidate.ShrincsRawOracle.lower_blocks

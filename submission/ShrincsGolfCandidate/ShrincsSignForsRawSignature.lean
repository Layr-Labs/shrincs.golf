import ShrincsGolfCandidate.ShrincsSignForsDecodeInputs
import ShrincsGolfCandidate.ShrincsSignForsDecodeEntry
import ShrincsGolfCandidate.ShrincsRawOracleCorrectness
/-! Interpret the reference raw signer’s randomness and FORS fields with its fixed hash function. -/
namespace ShrincsGolfCandidate.ShrincsSignForsRawSignature
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 SLHDSA OracleComp
open ShrincsFullOracle (spec)
open ShrincsFullOracle.FixedAnswer (primitives)
open ShrincsSignLoadedInputs (loaded)
open ShrincsSignForsDecodeEntry (digestAnswer)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

private theorem simulate_ofFn {ι α : Type} {qs : OracleSpec ι} (answer : QueryImpl qs Id) {n : Nat}
    (f : Fin n → OracleComp qs α) : simulateQ answer (Vector.ofFnM f) = Vector.ofFn fun i => simulateQ answer (f i) := by
  have map {k : Nat} (g : Fin k → OracleComp qs α) : simulateQ answer (Vector.ofFnM g) =
      Vector.ofFnM (fun i => simulateQ answer (g i)) := by
    induction k with
    | zero => simp [simulateQ_pure]
    | succ k ih =>
      rw [Vector.ofFnM_succ, Vector.ofFnM_succ, simulateQ_bind, ih]
      simp only [simulateQ_bind,simulateQ_pure]
  exact (map f).trans Vector.idRun_ofFnM

private theorem leaf {p : Params} (core : CorePrimitives p) (answer : QueryImpl (spec core) Id)
    (sk : core.SkSeed) (pk : core.PkSeed) (adrs : Adrs) (i : Nat) :
    simulateQ answer (ShrincsFullOracle.forsLeaf core sk pk adrs i) = forsLeaf (primitives core answer) sk pk adrs i := by
  simp only [ShrincsFullOracle.forsLeaf, simulateQ_bind, ShrincsFullOracle.FixedAnswer.prf_interpret,
    ShrincsFullOracle.FixedAnswer.f_interpret, forsLeaf_eq_f]
  rfl

private theorem node {p : Params} (core : CorePrimitives p) (answer : QueryImpl (spec core) Id)
    (pk : core.PkSeed) (adrs : Adrs) (h i : Nat) (x y : core.Y) :
    simulateQ answer (ShrincsFullOracle.forsNode core pk adrs h i x y) =
    forsNodeHash (primitives core answer) pk adrs h i x y := by
  rw [ShrincsFullOracle.forsNode, ShrincsFullOracle.FixedAnswer.h_interpret, forsNodeHash_eq_h]

private theorem fors {p : Params} (core : CorePrimitives p) (answer : QueryImpl (spec core) Id)
    (md : List SLHDSA.Byte) (sk : core.SkSeed) (pk : core.PkSeed) (adrs : Adrs) :
    simulateQ answer (ShrincsFullOracle.forsSignature core md sk pk adrs) =
      Vector.ofFn fun i : Fin p.k =>
        let sig := (forsSign (primitives core answer) md sk pk adrs)[i.val]'i.isLt
        (⟨sig.sk,sig.auth⟩ : ForsTreeSigCore p core) := by
  simp only [ShrincsFullOracle.forsSignature, simulate_ofFn, simulateQ_bind, simulateQ_pure,
    PerfectMerkleTree.simulateQ_intrinsicAuthPathM, leaf, node, ShrincsFullOracle.FixedAnswer.prf_interpret,
    forsSign_eq_ofFn, Vector.getElem_ofFn]
  rfl

def signature (hash : Hash) (sk : SecretKey) (msg : Message) : ShrincsSha2.Signature :=
  ShrincsCompact.signatureWire.symm (evalWithAnswerFn hash (ShrincsRawOracle.sign ShrincsMachine.publicSeed sk msg))

def randomness (hash : Hash) (sk : SecretKey) (msg : Message) : ShrincsSha2.Node :=
  (ShrincsWotsSecurity.rawPrimitives hash).PRFmsg (ShrincsCompact.randomizerSeed sk)
    ShrincsCompact.zeroRandomizer (ShrincsBytes.unpack msg).toList

def keys (hash : Hash) (sk : SecretKey) : ShrincsSha2.PublicKey × ShrincsSha2.SecretKey :=
  simulateQ (ShrincsRawOracle.answers hash) (ShrincsFullOracle.keygen ShrincsSha2.validated ShrincsSha2.primitives.core
    (ShrincsCompact.secretSeed sk) (ShrincsCompact.randomizerSeed sk) ShrincsMachine.publicSeed)

theorem key_parts (hash : Hash) (sk : SecretKey) : (keys hash sk).2.skSeed = ShrincsCompact.secretSeed sk ∧
    (keys hash sk).2.skPrf = ShrincsCompact.randomizerSeed sk ∧ (keys hash sk).2.pkSeed = ShrincsMachine.publicSeed ∧
    (keys hash sk).2.pkRoot = ShrincsBytes.unpack (evalWithAnswerFn hash (ShrincsRawOracle.keygen ShrincsMachine.publicSeed sk)) := by
  change _ ∧ _ ∧ _ ∧ _ = ShrincsBytes.unpack (simulateQ hash (ShrincsRawOracle.keygen _ _))
  rw [ShrincsRawOracle.keygen, ShrincsRawOracle.interpret_lower]
  simp only [keys, ShrincsFullOracle.keygen, ShrincsCompactOracle.keygen, simulateQ_bind, simulateQ_pure]
  refine ⟨rfl,rfl,rfl,?_⟩
  exact (ShrincsBytes.unpack_pack _).symm

theorem signature_eq (hash : Hash) (sk : SecretKey) (msg : Message) :
    signature hash sk msg = simulateQ (ShrincsRawOracle.answers hash) (ShrincsFullOracle.sign ShrincsSha2.validated
      ShrincsSha2.primitives.core (ShrincsBytes.unpack msg).toList (keys hash sk).2 ShrincsCompact.zeroRandomizer) := by
  change ShrincsCompact.signatureWire.symm (simulateQ hash (ShrincsRawOracle.sign _ _ _)) = _
  rw [ShrincsRawOracle.sign, ShrincsRawOracle.interpret_lower]
  simp only [ShrincsCompactOracle.sign, simulateQ_bind, simulateQ_pure]
  exact ShrincsCompact.signatureWire.symm_apply_apply _

theorem digest (hash : Hash) (sk : SecretKey) (msg : Message) :
    (ShrincsWotsSecurity.rawPrimitives hash).Hmsg (randomness hash sk msg) ShrincsMachine.publicSeed
      (keys hash sk).2.pkRoot (ShrincsBytes.unpack msg).toList =
    ShrincsBytes.unpack ((digestAnswer hash (loaded sk msg)).extractLsb' 0 192) := by
  rw [(key_parts hash sk).2.2.2]
  exact (ShrincsSignPrefixRefinement.digest_value hash sk msg).symm

theorem randomness_field (hash : Hash) (sk : SecretKey) (msg : Message) :
    (signature hash sk msg).randomness = randomness hash sk msg := by
  rw [signature_eq]
  simp only [ShrincsFullOracle.sign, simulateQ_bind, simulateQ_pure]
  change (ShrincsWotsSecurity.rawPrimitives hash).PRFmsg (keys hash sk).2.skPrf _ _ = _
  rw [(key_parts hash sk).2.1]
  rfl

theorem fors_field (hash : Hash) (sk : SecretKey) (msg : Message) :
    let parts := ShrincsForsRefinement.digestParts (digestAnswer hash (loaded sk msg))
    let sig := forsSign (ShrincsWotsSecurity.rawPrimitives hash) parts.md.toList (ShrincsCompact.secretSeed sk)
      ShrincsMachine.publicSeed parts.forsAdrs
    (signature hash sk msg).fors = Vector.ofFn fun i : Fin 10 => ⟨(sig[i.val]'i.isLt).sk,(sig[i.val]'i.isLt).auth⟩ := by
  dsimp only
  rw [signature_eq]
  simp only [ShrincsFullOracle.sign, simulateQ_bind, simulateQ_pure]
  let m := (ShrincsBytes.unpack msg).toList
  let a := digestAnswer hash (loaded sk msg)
  have hk := key_parts hash sk
  have hr : simulateQ (ShrincsRawOracle.answers hash) (ShrincsFullOracle.prfmsg ShrincsSha2.primitives.core
      (keys hash sk).2.skPrf ShrincsCompact.zeroRandomizer m) = randomness hash sk msg := by rw [hk.2.1]; rfl
  have hd : simulateQ (ShrincsRawOracle.answers hash) (ShrincsFullOracle.publicProgram ShrincsSha2.primitives.core
      (PublicHash.hmsg ShrincsSha2.primitives.core (randomness hash sk msg) (keys hash sk).2.pkSeed (keys hash sk).2.pkRoot m)) =
      ShrincsBytes.unpack (a.extractLsb' 0 192) := by
    rw [hk.2.2.1, ShrincsFullOracle.FixedAnswer.public_interpret, PublicHash.simulateQ_hmsg]
    exact digest hash sk msg
  change (simulateQ (ShrincsRawOracle.answers hash) (ShrincsFullOracle.forsSignature ShrincsSha2.primitives.core
    _ (keys hash sk).2.skSeed (keys hash sk).2.pkSeed _)) = _
  rw [hr,hd,hk.1,hk.2.2.1,fors]
  rfl
end ShrincsGolfCandidate.ShrincsSignForsRawSignature
#print axioms ShrincsGolfCandidate.ShrincsSignForsRawSignature.fors_field

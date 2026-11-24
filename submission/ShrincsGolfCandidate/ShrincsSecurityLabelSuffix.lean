import ShrincsGolfCandidate.ShrincsSecuritySignerDigest
import ShrincsGolfCandidate.ShrincsSecurityLabelSignature
import ShrincsGolfCandidate.ShrincsSignRawHypertreeLayers
/-! Evaluate the exact signing suffix, for arbitrary raw randomizer and digest answers. -/
namespace ShrincsGolfCandidate.ShrincsSecurityLabelSuffix
open ShrincsGolf SLHDSA OracleComp ShrincsSecurityDigestSignature ShrincsSecurityLabelSignature
open ShrincsFullOracle (spec)
open ShrincsFullOracle.FixedAnswer (primitives)
open ShrincsSecurityCircuitWots (pub)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 24000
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


abbrev core := ShrincsSha2.primitives.core

def suffix (seed : ShrincsSha2.Node) (r d : BitVec 256) : ShrincsCompactOracle.Program ShrincsCompact.Signature := do
  let p := ShrincsSecurityDigestSemantics.digest d
  let f ← ShrincsFullOracle.forsSignature core p.md.toList seed pub p.forsAdrs
  let m ← ShrincsFullOracle.publicProgram core (forsPkFromSigM core f p.md.toList pub p.forsAdrs)
  let h ← ShrincsFullOracle.hypertreeSign ShrincsSha2.validated core m seed pub p
  return ShrincsCompact.signatureWire ⟨ShrincsBytes.unpack (r.extractLsb' 0 128), f,h⟩

theorem realize (sk : SecretKey) (r d : BitVec 256) : simulateQ (ShrincsPrivateSigning.realize sk) (ShrincsSecuritySignerDigest.afterDigest r d) = ShrincsRawOracle.lower (suffix (ShrincsCompact.secretSeed sk) r d) := by
  change simulateQ (ShrincsPrivateSigning.realize sk) (ShrincsPrivateSigning.lower (suffix (ShrincsBytes.unpack (0 : BitVec 128)) r d)) = _
  rw [ShrincsPrivateSigning.realize_lower]; apply congrArg ShrincsRawOracle.lower
  simp only [suffix,simulateQ_bind,simulateQ_pure,ShrincsSecretRelabel.public_simulation,ShrincsSecretRelabel.forsSignature_simulation]
  apply bind_congr; intro f; apply bind_congr; intro m
  rw [ShrincsSecretRelabel.hypertreeSign_simulation ShrincsSha2.validated core pub (ShrincsCompact.secretSeed sk) (ShrincsBytes.unpack (0 : BitVec 128)) m (ShrincsSecurityDigestSemantics.digest d)]

private theorem forest_map (hash : Hash) (sk : SecretKey) (p : Parts) : simulateQ (ShrincsRawOracle.answers hash) (ShrincsFullOracle.forsSignature core p.md.toList (ShrincsCompact.secretSeed sk) pub p.forsAdrs) =
    (honestForest hash sk p).map (fun u => (⟨u.sk,u.auth⟩ : ForsTreeSigCore ShrincsSha2.params core)) := by
  rw [fors]; apply Vector.ext; intro i hi; rw [Vector.getElem_ofFn,Vector.getElem_map]; rfl

private theorem recover (hash : Hash) (sk : SecretKey) (p : Parts) :
    let f := (honestForest hash sk p).map (fun u => (⟨u.sk,u.auth⟩ : ForsTreeSigCore ShrincsSha2.params core))
    simulateQ (ShrincsRawOracle.answers hash) (ShrincsFullOracle.publicProgram core (forsPkFromSigM core f p.md.toList pub p.forsAdrs)) = forestKey hash p (honestForest hash sk p) := by
  dsimp only
  rw [ShrincsFullOracle.FixedAnswer.public_interpret,simulateQ_forsPkFromSigM_withPublicHash,PublicHash.impl_withPublicHash]
  rw [ShrincsSecurityRecoveryTransport.forest,Vector.map_map]; change forsPkFromSig _ ((honestForest hash sk p).map id) _ _ _ = _; rw [Vector.map_id]; rfl

theorem honest (hash : Hash) (sk : SecretKey) (r d : BitVec 256) : evalWithAnswerFn hash (simulateQ (ShrincsPrivateSigning.realize sk) (ShrincsSecuritySignerDigest.afterDigest r d)) = honestWire hash sk r d := by
  change simulateQ hash (simulateQ (ShrincsPrivateSigning.realize sk) _) = _
  rw [realize,ShrincsRawOracle.interpret_lower]
  let p := ShrincsSecurityDigestSemantics.digest d
  let ans := ShrincsRawOracle.answers hash
  let seed := ShrincsCompact.secretSeed sk
  let f := simulateQ ans (ShrincsFullOracle.forsSignature core p.md.toList seed pub p.forsAdrs)
  let m := simulateQ ans (ShrincsFullOracle.publicProgram core (forsPkFromSigM core f p.md.toList pub p.forsAdrs))
  have hm : m = forestKey hash p (honestForest hash sk p) := by dsimp only [m,f,ans,seed]; rw [forest_map]; exact recover hash sk p
  have hh : simulateQ ans (ShrincsFullOracle.hypertreeSign ShrincsSha2.validated core m seed pub p) = (honestHypertree hash sk p).map (original hash) := by
    exact (ShrincsSignRawHypertreeLayers.hypertree ShrincsSha2.validated core ans m seed pub p).trans (congrArg (fun msg => (GeneralHypertree.sign ShrincsSha2.validated (ShrincsWotsSecurity.rawPrimitives hash) msg seed pub p).map (original hash)) hm)
  simp only [suffix,simulateQ_bind,simulateQ_pure]
  change ShrincsCompact.signatureWire ⟨_,f,simulateQ ans (ShrincsFullOracle.hypertreeSign ShrincsSha2.validated core m seed pub p)⟩ = _
  rw [hh]; exact congrArg (fun v => ShrincsCompact.signatureWire ⟨ShrincsBytes.unpack (r.extractLsb' 0 128),v,_⟩) (forest_map hash sk p)

theorem signature (hash : Hash) (sk : SecretKey) (r d : BitVec 256) : evalWithAnswerFn hash (simulateQ (ShrincsPrivateSigning.realize sk) (ShrincsSecuritySignerDigest.afterDigest r d)) = (ShrincsSecurityLabelSign.labelSign (ShrincsSecurityLabelFields.Read hash sk) r d).run :=
  (honest hash sk r d).trans (ShrincsSecurityLabelSignature.signature hash sk r d).symm
end ShrincsGolfCandidate.ShrincsSecurityLabelSuffix
#print axioms ShrincsGolfCandidate.ShrincsSecurityLabelSuffix.signature

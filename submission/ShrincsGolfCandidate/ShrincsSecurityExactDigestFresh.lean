import ShrincsGolfCandidate.ShrincsSecuritySignedDigestFields
import ShrincsGolfCandidate.ShrincsSecurityDigestCoverage
import ShrincsGolfCandidate.ShrincsSecurityDigestSemantics
/-! Relate exact digest-specific fields to strong freshness, the logged exposed FORS coordinates, and the verifier's unrevealed private leaf input. -/
namespace ShrincsGolfCandidate.ShrincsSecurityExactDigestFresh
open ShrincsGolf SLHDSA ShrincsSecurityDigestSignature ShrincsSecuritySignedDigestFields
open ShrincsSecurityDigestUniform ShrincsSecurityDigestCoverage ShrincsWotsSecurity ShrincsSecurityRecoveryTransport
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 32768
abbrev Bits := ShrincsGolf.Bytes 5776
abbrev Log := SigningLog ShrincsContract.sizes

def transcript (hash : Hash) (sk : SecretKey) (log : Log) : Prop := ∀ e ∈ log, e.2 = some (answer hash sk e.1)

def history (hash : Hash) (sk : SecretKey) (log : Log) : History := log.map fun e => parse (hash (coordinate hash sk e.1 (answer hash sk e.1)))

def Exact (hash : Hash) (sk : SecretKey) (m : Message) (bits : Bits) : Prop :=
  let p := parts hash sk m bits
  wireForest hash bits = honestForest hash sk p ∧ wireHypertree hash bits = honestHypertree hash sk p

private theorem unmap {α β : Type} {n : Nat} (f : α → β) (inj : Function.Injective f) {s t : Vector α n}
    (h : s.map f = t.map f) : s=t := by
  apply Vector.ext
  intro i hi
  apply inj
  have hv := congrArg (fun v : Vector β n => v[i]) h
  simpa only [Vector.getElem_map] using hv

private theorem wire_eq (hash : Hash) (s t : Bits) (hr : (ShrincsSignatureSlices.decode s).randomness = (ShrincsSignatureSlices.decode t).randomness)
    (hf : wireForest hash s = wireForest hash t) (hh : wireHypertree hash s = wireHypertree hash t) : s=t := by
  let core := ShrincsSha2.primitives.core
  let a := ShrincsRawOracle.answers hash
  have f : Function.Injective (treeSig core a) := by intro x y h; cases x; cases y; cases h; rfl
  have g : Function.Injective (xmssSig core a) := by intro x y h; cases x; cases y; cases h; rfl
  have he := unmap _ f hf
  have hx := unmap _ g hh
  apply ShrincsCompact.signatureWire.symm.injective
  generalize hs : ShrincsSignatureSlices.decode s = u at hr he hx ⊢
  generalize ht : ShrincsSignatureSlices.decode t = v at hr he hx ⊢
  cases u; cases v; cases hr; cases he; cases hx; rfl

/-- For the exact-field branch, hitting a previously signed H_msg coordinate is exactly a logged pair. -/
theorem new_coordinate (hash : Hash) (sk : SecretKey) (log : Log) (m : Message) (bits : Bits)
    (correct : transcript hash sk log) (fresh : ¬ log.Contains m bits) (exactFields : Exact hash sk m bits) :
    ∀ e ∈ log, coordinate hash sk m bits ≠ coordinate hash sk e.1 (answer hash sk e.1) := by
  intro e he same
  have inject := ShrincsRawEncoding.hmsg_injective same
  have hm : m = e.1 := (ShrincsBytes.equiv 32).symm.injective (Vector.toList_inj.mp inject.2.2.2)
  have hp : parts hash sk m bits = parts hash sk e.1 (answer hash sk e.1) := by rw [parts_at,parts_at,same]
  have hf := exactFields.1.trans ((congrArg (honestForest hash sk) hp).trans (forest_field hash sk e.1).symm)
  have hh := exactFields.2.trans ((congrArg (honestHypertree hash sk) hp).trans (hypertree_field hash sk e.1).symm)
  have hw := wire_eq hash bits (answer hash sk e.1) inject.1 hf hh
  exact fresh ⟨e,he,hm.symm,(correct e he).trans (congrArg some hw.symm)⟩

def privAddress (p : Parts) (i : Fin 10) : Adrs := forsSkAdrs p.forsAdrs (ShrincsForsSecurity.index (p := ShrincsSha2.params) p.md.toList i)
def leafAddress (p : Parts) (i : Fin 10) : Adrs := forsNodeAdrs p.forsAdrs 0 (ShrincsForsSecurity.index (p := ShrincsSha2.params) p.md.toList i)

def HiddenLeaf (hash : Hash) (sk : SecretKey) (m : Message) (bits : Bits) (log : Log) : Prop :=
  let p := parts hash sk m bits
  let fields := parse (hash (coordinate hash sk m bits))
  ∃ i : Fin 10, fields.2 i ∉ revealed (history hash sk log) fields.1 i ∧
    (wireForest hash bits)[i.val].sk = (rawPrimitives hash).PRF ShrincsMachine.publicSeed (ShrincsCompact.secretSeed sk) (privAddress p i) ∧
    ShrincsRawOracle.request (.publicHash (.thash ShrincsMachine.publicSeed ((rawPrimitives hash).adrsToKey (leafAddress p i))
      [(wireForest hash bits)[i.val].sk])) = ShrincsRawOracle.request (.publicHash (.thash ShrincsMachine.publicSeed
        ((rawPrimitives hash).adrsToKey (leafAddress p i)) [(rawPrimitives hash).PRF ShrincsMachine.publicSeed (ShrincsCompact.secretSeed sk) (privAddress p i)]))

private theorem honest_secret (hash : Hash) (sk : SecretKey) (p : Parts) (i : Fin 10) :
    (honestForest hash sk p)[i.val].sk = (rawPrimitives hash).PRF ShrincsMachine.publicSeed (ShrincsCompact.secretSeed sk) (privAddress p i) := by
  rw [honestForest,forsSign_eq_ofFn,Vector.getElem_ofFn]; rfl

attribute [local irreducible] parts coordinate wireForest honestForest privAddress leafAddress history parse

theorem exact_field (hash : Hash) (sk : SecretKey) (log : Log) (m : Message) (bits : Bits)
    (correct : transcript hash sk log) (fresh : ¬ log.Contains m bits) (exactFields : Exact hash sk m bits) :
    (∀ e ∈ log, coordinate hash sk m bits ≠ coordinate hash sk e.1 (answer hash sk e.1)) ∧
    (covered (history hash sk log) (parse (hash (coordinate hash sk m bits))) ∨ HiddenLeaf hash sk m bits log) := by
  refine ⟨new_coordinate hash sk log m bits correct fresh exactFields,?_⟩
  by_cases reuse : covered (history hash sk log) (parse (hash (coordinate hash sk m bits)))
  · exact Or.inl reuse
  change ¬ ∀ i, _ at reuse
  push Not at reuse
  obtain ⟨i,hi⟩ := reuse
  have hf := exactFields.1
  let p := parts hash sk m bits
  have secret : (wireForest hash bits)[i.val].sk = (rawPrimitives hash).PRF ShrincsMachine.publicSeed (ShrincsCompact.secretSeed sk) (privAddress p i) :=
    (congrArg (fun f : FSig hash => f[i.val].sk) hf).trans (honest_secret hash sk p i)
  exact Or.inr ⟨i,hi,secret,by rw [secret]⟩
end ShrincsGolfCandidate.ShrincsSecurityExactDigestFresh
#print axioms ShrincsGolfCandidate.ShrincsSecurityExactDigestFresh.exact_field

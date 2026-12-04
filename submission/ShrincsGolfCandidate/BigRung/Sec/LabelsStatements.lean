/-
GAME-F stream: FARMABLE statements (exact, typechecked Props, no proof here). Each is self-contained and can be
proved in parallel by another worker; GAME-F consumes them as hypotheses until then.

* `OrphanRow`: the orphan-row lemma of H8 (pure fact about `Spec.sign` and its searches): two messages whose
  digest searches succeed with digests in the same instance `idx` either both get a signature or both fail.
  (A failed layer search is a function of the oracle, the instance and the forest root, not of the message.)
  Depends on: `Spec/Sign.lean` (`sign`, `search`, `layersSign`), `Spec/Forest.lean` (`forest`: its root does
  not depend on the selected children / words), `Spec.eval`.
* `StartOf` + `LabelsNode`, `LabelsSlot`: identification of GAME-B's honest table (`CircuitScheme.honestTable`)
  with EXT's honest values of `FS hash sk` (`Sec/Extract/{Scheme,SpecInstance}.lean`), by site class.
  Depends on: `Sec/CircuitScheme.lean` (`honestTable_source`, `honestTable_eq`), `Sec/Sites.lean`
  (`Site`, `Site.input`), `Sec/Extract/SpecInstance.lean` (`schemeOf`, `FS`), `Sec/Extract/SpecHonest.lean`.
-/
import ShrincsGolfCandidate.BigRung.Sec.CircuitScheme
import ShrincsGolfCandidate.BigRung.Sec.Extract.FrozenMain

namespace ShrincsGolfCandidate.BigRung.Sec.LabelsStatements

open ShrincsGolf
open ShrincsGolfCandidate.BigRung
open ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge (FS)

/-- **Orphan rows (farmable).** -/
def OrphanRow : Prop :=
  ∀ (hash : Hash) (sk : SecretKey) (m m' : Message) (dctr dctr' : ℕ) (f f' : Spec.Gen.DigestFields),
    Spec.eval hash (Spec.search (Spec.digestInput (Spec.T128 (hash (Spec.randQuery sk m))) m)
        Spec.frozen.parseDigest 0 (2 ^ Spec.frozen.dctrBits)) = some (dctr, f) →
    Spec.eval hash (Spec.search (Spec.digestInput (Spec.T128 (hash (Spec.randQuery sk m'))) m')
        Spec.frozen.parseDigest 0 (2 ^ Spec.frozen.dctrBits)) = some (dctr', f') →
    f.idx = f'.idx →
    ((Spec.eval hash (Spec.sign Spec.frozen sk m)).isSome ↔ (Spec.eval hash (Spec.sign Spec.frozen sk m')).isSome)

/-- The start values of the planted table under `hash` and `sk`: the OSEED / FSEED answers (the sources). -/
noncomputable def startOf (hash : Hash) (sk : SecretKey) : Sec.BlindRates.Table Sec.Sites.sites.Site
  | .oseed i q c => hash (Spec.seedQuery (Spec.wordAH 1 i.val 0 q.toNat) c.val sk)
  | .fseed idx gc g c => hash (Spec.seedQuery (Spec.wordAF 6 gc.toNat g.val idx.toNat) c.val sk)
  | _ => 0

/-- **Node labels = EXT's honest node values (farmable).** OPK, FPK and the forest key; ONODE / FNODE at
height `e+1` (the planted node of height index `e` is the node one level above the leaves at `e = 0`). -/
def LabelsNode : Prop :=
  ∀ (hash : Hash) (sk : SecretKey),
    (∀ i q, Spec.T128 (CircuitScheme.honestTable hash (startOf hash sk) (.opk i q)) =
        (FS hash sk).opkH i.val q.toNat) ∧
    (∀ i e g, Spec.T128 (CircuitScheme.honestTable hash (startOf hash sk) (.onode i e g)) =
        (FS hash sk).onodeH i.val (e.val + 1) g.toNat) ∧
    (∀ idx gc, Spec.T128 (CircuitScheme.honestTable hash (startOf hash sk) (.fpk idx gc)) =
        (FS hash sk).fpkH idx.toNat gc.toNat)

end ShrincsGolfCandidate.BigRung.Sec.LabelsStatements

import ShrincsGolfCandidate.ShrincsVerifyReferenceFormula
import ShrincsGolfCandidate.ShrincsHypertreeSecurity

/-! Bind a changed signature on a stored message with the same randomizer
through all 5776 wire bytes of the candidate's actual verifier. -/
namespace ShrincsGolfCandidate.ShrincsSecurityStoredSignature
open ShrincsGolf SLHDSA ShrincsForsSecurity PerfectMerkleTree
open ShrincsSignatureSlices (decode)
open ShrincsForsAuthRecovery (publicPrimitives)
open ShrincsForsRefinement (digestParts)
open ShrincsForsLoopSetup (digestAnswer)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

/-- Distinct verified FORS openings at the same digest produce a collision
at a selected leaf hash, an internal tree hash, or the roots compression. -/
def ForestBreak {p : Params} (prim : Primitives p) (pk : prim.PkSeed) (adrs : Adrs) (md : List SLHDSA.Byte) : Prop :=
  (∃ x y : Vector prim.Y p.k, x ≠ y ∧ prim.Tl pk (forsPkAdrs adrs) x.toList = prim.Tl pk (forsPkAdrs adrs) y.toList) ∨
  ∃ i : Fin p.k,
    (∃ x y : prim.Y, x ≠ y ∧ prim.F pk (forsNodeAdrs adrs 0 (index md i)) x =
      prim.F pk (forsNodeAdrs adrs 0 (index md i)) y) ∨
    (∃ h, 0 < h ∧ h ≤ p.a ∧ ∃ x y : prim.Y × prim.Y, x ≠ y ∧
      forsNodeHash prim pk adrs h (index md i / 2^h) x.1 x.2 =
      forsNodeHash prim pk adrs h (index md i / 2^h) y.1 y.2)

theorem forest {p : Params} (prim : Primitives p) (pk : prim.PkSeed) (adrs : Adrs) (md : List SLHDSA.Byte)
    (s t : ForsSigCore p prim.core) (changed : s ≠ t)
    (same : forsPkFromSig prim s md pk adrs = forsPkFromSig prim t md pk adrs) :
    ForestBreak prim pk adrs md := by
  classical
  let rs := recoveredRoots prim pk adrs md s
  let rt := recoveredRoots prim pk adrs md t
  by_cases he : rs = rt
  · right
    have neq : ∃ i : Fin p.k, s[i.val] ≠ t[i.val] := by
      by_contra hn
      push Not at hn
      exact changed (Vector.ext (fun i hi => hn ⟨i,hi⟩))
    obtain ⟨i,hi⟩ := neq
    refine ⟨i,?_⟩
    let f := prim.F pk (forsNodeAdrs adrs 0 (index md i))
    by_cases eq : (f s[i.val].sk,s[i.val].auth) = (f t[i.val].sk,t[i.val].auth)
    · left
      refine ⟨s[i.val].sk,t[i.val].sk,?_,congrArg Prod.fst eq⟩
      intro hs
      have ha := congrArg Prod.snd eq
      have pair_eq (u v : ForsTreeSigCore p prim.core) (hh : u.sk = v.sk) (hp : u.auth = v.auth) : u = v := by
        cases u; cases v; simp_all
      exact hi (pair_eq _ _ hs ha)
    · right
      have h := congrArg (fun roots : Vector prim.Y p.k => roots[i.val]) he
      simp only [rs,rt,recoveredRoots, Vector.getElem_ofFn] at h
      exact ShrincsXmssSecurity.opening_collision (forsNodeHash prim pk adrs) (index md i)
        (f s[i.val].sk) (f t[i.val].sk) s[i.val].auth t[i.val].auth eq h
  · left
    exact ⟨rs,rt,he,by simpa only [rs,rt,recoveredRoots,index,forsPkFromSig_eq_tl] using same⟩

theorem stored (hash : Hash) (m : Message) (pk : ShrincsGolf.PublicKey) (s t : ShrincsCompact.Signature)
    (changed : s ≠ t) (rand : (decode s).randomness = (decode t).randomness)
    (valid_s : evalWithAnswerFn hash (ShrincsRawOracle.verify ShrincsMachine.publicSeed m pk s) = true)
    (valid_t : evalWithAnswerFn hash (ShrincsRawOracle.verify ShrincsMachine.publicSeed m pk t) = true) :
    let p := publicPrimitives hash
    let parts := digestParts (digestAnswer hash m pk s)
    ForestBreak p ShrincsMachine.publicSeed parts.forsAdrs parts.md.toList ∨
      ∃ loc : LayerPosition ShrincsSha2.validated, ShrincsHypertreeSecurity.LayerBreak ShrincsSha2.validated p ShrincsMachine.publicSeed loc := by
  let p := publicPrimitives hash
  let parts := digestParts (digestAnswer hash m pk s)
  let recovery (u : ShrincsCompact.Signature) := forsPkFromSig p (decode u).fors parts.md.toList ShrincsMachine.publicSeed parts.forsAdrs
  have hd : digestAnswer hash m pk s = digestAnswer hash m pk t := by
    unfold digestAnswer
    change (evalWithAnswerFn hash (OracleSpec.query (spec := HashSpec) (ShrincsRawOracle.request (.publicHash (.hmsg (decode s).randomness _ _ _))))) = _
    rw [rand]
  rw [ShrincsVerifyReferenceFormula.raw_formula, decide_eq_true_eq] at valid_s valid_t
  have roots := valid_s.trans valid_t.symm
  unfold ShrincsVerifyReferenceFormula.root at roots
  rw [←hd] at roots
  by_cases he : (recovery s,(decode s).hypertree) = (recovery t,(decode t).hypertree)
  · left
    apply forest p ShrincsMachine.publicSeed parts.forsAdrs parts.md.toList (decode s).fors (decode t).fors _ (congrArg Prod.fst he)
    intro hs
    have ht := congrArg Prod.snd he
    apply changed
    apply ShrincsCompact.signatureWire.symm.injective
    have sigEq (u v : ShrincsSha2.Signature) (h1 : u.randomness = v.randomness) (h2 : u.fors = v.fors)
        (h3 : u.hypertree = v.hypertree) : u = v := by cases u; cases v; simp_all
    exact sigEq _ _ rand hs ht
  · right
    exact ShrincsHypertreeSecurity.strong_forgery_witness ShrincsSha2.validated p ⟨fun _ _ h => h⟩
      ShrincsMachine.publicSeed parts (recovery s) (recovery t) (decode s).hypertree (decode t).hypertree he roots

end ShrincsGolfCandidate.ShrincsSecurityStoredSignature
#print axioms ShrincsGolfCandidate.ShrincsSecurityStoredSignature.forest
#print axioms ShrincsGolfCandidate.ShrincsSecurityStoredSignature.stored

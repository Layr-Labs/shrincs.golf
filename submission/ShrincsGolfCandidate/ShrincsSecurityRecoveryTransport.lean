import ShrincsGolfCandidate.ShrincsFullOracleCorrectness
/-! Reinterpret public verification under the complete fixed raw-answer primitive bundle. -/
namespace ShrincsGolfCandidate.ShrincsSecurityRecoveryTransport
open SLHDSA SLHDSA.GeneralHypertree ShrincsFullOracle ShrincsFullOracle.FixedAnswer

variable {p : Params}

def treeSig (core : CorePrimitives p) (answer : QueryImpl (spec core) Id) (s : ForsTreeSigCore p core) : ForsTreeSigCore p (primitives core answer).core := ⟨s.sk,s.auth⟩

def xmssSig (core : CorePrimitives p) (answer : QueryImpl (spec core) Id) (s : XmssSig p core) : XmssSig p (primitives core answer).core := ⟨s.wots,s.auth⟩

theorem forest (core : CorePrimitives p) (answer : QueryImpl (spec core) Id) (s : ForsSigCore p core)
    (md : List Byte) (pk : core.PkSeed) (a : Adrs) : forsPkFromSig (publicPrimitives core answer) s md pk a =
    forsPkFromSig (primitives core answer) (s.map (treeSig core answer)) md pk a := by
  rw [forsPkFromSig_eq_tl,forsPkFromSig_eq_tl]
  have nodes : forsNodeHash (publicPrimitives core answer) pk a = forsNodeHash (primitives core answer) pk a := by
    funext h i x y
    rw [forsNodeHash_eq_h,forsNodeHash_eq_h]
  simp only [nodes,Vector.getElem_map,treeSig]

private theorem tail_map {α β : Type} {n : Nat} (f : α → β) (s : Vector α (n+1)) : (s.map f).tail = s.tail.map f := by
  apply Vector.ext
  intro i hi
  simp [Vector.tail,Nat.add_comm]

theorem layers (vp : ValidatedParams) (core : CorePrimitives vp.params) (answer : QueryImpl (spec core) Id)
    (pk : core.PkSeed) (pos : LayerPosition vp) (n : Nat) (h : pos.layer.val+n=vp.params.d) (m : core.Y)
    (s : Vector (XmssSig vp.params core) n) : recoverFromPosition vp (publicPrimitives core answer) pk pos n h m s =
    recoverFromPosition vp (primitives core answer) pk pos n h m (s.map (xmssSig core answer)) := by
  induction n using Nat.twoStepInduction generalizing pos m with
  | zero => rfl
  | one =>
    have hm : (s.map (xmssSig core answer)).head = xmssSig core answer s.head := Vector.getElem_map _ (xs:=s) (by omega : 0 < 1)
    simp only [recoverFromPosition,hm]
    exact recover_originalXmss core answer pos.leaf.val (xmssSig core answer s.head) m pk pos.toAdrs
  | more n _ ih =>
    have hm : (s.map (xmssSig core answer)).head = xmssSig core answer s.head := Vector.getElem_map _ (xs:=s) (by omega : 0<n+2)
    simp only [recoverFromPosition,hm,tail_map]
    have he := recover_originalXmss core answer pos.leaf.val (xmssSig core answer s.head) m pk pos.toAdrs
    change xmssPkFromSig (publicPrimitives core answer) pos.leaf.val s.head m pk pos.toAdrs = _ at he
    rw [he]
    exact ih _ _ _ _

theorem hypertree (vp : ValidatedParams) (core : CorePrimitives vp.params) (answer : QueryImpl (spec core) Id)
    (pk : core.PkSeed) (parts : DigestParts vp.params) (m : core.Y) (s : Signature vp core) :
    pkFromSig vp (publicPrimitives core answer) m s pk parts = pkFromSig vp (primitives core answer) m (s.map (xmssSig core answer)) pk parts := by
  rw [pkFromSig_eq_recoverFromPosition,pkFromSig_eq_recoverFromPosition]
  exact layers vp core answer pk _ _ _ m s
end ShrincsGolfCandidate.ShrincsSecurityRecoveryTransport
#print axioms ShrincsGolfCandidate.ShrincsSecurityRecoveryTransport.forest
#print axioms ShrincsGolfCandidate.ShrincsSecurityRecoveryTransport.hypertree

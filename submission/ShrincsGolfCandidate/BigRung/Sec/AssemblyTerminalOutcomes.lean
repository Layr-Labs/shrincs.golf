import ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminalTranscript

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal

open ShrincsGolf AssemblyGame TapeDigest

def Extends (hash : Hash) (table : Query → Option (BitVec 256)) : Prop :=
  ∀ q y, table q = some y → hash q = y

def RandAgrees (hash : Hash) (sk : SecretKey) (d : DState) : Prop :=
  ∀ m o, d.out m = some o → Spec.T128 (hash (Spec.randQuery sk m)) = o.1

/-- A fixed hash respecting the RAND choices and digest table reproduces every stored outcome. -/
theorem digestOutcome_of_stored {hash : Hash} {sk : SecretKey} {t : List Row} {d : DState}
    (horig : TapeOrigin.Origin nD t d) (hext : Extends hash d.table) (hrand : RandAgrees hash sk d)
    {m : Message} {o : Outcome} (hm : d.out m = some o) : Labels.honestOutcome hash sk m = o := by
  obtain ⟨rand, tr⟩ := o
  obtain ⟨hshape, hstored⟩ := horig.stored _ _ _ hm
  have hr : Spec.T128 (hash (Spec.randQuery sk m)) = rand := hrand _ _ hm
  unfold Labels.honestOutcome
  rw [hr]
  apply congrArg (Prod.mk rand)
  apply transcript_of_stored _ _ _ Spec.Admissible (fun y => Spec.frozen_parseDigest_isSome y)
    0 nD tr hshape
  intro j hj
  rw [Nat.zero_add]
  exact hext _ _ (hstored j hj)

end ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal.digestOutcome_of_stored

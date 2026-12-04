import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperPublicRun
import ShrincsGolfCandidate.V3.Extraction
import ShrincsGolfCandidate.V3.SecAdvance

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3.Requests PublicVerify PublicSign
open _root_.Sparse2928.Digits
set_option maxHeartbeats 850000
set_option maxRecDepth 8000

noncomputable def canonicalWire (h : Hash) (sk : SecretKey) (l : Fin 4) (t : Word) (i : Nat) : Nat → Query :=
  fun c=>_root_.Sparse2928.wordQ l i c t (signedRoot h sk l t i)

noncomputable def signedQuery (h : Hash) (sk : SecretKey) (l : Fin 4) (t : Word) (i : Nat) : Option Query :=
  let wire:=canonicalWire h sk l t i
  let ctr:=V3.Spec.findCtrAux (fun j=>(readDigits l (h (wire j))).isSome) (_root_.Sparse2928.trialCount (some l)) 0
  ctr.map wire

theorem signedTable_eq (h : Hash) (sk : SecretKey) (l : Fin 4) (t : Word) (i : Nat) :
    signedTable h sk l t i=(signedQuery h sk l t i).map h := by
  dsimp only [signedTable,firstAt,signedQuery]
  rw [←search_ctr h (canonicalWire h sk l t i) (readDigits l) (_root_.Sparse2928.trialCount (some l)) 0]
  simp only [Option.map_map]
  rfl

theorem canonicalWire_stable (h : Hash) (sk : SecretKey) (l : Fin 4) (t : Word) (i : Nat)
    (q : Query) (outside : ¬_root_.Sparse2928.other q) (y : BitVec 256) :
    canonicalWire (Function.update h q y) sk l t i=canonicalWire h sk l t i := by
  have res : _root_.Sparse2928.residual (Function.update h q y)=_root_.Sparse2928.residual h := by
    funext x
    have ne : x.val≠q := fun e=>outside (e ▸ x.property)
    exact Function.update_of_ne ne y h
  unfold canonicalWire signedRoot
  rw [res]

/-- Removing the proposed raw query before scanning fixes a single comparison
    target even when the canonical first counter could itself depend on that query. -/
theorem distinct_counter_price (h : Hash) (q : Query) (wire : Nat→Query) (passes : BitVec 256→Bool) (fuel : Nat) :
    Pr[fun y : BitVec 256=>∃ c,
      V3.Spec.findCtrAux (fun j=>passes (Function.update h q y (wire j))) fuel 0=some c ∧
      wire c≠q ∧ loNode y=loNode (h (wire c)) | ($ᵗ BitVec 256)] ≤ V3.BlindCore.risk := by
  let excludeQ:=fun j=>if wire j=q then false else passes (h (wire j))
  have without (y : BitVec 256) (c : Nat)
      (first : V3.Spec.findCtrAux (fun j=>passes (Function.update h q y (wire j))) fuel 0=some c)
      (ne : wire c≠q) : V3.Spec.findCtrAux excludeQ fuel 0=some c := by
    obtain ⟨start,bound,good,earlier⟩:=V3.Extraction.findCtrAux_some _ _ _ _ first
    apply V3.Extraction.findCtrAux_eq_some _ _ _ _ start bound
    · simpa only [excludeQ,if_neg ne,Function.update_of_ne ne] using good
    · intro j lo hi
      by_cases e:wire j=q
      · simp only [excludeQ,if_pos e]
      · simpa only [excludeQ,if_neg e,Function.update_of_ne e] using earlier j lo hi
  cases target:V3.Spec.findCtrAux excludeQ fuel 0 with
  | none=>
    refine (le_of_eq (probEvent_eq_zero_iff.mpr (fun y _ hit=>?_))).trans zero_le
    obtain ⟨c,first,ne,_⟩:=hit
    have wrong:=without y c first ne
    rw [target] at wrong;contradiction
  | some n=>
    refine (probEvent_mono (fun y _ hit=>?_)).trans (V3.SecAdvance.uniform_loNode (loNode (h (wire n)))).le
    obtain ⟨c,first,ne,value⟩:=hit
    obtain rfl:=Option.some.inj (target.symm.trans (without y c first ne))
    exact value

theorem signed_word_price (h : Hash) (sk : SecretKey) (l : Fin 4) (t : Word) (i : Nat)
    (q : Query) (domain : _root_.Sparse2928.wotsDomain l q) :
    Pr[fun y : BitVec 256=>∃ real,
      signedQuery (Function.update h q y) sk l t i=some real ∧ real≠q ∧
      loNode y=loNode (Function.update h q y real) | ($ᵗ BitVec 256)] ≤ V3.BlindCore.risk := by
  let wire:=canonicalWire h sk l t i
  let passes:=fun a=>(readDigits l a).isSome
  apply (probEvent_mono (fun y _ hit=>?_)).trans
    (distinct_counter_price h q wire passes (_root_.Sparse2928.trialCount (some l)))
  obtain ⟨real,found,ne,eq⟩:=hit
  unfold signedQuery at found
  have outside : ¬_root_.Sparse2928.other q:=fun other=>other.2 domain.1
  rw [canonicalWire_stable h sk l t i q outside y] at found
  obtain ⟨c,fc,e⟩:=Option.map_eq_some_iff.mp found
  subst real
  exact ⟨c,fc,ne,by rwa [Function.update_of_ne ne] at eq⟩

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.signed_word_price

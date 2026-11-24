import ShrincsGolfCandidate.ShrincsSecurityPlantedTargets
import ShrincsGolfCandidate.ShrincsBoundedAddress
import ShrincsGolfCandidate.ShrincsRawEncoding

/-! Decode the candidate's compact/full SHA2 tweakable-hash frames in the
planted circuit oracle, keeping all adversarial malformed raw requests. -/
namespace ShrincsGolfCandidate.ShrincsSecurityCandidateTargets
open ShrincsGolf OracleComp OracleSpec ShrincsSecurityPlantedTable ShrincsSecurityPlantedTargets
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 800000

/-- Addresses use the actual compact/full SHA2 address carrier; payloads
include arity, ordered node boundaries, and every byte of each node. -/
abbrev Coordinate := SLHDSA.Bytes 22 × List ShrincsSha2.Node

def wire (d : Coordinate) : Query :=
  ShrincsRawOracle.request (.publicHash (.thash ShrincsMachine.publicSeed d.1 d.2))

theorem wire_injective : Function.Injective wire := by
  rintro ⟨a,xs⟩ ⟨b,ys⟩ h
  obtain ⟨_,ha,hxy⟩ := ShrincsRawEncoding.thash_injective h
  exact Prod.ext ha hxy

/-- Only coordinates in this finite honest circuit and adaptive search need
an eager residual table. Raw queries outside that set still pass through. -/
noncomputable def decode (D : Finset Coordinate) (q : Query) : Option D := by
  classical
  exact if h : ∃ d : D, wire d.val = q then some h.choose else none

theorem decode_wire (D : Finset Coordinate) (d : D) : decode D (wire d.val) = some d := by
  classical
  unfold decode
  split
  · rename_i h
    congr 1
    exact Subtype.ext (wire_injective h.choose_spec)
  · rename_i h
    exact (h ⟨d,rfl⟩).elim

theorem decode_sound {D : Finset Coordinate} {q : Query} {d : D} (h : decode D q = some d) : wire d.val = q := by
  classical
  unfold decode at h
  split at h
  · rename_i he
    exact Option.some.inj h ▸ he.choose_spec
  · contradiction

theorem address_unique {D : Finset Coordinate} {q : Query} {a : SLHDSA.Bytes 22}
    {xs : List ShrincsSha2.Node} {d : D} (h : decode D q = some d) (matchWire : wire (a,xs) = q) :
    d.val.1 = a ∧ d.val.2 = xs := by
  have he := wire_injective ((decode_sound h).trans matchWire.symm)
  exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩

theorem machine_address_unique {layer layer' : BitVec 3} {tree tree' : BitVec 36}
    {kind kind' : BitVec 3} {leaf leaf' : BitVec 9} {field field' : BitVec 6} {counter counter' : BitVec 17}
    {xs ys : List ShrincsSha2.Node}
    (h : wire (ShrincsRawOracle.addressBytes (ShrincsBoundedAddress.address layer tree kind leaf field counter),xs) =
      wire (ShrincsRawOracle.addressBytes (ShrincsBoundedAddress.address layer' tree' kind' leaf' field' counter'),ys)) :
    (layer,tree,kind,leaf,field,counter,xs) = (layer',tree',kind',leaf',field',counter',ys) := by
  have he := wire_injective h
  have ha := ShrincsRawEncoding.addressBytes_injective
    (ShrincsRawEncoding.compactFits_addressFits (ShrincsBoundedAddress.address_fits _ _ _ _ _ _))
    (ShrincsRawEncoding.compactFits_addressFits (ShrincsBoundedAddress.address_fits _ _ _ _ _ _)) (congrArg Prod.fst he)
  have hs := congrArg Prod.snd he
  simp only [ShrincsBoundedAddress.address, SLHDSA.Adrs.mk.injEq] at ha
  simpa only [Prod.mk.injEq, ← BitVec.toNat_inj] using ⟨ha.1,ha.2.1,ha.2.2.1,ha.2.2.2.1,ha.2.2.2.2.1,ha.2.2.2.2.2,hs⟩

/-- One raw candidate tweak names one fixed target even when all six types
of machine address and all ordered payloads are available to the searcher. -/
theorem target_bound {β γ : Type} (D : Finset Coordinate) (honest : OracleComp (Spec D) β)
    (target : β → Cache D → SLHDSA.Bytes 22 → BitVec 128) (p : β → OracleComp World γ) (Q : Nat) :
    Pr[fun x => x.2.hit = true ∧ x.2.calls ≤ Q | ((simulateQ (Spec D).randomOracle honest).run ∅ >>= fun st =>
      (simulateQ ShrincsRawSecurity.monitored (against (decode D) (fun d : D => d.val.1) st.2 (target st.1 st.2) (p st.1))).run ⟨∅,false,0⟩)] ≤
      (Q : ENNReal) / 2^128 := circuit honest (decode D) _ _ _ Q

end ShrincsGolfCandidate.ShrincsSecurityCandidateTargets
#print axioms ShrincsGolfCandidate.ShrincsSecurityCandidateTargets.machine_address_unique
#print axioms ShrincsGolfCandidate.ShrincsSecurityCandidateTargets.target_bound

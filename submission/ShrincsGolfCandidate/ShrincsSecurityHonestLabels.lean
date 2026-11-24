import ShrincsGolfCandidate.ShrincsSecurityHonestSplit
/-! In the fixed planted oracle, every honest private and public circuit value is its sampled low half, including the root returned to the adversary. -/
namespace ShrincsGolfCandidate.ShrincsSecurityHonestLabels
open ShrincsGolf OracleComp ShrincsSecurityHashSites ShrincsSecurityHonestSplit
open ShrincsSecurityCircuitLabels (Half privateKey)
open ShrincsSecurityBlindHandler (Secret RowsOf)
open ShrincsSecurityCandidateTargets (wire)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 900000

structure Installed (f : Answer) (g hi : Half) : Prop where
  secret : ∀ u, (f (ShrincsSecurityCircuitPreplant.priv u)).extractLsb' 0 128 = g (.inl u)
  at_site : ∀ v, f (.inl (wire (coordinate v (payload (Secret g) (RowsOf g hi) v)))) = RowsOf g hi v

theorem warmed (g hi : Half) (base : Answer) : Installed (ShrincsSecurityPreplantHalves.oracle g hi base) g hi := by
  constructor
  · intro u
    rw [ShrincsSecurityPreplantHalves.at_private]
    exact congrArg Prod.fst (ShrincsRawSecurity.splitAnswer.apply_symm_apply _)
  · intro v
    rw [ShrincsSecurityPreplantHalves.at_public,ShrincsSecurityHashCircuit.installed]

private theorem raw_secret (hash : Hash) (key : SecretKey) (u : SecretSite) :
    ShrincsSecurityCircuitWots.secrets hash (ShrincsCompact.secretSeed key) u =
    ShrincsBytes.unpack ((hash (ShrincsPrivateEncoding.request key (.inl (privateKey u)))).extractLsb' 0 128) := by
  change ShrincsRawOracle.answers hash (.prf _ _ _) = _
  simp only [ShrincsRawOracle.answers,ShrincsRawOracle.handler,simulateQ_map,simulateQ_HasQuery_query]
  rfl

theorem private_labels {f : Answer} {g hi : Half} (h : Installed f g hi) :
    ShrincsSecurityCircuitWots.secrets (merged f) (ShrincsCompact.secretSeed 0) = Secret g := by
  funext u
  rw [raw_secret,prf]
  exact congrArg ShrincsBytes.unpack (h.secret u)

theorem raw_labels {f : Answer} {g hi : Half} (h : Installed f g hi) (v : Site) :
    ShrincsSecurityHashCircuit.row (merged f) (Secret g) v = RowsOf g hi v := by
  induction v using (measure rank).wf.induction with
  | h v ih =>
    rw [ShrincsSecurityHashCircuit.query_value,payload_depends v _ _ (RowsOf g hi) (fun u e => ih u e)]
    rw [other _ _ (fun e => by rw [ShrincsSecurityDomainRates.target_tag] at e; contradiction)]
    exact h.at_site v

theorem public_labels {f : Answer} {g hi : Half} (h : Installed f g hi) (v : Site) :
    ShrincsSecurityCircuitWots.label (merged f) (ShrincsCompact.secretSeed 0) v = ShrincsBytes.unpack (g (.inr v)) := by
  rw [ShrincsSecurityCircuitWots.label,private_labels h,raw_labels h]
  exact congrArg ShrincsBytes.unpack (congrArg Prod.fst (ShrincsRawSecurity.splitAnswer.apply_symm_apply _))

theorem root {f : Answer} {g hi : Half} (h : Installed f g hi) :
    evalWithAnswerFn f ShrincsPrivateSigning.root = ShrincsBytes.unpack (g (.inr top)) := by
  rw [ShrincsSecurityHonestSplit.root,public_labels h]

theorem keygen {f : Answer} {g hi : Half} (h : Installed f g hi) :
    evalWithAnswerFn f ShrincsPrivateSigning.keygen = g (.inr top) := by
  rw [ShrincsPrivateSigning.keygen,evalWithAnswerFn_map,root h,ShrincsBytes.pack_unpack]

end ShrincsGolfCandidate.ShrincsSecurityHonestLabels
#print axioms ShrincsGolfCandidate.ShrincsSecurityHonestLabels.keygen
#print axioms ShrincsGolfCandidate.ShrincsSecurityHonestLabels.warmed

import ShrincsGolfCandidate.ShrincsSecurityExposureVerifier
import ShrincsGolfCandidate.ShrincsSecurityTrustedFamilies
import ShrincsGolfCandidate.ShrincsSecurityDomainRates
/-! Only public SHA2 domains occur in the final raw verification, on every continuation. -/
namespace ShrincsGolfCandidate.ShrincsSecurityPublicTags
open ShrincsGolf SLHDSA OracleSpec OracleComp ShrincsSecurityTrustedFamilies
open ShrincsSecurityDomainRates (tag)
open ShrincsSecurityStatePaths (Step Path)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
private theorem public_ {α : Type} (p : OracleComp (publicHashSpec ShrincsSha2.primitives.core) α) : Only (fun q : Query => tag q≠1) (ShrincsRawOracle.lower (ShrincsFullOracle.publicProgram ShrincsSha2.primitives.core p)) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [ShrincsRawOracle.lower,ShrincsFullOracle.publicProgram,Only]
  | query_bind q k ih =>
    simp only [ShrincsRawOracle.lower,ShrincsFullOracle.publicProgram,simulateQ_bind,simulateQ_HasQuery_query,simulateQ_spec_query,ShrincsRawOracle.handler,map_eq_pure_bind,bind_assoc,pure_bind] at ih ⊢
    refine ⟨?_,fun y => ih _⟩
    change tag (ShrincsRawOracle.request (.publicHash q)) ≠ 1
    cases q with
    | thash a b c => rw [show tag _ = 0 from ShrincsRawEncoding.kind_request (.publicHash (.thash _ _ _))]; decide
    | hmsg a b c d => rw [show tag _ = 3 from ShrincsRawEncoding.kind_request (.publicHash (.hmsg _ _ _ _))]; decide

theorem verifier (msg : Message) (pk : PublicKey) (bits : ShrincsGolf.Bytes 5776) : Only (fun q : Query => tag q≠1) (ShrincsRawOracle.verify ShrincsMachine.publicSeed msg pk bits) := public_ _

theorem path {σ α : Type} (step : Step HashSpec σ) (hash : Hash) (I : σ → Prop) (P : Query → Prop)
    (one : ∀ q s v t, tag q≠1 → I s → step q s v t → v=hash q ∧ I t ∧ P q) (p : OracleComp HashSpec α)
    (only_ : Only (fun q => tag q≠1) p) (s t : σ) (x : α) (hs : I s) (hr : Path step p s x t) :
    x=evalWithAnswerFn hash p ∧ I t ∧ ∀ q ∈ ShrincsSecurityQueryPath.path hash p, P q := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => obtain ⟨rfl,rfl⟩ := hr; exact ⟨rfl,hs,fun _ h => False.elim (List.not_mem_nil h)⟩
  | query_bind q k ih =>
    obtain ⟨v,m,hq,tail⟩ := hr; obtain ⟨rfl,hm,good⟩ := one q s v m only_.1 hs hq
    obtain ⟨ans,ht,later⟩ := ih _ (only_.2 _) m hm tail
    refine ⟨ans,ht,fun u hu => ?_⟩; rcases List.mem_cons.mp hu with rfl | here; exact good; exact later _ here
end ShrincsGolfCandidate.ShrincsSecurityPublicTags
#print axioms ShrincsGolfCandidate.ShrincsSecurityPublicTags.verifier

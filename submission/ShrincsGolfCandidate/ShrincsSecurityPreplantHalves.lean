import ShrincsGolfCandidate.ShrincsSecurityCircuitPreplant
import ShrincsGolfCandidate.ShrincsSecurityBlindHandler
/-! The warmed split oracle expressed using independent public high halves and initially hidden low halves. -/
namespace ShrincsGolfCandidate.ShrincsSecurityPreplantHalves
open ShrincsGolf OracleComp OracleSpec ShrincsSecurityCircuitPreplant
open ShrincsSecurityHashSites ShrincsSecurityHashProgram ShrincsSecurityCircuitLabels
open ShrincsPrivateEncoding (Input)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

def full (g hi : Half) := halves.symm (g,hi)
noncomputable def cache (g hi : Half) := planted (full g hi).1 (full g hi).2
noncomputable def oracle (g hi : Half) (base : Input → BitVec 256) (u : Input) := (cache g hi u).getD (base u)

theorem secrets (g hi : Half) : sk (full g hi).1 = ShrincsSecurityBlindHandler.Secret g := by
  funext u; apply congrArg ShrincsBytes.unpack
  exact congrArg Prod.fst (ShrincsRawSecurity.splitAnswer.apply_symm_apply (g (.inl u),hi (.inl u)))

theorem rows (g hi : Half) : (full g hi).2 = ShrincsSecurityBlindHandler.RowsOf g hi := rfl

theorem at_public (g hi : Half) (base : Input → BitVec 256) (q : Query) :
    oracle g hi base (.inl q) = ShrincsSecurityHashCircuit.overlay (fun w => base (.inl w))
      (ShrincsSecurityBlindHandler.Secret g) (ShrincsSecurityBlindHandler.RowsOf g hi) q := by
  rw [oracle,cache,public_lookup,secrets,rows]
  exact ShrincsSecurityCircuitCache.overlay (fun w => base (.inl w)) _ _ q

theorem at_private (g hi : Half) (base : Input → BitVec 256) (u : SecretSite) :
    oracle g hi base (priv u) = ShrincsRawSecurity.splitAnswer.symm (g (.inl u),hi (.inl u)) := by
  rw [oracle,cache,private_lookup]; rfl

private theorem pair {A B α : Type} [SampleableType A] [SampleableType B] (k : A × B → ProbComp α) :
    ($ᵗ (A × B)) >>= k = (($ᵗ A) >>= fun a => ($ᵗ B) >>= fun b => k (a,b)) := by
  change ((Prod.mk <$> ($ᵗ A) <*> ($ᵗ B)) >>= k) = _
  simp [seq_eq_bind_map,bind_map_left,bind_assoc]

theorem real {α : Type} (p : OracleComp Split α) :
    𝒮[(simulateQ (ShrincsSecurityOracleEmbedding.shared Input) p).run' ∅] =
    𝒮[($ᵗ Half) >>= fun hi => ($ᵗ Half) >>= fun g => (simulateQ (ShrincsSecurityOracleEmbedding.shared Input) p).run' (cache g hi)] := by
  rw [presample]
  let k := fun s : SecretRows × Rows => (simulateQ (ShrincsSecurityOracleEmbedding.shared Input) p).run' (planted s.1 s.2)
  change 𝒮[($ᵗ SecretRows) >>= fun s => ($ᵗ Rows) >>= fun r => k (s,r)] = _
  rw [←pair k,uniform, pair,evalSPMF_bind_bind_swap]
  rfl

end ShrincsGolfCandidate.ShrincsSecurityPreplantHalves
#print axioms ShrincsGolfCandidate.ShrincsSecurityPreplantHalves.real
#print axioms ShrincsGolfCandidate.ShrincsSecurityPreplantHalves.at_public

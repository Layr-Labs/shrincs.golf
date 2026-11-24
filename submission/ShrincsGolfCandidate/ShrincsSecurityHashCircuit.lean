import ShrincsGolfCandidate.ShrincsSecurityHashSites
/-! Evaluation and programming of every addressed hash in the candidate's honest hypertree and FORS forest. -/
namespace ShrincsGolfCandidate.ShrincsSecurityHashCircuit
open ShrincsGolf ShrincsSecurityHashSites
open ShrincsSecurityCandidateTargets (wire)
set_option maxHeartbeats 1000000

private def assemble (v : Site) (sk : SecretSite → ShrincsSha2.Node)
    (prev : (u : Site) → rank u < rank v → BitVec 256) :=
  (inputs v).attach.map fun ⟨s,hs⟩ => match s,hs with
    | .inl k, _ => sk k
    | .inr u, h => low (prev u (earlier h))

private theorem assemble_eq (v : Site) (sk : SecretSite → ShrincsSha2.Node) (rows : Site → BitVec 256) :
    assemble v sk (fun u _ => rows u) = payload sk rows v := by
  unfold assemble payload
  rw [← List.attach_map_val (l := inputs v) (f := Sum.elim sk (fun u => low (rows u)))]
  apply List.map_congr_left
  intro s _
  rcases s with ⟨s,hs⟩; cases s <;> rfl

def row (hash : Hash) (sk : SecretSite → ShrincsSha2.Node) (v : Site) : BitVec 256 :=
  hash (wire (coordinate v (assemble v sk (fun u _ => row hash sk u))))
termination_by rank v

theorem query_value (hash : Hash) (sk : SecretSite → ShrincsSha2.Node) (v : Site) :
    row hash sk v = hash (wire (coordinate v (payload sk (row hash sk) v))) := by
  rw [row.eq_1,assemble_eq]

noncomputable def overlay (base : Hash) (sk : SecretSite → ShrincsSha2.Node) (rows : Site → BitVec 256) : Hash :=
  fun q => @dite _ (∃ v, wire (coordinate v (payload sk rows v)) = q) (Classical.propDecidable _)
    (fun h => rows h.choose) (fun _ => base q)

theorem installed (base : Hash) (sk : SecretSite → ShrincsSha2.Node) (rows : Site → BitVec 256) (v : Site) :
    overlay base sk rows (wire (coordinate v (payload sk rows v))) = rows v := by
  classical
  unfold overlay
  have h : ∃ u, wire (coordinate u (payload sk rows u)) = wire (coordinate v (payload sk rows v)) := ⟨v,rfl⟩
  rw [dif_pos h,(request_unique h.choose_spec).1]

theorem recovers (base : Hash) (sk : SecretSite → ShrincsSha2.Node) (rows : Site → BitVec 256) (v : Site) :
    row (overlay base sk rows) sk v = rows v := by
  induction v using (measure rank).wf.induction with
  | h v ih =>
    rw [query_value,ShrincsSecurityHashSites.payload_depends v sk _ rows (fun u e => ih u e),installed]

theorem overlay_actual (base : Hash) (sk : SecretSite → ShrincsSha2.Node) :
    overlay base sk (row base sk) = base := by
  funext q
  unfold overlay
  split
  · rename_i h
    exact (query_value base sk h.choose).trans (congrArg base h.choose_spec)
  · rfl

end ShrincsGolfCandidate.ShrincsSecurityHashCircuit
#print axioms ShrincsGolfCandidate.ShrincsSecurityHashCircuit.recovers
#print axioms ShrincsGolfCandidate.ShrincsSecurityHashCircuit.overlay_actual

import ShrincsGolfCandidate.ShrincsSecurityCircuitSampling
/-! Canonical SHA2 requests and the one public output target named by a raw request. -/
namespace ShrincsGolfCandidate.ShrincsSecurityCircuitCache
open ShrincsGolf OracleComp OracleSpec
open ShrincsSecurityHashSites ShrincsSecurityHashProgram ShrincsSecurityCircuitSampling
open ShrincsSecurityCandidateTargets (wire)
open ShrincsSecurityPlantedTable (Spec Cache)
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

/-- The target is selected by the framed address, including requests with an alternative payload. -/
noncomputable def targetSite (q : Query) : Option Site :=
  @dite _ (∃ v : Site, ∃ xs : List ShrincsSha2.Node, wire (coordinate v xs) = q) (Classical.propDecidable _)
    (fun h => some h.choose) (fun _ => none)

theorem target_wire (v : Site) (xs : List ShrincsSha2.Node) : targetSite (wire (coordinate v xs)) = some v := by
  unfold targetSite
  have h : ∃ u : Site, ∃ ys : List ShrincsSha2.Node, wire (coordinate u ys) = wire (coordinate v xs) := ⟨v,xs,rfl⟩
  rw [dif_pos h,(request_unique h.choose_spec.choose_spec).1]

theorem target_sound {q : Query} {v : Site} (h : targetSite q = some v) :
    ∃ xs, wire (coordinate v xs) = q := by
  unfold targetSite at h
  split at h
  · rename_i he; cases h; exact he.choose_spec
  · contradiction

/-- The canonical payload is determined only by the site, the hidden rows and its dependencies. -/
noncomputable def decode (sk : Secrets) (q : Query) : Option (domain sk) :=
  @dite _ (q ∈ domain sk) (Classical.propDecidable _) (fun h => some ⟨q,h⟩) (fun _ => none)

theorem decode_key (sk : Secrets) (v : Site) (rs : Rows) :
    decode sk (key sk v rs).val = some (key sk v rs) := by
  unfold decode; rw [dif_pos (key sk v rs).property]

private theorem absent (sk : Secrets) (rs : Rows) (todo : List Site) (c : Cache (domain sk)) (q : domain sk)
    (miss : ∀ u ∈ todo, q ≠ key sk u rs) : paint sk rs todo c q = c q := by
  induction todo generalizing c with
  | nil => rfl
  | cons v vs ih =>
    change paint sk rs vs (c.cacheQuery (key sk v rs) (rs v)) q = _
    rw [ih _ (fun w hw => miss w (List.mem_cons_of_mem _ hw)),QueryCache.cacheQuery_of_ne _ _ (miss v (by simp))]

private theorem present (sk : Secrets) (rs : Rows) (todo : List Site) (c : Cache (domain sk)) (v : Site)
    (hv : v ∈ todo) : paint sk rs todo c (key sk v rs) = some (rs v) := by
  induction todo generalizing c with
  | nil => simp at hv
  | cons w ws ih =>
    change paint sk rs ws (c.cacheQuery (key sk w rs) (rs w)) (key sk v rs) = _
    by_cases h : v ∈ ws
    · exact ih _ h
    · rcases List.mem_cons.mp hv with rfl | hv
      · rw [absent sk rs ws _ (key sk v rs) (fun u hu => distinct_keys sk (fun (e : v = u) => h (e.symm ▸ hu)) rs rs)]
        simp
      · exact (h hv).elim

noncomputable def lookup (sk : Secrets) (rs : Rows) (q : Query) : Option (BitVec 256) :=
  (decode sk q).bind (paint sk rs order ∅)

theorem canonical (sk : Secrets) (rs : Rows) (v : Site) :
    lookup sk rs (wire (coordinate v (payload sk rs v))) = some (rs v) := by
  change (decode sk (key sk v rs).val).bind _ = _
  rw [decode_key]; exact present _ _ _ _ _ (complete v)

theorem lookup_sound (sk : Secrets) (rs : Rows) {q : Query} {y : BitVec 256} (h : lookup sk rs q = some y) :
    ∃ v, wire (coordinate v (payload sk rs v)) = q ∧ rs v = y := by
  classical
  by_cases he : ∃ v, wire (coordinate v (payload sk rs v)) = q
  · obtain ⟨v,rfl⟩ := he
    rw [canonical] at h
    exact ⟨v,rfl,Option.some.inj h⟩
  · unfold lookup decode at h
    split at h
    · rename_i hd
      change paint sk rs order ∅ ⟨q,hd⟩ = some y at h
      rw [absent sk rs order ∅ ⟨q,hd⟩ (fun v _ eq => he ⟨v,(congrArg Subtype.val eq).symm⟩)] at h
      contradiction
    · contradiction

theorem alternative (sk : Secrets) (rs : Rows) (v : Site) (xs : List ShrincsSha2.Node) (hne : xs ≠ payload sk rs v) :
    lookup sk rs (wire (coordinate v xs)) = none := by
  cases h : lookup sk rs (wire (coordinate v xs)) with
  | none => rfl
  | some y =>
    obtain ⟨w,hw,_⟩ := lookup_sound sk rs h
    obtain ⟨rfl,e⟩ := request_unique hw
    exact (hne e.symm).elim

theorem overlay (base : Hash) (sk : Secrets) (rs : Rows) (q : Query) :
    (lookup sk rs q).getD (base q) = ShrincsSecurityHashCircuit.overlay base sk rs q := by
  unfold ShrincsSecurityHashCircuit.overlay
  split
  · rename_i h
    have hc := canonical sk rs h.choose
    rw [h.choose_spec] at hc
    rw [hc]; rfl
  · rename_i h
    cases he : lookup sk rs q with
    | none => rfl
    | some y => obtain ⟨v,hv,_⟩ := lookup_sound sk rs he; exact (h ⟨v,hv⟩).elim

end ShrincsGolfCandidate.ShrincsSecurityCircuitCache
#print axioms ShrincsGolfCandidate.ShrincsSecurityCircuitCache.alternative
#print axioms ShrincsGolfCandidate.ShrincsSecurityCircuitCache.overlay

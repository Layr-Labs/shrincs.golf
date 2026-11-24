import ShrincsGolfCandidate.ShrincsSecurityHashCircuit
import ShrincsGolfCandidate.ShrincsSecurityPlantedTable
/-! The candidate's finite honest public circuit visits its addressed SHA2 queries in dependency order. -/
namespace ShrincsGolfCandidate.ShrincsSecurityHashProgram
open ShrincsGolf ShrincsSecurityHashCircuit ShrincsSecurityHashSites OracleComp OracleSpec
open ShrincsSecurityCandidateTargets (wire)
open ShrincsSecurityPlantedTable (Spec Cache Fresh)
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

abbrev Rows := Site → BitVec 256
abbrev Secrets := SecretSite → ShrincsSha2.Node

def possible (sk : Secrets) : Site × Rows → Query := fun d => wire (coordinate d.1 (payload sk d.2 d.1))

abbrev domain (sk : Secrets) := Set.range (possible sk)

noncomputable instance (sk : Secrets) : Fintype (domain sk) := (Set.finite_range (possible sk)).fintype

def key (sk : Secrets) (v : Site) (rows : Rows) : domain sk := ⟨possible sk (v,rows),⟨(v,rows),rfl⟩⟩

theorem distinct_keys (sk : Secrets) {v w : Site} (ne : v ≠ w) (r s : Rows) : key sk v r ≠ key sk w s := by
  intro e
  exact ne (request_unique (congrArg Subtype.val e)).1

noncomputable def order : List Site := Finset.univ.toList.mergeSort (fun a b => decide (rank a ≤ rank b))

theorem sorted : order.Pairwise (fun a b => rank a ≤ rank b) := by
  simpa only [order,decide_eq_true_eq] using (List.pairwise_mergeSort (le := fun a b : Site => decide (rank a ≤ rank b))
    (by intro a b c; simp only [decide_eq_true_eq]; exact Nat.le_trans)
    (by intro a b; simp only [Bool.or_eq_true,decide_eq_true_eq]; exact Nat.le_total _ _) Finset.univ.toList)

theorem complete (v : Site) : v ∈ order := by classical simp [order]

theorem nodup : order.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

noncomputable def visit (sk : Secrets) : List Site → Rows → OracleComp (Spec (domain sk)) Rows
  | [], rows => pure rows
  | v::vs, rows => do
    let y ← query (spec := Spec (domain sk)) (key sk v rows)
    visit sk vs (Function.update rows v y)

theorem fixed (sk : Secrets) (hash : Hash) (todo : List Site) (rows : Rows)
    (hs : todo.Pairwise (fun a b => rank a ≤ rank b)) (hn : todo.Nodup)
    (done : ∀ u, u ∉ todo → rows u = row hash sk u) :
    evalWithAnswerFn (fun q : domain sk => hash q.val) (visit sk todo rows) = row hash sk := by
  induction todo generalizing rows with
  | nil => exact funext (fun u => done u (by simp))
  | cons v vs ih =>
    have hbefore := (List.pairwise_cons.mp hs).1
    have he := payload_depends v sk rows (row hash sk) (fun u hu => done u (by
      intro hm; rcases List.mem_cons.mp hm with rfl|h
      · exact (Nat.lt_irrefl _ hu)
      · exact (Nat.not_le_of_lt hu (hbefore u h))))
    have hy : hash (key sk v rows).val = row hash sk v := by
      change hash (wire (coordinate v (payload sk rows v))) = _
      rw [he,←query_value hash sk v]
    change evalWithAnswerFn (fun q : domain sk => hash q.val) (visit sk vs (Function.update rows v (hash (key sk v rows).val))) = _
    apply ih _ (List.pairwise_cons.mp hs).2 (List.nodup_cons.mp hn).2
    intro u hu
    by_cases e : u = v
    · subst u; simpa only [Function.update_self] using hy
    · rw [Function.update_of_ne e]; exact done u (fun h => (List.mem_cons.mp h).elim e hu)

theorem honest_values (sk : Secrets) (hash : Hash) :
    evalWithAnswerFn (fun q : domain sk => hash q.val) (visit sk order (fun _ => 0)) = row hash sk :=
  fixed sk hash order _ sorted nodup (fun u h => (h (complete u)).elim)

theorem fresh (sk : Secrets) (todo : List Site) (rows : Rows) (c : Cache (domain sk)) (hn : todo.Nodup)
    (clear : ∀ v ∈ todo, ∀ r : Rows, c (key sk v r) = none) : Fresh (visit sk todo rows) c := by
  induction todo generalizing rows c with
  | nil => trivial
  | cons v vs ih =>
    change c (key sk v rows) = none ∧ ∀ y, Fresh (visit sk vs (Function.update rows v y)) (c.cacheQuery (key sk v rows) y)
    refine ⟨clear v (by simp) rows,fun y => ih _ _ (List.nodup_cons.mp hn).2 ?_⟩
    intro w hw r
    have hne : w ≠ v := fun h => (List.nodup_cons.mp hn).1 (h ▸ hw)
    rw [QueryCache.cacheQuery_of_ne _ _ (distinct_keys sk hne r rows)]
    exact clear w (List.mem_cons_of_mem _ hw) r

theorem independent (sk : Secrets) :
    (simulateQ (Spec (domain sk)).randomOracle (visit sk order (fun _ => 0))).run ∅ =
      (simulateQ ShrincsSecurityPlantedTable.rows (visit sk order (fun _ => 0))).run ∅ :=
  ShrincsSecurityPlantedTable.independent _ _ (fresh sk _ _ _ nodup (fun _ _ _ => rfl))

end ShrincsGolfCandidate.ShrincsSecurityHashProgram
#print axioms ShrincsGolfCandidate.ShrincsSecurityHashProgram.honest_values
#print axioms ShrincsGolfCandidate.ShrincsSecurityHashProgram.independent

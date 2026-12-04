/-
GAME-F stream: hop H1's consequence `reserved`, generic part. A cut program (`ShrincsQueryCutoff.cut`) whose
queries of positive charge are logged (`logImpl`) logs at most `budget` charge on every path; with charge 1 on
probes and 0 on honest work and budget `Q - 1`, every run has fewer than `Q` probes.
-/
import ShrincsGolfCandidate.ShrincsQueryCutoff

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyCut

open OracleComp OracleSpec ShrincsGolfCandidate.ShrincsQueryCutoff

variable {ι α : Type} {spec : OracleSpec ι}

/-- Ask the query and log it when its charge is positive. -/
def logImpl (charge : spec.Domain → ℕ) : QueryImpl spec (StateT (List spec.Domain) (OracleComp spec)) :=
  fun q => do
    let a ← (liftM (OracleSpec.query q) : OracleComp spec (spec.Range q))
    modify fun l => if 0 < charge q then q :: l else l
    pure a

/-- **The logged charge of a cut program is within the budget** (from any initial log). -/
theorem cut_logged (charge : spec.Domain → ℕ) (p : OracleComp spec α) :
    ∀ (B : ℕ) (l : List spec.Domain),
      ∀ z ∈ support ((simulateQ (logImpl charge) (cut charge p B)).run l),
        (z.2.map charge).sum ≤ (l.map charge).sum + B := by
  induction p using OracleComp.inductionOn with
  | pure x => intro B l z hz; simp at hz; subst hz; simp
  | query_bind q next ih =>
      intro B l z hz
      rw [cut_query] at hz
      split at hz
      · rename_i hq
        simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, logImpl] at hz
        simp only [mem_support_bind_iff] at hz
        obtain ⟨⟨a, l'⟩, ha, hz⟩ := hz
        simp [StateT.run_modify] at ha
        subst ha
        have := ih a (B - charge q) _ z hz
        split_ifs at this <;> simp at this <;> omega
      · simp at hz; subst hz; simp

/-- **`reserved`, generic.** If every logged query has charge at least 1 (charge 0 or 1 elsewhere is
irrelevant: only positive charges are logged), a cut at `Q - 1` logs fewer than `Q` queries. -/
theorem cut_logged_length (charge : spec.Domain → ℕ) (p : OracleComp spec α) (Q : ℕ) (hQ : 1 ≤ Q) :
    ∀ z ∈ support ((simulateQ (logImpl charge) (cut charge p (Q - 1))).run []), z.2.length < Q := by
  intro z hz
  have h := cut_logged charge p (Q - 1) [] z hz
  have hlen : ∀ l : List spec.Domain, (∀ q ∈ l, 0 < charge q) → l.length ≤ (l.map charge).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons x t ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have := hl x (by simp); have := ih fun q hq => hl q (by simp [hq]); omega
  have hpos : ∀ (l : List spec.Domain) (B : ℕ) (p : OracleComp spec α) (l0 : List spec.Domain),
      (∀ q ∈ l0, 0 < charge q) → l ∈ (fun w => w.2) '' support ((simulateQ (logImpl charge) (cut charge p B)).run l0) →
        ∀ q ∈ l, 0 < charge q := by
    intro l B p
    induction p using OracleComp.inductionOn generalizing B with
    | pure x => intro l0 h0 ⟨w, hw, he⟩; simp at hw; subst hw; subst he; exact h0
    | query_bind q next ih =>
        intro l0 h0 ⟨w, hw, he⟩
        rw [cut_query] at hw
        split at hw
        · simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, logImpl,
            mem_support_bind_iff] at hw
          obtain ⟨⟨a, l'⟩, ha, hw⟩ := hw
          simp [StateT.run_modify] at ha
          subst ha
          refine ih a (B - charge q) _ ?_ ⟨w, hw, he⟩
          split_ifs with hc
          · intro r hr; simp at hr; rcases hr with rfl | hr; exacts [hc, h0 r hr]
          · exact h0
        · simp at hw; subst hw; subst he; exact h0
  have := hlen z.2 (hpos z.2 (Q - 1) p [] (by simp) ⟨z, hz, rfl⟩)
  simp at h; omega

end ShrincsGolfCandidate.BigRung.Sec.AssemblyCut

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyCut.cut_logged_length

import ShrincsGolfCandidate.BigRung.Sec.AssemblyStatements
import ShrincsGolfCandidate.BigRung.Sec.TapeOrigin

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal

open ShrincsGolf TapeSearch

/-- A fixed hash extending a stored search gives the entire transcript, including on failure. -/
theorem transcript_of_stored (hash : Hash) (points : ℕ → Query) (test : BitVec 256 → Bool)
    (accept : BitVec 256 → Prop) (htest : ∀ answer, test answer = true ↔ accept answer)
    (ctr fuel : ℕ) (tr : Transcript) (hshape : Shape accept fuel tr)
    (hrow : ∀ j (hj : j < (answers tr).length), hash (points (ctr + j)) = (answers tr)[j]) :
    Labels.transcriptOf hash points test ctr fuel = tr := by
  induction fuel generalizing ctr tr with
  | zero =>
    obtain ⟨before, final⟩ := tr
    cases final with
    | none =>
      have he := List.length_eq_zero_iff.mp (hshape.length_eq rfl)
      change before = [] at he
      subst before
      rfl
    | some answer => exact absurd (hshape.length_lt (Option.some_ne_none answer)) (Nat.not_lt_zero _)
  | succ fuel ih =>
    obtain ⟨before, final⟩ := tr
    rw [Labels.transcriptOf]
    cases before with
    | nil =>
      cases final with
      | none => exact absurd (hshape.length_eq rfl) (by simp)
      | some answer =>
        have hfirst : hash (points ctr) = answer := by
          simpa [answers] using hrow 0 (by simp [answers])
        rw [hfirst, if_pos ((htest _).2 (hshape.accepted _ rfl))]
    | cons first rest =>
      have hfirst : hash (points ctr) = first := by
        simpa [answers] using hrow 0 (by simp [answers])
      rw [hfirst, if_neg (fun ht => hshape.rejected first List.mem_cons_self ((htest _).1 ht))]
      have htail : Shape accept fuel (rest, final) :=
        ⟨fun y hy => hshape.rejected y (List.mem_cons_of_mem _ hy), hshape.accepted,
          fun hs => Nat.lt_of_succ_lt_succ (hshape.length_lt hs),
          fun hs => Nat.succ_injective (hshape.length_eq hs)⟩
      rw [ih (ctr + 1) (rest, final) htail (fun j hj => by
        rw [show ctr + 1 + j = ctr + (j + 1) by omega]
        simpa [answers] using
          hrow (j + 1) (by simpa [answers] using Nat.succ_lt_succ hj))]
      rfl

end ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal.transcript_of_stored

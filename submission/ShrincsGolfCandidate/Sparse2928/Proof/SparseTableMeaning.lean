import ShrincsGolfCandidate.Sparse2928.Proof.SparseTableSpec
namespace ShrincsGolfCandidate.Sparse2928
attribute [local irreducible] directIE place tableCell

theorem certificate_of_places
    (mid : place schedule (fun c=>directIE middleShape c.1 c.2)=place schedule (tableCell false))
    (last : place schedule (fun c=>directIE terminalShape c.1 c.2)=place schedule (tableCell true)) : TableCert := by
  have bounds (b : Bool) (c : Cell) (h : c∈schedule) : 0≤tableCell b c ∧ tableCell b c<placeBase :=
    ⟨(cell_meta b h).2.2.2.2.1,(cell_meta b h).2.2.2.2.2.1⟩
  intro b c hc
  cases b with
  | false=>
    apply place_injective _ (bounds false) mid c hc
    intro k hk;have h:=cell_meta false hk
    exact result_bounds middleShape 0 h.1 h.2.1 (by rw [middle_word_card];decide) (by decide)
  | true=>
    apply place_injective _ (bounds true) last c hc
    intro k hk;have h:=cell_meta true hk
    exact result_bounds terminalShape 0 h.1 h.2.1 (by rw [terminal_word_card];decide) (by decide)
end ShrincsGolfCandidate.Sparse2928
#print axioms ShrincsGolfCandidate.Sparse2928.certificate_of_places

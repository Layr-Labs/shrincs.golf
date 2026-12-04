import ShrincsGolfCandidate.Sparse2928.Proof.SparseScalarTransfer
import ShrincsGolfCandidate.Sparse2928.Proof.SparseMomentBounds
import ShrincsGolfCandidate.Sparse2928.Proof.SparseUnpriced
namespace ShrincsGolfCandidate.Sparse2928
open SampleTape
open ShrincsGolfCandidate.Bgs4.Security.BgsOccupancy (binomPmf)
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

def modelShape : Bool→GuardShape | false=>middleShape | true=>terminalShape
def magnitude (t : Bool) : Nat := if t then 442 else 1190
def branching (t : Bool) : Nat := if t then 7 else 15
def tableCell (t : Bool) (c : Cell) : Int := (Numeric.localFraction t c.1 c.2).1

def TableCert : Prop := ∀ t c,c∈schedule → directIE (modelShape t) c.1 c.2=tableCell t c

private def metadata (t : Bool) (c : Cell) : Prop :=
  c.2≤c.1 ∧ c.1≤13 ∧ 1≤c.2 ∧ c.2≤8 ∧ 0≤tableCell t c ∧ tableCell t c<placeBase ∧
    ((Numeric.localFraction t c.1 c.2).1:ℚ) / ((magnitude t:ℚ)^(c.1+1)*(branching t:ℚ)^(c.1-c.2))≤rowUpper t c.1 c.2
private instance (t : Bool) (c : Cell) : Decidable (metadata t c) := by unfold metadata;infer_instance

theorem cell_meta (t : Bool) {c : Cell} (h : c∈schedule) : metadata t c := by
  have hh : ∀b : Bool,schedule.all (fun cell=>decide (metadata b cell))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (hh t) c h)

theorem scheduled {m v : Nat} (hv : v≤m) (hm : m≤13) (hp : 1≤v) (hb : v≤8) : (m,v)∈schedule := by
  let i : Fin 14 := ⟨m,by omega⟩;let j : Fin 9 := ⟨v,by omega⟩
  have h : ∀i : Fin 14,∀j : Fin 9,1≤j.val → j.val ≤ i.val → (i.val,j.val)∈schedule := by decide +kernel
  exact h i j hp hv

theorem outside_upper (t : Bool) (m v : Nat) (hv:0<v) (h : 13<m ∨ 8<v) : rowUpper t m v=1 := by
  have f : Numeric.localFraction t m v=(1,1) := by
    rcases h with hm|hb
    · obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le' hm
      obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le' hv
      cases t <;> rfl
    · obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le' hb
      by_cases hm:m≤13
      · interval_cases m <;> cases t <;> rfl
      · have hh:14≤m:=by omega
        obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le' hh
        cases t <;> rfl
  unfold rowUpper RationalUnits.interp Numeric.localHi;rw [f];norm_num [Numeric.ceilDiv,Numeric.unit]

theorem middle_priced (cert : TableCert) {I : Type*} [Fintype I] (e : Nibble) (v : Nat) (hv : v≤Fintype.card I) :
    localFiber (α:=I) e (rowWeight (g:=middleShape) e) v≤binomPmf (1/16) (Fintype.card I) v*rowUpper false (Fintype.card I) v := by
  let m:=Fintype.card I
  by_cases hz:v=0
  · subst v;rw [middle_zero];exact mul_nonneg (bin_nonneg 16 _ _ (by decide)) (upper_nonneg _ _ _)
  by_cases hc:(m,v)∈schedule
  · rw [middle_fiber_eq _ _ hv]
    apply mul_le_mul_of_nonneg_left _ (bin_nonneg 16 _ _ (by decide))
    change (directIE (modelShape false) m v:ℚ)/_≤_
    have a:=cert false (m,v) hc
    change directIE (modelShape false) m v=_ at a
    rw [a];exact (cell_meta false hc).2.2.2.2.2.2
  · have hx:13<m ∨ 8<v := by by_contra! hh;exact hc (scheduled hv hh.1 (by omega) hh.2)
    change _≤binomPmf _ m v*rowUpper false m v
    rw [outside_upper false m v (by omega) hx,mul_one];exact middle_le_pmf _ _ hv

theorem end_priced (cert : TableCert) {I : Type*} [Fintype I] (e : TerminalBranch) (v : Nat) (hv : v≤Fintype.card I) :
    finalFiber (I:=I) e v≤binomPmf (1/8) (Fintype.card I) v*rowUpper true (Fintype.card I) v := by
  let m:=Fintype.card I
  by_cases hz:v=0
  · subst v;rw [end_zero];exact mul_nonneg (bin_nonneg 8 _ _ (by decide)) (upper_nonneg _ _ _)
  by_cases hc:(m,v)∈schedule
  · rw [end_fiber_eq _ _ hv]
    apply mul_le_mul_of_nonneg_left _ (bin_nonneg 8 _ _ (by decide))
    change (directIE (modelShape true) m v:ℚ)/_≤_
    have a:=cert true (m,v) hc
    change directIE (modelShape true) m v=_ at a
    rw [a];exact (cell_meta true hc).2.2.2.2.2.2
  · have hx:13<m ∨ 8<v := by by_contra! hh;exact hc (scheduled hv hh.1 (by omega) hh.2)
    change _≤binomPmf _ m v*rowUpper true m v
    rw [outside_upper true m v (by omega) hx,mul_one];exact end_le_pmf _ _ hv

noncomputable def localPrices {I : Type*} [Fintype I] (cert : TableCert) : LocalPrices I where
  mid:=rowUpper false
  ending:=rowUpper true
  mid_nn:=upper_nonneg false
  ending_nn:=upper_nonneg true
  middle_fiber:=fun M e v h => by simpa only [Fintype.card_coe] using middle_priced (I:=M) cert e v (by simpa only [Fintype.card_coe] using Nat.lt_succ_iff.mp (Finset.mem_range.mp h))
  end_fiber:=fun M e v h => by simpa only [Fintype.card_coe] using end_priced (I:=M) cert e v (by simpa only [Fintype.card_coe] using Nat.lt_succ_iff.mp (Finset.mem_range.mp h))

theorem named_numeric (cert : TableCert) {I : Type*} [Fintype I] (pos : Position) :
    namedBody (I:=I) pos≤RationalUnits.interp (Numeric.inside (Fintype.card I)) :=
  named_dominated (localPrices cert) rfl rfl pos
end ShrincsGolfCandidate.Sparse2928
#print axioms ShrincsGolfCandidate.Sparse2928.named_numeric

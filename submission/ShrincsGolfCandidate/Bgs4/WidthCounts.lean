import ShrincsGolfCandidate.Bgs4.WidthEdges
import Mathlib.Algebra.BigOperators.Fin

namespace ShrincsGolfCandidate.Bgs4.WidthEdges
open Security.Circuit Codebook

/-- Exact width of a saved BGS guard opening, in terms of its constant-sum digit. -/
def savedShort (j e : Nat) : Prop :=
  if j = BGS_L then (bgsCap j - e) % 2 = 0 else (edgeBase j + (bgsCap j - e)) % 2 = 1

theorem leaf_cut (p l o i) (s : Nat) (hs : s ≤ bgsCap BGS_L) :
    short (bgsLeafLabel p l o i s hs) ↔ s % 2 = 0 := by
  cases s <;> simp [short,narrow,bgsLeafLabel]

theorem edge_cut (p l o d i) (s : Nat) (hs : s ≤ bgsCap d.val) :
    short (bgsEdgeLabel p l o d i s hs) ↔ (edgeBase d.val + s) % 2 = 1 := by
  obtain ⟨j,hj⟩ := d
  unfold BGS_L at hj
  cases s with
  | zero => interval_cases j <;> simp [bgsEdgeLabel,short,narrow,edgeBase]
  | succ s => rfl

theorem bgs_one (v : BgsDigits) (hv : bgsValid v) : ∃ j : Fin 7, savedShort j.val (v j).val := by
  by_contra! bad
  obtain ⟨hcap,hsum⟩ := hv
  have heq : (v 0).val + (v 1).val + (v 2).val + (v 3).val + (v 4).val + (v 5).val + (v 6).val = 11 := by
    simpa [bgsSum,BGS_E,Fin.sum_univ_succ, add_assoc] using hsum
  have h0 := hcap 0; have h1 := hcap 1; have h2 := hcap 2; have h3 := hcap 3
  have h4 := hcap 4; have h5 := hcap 5; have h6 := hcap 6
  have hn0 := bad 0; have hn1 := bad 1; have hn2 := bad 2; have hn3 := bad 3
  have hn4 := bad 4; have hn5 := bad 5; have hn6 := bad 6
  change (v 0).val ≤ 2 at h0
  change (v 1).val ≤ 4 at h1; change (v 2).val ≤ 4 at h2; change (v 3).val ≤ 4 at h3
  change (v 4).val ≤ 4 at h4; change (v 5).val ≤ 4 at h5; change (v 6).val ≤ 5 at h6
  change ¬ (0 + (2 - (v 0).val)) % 2 = 1 at hn0
  change ¬ (1 + (4 - (v 1).val)) % 2 = 1 at hn1
  change ¬ (0 + (4 - (v 2).val)) % 2 = 1 at hn2
  change ¬ (1 + (4 - (v 3).val)) % 2 = 1 at hn3
  change ¬ (0 + (4 - (v 4).val)) % 2 = 1 at hn4
  change ¬ (0 + (4 - (v 5).val)) % 2 = 1 at hn5
  change ¬ (5 - (v 6).val) % 2 = 0 at hn6
  omega

theorem ht_auth_narrow (l tree) (h i : Nat) (hh : h < htHeight l.val) (hi) :
    narrow (htTreeLabel l tree h i hh.le hi) ↔ h % 2 = 0 := by
  cases h <;> simp_all [narrow,htTreeLabel]

theorem bgs_auth_narrow (p) (h i : Nat) (hh : h < BGS_U) (hi) :
    narrow (bgsMerkleSite p h i hh.le hi) ↔ h % 2 = 0 := by
  cases h <;> simp_all [narrow,bgsMerkleSite,bgsOwnerRootSite]

def countAuth (h : Nat) := ((List.range h).filter fun x => x % 2 == 0).length

theorem ht_auth_count :
    countAuth (htHeight 0) + countAuth (htHeight 1) +
      countAuth (htHeight 2) + countAuth (htHeight 3) = 19 := by decide

theorem bgs_auth_count : countAuth BGS_U = 3 := by decide

end ShrincsGolfCandidate.Bgs4.WidthEdges
#print axioms ShrincsGolfCandidate.Bgs4.WidthEdges.bgs_one
#print axioms ShrincsGolfCandidate.Bgs4.WidthEdges.ht_auth_narrow
#print axioms ShrincsGolfCandidate.Bgs4.WidthEdges.bgs_auth_narrow

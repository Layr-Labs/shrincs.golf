-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairLastDef
/-!
# `cL` is the last round of `coveredD` (`LReal.lean`)

Owner number `o < 512` of round 14 is the triple of its last three leaves (`ownT`).
-/
namespace P512L
open P512S
open ShrincsGolfCandidate.S2795 (Choice owner coveredLast meets leafSent child roundL roundN)

/-- Last three leaves of owner number `o`. -/
def ownT (o : ℕ) : Owner := (⟨o / 64 % 8, Nat.mod_lt _ (by decide)⟩, ⟨o / 8 % 8, Nat.mod_lt _ (by decide)⟩, ⟨o % 8, Nat.mod_lt _ (by decide)⟩)
theorem ownT_inj {o o' : ℕ} (h : o < 512) (h' : o' < 512) : ownT o = ownT o' ↔ o = o' := by
  unfold ownT; simp only [Prod.mk.injEq, Fin.mk.injEq]; omega
/-- The next owner of a middle round is `shift`. -/
theorem ownT_child {r : ℕ} (h2 : 2 ≤ r) (h14 : r < 14) (o : ℕ) (x : Leaf) : ownT (child r o x.val) = shift (ownT o) x := by
  have e : roundL r = 3 := by unfold roundL; rw [if_neg (by omega), if_pos h14]
  have := x.isLt
  unfold ownT child shift; rw [e]; simp only [Prod.mk.injEq, Fin.ext_iff]; omega
theorem owner_lt (U : ℕ) (c : Choice) : owner U c 14 < 512 := by
  rw [owner, dif_pos (by omega)]; exact Nat.mod_lt _ (by decide)

/-- Last leaf and word of a choice. -/
def lst (c : Choice) : SigL := (Fin.cast (by decide) (c.lf 14), Fin.cast (by decide) (c.wd 14))
theorem lst_leaf (c : Choice) : c.leaf 14 = (lst c).1.val := rfl
theorem lst_dig (c : Choice) (d : ℕ) : c.digit 14 d = dg (lst c).2 d := rfl

variable {I : Type}
/-- **Coverage in the last round**, for the signatures `H`. -/
theorem covLast_iff (U : ℕ) (H : I → Choice) (t : Choice) :
    coveredLast U (Set.range H) t ↔ ∀ d < 3, ∃ i, ownT (owner U (H i) 14) = ownT (owner U t 14) ∧ meetL d (lst t) (lst (H i)) := by
  unfold coveredLast
  simp only [Set.exists_range_iff, ownT_inj (owner_lt _ _) (owner_lt _ _)]
  refine forall_congr' fun d => forall_congr' fun _ => exists_congr fun i => and_congr_right fun _ => ?_
  unfold meets leafSent meetL
  rw [show roundL 14 = 2 from rfl]
  simp only [lst_leaf, lst_dig]

section
attribute [local instance 10] Classical.propDecidable
/-- **`cL` is the real last-round share**: `t x` is any target with last leaf and word `x` on a path that ends in owner `o`. -/
theorem cL_real [Fintype I] (U : ℕ) (H : I → Choice) {o : ℕ} (t : SigL → Choice) (ho : ∀ x, owner U (t x) 14 = o) (hx : ∀ x, lst (t x) = x) :
    cL (fun i => ownT (owner U (H i) 14)) (ownT o) (fun i => lst (H i)) = ShrincsGolfCandidate.S2795.umean SigL fun x => if coveredLast U (Set.range H) (t x) then 1 else 0 := by
  unfold cL
  simp only [covLast_iff, ho, hx]
  unfold ShrincsGolfCandidate.M167_2832.OccFirewall.umean ShrincsGolfCandidate.S2795.umean
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  beta_reduce
  congr
end
end P512L

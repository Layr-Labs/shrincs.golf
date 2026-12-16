-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Transport10
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Pair54.Row
open ShrincsGolfCandidate.CodeW Finset
noncomputable section
variable {U q : Nat}

def moment (k : Nat) (s : Bool) (v : Visitors U q) (p : Pth U) (r : Fin 15) :=
  umean (Fin q → Slot r) fun b => frac s v p r b ^ k

def joint (s t : Bool) (v : Visitors U q) (p z : Pth U) (r : Fin 15) :=
  umean (Fin q → Slot r) fun b => frac s v p r b * frac t v z r b

theorem single (k : Nat) (s : Bool) (v : Visitors U q) (p : Pth U) :
    umean (Ranks q) (fun w => cov s (v,w) p ^ k) = ∏ r, moment k s v p r := by
  refine Eq.trans ?_ (pi_mean (A := fun r => Fin q → Slot r)
    (fun r b => frac s v p r b ^ k))
  exact umean_congr fun w => by rw [factor, prod_pow]

theorem paired (s t : Bool) (v : Visitors U q) (p z : Pth U) :
    umean (Ranks q) (fun w => cov s (v,w) p * cov t (v,w) z) =
    ∏ r, joint s t v p z r := by
  refine Eq.trans ?_ (pi_mean (A := fun r => Fin q → Slot r)
    (fun r b => frac s v p r b * frac t v z r b))
  exact umean_congr fun w => by rw [factor, factor, prod_mul_distrib]

def marginal (U q k : Nat) :=
  umean (Visitors U q) fun v => umean (Pth U) fun p =>
    (3*(∏ r, moment k true v p r) + 5*(∏ r, moment k false v p r))/8

theorem marginal_eq (hu : Lane.Route U) (k : Nat) :
    umean (Draw U q × Pth U) (fun z => X z.1 z.2 ^ k) = marginal U q k := by
  rw [mix hu (fun x => x ^ k), umean_prod, umean_prod]
  apply umean_congr
  intro v
  rw [commute]
  apply umean_congr
  intro p
  simp only [div_eq_mul_inv, umean_mul_right, umean_add, umean_mul_left, single]

abbrev Cost (U q : Nat) := Draw U q → Pth U → Pth U → ℚ
def off (f : Cost U q) : ℚ :=
  umean (Draw U q) fun H => umean (Pth U) fun p =>
    ∑ z : Pth U, if z = p then 0 else f H p z

def PairLe (U q : Nat) (B : ℚ) : Prop :=
  off (U := U) (q := q) (fun H p z => X H p * X H z) ≤ B

def paths (K : Visitors U q → Pth U → Pth U → Fin 15 → ℚ) :=
  umean (Visitors U q) fun v => umean (Pth U) fun p =>
    ∑ z : Pth U, if z = p then 0 else ∏ r, K v p z r

def exactLaw (v : Visitors U q) (p z : Pth U) := joint (lane p) (lane z) v p z

theorem raw_eq :
    off (U := U) (q := q) (fun H p z => X H p * X H z) =
      paths (exactLaw (U := U) (q := q)) := by
  unfold off
  rw [umean_prod]
  apply umean_congr
  intro v
  rw [commute]
  apply umean_congr
  intro p
  rw [umean_sum univ (fun z w => if z = p then 0 else X (v,w) p * X (v,w) z)]
  apply sum_congr rfl
  intro z _
  by_cases e : z = p
  · simp only [if_pos e]
    unfold umean
    simp
  · simp only [if_neg e]
    exact paired (lane p) (lane z) v p z

-- Keep the actual labels. A majorant only needs both equal assignments
-- on the same owner, but both mixed orders on different owners.
def Upper (K : Visitors U q → Pth U → Pth U → Fin 15 → ℚ) :=
  ∀ v p z r s t, (own p 1 = own z 1 → s = t) → joint s t v p z r ≤ K v p z r

theorem raw_upper {K : Visitors U q → Pth U → Pth U → Fin 15 → ℚ} {B : ℚ}
    (hk : Upper K) (hb : paths K ≤ B) : PairLe U q B := by
  unfold PairLe
  rw [raw_eq]
  refine le_trans (umean_mono fun v => umean_mono fun p => sum_le_sum fun z _ => ?_) hb
  by_cases e : z = p
  · simp [e]
  simp only [if_neg e]
  have h (s : Bool) (y : Pth U) (r : Fin 15) (b : Fin q → Slot r) :
      0 ≤ frac s v y r b := umean_nonneg fun _ => by split <;> norm_num
  exact prod_le_prod (fun r _ => umean_nonneg fun b =>
    mul_nonneg (h _ _ _ b) (h _ _ _ b)) (fun r _ => hk v p z r _ _ fun eq => same_lane z p eq)

-- Load one does not require the pair majorant. A missing owner would need
-- a single visitor to open both the target child and its opposite half.
theorem child_inj {r o x y : Nat} (hr : r < 14) (hx : x < 2 ^ roundL r)
    (hy : y < 2 ^ roundL r) (e : child r o x = child r o y) : x = y := by
  unfold child roundL at *
  split_ifs at * <;> norm_num at * <;> omega

theorem opposite {r x : Nat} (hr : r < 14) (hx : x < 2 ^ roundL r) :
    ∃ y < 2 ^ roundL r, agr (roundL r) 0 x y ∧ ¬agr (roundL r) 1 x y ∧ x ≠ y := by
  refine ⟨if x < 2^(roundL r - 1) then 2^(roundL r - 1) else 0, ?_⟩
  unfold agr roundL at *
  split_ifs at * <;> norm_num at * <;> omega

theorem forcedCov {s : Bool} {H : Draw U 1} {p : Pth U} (hp : cov s H p ≠ 0) : p = H.1 0 := by
  classical
  have ex : ∃ a : Tape, ∀ r, direct s H.1 p r (H.2 r) (a r) := by
    by_contra! h
    apply hp
    unfold cov umean
    rw [sum_eq_zero (fun a _ => if_neg (not_forall.mpr (h a))), zero_div]
  obtain ⟨a,ha⟩ := ex
  have owners (r : Nat) (hr : r < 15) : own (H.1 0) r = own p r := by
    have test := ha ⟨r,hr⟩
    by_cases h : r < 14
    · rcases test.1 h with ⟨i,e⟩ | ox
      · rwa [Subsingleton.elim i (0 : Fin 1)] at e
      · obtain ⟨y,hy,hy0,hy1,diff⟩ := opposite h (lf_bound p r h)
        have h0 : 0 < roundL r := by unfold roundL; split_ifs <;> decide
        rcases test.2 0 (by simp [h,h0]) with ⟨i,e,_⟩ | ⟨_,all⟩
        · rwa [Subsingleton.elim i (0 : Fin 1)] at e
        · obtain ⟨i,ei⟩ := ox
          obtain ⟨j,ej⟩ := all y hy hy0 hy1
          rw [Subsingleton.elim i j] at ei
          exact (diff (child_inj h (lf_bound p r h) hy (ei.symm.trans ej))).elim
    · rcases test.2 0 (by simp [h]) with ⟨i,e,_⟩ | ⟨hh,_⟩
      · rwa [Subsingleton.elim i (0 : Fin 1)] at e
      · exact (h hh).elim
  refine Prod.ext (Fin.ext (owners 0 (by decide)).symm) (funext fun r => Fin.ext ?_)
  have e := owners (r.val+1) (by omega)
  rw [own, own, owners r.val (by omega)] at e
  simpa only [lf, dif_pos r.isLt] using (child_inj r.isLt (lf_bound (H.1 0) _ r.isLt) (lf_bound p _ r.isLt) e).symm

theorem forced {H : Draw U 1} {p : Pth U} (hp : X H p ≠ 0) : p = H.1 0 :=
  forcedCov hp

theorem one (U : Nat) : PairLe U 1 0 := by
  have z (H : Draw U 1) (p r : Pth U) :
      (if r = p then 0 else X H p * X H r) = 0 := by
    split
    · rfl
    next e =>
      by_cases hp : X H p = 0
      · rw [hp,zero_mul]
      by_cases hr : X H r = 0
      · rw [hr,mul_zero]
      exact (e ((forced hr).trans (forced hp).symm)).elim
  unfold PairLe off umean
  simp [z]
end
end Pair54.Row

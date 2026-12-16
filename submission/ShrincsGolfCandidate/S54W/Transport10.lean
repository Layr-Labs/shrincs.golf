-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Sampler10
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Pair54.Row
open ShrincsGolfCandidate.CodeW Lane
noncomputable section
variable {U q : Nat}

-- Delete exactly the unused high bits of each start, retaining all leaves.
def projectPath (hu : Route U) : Pth 64 ≃ Pth U × Fin (64/U) where
  toFun p := ((⟨p.1.val % U, by rcases hu with rfl|rfl|rfl <;> omega⟩,p.2),
    ⟨p.1.val / U, by rcases hu with rfl|rfl|rfl <;> omega⟩)
  invFun x := (⟨x.1.1.val + U*x.2.val, by rcases hu with rfl|rfl|rfl <;> omega⟩,x.1.2)
  left_inv p := Prod.ext (Fin.ext (Nat.mod_add_div _ _)) rfl
  right_inv x := by
    refine Prod.ext (Prod.ext (Fin.ext ?_) rfl) (Fin.ext ?_)
    all_goals dsimp; rcases hu with rfl|rfl|rfl <;> omega

def samples (hu : Route U) (q : Nat) :
    (Fin q → Pth 64 × Tape) ≃ Draw U q × (Fin q → Fin (64/U)) where
  toFun f := ((fun i => (projectPath hu (f i).1).1,fun r i => (f i).2 r),
    fun i => (projectPath hu (f i).1).2)
  invFun H i := ((projectPath hu).symm (H.1.1 i,H.2 i),fun r => H.1.2 r i)
  left_inv f := by funext i; simp
  right_inv H := by simp

theorem sampler (hu : Route U) (f : Draw U q → ℚ) :
    umean (Fin q → Pth 64 × Tape) (fun d => f (samples hu q d).1) =
    umean (Draw U q) f := by
  have : Nonempty (Fin (64/U)) := ⟨⟨0, by rcases hu with rfl|rfl|rfl <;> decide⟩⟩
  exact (umean_equiv (samples hu q) (fun x => f x.1)).trans (umean_prod_fst f)

def move (hu : Route U) (k : Fin 8) : Pth U ≃ Pth U where
  toFun p := (⟨shift U k.val p.1.val, Nat.mod_lt _ (by rcases hu with rfl|rfl|rfl <;> decide)⟩,p.2)
  invFun p := (⟨(p.1.val + U - 2*k.val) % U, Nat.mod_lt _ (by rcases hu with rfl|rfl|rfl <;> decide)⟩,p.2)
  left_inv p := by
    refine Prod.ext (Fin.ext ?_) rfl
    dsimp [shift]; rcases hu with rfl|rfl|rfl <;> omega
  right_inv p := by
    refine Prod.ext (Fin.ext ?_) rfl
    dsimp [shift]; rcases hu with rfl|rfl|rfl <;> omega

def sweep (hu : Route U) (k : Fin 8) (q : Nat) : Draw U q ≃ Draw U q :=
  Equiv.prodCongr (Equiv.piCongrRight fun _ => move hu k) (Equiv.refl _)

variable (hu : Route U) (k : Fin 8) (p h : Pth U)
include hu
theorem own_fixed (r : Nat) (hr : 2 ≤ r) : own (move hu k p) r = own p r := by
  induction r, hr using Nat.le_induction with
  | base => exact (invariants hu k.val p.1.val (lf p 0) (lf p 1)).2.2.1
  | succ r _ ih => rw [own, own, ih]; rfl

theorem same (r : Nat) :
    own (move hu k h) r = own (move hu k p) r ↔ own h r = own p r := by
  match r with
  | 0 => exact (aliases hu k.val _ _ h.1.isLt p.1.isLt).1
  | 1 =>
    change child 0 (shift U k.val h.1.val) (lf h 0) =
      child 0 (shift U k.val p.1.val) (lf p 0) ↔ child 0 h.1.val (lf h 0) = child 0 p.1.val (lf p 0)
    have hh : lf h 0 < 16 := (h.2 0).isLt
    have hp : lf p 0 < 16 := (p.2 0).isLt
    rw [translate hu _ _ _ h.1.isLt hh, translate hu _ _ _ p.1.isLt hp]
    change ((h.1.val*16+lf h 0)%512 + 32*k.val) % nOwners U 1 =
      ((p.1.val*16+lf p 0)%512 + 32*k.val) % nOwners U 1 ↔
      (h.1.val*16+lf h 0)%512 = (p.1.val*16+lf p 0)%512
    rcases hu with rfl|rfl|rfl <;> norm_num [nOwners] <;> omega
  | r+2 => rw [own_fixed hu k h _ (by omega), own_fixed hu k p _ (by omega)]

theorem child_same (r x : Nat) (hx : x < 2 ^ roundL r) :
    own (move hu k h) (r+1) = child r (own (move hu k p) r) x ↔
    own h (r+1) = child r (own p r) x := by
  match r with
  | 0 =>
    let t : Pth U := (p.1,fun i => if hi : i.val = 0 then ⟨x, by rw [hi]; exact hx⟩ else p.2 i)
    exact same hu k t h 1
  | 1 =>
    rw [own_fixed hu k h 2 le_rfl]
    have eq := (invariants hu k.val p.1.val (lf p 0) x).2.2.1
    exact iff_of_eq (congrArg (own h 2 = ·) eq)
  | r+2 => rw [own_fixed hu k h _ (by omega), own_fixed hu k p _ (by omega)]

omit hu in
theorem lf_bound (r : Nat) (hr : r < 14) : lf p r < 2 ^ roundL r := by
  unfold lf
  rw [dif_pos hr]
  exact (p.2 ⟨r,hr⟩).isLt

omit hu in
theorem same_lane (e : own h 1 = own p 1) : lane h = lane p := by
  rw [← lane_eq h 0, ← lane_eq p 0, e]

theorem direct_move (H : Draw U q) (s : Bool) (r : Fin 15) (a : Slot r) :
    direct s (sweep hu k q H).1 (move hu k p) r ((sweep hu k q H).2 r) a ↔
    direct s H.1 p r (H.2 r) a := by
  have op (x : Nat) (hx : x < 2 ^ roundL r.val) :
      hit (sweep hu k q H).1 (move hu k p) r.val x ↔ hit H.1 p r.val x :=
    exists_congr fun i => child_same hu k p (H.1 i) _ _ hx
  refine and_congr (forall_congr' fun hr => or_congr
    (exists_congr fun i => same hu k p (H.1 i) _) (op _ (lf_bound p _ hr))) ?_
  exact forall_congr' fun _ => forall_congr' fun _ => or_congr
    (exists_congr fun i => and_congr (same hu k p (H.1 i) _) Iff.rfl)
    (and_congr Iff.rfl (forall_congr' fun x => forall_congr' fun hx =>
      forall_congr' fun _ => forall_congr' fun _ => op x hx))

theorem cov_move (H : Draw U q) (s : Bool) :
    cov s (sweep hu k q H) (move hu k p) = cov s H p := by
  classical
  unfold cov
  apply umean_congr
  intro a
  exact if_congr (forall_congr' fun r => direct_move hu k p H s r (a r)) rfl rfl

omit hu in
theorem commute {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℚ) :
    umean A (fun x => umean B (f x)) = umean B (fun y => umean A fun x => f x y) := by
  unfold umean
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm, div_div, div_div, mul_comm]

-- The function may apply a power, indicator, or clipping before the lane average.
theorem mix (f : ℚ → ℚ) :
    umean (Draw U q × Pth U) (fun z => f (X z.1 z.2)) =
    umean (Draw U q × Pth U) (fun z =>
      (3*f (cov true z.1 z.2) + 5*f (cov false z.1 z.2))/8) := by
  let rot := fun i : Fin 8 => Equiv.prodCongr (sweep hu i q) (move hu i)
  let F := fun z : Draw U q × Pth U => f (X z.1 z.2)
  calc
    _ = umean (Fin 8) (fun i => umean _ fun z => F (rot i z)) := by
      simp only [umean_equiv, umean_const]; rfl
    _ = _ := by
      rw [commute]
      apply umean_congr
      rintro ⟨H,t⟩
      rw [← mixture]
      refine Eq.trans ?_ (umean_equiv (Equiv.addLeft (Fin.ofNat 8 (t.1.val/2))) (fun i => if i.val < 3 then f (cov true H t) else f (cov false H t)))
      apply umean_congr
      intro i
      change f (cov (lane (move hu i t)) (sweep hu i q H) (move hu i t)) = _
      rw [cov_move]
      have e : lane (move hu i t) = decide (((t.1.val/2) + i.val) % 8 < 3) :=
        congrArg (fun n => decide (n < 3)) (invariants hu i.val t.1.val 0 0).2.2.2
      rw [e]
      change _ = if (t.1.val/2%8+i.val)%8 < 3 then f (cov true H t) else f (cov false H t)
      rw [Nat.mod_add_mod]
      split <;> simp [*]
end
end Pair54.Row

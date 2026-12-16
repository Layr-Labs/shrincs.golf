-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Moments10
import ShrincsGolfCandidate.S54W.Marginal9
import ShrincsGolfCandidate.S2795.PairR1Tools
import ShrincsGolfCandidate.S54W.Grid15
import ShrincsGolfCandidate.S54W.Fold7
import Mathlib.Algebra.Order.Floor.Semifield

/-! Exact single-path law. A visitor stays labelled across rounds. Its current
class records owner equality, group membership, low-bit agreement or none.
The round-one book is chosen once for the target, including in the square. -/
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace Pair54.Row.Live
open ShrincsGolfCandidate.CodeW Mean Finset
noncomputable section
variable {U q : ℕ}

abbrev State (q : ℕ) := Fin q → Fin 4
def state (v : Visitors U q) (p : Pth U) (r : ℕ) : State q :=
  fun i => clsN r (own (v i) r) (own p r)

-- The terminal leaves come from the slots, not the paths.
abbrev Branch (r : Fin 15) := Fin (if r.val < 14 then 2 ^ roundL r.val else 1)
def branch (p : Pth U) (r : Fin 15) : Branch r :=
  ⟨lf p r.val, by
    split
    next h => exact lf_bound p _ h
    next h => simp [lf,h]⟩

abbrev Sample (q : ℕ) (r : Fin 15) :=
  Branch r × (Fin q → Branch r) × (Fin q → Slot r)
abbrev Starts (U q : ℕ) := Fin U × (Fin q → Fin U)
abbrev World (U q : ℕ) := Draw U q × Pth U
def columns (z : World U q) (r : Fin 15) : Sample q r :=
  (branch z.2 r, fun i => branch (z.1.1 i) r, z.1.2 r)

def path (u : Fin U) (b : ∀ r, Branch r) : Pth U :=
  (u, fun i => ⟨(b i.castSucc).val, by
    have h := (b i.castSucc).isLt
    simpa only [Fin.val_castSucc,if_pos i.isLt] using h⟩)

theorem path_branch (p : Pth U) : path p.1 (branch p) = p := by
  refine Prod.ext rfl (funext fun i => Fin.ext ?_)
  change lf p i.val = _
  rw [lf,dif_pos i.isLt]

theorem branch_path (u : Fin U) (b : ∀ r, Branch r) (r : Fin 15) :
    branch (path u b) r = b r := by
  apply Fin.ext
  change lf _ r.val = _
  by_cases h : r.val < 14
  · rw [lf,dif_pos h]; rfl
  · rw [lf,dif_neg h]
    have e := (b r).isLt
    have sz : (if r.val < 14 then 2 ^ roundL r.val else 1) = 1 := if_neg h
    omega

def rearrange (U q : ℕ) : World U q ≃ Starts U q × (∀ r, Sample q r) where
  toFun z := ((z.2.1, fun i => (z.1.1 i).1), columns z)
  invFun x := ((fun i => path (x.1.2 i) (fun r => (x.2 r).2.1 i), fun r => (x.2 r).2.2),
    path x.1.1 (fun r => (x.2 r).1))
  left_inv z := by
    simp only [columns,path_branch,Prod.mk.eta]
  right_inv x := by
    refine Prod.ext rfl (funext fun r => Prod.ext (branch_path x.1.1 (fun t => (x.2 t).1) r) ?_)
    exact Prod.ext (funext fun i => branch_path (x.1.2 i) (fun t => (x.2 t).2.1 i) r) rfl

theorem child_eq {r a b x y : ℕ} (hr : r < 14)
    (hx : x < 2 ^ roundL r) (hy : y < 2 ^ roundL r) :
    child r a x = child r b y ↔ clsN r a b ≤ 1 ∧ x = y := by
  have g : clsN r a b ≤ 1 ↔ a % mg r = b % mg r := by
    unfold clsN
    split_ifs <;> simp_all
  rw [g]
  unfold child mg roundL at *
  by_cases h : r < 2 <;> simp only [h,hr,if_true,if_false] at hx hy ⊢ <;> norm_num at hx hy ⊢ <;> omega

-- Reuse the four-class transition from CodeWBase. No rank data is
-- consulted by this transition.
def asChoice (p : Pth U) : Choice where
  u := Fin.ofNat 64 p.1.val
  lf r := if h : r.val < 14 then p.2 ⟨r.val,h⟩ else 0
  wd _ := 0

theorem asOwner (hu : Lane.Route U) (p : Pth U) (r : ℕ) (hr : r ≤ 14) :
    owner U (asChoice p) r = own p r := by
  induction r with
  | zero =>
    change p.1.val % 64 % U = p.1.val
    rw [Nat.mod_eq_of_lt (show p.1.val < 64 by rcases hu with rfl|rfl|rfl <;> omega), Nat.mod_eq_of_lt p.1.isLt]
  | succ r ih =>
    rw [owner, dif_pos (show r < 15 by omega),ih (by omega),own]
    simp only [asChoice,lf,dif_pos (show r < 14 by omega)]

theorem advance (hu : Lane.Route U) {r : Fin 15} (hr : r.val < 14)
    (v : Visitors U q) (p : Pth U) :
    state v p (r.val+1) = fun i => nt r.val (state v p r.val i)
      (branch p r).val (branch (v i) r).val := by
  funext i
  have e := cls_succ hu (asChoice p) (asChoice (v i)) hr
  simp only [cls,asOwner hu _ _ (by omega : r.val + 1 ≤ 14),asOwner hu _ _ hr.le] at e
  simp only [Choice.leaf,dif_pos r.isLt,asChoice,dif_pos hr] at e
  simpa only [state,branch,lf,dif_pos hr] using e

def tip (r : Fin 15) (x : Branch r) (a : Slot r) :=
  if r.val < 14 then x.val else a.1.val

def accepts (U : ℕ) (s : Bool) (r : Fin 15) (κ : State q)
    (d : Sample q r) (a : Slot r) : Prop :=
  let L := roundL r.val
  let l := tip r d.1 a
  let opened := fun x => ∃ i, κ i ≤ 1 ∧ (d.2.1 i).val = x
  (r.val < 14 → (∃ i, κ i = 0) ∨ opened l) ∧
  ∀ j < (if r.val < 14 then L else 3),
    (∃ i, κ i = 0 ∧
      let b := d.2.2 i
      let x := tip r (d.2.1 i) b
      (agr L j l x ∧ (¬agr L (j+1) l x ∨ digit U s r a j ≤ digit U s r b j)) ∨
      (r.val = 14 ∧ j = 2 ∧ digit U s r a 2 = 0 ∧ agr 2 1 l x ∧ digit U s r b 1 = 12)) ∨
    (r.val < 14 ∧ ∀ x < 2^L, agr L j l x → ¬agr L (j+1) l x → opened x)

theorem accepts_iff (z : World U q) (r : Fin 15) (a : Slot r) (s : Bool) :
    accepts U s r (state z.1.1 z.2 r.val) (columns z r) a ↔
      direct s z.1.1 z.2 r (z.1.2 r) a := by
  have zero (i) : state z.1.1 z.2 r.val i = 0 ↔ own (z.1.1 i) r.val = own z.2 r.val := by
    unfold state clsN
    split_ifs <;> simp_all
  have op (hr : r.val < 14) (x) (hx : x < 2^roundL r.val) :
      (∃ i, state z.1.1 z.2 r.val i ≤ 1 ∧ (branch (z.1.1 i) r).val = x) ↔
      hit z.1.1 z.2 r.val x := by
    refine exists_congr fun i => ?_
    rw [own]
    exact (child_eq hr (lf_bound _ _ hr) hx).symm
  refine and_congr (forall_congr' fun hr => or_congr (exists_congr zero) ?_)
    (forall_congr' fun j => forall_congr' fun _ => or_congr
      (exists_congr fun i => and_congr (zero i) Iff.rfl) ?_)
  · simp only [columns,tip,if_pos hr]
    exact op hr _ (lf_bound _ _ hr)
  · apply and_congr_right
    intro hr
    simp only [columns,tip,if_pos hr]
    exact forall_congr' fun x => forall_congr' fun hx => forall_congr' fun _ =>
      forall_congr' fun _ => op hr x hx

open Classical in
def portion (U : ℕ) (s : Bool) (r : Fin 15) (κ : State q) (d : Sample q r) :=
  umean (Slot r) fun a => if accepts U s r κ d a then (1 : ℚ) else 0

theorem portion_eq (z : World U q) (r : Fin 15) (s : Bool) :
    portion U s r (state z.1.1 z.2 r.val) (columns z r) =
    frac s z.1.1 z.2 r (z.1.2 r) := by
  classical
  exact umean_congr fun a => if_congr (accepts_iff z r a s) rfl rfl

def nextState (r : Fin 15) (κ : State q) (d : Sample q r) : State q :=
  if r.val < 14 then fun i => nt r.val (κ i) d.1.val (d.2.1 i).val else κ

abbrev Score (q : ℕ) := Fin 15 → State q → ℚ → ℕ
abbrev TapeOf (q : ℕ) {n : ℕ} (rs : Fin n → Fin 15) := ∀ j, Sample q (rs j)

/-- F tests the total score. A rejected local class can receive a score
outside the histogram. For unbinned moments use a constant test. -/
def chain (U : ℕ) (s : Bool) (k : ℕ) (score : Score q) :
    (n : ℕ) → (Fin n → Fin 15) → State q → (ℕ → ℚ) → ℚ
  | 0, _, _, F => F 0
  | n+1, rs, κ, F => umean (Sample q (rs 0)) fun d =>
    let x := portion U s (rs 0) κ d
    x ^ k * chain U s k score n (fun i => rs i.succ)
      (nextState (rs 0) κ d) (fun j => F (score (rs 0) κ x + j))

theorem chain_eq (U : ℕ) (s : Bool) (k : ℕ) (score : Score q) :
    ∀ (n : ℕ) (rs : Fin n → Fin 15) (κ : State q) (F : ℕ → ℚ)
      (st : TapeOf q rs → Fin (n+1) → State q),
      (∀ w, st w 0 = κ) →
      (∀ w i, st w i.succ = nextState (rs i) (st w i.castSucc) (w i)) →
      chain U s k score n rs κ F = umean (TapeOf q rs) fun w =>
        let x := fun i => portion U s (rs i) (st w i.castSucc) (w i)
        (∏ i, x i) ^ k * F (∑ i, score (rs i) (st w i.castSucc) (x i))
  | 0, rs, _, F, _, _, _ => by
    simp only [chain,univ_eq_empty,prod_empty,sum_empty,one_pow,one_mul]
    exact (umean_const _ _).symm
  | n+1, rs, κ, F, st, h0, hn => by
    rw [chain, ← umean_equiv (Fin.consEquiv (fun i => Sample q (rs i)))]
    conv => rhs; rw [umean_prod]
    apply umean_congr
    intro d
    let join := fun w => Fin.consEquiv (fun i => Sample q (rs i)) (d,w)
    let tail := fun w (i : Fin (n+1)) => st (join w) i.succ
    have e (w) : tail w 0 = nextState (rs 0) κ d := by
      unfold tail
      rw [hn, Fin.castSucc_zero, h0]
      rfl
    have step (w) (i : Fin n) : tail w i.succ =
        nextState (rs i.succ) (tail w i.castSucc) (w i) := by
      unfold tail
      rw [hn]
      rfl
    dsimp only
    rw [chain_eq U s k score n _ _ _ tail e step, ← umean_mul_left]
    apply umean_congr
    intro w
    dsimp only
    conv => rhs; rw [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.castSucc_zero, h0,mul_pow,mul_assoc]
    rfl

def initial (u : Starts U q) : State q := fun i => clsN 0 (u.2 i).val u.1.val

def totalScore (score : Score q) (z : World U q) :=
  ∑ r : Fin 15, score r (state z.1.1 z.2 r.val)
    (frac (lane z.2) z.1.1 z.2 r (z.1.2 r))

def run (U : ℕ) (s : Bool) (k : ℕ) (score : Score q) (F : ℕ → ℚ) (κ : State q) :=
  chain U s k score 15 id κ F

theorem conditional (hu : Lane.Route U) (k : ℕ) (score : Score q) (F : ℕ → ℚ)
    (u : Starts U q) :
    run U (decide (u.1.val / 2 % 8 < 3)) k score F (initial u) =
    umean (∀ r, Sample q r) fun w =>
      let z := (rearrange U q).symm (u,w)
      X z.1 z.2 ^ k * F (totalScore score z) := by
  let z := fun w => (rearrange U q).symm (u,w)
  let st := fun w (i : Fin 16) => state (z w).1.1 (z w).2 (min i.val 14)
  have col (w) : columns (z w) = w :=
    congrArg Prod.snd ((rearrange U q).apply_symm_apply (u,w))
  have trans (w) (i : Fin 15) : st w i.succ = nextState i (st w i.castSucc) (w i) := by
    simp only [st,Fin.val_castSucc,Fin.val_succ,min_eq_left (show i.val ≤ 14 by omega),
      nextState]
    by_cases h : i.val < 14
    · rw [if_pos h, min_eq_left h, advance hu h]
      exact congrArg (fun d : Sample q i => fun j =>
        nt i.val (state (z w).1.1 (z w).2 i.val j) d.1.val (d.2.1 j).val)
        (congrFun (col w) i)
    · rw [if_neg h, min_eq_right (by omega),show i.val = 14 by omega]
  unfold run
  rw [chain_eq U _ k score 15 id (initial u) F st (fun _ => rfl) trans]
  apply umean_congr
  intro w
  have E (i : Fin 15) : st w i.castSucc = state (z w).1.1 (z w).2 i.val := by
    unfold st
    rw [Fin.val_castSucc,min_eq_left (by omega)]
  have B (i : Fin 15) (s : Bool) :
      portion U s i (st w i.castSucc) (w i) =
      frac s (z w).1.1 (z w).2 i ((z w).1.2 i) := by
    rw [E, ← portion_eq, col]
  simp only [id_eq,B,X,factor,totalScore]
  simp only [E]
  rfl

def startClass (w : Fin U) := clsN 0 w.val 0

theorem shift_start (hu : Lane.Route U) [NeZero U] (v t : Fin U) :
    clsN 0 (v+t).val t.val = startClass v := by
  have h (m : ℕ) (hm : m = 2 ∨ m = 32) :
      (v+t).val % m = t.val % m ↔ v.val % m = 0 % m := by
    rw [Fin.val_add]
    rcases hm with rfl|rfl <;> rcases hu with rfl|rfl|rfl <;> omega
  have z : (v+t).val = t.val ↔ v.val = 0 := by
    rw [← Fin.ext_iff, add_eq_right, Fin.ext_iff]; rfl
  simp only [startClass,clsN,show mg 0 = 32 by rfl,show ml 0 = 2 by rfl,z,
    h 32 (Or.inr rfl),h 2 (Or.inl rfl)]

def startMean (U : ℕ) (g : State q → ℚ) :=
  umean (Fin q → Fin U) fun v => g (fun i => startClass (v i))

theorem start_cond (hu : Lane.Route U) [NeZero U] (g : State q → ℚ) (t : Fin U) :
    umean (Fin q → Fin U) (fun v => g (initial (t,v))) = startMean U g := by
  rw [← umean_equiv (Equiv.arrowCongr (Equiv.refl (Fin q)) (Equiv.addRight t))]
  apply umean_congr
  intro v
  exact congrArg g (funext fun i => shift_start hu (v i) t)

theorem lane_mean (hu : Lane.Route U) (a b : ℚ) :
    umean (Fin U) (fun i => if i.val / 2 % 8 < 3 then a else b) = (3*a+5*b)/8 := by
  let _ : NeZero U := ⟨by rcases hu with rfl|rfl|rfl <;> decide⟩
  let f := fun i : Fin U => if i.val / 2 % 8 < 3 then a else b
  let rot := fun k : Fin 8 => Equiv.addRight (Fin.ofNat U (2*k.val))
  calc
    _ = umean (Fin 8) (fun k => umean (Fin U) fun i => f (rot k i)) := by
      simp only [umean_equiv,umean_const]; rfl
    _ = _ := by
      rw [commute, ← umean_const (Fin U) ((3*a+5*b)/8)]
      apply umean_congr
      intro i
      rw [← Lane.mixture, ← umean_equiv (Equiv.addLeft (Fin.ofNat 8 (i.val / 2)))
        (fun k => if k.val < 3 then a else b)]
      apply umean_congr
      intro k
      change (if (i.val+2*k.val%U)%U/2%8 < 3 then a else b) =
        if (i.val/2%8+k.val)%8 < 3 then a else b
      rw [Nat.add_mod_mod,Nat.mod_add_mod]
      exact if_congr (congrArg (· < 3) (Lane.invariants hu k.val i.val 0 0).2.2.2 |>.to_iff) rfl rfl

def value (U : ℕ) (k : ℕ) (score : Score q) (F : ℕ → ℚ) :=
  (3 * startMean U (run U true k score F) + 5 * startMean U (run U false k score F)) / 8

theorem score_eq (hu : Lane.Route U) (k : ℕ) (score : Score q) (F : ℕ → ℚ) :
    umean (World U q) (fun z => X z.1 z.2 ^ k * F (totalScore score z)) =
    value U k score F := by
  let _ : NeZero U := ⟨by rcases hu with rfl|rfl|rfl <;> decide⟩
  rw [← umean_equiv (rearrange U q).symm, umean_prod]
  simp only [← conditional hu]
  rw [umean_prod]
  unfold value
  rw [← lane_mean hu]
  apply umean_congr
  intro t
  split
  next h => simp only [decide_eq_true h]; exact start_cond hu _ _
  next h => simp only [decide_eq_false h]; exact start_cond hu _ _

theorem moments (hu : Lane.Route U) (q k : ℕ) :
    marginal U q k = value (q := q) U k (fun _ _ _ => 0) (fun _ => 1) := by
  rw [← marginal_eq hu, ← score_eq hu]
  simp only [mul_one]

/-! Each score selects the same submeasure for all three powers, even
when zero-product classes were skipped by the integer checker. -/

def bucket (U : ℕ) (score : Score q) (j k : ℕ) : ℚ :=
  2 ^ 196 * value U k score (fun t => if t = j then 1 else 0)

def slice (score : Score q) (j : ℕ) (z : World U q) : ℚ :=
  if totalScore score z = j then Marginal.uniform _ z else 0

theorem slice_power (hu : Lane.Route U) (score : Score q) (j k : ℕ) :
    Marginal.avg (slice score j : World U q → ℚ) (fun z => X z.1 z.2 ^ k) =
      bucket U score j k := by
  rw [bucket, ← score_eq hu, ← Marginal.uniform_eq]
  unfold Marginal.avg
  apply sum_congr rfl
  intro z _
  unfold slice
  split <;> simp [*]

def accurate (U : ℕ) (score : Score q) (j row : ℕ) : Prop :=
  ∀ k ≤ 2, let n : ℕ := (row >>> (200*k)) % 2^200
           (n : ℚ) ≤ bucket U score j k ∧ bucket U score j k ≤ ↑(n + Clip.err)

theorem slice_fits (hu : Lane.Route U) (score : Score q) {j row : ℕ}
    (h : accurate U score j row) :
    Marginal.fits (fun z : World U q => X z.1 z.2) (slice score j)
      (row % 2^200 + Clip.err) ((row >>> 200) % 2^200) ((row >>> 400) % 2^200) := by
  have B := slice_power hu score j
  have p := B 0
  have m := B 1
  simp only [Marginal.avg,pow_zero,mul_one] at p
  simp only [pow_one] at m
  unfold Marginal.fits Marginal.sq
  rw [p,m,B 2]
  refine ⟨?_,(h 0 (by decide)).2,(h 1 (by decide)).1,(h 1 (by decide)).2,h 2 le_rfl⟩
  intro z
  unfold slice Marginal.uniform
  split <;> positivity

theorem bins (hu : Lane.Route U) (score : Score q) (active : ℕ → Bool)
    (rs : List ℕ)
    (checks : ∀ j row, rs[j]? = some row → active row → accurate U score j row) :
    Marginal.Bins (fun z : World U q => X z.1 z.2) (rs.filter active) (Marginal.uniform _) := by
  suffices ∀ (rows : List ℕ) (a : ℕ) (w : World U q → ℚ),
      (∀ j row, rows[j]? = some row → active row → accurate U score (a+j) row) →
      (∀ z, 0 ≤ w z) → (∀ z, a ≤ totalScore score z → w z = Marginal.uniform _ z) →
      Marginal.Bins (fun z => X z.1 z.2) (rows.filter active) w by
    refine this rs 0 _ (by simpa using checks) (fun z => ?_) (fun _ _ => rfl)
    unfold Marginal.uniform
    positivity
  intro rows
  induction rows with
  | nil => exact fun _ _ _ nn _ => nn
  | cons r rs ih =>
    intro a w ok nn live
    have tail (j row) (h : rs[j]? = some row) (e : active row) :
        accurate U score (a+1+j) row := by
      rw [show a+1+j = a+(j+1) by omega]
      exact ok (j+1) row h e
    rw [List.filter_cons]
    split
    next e =>
      rw [Marginal.Bins]
      refine ⟨slice score a, slice_fits hu score (ok 0 r rfl e), ih (a+1) _ tail ?_ ?_⟩
      · intro z
        unfold slice
        split
        next h => rw [live z (le_of_eq h.symm), sub_self]
        next => simpa using nn z
      · intro z hz
        rw [slice, if_neg (by omega), sub_zero,live z (by omega)]
    next => exact ih (a+1) w tail nn fun z hz => live z (by omega)


/-! Reduce labelled draws to populations. Reindexing always moves a
visitor's branch and slot together. -/
abbrev Pop := Fin 4 → ℕ
abbrev Rule := Fin 15 → Pop → ℚ → ℕ
def population {I : Type} [Fintype I] (κ : I → Fin 4) : Pop :=
  fun c => (univ.filter fun i => κ i = c).card

def byPop (rule : Rule) : Score q := fun r κ => rule r (population κ)

theorem reindex {κ η : State q} (h : population κ = population η) :
    ∃ e : Equiv.Perm (Fin q), ∀ i, η (e i) = κ i := by
  let f (c : Fin 4) : {i // κ i = c} ≃ {i // η i = c} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype,Fintype.card_subtype]; exact congrFun h c)
  refine ⟨(Equiv.sigmaFiberEquiv κ).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv η)), fun i => ?_⟩
  exact (f (κ i) ⟨i,rfl⟩).property

theorem population_eq {κ η : State q} (e : Equiv.Perm (Fin q))
    (h : ∀ i, η (e i) = κ i) : population κ = population η := by
  funext c
  simp only [population,card_filter]
  exact Fintype.sum_equiv e _ _ fun i => by rw [h]

def permute (r : Fin 15) (e : Equiv.Perm (Fin q)) : Equiv.Perm (Sample q r) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr
    (Equiv.arrowCongr e (Equiv.refl _)) (Equiv.arrowCongr e (Equiv.refl _)))

theorem portion_perm (U : ℕ) (s : Bool) (r : Fin 15) {κ η : State q}
    (e : Equiv.Perm (Fin q)) (h : ∀ i, η (e i) = κ i) (d : Sample q r) :
    portion U s r η (permute r e d) = portion U s r κ d := by
  classical
  apply umean_congr
  intro a
  apply if_congr _ rfl rfl
  have move (P : Fin q → Prop) : (∃ i, P i) ↔ ∃ i, P (e i) :=
    e.surjective.exists
  have o (x : ℕ) : (∃ i, η i ≤ 1 ∧ ((permute r e d).2.1 i).val = x) ↔
      (∃ i, κ i ≤ 1 ∧ (d.2.1 i).val = x) := by
    rw [move]
    simp only [h,permute,Equiv.prodCongr_apply,Prod.map,Equiv.arrowCongr_apply,Function.comp_apply,
      Equiv.refl_apply,Equiv.symm_apply_apply]
  have z : (∃ i, η i = 0) ↔ ∃ i, κ i = 0 := by rw [move]; simp only [h]
  refine and_congr (forall_congr' fun _ => or_congr z (o _))
    (forall_congr' fun j => forall_congr' fun _ => or_congr ?_
      (and_congr Iff.rfl (forall_congr' fun x => forall_congr' fun _ =>
        forall_congr' fun _ => forall_congr' fun _ => o x)))
  rw [move]
  simp only [h,permute,Equiv.prodCongr_apply,Prod.map,Equiv.arrowCongr_apply,Function.comp_apply,
    Equiv.refl_apply,Equiv.symm_apply_apply]

theorem next_perm (r : Fin 15) {κ η : State q}
    (e : Equiv.Perm (Fin q)) (h : ∀ i, η (e i) = κ i) (d : Sample q r) :
    population (nextState r κ d) = population (nextState r η (permute r e d)) := by
  apply population_eq e
  intro i
  simp only [nextState]
  split <;> simp only [h,permute,Equiv.prodCongr_apply,Prod.map,Equiv.arrowCongr_apply,Function.comp_apply,
    Equiv.refl_apply,Equiv.symm_apply_apply]

theorem anonymous (U : ℕ) (s : Bool) (k : ℕ) (rule : Rule) (n : ℕ)
    (rs : Fin n → Fin 15) {κ η : State q} (h : population κ = population η)
    (F : ℕ → ℚ) :
    chain U s k (byPop rule) n rs κ F = chain U s k (byPop rule) n rs η F := by
  induction n generalizing κ η F with
  | zero => rfl
  | succ n ih =>
    rw [chain,chain]
    obtain ⟨e,he⟩ := reindex h
    conv => rhs; rw [← umean_equiv (permute (rs 0) e)]
    apply umean_congr
    intro d
    have same : byPop rule (rs 0) η = byPop rule (rs 0) κ := by unfold byPop; rw [h]
    simp only [portion_perm U s _ e he,same]
    exact congrArg (_ * ·) (ih _ (next_perm _ e he d) _)

def weights (U : ℕ) : Pop :=
  if U = 16 then ![4,0,28,32] else if U = 32 then ![2,0,30,32] else ![1,1,30,32]

theorem start_count (hu : Lane.Route U) (c : Fin 4) :
    64 * population (@startClass U) c = U * weights U c := by
  simp only [population,card_filter]
  rcases hu with rfl|rfl|rfl <;> fin_cases c <;> decide +kernel

theorem start_one (hu : Lane.Route U) (f : Fin 4 → ℚ) :
    umean (Fin U) (fun u => f (startClass u)) = (∑ c, (weights U c : ℚ) * f c) / 64 := by
  have hu' : (0 : ℚ) < U := by rcases hu with rfl|rfl|rfl <;> norm_num
  rw [umean, Fintype.card_fin, ← Fintype.sum_fiberwise (@startClass U)]
  apply (div_eq_div_iff hu'.ne' (by norm_num : (64:ℚ) ≠ 0)).mpr
  rw [sum_mul,sum_mul]
  apply sum_congr rfl
  intro c _
  have x : (64:ℚ) * population (@startClass U) c = U * (weights U c : ℚ) := by
    exact_mod_cast start_count hu c
  have fixed (v : {u : Fin U // startClass u = c}) : startClass v.val = c := v.property
  simp only [fixed,sum_const,card_univ,nsmul_eq_mul,Fintype.card_subtype]
  unfold population at x
  linear_combination f c * x

def addClass (b : Pop) (c : Fin 4) : Pop :=
  fun i => (if c = i then 1 else 0) + b i

def seed (U : ℕ) (f : Pop → ℚ) : ℕ → Pop → ℚ
  | 0, b => f b
  | n+1, b => (∑ c, (weights U c : ℚ) * seed U f n (addClass b c)) / 64

theorem seed_eq (hu : Lane.Route U) (f : Pop → ℚ) (q : ℕ) (b : Pop) :
    startMean U (q := q) (fun κ => f (b + population κ)) = seed U f q b := by
  induction q generalizing b with
  | zero =>
    have e (κ : State 0) : population κ = 0 := by ext; simp [population]
    simp only [startMean,e,add_zero,umean_const,seed]
  | succ q ih =>
    rw [startMean,← umean_equiv (Fin.consEquiv fun _ : Fin (q+1) => Fin U),
      umean_prod,seed,← start_one hu (fun c => seed U f q (addClass b c))]
    apply umean_congr
    intro u
    rw [← ih]
    apply umean_congr
    intro v
    apply congrArg f
    funext c
    simp only [Pi.add_apply,addClass,population,card_filter,Fin.sum_univ_succ,
      Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ]
    omega

def representative (q : ℕ) (b : Pop) : State q :=
  if h : ∃ κ : State q, population κ = b then h.choose else fun _ => 0

def suffix (U q : ℕ) (s : Bool) (k : ℕ) (rule : Rule) {n : ℕ} (rs : Fin n → Fin 15)
    (F : ℕ → ℚ) (p : Pop) :=
  chain U s k (byPop rule) n rs (representative q p) F

theorem suffix_eq (U : ℕ) (s : Bool) (k : ℕ) (rule : Rule) {n : ℕ} (rs : Fin n → Fin 15)
    (F : ℕ → ℚ) (κ : State q) :
    suffix U q s k rule rs F (population κ) = chain U s k (byPop rule) n rs κ F := by
  apply anonymous
  have h : ∃ η : State q, population η = population κ := ⟨κ,rfl⟩
  rw [representative,dif_pos h]
  exact h.choose_spec

def eval (U q : ℕ) (s : Bool) (k : ℕ) (rule : Rule) (F : ℕ → ℚ) (b : Pop) :=
  suffix U q s k rule (n := 15) id F b

theorem eval_eq (U : ℕ) (s : Bool) (k : ℕ) (rule : Rule) (F : ℕ → ℚ) (κ : State q) :
    eval U q s k rule F (population κ) = run U s k (byPop rule) F κ :=
  suffix_eq U s k rule id F κ

theorem start_eval (hu : Lane.Route U) (q : ℕ) (s : Bool) (k : ℕ) (rule : Rule) (F : ℕ → ℚ) :
    startMean U (q := q) (run U s k (byPop rule) F) = seed U (eval U q s k rule F) q 0 := by
  rw [← seed_eq hu]
  simp only [zero_add,eval_eq]

theorem value_seed (hu : Lane.Route U) (q k : ℕ) (rule : Rule) (F : ℕ → ℚ) :
    value U (q := q) k (byPop rule) F =
      (3 * seed U (eval U q true k rule F) q 0 +
       5 * seed U (eval U q false k rule F) q 0) / 8 := by
  rw [value, start_eval hu, start_eval hu]

/-! Average out visitors outside the group before applying a local rank
law. Class 2 can join the next group. Class 3 can only reach class 2. -/
open Function

def popAt (S : Finset (Fin q)) (κ : State q) : Pop :=
  fun c => (S.filter fun i => κ i = c).card

def draw {A : Type} [Fintype A] (g : A → Fin 4) (f : Pop → ℚ) (b : Pop) :=
  umean A fun a => f (addClass b (g a))

theorem peel {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    (g : A → Fin 4) (S : Finset (Fin q)) (f : (Fin q → A) → Pop → ℚ)
    (hf : ∀ v, ∀ i ∈ S, ∀ a, f (update v i a) = f v) :
    umean (Fin q → A) (fun v => f v (popAt S (g ∘ v))) =
      umean (Fin q → A) (fun v => (draw g)^[S.card] (f v) 0) := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have e (κ : State q) : popAt ∅ κ = 0 := by ext; simp [popAt]
    simp [e]
  | insert i S hi ih =>
    have insert_eq (v : Fin q → A) (a : A) :
        popAt (insert i S) (g ∘ update v i a) = addClass (popAt S (g ∘ v)) (g a) := by
      funext c
      simp only [popAt,card_filter,sum_insert hi,comp_apply,update_self,addClass]
      exact congrArg (_ + ·) (sum_congr rfl fun j hj => by
        rw [update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))])
    have swap (p : (Fin q → A) → ℚ) :
        umean (Fin q → A) p = umean A fun a => umean (Fin q → A) fun v =>
          p (update v i a) := P512S.mean_upd i p
    rw [swap,commute,card_insert_of_notMem hi]
    simp only [insert_eq,hf _ i (mem_insert_self i S),iterate_succ_apply]
    exact ih (fun v => draw g (f v)) (fun v j hj a => by rw [hf v j (mem_insert_of_mem hj) a])

variable {r : Fin 15}

theorem portion_dep (U : ℕ) (s : Bool) (κ : State q) (l : Branch r)
    {v w : Fin q → Branch r} {b t : Fin q → Slot r}
    (hv : ∀ i, κ i ≤ 1 → v i = w i) (hb : ∀ i, κ i = 0 → b i = t i) :
    portion U s r κ (l,v,b) = portion U s r κ (l,w,t) := by
  classical
  apply umean_congr
  intro a
  apply if_congr _ rfl rfl
  have op (x : ℕ) : (∃ i, κ i ≤ 1 ∧ (v i).val = x) ↔ ∃ i, κ i ≤ 1 ∧ (w i).val = x :=
    exists_congr fun i => and_congr_right fun h => by rw [hv i h]
  refine and_congr (forall_congr' fun _ => or_congr Iff.rfl (op _))
    (forall_congr' fun j => forall_congr' fun _ => or_congr
      (exists_congr fun i => and_congr_right fun h => ?_)
      (and_congr Iff.rfl (forall_congr' fun x => forall_congr' fun _ =>
        forall_congr' fun _ => forall_congr' fun _ => op x)))
  dsimp only
  rw [hv i (by omega),hb i h]

def group (κ : State q) := univ.filter fun i => κ i ≤ 1
def layer (κ : State q) (c : Fin 4) := univ.filter fun i => κ i = c

def branchStep (l : Branch r) (κ : State q) (v : Fin q → Branch r) : State q :=
  fun i => nt r.val (κ i) l.val (v i).val

def background (l : Branch r) (c : Fin 4) :=
  draw (fun x : Branch r => nt r.val c l.val x.val)

theorem peel_layer (l : Branch r) (κ : State q) (c : Fin 4)
    (S : Finset (Fin q)) (dis : Disjoint S (layer κ c))
    (f : (Fin q → Branch r) → Pop → ℚ)
    (hf : ∀ v, ∀ i ∈ layer κ c, ∀ a, f (update v i a) = f v) :
    umean (Fin q → Branch r) (fun v => f v (popAt (S ∪ layer κ c) (branchStep l κ v))) =
    umean (Fin q → Branch r) (fun v =>
      (background l c)^[population κ c] (f v) (popAt S (branchStep l κ v))) := by
  let g := fun x : Branch r => nt r.val c l.val x.val
  let p := fun v => popAt S (branchStep l κ v)
  have cut (v : Fin q → Branch r) :
      popAt (S ∪ layer κ c) (branchStep l κ v) = p v + popAt (layer κ c) (g ∘ v) := by
    funext j
    simp only [p,Pi.add_apply,popAt,card_filter,sum_union dis]
    exact congrArg (_ + ·) (sum_congr rfl fun i hi => by
      simp only [branchStep,(mem_filter.mp hi).2,g,comp_apply])
  let _ : NeZero (if r.val < 14 then 2 ^ roundL r.val else 1) :=
    ⟨by split <;> positivity⟩
  let L := fun v b => f v (p v + b)
  have dep (v) (i) (hi : i ∈ layer κ c) (a) : L (update v i a) = L v := by
    have e : p (update v i a) = p v := by
      funext j
      apply congrArg Finset.card
      apply filter_congr
      intro t ht
      rw [branchStep,branchStep,update_of_ne (show t ≠ i from fun h => disjoint_right.mp dis hi (h ▸ ht))]
    unfold L
    rw [hf v i hi a,e]
  have translate (v) (n) (b : Pop) :
      (draw g)^[n] (L v) b = (draw g)^[n] (f v) (p v + b) := by
    induction n generalizing b with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      apply umean_congr
      intro a
      rw [ih]
      apply congrArg ((draw g)^[n] (f v))
      ext j
      simp only [Pi.add_apply,addClass]
      omega
  simp only [cut]
  refine (peel g (layer κ c) L dep).trans (umean_congr fun v => ?_)
  rw [translate,add_zero]
  rfl

theorem background_eq (U : ℕ) (s : Bool) (κ : State q) (l : Branch r)
    (b : Fin q → Slot r) (F : ℚ → Pop → ℚ) :
    umean (Fin q → Branch r) (fun v =>
      F (portion U s r κ (l,v,b)) (population (branchStep l κ v))) =
    umean (Fin q → Branch r) (fun v =>
      (background l 3)^[population κ 3]
        ((background l 2)^[population κ 2] (F (portion U s r κ (l,v,b))))
        (popAt (group κ) (branchStep l κ v))) := by
  have full : (group κ ∪ layer κ 3) ∪ layer κ 2 = univ := by
    ext i
    simp only [group,layer,mem_union,mem_filter,mem_univ,true_and,iff_true]
    omega
  have d2 : Disjoint (group κ ∪ layer κ 3) (layer κ 2) := by
    simp only [disjoint_left,group,layer,mem_union,mem_filter,mem_univ,true_and]
    intro i
    omega
  have d3 : Disjoint (group κ) (layer κ 3) := by
    simp only [disjoint_left,group,layer,mem_filter,mem_univ,true_and]
    intro i
    omega
  let f := fun v => F (portion U s r κ (l,v,b))
  have dep (c : Fin 4) (hc : 1 < c) (v) (i) (hi : i ∈ layer κ c) (a) :
      f (update v i a) = f v := by
    have e := (mem_filter.mp hi).2
    exact congrArg F (portion_dep U s κ l
      (fun j hj => update_of_ne (by intro eq; subst j; omega : j ≠ i) a v) (fun _ _ => rfl))
  have one := peel_layer l κ 2 _ d2 f (dep 2 (by decide))
  rw [full] at one
  exact one.trans (peel_layer l κ 3 _ d3 (fun v => (background l 2)^[population κ 2] (f v))
    (fun v i hi a => by rw [dep 3 (by decide) v i hi a]))

def traffic (r : Fin 15) (c : Fin 4) : Pop :=
  if r.val = 0 then (if c = 2 then ![0,1,3,12] else ![0,0,4,12])
  else if r.val = 1 then (if c = 2 then ![0,1,1,14] else ![0,0,2,14])
  else if c = 2 then ![0,1,0,7] else ![0,0,1,7]

theorem traffic_counts (hr : r.val < 14) (c : Fin 4) (hc : c = 2 ∨ c = 3)
    (l : Branch r) (j : Fin 4) :
    population (fun x : Branch r => nt r.val c l.val x.val) j = traffic r c j := by
  simp only [population,card_filter]
  have middle : ∀ a : Fin 8, ∀ b : Fin 4, ∀ d : Fin 4, d = 2 ∨ d = 3 →
      (∑ x : Fin 8, if nt 2 d a.val x.val = b then 1 else 0) = traffic 2 d b := by
    decide +kernel
  by_cases z : r.val = 0
  · obtain rfl : r = 0 := Fin.ext z
    revert l j
    rcases hc with rfl|rfl <;> decide +kernel
  by_cases o : r.val = 1
  · obtain rfl : r = 1 := Fin.ext o
    revert l j
    rcases hc with rfl|rfl <;> decide +kernel
  have sz : (if r.val < 14 then 2 ^ roundL r.val else 1) = 8 := by
    rw [if_pos hr,roundL,if_neg (by omega),if_pos hr]
    decide
  let e : Branch r ≃ Fin 8 := finCongr sz
  refine Eq.trans (Fintype.sum_equiv e _ _ ?_) ((middle (e l) j c hc).trans ?_)
  · intro x
    have eq : ml (r.val+1) = ml (2+1) := by unfold ml; split_ifs <;> omega
    simp only [nt,eq]
    rfl
  · simp [traffic,z,o]

def transfer (r : Fin 15) (c : Fin 4) (f : Pop → ℚ) (p : Pop) :=
  (∑ j, (traffic r c j : ℚ) * f (addClass p j)) / (2 ^ roundL r.val : ℚ)

theorem background_transfer (hr : r.val < 14) (l : Branch r) (c : Fin 4)
    (hc : c = 2 ∨ c = 3) : background l c = transfer r c := by
  funext f p
  let g := fun x : Branch r => nt r.val c l.val x.val
  change umean (Branch r) (fun x => f (addClass p (g x))) = _
  have sz : Fintype.card (Branch r) = 2 ^ roundL r.val := (Fintype.card_fin _).trans (if_pos hr)
  rw [umean,← Fintype.sum_fiberwise g,transfer,sz]
  push_cast
  congr 1
  apply sum_congr rfl
  intro j _
  have fixed (v : {x // g x = j}) : g v.val = j := v.property
  simp only [fixed,sum_const,card_univ,nsmul_eq_mul,Fintype.card_subtype]
  rw [← traffic_counts hr c hc l j]
  rfl

/-- The grouped population contribution uses no low-only or outside draws. -/
def localStep (U : ℕ) (s : Bool) (r : Fin 15) (κ : State q) (F : ℚ → Pop → ℚ) :=
  umean (Sample q r) fun d =>
    (transfer r 3)^[population κ 3]
      ((transfer r 2)^[population κ 2] (F (portion U s r κ d)))
      (popAt (group κ) (branchStep d.1 κ d.2.1))

theorem localStep_eq (U : ℕ) (s : Bool) (hr : r.val < 14) (κ : State q)
    (F : ℚ → Pop → ℚ) :
    umean (Sample q r) (fun d => F (portion U s r κ d) (population (nextState r κ d))) =
      localStep U s r κ F := by
  unfold localStep
  rw [umean_prod,umean_prod]
  apply umean_congr
  intro l
  rw [umean_prod,umean_prod,commute]
  conv => rhs; rw [commute]
  apply umean_congr
  intro b
  have e := background_eq U s κ l b F
  rw [background_transfer hr l 2 (.inl rfl), background_transfer hr l 3 (.inr rfl)] at e
  simp only [nextState,if_pos hr]
  exact e

theorem suffix_step (U : ℕ) (s : Bool) (k : ℕ) (rule : Rule) {n : ℕ}
    (rs : Fin (n+1) → Fin 15) (hr : (rs 0).val < 14) (F : ℕ → ℚ) (κ : State q) :
    suffix U q s k rule rs F (population κ) =
    localStep U s (rs 0) κ (fun x p =>
      x ^ k * suffix U q s k rule (fun i => rs i.succ)
        (fun j => F (rule (rs 0) (population κ) x + j)) p) := by
  rw [suffix_eq,chain,← localStep_eq U s hr]
  simp only [suffix_eq,byPop]

theorem suffix_last (U : ℕ) (s : Bool) (k : ℕ) (rule : Rule)
    (F : ℕ → ℚ) (κ : State q) :
    suffix U q s k rule (fun _ : Fin 1 => 14) F (population κ) =
    umean (Sample q 14) fun d =>
      let x := portion U s 14 κ d
      x ^ k * F (rule 14 (population κ) x) := by
  rw [suffix_eq,chain]
  simp only [chain,byPop,add_zero]

/-! Fine score. Exclusion gets label 79 so every retained score ignores
the excluded draw, including in the zeroth moment. -/
def logScore (x : ℚ) : ℕ := Nat.log2 ⌊2 / x ^ 5⌋₊ / 2

theorem logScore_ratio (m n : ℕ) :
    logScore ((m : ℚ) / n) = Nat.log2 (2*n^5 / m^5) / 2 := by
  have e : (2 : ℚ) / ((m : ℚ) / n) ^ 5 = ↑(2*n^5 : ℕ) / ↑(m^5 : ℕ) := by
    push_cast
    rw [div_pow,div_div_eq_mul_div]
  rw [logScore,e,Nat.floor_div_eq_div]

def fine : Rule := fun r p x =>
  if x = 0 ∨ p 0 ≥ 8 ∨ p 0 + p 1 > (if r.val = 0 then 11 else 7) then 79
  else if r.val = 14 then logScore x else min 23 (logScore x)

theorem readFine {x k j row : ℕ} {rs : List ℕ}
    (h : Fold.verifyFine x k rs = true) (e : rs[j]? = some row) :
    j < 79 ∧ (row >>> (200*k)) % 2^200 = Fold.takeBin x j 384 := by
  change (rs.length == 79 && rs.zipIdx.all fun z =>
    Fold.takeBin z.1 k 200 == Fold.takeBin x z.2 384) = true at h
  simp only [Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h
  obtain ⟨len,eq⟩ := h
  have jlt := (List.getElem?_eq_some_iff.mp e).choose
  refine ⟨len ▸ jlt,?_⟩
  rw [Nat.mul_comm 200 k]
  exact eq (row,j) (List.mk_mem_zipIdx_iff_getElem?.mpr e)

theorem packed_bins (hu : Lane.Route U) (active : ℕ → Bool)
    (rs : List ℕ) (packed : ℕ → ℕ)
    (checks : ∀ k ≤ 2, Fold.verifyFine (packed k) k rs = true)
    (err : ∀ j < 79, ∀ k ≤ 2,
      let n := Fold.takeBin (packed k) j 384
      (n : ℚ) ≤ bucket U (q := q) (byPop fine) j k ∧
        bucket U (q := q) (byPop fine) j k ≤ ↑(n + Clip.err)) :
    Marginal.Bins (fun z : World U q => X z.1 z.2) (rs.filter active) (Marginal.uniform _) := by
  apply bins hu (byPop fine)
  intro j row e _ k hk
  obtain ⟨hj,eq⟩ := readFine (checks k hk) e
  dsimp only
  rw [eq]
  exact err j hj k hk


/-! Reuse the terminal guard calculation, including the sibling exception.
The exact expressions do not require a bound on the number of visitors. -/
open Pair54.Local11 in
theorem last_portion (U : ℕ) (s : Bool) (κ : State q) (d : Sample q 14) :
    portion U s 14 κ d = finalShare (layer κ 0) d.2.2 := by
  classical
  apply umean_congr
  intro a
  apply indEq
  simp only [accepts,tip,layer,mem_filter,mem_univ,true_and,supplies,entry14,digit,book,
    show (14 : Fin 15).val = 14 by rfl, Nat.lt_irrefl,if_false,false_implies,false_and,
    or_false,show ¬(14 : ℕ) = 0 by decide,show ¬(14 : ℕ) = 1 by decide,
    show ¬(14 : ℕ) < 2 by decide,roundL]

open Pair54.Local11 in
theorem last_law (U : ℕ) (s : Bool) (k : ℕ) (rule : Rule) (F : ℕ → ℚ) (κ : State q) :
    suffix U q s k rule (fun _ : Fin 1 => 14) F (population κ) =
    umean (Fin q → EndSlot) fun b =>
      let x := finalShare (layer κ 0) b
      x ^ k * F (rule 14 (population κ) x) := by
  rw [suffix_last,umean_prod]
  simp only [last_portion,umean_prod,umean_const]

open Pair54.Local11 in
theorem last_exact (U : ℕ) (s : Bool) (κ : State q) :
    let terminal := fun k => suffix U q s k (fun _ _ _ => 0) (fun _ : Fin 1 => 14)
      (fun _ => 1) (population κ)
    terminal 1 = End15.r1 (population κ 0) ∧ terminal 2 = End15.r2 (population κ 0) := by
  simp only [last_law,pow_one,pow_two,mul_one]
  exact ⟨(End15.first (layer κ 0)).symm,End15.second (layer κ 0)⟩

end
end Pair54.Row.Live

import ShrincsGolfCandidate.M167_2832.MergeProg
import ShrincsGolfCandidate.M167_2832.MergeStep
import ShrincsGolfCandidate.M167_2832.SplitLocalRun

/-!
# The program computes the exact merge table (`MergeRun.lean`)

`row_sound`: one accepted row of `chk` bounds `MergeLocal.merge15` for the middle rounds.
-/

namespace ShrincsGolfCandidate.M167_2832.MergeRun

open Finset FracCell MergeLocal
open SplitLocal
open FracTable (act)

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-! ### Lists -/

theorem allR_iff {n : ℕ} {f : ℕ → Bool} : allR n f = true ↔ ∀ i < n, f i = true := by
  unfold allR
  rw [fo_eq]
  have h : ∀ l : List ℕ, List.foldr (fun i r => cond (f i) r false) true l = true ↔ ∀ i ∈ l, f i = true := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.foldr_cons]
      cases h : f a
      · simp [h]
      · rw [cond_true, ih]; simp [h]
  exact (h _).trans (by simp)

theorem get_map_range {α : Type} (d : α) {n i : ℕ} (f : ℕ → α) (hi : i < n) : get d ((List.range n).map f) i = f i := by
  rw [get_eq]; simp [List.getD, hi]

theorem sum_map_sub {α : Type} (f g : α → ℤ) (l : List α) : (l.map fun a => f a - g a).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sum_flatMap {α β : Type} (l : List α) (g : α → List β) (φ : β → ℤ) :
    ((l.flatMap g).map φ).sum = (l.map fun a => ((g a).map φ).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

abbrev XT := (Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)

/-! ### Grid sums -/

/-- `true` iff the index is 0: below the maximum. -/
def fl (i : ℕ) : Bool := decide (i = 0)

noncomputable def wt (k0 k1 k2 k3 v o : ℕ) (e : List ℕ) : ℤ := ((get 0 e 0 : ℕ) - (get 0 e 1 : ℕ) : ℤ) * (mono k0 k1 k2 k3 v o e : ℕ)

/-- Sum over the points with flags `s`. -/
noncomputable def PU (s0 s1 s2 s3 : Bool) (k0 k1 k2 k3 v o : ℕ) : ℤ := ((ptL s0 s1 s2 s3).map (wt k0 k1 k2 k3 v o)).sum

theorem PU_LS (s0 s1 s2 s3 : Bool) (k0 k1 k2 k3 v o : ℕ) : PU s0 s1 s2 s3 k0 k1 k2 k3 v o =
    LS s0 7 fun a => LS s1 8 fun b => LS s2 8 fun c => LS s3 5 fun d => wt k0 k1 k2 k3 v o (ptf a b c d) := by
  unfold PU ptL LS
  simp only [sum_flatMap]
  refine congrArg List.sum (List.map_congr_left fun a _ => congrArg List.sum (List.map_congr_left fun b _ =>
    congrArg List.sum (List.map_congr_left fun c _ => congrArg List.sum (List.map_congr_left fun d _ => ?_))))
  by_cases h : ev a b c d = od a b c d
  · have h0 : wt k0 k1 k2 k3 v o (ptf a b c d) = 0 := by
      have : ((get 0 (ptf a b c d) 0 : ℕ) : ℤ) - (get 0 (ptf a b c d) 1 : ℕ) = 0 := sub_eq_zero.mpr (congrArg _ h)
      rw [wt, this, zero_mul]
    rw [h0, h, Nat.beq_refl]; rfl
  · rw [beqF h]; simp

theorem PU_congr {s0 s1 s2 s3 : Bool} {k0 k1 k2 k3 j0 j1 j2 j3 : ℕ} (h0 : s0 = false → k0 = j0) (h1 : s1 = false → k1 = j1)
    (h2 : s2 = false → k2 = j2) (h3 : s3 = false → k3 = j3) (v o : ℕ) :
    PU s0 s1 s2 s3 k0 k1 k2 k3 v o = PU s0 s1 s2 s3 j0 j1 j2 j3 v o := by
  rw [PU_LS, PU_LS]
  refine LS_congr fun a _ ha => LS_congr fun b _ hb => LS_congr fun c _ hc => LS_congr fun d _ hd => ?_
  have q : ∀ {s : Bool} {k j x n y : ℕ}, (s = false → k = j) → decide (x < n) = s → ∀ z,
      Nat.mul (Nat.sub z k) (cond (Nat.beq x n) y 0) = Nat.mul (Nat.sub z j) (cond (Nat.beq x n) y 0) := by
    intro s k j x n y h hs z
    cases s
    · rw [h rfl]
    · have : x ≠ n := by simp at hs; omega
      rw [beqF this]; rfl
  have hm : mono k0 k1 k2 k3 v o (ptf a b c d) = mono j0 j1 j2 j3 v o (ptf a b c d) := by
    unfold mono
    have e0 := q (y := g4 TTM 7 8 8 5) h0 ha 8
    have e1 := q (y := g4 TTM a 8 8 5) h1 hb 4
    have e2 := q (y := g4 TTM a b 8 5) h2 hc 2
    have e3 := q (y := g4 TTM a b c 5) h3 hd 1
    change Nat.mul _ (Nat.pow (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.sub 8 k0) (cond (Nat.beq a 7) (g4 TTM 7 8 8 5) 0))
      (Nat.mul (Nat.sub 4 k1) (cond (Nat.beq b 8) (g4 TTM a 8 8 5) 0)))
      (Nat.mul (Nat.sub 2 k2) (cond (Nat.beq c 8) (g4 TTM a b 8 5) 0)))
      (Nat.mul (Nat.sub 1 k3) (cond (Nat.beq d 5) (g4 TTM a b c 5) 0))) o) = _
    rw [e0, e1, e2, e3]; rfl
  rw [wt, wt, hm]

/-- Factor of one flag. -/
def ff (b s : Bool) : ℤ := if b && s then 0 else 1

/-- Scaled one-owner sum. -/
noncomputable def EI (x : XT) (v o : ℕ) : ℤ :=
  ∑ s0 : Bool, ∑ s1 : Bool, ∑ s2 : Bool, ∑ s3 : Bool, ff x.1.1 s0 * (ff x.2.1.1 s1 * (ff x.2.2.1.1 s2 * (ff x.2.2.2.1 s3 *
    PU s0 s1 s2 s3 x.1.2 x.2.1.2 x.2.2.1.2 x.2.2.2.2 v o)))

/-! ### Accepted one-owner tables -/

def UOK (U V : A4) (v o : ℕ) : Prop := ∀ i0 < 10, ∀ i1 < 6, ∀ i2 < 4, ∀ i3 < 3,
  (g4 U i0 i1 i2 i3 : ℤ) - g4 V i0 i1 i2 i3 = PU (fl i0) (fl i1) (fl i2) (fl i3) (i0 - 1) (i1 - 1) (i2 - 1) (i3 - 1) v o

/-- Literal points. -/
def LOK (LP : List (List (List ℕ))) : Prop := ((List.range 16).map fun i => ptL (decide (i / 8 % 2 = 0))
  (decide (i / 4 % 2 = 0)) (decide (i / 2 % 2 = 0)) (decide (i % 2 = 0))) = LP

theorem ng_eq (i : ℕ) : ng i = if i = 0 then 0 else 1 := by cases i <;> rfl

theorem chkU_ok {LP : List (List (List ℕ))} (hL : LOK LP) {U V : A4} {v o : ℕ} (h : chkU LP U V v o = true) : UOK U V v o := by
  intro i0 h0 i1 h1 i2 h2 i3 h3
  have h := Nat.eq_of_beq_eq_true (allR_iff.mp (allR_iff.mp (allR_iff.mp (allR_iff.mp h i0 h0) i1 h1) i2 h2) i3 h3)
  have hg : get [] LP (Nat.add (Nat.add (Nat.add (Nat.mul 8 (ng i0)) (Nat.mul 4 (ng i1))) (Nat.mul 2 (ng i2))) (ng i3)) =
      ptL (fl i0) (fl i1) (fl i2) (fl i3) := by
    have e : Nat.add (Nat.add (Nat.add (Nat.mul 8 (ng i0)) (Nat.mul 4 (ng i1))) (Nat.mul 2 (ng i2))) (ng i3) =
      8 * ng i0 + 4 * ng i1 + 2 * ng i2 + ng i3 := rfl
    have hn : ∀ i, ng i < 2 := fun i => by rw [ng_eq]; split_ifs <;> omega
    have hf : ∀ i, fl i = decide (ng i = 0) := fun i => by rw [ng_eq, fl]; split_ifs with h <;> simp [h]
    have a0 := hn i0; have a1 := hn i1; have a2 := hn i2; have a3 := hn i3
    rw [e, ← hL, get_map_range _ _ (by omega), hf, hf, hf, hf]
    congr 2 <;> apply propext <;> omega
  unfold Ue at h
  rw [ac_eq, ac_eq, hg] at h
  have h' := congrArg (Nat.cast (R := ℤ)) h
  rw [Nat.cast_add, Nat.cast_add] at h'
  have hs : PU (fl i0) (fl i1) (fl i2) (fl i3) (i0 - 1) (i1 - 1) (i2 - 1) (i3 - 1) v o =
      ((ptL (fl i0) (fl i1) (fl i2) (fl i3)).map fun e => ((get 0 e 0 * mono (i0 - 1) (i1 - 1) (i2 - 1) (i3 - 1) v o e : ℕ) : ℤ)).sum -
      ((ptL (fl i0) (fl i1) (fl i2) (fl i3)).map fun e => ((get 0 e 1 * mono (i0 - 1) (i1 - 1) (i2 - 1) (i3 - 1) v o e : ℕ) : ℤ)).sum := by
    rw [PU, ← sum_map_sub]
    refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
    rw [wt]; push_cast; ring
  rw [hs]
  have c : ∀ j, (((ptL (fl i0) (fl i1) (fl i2) (fl i3)).map fun e => Nat.mul (get 0 e j)
      (mono (Nat.pred i0) (Nat.pred i1) (Nat.pred i2) (Nat.pred i3) v o e)).sum : ℤ) =
      ((ptL (fl i0) (fl i1) (fl i2) (fl i3)).map fun e => ((get 0 e j * mono (i0 - 1) (i1 - 1) (i2 - 1) (i3 - 1) v o e : ℕ) : ℤ)).sum := by
    intro j
    rw [Nat.cast_list_sum, List.map_map]; rfl
  rw [c, c] at h'
  linarith

theorem sl_sum (e : Bool × ℕ) (F : ℕ → ℤ) : ((sl e).map F).sum = ∑ s : Bool, ff e.1 s * F (if s then 0 else e.2 + 1) := by
  obtain ⟨b, k⟩ := e
  cases b <;> simp [sl, ff]

/-- Sizes in range. -/
def XOK (x : XT) : Prop := x.1.2 ≤ 8 ∧ x.2.1.2 ≤ 4 ∧ x.2.2.1.2 ≤ 2 ∧ x.2.2.2.2 ≤ 1

theorem exU_eq (U : A4) (x : XT) : (exU U (enc x) : ℤ) = ((sl x.1).map fun i0 => ((sl x.2.1).map fun i1 =>
    ((sl x.2.2.1).map fun i2 => ((sl x.2.2.2).map fun i3 => (g4 U i0 i1 i2 i3 : ℤ)).sum).sum).sum).sum := by
  have g : ∀ (f : ℕ → ℕ) (l : List ℕ), ((ac f l 0 : ℕ) : ℤ) = (l.map fun i => (f i : ℤ)).sum := fun f l => by
    rw [ac_eq, zero_add, Nat.cast_list_sum, List.map_map]; rfl
  change ((ac _ (sl x.1) 0 : ℕ) : ℤ) = _
  rw [g]; refine congrArg List.sum (List.map_congr_left fun i0 _ => ?_)
  change ((ac _ (sl x.2.1) 0 : ℕ) : ℤ) = _
  rw [g]; refine congrArg List.sum (List.map_congr_left fun i1 _ => ?_)
  change ((ac _ (sl x.2.2.1) 0 : ℕ) : ℤ) = _
  rw [g]; refine congrArg List.sum (List.map_congr_left fun i2 _ => ?_)
  change ((ac _ (sl x.2.2.2) 0 : ℕ) : ℤ) = _
  rw [g]; rfl

theorem exU_EI {U V : A4} {v o : ℕ} (h : UOK U V v o) {x : XT} (hx : XOK x) :
    (exU U (enc x) : ℤ) - exU V (enc x) = EI x v o := by
  rw [exU_eq, exU_eq]
  simp only [sl_sum, ← sum_sub_distrib, ← mul_sub]
  unfold EI
  simp only [mul_sum]
  refine sum_congr rfl fun s0 _ => sum_congr rfl fun s1 _ => sum_congr rfl fun s2 _ => sum_congr rfl fun s3 _ => ?_
  obtain ⟨a0, a1, a2, a3⟩ := hx
  have lt : ∀ {s : Bool} {k n : ℕ}, k ≤ n → (if s = true then 0 else k + 1) < n + 2 := fun h => by split_ifs <;> omega
  rw [h _ (lt a0) _ (lt a1) _ (lt a2) _ (lt a3)]
  have f : ∀ (s : Bool) (k : ℕ), fl (if s = true then 0 else k + 1) = s := fun s k => by cases s <;> simp [fl]
  rw [f, f, f, f]
  congr 4
  exact PU_congr (fun h => by simp [h]) (fun h => by simp [h]) (fun h => by simp [h]) (fun h => by simp [h]) v o

/-! ### Columns -/

/-- `p - n` lists the values of `f`. -/
def OKL (f : XT → ℤ) : List XT → List ℕ → List ℕ → Prop
  | [], [], [] => True
  | x :: xs, p :: ps, n :: ns => (p : ℤ) - n = f x ∧ OKL f xs ps ns
  | _, _, _ => False

theorem okl_chk {U V : A4} {v o : ℕ} (h : UOK U V v o) : ∀ (xs : List XT), (∀ x ∈ xs, XOK x) → ∀ ps ns : List ℕ,
    ps.length = xs.length → ns.length = xs.length →
    fo (fun b r => cond b r false) true (z3 (fun x p n => Nat.beq (Nat.add (exU U x) n) (Nat.add (exU V x) p))
      (xs.map enc) ps ns) = true → OKL (fun x => EI x v o) xs ps ns
  | [], _, [], [], _, _, _ => trivial
  | x :: xs, hx, p :: ps, n :: ns, h1, h2, hc => by
    change cond (Nat.beq (Nat.add (exU U (enc x)) n) (Nat.add (exU V (enc x)) p)) (fo (fun b r => cond b r false) true
      (z3 _ (xs.map enc) ps ns)) false = true at hc
    cases hb : Nat.beq (Nat.add (exU U (enc x)) n) (Nat.add (exU V (enc x)) p) with
    | false => rw [hb] at hc; exact absurd hc (by simp)
    | true =>
      rw [hb] at hc
      have e : exU U (enc x) + n = exU V (enc x) + p := Nat.eq_of_beq_eq_true hb
      have e' := exU_EI h (hx x (List.mem_cons_self ..))
      exact ⟨by have : (exU U (enc x) : ℤ) + n = exU V (enc x) + p := by exact_mod_cast e
                linarith, okl_chk h xs (fun y hy => hx y (List.mem_cons_of_mem _ hy)) ps ns
        (Nat.succ_injective h1) (Nat.succ_injective h2) hc⟩

theorem okl_w {f : XT → ℤ} : ∀ {xs : List XT} {ps ns : List ℕ}, OKL f xs ps ns → OKL (fun x => cf x * f x) xs
    (z3 (fun x p n => Nat.add (Nat.mul (get 0 (get [] x 4) 0) p) (Nat.mul (get 0 (get [] x 4) 1) n)) (xs.map enc) ps ns)
    (z3 (fun x p n => Nat.add (Nat.mul (get 0 (get [] x 4) 0) p) (Nat.mul (get 0 (get [] x 4) 1) n)) (xs.map enc) ns ps)
  | [], [], [], _ => trivial
  | x :: xs, p :: ps, n :: ns, h => by
    refine ⟨?_, okl_w h.2⟩
    have e : cf x = ((cf x).toNat : ℤ) - ((-cf x).toNat : ℤ) := (Int.toNat_sub_toNat_neg _).symm
    change (((cf x).toNat * p + (-cf x).toNat * n : ℕ) : ℤ) - (((cf x).toNat * n + (-cf x).toNat * p : ℕ) : ℤ) = cf x * f x
    rw [← h.1]
    conv_rhs => rw [e]
    push_cast; ring

theorem dt_cons (a b : ℕ) (l m : List ℕ) (s : ℕ) : dt (a :: l) (b :: m) s = dt l m (s + a * b) := fN_eq _ _

theorem dt_add : ∀ (l m : List ℕ) (s : ℕ), dt l m s = s + dt l m 0
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: l, b :: m, s => by rw [dt_cons, dt_cons, dt_add l m (s + a * b), dt_add l m (0 + a * b)]; ring

theorem dt_okl {f g : XT → ℤ} : ∀ {xs : List XT} {a b c d : List ℕ}, OKL f xs a b → OKL g xs c d →
    ((dt a c 0 + dt b d 0 : ℕ) : ℤ) - ((dt a d 0 + dt b c 0 : ℕ) : ℤ) = (xs.map fun x => f x * g x).sum
  | [], [], [], [], [], _, _ => rfl
  | x :: xs, a :: as, b :: bs, c :: cs, d :: ds, h1, h2 => by
    have ih := dt_okl h1.2 h2.2
    rw [dt_cons, dt_cons, dt_cons, dt_cons, dt_add as cs, dt_add bs ds, dt_add as ds, dt_add bs cs, List.map_cons, List.sum_cons,
      ← ih, ← h1.1, ← h2.1]
    push_cast; ring

/-- Terms with `B` leaves that may be hit. -/
def XB (B : ℕ) : List XT := XS.filter fun x => lf x == B

theorem get_XG {B : ℕ} (h : B < 16) : get [] XG B = (XB B).map enc := by
  rw [XG, get_map_range _ _ h]; rfl

theorem mem_axl {s : ℕ} {e : Bool × ℕ} (h : e ∈ axl s) : e.2 ≤ s := by
  simp only [axl, List.mem_append, List.mem_map, List.mem_range] at h
  rcases h with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> simp <;> omega

theorem XS_ok : ∀ x ∈ XS, XOK x := by
  intro x hx
  simp only [XS, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩ := hx
  exact ⟨mem_axl ha, mem_axl hb, mem_axl hc, mem_axl hd⟩

/-- Accepted column. -/
def EOK (P N : List (List ℕ)) (v o : ℕ) : Prop := ∀ B < 16, OKL (fun x => EI x v o) (XB B) (get [] P B) (get [] N B)

theorem chkE_ok {U V : A4} {P N : List (List ℕ)} {v o : ℕ} (h : UOK U V v o) (hc : chkE U V P N = true) : EOK P N v o := by
  intro B hB
  unfold chkE at hc
  rw [f4_eq] at hc
  have hc := allR_iff.mp hc B hB
  rw [get_XG hB] at hc
  cases h1 : Nat.beq (get [] P B).length ((XB B).map enc).length with
  | false => rw [h1] at hc; exact absurd hc (by simp)
  | true =>
    cases h2 : Nat.beq (get [] N B).length ((XB B).map enc).length with
    | false => rw [h1, h2] at hc; exact absurd hc (by simp)
    | true =>
      rw [h1, h2] at hc
      have e1 := Nat.eq_of_beq_eq_true h1
      have e2 := Nat.eq_of_beq_eq_true h2
      rw [List.length_map] at e1 e2
      exact okl_chk h _ (fun x hx => XS_ok x (List.mem_of_mem_filter hx)) _ _ e1 e2 hc

/-! ### One entry -/

/-- Scaled entry. -/
noncomputable def JI (v1 o1 v2 o2 u : ℕ) : ℤ :=
  (XS.map fun x => cf x * EI x v1 o1 * EI x v2 o2 * (lf x : ℤ) ^ u).sum

theorem lf_lt (x : XT) : lf x < 16 := by unfold lf; omega

theorem sum_groups (f : XT → ℤ) (u : ℕ) (l : List XT) :
    ∑ B ∈ range 16, ((l.filter fun x => lf x == B).map f).sum * (B : ℤ) ^ u = (l.map fun x => f x * (lf x : ℤ) ^ u).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ← ih, ← sum_erase_add _ _ (mem_range.mpr (lf_lt x)),
      ← sum_erase_add (range 16) _ (mem_range.mpr (lf_lt x))]
    have h1 : ∀ B ∈ (range 16).erase (lf x), ((List.filter (fun x => lf x == B) (x :: l)).map f).sum * (B : ℤ) ^ u =
        ((l.filter fun x => lf x == B).map f).sum * (B : ℤ) ^ u := fun B hB => by
      rw [List.filter_cons_of_neg (by simpa using (ne_of_mem_erase hB).symm)]
    rw [sum_congr rfl h1, List.filter_cons_of_pos (by simp), List.map_cons, List.sum_cons]
    ring

theorem pev_eq (L : List ℕ) (u : ℕ) : (pev L u : ℤ) = ∑ B ∈ range 16, ((get 0 L B : ℕ) : ℤ) * (B : ℤ) ^ u := by
  unfold pev
  rw [ac_eq, zero_add, Nat.cast_list_sum, List.map_map, ← sumR]
  refine congrArg List.sum (List.map_congr_left fun B _ => ?_)
  change ((get 0 L B * B ^ u : ℕ) : ℤ) = _
  push_cast; rfl

theorem get_grp (A B C D : List (List ℕ)) {i : ℕ} (hi : i < 16) :
    get 0 (grp A B C D) i = dt (get [] A i) (get [] B i) 0 + dt (get [] C i) (get [] D i) 0 := by
  rw [grp, get_tab _ _ hi, dt_add, add_comm]

/-- **One accepted entry.** -/
theorem entry_ok {P1 N1 P2 N2 : List (List ℕ)} {v1 o1 v2 o2 : ℕ} (h1 : EOK P1 N1 v1 o1) (h2 : EOK P2 N2 v2 o2) (u : ℕ) :
    (pev (grp (wcol XG P1 N1) P2 (wcol XG N1 P1) N2) u : ℤ) - pev (grp (wcol XG P1 N1) N2 (wcol XG N1 P1) P2) u =
      JI v1 o1 v2 o2 u := by
  rw [pev_eq, pev_eq, ← sum_sub_distrib, JI, ← sum_groups (fun x => cf x * EI x v1 o1 * EI x v2 o2)]
  refine sum_congr rfl fun B hB => ?_
  rw [mem_range] at hB
  rw [← sub_mul, get_grp _ _ _ _ hB, get_grp _ _ _ _ hB]
  congr 1
  have e : ∀ P N, get [] (wcol XG P N) B = z3 (fun x p n => Nat.add (Nat.mul (get 0 (get [] x 4) 0) p)
      (Nat.mul (get 0 (get [] x 4) 1) n)) ((XB B).map enc) (get [] P B) (get [] N B) := fun P N => by
    rw [wcol, get_tab _ _ hB, get_XG hB]
  rw [e, e]
  exact dt_okl (okl_w (h1 B hB)) (h2 B hB)

/-! ### The middle-round code -/

theorem hT (a b c d : ℕ) : g4 TTM a b c d = if a ≤ 7 ∧ b ≤ 8 ∧ c ≤ 8 ∧ d ≤ 5 then Tn wM a b c d else 0 :=
  lit_eq (Tn wM) stpM shpM TnM a b c d

/-- Digit caps. -/
abbrev cM : Fin 4 → ℕ := ![6, 7, 7, 4]

theorem hcapM (x : OccFirewall.BgsRankM) (d : Fin 4) : wM x d ≤ cM d := by
  have := (OccDPBridge.rkWordM x).2.1 d; fin_cases d <;> exact this

theorem cardM : (Fintype.card OccFirewall.BgsRankM : ℚ) = 2048 := by
  have h : Fintype.card OccFirewall.BgsRankM = 2048 := by rw [Fintype.card_fin]
  rw [h]; norm_num only

noncomputable def GZ : Tab := fun a b c d => ((g4 TTM a b c d : ℕ) : ℤ)

theorem nu_GZ (a b c d : ℕ) : nu GZ a b c d = ((ev a b c d : ℕ) : ℤ) - (od a b c d : ℕ) := by
  unfold nu cP cN ev od GZ; push_cast; rfl

/-- Weights of the grid points. -/
noncomputable def nuM (t : G cM) : ℚ := (nu GZ (t 0).val (t 1).val (t 2).val (t 3).val : ℚ) / 2048

theorem tlt (t : G cM) : (t 0).val ≤ 7 ∧ (t 1).val ≤ 8 ∧ (t 2).val ≤ 8 ∧ (t 3).val ≤ 5 :=
  ⟨Nat.lt_succ_iff.mp (t 0).isLt, Nat.lt_succ_iff.mp (t 1).isLt, Nat.lt_succ_iff.mp (t 2).isLt, Nat.lt_succ_iff.mp (t 3).isLt⟩

theorem mass_g4 (t : G cM) : mass wM t = ((g4 TTM (t 0).val (t 1).val (t 2).val (t 3).val : ℕ) : ℚ) / 2048 := by
  rw [mass_Tn, cardM, hT, if_pos (tlt t)]

theorem sumM (F : ℕ → ℕ → ℕ → ℕ → ℚ) : ∑ t : G cM, F (t 0).val (t 1).val (t 2).val (t 3).val =
    ∑ a ∈ range 8, ∑ b ∈ range 9, ∑ c ∈ range 9, ∑ d ∈ range 6, F a b c d := sumG (c := cM) F

theorem hnuM (s : G cM) : mass wM s = ∑ t, if s ≤ t then nuM t else 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := tlt s
  have h := mob GZ (n0 := 7) (n1 := 8) (n2 := 8) (n3 := 5)
    (fun a b c d h => by unfold GZ; rw [hT, if_neg (by omega)]; rfl) h0 h1 h2 h3
  have h' := congrArg (Int.cast (R := ℚ)) h
  push_cast at h'
  have e : (GZ (s 0).val (s 1).val (s 2).val (s 3).val : ℚ) = ((g4 TTM (s 0).val (s 1).val (s 2).val (s 3).val : ℕ) : ℚ) := by
    unfold GZ; push_cast; rfl
  rw [mass_g4, ← e, ← h', ← sumM fun a b x d =>
    if (s 0).val ≤ a ∧ (s 1).val ≤ b ∧ (s 2).val ≤ x ∧ (s 3).val ≤ d then (nu GZ a b x d : ℚ) else 0, sum_div]
  refine sum_congr rfl fun t _ => ?_
  have hi : ((s 0).val ≤ (t 0).val ∧ (s 1).val ≤ (t 1).val ∧ (s 2).val ≤ (t 2).val ∧ (s 3).val ≤ (t 3).val) ↔ s ≤ t :=
    ⟨fun h d => by
      fin_cases d
      exacts [h.1, h.2.1, h.2.2.1, h.2.2.2], fun h => ⟨h 0, h 1, h 2, h 3⟩⟩
  rw [if_congr hi rfl rfl, nuM]
  split_ifs <;> simp

/-! ### One-owner sums over the grid -/

theorem ax_grid (n : ℕ) (F : Bool → ℕ → ℤ) : ∑ a ∈ range (n + 1), F (decide (a < n)) a = ∑ s, LS s n (F s) := by
  rw [LS_split, Fintype.sum_bool]
  congr 1 <;> exact LS_congr fun a _ h => by rw [h]

theorem LS_sum (s : Bool) (n : ℕ) (F : Bool → ℕ → ℤ) : LS s n (fun a => ∑ i, F i a) = ∑ i, LS s n (F i) := by
  simp only [Fintype.sum_bool]; exact LS_add ..

theorem LS_mul' (s : Bool) (n : ℕ) (f : ℕ → ℤ) (x : ℤ) : LS s n (fun a => x * f a) = x * LS s n f := by
  simp only [mul_comm x]; exact LS_mul ..

theorem grid4 (H : Bool → Bool → Bool → Bool → ℕ → ℕ → ℕ → ℕ → ℤ) :
    ∑ a ∈ range 8, ∑ b ∈ range 9, ∑ c ∈ range 9, ∑ d ∈ range 6,
      H (decide (a < 7)) (decide (b < 8)) (decide (c < 8)) (decide (d < 5)) a b c d =
    ∑ s0, LS s0 7 fun a => ∑ s1, LS s1 8 fun b => ∑ s2, LS s2 8 fun c => ∑ s3, LS s3 5 fun d => H s0 s1 s2 s3 a b c d := by
  have e3 : ∀ s0 s1 s2 a b c, ∑ d ∈ range 6, H s0 s1 s2 (decide (d < 5)) a b c d =
      ∑ s3, LS s3 5 fun d => H s0 s1 s2 s3 a b c d := fun s0 s1 s2 a b c => ax_grid 5 fun s d => H s0 s1 s2 s a b c d
  have e2 : ∀ s0 s1 a b, ∑ c ∈ range 9, (∑ s3, LS s3 5 fun d => H s0 s1 (decide (c < 8)) s3 a b c d) =
      ∑ s2, LS s2 8 fun c => ∑ s3, LS s3 5 fun d => H s0 s1 s2 s3 a b c d :=
    fun s0 s1 a b => ax_grid 8 fun s c => ∑ s3, LS s3 5 fun d => H s0 s1 s s3 a b c d
  have e1 : ∀ s0 a, ∑ b ∈ range 9, (∑ s2, LS s2 8 fun c => ∑ s3, LS s3 5 fun d => H s0 (decide (b < 8)) s2 s3 a b c d) =
      ∑ s1, LS s1 8 fun b => ∑ s2, LS s2 8 fun c => ∑ s3, LS s3 5 fun d => H s0 s1 s2 s3 a b c d :=
    fun s0 a => ax_grid 8 fun s b => ∑ s2, LS s2 8 fun c => ∑ s3, LS s3 5 fun d => H s0 s s2 s3 a b c d
  simp only [e3, e2, e1]
  exact ax_grid 7 fun s a => ∑ s1, LS s1 8 fun b => ∑ s2, LS s2 8 fun c => ∑ s3, LS s3 5 fun d => H s s1 s2 s3 a b c d

/-- One term of the grid sum. -/
noncomputable def gt (x : XT) (v o a b c d : ℕ) : ℤ :=
  ff x.1.1 (decide (a < 7)) * (ff x.2.1.1 (decide (b < 8)) * (ff x.2.2.1.1 (decide (c < 8)) * (ff x.2.2.2.1 (decide (d < 5)) *
    wt x.1.2 x.2.1.2 x.2.2.1.2 x.2.2.2.2 v o (ptf a b c d))))

theorem EI_grid (x : XT) (v o : ℕ) : EI x v o =
    ∑ a ∈ range 8, ∑ b ∈ range 9, ∑ c ∈ range 9, ∑ d ∈ range 6, gt x v o a b c d := by
  refine Eq.trans ?_ (grid4 fun s0 s1 s2 s3 a b c d => ff x.1.1 s0 * (ff x.2.1.1 s1 * (ff x.2.2.1.1 s2 * (ff x.2.2.2.1 s3 *
    wt x.1.2 x.2.1.2 x.2.2.1.2 x.2.2.2.2 v o (ptf a b c d))))).symm
  simp only [LS_sum, LS_mul', ← PU_LS]
  rfl

/-- Term as a function on depths. -/
def toF (x : XT) : Fin 4 → Bool × ℕ := ![x.1, x.2.1, x.2.2.1, x.2.2.2]

theorem pd_q (t : G cM) (j : Fin 4) :
    pd wM j t = ((get 0 (ptf (t 0).val (t 1).val (t 2).val (t 3).val) (3 + j.val) : ℕ) : ℚ) / 2048 := by
  obtain ⟨h0, h1, h2, h3⟩ := tlt t
  have q : ∀ {x n y z : ℕ}, x ≤ n + 1 → (if x ≤ n then (0 : ℚ) else (y : ℚ) / 2048) =
      ((cond (Nat.beq x (n + 1)) y 0 : ℕ) : ℚ) / 2048 := by
    intro x n y _ h
    by_cases hx : x = n + 1
    · subst hx; rw [if_neg (by omega), Nat.beq_refl]; rfl
    · rw [if_pos (by omega), beqF hx]; simp
  unfold pd
  rw [mass_g4]
  fin_cases j
  · exact q (z := 0) h0
  · exact q (z := 0) h1
  · exact q (z := 0) h2
  · exact q (z := 0) h3

theorem fr_ff (b : Bool) (d : Fin 4) (t : G cM) :
    (if b = true then fr d t else 1) = ((ff b (decide ((t d).val < cM d + 1)) : ℤ) : ℚ) := by
  have h : d ∈ act t ↔ (t d).val < cM d + 1 := by simp [act, Nat.lt_succ_iff]
  unfold fr ff
  by_cases h' : (t d).val < cM d + 1 <;> cases b <;> simp [h, h']

theorem Eh_EI {x : XT} (hx : XOK x) (v o : ℕ) :
    Eh wM nuM (toF x) v o = (EI x v o : ℚ) / (2048 ^ (v + o + 1) * 15 ^ o) := by
  rw [EI_grid]
  push_cast
  rw [← sumM fun a b c d => (gt x v o a b c d : ℚ), sum_div, Eh]
  refine sum_congr rfl fun t _ => ?_
  obtain ⟨a0, a1, a2, a3⟩ := hx
  have hp : ∏ d, (if (toF x d).1 = true then fr d t else 1) = ((ff x.1.1 (decide ((t 0).val < 7)) *
      (ff x.2.1.1 (decide ((t 1).val < 8)) * (ff x.2.2.1.1 (decide ((t 2).val < 8)) *
        ff x.2.2.2.1 (decide ((t 3).val < 5)))) : ℤ) : ℚ) := by
    simp only [fr_ff, Fin.prod_univ_four]
    push_cast
    simp only [toF, mul_assoc]; rfl
  have hA : ∑ j : Fin 4, ((2 : ℚ) ^ (3 - j.val) - (toF x j).2) * pd wM j t =
      ((((8 - x.1.2) * get 0 (ptf (t 0).val (t 1).val (t 2).val (t 3).val) 3 +
        (4 - x.2.1.2) * get 0 (ptf (t 0).val (t 1).val (t 2).val (t 3).val) 4 +
        (2 - x.2.2.1.2) * get 0 (ptf (t 0).val (t 1).val (t 2).val (t 3).val) 5 +
        (1 - x.2.2.2.2) * get 0 (ptf (t 0).val (t 1).val (t 2).val (t 3).val) 6 : ℕ)) : ℚ) / 2048 := by
    have p0 : pd wM 0 t = ((get 0 (ptf (t 0).val (t 1).val (t 2).val (t 3).val) 3 : ℕ) : ℚ) / 2048 := pd_q t 0
    have p1 : pd wM 1 t = ((get 0 (ptf (t 0).val (t 1).val (t 2).val (t 3).val) 4 : ℕ) : ℚ) / 2048 := pd_q t 1
    have p2 : pd wM 2 t = ((get 0 (ptf (t 0).val (t 1).val (t 2).val (t 3).val) 5 : ℕ) : ℚ) / 2048 := pd_q t 2
    have p3 : pd wM 3 t = ((get 0 (ptf (t 0).val (t 1).val (t 2).val (t 3).val) 6 : ℕ) : ℚ) / 2048 := pd_q t 3
    rw [Fin.sum_univ_four, p0, p1, p2, p3]
    push_cast [Nat.cast_sub a0, Nat.cast_sub a1, Nat.cast_sub a2, Nat.cast_sub a3]
    change ((2 : ℚ) ^ 3 - x.1.2) * _ + (2 ^ 2 - x.2.1.2) * _ + (2 ^ 1 - x.2.2.1.2) * _ + (2 ^ 0 - x.2.2.2.2) * _ = _
    ring
  have hg : (gt x v o (t 0).val (t 1).val (t 2).val (t 3).val : ℚ) =
      ((ff x.1.1 (decide ((t 0).val < 7)) * (ff x.2.1.1 (decide ((t 1).val < 8)) * (ff x.2.2.1.1 (decide ((t 2).val < 8)) *
        ff x.2.2.2.1 (decide ((t 3).val < 5)))) : ℤ) : ℚ) * ((nu GZ (t 0).val (t 1).val (t 2).val (t 3).val : ℚ) *
      (((g4 TTM (t 0).val (t 1).val (t 2).val (t 3).val : ℕ) : ℚ) ^ v *
        ((((8 - x.1.2) * get 0 (ptf (t 0).val (t 1).val (t 2).val (t 3).val) 3 +
        (4 - x.2.1.2) * get 0 (ptf (t 0).val (t 1).val (t 2).val (t 3).val) 4 +
        (2 - x.2.2.1.2) * get 0 (ptf (t 0).val (t 1).val (t 2).val (t 3).val) 5 +
        (1 - x.2.2.2.2) * get 0 (ptf (t 0).val (t 1).val (t 2).val (t 3).val) 6 : ℕ)) : ℚ) ^ o)) := by
    have h : gt x v o (t 0).val (t 1).val (t 2).val (t 3).val = (ff x.1.1 (decide ((t 0).val < 7)) *
        (ff x.2.1.1 (decide ((t 1).val < 8)) * (ff x.2.2.1.1 (decide ((t 2).val < 8)) * ff x.2.2.2.1 (decide ((t 3).val < 5))))) *
        (nu GZ (t 0).val (t 1).val (t 2).val (t 3).val *
          ((g4 TTM (t 0).val (t 1).val (t 2).val (t 3).val ^ v * ((8 - x.1.2) * get 0 (ptf (t 0).val (t 1).val (t 2).val (t 3).val) 3 +
            (4 - x.2.1.2) * get 0 (ptf (t 0).val (t 1).val (t 2).val (t 3).val) 4 +
            (2 - x.2.2.1.2) * get 0 (ptf (t 0).val (t 1).val (t 2).val (t 3).val) 5 +
            (1 - x.2.2.2.2) * get 0 (ptf (t 0).val (t 1).val (t 2).val (t 3).val) 6) ^ o : ℕ) : ℤ)) := by
      rw [nu_GZ]
      simp only [mul_assoc]
      rfl
    rw [h]
    push_cast
    rfl
  rw [hp, hA, hg, nuM, mass_g4, div_pow, div_pow, div_pow, pow_add, pow_add]
  field_simp

/-! ### The exact table -/

theorem pi4 {β : Type} [DecidableEq β] (A : Fin 4 → Finset β) (F : (Fin 4 → β) → ℚ) : ∑ x ∈ Fintype.piFinset A, F x =
    ∑ a ∈ A 0, ∑ b ∈ A 1, ∑ c ∈ A 2, ∑ d ∈ A 3, F ![a, b, c, d] := by
  simp only [← sum_product']
  refine sum_nbij' (fun x => (x 0, x 1, x 2, x 3)) (fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2]) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have h := Fintype.mem_piFinset.mp hx
    simp only [mem_product]
    exact ⟨h 0, h 1, h 2, h 3⟩
  · intro p hp
    simp only [mem_product] at hp
    refine Fintype.mem_piFinset.mpr fun d => ?_
    fin_cases d
    exacts [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
  · intro x _; funext d; fin_cases d <;> rfl
  · intro p _; rfl
  · intro x _; congr 1; funext d; fin_cases d <;> rfl

theorem axl_sum (s : ℕ) (f : Bool × ℕ → ℚ) (h0 : f (false, 0) = 0) :
    ∑ e ∈ (univ : Finset Bool) ×ˢ range (s + 1), f e = ((axl s).map f).sum := by
  rw [sum_product, Fintype.sum_bool, axl, List.map_append, List.sum_append, List.map_map, List.map_map]
  congr 1
  rw [sum_range_succ', h0, add_zero, ← sumR]; rfl

theorem sum_flatMapQ {α β : Type} (l : List α) (g : α → List β) (φ : β → ℚ) :
    ((l.flatMap g).map φ).sum = (l.map fun a => ((g a).map φ).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem sgn_gb (b : Bool) (k : ℕ) : sgn b k = gb b k := rfl

theorem sum_map_div {α : Type} (f : α → ℚ) (l : List α) (y : ℚ) : (l.map fun a => f a / y).sum = (l.map f).sum / y := by
  simp only [div_eq_mul_inv]; exact List.sum_map_mul_right ..

/-- **The scaled entry is the exact merge table.** -/
theorem merge_JI (v1 o1 v2 o2 u : ℕ) : merge15 wM nuM v1 o1 v2 o2 u =
    (JI v1 o1 v2 o2 u : ℚ) / (2048 ^ (v1 + o1 + (v2 + o2) + 2) * 15 ^ (o1 + o2 + u)) := by
  set Φ : XT → ℚ := fun x => (cf x : ℚ) * (Eh wM nuM (toF x) v1 o1 * Eh wM nuM (toF x) v2 o2 *
    ((∑ j : Fin 4, ((2 : ℚ) ^ (3 - j.val) - (toF x j).2)) / 15) ^ u) with hΦ
  have h1 : merge15 wM nuM v1 o1 v2 o2 u = (XS.map Φ).sum := by
    have z : ∀ {k0 k1 k2 k3 : Bool × ℕ}, gb k0.1 k0.2 = 0 ∨ gb k1.1 k1.2 = 0 ∨ gb k2.1 k2.2 = 0 ∨ gb k3.1 k3.2 = 0 →
        Φ (k0, k1, k2, k3) = 0 := by
      intro k0 k1 k2 k3 h
      have : cf (k0, k1, k2, k3) = 0 := by
        simp only [cf, sgn_gb]
        rcases h with h | h | h | h <;> rw [h] <;> ring
      rw [hΦ]; simp only [this, Int.cast_zero, zero_mul]
    have g0 : gb false 0 = 0 := rfl
    unfold merge15
    rw [pi4, XS, sum_flatMapQ]
    simp only [sum_flatMapQ, List.map_map]
    have e : ∀ a b c d : Bool × ℕ, (∏ i : Fin 4, (((2 ^ (3 - i.val)).choose ((![a, b, c, d] : Fin 4 → Bool × ℕ) i).2 : ℕ) : ℚ) *
        (gb ((![a, b, c, d] : Fin 4 → Bool × ℕ) i).1 ((![a, b, c, d] : Fin 4 → Bool × ℕ) i).2 : ℚ)) *
        (Eh wM nuM ![a, b, c, d] v1 o1 * Eh wM nuM ![a, b, c, d] v2 o2 *
          ((∑ j : Fin 4, ((2 : ℚ) ^ (3 - j.val) - ((![a, b, c, d] : Fin 4 → Bool × ℕ) j).2)) / 15) ^ u) = Φ (a, b, c, d) := by
      intro a b c d
      have hc : (cf (a, b, c, d) : ℚ) = ∏ i : Fin 4, (((2 ^ (3 - i.val)).choose ((![a, b, c, d] : Fin 4 → Bool × ℕ) i).2 : ℕ) : ℚ) *
          (gb ((![a, b, c, d] : Fin 4 → Bool × ℕ) i).1 ((![a, b, c, d] : Fin 4 → Bool × ℕ) i).2 : ℚ) := by
        rw [Fin.prod_univ_four, cf]
        simp only [sgn_gb]
        push_cast
        simp only [mul_assoc]
        rfl
      rw [hΦ, ← hc]; rfl
    simp only [e]
    refine (axl_sum 8 (fun a => ∑ b ∈ univ ×ˢ range (4 + 1), ∑ c ∈ univ ×ˢ range (2 + 1), ∑ d ∈ univ ×ˢ range (1 + 1),
      Φ (a, b, c, d)) (sum_eq_zero fun b _ => sum_eq_zero fun c _ => sum_eq_zero fun d _ => z (Or.inl g0))).trans ?_
    refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
    refine (axl_sum 4 (fun b => ∑ c ∈ univ ×ˢ range (2 + 1), ∑ d ∈ univ ×ˢ range (1 + 1), Φ (a, b, c, d))
      (sum_eq_zero fun c _ => sum_eq_zero fun d _ => z (Or.inr (Or.inl g0)))).trans ?_
    refine congrArg List.sum (List.map_congr_left fun b _ => ?_)
    refine (axl_sum 2 (fun c => ∑ d ∈ univ ×ˢ range (1 + 1), Φ (a, b, c, d))
      (sum_eq_zero fun d _ => z (Or.inr (Or.inr (Or.inl g0))))).trans ?_
    refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
    exact axl_sum 1 (fun d => Φ (a, b, c, d)) (z (Or.inr (Or.inr (Or.inr g0))))
  rw [h1, JI, Int.cast_list_sum, List.map_map, ← sum_map_div]
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  have hx := XS_ok x hx
  have hl : (∑ j : Fin 4, ((2 : ℚ) ^ (3 - j.val) - (toF x j).2)) = (lf x : ℚ) := by
    obtain ⟨a0, a1, a2, a3⟩ := hx
    rw [Fin.sum_univ_four, lf, Nat.cast_sub (by omega)]
    change ((2 : ℚ) ^ 3 - x.1.2) + (2 ^ 2 - x.2.1.2) + (2 ^ 1 - x.2.2.1.2) + (2 ^ 0 - x.2.2.2.2) = _
    push_cast; ring
  rw [hΦ]
  simp only [Function.comp]
  rw [Eh_EI hx, Eh_EI hx, hl, div_pow]
  push_cast
  rw [show v1 + o1 + (v2 + o2) + 2 = (v1 + o1 + 1) + (v2 + o2 + 1) by ring, pow_add 2048, pow_add 15, pow_add 15]
  field_simp
  ring

/-- **Accepted entries bound the exact merge table.** -/
theorem chk_sound {Q : ℕ} {cells : List (ℕ × ℕ)} {ET : List (List (List (List ℕ)))} {i : ℕ} {lit : List (List ℕ)} {l : List ℕ}
    (hE : ∀ j ∈ i :: l, EOK (get [] (get [] ET j) 0) (get [] (get [] ET j) 1) (get (0, 0) cells j).1 (get (0, 0) cells j).2)
    (h : chk Q cells ET i lit l = true) {j : ℕ} (hj : j ∈ l) {v1 o1 v2 o2 u : ℕ} (h1 : get (0, 0) cells i = (v1, o1))
    (h2 : get (0, 0) cells j = (v2, o2)) (hu : v1 + o1 + (v2 + o2) + u ≤ Q) :
    merge15 wM nuM v1 o1 v2 o2 u ≤ (get 0 (get [] lit (j - i)) u : ℕ) / 2 ^ 96 := by
  have e1 := hE i (List.mem_cons_self ..)
  have e2 := hE j (List.mem_cons_of_mem _ hj)
  rw [h1] at e1; rw [h2] at e2
  unfold chk at h
  rw [f4_eq, f2_eq, f2_eq, fo_eq] at h
  have hall : ∀ (f : ℕ → Bool) (l : List ℕ), List.foldr (fun i r => cond (f i) r false) true l = true → ∀ i ∈ l, f i = true := by
    intro f l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.foldr_cons]
      cases h : f a
      · simp
      · rw [cond_true]; intro h'; simpa [h] using ih h'
  simp only [f1_eq] at h
  have h := hall _ l h j hj
  rw [h1, h2] at h
  have h := Nat.le_of_ble_eq_true (allR_iff.mp h u (by
    change u < Q + 1 - (v1 + o1 + (v2 + o2)); omega))
  change 2 ^ 96 * pev _ u ≤ get 0 (get [] lit (j - i)) u * (2 ^ (11 * (v1 + o1 + (v2 + o2) + 2)) * 15 ^ (o1 + o2 + u)) +
    2 ^ 96 * pev _ u at h
  have hJ := entry_ok e1 e2 u
  have h' : (2 : ℤ) ^ 96 * JI v1 o1 v2 o2 u ≤
      (get 0 (get [] lit (j - i)) u : ℕ) * (2048 ^ (v1 + o1 + (v2 + o2) + 2) * 15 ^ (o1 + o2 + u)) := by
    have hp : 2 ^ (11 * (v1 + o1 + (v2 + o2) + 2)) = 2048 ^ (v1 + o1 + (v2 + o2) + 2) := by rw [pow_mul]; norm_num
    rw [hp] at h
    have h3 := (Nat.cast_le (α := ℤ)).mpr h
    rw [← hJ]
    push_cast at h3 ⊢
    linarith
  rw [merge_JI, div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 := (Int.cast_le (R := ℚ)).mpr h'
  push_cast at h4
  linarith

end ShrincsGolfCandidate.M167_2832.MergeRun

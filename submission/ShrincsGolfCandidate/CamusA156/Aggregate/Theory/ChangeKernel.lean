import ShrincsGolfCandidate.CamusA156.Base.Bounds

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace ShrincsGolfCandidate.M_7bbd2524688565f9
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 2048

namespace AggregateChange
open A156.C4

theorem add_le {a b c d : Rat} (l : a ≤ b) (r : c ≤ d) : a + c ≤ b + d := by grind

theorem pow_growth {r : Rat} (hr : 1 ≤ r) {q n : Nat} (h : q ≤ n) : r^q ≤ r^n := by
  have hn : 0 ≤ r := by grind
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero h] <;> exact Rat.le_refl
  | succ n ih =>
    by_cases he : q = n+1
    · rw [he] <;> exact Rat.le_refl
    have b := Rat.mul_le_mul_of_nonneg_left hr (rat_pow_nonneg hn n)
    rw [Rat.mul_one] at b
    rw [Rat.pow_succ]
    exact Rat.le_trans (ih (by omega)) b

/-- Only successes contribute a likelihood ratio. The failure factors are cheaper. -/
theorem compare {p p' r : Rat} (hp : 0 ≤ p) (hle : p ≤ p') (hone : p' ≤ 1)
    (hs : p' ≤ r*p) (N q : Nat) :
    binomPMF N p' q ≤ r^q * binomPMF N p q := by
  have hp' := Rat.le_trans hp hle
  have hx := rat_pow_le_pow_of_le hp' hs q
  have hy := rat_pow_le_pow_of_le (show 0 ≤ 1-p' by grind) (show 1-p' ≤ 1-p by grind) (N-q)
  have a := rat_mul_le_mul_both (Rat.mul_nonneg (Rat.natCast_nonneg (a:=natChoose N q))
      (rat_pow_nonneg hp' q)) (Rat.mul_le_mul_of_nonneg_left hx Rat.natCast_nonneg)
      (rat_pow_nonneg (by grind) (N-q)) hy
  rw [rat_mul_pow] at a
  unfold binomPMF
  refine Rat.le_trans a ?_
  rw [← Rat.mul_assoc (r^q), ← Rat.mul_assoc _ (r^q), Rat.mul_comm _ (r^q), Rat.mul_assoc (r^q)] <;>
    exact Rat.le_refl

noncomputable def rate (u : Owner) (S : Nat) := (u.slot : Rat) / (S : Rat)

theorem rate_pos (u : Owner) {S : Nat} (h : 0 < S) : 0 ≤ rate u S := by
  unfold rate
  rw [Rat.div_def]
  exact Rat.mul_nonneg Rat.natCast_nonneg (rat_inv_nonneg_of_pos (Rat.natCast_pos.mpr h))

theorem rate_le (u : Owner) {S : Nat} (h : Y2 ≤ S) : rate u S ≤ 1 := by
  have hs : 0 < S := Nat.lt_of_lt_of_le (by decide) h
  apply (rat_div_le_one_iff (Rat.natCast_pos.mpr hs)).mpr
  exact Rat.natCast_le_natCast.mpr (Nat.le_trans (by cases u <;> decide) h)

theorem rate_anti (u : Owner) {S T : Nat} (h : 0 < S) (hle : S ≤ T) :
    rate u T ≤ rate u S := by
  have hs := Rat.natCast_pos.mpr h
  have ht := Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le h hle)
  have e := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hle)
    (Rat.mul_nonneg (rat_inv_nonneg_of_pos hs) (rat_inv_nonneg_of_pos ht))
  rw [Rat.mul_assoc _ _ (T:Rat), Rat.inv_mul_cancel _ (rat_ne_zero_of_pos ht), Rat.mul_one,
      Rat.mul_comm _ (T:Rat)⁻¹, Rat.mul_assoc, Rat.inv_mul_cancel _ (rat_ne_zero_of_pos hs),
      Rat.mul_one] at e
  unfold rate
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_left e Rat.natCast_nonneg

noncomputable def integral (u : Owner) (S : Nat) (f : Nat → Rat) :=
  sumRange (fun q => binomPMF N_pad (rate u S) q * f q) (N_pad + 1)

theorem prefix_le (f : Nat → Rat) (n m : Nat) (h : n ≤ m) (hf : ∀ q, 0 ≤ f q) :
    sumRange f n ≤ sumRange f m := by
  induction m with
  | zero => rw [Nat.eq_zero_of_le_zero h] <;> exact Rat.le_refl
  | succ m ih =>
    by_cases hn : n = m+1
    · rw [hn] <;> exact Rat.le_refl
    have hm := ih (by omega)
    have h0 := hf m
    rw [sumRange_succ]
    grind

theorem full_nn (u : Owner) {f : Nat → Rat} (hf : ∀ q, 0 ≤ f q) : 0 ≤ integral u Y0 f :=
  prefix_le _ 0 _ (Nat.zero_le _) (fun q =>
    Rat.mul_nonneg (binomPMF_nonneg _ (rate_pos u (by decide)) (rate_le u (by decide)) q) (hf q))

noncomputable def factor : Rat := 3037/1000
noncomputable def slack : Rat := 3823/100000

theorem factor_nn : 0 ≤ factor := by decide +kernel
theorem z_pos : 0 < Z_A150 := by decide +kernel

/-- A uniform contribution from the entire tail at each position, before multiplication
    by its share of the total slots. -/
theorem tail (u : Owner) {S : Nat} (lo : Y2 ≤ S) {f : Nat → Rat}
    (ht : ∀ q, 80 ≤ q → q ≤ N_pad → f q ≤ lastEdgeCap q) :
    sumIco (fun q => binomPMF N_pad (rate u S) q * f q) 80 (N_pad+1) ≤ slack / Z_A150 := by
  refine Rat.le_trans (class_tail_sum_le .weak u (S:=(S:Rat))
    (Rat.natCast_le_natCast.mpr lo) ht) ?_
  cases u <;> decide +kernel

theorem transport (u : Owner) {S : Nat} (lo : Y2 ≤ S) (hi : S ≤ Y0)
    {f : Nat → Rat} (hf : ∀ q, 0 ≤ f q)
    (ht : ∀ q, 80 ≤ q → q ≤ N_pad → f q ≤ lastEdgeCap q) :
    integral u S f ≤ factor * integral u Y0 f + slack / Z_A150 := by
  let r := (Y0:Rat) / (Y2:Rat)
  have hr : 1 ≤ r := by decide +kernel
  have hp : 0 ≤ rate u Y0 := rate_pos u (by decide)
  have hle := rate_anti u (Nat.lt_of_lt_of_le (by decide) lo) hi
  have hhi := rate_le u lo
  have hs : rate u S ≤ r * rate u Y0 :=
    Rat.le_trans (rate_anti u (by decide) lo) (by cases u <;> decide +kernel)
  let w := fun s q => binomPMF N_pad (rate u s) q * f q
  have good (q : Nat) : 0 ≤ w Y0 q :=
    Rat.mul_nonneg (binomPMF_nonneg _ hp (Rat.le_trans hle hhi) q) (hf q)
  have low : sumRange (w S) 80 ≤ factor * sumRange (w Y0) 80 := by
    rw [← sumRange_mul_left]
    apply sumRange_le
    intro q hq
    have a := Rat.mul_le_mul_of_nonneg_right (compare hp hle hhi hs N_pad q) (hf q)
    rw [Rat.mul_assoc] at a
    have hfac : r^q ≤ factor := Rat.le_trans (pow_growth hr (show q ≤ 79 by omega))
      (by decide +kernel)
    exact Rat.le_trans a (Rat.mul_le_mul_of_nonneg_right hfac (good q))
  have e : sumRange (w S) (N_pad+1) = sumRange (w S) 80 + sumIco (w S) 80 (N_pad+1) :=
    sumRange_split (w S) 80 (N_pad+1-80)
  change sumRange (w S) (N_pad+1) ≤ _
  rw [e]
  exact add_le (Rat.le_trans low (Rat.mul_le_mul_of_nonneg_left
    (prefix_le _ 80 (N_pad+1) (by decide) good) factor_nn)) (tail u lo ht)
end AggregateChange

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateKernel
open A156.C4 A156.Sampling A156.Tail A156.Accepted
open AggregateChange

noncomputable def outer (u : Owner) := Z_A150 * (u.slot : Rat) / (Y0 : Rat)
noncomputable def damp (u : Owner) := (exR u 0 : Rat) / ((2^160 : Nat) : Rat)
noncomputable def intensity (t : Tier) (u : Owner) := (N_pad : Rat) * ((u.slot : Rat) / (t.massFloor : Rat))
noncomputable def kernel (t : Tier) (u : Owner) (q : Nat) := intensity t u ^ q / (natFact q : Rat) * damp u
noncomputable def remainder (t : Tier) (u : Owner) :=
  (((N_pad * u.slot) ^ 80 * exR u t.idx : Nat) : Rat) /
      (((2 ^ 160 : Nat) : Rat) * 67 * (natFact 80 : Rat) * (t.massFloor : Rat) ^ 80)

noncomputable def classCost (t : Tier) (f : Owner → Nat → Rat) (u : Owner) :=
  outer u * (sumRange (fun q => kernel t u q * f u q) 80 + remainder t u)

noncomputable def charge (t : Tier) (f : Owner → Nat → Rat) :=
  ((Owner.u16.fullPos:Rat) * classCost t f .u16 +
   (Owner.u32.fullPos:Rat) * classCost t f .u32) +
    (Owner.u64.fullPos:Rat) * classCost t f .u64

theorem lower (t : Tier) : Y2 ≤ t.massFloor := by cases t <;> decide
theorem outer_nn (u : Owner) : 0 ≤ outer u := by cases u <;> decide +kernel

/-- A single exponential generating function at the floor intensity majorizes all masks.
    The constant damping is evaluated at Y0, and uses the analytical Taylor bound only. -/
theorem major {t : Tier} (u : Owner) {S : Nat} (lo : t.massFloor ≤ S) (hi : S ≤ Y0)
    {q : Nat} (hq : q < 80) : binomPMF N_pad (rate u S) q ≤ kernel t u q := by
  let x : Rat := (exM u 0 : Rat) / ((2^80 : Nat) : Rat)
  have hs : 0 < S := Nat.lt_of_lt_of_le (by cases t <;> decide) lo
  have hx : 0 ≤ x := by cases u <;> decide +kernel
  have hxl : x ≤ ((N_pad-128 : Nat):Rat) * rate u S :=
    Rat.le_trans (b:=((N_pad-128 : Nat):Rat) * rate u Y0) (by cases u <;> decide +kernel)
      (Rat.mul_le_mul_of_nonneg_left (rate_anti u hs hi) Rat.natCast_nonneg)
  have exp : 1 / taylorSum 89 x ≤ damp u := by
    apply taylorCheck_sound (by decide)
    have h := ex_taylor89_ok
    cases u
    · exact h.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.2.2.1
  have a := binomPMF_le_taylor_majorant (q:=q) (by omega : q ≤ 128)
    (by decide : 128 < N_pad) (rate_pos u hs) (rate_le u (Nat.le_trans (lower t) lo)) hx hxl exp
  refine Rat.le_trans a (Rat.mul_le_mul_of_nonneg_right ?_ (by cases u <;> decide +kernel))
  simp only [Rat.div_def]
  refine Rat.mul_le_mul_of_nonneg_right ?_ (rat_inv_nonneg_of_pos (Rat.natCast_pos.mpr (natFact_pos _)))
  exact rat_pow_le_pow_of_le (Rat.mul_nonneg Rat.natCast_nonneg (rate_pos u hs))
    (Rat.mul_le_mul_of_nonneg_left (rate_anti u (by cases t <;> decide) lo) Rat.natCast_nonneg) q

theorem at_position {t : Tier} {S : Nat} (lo : t.massFloor ≤ S) (hi : S ≤ Y0)
    (β : Books) (y : Target) (f : Owner → Nat → Rat)
    (hf : ∀ p q, q < 80 → gap β y p q ≤ f (stratum p) q) (p : Position) :
    outer (stratum p) * integral (stratum p) S (gap β y p) ≤ classCost t f (stratum p) := by
  let u := stratum p
  let w := fun q => binomPMF N_pad (rate u S) q * gap β y p q
  have low : sumRange w 80 ≤ sumRange (fun q => kernel t u q * f u q) 80 := by
    apply sumRange_le
    intro q hq
    have hn := extra_nonneg (law β y p) q
    have hprob := binomPMF_nonneg N_pad (rate_pos u (by
      exact Nat.lt_of_lt_of_le (by cases t <;> decide) lo))
      (rate_le u (Nat.le_trans (lower t) lo)) q
    exact rat_mul_le_mul_both hprob (major u lo hi hq) hn (hf p q hq)
  have tail : sumIco w 80 (N_pad+1) ≤ remainder t u :=
    class_tail_sum_le t u (Rat.natCast_le_natCast.mpr lo) (fun q _ _ => hTail β y p q)
  have split : sumRange w (N_pad+1) = sumRange w 80 + sumIco w 80 (N_pad+1) :=
    sumRange_split w 80 (N_pad+1-80)
  refine Rat.mul_le_mul_of_nonneg_left ?_ (outer_nn _)
  change sumRange w (N_pad+1) ≤ _
  rw [split]
  exact add_le low tail

theorem byOwner (E : List Position) (f : Position → Rat) :
    ratSum (E.map f) =
    ratSum ((E.filter fun p => stratum p == .u16).map f) +
    ratSum ((E.filter fun p => stratum p == .u32).map f) +
    ratSum ((E.filter fun p => stratum p == .u64).map f) := by
  induction E with
  | nil => exact (by decide +kernel : (0:Rat) = 0+0+0)
  | cons p ps ih =>
    simp only [List.map_cons,ratSum,List.filter_cons]
    cases stratum p <;> simp only [beq_self_eq_true,if_true,List.map_cons,ratSum] <;> grind

theorem kernel_nn (t : Tier) (u : Owner) (q : Nat) : 0 ≤ kernel t u q := by
  unfold kernel
  apply Rat.mul_nonneg _ (by cases u <;> decide +kernel)
  rw [Rat.div_def]
  exact Rat.mul_nonneg (rat_pow_nonneg (by cases t <;> cases u <;> decide +kernel) q)
    (rat_inv_nonneg_of_pos (Rat.natCast_pos.mpr (natFact_pos _)))

theorem class_nn (t : Tier) (f : Owner → Nat → Rat)
    (hf : ∀ u q, q < 80 → 0 ≤ f u q) (u : Owner) : 0 ≤ classCost t f u := by
  apply Rat.mul_nonneg (outer_nn _)
  have hr : 0 ≤ remainder t u := by cases t <;> cases u <;> decide +kernel
  refine Rat.add_nonneg ?_ hr
  have zero : sumRange (fun _ => 0) 80 = 0 := by decide +kernel
  rw [← zero]
  exact sumRange_le (fun q hq => Rat.mul_nonneg (kernel_nn t u q) (hf u q hq))

theorem from_charge (β : Books) (t : Tier) (f : Owner → Nat → Rat)
    (pos : ∀ u q, q < 80 → 0 ≤ f u q)
    (hf : ∀ y p q, q < 80 → gap β y p q ≤ f (stratum p) q)
    (pay : charge t f ≤ t.alloc) :
    A156.G2.Consumer.ExtraBoundAtFullN β t.massFloor t.alloc where
  G_nonneg := by cases t <;> decide +kernel
  extra_le := by
    intro y E nd lo
    let cost := fun p => outer (stratum p) * integral (stratum p) (retained E) (gap β y p)
    have per (u : Owner) : ratSum ((E.filter fun p => stratum p == u).map cost) ≤
        (u.fullPos : Rat) * classCost t f u := by
      let L := E.filter fun p => stratum p == u
      have a : ratSum (L.map cost) ≤ ratSum (L.map fun _ => classCost t f u) := by
        apply ratSum_map_le
        intro p hp
        have h : stratum p = u := by simpa only [beq_iff_eq] using (List.mem_filter.mp hp).2
        rw [← h]
        exact at_position lo (retained_cap E nd) β y f (hf y) p
      rw [ratSum_map_const] at a
      exact Rat.le_trans a (Rat.mul_le_mul_of_nonneg_right
        (Rat.natCast_le_natCast.mpr (class_bound E nd u)) (class_nn t f pos u))
    change ratSum (E.map cost) ≤ _
    rw [byOwner]
    exact Rat.le_trans (add_le (add_le (per .u16) (per .u32)) (per .u64)) pay
end AggregateKernel
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

noncomputable section
namespace AggregatePair
open A156.Sampling A156.Tail A156.Partition A156.Accepted A156.C4Gates.FiniteRows
open A156.Three (fin_flat fin_exchange flat_reindex)
open scoped Classical

variable {p : Position} {q : Nat}

noncomputable def twinOwner (o : Fin (owners p)) : Fin (owners p) :=
  ⟨if o.val % 2 = 0 then o.val+1 else o.val-1, by
    have even : owners p % 2 = 0 := by rw [(shape_slot p).2]; cases stratum p <;> rfl
    have := o.isLt
    split <;> omega⟩

noncomputable def twin (x : Local p) : Local p := (twinOwner x.1, x.2)

theorem twin_twice (x : Local p) : twin (twin x) = x := by
  refine Prod.ext (Fin.ext ?_) rfl
  simp only [twin, twinOwner]
  split <;> split <;> omega

noncomputable def exchange (i : Fin (size p)) : Fin (size p) :=
  (decode p).write (twin ((decode p).read i))

theorem exchange_twice (i : Fin (size p)) : exchange (exchange i) = i := by
  rw [exchange, exchange, Enumeration.read_write, twin_twice, Enumeration.write_read]

noncomputable def childAt (a : Mark) (e s : Nat) : Prop :=
  (2 * a.site e) % 2053 = s ∨ (2 * a.site e + 1) % 2053 = s

noncomputable def Apart (a b : Mark) : Prop :=
  a.owner ≠ b.owner ∧ ∀ e, e < 38 → ∀ s, childAt a e s → childAt b e s → False

theorem diff (a : Nat) (ha : a < 38) :
    2 ≤ 2^(6+a+1) % 2053 ∧ 2^(6+a+1) % 2053 ≤ 2051 := by
  have h : ∀ i : Fin 38, 2 ≤ 2^(6+i.val+1) % 2053 ∧ 2^(6+i.val+1) % 2053 ≤ 2051 :=
    by decide +kernel
  exact h ⟨a,ha⟩

theorem cancel {a b c : Nat} (h : (a+b)%2053 = (a+c)%2053) :
    b%2053 = c%2053 := by
  let d := 2053 - a % 2053
  have hd : (d+a)%2053 = 0 := by
    rw [← Nat.add_mod_mod]
    have k : d + a % 2053 = 2053 := Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt _ (by decide)))
    rw [k,Nat.mod_self]
  have eq (z : Nat) : (d + (a+z)%2053)%2053 = z%2053 := by
    rw [Nat.add_mod_mod, ← Nat.add_assoc, ← Nat.mod_add_mod, hd, Nat.zero_add]
  exact (eq b).symm.trans ((congrArg (fun z => (d+z)%2053) h).trans (eq c))

theorem disjoint (u v e : Nat) (he : e < 38) (eq : v = u + 2^(6+e)) (s : Nat)
    (a : (2 * (u % 2053)) % 2053 = s ∨ (2 * (u % 2053) + 1) % 2053 = s)
    (b : (2 * (v % 2053)) % 2053 = s ∨ (2 * (v % 2053) + 1) % 2053 = s) : False := by
  have repr (x : Nat) (h : (2 * (x % 2053)) % 2053 = s ∨ (2 * (x % 2053) + 1) % 2053 = s) :
      ∃ i : Nat, i ≤ 1 ∧ (2*x+i)%2053 = s := by
    rcases h with h|h
    · exact ⟨0,by decide, (Nat.mul_mod_mod 2 x 2053).symm.trans h⟩
    · refine ⟨1,by decide,?_⟩
      rw [← Nat.mod_add_mod, ← Nat.mul_mod_mod 2 x, Nat.mod_add_mod, h]
  obtain ⟨i,hi,h₁⟩ := repr u a
  obtain ⟨j,hj,h₂⟩ := repr v b
  rw [eq,Nat.mul_add,Nat.mul_comm 2 (2^(6+e)),← Nat.pow_succ,Nat.add_assoc] at h₂
  have k := cancel (h₁.trans h₂.symm)
  have h := diff e he
  rw [Nat.mod_eq_of_lt (show i < 2053 by omega),← Nat.mod_add_mod,
      Nat.mod_eq_of_lt (show 2^(6+e+1)%2053+j < 2053 by omega)] at k
  omega

noncomputable def localMark (β : Books) (x : Local p) := mark (pinned β) (atPos p x)

theorem adjacent (β : Books) (x y : Local p) (h : y.1.val = x.1.val+1)
    (k : y.2 = x.2) : Apart (localMark β x) (localMark β y) := by
  have hw (n : Nat) : walk (atPos p y) n = walk (atPos p x) n + 2^n := by
    induction n with
    | zero => exact h
    | succ i ih =>
      have hr : routeBit (atPos p y) i = routeBit (atPos p x) i := by
        unfold routeBit atPos
        rw [k]
      rw [walk, walk, ih, hr, Nat.pow_succ]
      omega
  constructor
  · change x.1.val ≠ y.1.val
    omega
  · exact fun e he s => disjoint _ _ e he (hw (6+e)) s

theorem separated (β : Books) (x : Local p) :
    Apart (localMark β x) (localMark β (twin x)) := by
  by_cases hx : x.1.val % 2 = 0
  · exact adjacent β x (twin x) (by simp only [twin,twinOwner,if_pos hx]) rfl
  · have b := adjacent β (twin x) x (by simp only [twin,twinOwner,if_neg hx]; omega) rfl
    exact ⟨b.1.symm, fun e he s h h' => b.2 e he s h' h⟩

theorem separated_at (β : Books) (i : Fin (size p)) :
    Apart (A156.C4Gates.FiniteRows.atom β p i)
      (A156.C4Gates.FiniteRows.atom β p (exchange i)) := by
  unfold A156.C4Gates.FiniteRows.atom exchange
  rw [Enumeration.read_write]
  exact separated β _

noncomputable def push (x : Mark) (H : Tape q) : Tape (q+1) := Fin.cases x H

theorem root_cases {x t : Mark} {H : Tape q} {d : Nat}
    (h : RootD (push x H) t d) : RootD H t d ∨ x.owner = t.owner := by
  rcases h with ⟨j,ha,hb⟩ | ⟨j,ha,hb,hc⟩
  · cases j using Fin.cases with
    | zero => exact .inr ha
    | succ j => exact .inl (.inl ⟨j,ha,hb⟩)
  · cases j using Fin.cases with
    | zero => exact .inr ha
    | succ j => exact .inl (.inr ⟨j,ha,hb,hc⟩)

theorem ring_cases {x t : Mark} {H : Tape q} {e : Nat}
    (h : RingD (push x H) t e) : RingD H t e ∨ childAt x e (sib t e) := by
  rcases h with ⟨j,ha⟩ | ⟨j,ha,hb⟩
  · cases j using Fin.cases with
    | zero => exact .inr (one_children x e _ (.inr ha))
    | succ j => exact .inl (.inl ⟨j,ha⟩)
  · cases j using Fin.cases with
    | zero => exact .inr (one_children x e _ (.inl ha))
    | succ j => exact .inl (.inr ⟨j,ha,hb⟩)

theorem persists {x y t : Mark} {H : Tape q} (sep : Apart x y) (a : Extra H t) :
    Extra (push x H) t ∨ Extra (push y H) t := by
  have all (z : Mark) := full_included H (push z H) t (fun j => ⟨j.succ,rfl⟩) a.1
  by_cases hx : Direct (push x H) t
  · right
    refine ⟨all y, fun hy => a.2 ⟨a.1.1, ?_, ?_⟩⟩
    · intro d hd
      rcases root_cases (hx.2.1 d hd) with h|h
      · exact h
      rcases root_cases (hy.2.1 d hd) with k|k
      · exact k
      exact False.elim (sep.1 (h.trans k.symm))
    · intro e he
      rcases ring_cases (hx.2.2 e he) with h|h
      · exact h
      rcases ring_cases (hy.2.2 e he) with k|k
      · exact k
      exact False.elim (sep.2 e he _ h k)
  · exact .inl ⟨all x,hx⟩
theorem indicator {P Q R : Prop} (h : P → Q ∨ R) :
    ind P ≤ ind Q + ind R := by
  unfold ind
  split <;> split <;> split <;> first | decide | grind

theorem double (β : Books) (p : Position) (q : Nat) :
    extra (indexLaw β p) q ≤ 2 * extra (indexLaw β p) (q+1) := by
  let a := indexLaw β p
  let b := a.iid q
  let d := uniform (size p) (size_pos p)
  let val (i : Fin (size p)) := A156.C4Gates.FiniteRows.atom β p i
  have m (F : Fin (size p) → Rat) : d.run (fun i => F (exchange i)) = d.run F := by
    refine flat_reindex (fin_flat _) (fin_flat _) (fin_exchange _) exchange ?_ ?_ F
    · intro i k e
      rw [← exchange_twice i, ← exchange_twice k, e]
    · exact fun i => ⟨_,exchange_twice i⟩
  unfold extra
  rw [← Mean.scale]
  apply Mean.mono
  intro t
  let f (i : Fin (size p)) := b.prob fun H => Extra (push (val i) H) t
  have h : b.prob (fun H => Extra H t) ≤ d.run (fun i => f i + f (exchange i)) := by
    rw [← d.const (b.prob (fun H => Extra H t))]
    apply d.mono
    intro i
    unfold f Mean.prob
    rw [← b.add]
    apply b.mono
    intro H
    exact indicator (persists (separated_at β i))
  rw [d.add, m f] at h
  have two (x : Rat) : x+x=2*x := by grind
  rw [two] at h
  exact h

theorem extend (β : Books) (p : Position) {q m : Nat} (le : q ≤ m) :
    extra (indexLaw β p) q ≤ 2^(m-q) * extra (indexLaw β p) m := by
  induction m with
  | zero =>
    rw [Nat.eq_zero_of_le_zero le,Nat.sub_self,Rat.pow_zero,Rat.one_mul] <;> exact Rat.le_refl
  | succ m ih =>
    by_cases eq : q = m+1
    · rw [eq,Nat.sub_self,Rat.pow_zero,Rat.one_mul] <;> exact Rat.le_refl
    have l : q ≤ m := by omega
    have a := Rat.mul_le_mul_of_nonneg_left (double β p m)
      (A156.C4.rat_pow_nonneg (show (0:Rat) ≤ 2 by decide) (m-q))
    rw [show m+1-q=m-q+1 by omega,Rat.pow_succ,Rat.mul_assoc]
    exact Rat.le_trans (ih l) a
end AggregatePair
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

noncomputable section
namespace AggregateShift
open A156.C4 A156.Sampling A156.Tail A156.Accepted A156.C4Gates.FiniteRows
open AggregateKernel

noncomputable def padded (f : Owner → Nat → Rat) (u : Owner) (q : Nat) :=
  (2:Rat) ^ (5-q) * f u (max 5 q)

theorem costs {β : Books} {f : Owner → Nat → Rat}
    (h : ∀ u q, 5 ≤ q → q < 80 → extra (indexLaw β (center u)) q ≤ f u q)
    (u : Owner) (q : Nat) (hq : q < 80) :
    extra (indexLaw β (center u)) q ≤ padded f u q := by
  have m : 5 ≤ max 5 q := Nat.le_max_left _ _
  have k := AggregatePair.extend β (center u) (Nat.le_max_right 5 q)
  rw [show max 5 q - q = 5 - q by omega] at k
  exact Rat.le_trans k (Rat.mul_le_mul_of_nonneg_left
    (h u _ m (by omega)) (rat_pow_nonneg (by decide) _))

theorem conclude (t : Tier) {β : Books} {f : Owner → Nat → Rat}
    (h : ∀ u q, 5 ≤ q → q < 80 → extra (indexLaw β (center u)) q ≤ f u q)
    (price : charge t (padded f) ≤ t.alloc) :
    A156.G2.Consumer.ExtraBoundAtFullN β t.massFloor t.alloc := by
  refine from_charge β t (padded f) ?_ ?_ price
  · exact fun u q hq => Rat.le_trans (extra_nonneg _ _) (costs h u q hq)
  · intro y p q hq
    rw [gap, canonical]
    exact costs h _ q hq

end AggregateShift
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

noncomputable section
namespace AggregateCalendar
open A156.C4 A156.C4Gates A156.C4Gates.FiniteRows A156.Tail
open A156.RowsClosed.Calendar8
open AggregateShift AggregateKernel

noncomputable def cost := A156.RowsClosed.Calendar8.law Word.verified A156.RowsClosed.RootCharge.rootFee

theorem uniform (u : Owner) (q : Nat) (lo : 5 ≤ q) (hi : q < 80) :
    extra (indexLaw frozenBooks (center u)) q ≤ cost u q := by
  have a := A156.RowsClosed.RoomBridge.gap_eq_prob_occursQ u q
  rw [gap, canonical, center_label] at a
  rw [a]
  exact Valid.valid_reduction u q lo hi

theorem finish (t : Tier) (h : charge t (padded cost) ≤ t.alloc) :
    A156.G2.Consumer.ExtraBoundAtFullN frozenBooks t.massFloor t.alloc :=
  conclude t uniform h
end AggregateCalendar
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

/-! Finite linear algebra for a simultaneous backward sweep. -/
noncomputable section
namespace AggregateDual
open A156.RowsClosed.Calendar8
open scoped Classical

variable {A B : Type}

theorem zero_sum (xs : List A) : collect xs (fun _ => (0:Rat)) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (Rat.zero_add _).trans ih

theorem eq_sum {xs : List A} {f g : A → Rat} (h : ∀ x ∈ xs, f x = g x) :
    collect xs f = collect xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x + collect xs f = g x + collect xs g
    rw [h x (by simp),ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

theorem mono_sum {xs : List A} {f g : A → Rat} (h : ∀ x ∈ xs, f x ≤ g x) :
    collect xs f ≤ collect xs g := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    change f x + collect xs f ≤ g x + collect xs g
    have a := h x (by simp)
    have b := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    grind

theorem nn_sum {xs : List A} {f : A → Rat} (h : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ collect xs f := by
  rw [← zero_sum xs]
  exact mono_sum h

theorem sum_add (xs : List A) (f g : A → Rat) :
    collect xs (fun x => f x + g x) = collect xs f + collect xs g := by
  induction xs with
  | nil => exact (Rat.zero_add 0).symm
  | cons x xs ih =>
    change f x + g x + collect xs (fun x => f x + g x) =
      f x + collect xs f + (g x + collect xs g)
    rw [ih]
    grind

theorem sum_left (xs : List A) (c : Rat) (f : A → Rat) :
    collect xs (fun i => c * f i) = c * collect xs f := by
  induction xs with
  | nil => exact (Rat.mul_zero c).symm
  | cons x xs ih =>
    change c * f x + collect xs (fun i => c * f i) = c * (f x + collect xs f)
    rw [ih,Rat.mul_add]

theorem sum_right (xs : List A) (f : A → Rat) (c : Rat) :
    collect xs (fun i => f i * c) = collect xs f * c := by
  induction xs with
  | nil => exact (Rat.zero_mul c).symm
  | cons x xs ih =>
    change f x * c + collect xs (fun i => f i * c) = (f x + collect xs f) * c
    rw [ih,Rat.add_mul]

theorem sum_swap (xs : List A) (ys : List B) (f : A → B → Rat) :
    collect xs (fun x => collect ys (f x)) = collect ys (fun y => collect xs (fun x => f x y)) := by
  induction xs with
  | nil => exact (zero_sum ys).symm
  | cons x xs ih =>
    change collect ys (f x) + collect xs (fun i => collect ys (f i)) =
      collect ys (fun y => f x y + collect xs (fun i => f i y))
    rw [ih,sum_add]

theorem sum_if (xs : List A) (P : Prop) [Decidable P] (f : A → Rat) :
    collect xs (fun i => if P then f i else 0) = if P then collect xs f else 0 := by
  by_cases hp : P
  · simp only [if_pos hp]
  · simp only [if_neg hp,zero_sum]

theorem sum_filter (xs : List A) (p : A → Bool) (f : A → Rat) :
    collect (xs.filter p) f = collect xs (fun i => if p i then f i else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change collect ((x::xs).filter p) f =
      (if p x then f x else 0) + collect xs (fun i => if p i then f i else 0)
    rw [List.filter_cons, ← ih]
    split
    · rfl
    · exact (Rat.zero_add _).symm

theorem select_sum (xs : List A) (nd : xs.Nodup) (a : A) (ha : a ∈ xs)
    (f : A → Rat) [DecidablePred (· = a)] :
    collect xs (fun x => if x = a then f x else 0) = f a := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    change (if x = a then f x else 0) + collect xs (fun i => if i = a then f i else 0) = _
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    split
    · next e =>
      subst x
      have t : collect xs (fun i => if i = a then f i else (0:Rat)) = 0 := by
        refine Eq.trans (eq_sum (g:=fun _ => 0) ?_) (zero_sum _)
        intro i hi
        exact if_neg (fun e : i = a => hn (e ▸ hi))
      rw [t,Rat.add_zero]
    · next h => exact (Rat.zero_add _).trans (ih ht ((List.mem_cons.mp ha).resolve_left (Ne.symm h)))

theorem sum_append (xs ys : List A) (f : A → Rat) :
    collect (xs++ys) f = collect xs f + collect ys f := by
  induction xs with
  | nil => exact (Rat.zero_add _).symm
  | cons x xs ih =>
    change f x + collect (xs++ys) f = f x + collect xs f + collect ys f
    rw [ih,Rat.add_assoc]

theorem sum_flatmap (xs : List A) (g : A → List B) (f : B → Rat) :
    collect (xs.flatMap g) f = collect xs (fun i => collect (g i) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,sum_append,ih] <;> rfl

theorem sum_map (xs : List A) (g : A → B) (f : B → Rat) :
    collect (xs.map g) f = collect xs (fun i => f (g i)) := by
  simp only [collect,List.foldr_map]

noncomputable def active (q : Nat) := List.range (q+1)
noncomputable def all (q : Nat) (f : Bool → Tag → Nat → Rat) :=
  collect [false,true] fun b => collect tags fun t => collect (active q) (f b t)

theorem all_eq {q : Nat} {f g : Bool → Tag → Nat → Rat}
    (h : ∀ b t, t ∈ tags → ∀ n, n ≤ q → f b t n = g b t n) : all q f = all q g :=
  eq_sum fun b _ => eq_sum fun t ht => eq_sum fun n hn => h b t ht n (Nat.le_of_lt_succ (List.mem_range.mp hn))

theorem all_add (q : Nat) (f g : Bool → Tag → Nat → Rat) :
    all q (fun b t n => f b t n + g b t n) = all q f + all q g := by
  simp only [all,sum_add]

theorem all_left (q : Nat) (c : Rat) (f : Bool → Tag → Nat → Rat) :
    all q (fun b t n => c * f b t n) = c * all q f := by
  simp only [all,sum_left]

theorem all_swap (q : Nat) (xs : List A) (f : Bool → Tag → Nat → A → Rat) :
    all q (fun b t n => collect xs (f b t n)) =
      collect xs (fun a => all q fun b t n => f b t n a) := by
  unfold all
  simp only [sum_swap _ xs]

theorem tags_nd : tags.Nodup := by decide +kernel

theorem all_pick (q : Nat) (b₀ : Bool) (t₀ : Tag) (n₀ : Nat) (ht : t₀ ∈ tags) (hn : n₀ ≤ q)
    (f : Bool → Tag → Nat → Rat) :
    all q (fun b t n => if b = b₀ then if t = t₀ then if n = n₀ then f b t n else 0 else 0 else 0) =
    f b₀ t₀ n₀ := by
  unfold all
  simp only [sum_if]
  rw [select_sum _ (by decide) b₀ (by cases b₀ <;> decide),
    select_sum _ tags_nd t₀ ht,active,select_sum _ List.nodup_range n₀ (List.mem_range.mpr (Nat.lt_succ_of_le hn))]

end AggregateDual
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateDual
open A156.RowsClosed.Calendar8 A156.RowsClosed.WindowSound4 A156.RowsClosed.Window

/-- Two costs before/after the first repair and a surcharge for sharing the first bit. -/
structure Price where
  live : Rat
  paid : Rat
  first : Rat

abbrev Field := Bool → Tag → Nat → Price

noncomputable def Price.eval (c : Price) (x : Cell Rat) :=
  c.live * x .f + (c.paid-c.live) * x .anyRepair + c.first * x .first

noncomputable def Price.blank : Price := ⟨0,0,0⟩
noncomputable def Price.sum {A : Type} (xs : List A) (f : A → Price) :=
  Price.mk (collect xs fun i => (f i).live) (collect xs fun i => (f i).paid)
    (collect xs fun i => (f i).first)
noncomputable def Price.plus (c d : Price) : Price := ⟨c.live+d.live,c.paid+d.paid,c.first+d.first⟩
noncomputable def Price.scale (k : Rat) (c : Price) : Price := ⟨k*c.live,k*c.paid,k*c.first⟩

noncomputable def plus (D E : Field) : Field := fun b t n => (D b t n).plus (E b t n)
noncomputable def scale (k : Rat) (D : Field) : Field := fun b t n => (D b t n).scale k
noncomputable def value (q : Nat) (D : Field) (x : Table Rat) :=
  all q fun b t n => (D b t n).eval (x b t n)

variable {A : Type}

theorem Price.eval_add (d c : Price) (x : Cell Rat) :
    (d.plus c).eval x = d.eval x + c.eval x := by
  unfold eval Price.plus
  simp only
  grind
theorem Price.eval_scale (k : Rat) (c : Price) (x : Cell Rat) :
    (c.scale k).eval x = k * c.eval x := by
  simp only [eval,Price.scale]
  grind
theorem Price.eval_blank (x : Cell Rat) : blank.eval x = 0 := by
  simp only [eval,blank]
  grind
theorem Price.eval_zero (d : Price) : d.eval zero = 0 := by
  change d.live*0+(d.paid-d.live)*0+d.first*0 = 0
  grind
theorem Price.eval_merge (d : Price) (x y : Cell Rat) :
    d.eval (merge x y) = d.eval x + d.eval y := by
  simp only [eval,merge]
  grind
theorem Price.eval_sum (xs : List A) (f : A → Price) (x : Cell Rat) :
    (Price.sum xs f).eval x = collect xs (fun i => (f i).eval x) := by
  induction xs with
  | nil => exact eval_blank x
  | cons i is ih =>
    change ((f i).plus (Price.sum is f)).eval x = (f i).eval x + collect is (fun j => (f j).eval x)
    rw [eval_add,ih]

theorem Price.eval_gather (d : Price) (xs : List A) (f : A → Cell Rat) :
    d.eval (gather xs f) = collect xs (fun i => d.eval (f i)) := by
  induction xs with
  | nil => exact eval_zero _
  | cons i is ih =>
    change d.eval (merge (f i) (gather is f)) = d.eval (f i) + collect is (fun j => d.eval (f j))
    rw [eval_merge,ih]

theorem value_add (q : Nat) (D E : Field) (x : Table Rat) :
    value q (plus D E) x = value q D x + value q E x := by
  simp only [value,plus,Price.eval_add,all_add]
theorem value_scale (q : Nat) (k : Rat) (D : Field) (x : Table Rat) :
    value q (scale k D) x = k * value q D x := by
  simp only [value,scale,Price.eval_scale,all_left]
theorem value_merge (q : Nat) (D : Field) (x y : Table Rat) :
    value q D (fun b t n => merge (x b t n) (y b t n)) = value q D x + value q D y := by
  simp only [value,Price.eval_merge,all_add]

theorem value_initial (q : Nat) (D : Field) :
    value q D initial = (D false [0,0,0,0] 0).live := by
  refine Eq.trans (all_eq (g:=fun b t n => if b = false then if t = [0,0,0,0] then
    if n = 0 then (D b t n).live else 0 else 0 else 0) ?_) ?_
  · intro b t _ n _
    unfold initial
    by_cases h : b = false ∧ t = [0,0,0,0] ∧ n = 0
    · rw [if_pos h,if_pos h.1,if_pos h.2.1,if_pos h.2.2]
      let d := D b t n
      change d.live*1+(d.paid-d.live)*0+d.first*0 = d.live
      grind
    · rw [if_neg h,Price.eval_zero]
      split <;> first | rfl | skip
      split <;> first | rfl | skip
      split <;> first | rfl | grind
  · exact all_pick q false [0,0,0,0] 0 (by decide +kernel) (Nat.zero_le _)
      (fun b t n => (D b t n).live)

noncomputable def supported (q : Nat) (x : Table Rat) : Prop := ∀ b t n, q < n → x b t n = zero

theorem initial_supported (q : Nat) : supported q initial := by
  intro b t n h
  unfold initial
  rw [if_neg (by omega : ¬ (b = false ∧ t = [0,0,0,0] ∧ n = 0))]

theorem step_supported (q : Nat) (c : Catalog) (u j : Nat) (x : Table Rat) :
    supported q (step c u q x j) := by
  intro b t n h
  have filtered (rs : List Profile) : rs.filter (useRow j q b n) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    have hp := (List.mem_filter.mp hr).2
    unfold useRow at hp
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hp
    omega
  have gone {B : Type} (xs : List B) : gather xs (fun _ => (zero : Cell Rat)) = zero := by
    induction xs with
    | nil => rfl
    | cons i is ih =>
      change merge zero (gather is _) = _
      rw [ih]
      exact funext fun _ => Rat.zero_add _
  unfold step ordinary high
  rw [if_neg (by omega : ¬ (t = [] ∧ n ≤ q ∧ (j ≠ 0 ∨ b = false))),filtered]
  have hg {B : Type} (f : B → Cell Rat) : gather [] f = zero := rfl
  simp only [hg,gone]
  exact funext fun _ => Rat.zero_add _

/-- A role-0 line carries both prices. Every other role enters the repaired state. -/
noncomputable def pullLine (j q : Nat) (s : Basis) (t : Tag) (r : Profile) (f : Line) (d : Price) : Price :=
  let w := dot (released s q t r f) (s.coeff q r) * amount Q192 f.amount
  let b := d.first * firstWeight j r.first w
  ⟨(if f.role = 0 then d.live else d.paid) * w + b, d.paid * w + b, 0⟩

theorem pullLine_eval (j q : Nat) (s : Basis) (t : Tag) (r : Profile) (f : Line)
    (d : Price) (x : Cell Rat) :
    (pullLine j q s t r f d).eval x = d.eval (price j q s t r f x) := by
  let b := dot (released s q t r f) (s.coeff q r)
  let w := b * amount Q192 f.amount
  have general (w b a v : Rat) (k : Nat) :
      (Price.mk ((if k = 0 then d.live else d.paid)*w + d.first*b) (d.paid*w+d.first*b) 0).eval x =
      d.eval (columns w a v b x k) := by
    have direct :
        (Price.mk (d.live*w+d.first*b) (d.paid*w+d.first*b) 0).eval x =
          d.live*(w*x .f)+(d.paid-d.live)*(w*x .anyRepair)+d.first*(b*x .f) := by
      simp only [Price.eval]
      grind
    have paid :
        (Price.mk (d.paid*w+d.first*b) (d.paid*w+d.first*b) 0).eval x =
          d.live*(w*x .f)+(d.paid-d.live)*(w*x .f)+d.first*(b*x .f) := by
      simp only [Price.eval]
      grind
    cases k with
    | zero => exact direct
    | succ k =>
      cases k with
      | zero => exact paid
      | succ k => cases k <;> exact paid
  exact general w (firstWeight j r.first w) (w * invTilt (pinDegree r f))
    (b * amount Q192 f.deep) f.role
end AggregateDual
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateDual
open A156.RowsClosed.Calendar8 A156.RowsClosed.WindowSound4

noncomputable def accept (j q : Nat) (r : Profile) : Bool :=
  decide (r.n + r.k ≤ q) && (j != 0 || !r.inc)

theorem acc_limit {j q : Nat} {r : Profile} (h : accept j q r) : r.n ≤ q := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at h
  omega

theorem use_iff (j q : Nat) (b : Bool) (n : Nat) (r : Profile) :
    useRow j q b n r ↔ accept j q r ∧ b = r.inc ∧ n = r.n := by
  unfold useRow
  simp only [accept,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  grind

noncomputable def takeRow (w : Kind) (j q : Nat) (D : Field) (r : Profile) (t : Tag) :=
  if accept j q r then Price.sum (fees j q t r) fun f =>
    pullLine j q (basis w) t r f (D r.inc (target t r.k f.key) r.n)
  else Price.blank

noncomputable def ordinaryBack (w : Kind) (j q : Nat) (rs : List Profile) (D : Field) : Field :=
  fun b t n => Price.sum rs fun r =>
    if b = r.debt then if n = r.i then takeRow w j q D r t else Price.blank else Price.blank

noncomputable def outBill (w : Kind) (j q : Nat) (x : Table Rat) (D : Field)
    (r : Profile) (t : Tag) (b : Bool) (d : Tag) (n : Nat) :=
  if useRow j q b n r then (D b d n).eval (bill w j q t d r x) else 0

theorem select_bill (w : Kind) (j q : Nat) (x : Table Rat) (D : Field)
    (r : Profile) (t : Tag) (ht : t ∈ tags) :
    all q (outBill w j q x D r t) = (takeRow w j q D r t).eval (x r.debt t r.i) := by
  by_cases h : accept j q r
  · let act := fun (f : Line) (b : Bool) (d : Tag) (n : Nat) =>
      (D b d n).eval (price j q (basis w) t r f (x r.debt t r.i))
    let one := fun (b : Bool) (d : Tag) (n : Nat) (f : Line) =>
      if b = r.inc then if d = target t r.k f.key then if n = r.n then act f b d n else 0
        else 0 else 0
    have eq : all q (outBill w j q x D r t) =
        all q (fun b d n => collect (fees j q t r) (one b d n)) := by
      apply all_eq
      intro b d _ n _
      unfold outBill
      simp only [use_iff]
      by_cases k : b = r.inc ∧ n = r.n
      · rw [if_pos ⟨h,k⟩]
        unfold bill
        rw [Price.eval_gather]
        apply eq_sum
        intro f _
        unfold one act
        rw [if_pos k.1, if_pos k.2]
        by_cases kd : target t r.k f.key = d
        · rw [if_pos kd, if_pos kd.symm]
        · rw [if_neg kd, if_neg (Ne.symm kd),Price.eval_zero]
      · rw [if_neg (fun e => k e.2)]
        refine Eq.symm (Eq.trans (eq_sum (g:=fun _ => 0) ?_) (zero_sum _))
        intro f _
        unfold one
        split <;> first | rfl | skip
        split <;> first | rfl | skip
        split <;> first | rfl | grind
    rw [eq,all_swap,takeRow,if_pos h,Price.eval_sum]
    apply eq_sum
    intro f _
    have dest := mem_tags_iff.mpr (target_valid (mem_tags_iff.mp ht) r.k f.key)
    exact (all_pick q r.inc _ r.n dest (acc_limit h) (act f)).trans (pullLine_eval ..).symm
  · have z : all q (outBill w j q x D r t) = all q (fun _ _ _ => 0) := by
      apply all_eq
      intro b d _ n _
      unfold outBill
      simp only [use_iff]
      rw [if_neg (fun e => h e.1)]
    rw [z,takeRow,if_neg h,Price.eval_blank]
    simp only [all,zero_sum]

theorem forward (w : Kind) (j q : Nat) (rs : List Profile) (x : Table Rat) (D : Field) :
    value q D (ordinary w j q rs x) =
      collect tags fun t => collect rs fun r => (takeRow w j q D r t).eval (x r.debt t r.i) := by
  unfold value ordinary
  simp only [Price.eval_gather,sum_filter]
  rw [all_swap]
  apply eq_sum
  intro t ht
  rw [all_swap]
  apply eq_sum
  intro r _
  exact select_bill w j q x D r t ht

theorem backward (w : Kind) (j q : Nat) (rs : List Profile) (x : Table Rat) (D : Field)
    (hx : supported q x) :
    value q (ordinaryBack w j q rs D) x =
      collect tags fun t => collect rs fun r => (takeRow w j q D r t).eval (x r.debt t r.i) := by
  unfold value ordinaryBack
  simp only [Price.eval_sum]
  rw [all_swap,sum_swap tags rs]
  apply eq_sum
  intro r _
  unfold all
  rw [sum_swap _ tags]
  apply eq_sum
  intro t _
  have one (b : Bool) (n : Nat) :
      (if b = r.debt then if n = r.i then takeRow w j q D r t else Price.blank else
        Price.blank).eval (x b t n) =
        if b = r.debt then if n = r.i then (takeRow w j q D r t).eval (x b t n) else 0 else 0 := by
    split <;> first | exact Price.eval_blank _ | skip
    split <;> first | rfl | exact Price.eval_blank _
  simp only [one,sum_if]
  have hmem : r.debt ∈ [false,true] := by cases r.debt <;> decide
  rw [select_sum _ (by decide) r.debt hmem]
  by_cases hi : r.i ≤ q
  · exact select_sum _ List.nodup_range _ (List.mem_range.mpr (Nat.lt_succ_of_le hi)) _
  · rw [hx _ _ _ (by omega : q < r.i),Price.eval_zero]
    refine Eq.trans (eq_sum (g:=fun _ => 0) ?_) (zero_sum _)
    intro n hn
    have : n < q+1 := List.mem_range.mp hn
    rw [if_neg (by omega : n ≠ r.i)]

theorem ordinary_exact (w : Kind) (j q : Nat) (rs : List Profile) (x : Table Rat) (D : Field)
    (hx : supported q x) :
    value q D (ordinary w j q rs x) = value q (ordinaryBack w j q rs D) x :=
  (forward w j q rs x D).trans (backward w j q rs x D hx).symm
end AggregateDual
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateDual
open A156.RowsClosed.Calendar8 A156.RowsClosed.WindowSound4 A156.RowsClosed.Window

noncomputable def reset (j q : Nat) (D : Field) (n : Nat) : Rat :=
  let free := D false [] n
  let debt := D true [] n
  (free.paid+free.first) +
    (if j = 0 then 0 else amount Q192 (prior j q) * (debt.paid+debt.first))

noncomputable def highBack (w : Kind) (j q : Nat) (D : Field) : Field :=
  fun b _ i =>
    if b then Price.blank else
    let p := collect (active q) fun n => overflow w q n i * reset j q D n
    ⟨p,p,0⟩

theorem eval_high (d : Price) (z : Rat) :
    d.eval (highCell z) = z*(d.paid+d.first) := by
  change d.live*z+(d.paid-d.live)*z+d.first*z = _
  grind

theorem only_empty (w : Kind) (j q : Nat) (D : Field) (x : Table Rat)
    (b : Bool) (n : Nat) (_hn : n ≤ q) :
    collect tags (fun t => (D b t n).eval (high w j q x b t n)) =
      (D b [] n).eval (high w j q x b [] n) := by
  refine Eq.trans ?_ (select_sum tags tags_nd [] (by decide +kernel)
    (fun t => (D b t n).eval (high w j q x b t n)))
  apply eq_sum
  intro t _
  by_cases ht : t = []
  · rw [if_pos ht]
  unfold high
  rw [if_neg ht,if_neg (fun h => ht h.1),Price.eval_zero]

theorem two_charges (w : Kind) (j q : Nat) (D : Field) (x : Table Rat)
    (n : Nat) (hn : n ≤ q) :
    collect [false,true] (fun b =>
      collect tags (fun t => (D b t n).eval (high w j q x b t n))) =
    overflowPay w q n x * reset j q D n := by
  simp only [only_empty w j q D x _ n hn]
  change (D false [] n).eval (high w j q x false [] n) +
    ((D true [] n).eval (high w j q x true [] n) + 0) = _
  unfold high
  by_cases hj : j = 0
  · simp only [hj,hn,ne_eq,not_true_eq_false,false_or,Bool.true_eq_false,
      and_true,and_false,if_true,if_false,Bool.false_eq_true,Price.eval_zero,eval_high,reset,Rat.add_zero]
  simp only [hj,hn,ne_eq,not_false_eq_true,true_or,and_true,Bool.false_eq_true,if_true,if_false,
    eval_high,reset,Rat.add_zero]
  grind

theorem high_forward (w : Kind) (j q : Nat) (D : Field) (x : Table Rat) :
    value q D (high w j q x) =
    collect (active q) fun n => overflowPay w q n x * reset j q D n := by
  unfold value all
  simp only [sum_swap tags (active q)]
  rw [sum_swap _ (active q)]
  apply eq_sum
  intro n hn
  exact two_charges w j q D x n (Nat.le_of_lt_succ (List.mem_range.mp hn))

theorem high_backward (w : Kind) (j q : Nat) (D : Field) (x : Table Rat) :
    value q (highBack w j q D) x =
    collect (active q) fun n => overflowPay w q n x * reset j q D n := by
  let cost := fun t i => (highBack w j q D false t i).eval (x false t i)
  have act (t : Tag) (i : Nat) :
      cost t i = collect (active q) (fun n =>
        x false t i .f * overflow w q n i * reset j q D n) := by
    have eval (p : Rat) : (Price.mk p p 0).eval (x false t i) = x false t i .f * p := by
      simp only [Price.eval]
      grind
    change (Price.mk _ _ _).eval _ = _
    rw [eval,← sum_left]
    exact eq_sum fun n _ => (Rat.mul_assoc ..).symm
  unfold value all
  change collect tags (fun t => collect (active q) (fun i => cost t i)) +
    (collect tags (fun t => collect (active q) (fun i => Price.blank.eval (x true t i))) + 0) = _
  simp only [act,Price.eval_blank,zero_sum,Rat.add_zero]
  rw [sum_swap tags (active q)]
  simp only [sum_swap tags (active q),sum_right]
  rw [sum_swap (active q) (active q)]
  simp only [sum_right]
  rfl

theorem high_exact (w : Kind) (j q : Nat) (x : Table Rat) (D : Field) :
    value q D (high w j q x) = value q (highBack w j q D) x :=
  (high_forward w j q D x).trans (high_backward w j q D x).symm

noncomputable def back (c : Catalog) (u q j : Nat) (D : Field) : Field :=
  let w := kind u j
  plus (highBack w j q D) (ordinaryBack w j q (c w) D)

theorem back_exact (c : Catalog) (u q j : Nat) (D : Field) (x : Table Rat)
    (hx : supported q x) : value q D (step c u q x j) = value q (back c u q j D) x := by
  unfold step back
  rw [value_merge,value_add,ordinary_exact _ _ _ _ _ D hx,high_exact]

theorem sweep_exact (c : Catalog) (u q : Nat) (js : List Nat) (D : Field)
    (x : Table Rat) (hx : supported q x) :
    value q D (js.foldl (step c u q) x) = value q (js.foldr (back c u q) D) x := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih =>
    rw [List.foldl_cons,List.foldr_cons,ih _ (step_supported q c u j x),back_exact _ _ _ _ _ _ hx]
end AggregateDual
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateDual
open A156.RowsClosed.Calendar8 A156.RowsClosed.WindowSound4

noncomputable def cap (t : Tag) (q : Nat) := if t = [] then q else min 6 q

noncomputable def rootPrice (u q : Nat) (c : RootFee) (s : Start) : Price :=
  let r := quoteAt c u q s
  let a := collect (List.range 6) fun i => amount (massDen u q) (paths u q s * r.left i)
  let b := collect (List.range 6) fun i => amount (massDen u q) (paths u q s * surcharge r i)
  ⟨a,a+directWeight u q c s,b⟩

noncomputable def terminal (u q : Nat) (c : RootFee) : Field := fun b t n =>
  if b then Price.blank else
  if n ≤ cap t q then rootPrice u q c ⟨n,t⟩ else Price.blank

theorem root_eval (u q : Nat) (c : RootFee) (s : Start) (y : Cell Rat) :
    (rootPrice u q c s).eval y = directWeight u q c s * y .anyRepair +
      chargeMiss u q s (quoteAt c u q s) y := by
  unfold chargeMiss
  simp only [rootPrice,Price.eval,sum_add,sum_right]
  grind

theorem cut {m q : Nat} (h : m ≤ q) (f : Nat → Rat) :
    collect (active q) (fun i => if i ≤ m then f i else 0) = collect (active m) f := by
  have base : collect (active m) (fun i => if i ≤ m then f i else 0) = collect (active m) f := by
    apply eq_sum
    intro i hi
    rw [if_pos (Nat.le_of_lt_succ (List.mem_range.mp hi))]
  induction q with
  | zero =>
    have e : m = 0 := by omega
    subst m
    exact base
  | succ q ih =>
    by_cases e : m = q+1
    · subst m
      exact base
    have hm : m ≤ q := by omega
    have range : active (q+1) = active q ++ [q+1] := List.range_succ
    rw [range,sum_append,ih hm]
    change _ + ((if q+1 ≤ m then f (q+1) else 0) + 0) = _
    rw [if_neg (by omega : ¬ q+1 ≤ m),Rat.zero_add,Rat.add_zero]

theorem terminal_exact (u q : Nat) (c : RootFee) (x : Table Rat) :
    value q (terminal u q c) x = gross u q c x + roots u q c x := by
  let v := fun s : Start => (rootPrice u q c s).eval (x false s.tag s.n)
  have split : collect (starts q) v = gross u q c x + roots u q c x := by
    unfold gross roots
    simp only [v,root_eval,sum_add]
  rw [← split,starts,sum_flatmap]
  unfold value all
  change collect tags (fun t => collect (active q)
      (fun i => (terminal u q c false t i).eval (x false t i))) +
    (collect tags (fun t => collect (active q)
      (fun i => Price.blank.eval (x true t i))) + 0) = _
  simp only [Price.eval_blank,zero_sum,Rat.add_zero,sum_map]
  apply eq_sum
  intro t _
  change _ = collect (active (cap t q)) (fun n => v ⟨n,t⟩)
  rw [← cut (q:=q) (m:=cap t q) (by unfold cap; split <;> omega)]
  apply eq_sum
  intro i _
  unfold terminal
  by_cases h : i ≤ cap t q
  · simp only [Bool.false_eq_true,if_false,if_pos h,v]
  simp only [Bool.false_eq_true,if_false,if_neg h,Price.eval_blank]

theorem total_le (u q : Nat) (c : RootFee) (x : Table Rat) :
    total u q c x ≤ value q (terminal u q c) x := by
  unfold total
  rw [terminal_exact,Rat.add_le_add_right,Rat.min_def]
  split
  · exact Rat.le_refl
  · exact Rat.le_of_lt (Rat.not_le.mp (by assumption))
end AggregateDual
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

/-! A simultaneous backward recurrence. Prices for different owners are
combined at the only width-dependent step. The common twelve steps each act
on a single sequence of two continuation costs plus the first-bit adjustment. -/
noncomputable section
namespace AggregateDual
open A156.C4 A156.Sampling A156.Tail A156.Accepted
open A156.RowsClosed.Calendar8 A156.RowsClosed.WindowSound4
open AggregateKernel AggregateShift

noncomputable def common := [36,33,30,27,24,21,18,15,12,9,6,3]

noncomputable def before (c : Catalog) (q : Nat) := common.foldl (step c 32 q) initial

theorem common_prefix_of {A : Type} (f g : A → Nat → A) (x₀ : A)
    (same : ∀ x j, j ≠ 0 → f x j = g x j) :
    dates.foldl f x₀ = f (common.foldl g x₀) 0 := by
  have h (js : List Nat) : 0 ∉ js → ∀ x,
      js.foldl f x = js.foldl g x := by
    induction js with
    | nil => intro _ x; rfl
    | cons j js ih =>
      simp only [List.mem_cons,not_or,List.foldl_cons]
      intro hp x
      rw [same x j (Ne.symm hp.1),ih hp.2]
  have he : dates = common ++ [0] := rfl
  simp only [he,List.foldl_append,List.foldl_cons,List.foldl_nil]
  exact congrArg (fun z => f z 0) (h common (by decide +kernel) x₀)

theorem common_prefix (c : Catalog) (q u : Nat) :
    run c u q = step c u q (before c q) 0 := by
  apply common_prefix_of (step c u q) (step c 32 q) initial
  intro x j hj
  have he : kind u j = kind 32 j := by simp [kind,hj]
  unfold step
  rw [he]

theorem folded {A : Type} (f : A → Nat → A) (x : A) (P : A → Prop)
    (h : ∀ y j, P (f y j)) : P (common.foldl f x) := by
  have he : common = [36,33,30,27,24,21,18,15,12,9,6] ++ [3] := rfl
  simp only [he,List.foldl_append,List.foldl_cons,List.foldl_nil]
  exact h _ _

theorem before_supported (c : Catalog) (q : Nat) : supported q (before c q) :=
  folded (step c 32 q) initial (supported q) fun y j => step_supported q c 32 j y

noncomputable def share (u : Owner) : Rat := (u.fullPos:Rat)*outer u
noncomputable def mult (t : Tier) (u : Owner) (q : Nat) : Rat :=
  share u * kernel t u q * (2:Rat)^(5-q)
noncomputable def tailBill (t : Tier) : Rat :=
  (share .u16 * remainder t .u16 + share .u32 * remainder t .u32) +
    share .u64 * remainder t .u64

noncomputable def entry (c : Catalog) (p : RootFee) (t : Tier) (u : Owner) (q : Nat) : Field :=
  let k := max 5 q
  scale (mult t u q) (back c (width u) k 0 (terminal (width u) k p))

abbrev Series := Nat → Field

noncomputable def mix (c : Catalog) (p : RootFee) (t : Tier) : Series := fun q =>
  plus (plus (entry c p t .u16 q) (entry c p t .u32 q)) (entry c p t .u64 q)

noncomputable def propagate (c : Catalog) (j : Nat) (E : Series) : Series := fun q =>
  back c 32 (max 5 q) j (E q)

noncomputable def readout (t : Tier) (E : Series) : Rat :=
  sumRange (fun q => (E q false [0,0,0,0] 0).live) 80 + tailBill t

noncomputable def estimate (c : Catalog) (p : RootFee) (t : Tier) : Rat :=
  readout t (common.foldr (propagate c) (mix c p t))

theorem mult_nn (t : Tier) (u : Owner) (q : Nat) : 0 ≤ mult t u q :=
  Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
    (by cases u <;> decide +kernel : 0 ≤ (u.fullPos:Rat)) (outer_nn u)) (kernel_nn t u q))
    (rat_pow_nonneg (by decide) _)

theorem entry_le (c : Catalog) (p : RootFee) (t : Tier) (u : Owner) (q : Nat) :
    mult t u q * A156.RowsClosed.Calendar8.law c p u (max 5 q) ≤ value (max 5 q) (entry c p t u q) (before c (max 5 q)) := by
  unfold A156.RowsClosed.Calendar8.law entry
  rw [value_scale,← back_exact _ _ _ _ _ _ (before_supported c _),← common_prefix]
  exact Rat.mul_le_mul_of_nonneg_left (total_le ..) (mult_nn ..)

theorem gather_owner (t : Tier) (f : Owner → Nat → Rat) (u : Owner) :
    (u.fullPos:Rat) * classCost t (padded f) u =
      sumRange (fun q => mult t u q * f u (max 5 q)) 80 + share u * remainder t u := by
  unfold classCost padded mult share
  rw [← Rat.mul_assoc, Rat.mul_add, ← sumRange_mul_left]
  apply congrArg (· + _)
  apply sumRange_congr
  intro q _
  simp only [Rat.mul_assoc]

theorem gather_charge (t : Tier) (f : Owner → Nat → Rat) :
    charge t (padded f) =
    sumRange (fun q => (mult t .u16 q * f .u16 (max 5 q) +
        mult t .u32 q * f .u32 (max 5 q)) + mult t .u64 q * f .u64 (max 5 q)) 80 + tailBill t := by
  simp only [charge,gather_owner,sumRange_add,tailBill]
  grind

theorem shared_read (c : Catalog) (q : Nat) (E : Series) :
    (common.foldr (propagate c) E q false [0,0,0,0] 0).live =
      value (max 5 q) (E q) (before c (max 5 q)) := by
  have at_q (js : List Nat) :
      js.foldr (propagate c) E q = js.foldr (back c 32 (max 5 q)) (E q) := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      simp only [List.foldr_cons,propagate,ih]
  unfold before
  rw [sweep_exact _ _ _ _ _ _ (initial_supported _),value_initial,at_q]

theorem estimate_leads (c : Catalog) (p : RootFee) (t : Tier) :
    charge t (padded (A156.RowsClosed.Calendar8.law c p)) ≤ estimate c p t := by
  rw [gather_charge,estimate,readout,Rat.add_le_add_right]
  apply sumRange_le
  intro q _
  rw [shared_read,mix,value_add,value_add]
  have a := entry_le c p t .u16 q
  have b := entry_le c p t .u32 q
  have d := entry_le c p t .u64 q
  grind
end AggregateDual
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateDual
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.WindowSound4 A156.RowsClosed.Window
open A156.RowsClosed.WindowSound1

noncomputable def Price.Above (d e : Price) : Prop :=
  d.live ≤ e.live ∧ d.paid ≤ e.paid ∧ d.first ≤ e.first

noncomputable def Above (q : Nat) (D E : Field) : Prop :=
  ∀ b t, t ∈ tags → ∀ i, i ≤ q → (D b t i).Above (E b t i)

noncomputable def Major (D E : Series) : Prop := ∀ q, q < 80 → Above (max 5 q) (D q) (E q)

theorem Price.Above.refl (a : Price) : Above a a :=
  ⟨Rat.le_refl,Rat.le_refl,Rat.le_refl⟩

theorem Price.Above.trans {a b c : Price} (h : Above a b) (k : Above b c) : Above a c :=
  ⟨Rat.le_trans h.1 k.1,Rat.le_trans h.2.1 k.2.1,Rat.le_trans h.2.2 k.2.2⟩

theorem Price.Above.plus {a b c d : Price} (h : Above a b) (k : Above c d) :
    Above (a.plus c) (b.plus d) :=
  ⟨rat_add_le_add_ws h.1 k.1,rat_add_le_add_ws h.2.1 k.2.1,
    rat_add_le_add_ws h.2.2 k.2.2⟩

theorem Price.Above.scale {a b : Price} {w : Rat} (h : Above a b) (hw : 0 ≤ w) :
    Above (a.scale w) (b.scale w) :=
  ⟨Rat.mul_le_mul_of_nonneg_left h.1 hw,Rat.mul_le_mul_of_nonneg_left h.2.1 hw,
    Rat.mul_le_mul_of_nonneg_left h.2.2 hw⟩

theorem Price.Above.sum {A : Type} {xs : List A} {f g : A → Price}
    (h : ∀ i ∈ xs, Above (f i) (g i)) : Above (Price.sum xs f) (Price.sum xs g) :=
  ⟨mono_sum (fun i hi => (h i hi).1),mono_sum (fun i hi => (h i hi).2.1),
    mono_sum (fun i hi => (h i hi).2.2)⟩

theorem pull_mono {d e : Price} (h : d.Above e) (j q : Nat) (w : Kind)
    (t : Tag) (r : Profile) (f : Line) :
    (pullLine j q (basis w) t r f d).Above (pullLine j q (basis w) t r f e) := by
  have hz : 0 < (released (basis w) q t r f).den := release_pos ..
  have hb := dot_bound hz (Basis.coeff_pos (basis_good w) q r)
  have hw := hb.mul (factor_bound f.amount)
  have hf := Rat.mul_le_mul_of_nonneg_right h.2.2 (first_bound hw j r.first).nonneg
  have h1 : (if f.role = 0 then d.live else d.paid) ≤ if f.role = 0 then e.live else e.paid := by
    split
    · exact h.1
    · exact h.2.1
  exact ⟨rat_add_le_add_ws (Rat.mul_le_mul_of_nonneg_right h1 hw.nonneg) hf,
    rat_add_le_add_ws (Rat.mul_le_mul_of_nonneg_right h.2.1 hw.nonneg) hf,Rat.le_refl⟩

theorem ordinary_mono {q : Nat} {D E : Field} (h : Above q D E) (w : Kind) (j : Nat)
    (rs : List Profile) : Above q (ordinaryBack w j q rs D) (ordinaryBack w j q rs E) := by
  intro b t ht i _
  apply Price.Above.sum
  intro r _
  by_cases hb : b = r.debt
  · simp only [if_pos hb]
    by_cases hi : i = r.i
    · simp only [if_pos hi,takeRow]
      by_cases hu : accept j q r
      · simp only [if_pos hu]
        apply Price.Above.sum
        intro f _
        apply pull_mono
        exact h _ _ (mem_tags_iff.mpr (target_valid (mem_tags_iff.mp ht) _ _)) _ (acc_limit hu)
      rw [if_neg hu,if_neg hu]
      exact .refl _
    rw [if_neg hi,if_neg hi]
    exact .refl _
  rw [if_neg hb,if_neg hb]
  exact .refl _

theorem reset_mono {q : Nat} {D E : Field} (h : Above q D E) (j n : Nat) (hn : n ≤ q) :
    reset j q D n ≤ reset j q E n := by
  have here (b : Bool) := h b [] (by decide +kernel) n hn
  unfold reset
  apply rat_add_le_add_ws (rat_add_le_add_ws (here false).2.1 (here false).2.2)
  split
  · exact Rat.le_refl
  exact Rat.mul_le_mul_of_nonneg_left (rat_add_le_add_ws (here true).2.1 (here true).2.2)
    (factor_bound _).nonneg

theorem high_mono {q : Nat} {D E : Field} (h : Above q D E) (w : Kind) (j : Nat) :
    Above q (highBack w j q D) (highBack w j q E) := by
  intro b t _ i _
  cases b with
  | true => exact .refl _
  | false =>
    have hx : collect (active q) (fun n => overflow w q n i * reset j q D n) ≤
        collect (active q) (fun n => overflow w q n i * reset j q E n) :=
      mono_sum fun n hn => Rat.mul_le_mul_of_nonneg_left
        (reset_mono h j n (Nat.le_of_lt_succ (List.mem_range.mp hn)))
        (overflow_bound w q n i).nonneg
    exact ⟨hx,hx,Rat.le_refl⟩

theorem back_mono {q : Nat} {D E : Field} (h : Above q D E) (c : Catalog) (u j : Nat) :
    Above q (back c u q j D) (back c u q j E) :=
  fun b t ht i hi => (high_mono h _ j b t ht i hi).plus (ordinary_mono h _ j _ b t ht i hi)

theorem Major.refl (E : Series) : Major E E := fun _ _ _ _ _ _ _ => .refl _
theorem Major.trans {D E F : Series} (h : Major D E) (k : Major E F) : Major D F :=
  fun q hq b t ht i hi => (h q hq b t ht i hi).trans (k q hq b t ht i hi)

theorem Major.push {D E : Series} (h : Major D E) (c : Catalog) (j : Nat) :
    Major (propagate c j D) (propagate c j E) :=
  fun q hq => back_mono (h q hq) c 32 j

theorem Major.total {D E : Series} (h : Major D E) (t : Tier) :
    readout t D ≤ readout t E := by
  rw [readout,readout,Rat.add_le_add_right]
  exact sumRange_le fun q hq => (h q hq false [0,0,0,0] (by decide +kernel) 0 (Nat.zero_le _)).1

/-- Only one scalar readout is needed. Each bound on the state may pool
successor tags and use a common majorant for any number of coefficients. -/
theorem envelope {c : Catalog} {p : RootFee} {t : Tier} (E : Nat → Series)
    (h₀ : Major (mix c p t) (E 0))
    (h : ∀ j ∈ common, Major (propagate c j (E (j-3))) (E j)) :
    AggregateKernel.charge t (AggregateShift.padded (A156.RowsClosed.Calendar8.law c p)) ≤
      readout t (E 36) := by
  have aux (k : Nat) (hk : k ≤ 12) :
      Major (((List.range k).reverse.map (fun i => 3*(i+1))).foldr (propagate c) (mix c p t))
        (E (3*k)) := by
    induction k with
    | zero => exact h₀
    | succ k ih =>
      rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
        List.map_cons,List.foldr_cons]
      have hm : 3*(k+1) ∈ common := by
        simp only [common,List.mem_cons,List.not_mem_nil,or_false]
        omega
      exact ((ih (by omega)).push _ _).trans
        (by simpa only [show 3*(k+1)-3 = 3*k by omega] using h _ hm)
  exact Rat.le_trans (estimate_leads c p t) ((aux 12 (Nat.le_refl _)).total t)
end AggregateDual
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateDual
open A156.C4 A156.RowsClosed.Calendar8 A156.C4Gates
open A156.RowsClosed.RootCharge

theorem sufficient (t : Tier) (E : Nat → Series)
    (start : Major (mix Word.verified rootFee t) (E 0))
    (advance : ∀ j ∈ common, Major (propagate Word.verified j (E (j-3))) (E j))
    (finish : readout t (E 36) ≤ t.alloc) :
    A156.G2.Consumer.ExtraBoundAtFullN frozenBooks t.massFloor t.alloc :=
  AggregateCalendar.finish t (Rat.le_trans (envelope E start advance) finish)
end AggregateDual
end

end ShrincsGolfCandidate.M_7bbd2524688565f9

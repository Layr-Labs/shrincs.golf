import ShrincsGolfCandidate.Match.UnsentTab1
import ShrincsGolfCandidate.Match.UnsentBudJoint

/-! The integer checker bounds the geometric moment of two bounded half lists. -/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match

open Shp Cost

/-- More entries, less chance that no pair is accepted. -/
theorem sv_anti {R : Type} [Fintype R] [DecidableEq R] [Nonempty R] {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) {n n' m m' : ℕ} (hn : n ≤ n') (hm : m ≤ m') : sv R y n' m' ≤ sv R y n m := by
  classical
  have pull : ∀ {a a' : ℕ} (h : a ≤ a') (F : (Fin a → R) → ℝ), (𝔼 g : Fin a' → R, F fun i => g (Fin.castLE h i)) = 𝔼 g, F g := fun h F =>
    ex_pull (V := R) (R := R) id (fun a => by simp [filter_eq']) _ (Fin.castLE_injective h) F
  unfold sv
  rw [ex_prod, ex_prod, ← pull hn]
  refine ex_le_ex fun f => ?_
  rw [← pull hm]
  refine ex_le_ex fun g => pow_le_pow_of_le_one (by linarith) (by linarith) ?_
  refine card_le_card_of_injOn (fun p => (Fin.castLE hn p.1, Fin.castLE hm p.2)) (fun p hp => ?_) fun p _ q _ h => ?_
  · simpa using hp
  · exact Prod.ext (Fin.castLE_injective hn (congrArg Prod.fst h)) (Fin.castLE_injective hm (congrArg Prod.snd h))


/-! ### Weighted lazy lists
The weight of a list entry is paid by its parent. In particular a quarter
costs seven, a half six, and an owner one. The independent-list model here
is separate from the comparison with the actual shared guard oracle. -/

namespace Weighted
section
variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
  (π : V → N) (res : ∀ b, N → Fin (2 ^ b)) (w : ℕ → ℕ)

def work : ∀ s : Shp, ℕ → ℕ → Orc N V s → ℕ
  | tip _, _, _, _ => 0
  | join b _ l r, k, T, o =>
    let τ := tauH (eqr (res b)) (vls π res l o.1) (vls π res r o.2) T
    w (k-1) * τ + work l (k-1) ((τ+1)/2) o.1.1 + work r (k-1) (τ/2) o.2.1

open Classical in
noncomputable def moment (z : ℝ) (s : Shp) (k T : ℕ) : ℝ :=
  𝔼 o : Orc N V s, if Goodn π res s o then z ^ work π res w s k T o else 0

def Bound (z : ℝ) (s : Shp) (k : ℕ) (A : List ℕ) : Prop :=
  ∀ j ≤ s.cap, moment π res w z s k j ≤ (A.getD j 0 : ℝ) / S

omit [DecidableEq V] in
theorem tip_bound (z : ℝ) (k r : ℕ) (hr : r ≤ 512) :
    Bound π res w z (.tip r) k t0 := by
  intro j hj
  have : Nonempty (Orc N V (tip r)) := ⟨()⟩
  rw [moment, t0_get j (le_trans hj hr), div_self S_pos.ne']
  simp [Goodn, work]

open Classical in
noncomputable def offered (A : V → Bool) (z : ℝ) (s : Shp) (k : ℕ) : ℝ :=
  𝔼 p : Orc N V s × (Inp N s → V),
    let j := tries A p.2 (lst π res s p.1)
    if Goodn π res s p.1 then z ^ (j + work π res w s k j p.1) else 0

theorem offered_eq [Nonempty V] (A : V → Bool) {x : ℝ}
    (hx : (𝔼 v, if A v then (1 : ℝ) else 0) = x) (z : ℝ) (s : Shp) (k : ℕ) :
    offered π res w A z s k = geo x s.cap fun m => z ^ m * moment π res w z s k m := by
  classical
  have e (o : Orc N V s) :
      (𝔼 f : Inp N s → V,
        if Goodn π res s o then z ^ (tries A f (lst π res s o) +
          work π res w s k (tries A f (lst π res s o)) o) else 0) =
      geo x s.cap fun m => z ^ m * if Goodn π res s o then z ^ work π res w s k m o else 0 := by
    by_cases h : Goodn π res s o
    · simp only [h, if_true]
      rw [ex_tries A hx _ h.nodup fun m => z ^ (m + work π res w s k m o), h.len]
      simp only [pow_add]
    · simp only [h, if_false, mul_zero, geo_zero, Fintype.expect_const]
  rw [offered, ex_prod, expect_congr rfl fun o _ => e o, geo_ex]
  simp only [← mul_expect, moment]

/-- At height k+1 the common rate for the two new lists is z raised to
w k. Subtrees still use z for their own weighted work. -/
theorem join_bound [Nonempty V] {z : ℝ} (hz : 1 ≤ z) (b n k T : ℕ) (l r : Shp)
    (hb : Bal fun v => res b (π v)) (hc : l.cap = r.cap)
    {A B : List ℕ} (a : Mon A) (d : Mon B) (ha : l.cap < A.length) (hd : l.cap < B.length)
    (hA : Bound π res w z l k A) (hB : Bound π res w z r k B) :
    moment π res w z (join b n l r) (k+1) T ≤ rhs (2*l.cap) b (cost (z ^ w k) A B) T := by
  classical
  have z0 : 0 < z := by linarith
  let G := cost (z ^ w k) A B
  have hm := cost_mono (one_le_pow₀ hz : 1 ≤ z ^ w k) a d ha hd
  set gl : ℕ → Orc N V l → ℝ := fun j o => if Goodn π res l o then z ^ work π res w l k j o else 0
  set gr : ℕ → Orc N V r → ℝ := fun j o => if Goodn π res r o then z ^ work π res w r k j o else 0
  have l0 : ∀ j o, 0 ≤ gl j o := fun j o => by simp only [gl]; split_ifs <;> positivity
  have r0 : ∀ j o, 0 ≤ gr j o := fun j o => by simp only [gr]; split_ifs <;> positivity
  set τ : List N → List N → ℕ := fun xs ys => tauH (eqr (res b)) xs ys T
  set X : (Fin l.cap ⊕ Fin l.cap → V) → List N := fun h => List.ofFn fun i => π (h (Sum.inl i))
  set Y : (Fin l.cap ⊕ Fin l.cap → V) → List N := fun h => List.ofFn fun i => π (h (Sum.inr i))
  have hτ : ∀ h, τ (X h) (Y h) ≤ l.cap + l.cap := fun h =>
    (card_filter_le _ _).trans (by simp [X, Y])
  calc moment π res w z (join b n l r) (k+1) T
      = 𝔼 s : Orc N V l × Orc N V r, 𝔼 h : Inp N l ⊕ Inp N r → V,
          if Goodn π res (join b n l r) (spl N V b n l r (s, h))
          then z ^ work π res w (join b n l r) (k+1) T (spl N V b n l r (s, h)) else 0 := by
        rw [moment, ← ex_equiv (spl N V b n l r), ex_prod]
    _ ≤ 𝔼 s : Orc N V l × Orc N V r, 𝔼 h : Fin l.cap ⊕ Fin l.cap → V,
          (z ^ w k) ^ τ (X h) (Y h) * (gl ((τ (X h) (Y h) + 1) / 2) s.1 * gr (τ (X h) (Y h) / 2) s.2) := by
        refine ex_le_ex fun s => ?_
        by_cases hg : Goodn π res l s.1 ∧ Goodn π res r s.2
        · rw [← ex_vals π res b n l r hc s hg.1 hg.2 (fun xs ys =>
            (z ^ w k) ^ τ xs ys * (gl ((τ xs ys + 1) / 2) s.1 * gr (τ xs ys / 2) s.2))]
          refine ex_le_ex fun h => ?_
          simp only [gl, gr, hg.1, hg.2, if_true]
          rw [← pow_add, ← pow_mul, ← pow_add]
          split_ifs
          · refine le_of_eq (congrArg (z ^ ·) ?_)
            simp only [work, Nat.add_sub_cancel]
            rw [add_assoc]; rfl
          · positivity
        · have nz : ∀ h, ¬ Goodn π res (join b n l r) (spl N V b n l r (s, h)) := fun h hh => hg hh.1
          simp only [nz, if_false]
          rw [Finset.expect_const_zero]
          exact expect_nonneg fun h _ => mul_nonneg (by positivity) (mul_nonneg (l0 _ _) (r0 _ _))
    _ = 𝔼 h : Fin l.cap ⊕ Fin l.cap → V, (z ^ w k) ^ τ (X h) (Y h) *
          (moment π res w z l k ((τ (X h) (Y h) + 1) / 2) * moment π res w z r k (τ (X h) (Y h) / 2)) := by
        rw [expect_comm]
        refine expect_congr rfl fun h _ => ?_
        rw [← mul_expect, ex_prod]
        congr 1
        simp only [← mul_expect, ← expect_mul]
        rfl
    _ ≤ 𝔼 h : Fin l.cap ⊕ Fin l.cap → V, G (τ (X h) (Y h)) := by
        refine ex_le_ex fun h => ?_
        have := hτ h
        have a1 := hA ((τ (X h) (Y h) + 1) / 2) (by omega)
        have a2 := hB (τ (X h) (Y h) / 2) (by omega)
        have m1 : 0 ≤ moment π res w z l k ((τ (X h) (Y h) + 1) / 2) := expect_nonneg fun o _ => l0 _ o
        have m2 : 0 ≤ moment π res w z r k (τ (X h) (Y h) / 2) := expect_nonneg fun o _ => r0 _ o
        exact mul_le_mul_of_nonneg_left (mul_le_mul a1 a2 m2 (m1.trans a1)) (by positivity)
    _ = G 0 + ∑ s ∈ range (l.cap + l.cap), pr (fun h => s < τ (X h) (Y h)) * (G (s + 1) - G s) := by
        rw [expect_congr rfl fun h _ => abel G _ _ (hτ h), expect_add_distrib, Fintype.expect_const,
          expect_sum_comm]
        congr 1
        refine sum_congr rfl fun s _ => ?_
        rw [← expect_mul]
        congr 1
        exact expect_congr rfl fun h _ => by congr
    _ ≤ rhs (2*l.cap) b G T := by
        rw [rhs, two_mul]
        refine add_le_add_right (sum_le_sum fun s hs => ?_) _
        have hs' := mem_range.mp hs
        refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (hm s (by omega)))
        exact (pr_mono fun h hh => ((lt_tauH _ _ _ _ _).1 hh).2).trans
          (pr_disc_le π (res b) hb l.cap s T hs'.le)
end
end Weighted

section
variable {V N : Type} [Fintype V] [DecidableEq V] [Fintype N] [DecidableEq N] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)} {Acc : V → Bool}


/-- The tilted sum is independent of the choice of sampling grid. -/
def RootPay (J : Jn) (z : ℝ) (A D : List ℕ) : Prop :=
  let x := (J.B : ℝ) / Tt
  let y := 1 - (1 - x) * z
  J.Good z x y ∧ (J.C < A.length ∧ J.C < D.length) ∧
  x * z / y * (cost z A D 0 + ∑ s ∈ range (2 * J.C),
    sv (Fin (2 ^ J.b)) y ((s + 1) / 2) (s / 2) *
      (cost z A D (s+1) - cost z A D s)) ≤ J.R / S

theorem pay_rt {za zn : ℕ} {J : Jn} {A D : List ℕ}
    (h : rtU za zn J A D = true) {z : ℝ} (hz : 1 ≤ z) (ha : za ≤ z * S) (hn : z * S ≤ zn)
    (mA : Mon A) (mD : Mon D) : RootPay J z A D := by
  have g := J.good (Bool.and_eq_true_iff.1 h).1 hz ha hn rfl rfl
  have anti : ∀ s t, s ≤ t → sv (Fin (2 ^ J.b)) (1 - (1 - (J.B : ℝ) / Tt) * z) ((t + 1) / 2) (t / 2) ≤ sv (Fin (2 ^ J.b)) (1 - (1 - (J.B : ℝ) / Tt) * z) ((s + 1) / 2) (s / 2) :=
    fun s t h => sv_anti g.y0.le g.y1 (by omega) (by omega)
  refine ⟨g, ?_⟩
  exact rtU_ok h hz ha hn rfl rfl mA mD (P := fun s => sv (Fin (2 ^ J.b)) (1 - (1 - (J.B : ℝ) / Tt) * z) ((s + 1) / 2) (s / 2))
    (le_of_eq (by simp [sv, cnt])) anti fun s hs => (sv_le g.y0.le g.y1 _ _ hs (r := ((2 ^ J.b : ℕ) : ℝ)) (by rw [Fintype.card_fin])).trans (le_of_eq rfl)

theorem geo_pay {J : Jn} {A D : List ℕ}
    {z : ℝ} (h : RootPay J z A D) (hz : 1 ≤ z)
    {C L : ℕ} (hC : L ≤ J.C) (mA : Mon A) (mD : Mon D)
    {F : ℕ → ℝ} (hf : ∀ T, 0 ≤ F T)
    (bound : L < A.length → L < D.length → ∀ T,
      F T ≤ rhs (2*L) J.b (cost z A D) T) :
    geo (J.B / (Tt : ℝ)) C (fun T => z ^ T * F T) ≤ J.R / S := by
  obtain ⟨g, ⟨lA,lD⟩,key⟩ := h
  have x0 : (0 : ℝ) ≤ (J.B : ℝ) / Tt := by positivity
  have s1 : ∀ n m, 0 ≤ sv (Fin (2 ^ J.b)) (1 - (1 - (J.B : ℝ) / Tt) * z) n m := fun n m => expect_nonneg fun _ _ => pow_nonneg (by linarith [g.y1]) _
  let y := 1 - (1 - (J.B : ℝ) / Tt) * z
  have scale : 0 ≤ (J.B / (Tt : ℝ)) * z / y :=
    div_nonneg (mul_nonneg x0 (zero_le_one.trans hz)) g.y0.le
  refine (geo_tilt g.x1 hz rfl g.y0 C F hf).trans (le_trans ?_ key)
  apply mul_le_mul_of_nonneg_left _ scale
  refine (geo_mono g.y0.le g.y1 C (fun T _ => bound (by omega) (by omega) T)).trans ?_
  unfold rhs pr2
  rw [geo_lin y _ _ _ _ fun s T => pT (Fin (2 ^ J.b)) ((s+1)/2) (s/2) T]
  apply add_le_add_right
  have hm := cost_mono hz mA mD lA lD
  refine (sum_le_sum (g := fun s => sv (Fin (2 ^ J.b)) y ((s+1)/2) (s/2) *
    (cost z A D (s+1) - cost z A D s)) fun s hs =>
      mul_le_mul_of_nonneg_right (geo_pT g.y1 _ _ _) (sub_nonneg.mpr (hm s
        (lt_of_lt_of_le (mem_range.mp hs) (by omega))))).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun s hs _ =>
    mul_nonneg (s1 _ _) (sub_nonneg.mpr (hm s (mem_range.mp hs)))

theorem geo_rt {za zn : ℕ} {J : Jn} {A D : List ℕ}
    (h : rtU za zn J A D = true) {z : ℝ} (hz : 1 ≤ z) (ha : za ≤ z * S) (hn : z * S ≤ zn)
    {C L : ℕ} (hC : L ≤ J.C) (mA : Mon A) (mD : Mon D)
    {F : ℕ → ℝ} (hf : ∀ T, 0 ≤ F T)
    (bound : L < A.length → L < D.length → ∀ T,
      F T ≤ rhs (2*L) J.b (cost z A D) T) :
    geo (J.B / (Tt : ℝ)) C (fun T => z ^ T * F T) ≤ J.R / S := by
  exact geo_pay (pay_rt h hz ha hn mA mD) hz hC mA mD hf bound

theorem Weighted.offered_rt [Nonempty V] {za zn : ℕ} {J : Jn} {A D : List ℕ}
    (h : rtU za zn J A D = true) {z : ℝ} (hz : 1 ≤ z) (ha : za ≤ z * S) (hn : z * S ≤ zn)
    (hx : (𝔼 v, if Acc v then (1 : ℝ) else 0) = (J.B : ℝ) / Tt)
    {C k : ℕ} {l r : Shp} (hb : Bal fun v => res J.b (π v)) (hc : l.cap = r.cap)
    (hC : l.cap ≤ J.C) (mA : Mon A) (mD : Mon D) {w : ℕ → ℕ} (hw : w k = 1)
    (bA : Weighted.Bound π res w z l k A) (bD : Weighted.Bound π res w z r k D) :
    Weighted.offered π res w Acc z (join J.b C l r) (k+1) ≤ J.R / S := by
  classical
  rw [Weighted.offered_eq _ _ _ _ hx]
  refine geo_rt h hz ha hn hC mA mD (fun T => expect_nonneg fun o _ => by split_ifs <;> positivity) ?_
  intro la ld T
  have e := Weighted.join_bound π res w hz J.b C k T l r hb hc mA mD la ld bA bD
  rwa [hw, pow_one] at e

/-- **The checker is sound**: `A` and `D` bound the moments of the two halves, as `kind_ok` gives them. -/
theorem MoU_rt [Nonempty V] {za zn : ℕ} {J : Jn} {A D : List ℕ} (h : rtU za zn J A D = true) {z : ℝ} (hz : 1 ≤ z) (ha : za ≤ z * S) (hn : z * S ≤ zn)
    (hx : (𝔼 v, if Acc v then (1 : ℝ) else 0) = (J.B : ℝ) / Tt) {C : ℕ} {l r : Shp} (hb : Bal fun v => res J.b (π v)) (hc : l.cap = r.cap) (hC : l.cap ≤ J.C) (mA : Mon A) (mD : Mon D)
    (bA : Bd π res z l A) (bD : Bd π res z r D) : MoU π res Acc z (join J.b C l r) ≤ J.R / S := by
  classical
  rw [MoU_eq _ _ _ hx]
  refine geo_rt h hz ha hn hC mA mD (fun T => expect_nonneg fun o _ => by split_ifs <;> positivity) ?_
  intro la ld T
  exact join_rhs hz mA mD la ld J.b C T l r hb hc le_rfl bA bD
end

theorem errG_nn {κ : ℝ} (h : 0 ≤ κ) : ∀ s : Shp, 0 ≤ errG κ s
  | .tip _ => le_rfl
  | .join b n l r => add_nonneg (add_nonneg (errG_nn h l) (errG_nn h r)) (add_nonneg (pr_nonneg _) (by positivity))
end ShrincsGolfCandidate.Match

namespace ShrincsGolfCandidate.S2769.BudU

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795.Budgets (zSign V)
open ShrincsGolfCandidate.Match (errG)
open ShrincsGolfCandidate.Match.Cost (S S_pos pwL pwL_le Jn rtU Bd Mon Tt)

/-- `TIMES` calls weigh at most `2 ^ 9`. -/
theorem zr_times : zr ^ 2097152 ≤ 2 ^ 9 := by
  rw [zr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast 2 9]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

end ShrincsGolfCandidate.S2769.BudU

namespace ShrincsGolfCandidate.S2769.Signer
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2769.Bud (Weigh charge charge_append entry_cost)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open ShrincsGolfCandidate.Match (Shp tauH eqr vls tries lst)
open ShrincsGolfCandidate.Match.Weighted (work)
open ShrincsGolfCandidate.Match.Shp (Orc Inp)

section
variable (h : Hash) (c : Ctx) (w : ℕ → ℕ)

/-- For work comparisons the two searches need only stop at the same
prefix lengths. In particular the guarded endpoints at zero-bit joins
need not be the model's Merkle endpoints. -/
def Aligned : ∀ t : Tr, ℕ → ℕ → Orc Node Ans (shp t) → Prop
  | .tip _, _, _, _ => True
  | .join b _ l r, k, i, o =>
      (∀ m, ta h c b l r k i m = tauH (eqr (rsd b))
        (vls merkleNodeOf rsd (shp l) o.1) (vls merkleNodeOf rsd (shp r) o.2) m) ∧
      Aligned l (k-1) (2*i) o.1.1 ∧ Aligned r (k-1) (2*i+1) o.2.1

theorem charge_Lz (hc : Bud.One c) (hw : Weigh h c w) :
    ∀ (t : Tr) (k i m : ℕ) (o : Orc Node Ans (shp t)), Aligned h c t k i o →
      charge ((Lz h c t k i m).log h c k i) ≤
        m * w k + work merkleNodeOf rsd w (shp t) k m o
  | .tip r, k, i, m, o, _ => by
    rw [Lz, Lt.log, entry_cost h c w hc hw k i (fun x => x)
      (fun _ => (c.lv k i).1) (fun _ => (c.lv k i).2), List.length_range]
    exact Nat.le_add_right _ _
  | .join b n l r, k, i, m, o, same => by
    obtain ⟨eq,al,ar⟩ := same
    let s := ta h c b l r k i m
    have hl := charge_Lz hc hw l (k-1) (2*i) ((s+1)/2) o.1.1 al
    have hr := charge_Lz hc hw r (k-1) (2*i+1) (s/2) o.2.1 ar
    have split : (s+1)/2 * w (k-1) + s/2 * w (k-1) = w (k-1) * s := by
      rw [← Nat.add_mul, show (s+1)/2 + s/2 = s by omega, Nat.mul_comm]
    rw [Lz, Lt.log, charge_append, charge_append, entry_cost h c w hc hw k i
      (fun _ => 0) Prod.fst Prod.snd]
    refine Nat.add_le_add (Nat.mul_le_mul_right _ (List.length_take_le _ _)) ?_
    refine (Nat.add_le_add hl hr).trans ?_
    have we : work merkleNodeOf rsd w (shp (.join b n l r)) k m o =
        w (k-1) * s + work merkleNodeOf rsd w (shp l) (k-1) ((s+1)/2) o.1.1 +
        work merkleNodeOf rsd w (shp r) (k-1) (s/2) o.2.1 := by
      unfold s
      rw [eq m]
      rfl
    rw [we]
    exact le_of_eq (by unfold s at *; omega)

/-- On a good tree, alignment and agreement on the offered pairs suffice.
The charge includes every repeated finishing step and all refused offers. -/
theorem searchU_weighted (hc : Bud.One c) (hw : Weigh h c w) (A : Judge)
    {b n k : ℕ} {l r : Tr} (wf : WFt (.join b n l r)) (hg : Gd h c (.join b n l r) k 0)
    (o : Orc Node Ans (shp (.join b n l r))) (f : Inp Node (shp (.join b n l r)) → Ans)
    (al : Aligned h c (.join b n l r) k 0 o)
    (ht : tries A (fun p : Node × Node => h (c.ask k 0 0 p.1 p.2)) ((D h c b l r k 0).take n) =
      tries A f (lst merkleNodeOf rsd (shp (.join b n l r)) o)) :
    let T := tries A f (lst merkleNodeOf rsd (shp (.join b n l r)) o)
    compBlocks h (fullU c A (.join b n l r) k) ≤ T +
      work merkleNodeOf rsd w (shp (.join b n l r)) k T o := by
  intro T
  have e := searchU_log h c hc A wf hg
  dsimp only at e
  rw [ht] at e
  refine e.trans (Nat.add_le_add_left ?_ T)
  obtain ⟨eq,al,ar⟩ := al
  let s := ta h c b l r k 0 T
  have hl := charge_Lz h c w hc hw l (k-1) 0 ((s+1)/2) o.1.1 al
  have hr := charge_Lz h c w hc hw r (k-1) 1 (s/2) o.2.1 ar
  have split : (s+1)/2 * w (k-1) + s/2 * w (k-1) = w (k-1) * s := by
    rw [← Nat.add_mul, show (s+1)/2 + s/2 = s by omega, Nat.mul_comm]
  refine (Nat.add_le_add hl hr).trans ?_
  have we : work merkleNodeOf rsd w (shp (.join b n l r)) k T o =
      w (k-1) * s + work merkleNodeOf rsd w (shp l) (k-1) ((s+1)/2) o.1.1 +
      work merkleNodeOf rsd w (shp r) (k-1) (s/2) o.2.1 := by
    unfold s
    rw [eq T]
    rfl
  rw [we]
  exact le_of_eq (by unfold s at *; omega)
end
end ShrincsGolfCandidate.S2769.Signer

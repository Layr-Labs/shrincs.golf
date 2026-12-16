-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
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
The weight of a list entry is paid by its parent. In particular an eighth
costs nine, a quarter seven, a half five, and an owner one. The independent-list model here
is separate from the comparison with the actual shared guard oracle. -/

namespace Weighted
section
variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
  (π : V → N) (res : ∀ b, N → Fin (bins b)) (w : ℕ → ℕ)

def work : ∀ s : Shp, ℕ → ℕ → Orc N V s → ℕ
  | tip _, _, _, _ => 0
  | join b _ l r, k, T, o =>
    let τ := tauH (eqr (res b)) (vls π res l o.1) (vls π res r o.2) T
    w (k-1) * τ + work l (k-1) ((τ+1)/2) o.1.1 + work r (k-1) (τ/2) o.2.1

open Classical in
noncomputable def moment (z : ℝ) (s : Shp) (k T : ℕ) : ℝ :=
  𝔼 o : Orc N V s, if Goodn π res s o then z ^ work π res w s k T o else 0

def Bound (z d : ℝ) (s : Shp) (k : ℕ) (A : List ℕ) : Prop :=
  ∀ j ≤ s.cap, moment π res w z s k j ≤ d * ((A.getD j 0 : ℝ) / S)

omit [DecidableEq V] in
theorem tip_bound (z : ℝ) (k r : ℕ) (hr : r ≤ 512) :
    Bound π res w z 1 (.tip r) k t0 := by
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
    {d e ρ : ℝ} (hd0 : 0 ≤ d) (he0 : 0 ≤ e) (hρ : 1 ≤ ρ)
    (hb : ∀ s < l.cap + l.cap, pr (fun h : Fin l.cap ⊕ Fin l.cap → V =>
      (disc (eqr (res b)) (List.ofFn fun i => π (h (Sum.inl i)))
        (List.ofFn fun i => π (h (Sum.inr i))) s).length < T) ≤ ρ * prM b T s) (hc : l.cap = r.cap)
    {A B : List ℕ} (a : Mon A) (mb : Mon B) (ha : l.cap < A.length) (hd : l.cap < B.length)
    (hA : Bound π res w z d l k A) (hB : Bound π res w z e r k B) :
    moment π res w z (join b n l r) (k+1) T ≤ ρ * (d*e) * rhsM (2*l.cap) b (cost (z ^ w k) A B) T := by
  classical
  have z0 : 0 < z := by linarith
  let G := fun s => (d*e) * cost (z ^ w k) A B s
  have hm := cost_mono (one_le_pow₀ hz : 1 ≤ z ^ w k) a mb ha hd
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
        refine (mul_le_mul_of_nonneg_left (mul_le_mul a1 a2 m2 (m1.trans a1))
          (by positivity : 0 ≤ (z ^ w k) ^ τ (X h) (Y h))).trans (le_of_eq ?_)
        unfold G cost
        ring
    _ = G 0 + ∑ s ∈ range (l.cap + l.cap), pr (fun h => s < τ (X h) (Y h)) * (G (s + 1) - G s) := by
        rw [expect_congr rfl fun h _ => abel G _ _ (hτ h), expect_add_distrib, Fintype.expect_const,
          expect_sum_comm]
        congr 1
        refine sum_congr rfl fun s _ => ?_
        rw [← expect_mul]
        congr 1
        exact expect_congr rfl fun h _ => by congr
    _ ≤ ρ * (d*e) * rhsM (2*l.cap) b (cost (z ^ w k) A B) T := by
        rw [rhsM, two_mul, mul_add, mul_sum]
        refine add_le_add ?_ (sum_le_sum fun s hs => ?_)
        · rw [mul_assoc ρ]
          apply le_mul_of_one_le_left _ hρ
          unfold G cost
          positivity
        have hs' := mem_range.mp hs
        have hp : pr (fun h => s < τ (X h) (Y h)) ≤ ρ * prM b T s :=
          (pr_mono fun h hh => ((lt_tauH _ _ _ _ _).1 hh).2).trans (hb s hs')
        unfold G
        rw [← mul_sub]
        refine (mul_le_mul_of_nonneg_right hp (mul_nonneg (mul_nonneg hd0 he0)
          (sub_nonneg.2 (hm s (by omega))))).trans (le_of_eq ?_)
        ring
end
end Weighted

/-- The uniform survival sum before the likelihood and offer factors. -/
noncomputable def tilted (b E : ℕ) (y : ℝ) (G : ℕ → ℝ) :=
  G 0 + ∑ s ∈ range E, sv (Fin (bins b)) y ((s+1)/2) (s/2) * (G (s+1) - G s)

/-- Tilt first, then charge the bias of all draws together. -/
theorem geo_scaled {x z y d : ℝ} {C E b : ℕ} {F G : ℕ → ℝ}
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hz : 1 ≤ z) (hy : y = 1 - (1 - x) * z)
    (hy0 : 0 < y) (hd : 0 ≤ d) (hf : ∀ T, 0 ≤ F T) (hm : ∀ s < E, G s ≤ G (s+1))
    (h : ∀ T, F T ≤ d * rhsM E b G T) :
    geo x C (fun T => z ^ T * F T) ≤ x * z / y * (d * tilted b E y G) := by
  have y1 : y ≤ 1 := by rw [hy]; nlinarith
  refine (geo_tilt hx1 hz hy hy0 _ _ hf).trans (mul_le_mul_of_nonneg_left ?_
    (div_nonneg (mul_nonneg hx (zero_le_one.trans hz)) hy0.le))
  refine (geo_mono hy0.le y1 C (fun T _ => h T)).trans ?_
  rw [geo_smul]
  apply mul_le_mul_of_nonneg_left _ hd
  unfold rhsM prM tilted
  rw [geo_lin y _ _ _ _ fun s T => pT (Fin (bins b)) ((s+1)/2) (s/2) T]
  exact add_le_add le_rfl (sum_le_sum fun s hs =>
    mul_le_mul_of_nonneg_right (geo_pT y1 _ _ _) (sub_nonneg.mpr (hm s (mem_range.mp hs))))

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
prefix lengths. In particular the guarded endpoints at unit-modulus joins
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

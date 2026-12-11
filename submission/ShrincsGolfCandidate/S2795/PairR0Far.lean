import ShrincsGolfCandidate.S2795.PairR0Tools
import ShrincsGolfCandidate.S2795.PairR1H
/-! Round 0: the value after the round, for a fixed set `U` of signatures in the own groups. `cl` sorts the cells (first owner, leaf) into
0 next owner of `t`, 1 of `t'`, 2 group of `t`, 3 group of `t'`, 4 class `h` of both, 5 only of `t`, 6 only of `t'`, 7 rest. -/
namespace P512S
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm)
open Finset Function
variable {I : Type} [Fintype I] [DecidableEq I] {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]

/-- Exponential family at round 1 for two targets with different groups: `V a b a' b' * t ^ h * v ^ rest`; one more `b` costs at most `k`. -/
structure Fm0 where
  V : ℕ → ℕ → ℕ → ℕ → ℚ
  k : ℚ
  t : ℚ
  v : ℚ
structure Fm0.Ok (q : ℕ) (f : Fm0) : Prop where
  V0 : ∀ a b a' b', a + b + a' + b' ≤ q → 0 ≤ f.V a b a' b'
  k0 : 0 ≤ f.k
  t0 : 0 ≤ f.t
  v0 : 0 ≤ f.v
  c1 : ∀ a b a' b', a + b + a' + b' + 1 ≤ q → f.V a (b + 1) a' b' ≤ f.k * f.V a b a' b'
  c2 : ∀ a b a' b', a + b + a' + b' + 1 ≤ q → f.V a b a' (b' + 1) ≤ f.k * f.V a b a' b'

def fib (cl : A → Fin 8) (j : Fin 8) : Finset A := univ.filter fun a => cl a = j
/-- Signatures of `S` in class `j`. -/
def nc (cl : A → Fin 8) (S : Finset I) (p : I → A) (j : Fin 8) : ℕ := hs S (fib cl j) p

theorem nc_dep (cl : A → Fin 8) (S : Finset I) : Dep S (nc cl S) := fun p p' h => funext fun _ => hs_dep S _ p p' h
theorem nc_sum (cl : A → Fin 8) (S : Finset I) (p : I → A) : nc cl S p 0 + nc cl S p 1 + nc cl S p 2 + nc cl S p 3 + nc cl S p 4 + nc cl S p 5 + nc cl S p 6 + nc cl S p 7 = S.card := by
  have := card_eq_sum_card_fiberwise (s := S) (t := (univ : Finset (Fin 8))) (f := fun i => cl (p i)) fun i _ => by simp
  rw [Fin.sum_univ_eight] at this
  rw [this]; simp [nc, hs, fib]
theorem nc_univ (cl : A → Fin 8) (U : Finset I) (p : I → A) (j : Fin 8) : nc cl univ p j = nc cl U p j + nc cl Uᶜ p j := by
  unfold nc; rw [← hs_union disjoint_compl_right, union_compl]
/-- Product of class weights. -/
theorem nc_prod (cl : A → Fin 8) (w : Fin 8 → ℚ) (S : Finset I) (p : I → A) : ∏ i ∈ S, w (cl (p i)) = w 0 ^ nc cl S p 0 * w 1 ^ nc cl S p 1 * w 2 ^ nc cl S p 2 *
    w 3 ^ nc cl S p 3 * w 4 ^ nc cl S p 4 * w 5 ^ nc cl S p 5 * w 6 ^ nc cl S p 6 * w 7 ^ nc cl S p 7 := by
  rw [← prod_fiberwise_of_maps_to (s := S) (t := (univ : Finset (Fin 8))) (g := fun i => cl (p i)) (fun i _ => mem_univ _), Fin.prod_univ_eight]
  have e : ∀ j, ∏ i ∈ S with cl (p i) = j, w (cl (p i)) = w j ^ nc cl S p j := fun j => by
    rw [prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2], prod_const]; simp [nc, hs, fib]
  simp only [e]

/-- Own signatures: the hits of `t` and `t'` range over `K`. -/
theorem splitK {U : Finset I} {c : (I → A) → ℚ} (hc : Dep U c) {a : (I → A) → ℕ × ℕ} (ha : Dep U a) {K : Finset (ℕ × ℕ)} (hK : ∀ p, c p ≠ 0 → a p ∈ K)
    {R : ℕ × ℕ → (I → A) → ℚ} (hR : ∀ k, Dep Uᶜ (R k)) : umean (I → A) (fun p => c p * R (a p) p) =
      ∑ k ∈ K, umean (I → A) (fun p => if a p = k then c p else 0) * umean (I → A) (R k) := by
  have e : ∀ p, c p * R (a p) p = ∑ k ∈ K, (if a p = k then c p else 0) * R k p := fun p => by
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq]
    by_cases h : c p = 0
    · simp [h]
    · rw [if_pos (hK p h)]
  rw [umean_congr e, umean_sum]
  exact sum_congr rfl fun k _ => indep (fun p p' h => by simp only [ha p p' h, hc p p' h]) (hR k) disjoint_compl_right

/-- **One table with one closed coordinate** (relations M and P2 at round 1). -/
theorem diagX {q : ℕ} (hI : Fintype.card I = q) {cl : A → Fin 8} {E : Finset A} (hE : ∀ a ∈ E, cl a ≠ 0 ∧ cl a ≠ 1) {U : Finset I} {c X : (I → A) → ℚ} (c0 : ∀ p, 0 ≤ c p) (hc : Dep U c)
    (hU : ∀ p, c p ≠ 0 → nc cl U p 2 = 0) {K : Finset (ℕ × ℕ)} (hK : ∀ p, c p ≠ 0 → (nc cl U p 0, nc cl U p 1) ∈ K) (hN : ∀ k ∈ K, k.1 + k.2 ≤ U.card)
    {G : ℕ → ℕ → ℕ → ℕ → ℚ} {κ : ℚ} (k0 : 0 ≤ κ) (G0 : ∀ x z b h, x + z + b + h ≤ q → 0 ≤ G x z b h) (Gc : ∀ x z b h, x + z + b + h + 1 ≤ q → G x z b (h + 1) ≤ κ * G x z b h)
    (hX : ∀ p, c p ≠ 0 → X p ≤ G (nc cl univ p 0) (nc cl univ p 1) (nc cl univ p 2) (nc cl univ p 5)) {J : ℕ × ℕ → ℚ}
    (hJ : ∀ k ∈ K, umean (I → A) (fun p => if (nc cl U p 0, nc cl U p 1) = k then c p * κ ^ nc cl U p 5 else 0) ≤ J k) :
    umean (I → A) (fun p => c p * (inC E Uᶜ p * X p)) ≤ ∑ k ∈ K, J k * tri (q - U.card) ((fib cl 2 ∩ E).card / Fintype.card A) ((fib cl 5 ∩ E).card / Fintype.card A)
      (((E.card : ℚ) - (fib cl 2 ∩ E).card - (fib cl 5 ∩ E).card) / Fintype.card A) (G k.1 k.2) := by
  have cU : Uᶜ.card = q - U.card := by rw [card_compl, hI]
  have cq : U.card ≤ q := hI ▸ card_le_univ _
  have up : ∀ x z b h i, x + z + b + h + i ≤ q → G x z b (h + i) ≤ κ ^ i * G x z b h := fun x z b h i => by
    induction i with
    | zero => intro _; simp
    | succ i ih => intro hq; calc _ ≤ κ * G x z b (h + i) := Gc x z b (h + i) (by omega)
        _ ≤ κ * (κ ^ i * G x z b h) := mul_le_mul_of_nonneg_left (ih (by omega)) k0
        _ = _ := by ring
  have inE : ∀ (p : I → A) j, (∀ i ∈ Uᶜ, p i ∈ E) → nc cl Uᶜ p j = hs Uᶜ (fib cl j ∩ E) p := fun p j h => by
    unfold nc hs; congr 1; exact filter_congr fun i hi => by simp [h i hi]
  have S := splitK (U := U) (c := fun p => c p * κ ^ nc cl U p 5) (a := fun p => (nc cl U p 0, nc cl U p 1)) (fun p p' h => by simp only [hc p p' h, nc_dep cl U p p' h])
    (fun p p' h => by simp only [nc_dep cl U p p' h]) (K := K) (fun p h => hK p (left_ne_zero_of_mul h)) (R := fun k p => inC E Uᶜ p * G k.1 k.2 (hs Uᶜ (fib cl 2 ∩ E) p) (hs Uᶜ (fib cl 5 ∩ E) p))
    (fun k p p' h => by simp only [inC_dep E Uᶜ p p' h, hs_dep Uᶜ _ p p' h])
  refine le_trans (umean_mono fun p => ?_) (S.le.trans (sum_le_sum fun k hk => ?_))
  · by_cases cp : c p = 0
    · simp [cp]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (c0 p)
    rw [mul_left_comm]
    refine inC_le fun h => ?_
    have z0 : nc cl Uᶜ p 0 = 0 := hs_none h (disjoint_left.mpr fun a ha h' => (hE a ha).1 (mem_filter.mp h').2)
    have z1 : nc cl Uᶜ p 1 = 0 := hs_none h (disjoint_left.mpr fun a ha h' => (hE a ha).2 (mem_filter.mp h').2)
    have s1 := nc_sum cl U p
    have s2 := nc_sum cl Uᶜ p
    have hx := hX p cp
    rw [nc_univ cl U, nc_univ cl U, nc_univ cl U, nc_univ cl U, z0, z1, hU p cp, add_zero, add_zero, zero_add, add_comm (nc cl U p 5)] at hx
    refine hx.trans ((up _ _ _ _ _ (by omega)).trans_eq ?_)
    rw [inE p 2 h, inE p 5 h]
  · rw [mean_E inter_subset_right inter_subset_right (disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right inter_subset_left
      (by rw [disjoint_left]; intro a h1 h2; have := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2; exact absurd this (by decide)))) Uᶜ (G k.1 k.2), cU]
    refine mul_le_mul_of_nonneg_right (hJ k hk) ?_
    have := hN k hk
    have e1 : (fib cl 2 ∩ E).card + (fib cl 5 ∩ E).card ≤ E.card := by
      rw [← card_union_of_disjoint]
      · exact card_le_card (union_subset inter_subset_right inter_subset_right)
      · rw [disjoint_left]; intro a h1 h2; have := (mem_filter.mp (mem_inter.mp h1).1).2.symm.trans (mem_filter.mp (mem_inter.mp h2).1).2; exact absurd this (by decide)
    have e2 : ((fib cl 2 ∩ E).card : ℚ) + (fib cl 5 ∩ E).card ≤ E.card := by exact_mod_cast e1
    exact tri_nn (by positivity) (by positivity) (div_nonneg (by linarith) (by positivity)) fun j i h => G0 _ _ _ _ (by omega)

/-! ### Different groups at round 1 -/
/-- Weight of an own signature by class, for a family and for the product table. -/
def wF (f : Fm0) : Fin 8 → ℚ := ![1, 1, f.k, f.k, f.t, f.t, f.t, f.v]
def wP (kb kh : ℚ) : Fin 8 → ℚ := ![1, 1, kb, kb, kh ^ 2, kh, kh, 1]
/-- Mean of a family over `R` signatures outside the own groups: of `D` cells, `b` for each group, `τ` in class `h`, `ν` in the rest. -/
def fmV (f : Fm0) (D b τ ν : ℚ) (x z R : ℕ) : ℚ := tri R (b / D) (b / D) ((τ * f.t + ν * f.v) / D) fun j k => f.V x j z k

theorem fib_dis (cl : A → Fin 8) {i j : Fin 8} (h : i ≠ j) (E : Finset A) : Disjoint (fib cl i ∩ E) (fib cl j ∩ E) := by
  rw [disjoint_left]; intro a h1 h2
  exact h ((mem_filter.mp (mem_inter.mp h1).1).2.symm.trans (mem_filter.mp (mem_inter.mp h2).1).2)

/-- Sum of class weights over the cells of `E`. -/
theorem sumE (cl : A → Fin 8) (E : Finset A) (w : Fin 8 → ℚ) : ∑ a ∈ E, w (cl a) = ∑ j, ((fib cl j ∩ E).card : ℚ) * w j := by
  rw [← sum_fiberwise_of_maps_to (t := (univ : Finset (Fin 8))) (g := cl) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2], sum_const, nsmul_eq_mul]
  congr 3; ext a; simp [fib, and_comm]

theorem Fm0.add {q : ℕ} {f : Fm0} (h : f.Ok q) {a b a' b' : ℕ} (i j : ℕ) (hq : a + (b + i) + a' + (b' + j) ≤ q) : f.V a (b + i) a' (b' + j) ≤ f.k ^ (i + j) * f.V a b a' b' := by
  have k0 := h.k0
  have e1 : ∀ j, a + (b + i) + a' + (b' + j) ≤ q → f.V a (b + i) a' (b' + j) ≤ f.k ^ j * f.V a (b + i) a' b' := fun j => by
    induction j with
    | zero => intro _; simp
    | succ j ih => intro hq; calc _ ≤ f.k * f.V a (b + i) a' (b' + j) := h.c2 _ _ _ _ (by omega)
        _ ≤ f.k * (f.k ^ j * f.V a (b + i) a' b') := mul_le_mul_of_nonneg_left (ih (by omega)) k0
        _ = _ := by ring
  have e2 : ∀ i, a + (b + i) + a' + b' ≤ q → f.V a (b + i) a' b' ≤ f.k ^ i * f.V a b a' b' := fun i => by
    induction i with
    | zero => intro _; simp
    | succ i ih => intro hq; calc _ ≤ f.k * f.V a (b + i) a' b' := h.c1 _ _ _ _ (by omega)
        _ ≤ f.k * (f.k ^ i * f.V a b a' b') := mul_le_mul_of_nonneg_left (ih (by omega)) k0
        _ = _ := by ring
  calc _ ≤ f.k ^ j * f.V a (b + i) a' b' := e1 j hq
    _ ≤ f.k ^ j * (f.k ^ i * f.V a b a' b') := mul_le_mul_of_nonneg_left (e2 i (by omega)) (by positivity)
    _ = _ := by ring

/-- **Two targets that are in different groups after round 0.** -/
theorem farX {q : ℕ} (hI : Fintype.card I = q) {cl : A → Fin 8} {E : Finset A} (hE : ∀ a ∈ E, cl a ≠ 0 ∧ cl a ≠ 1) {b cc h o : ℚ} (e2 : ((fib cl 2 ∩ E).card : ℚ) = b)
    (e3 : ((fib cl 3 ∩ E).card : ℚ) = b) (e4 : ((fib cl 4 ∩ E).card : ℚ) = cc) (e5 : ((fib cl 5 ∩ E).card : ℚ) = h) (e6 : ((fib cl 6 ∩ E).card : ℚ) = h)
    (e7 : ((fib cl 7 ∩ E).card : ℚ) = o) (o0 : 0 < o) {U : Finset I} {c X : (I → A) → ℚ} (c0 : ∀ p, 0 ≤ c p) (hc : Dep U c)
    {K : Finset (ℕ × ℕ)} (hK : ∀ p, c p ≠ 0 → (nc cl U p 0, nc cl U p 1) ∈ K) (hN : ∀ k ∈ K, k.1 + k.2 ≤ U.card)
    {fs : List Fm0} {P : Tab} {kb kh : ℚ} (hf : ∀ f ∈ fs, f.Ok q) (hb : YClo q kb P) (hh : HClo q kh P)
    (hX : ∀ p, c p ≠ 0 → X p ≤ (fs.map fun f => f.V (nc cl univ p 0) (nc cl univ p 2) (nc cl univ p 1) (nc cl univ p 3) * f.t ^ (nc cl univ p 4 + nc cl univ p 5 + nc cl univ p 6) *
        f.v ^ nc cl univ p 7).sum +
      P (nc cl univ p 0) (nc cl univ p 2) (nc cl univ p 5 + nc cl univ p 4) * P (nc cl univ p 1) (nc cl univ p 3) (nc cl univ p 6 + nc cl univ p 4))
    {J : Fm0 → ℕ × ℕ → ℚ} {JP : ℕ × ℕ → ℚ}
    (hJ : ∀ f ∈ fs, ∀ k ∈ K, umean (I → A) (fun p => if (nc cl U p 0, nc cl U p 1) = k then c p * ∏ i ∈ U, wF f (cl (p i)) else 0) ≤ J f k)
    (hJP : ∀ k ∈ K, umean (I → A) (fun p => if (nc cl U p 0, nc cl U p 1) = k then c p * ∏ i ∈ U, wP kb kh (cl (p i)) else 0) ≤ JP k) :
    umean (I → A) (fun p => c p * (inC E Uᶜ p * X p)) ≤ (fs.map fun f => ∑ k ∈ K, J f k * fmV f (Fintype.card A) b (cc + 2 * h) o k.1 k.2 (q - U.card)).sum +
      ∑ k ∈ K, JP k * prV (P k.1) (P k.2) (Fintype.card A) (2 * b + 2 * h + o) b h cc (q - U.card) := by
  have cU : Uᶜ.card = q - U.card := by rw [card_compl, hI]
  have cq : U.card ≤ q := hI ▸ card_le_univ _
  have b0 : 0 ≤ b := e2 ▸ Nat.cast_nonneg _
  have h0 : 0 ≤ h := e5 ▸ Nat.cast_nonneg _
  have cc0 : 0 ≤ cc := e4 ▸ Nat.cast_nonneg _
  have kb0 : 0 ≤ kb := zero_le_one.trans hb.k1
  have kh0 : 0 ≤ kh := zero_le_one.trans hh.k1
  have e0 : fib cl 0 ∩ E = ∅ := by ext a; simp only [fib, mem_inter, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]; exact fun h1 h2 => (hE a h2).1 h1
  have e1 : fib cl 1 ∩ E = ∅ := by ext a; simp only [fib, mem_inter, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]; exact fun h1 h2 => (hE a h2).2 h1
  have inE : ∀ (p : I → A) j, (∀ i ∈ Uᶜ, p i ∈ E) → nc cl Uᶜ p j = hs Uᶜ (fib cl j ∩ E) p := fun p j h => by
    unfold nc hs; congr 1; exact filter_congr fun i hi => by simp [h i hi]
  have z0 : ∀ p : I → A, (∀ i ∈ Uᶜ, p i ∈ E) → nc cl Uᶜ p 0 = 0 := fun p h => by rw [inE p 0 h, e0, hs_empty]
  have z1 : ∀ p : I → A, (∀ i ∈ Uᶜ, p i ∈ E) → nc cl Uᶜ p 1 = 0 := fun p h => by rw [inE p 1 h, e1, hs_empty]
  have S := fun (w : Fin 8 → ℚ) (R : ℕ × ℕ → (I → A) → ℚ) (hR : ∀ k, Dep Uᶜ (R k)) => splitK (U := U) (c := fun p => c p * ∏ i ∈ U, w (cl (p i))) (a := fun p => (nc cl U p 0, nc cl U p 1))
    (fun p p' h => congrArg₂ (· * ·) (hc p p' h) (w_dep (fun a => w (cl a)) U p p' h)) (fun p p' h => by simp only [nc_dep cl U p p' h]) (K := K) (fun p h => hK p (left_ne_zero_of_mul h)) hR
  -- the value splits into own signatures and the others
  let RF : Fm0 → ℕ × ℕ → (I → A) → ℚ := fun f k p => (∏ i ∈ Uᶜ, if p i ∈ E then ![1, 1, 1, 1, f.t, f.t, f.t, f.v] (cl (p i)) else 0) *
    f.V k.1 (hs Uᶜ (fib cl 2 ∩ E) p) k.2 (hs Uᶜ (fib cl 3 ∩ E) p)
  let RP : ℕ × ℕ → (I → A) → ℚ := fun k p => inC E Uᶜ p * (P k.1 (hs Uᶜ (fib cl 2 ∩ E) p) (hs Uᶜ (fib cl 5 ∩ E) p + hs Uᶜ (fib cl 4 ∩ E) p) *
    P k.2 (hs Uᶜ (fib cl 3 ∩ E) p) (hs Uᶜ (fib cl 6 ∩ E) p + hs Uᶜ (fib cl 4 ∩ E) p))
  have main : ∀ p, c p * (inC E Uᶜ p * X p) ≤ (fs.map fun f => (c p * ∏ i ∈ U, wF f (cl (p i))) * RF f (nc cl U p 0, nc cl U p 1) p).sum +
      (c p * ∏ i ∈ U, wP kb kh (cl (p i))) * RP (nc cl U p 0, nc cl U p 1) p := fun p => by
    by_cases cp : c p = 0
    · simp [cp]
    have r : (fs.map fun f => (c p * ∏ i ∈ U, wF f (cl (p i))) * RF f (nc cl U p 0, nc cl U p 1) p).sum + (c p * ∏ i ∈ U, wP kb kh (cl (p i))) * RP (nc cl U p 0, nc cl U p 1) p =
        c p * ((fs.map fun f => (∏ i ∈ U, wF f (cl (p i))) * RF f (nc cl U p 0, nc cl U p 1) p).sum + (∏ i ∈ U, wP kb kh (cl (p i))) * RP (nc cl U p 0, nc cl U p 1) p) := by
      rw [mul_add, ← List.sum_map_mul_left]; simp only [mul_assoc]
    rw [r]
    refine mul_le_mul_of_nonneg_left ?_ (c0 p)
    rw [inC_eq]
    split_ifs with hp
    swap
    · rw [zero_mul]
      push Not at hp
      obtain ⟨i, hi, hp⟩ := hp
      have a1 : ∀ f, RF f (nc cl U p 0, nc cl U p 1) p = 0 := fun f => by simp only [RF]; rw [prod_eq_zero hi (if_neg hp), zero_mul]
      have a2 : RP (nc cl U p 0, nc cl U p 1) p = 0 := by simp only [RP]; rw [inC, prod_eq_zero hi (if_neg hp), zero_mul]
      simp [a1, a2]
    rw [one_mul]
    refine (hX p cp).trans ?_
    have s1 := nc_sum cl U p
    have s2 := nc_sum cl Uᶜ p
    have t0 := z0 p hp
    have t1 := z1 p hp
    simp only [nc_univ cl U, t0, t1, add_zero]
    refine add_le_add (List.sum_le_sum fun f hfm => ?_) ?_
    · have ok := hf f hfm
      have k0 := ok.k0; have t0' := ok.t0; have v0 := ok.v0
      have c1 := Fm0.add ok (a := nc cl U p 0) (b := nc cl Uᶜ p 2) (a' := nc cl U p 1) (b' := nc cl Uᶜ p 3) (nc cl U p 2) (nc cl U p 3) (by omega)
      have pr : (∏ i ∈ Uᶜ, if p i ∈ E then ![1, 1, 1, 1, f.t, f.t, f.t, f.v] (cl (p i)) else 0) = f.t ^ (nc cl Uᶜ p 4 + nc cl Uᶜ p 5 + nc cl Uᶜ p 6) * f.v ^ nc cl Uᶜ p 7 := by
        rw [prod_congr rfl fun i hi => if_pos (hp i hi), nc_prod cl ![1, 1, 1, 1, f.t, f.t, f.t, f.v]]
        simp [pow_add]
      simp only [RF, pr, ← inE p _ hp]
      rw [nc_prod cl (wF f)]
      rw [add_comm (nc cl Uᶜ p 2), add_comm (nc cl Uᶜ p 3)] at c1
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c1 (by positivity)) (by positivity)).trans_eq ?_
      simp [wF, pow_add]; ring
    · have side : ∀ a b j i' j', a + (b + j) + (i' + j') ≤ q → P a (b + j) (i' + j') ≤ kb ^ j * kh ^ j' * P a b i' := fun a b j i' j' hq => bh_add hb hh j j' hq
      have v1 := side (nc cl U p 0) (nc cl Uᶜ p 2) (nc cl U p 2) (nc cl Uᶜ p 5 + nc cl Uᶜ p 4) (nc cl U p 5 + nc cl U p 4) (by omega)
      have v2 := side (nc cl U p 1) (nc cl Uᶜ p 3) (nc cl U p 3) (nc cl Uᶜ p 6 + nc cl Uᶜ p 4) (nc cl U p 6 + nc cl U p 4) (by omega)
      have n2 : 0 ≤ P (nc cl U p 1) (nc cl Uᶜ p 3 + nc cl U p 3) (nc cl Uᶜ p 6 + nc cl Uᶜ p 4 + (nc cl U p 6 + nc cl U p 4)) := hb.nn _ _ _ (by omega)
      have n1 : 0 ≤ P (nc cl U p 0) (nc cl Uᶜ p 2 + nc cl U p 2) (nc cl Uᶜ p 5 + nc cl Uᶜ p 4 + (nc cl U p 5 + nc cl U p 4)) := hb.nn _ _ _ (by omega)
      have v := mul_le_mul v1 v2 n2 (n1.trans v1)
      simp only [RP]
      rw [inC_eq, if_pos hp, one_mul, nc_prod cl (wP kb kh), ← inE p _ hp, ← inE p _ hp, ← inE p _ hp, ← inE p _ hp, ← inE p _ hp]
      refine le_trans (le_of_eq ?_) (v.trans_eq ?_)
      · congr 2 <;> omega
      · simp [wP, pow_add]; ring
  have D0 : (0 : ℚ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  refine (umean_mono main).trans ?_
  rw [umean_add]
  refine add_le_add (mean_list fs (F := fun f p => (c p * ∏ i ∈ U, wF f (cl (p i))) * RF f (nc cl U p 0, nc cl U p 1) p) fun f hfm => ?_) ?_
  · have ok := hf f hfm
    have t0' := ok.t0; have v0 := ok.v0
    rw [S (wF f) (RF f) fun k p p' h => congrArg₂ (· * ·) (w_dep (fun a => if a ∈ E then ![1, 1, 1, 1, f.t, f.t, f.t, f.v] (cl a) else 0) Uᶜ p p' h) (by simp only [hs_dep Uᶜ _ p p' h])]
    refine sum_le_sum fun k hk => ?_
    have m : umean (I → A) (RF f k) = fmV f (Fintype.card A) b (cc + 2 * h) o k.1 k.2 (q - U.card) := by
      simp only [RF]
      rw [mean_tri (fib_dis cl (by decide) E) (fun a => if a ∈ E then ![1, 1, 1, 1, f.t, f.t, f.t, f.v] (cl a) else 0) Uᶜ fun j i => f.V k.1 j k.2 i, cU]
      have g : ∀ j : Fin 8, ∑ a ∈ fib cl j ∩ E, (if a ∈ E then ![1, 1, 1, 1, f.t, f.t, f.t, f.v] (cl a) else 0) = (fib cl j ∩ E).card * ![1, 1, 1, 1, f.t, f.t, f.t, f.v] j := fun j => by
        rw [sum_congr rfl fun a ha => by rw [if_pos (mem_inter.mp ha).2, (mem_filter.mp (mem_inter.mp ha).1).2], sum_const, nsmul_eq_mul]
      have tot := sum_add_sum_compl (fib cl 2 ∩ E ∪ fib cl 3 ∩ E) fun a => if a ∈ E then ![1, 1, 1, 1, f.t, f.t, f.t, f.v] (cl a) else 0
      have al : (∑ a, if a ∈ E then ![1, 1, 1, 1, f.t, f.t, f.t, f.v] (cl a) else 0) = ∑ a ∈ E, ![1, 1, 1, 1, f.t, f.t, f.t, f.v] (cl a) := by rw [sum_ite_mem, univ_inter]
      rw [sum_union (fib_dis cl (by decide) E), al, sumE, Fin.sum_univ_eight, g, g, e0, e1, e2, e3, e4, e5, e6, e7] at tot
      rw [g, g, e2, e3]
      unfold fmV
      simp at tot ⊢
      congr 2
      linarith
    rw [m]
    refine mul_le_mul_of_nonneg_right (hJ f hfm k hk) ?_
    have := hN k hk
    exact tri_nn (by positivity) (by positivity) (by positivity) fun j i h => ok.V0 _ _ _ _ (by omega)
  · rw [S (wP kb kh) RP fun k p p' h => by simp only [RP, inC_dep E Uᶜ p p' h, hs_dep Uᶜ _ p p' h]]
    refine sum_le_sum fun k hk => ?_
    have kq := hN k hk
    have inc : ∀ x, x + Uᶜ.card ≤ q → Inc Uᶜ.card (P x) := fun x hx => ⟨fun b h hq => hb.nn _ _ _ (by omega), fun b h b' h' h1 h2 hq => y_mono hb.toYOk x h1 h2 (by omega)⟩
    have cE : ((E \ (fib cl 4 ∩ E)).card : ℚ) = 2 * b + 2 * h + o := by
      have t := sumE cl E fun _ => 1
      rw [Fin.sum_univ_eight, e0, e1, e2, e3, e4, e5, e6, e7] at t
      simp only [sum_const, nsmul_eq_mul, mul_one, card_empty, Nat.cast_zero, zero_add] at t
      rw [card_sdiff_of_subset inter_subset_right, Nat.cast_sub (card_le_card inter_subset_right), e4, t]; ring
    have sub : ∀ j : Fin 8, j ≠ 4 → fib cl j ∩ E ⊆ E \ (fib cl 4 ∩ E) := fun j hj a ha => mem_sdiff.mpr ⟨(mem_inter.mp ha).2, fun h' => disjoint_left.mp (fib_dis cl hj E) ha h'⟩
    have m : umean (I → A) (RP k) ≤ prV (P k.1) (P k.2) (Fintype.card A) (2 * b + 2 * h + o) b h cc (q - U.card) := by
      have := restP (C := fib cl 4 ∩ E) (E := E) inter_subset_right (sub 2 (by decide)) (sub 5 (by decide)) (sub 3 (by decide)) (sub 6 (by decide)) (fib_dis cl (by decide) E) (fib_dis cl (by decide) E)
        (disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨fib_dis cl (by decide) E, fib_dis cl (by decide) E⟩, disjoint_union_right.mpr ⟨fib_dis cl (by decide) E, fib_dis cl (by decide) E⟩⟩)
        (card_pos.mp (by have : (0 : ℚ) < (E \ (fib cl 4 ∩ E)).card := by rw [cE]; positivity
                         exact_mod_cast this)) Uᶜ (inc k.1 (by omega)) (inc k.2 (by omega)) (by exact_mod_cast e3.trans e2.symm) (by exact_mod_cast e6.trans e5.symm)
      rwa [cE, e2, e5, e4, cU] at this
    have j0 : 0 ≤ umean (I → A) (fun p => if (nc cl U p 0, nc cl U p 1) = k then c p * ∏ i ∈ U, wP kb kh (cl (p i)) else 0) := umean_nonneg fun p => by
      split_ifs
      · refine mul_nonneg (c0 p) (prod_nonneg fun i _ => ?_)
        generalize cl (p i) = j
        fin_cases j <;> simp [wP] <;> positivity
      · exact le_rfl
    have m0 : 0 ≤ umean (I → A) (RP k) := umean_nonneg fun p => by
      have a := nc_sum cl Uᶜ p
      simp only [RP]
      rw [inC_eq]; split_ifs with hp
      · rw [← inE p _ hp, ← inE p _ hp, ← inE p _ hp, ← inE p _ hp, ← inE p _ hp, one_mul]
        exact mul_nonneg (hb.nn _ _ _ (by omega)) (hb.nn _ _ _ (by omega))
      · simp
    exact mul_le_mul (hJP k hk) m m0 (j0.trans (hJP k hk))
end P512S

-- SPDX-License-Identifier: Apache-2.0
import Mathlib
set_option autoImplicit false
section
section ExtractedSearchProb
open Finset BigOperators
namespace ShrincsGolfCandidate.Match
open Classical in
noncomputable def pr {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℝ := 𝔼 ω,if P ω then (1 : ℝ) else 0
lemma ind_le {P Q : Prop} {_ : Decidable P} {_ : Decidable Q} (h : P→ Q) :
    (if P then (1 : ℝ) else 0) ≤ if Q then 1 else 0:=by
  by_cases hp : P
  · rw [if_pos hp,if_pos (h hp)]
  · rw [if_neg hp]; split_ifs <;> norm_num
section basic
variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
lemma ex_le_ex {f g : Ω → ℝ} (h : ∀ ω,f ω ≤ g ω) : 𝔼 ω,f ω ≤ 𝔼 ω,g ω :=
  expect_le_expect fun ω _=>h ω
lemma pr_nonneg (P : Ω → Prop) : 0 ≤ pr P:=by
 classical
 exact expect_nonneg fun _ _=>by split_ifs <;> norm_num
lemma pr_mono {P Q : Ω → Prop} (h : ∀ ω,P ω → Q ω) : pr P ≤ pr Q:=by
  classical
  refine ex_le_ex fun ω => ?_
  by_cases hp : P ω
  · simp [hp,h ω hp]
  · simp only [hp,if_false]; split_ifs <;> norm_num
lemma pr_le_one [Nonempty Ω] (P : Ω → Prop) : pr P ≤ 1:=by
 classical
 calc pr P ≤ 𝔼 _ω : Ω, (1 : ℝ) := ex_le_ex fun ω => by split_ifs <;> norm_num
   _=1:=by simp
lemma pr_card (P : Ω → Prop) [DecidablePred P] : pr P = #{ω | P ω} / Fintype.card Ω := by
  classical
  rw [pr,Fintype.expect_eq_sum_div_card,← sum_boole]
  congr 1
  exact sum_congr rfl fun _ _=>by congr
lemma pr_or (P Q : Ω → Prop) : pr (fun ω => P ω ∨ Q ω) ≤ pr P + pr Q:=by
 classical
 unfold pr
 rw [← expect_add_distrib]
 refine ex_le_ex fun ω => ?_
 by_cases hp : P ω <;> by_cases hq : Q ω <;> simp [hp,hq]
lemma pr_exists {ι : Type*} (s : Finset ι) (P : ι → Ω → Prop) (ε : ℝ) (h : ∀ i ∈ s,pr (P i) ≤ ε) :
    pr (fun ω => ∃ i ∈ s,P i ω) ≤ #s * ε := by
  classical
  calc pr (fun ω => ∃ i ∈ s, P i ω) ≤ 𝔼 ω, ∑ i ∈ s, if P i ω then (1 : ℝ) else 0 := by
        refine ex_le_ex fun ω => ?_
        split_ifs with hp
        · obtain ⟨i,hi,hp⟩:=hp
          calc (1 : ℝ) = if P i ω then (1 : ℝ) else 0 := by simp [hp]
            _ ≤ _:=single_le_sum (f:=fun i=>if P i ω then (1 : ℝ) else 0)
              (fun i _=>by split_ifs <;> norm_num) hi
        · exact sum_nonneg fun i _=>by split_ifs <;> norm_num
    _ = ∑ i ∈ s,pr (P i):=by rw [expect_sum_comm]; rfl
    _ ≤ _:=by rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ h
lemma pr_congr {P Q : Ω → Prop} (h : ∀ ω,P ω ↔ Q ω) : pr P=pr Q :=
  le_antisymm (pr_mono fun ω => (h ω).1) (pr_mono fun ω => (h ω).2)
lemma ex_prod (f : Ω × Ω' → ℝ) : 𝔼 p, f p = 𝔼 a, 𝔼 b, f (a, b) := by
 rw [← univ_product_univ,expect_product]
lemma ex_equiv (e : Ω ≃ Ω') (f : Ω' → ℝ) : 𝔼 a, f (e a) = 𝔼 b, f b :=
 Fintype.expect_equiv e _ _ fun _=>rfl
lemma pr_equiv (e : Ω ≃ Ω') (P : Ω' → Prop) : pr (fun a => P (e a)) = pr P := by
 classical
 exact ex_equiv e fun b=>if P b then (1 : ℝ) else 0
lemma ex_le_const [Nonempty Ω] {f : Ω → ℝ} {c : ℝ} (h : ∀ a,f a ≤ c) : 𝔼 a,f a ≤ c :=
  expect_le univ_nonempty fun a _=>h a
lemma pr_prod_le [Nonempty Ω] (P : Ω × Ω' → Prop) (ε : ℝ) (h : ∀ a, pr (fun b => P (a, b)) ≤ ε) :
  pr P ≤ ε := by
 classical
 unfold pr
 rw [ex_prod]
 exact ex_le_const h
lemma ex_fst [Nonempty Ω'] (f : Ω → ℝ) : 𝔼 p : Ω × Ω',f p.1 = 𝔼 a,f a:=by
 rw [ex_prod]; simp
lemma ex_snd [Nonempty Ω] (f : Ω' → ℝ) : 𝔼 p : Ω × Ω', f p.2 = 𝔼 a, f a := by
 rw [ex_prod]; simp
lemma pr_fst [Nonempty Ω'] (P : Ω → Prop) : pr (fun p : Ω × Ω' => P p.1) = pr P := by
 classical
 exact ex_fst fun a=>if P a then (1 : ℝ) else 0
lemma pr_snd [Nonempty Ω] (P : Ω' → Prop) : pr (fun p : Ω × Ω' => P p.2) = pr P := by
 classical
 exact ex_snd fun a=>if P a then (1 : ℝ) else 0
lemma ex_fibre (π : Ω → Ω') [DecidableEq Ω'] (q : ℕ) (hq : ∀ b,#{a | π a=b}=q) [Nonempty Ω]
    (f : Ω' → ℝ) : 𝔼 a, f (π a) = 𝔼 b, f b := by
  have hc : Fintype.card Ω = Fintype.card Ω' * q := by
    rw [← card_univ,card_eq_sum_card_fiberwise (f := π) (t:=univ) (fun _ _=>mem_univ _)]
    simp [hq]
  have h0 : (Fintype.card Ω : ℝ) ≠ 0:=by exact_mod_cast Fintype.card_ne_zero
  rw [hc,Nat.cast_mul] at h0
  have hs : ∑ a,f (π a)=q * ∑ b,f b:=by
    rw [← sum_fiberwise (s:=univ) (g := π) (f:=fun a=>f (π a)),mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_congr rfl (g := fun _ => f b) (fun a ha => by rw [(mem_filter.1 ha).2]), sum_const, hq,
      nsmul_eq_mul]
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,hs,hc,Nat.cast_mul,
    mul_comm (Fintype.card Ω' : ℝ), mul_div_mul_left _ _ (right_ne_zero_of_mul h0)]
end basic
def Bal {V R : Type*} [Fintype V] [Fintype R] [DecidableEq R] (res : V→ R) : Prop :=
  ∀ r,#{v | res v=r} * Fintype.card R=Fintype.card V
section lists
variable {V R γ : Type*} [Fintype V] [Fintype R] [Fintype γ] [DecidableEq R] [DecidableEq V]
  [DecidableEq γ]
lemma ex_pull [Nonempty V] (res : V→ R) (hb : Bal res) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → γ) (he : Function.Injective e) (F : (ι → R)→ ℝ) :
    𝔼 h : γ → V,F (fun i=>res (h (e i))) = 𝔼 f,F f:=by
  classical
  obtain ⟨v0⟩ := ‹Nonempty V›
  have hR : 0 < Fintype.card R:=Fintype.card_pos_iff.2 ⟨res v0⟩
  set q:=Fintype.card V / Fintype.card R
  have hf : ∀ r,#{v | res v=r}=q:=fun r=>by
    show _=Fintype.card V / Fintype.card R
    rw [← hb r,Nat.mul_div_cancel _ hR]
  have : Nonempty (γ → V):=⟨fun _=>v0⟩
  refine ex_fibre (fun h : γ → V=>fun i=>res (h (e i)))
    (∏ x : γ,if x ∈ univ.image e then q else Fintype.card V) (fun f => ?_) F
  have : ({h : γ → V | (fun i=>res (h (e i)))=f} : Finset (γ → V)) =
      Fintype.piFinset fun x=>{v | ∀ i,e i=x→ res v=f i}:=by
    ext h
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset,funext_iff]
    exact ⟨fun H x i hx=>by rw [← hx]; exact H i,fun H i=>H (e i) i rfl⟩
  rw [this,Fintype.card_piFinset]
  refine prod_congr rfl fun x _ => ?_
  split_ifs with hx
  · obtain ⟨i,_,rfl⟩:=mem_image.1 hx
    rw [← hf (f i)]
    congr 1; ext v
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun H=>H i rfl,fun H j hj=>by rw [he hj]; exact H⟩
  · rw [← card_univ]
    congr 1; ext v
    simp only [mem_filter,mem_univ,true_and,iff_true]
    exact fun i hi=>absurd (mem_image.2 ⟨i,mem_univ _,hi⟩) hx
lemma pr_coord [Nonempty V] (a : γ) (φ : (γ → V)→ V) (G : (γ → V)→ Prop)
   (hφ : ∀ h v,φ (Function.update h a v) = φ h) (hG : ∀ h v,G (Function.update h a v) ↔ G h) :
   pr (fun h=>h a = φ h∧G h)=pr G / Fintype.card V:=by
 classical
 have hV : (Fintype.card V : ℝ) ≠ 0:=by exact_mod_cast Fintype.card_ne_zero
 have key : ∀ F : (γ → V)→ ℝ,𝔼 h,F h = 𝔼 h,𝔼 v,F (Function.update h a v):=by
   intro F
   rw [expect_comm]
   have e : ∀ v,𝔼 h : γ → V,F (Function.update h a v)
       = (∑ h with h a=v,F h) / Fintype.card (γ → V) * Fintype.card V:=by
     intro v
     rw [Fintype.expect_eq_sum_div_card,div_mul_eq_mul_div]
     congr 1
     rw [← sum_fiberwise_of_maps_to (s:=univ) (t:={h : γ → V | h a=v})
       (g:=fun h=>Function.update h a v) (by simp),sum_mul]
     refine sum_congr rfl fun h hh => ?_
     have hh' : h a = v := (mem_filter.1 hh).2
     rw [sum_congr rfl (g := fun _ => F h) (fun k hk => by rw [(mem_filter.1 hk).2]), sum_const,
       nsmul_eq_mul,mul_comm]
     congr 2
     rw [← card_univ]
     refine card_nbij' (fun k => k a) (fun u => Function.update h a u) (by simp) ?_ ?_
       (fun u _=>by simp)
     · intro u _; simp [← hh']
     · intro k hk
       have:=(mem_filter.1 hk).2
       rw [← this]; simp
   rw [Fintype.expect_eq_sum_div_card (fun v => 𝔼 h : γ → V,_),sum_congr rfl fun v _=>e v,
     ← sum_mul,mul_div_assoc,div_self hV,mul_one,← sum_div,
     sum_fiberwise (s:=univ) (g:=fun h : γ → V=>h a) (f:=F),Fintype.expect_eq_sum_div_card]
 unfold pr
 rw [key,expect_div]
 refine expect_congr rfl fun h _ => ?_
 simp only [Function.update_self,hφ,hG]
 by_cases hg : G h
 · simp only [hg,and_true,if_true]
   rw [Fintype.expect_eq_sum_div_card]; simp
 · simp [hg]
end lists
end ShrincsGolfCandidate.Match
end ExtractedSearchProb
section ExtractedSearchChernoff
open Finset BigOperators
namespace ShrincsGolfCandidate.Match
noncomputable def ex (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ range (n + 1),x ^ k / k.factorial
lemma ex_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ex n x :=
  sum_nonneg fun _ _=>by positivity
lemma ex_mono (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : ex n x ≤ ex n y :=
  sum_le_sum fun k _=>by gcongr
lemma ex_zero (n : ℕ) : ex n 0=1:=by
 unfold ex; rw [sum_range_succ']; simp
lemma ex_add_le (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : ex n (x + y) ≤ ex n x * ex n y:=by
  unfold ex
  have h1 : ∀ k ∈ range (n + 1),(x + y) ^ k / (k.factorial : ℝ)
      = ∑ p ∈ antidiagonal k,(x ^ p.1 / p.1.factorial) * (y ^ p.2 / p.2.factorial):=by
    intro k _
    rw [add_pow,← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (f:=fun i j=>x ^ i * y ^ j * (k.choose i : ℝ)) k,sum_div]
    refine sum_congr rfl fun p hp => ?_
    have hp' := HasAntidiagonal.mem_antidiagonal.1 hp
    have : (k.choose p.1 : ℝ)=k.factorial / (p.1.factorial * p.2.factorial):=by
      rw [← hp',Nat.cast_add_choose]
    rw [this]; field_simp
  rw [sum_congr rfl h1,sum_mul_sum,← sum_product',← sum_biUnion]
  · refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro p hp
    simp only [mem_biUnion,mem_range,HasAntidiagonal.mem_antidiagonal,mem_product] at hp ⊢
    obtain ⟨a,ha,hb⟩:=hp
    omega
  · intro i _ j _ hij
    refine disjoint_left.2 fun p hp hq=>hij ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp hq
    omega
lemma ex_sum_le (n : ℕ) {R : Type*} (s : Finset R) (y : R→ ℝ) (hy : ∀ r,0 ≤ y r) :
    ex n (∑ r ∈ s,y r) ≤ ∏ r ∈ s,ex n (y r):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [ex_zero]
  | insert a s ha ih =>
    rw [sum_insert ha,prod_insert ha]
    exact (ex_add_le n (hy a) (sum_nonneg fun _ _=>hy _)).trans
      (mul_le_mul_of_nonneg_left ih (ex_nonneg n (hy a)))
variable {R : Type*} [Fintype R] [DecidableEq R]
def wt (z : ℝ) {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → R) (g : κ → R) : ℝ :=
  ∏ i,∏ j,if f i=g j then z else 1
noncomputable def Zs (R : Type*) [Fintype R] [DecidableEq R] (z : ℝ) (n m : ℕ) : ℝ :=
 ∑ g : Fin m→ R,∑ f : Fin n→ R,wt z f g
lemma Zs_eq (z : ℝ) (n m : ℕ) :
  Zs R z n m = ∑ g : Fin m→ R,(∑ r,∏ j,if r=g j then z else 1) ^ n:=by
 unfold Zs wt
 refine sum_congr rfl fun g _ => ?_
 rw [Fintype.sum_pow (fun r => ∏ j,if r=g j then z else 1) n]
noncomputable def phi (z μ : ℝ) (n m : ℕ) : ℝ :=
 ∑ k ∈ range (n + 1),μ ^ k / k.factorial * ex m (μ * z ^ k)
theorem gen_le (z μ : ℝ) (hz : 0 ≤ z) (hμ : 0 ≤ μ) (n m : ℕ) :
   ∑ m' ∈ range (m + 1), ∑ n' ∈ range (n + 1),
     μ ^ m' / m'.factorial * (μ ^ n' / n'.factorial) * Zs R z n' m'
     ≤ phi z μ n m ^ Fintype.card R:=by
 have hy : ∀ (m' : ℕ) (g : Fin m' → R) (r : R), 0 ≤ ∏ j, (if r = g j then z else 1) :=
   fun m' g r => prod_nonneg fun j _ => by split_ifs <;> positivity
 have h1 : ∀ m' ∈ range (m + 1), ∑ n' ∈ range (n + 1),
     μ ^ m' / m'.factorial * (μ ^ n' / n'.factorial) * Zs R z n' m'
     ≤ μ ^ m' / m'.factorial * ∑ k ∈ Fintype.piFinset fun _ : R => range (n + 1),
       (∏ r, μ ^ k r / (k r).factorial) * (∑ r, z ^ k r) ^ m' := by
   intro m' _
   have e1 : ∑ n' ∈ range (n + 1), μ ^ m' / m'.factorial * (μ ^ n' / n'.factorial) * Zs R z n' m'
       = μ ^ m' / m'.factorial * ∑ g : Fin m' → R,
         ex n (∑ r,μ * ∏ j,if r=g j then z else 1):=by
     unfold ex
     rw [sum_comm,mul_sum]
     refine sum_congr rfl fun n' _ => ?_
     rw [Zs_eq,mul_assoc,mul_sum]
     congr 1
     refine sum_congr rfl fun g _ => ?_
     rw [← mul_sum,mul_pow]; ring
   rw [e1]
   refine mul_le_mul_of_nonneg_left ?_ (by positivity)
   have e2 : ∀ k : R → ℕ, (∑ r, z ^ k r) ^ m' = ∑ g : Fin m' → R, ∏ j, z ^ k (g j) :=
     fun k=>Fintype.sum_pow (fun r=>z ^ k r) m'
   simp_rw [e2,mul_sum]
   rw [sum_comm]
   refine sum_le_sum fun g _ => ?_
   refine (ex_sum_le n univ _ fun r => mul_nonneg hμ (hy m' g r)).trans (le_of_eq ?_)
   unfold ex
   rw [prod_univ_sum]
   refine sum_congr rfl fun k _ => ?_
   have : ∏ j,z ^ k (g j) = ∏ r,(∏ j,if r=g j then z else 1) ^ k r:=by
     simp_rw [← prod_pow]
     rw [prod_comm]
     refine prod_congr rfl fun j _ => ?_
     rw [prod_eq_single (g j)]
     · simp
     · intro r _ hr; simp [hr]
     · simp
   rw [this,← prod_mul_distrib]
   refine prod_congr rfl fun r _ => ?_
   rw [mul_pow]; ring
 refine (sum_le_sum h1).trans ?_
 simp_rw [mul_sum]
 rw [sum_comm]
 have : phi z μ n m ^ Fintype.card R = ∑ k ∈ Fintype.piFinset fun _ : R=>range (n + 1),
     ∏ r,(μ ^ k r / (k r).factorial * ex m (μ * z ^ k r)):=by
   rw [← prod_univ_sum (fun _ : R=>range (n + 1))
     (fun _ k => μ ^ k / (k.factorial : ℝ) * ex m (μ * z ^ k)),prod_const,card_univ]; rfl
 rw [this]
 refine sum_le_sum fun k _ => ?_
 rw [prod_mul_distrib]
 have e3 : ∑ m' ∈ range (m + 1), μ ^ m' / (m'.factorial : ℝ) *
     ((∏ r,μ ^ k r / ((k r).factorial : ℝ)) * (∑ r,z ^ k r) ^ m')
     = (∏ r,μ ^ k r / ((k r).factorial : ℝ)) * ex m (∑ r,μ * z ^ k r):=by
   unfold ex
   rw [mul_sum]
   refine sum_congr rfl fun m' _ => ?_
   rw [← mul_sum,mul_pow]; ring
 rw [e3]
 exact mul_le_mul_of_nonneg_left (ex_sum_le m univ _ fun r => by positivity)
   (prod_nonneg fun r _=>by positivity)
lemma Zs_anti (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) {n n' m m' : ℕ} (hn : n' ≤ n) (hm : m' ≤ m) :
    Zs R z n m ≤ (Fintype.card R : ℝ) ^ (n - n') * (Fintype.card R : ℝ) ^ (m - m') * Zs R z n' m' := by
  have w0 : ∀ (P : Prop) [Decidable P],(0 : ℝ) ≤ if P then z else 1:=fun P _=>by
    split_ifs <;> positivity
  have w1 : ∀ (P : Prop) [Decidable P],(if P then z else 1) ≤ (1 : ℝ):=fun P _=>by
    split_ifs <;> simp [hz1]
  have stepn : ∀ a b,Zs R z (a + 1) b ≤ Fintype.card R * Zs R z a b:=by
    intro a b
    rw [Zs_eq,Zs_eq,mul_sum]
    refine sum_le_sum fun g _ => ?_
    rw [pow_succ,mul_comm]
    refine mul_le_mul_of_nonneg_right ?_
      (pow_nonneg (sum_nonneg fun r _=>prod_nonneg fun j _=>w0 _) _)
    calc _ ≤ ∑ _r : R, (1 : ℝ) := sum_le_sum fun r _ => prod_le_one (fun j _ => w0 _) fun j _ => w1 _
      _=_:=by simp
  have symm : ∀ a b,Zs R z a b=Zs R z b a:=by
    intro a b
    unfold Zs wt
    rw [sum_comm]
    refine sum_congr rfl fun f _=>sum_congr rfl fun g _ => ?_
    rw [prod_comm]
    simp_rw [eq_comm]
  have iter : ∀ d a b,Zs R z (a + d) b ≤ (Fintype.card R : ℝ) ^ d * Zs R z a b:=by
    intro d a b
    induction d with
    | zero=>simp
    | succ d ih =>
      refine (stepn (a + d) b).trans ?_
      rw [pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (by positivity)
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hn
  obtain ⟨e,rfl⟩:=Nat.exists_eq_add_of_le hm
  rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,mul_assoc]
  refine (iter d n' _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [symm, symm n' m']
  exact iter e m' n'
theorem Zs_le (z μ : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hμ : 0 ≤ μ) (n m : ℕ) [Nonempty R] :
   Zs R z n m / (Fintype.card R : ℝ) ^ (n + m)
     * (ex n (Fintype.card R * μ) * ex m (Fintype.card R * μ)) ≤ phi z μ n m ^ Fintype.card R:=by
 refine le_trans ?_ (gen_le z μ hz hμ n m)
 have hc : (0 : ℝ) < Fintype.card R:=by exact_mod_cast Fintype.card_pos
 rw [mul_comm (ex n _)]
 unfold ex
 rw [sum_mul_sum,mul_sum]
 refine sum_le_sum fun m' hm => ?_
 rw [mul_sum]
 refine sum_le_sum fun n' hn => ?_
 rw [mem_range] at hm hn
 have h:=Zs_anti (R:=R) z hz hz1 (Nat.lt_succ_iff.1 hn) (Nat.lt_succ_iff.1 hm)
 set c : ℝ := (Fintype.card R : ℝ)
 have hp : c ^ (n + m) = c ^ (n - n') * c ^ (m - m') * (c ^ n' * c ^ m') := by
   rw [← pow_add,← pow_add,← pow_add]; congr 1; omega
 have h2 : Zs R z n m / c ^ (n + m) * (c ^ n' * c ^ m') ≤ Zs R z n' m' := by
   rw [hp,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
   calc _ ≤ (c ^ (n - n') * c ^ (m - m') * Zs R z n' m') * (c ^ n' * c ^ m') := by gcongr
     _=_:=by ring
 calc _ = μ ^ m' / m'.factorial * (μ ^ n' / n'.factorial) *
       (Zs R z n m / c ^ (n + m) * (c ^ n' * c ^ m')) := by rw [mul_pow, mul_pow]; ring
   _ ≤ _:=mul_le_mul_of_nonneg_left h2 (by positivity)
end ShrincsGolfCandidate.Match
end ExtractedSearchChernoff
section ExtractedSearchNode
open Finset BigOperators
namespace ShrincsGolfCandidate.Match
section
variable {R : Type*} [Fintype R] [DecidableEq R]
def cnt {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → R) (g : κ → R) : ℕ :=
  #{p : ι × κ | f p.1=g p.2}
lemma wt_eq (z : ℝ) {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → R) (g : κ → R) :
    wt z f g=z ^ cnt f g:=by
  unfold wt cnt
  rw [← Fintype.prod_prod_type' (f := fun i j => if f i = g j then z else 1), prod_ite]
  simp
noncomputable def pT (R : Type*) [Fintype R] [DecidableEq R] (n m T : ℕ) : ℝ :=
 pr fun p : (Fin n→ R) × (Fin m→ R)=>cnt p.1 p.2 < T
theorem pT_le [Nonempty R] (z μ : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) (hμ : 0 ≤ μ) (n m T : ℕ) :
   pT R n m (T + 1) * z ^ T * (ex n (Fintype.card R * μ) * ex m (Fintype.card R * μ))
     ≤ phi z μ n m ^ Fintype.card R:=by
 refine le_trans ?_ (Zs_le (R:=R) z μ hz.le hz1 hμ n m)
 refine mul_le_mul_of_nonneg_right ?_
   (mul_nonneg (ex_nonneg _ (by positivity)) (ex_nonneg _ (by positivity)))
 have : Zs R z n m / (Fintype.card R : ℝ) ^ (n + m)
     = 𝔼 p : (Fin n→ R) × (Fin m→ R),wt z p.1 p.2:=by
   rw [Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,sum_comm]
   simp [Zs,pow_add]
 rw [this,pT,pr,expect_mul]
 refine ex_le_ex fun p => ?_
 rw [wt_eq]
 split_ifs with h
 · rw [one_mul]; exact pow_le_pow_of_le_one hz.le hz1 (Nat.lt_succ_iff.1 h)
 · rw [zero_mul]; positivity
theorem pT_one_le [Nonempty R] (n m : ℕ) (hn : n ≤ Fintype.card R) (t : ℝ) (ht1 : t ≤ 1)
   (ht : (1 - 1 / (Fintype.card R : ℝ)) ^ m ≤ t) :
   pT R n m 1 ≤ (t + (1 - t) * (n / Fintype.card R)) ^ n:=by
 classical
 set c : ℝ := (Fintype.card R : ℝ) with hc
 have hc1 : (1 : ℝ) ≤ c:=by
   rw [hc]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card R)
 have hc0 : 0 < c:=by linarith
 have hic : 1 / c ≤ 1:=by rw [div_le_one hc0]; exact hc1
 have ht0 : 0 ≤ t:=(pow_nonneg (by linarith) _).trans ht
 have h1 : ∀ f : Fin n→ R,pr (fun g : Fin m→ R=>cnt f g < 1) ≤ t ^ #(univ.image f):=by
   intro f
   set D:=univ.image f
   have e : ∀ g : Fin m→ R,cnt f g < 1 ↔ g ∈ Fintype.piFinset fun _ : Fin m=>Dᶜ := by
     intro g
     simp only [cnt,Nat.lt_one_iff,card_eq_zero,filter_eq_empty_iff,mem_univ,true_imp_iff,
       Prod.forall,Fintype.mem_piFinset,mem_compl,D,mem_image,not_exists,true_and]
     exact ⟨fun H j i=>H i j,fun H i j=>H j i⟩
   have hD : (#D : ℝ) ≤ c:=by rw [hc]; exact_mod_cast card_le_univ D
   calc pr (fun g : Fin m → R => cnt f g < 1) = (1 - #D / c) ^ m := by
         rw [pr_congr e,pr_card]
         simp only [filter_univ_mem,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,
           Fintype.card_pi,card_compl,Nat.cast_pow]
         rw [← div_pow,Nat.cast_sub (card_le_univ D),← hc,sub_div,div_self hc0.ne']
     _ ≤ ((1 - 1 / c) ^ #D) ^ m:=by
         refine pow_le_pow_left₀ (by rw [sub_nonneg,div_le_one hc0]; exact hD) ?_ m
         have:=one_add_mul_le_pow (a := -(1 / c)) (by linarith) #D
         calc 1 - #D / c = 1 + #D * -(1 / c) := by ring
           _ ≤ _:=this
           _=_:=by ring
     _=((1 - 1 / c) ^ m) ^ #D:=by rw [← pow_mul,← pow_mul,mul_comm]
     _ ≤ t ^ #D:=pow_le_pow_left₀ (pow_nonneg (by linarith) _) ht _
 have h2 : ∀ k ≤ n,𝔼 f : Fin k→ R,t ^ #(univ.image f) ≤ (t + (1 - t) * (n / c)) ^ k:=by
   intro k
   induction k with
   | zero=>intro _; simp
   | succ k ih =>
     intro hk
     have hB : 0 ≤ t + (1 - t) * (n / c):=by
       have : 0 ≤ (1 - t) * (n / c):=mul_nonneg (by linarith) (by positivity)
       linarith
     calc 𝔼 f : Fin (k + 1) → R, t ^ #(univ.image f)
         = 𝔼 p : R × (Fin k→ R),t ^ #(insert p.1 (univ.image p.2)):=by
           rw [← ex_equiv (Fin.consEquiv fun _ : Fin (k + 1)=>R)]
           refine expect_congr rfl fun p _ => ?_
           congr 2
           ext r
           simp [Fin.consEquiv,Fin.exists_fin_succ,eq_comm]
       _ = 𝔼 f : Fin k→ R,𝔼 r : R,t ^ #(insert r (univ.image f)):=by
           rw [ex_prod,expect_comm]
       _ ≤ 𝔼 f : Fin k→ R,t ^ #(univ.image f) * (t + (1 - t) * (n / c)):=by
           refine ex_le_ex fun f => ?_
           set D:=univ.image f
           have hDk : (#D : ℝ) ≤ n:=by
             have : #D ≤ k:=card_image_le.trans (by simp)
             exact_mod_cast this.trans (by omega)
           have : ∀ r,t ^ #(insert r D)=t ^ #D * (t + (1 - t) * if r ∈ D then 1 else 0):=by
             intro r
             by_cases hr : r ∈ D
             · simp [hr]
             · rw [card_insert_of_notMem hr,pow_succ]; simp [hr]
           simp_rw [this]
           rw [← mul_expect,expect_add_distrib,← mul_expect]
           refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht0 _)
           have e2 : 𝔼 r : R,(if r ∈ D then (1 : ℝ) else 0) = #D / c:=by
             rw [Fintype.expect_eq_sum_div_card]; simp [← hc]
           rw [e2]
           simp only [Fintype.expect_const]
           have : (#D : ℝ) / c ≤ n / c:=by gcongr
           nlinarith
       _=(𝔼 f : Fin k→ R,t ^ #(univ.image f)) * (t + (1 - t) * (n / c)):=by rw [expect_mul]
       _ ≤ _:=by
           rw [pow_succ]
           exact mul_le_mul_of_nonneg_right (ih (by omega)) hB
 calc pT R n m 1 = 𝔼 f : Fin n → R, pr (fun g : Fin m → R => cnt f g < 1) := by
       rw [pT,pr,ex_prod]; rfl
   _ ≤ 𝔼 f : Fin n→ R,t ^ #(univ.image f):=ex_le_ex h1
   _ ≤ _:=h2 n le_rfl
end
def Uniq {V γ : Type*} (U : Finset γ) (h : γ → V) (x : γ) : Prop := ∀ y ∈ U,y ≠ x→ h y ≠ h x
instance {V γ : Type*} [DecidableEq V] [DecidableEq γ] (U : Finset γ) (h : γ → V) :
    DecidablePred (Uniq U h):=fun x=>inferInstanceAs (Decidable (∀ y ∈ U,y ≠ x→ h y ≠ h x))
section node
variable {V R γ : Type*} [Fintype V] [Fintype R] [Fintype γ] [DecidableEq R] [DecidableEq V]
  [DecidableEq γ]
def cntS (res : V→ R) (I J : Finset γ) (h : γ → V) : ℕ := #{p ∈ I ×ˢ J | res (h p.1)=res (h p.2)}
lemma pr_cntS_le [Nonempty V] (res : V→ R) (hb : Bal res) (I J : Finset γ) (hd : Disjoint I J)
   {n m T : ℕ} (hn : n ≤ #I) (hm : m ≤ #J) : pr (fun h=>cntS res I J h < T) ≤ pT R n m T:=by
 classical
 obtain ⟨I',hI,cI⟩:=exists_subset_card_eq hn
 obtain ⟨J',hJ,cJ⟩:=exists_subset_card_eq hm
 set e1 : Fin n→ γ := fun i=>((I'.equivFinOfCardEq cI).symm i : γ)
 set e2 : Fin m→ γ := fun i=>((J'.equivFinOfCardEq cJ).symm i : γ)
 have m1 : ∀ i,e1 i ∈ I:=fun i=>hI ((I'.equivFinOfCardEq cI).symm i).2
 have m2 : ∀ i,e2 i ∈ J:=fun i=>hJ ((J'.equivFinOfCardEq cJ).symm i).2
 have i1 : Function.Injective e1:=Subtype.val_injective.comp (Equiv.injective _)
 have i2 : Function.Injective e2:=Subtype.val_injective.comp (Equiv.injective _)
 have he : Function.Injective (Sum.elim e1 e2) :=
   i1.sumElim i2 fun a b hab=>disjoint_left.1 hd (m1 a) (hab ▸ m2 b)
 have key:=ex_pull res hb (Sum.elim e1 e2) he
   (fun f=>if cnt (fun i=>f (Sum.inl i)) (fun j=>f (Sum.inr j)) < T then (1 : ℝ) else 0)
 have e3 : pT R n m T = 𝔼 f : Fin n ⊕ Fin m→ R,
     if cnt (fun i=>f (Sum.inl i)) (fun j=>f (Sum.inr j)) < T then (1 : ℝ) else 0:=by
   rw [pT,← pr_equiv (Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) R),pr]
   refine expect_congr rfl fun f _ => ?_
   simp only [Equiv.sumArrowEquivProdArrow,Equiv.coe_fn_mk]
   congr
 rw [e3,← key]
 refine ex_le_ex fun h => ?_
 have hle : cnt (fun i=>res (h (e1 i))) (fun j=>res (h (e2 j))) ≤ cntS res I J h:=by
   refine card_le_card_of_injOn (fun p=>(e1 p.1,e2 p.2)) ?_ ?_
   · intro p hp
     have:=(mem_filter.1 hp).2
     simp only [coe_filter,Set.mem_setOf_eq,mem_product]
     exact ⟨⟨m1 _,m2 _⟩,this⟩
   · rintro ⟨a,b⟩ _ ⟨a',b'⟩ _ hab
     simp only [Prod.mk.injEq] at hab
     rw [i1 hab.1,i2 hab.2]
 exact ind_le fun H=>hle.trans_lt H
def cntU (res : V→ R) (U I J : Finset γ) (h : γ → V) : ℕ :=
 #{p ∈ I ×ˢ J | Uniq U h p.1∧Uniq U h p.2∧res (h p.1)=res (h p.2)}
lemma pT_anti {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R] {n n' m m' : ℕ} (hn : n' ≤ n)
    (hm : m' ≤ m) (T : ℕ) : pT R n m T ≤ pT R n' m' T := by
  have hb : Bal (id : R→ R):=fun r=>by simp [filter_eq']
  set I : Finset (Fin n ⊕ Fin m):=univ.map .inl
  set J : Finset (Fin n ⊕ Fin m):=univ.map .inr
  have hd : Disjoint I J:=by rw [disjoint_left]; simp [I,J]
  refine le_trans (le_of_eq ?_) (pr_cntS_le (γ := Fin n ⊕ Fin m) (id : R→ R) hb I J hd
    (by simpa [I] using hn) (by simpa [J] using hm))
  rw [pT,← pr_equiv (Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) R)]
  refine pr_congr fun f => ?_
  have : cnt (fun i=>f (Sum.inl i)) (fun j=>f (Sum.inr j))=cntS id I J f:=by
    refine card_bij (fun p _=>(Sum.inl p.1,Sum.inr p.2)) ?_ ?_ ?_
    · intro p hp; simpa [I,J] using (mem_filter.1 hp).2
    · rintro ⟨a,b⟩ _ ⟨a',b'⟩ _ h; simpa using h
    · rintro ⟨u,v⟩ hq
      simp only [I,J,mem_filter,mem_product,mem_map,mem_univ,true_and] at hq
      obtain ⟨⟨⟨a,rfl⟩,⟨b,rfl⟩⟩,e⟩:=hq
      exact ⟨(a,b),by simpa using e,rfl⟩
  rw [← this]; rfl
end node
end ShrincsGolfCandidate.Match
end ExtractedSearchNode
section ExtractedSearchNum
open Finset BigOperators
namespace ShrincsGolfCandidate.Match
namespace Num
def S : ℕ := 2 ^ 160
def D : ℕ := 4096
def expU (x : ℕ) : ℕ → ℕ → ℕ → ℕ
 | 0,_,t=>2 * t
 | f + 1,j,t=>t + expU x f (j + 1) (t * x / (S * (j + 1)) + 1)
def phiU (mn zn g : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
 | 0,_,a,y=>2 * (a * expU y g 0 S / S + 1)
 | f + 1,k,a,y=>(a * expU y g 0 S / S + 1) +
   phiU mn zn g f (k + 1) (a * mn / (D * (k + 1)) + 1) (y * zn / D + 1)
def powU : ℕ → ℕ → ℕ
 | 0,x=>x
 | b + 1,x=>powU b (x * x / S + 1)
def exL (ln : ℕ) : ℕ → ℕ → ℕ → ℕ
 | 0,_,t=>t
 | f + 1,j,t=>t + exL ln f (j + 1) (t * ln / (D * (j + 1)))
def check (b n T mn zn f e : ℕ) : Bool :=
 let L:=exL (2 ^ b * mn) n 0 S
 Nat.ble (powU b (phiU mn zn f f 0 S (S * mn / D + 1)) * S * D ^ T * 2 ^ (e + 10))
  (1023 * zn ^ T * (L * L)) && Nat.ble 1 L && Nat.ble 1 zn && Nat.ble zn D &&
  Nat.ble (2 * mn) ((f + 1) * D)
lemma S_pos : (0 : ℝ) < S:=by norm_num [S]
lemma D_pos : (0 : ℝ) < D:=by norm_num [D]
lemma le_div_succ (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b + 1 : ℕ) : ℝ):=by
 rw [div_le_iff₀ (by exact_mod_cast hb)]
 have : a ≤ (a / b + 1) * b:=by
  have h1:=Nat.div_add_mod a b
  have h2:=Nat.mod_lt a hb
  nlinarith
 exact_mod_cast this
lemma tail_le (a : ℕ → ℝ) (ha : ∀ i,0 ≤ a i) (J : ℕ) (h : ∀ i,J ≤ i→ 2 * a (i + 1) ≤ a i) (M : ℕ) :
   ∑ i ∈ Ico J M,a i ≤ 2 * a J:=by
 rcases le_total M J with hM | hM
 · rw [Ico_eq_empty (by omega),sum_empty]; linarith [ha J]
 · have : ∀ d,∑ i ∈ Ico J (J + d),a i + 2 * a (J + d) ≤ 2 * a J:=by
     intro d
     induction d with
     | zero=>simp
     | succ d ih =>
       rw [← add_assoc,sum_Ico_succ_top (by omega)]
       linarith [h (J + d) (by omega)]
   obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hM
   linarith [this d,ha (J + d)]
lemma half_term {x : ℝ} (hx : 0 ≤ x) {i : ℕ} (h : 2 * x ≤ i + 1) :
    2 * (x ^ (i + 1) / (i + 1).factorial) ≤ x ^ i / i.factorial:=by
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  have : 2 * (x ^ i * x / ((i + 1) * i.factorial))=x ^ i / i.factorial * (2 * x / (i + 1)):=by
    field_simp
  rw [this]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [div_le_one (by positivity)]; exact h
lemma expU_sound (x : ℕ) (X : ℝ) (hX : 0 ≤ X) (hx : X * S ≤ x) (M : ℕ) : ∀ f j t : ℕ,
   X ^ j / j.factorial * S ≤ t→ 2 * X ≤ (j + f : ℕ) + 1→
   (∑ i ∈ Ico j M,X ^ i / i.factorial) * S ≤ expU x f j t:=by
 intro f
 induction f with
 | zero =>
   intro j t ht hj
   have := tail_le (fun i => X ^ i / (i.factorial : ℝ)) (fun i => by positivity) j
     (fun i hi => half_term hX (hj.trans (by push_cast; have : (j : ℝ) ≤ i := by exact_mod_cast hi
                                             linarith))) M
   simp only [expU]; push_cast
   nlinarith [S_pos]
 | succ f ih =>
   intro j t ht hj
   simp only [expU]; push_cast
   rcases le_or_gt M j with hM | hM
   · rw [Ico_eq_empty (by omega),sum_empty,zero_mul]; positivity
   · rw [sum_eq_sum_Ico_succ_bot hM,add_mul]
     refine add_le_add ht (ih (j + 1) _ ?_ (hj.trans (le_of_eq (by push_cast; ring))))
     refine le_trans ?_ (le_div_succ (t * x) (S * (j + 1)) (by unfold S; positivity))
     rw [Nat.factorial_succ,le_div_iff₀ (by push_cast; have:=S_pos; positivity)]
     push_cast
     calc X ^ (j + 1) / ((j + 1) * (j.factorial : ℝ)) * S * (S * (j + 1))
         = (X ^ j / j.factorial * S) * (X * S):=by rw [pow_succ]; field_simp
       _ ≤ t * x:=by have:=S_pos; gcongr
lemma ex_le_expU (x : ℕ) (X : ℝ) (hX : 0 ≤ X) (hx : X * S ≤ x) (m g : ℕ) (hg : 2 * X ≤ g + 1) :
  ex m X * S ≤ expU x g 0 S:=by
 have:=expU_sound x X hX hx (m + 1) g 0 S (by simp) (by simpa using hg)
 rwa [← range_eq_Ico] at this
lemma phiU_sound (mn zn g m M : ℕ) (hz : zn ≤ D) (hg : 2 * ((mn : ℝ) / D) ≤ g + 1) : ∀ f k a y : ℕ,
   ((mn : ℝ) / D) ^ k / k.factorial * S ≤ a→ (mn : ℝ) / D * ((zn : ℝ) / D) ^ k * S ≤ y→
   2 * ((mn : ℝ) / D) ≤ (k + f : ℕ) + 1→
   (∑ i ∈ Ico k M,((mn : ℝ) / D) ^ i / i.factorial * ex m ((mn : ℝ) / D * ((zn : ℝ) / D) ^ i)) * S
     ≤ phiU mn zn g f k a y:=by
 set μ : ℝ := (mn : ℝ) / D
 set z : ℝ := (zn : ℝ) / D
 have hμ : 0 ≤ μ := by positivity
 have hz0 : 0 ≤ z:=by positivity
 have hz1 : z ≤ 1:=by rw [div_le_one D_pos]; exact_mod_cast hz
 have hS:=S_pos
 have term : ∀ k a y : ℕ,μ ^ k / k.factorial * S ≤ a→ μ * z ^ k * S ≤ y→
     μ ^ k / k.factorial * ex m (μ * z ^ k) * S ≤ ((a * expU y g 0 S / S + 1 : ℕ) : ℝ):=by
   intro k a y ha hy
   have h1 := ex_le_expU y (μ * z ^ k) (by positivity) hy m g
     (le_trans (by have : μ * z ^ k ≤ μ := mul_le_of_le_one_right hμ (pow_le_one₀ hz0 hz1)
                   linarith) hg)
   refine le_trans ?_ (le_div_succ _ _ (by unfold S; positivity))
   rw [le_div_iff₀ hS]
   push_cast
   calc _ = (μ ^ k / k.factorial * S) * (ex m (μ * z ^ k) * S) := by ring
     _ ≤ _:=mul_le_mul ha h1 (mul_nonneg (ex_nonneg _ (by positivity)) hS.le) (by positivity)
 intro f
 induction f with
 | zero =>
   intro k a y ha hy hk
   have hE : ∀ i,0 ≤ ex m (μ * z ^ i):=fun i=>ex_nonneg _ (by positivity)
   have:=tail_le (fun i => μ ^ i / (i.factorial : ℝ) * ex m (μ * z ^ i))
     (fun i => mul_nonneg (by positivity) (hE i)) k (fun i hi => by
       have h1:=half_term (i:=i) hμ (hk.trans (by
         push_cast; have : (k : ℝ) ≤ i:=by exact_mod_cast hi
         linarith))
       have h2 : ex m (μ * z ^ (i + 1)) ≤ ex m (μ * z ^ i) := ex_mono m (by positivity)
         (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz0 hz1 (Nat.le_succ i)) hμ)
       calc _ = (2 * (μ ^ (i + 1) / ((i + 1).factorial : ℝ))) * ex m (μ * z ^ (i + 1)) := by ring
         _ ≤ _:=mul_le_mul h1 h2 (hE _) (by positivity)) M
   have t:=term k a y ha hy
   simp only [phiU]; push_cast at t ⊢
   nlinarith
 | succ f ih =>
   intro k a y ha hy hk
   rcases le_or_gt M k with hM | hM
   · rw [Ico_eq_empty (by omega),sum_empty,zero_mul]; positivity
   · rw [sum_eq_sum_Ico_succ_bot hM,add_mul]
     simp only [phiU]
     rw [Nat.cast_add]
     refine add_le_add (term k a y ha hy) (ih (k + 1) _ _ ?_ ?_ (hk.trans (le_of_eq (by push_cast; ring))))
     · refine le_trans ?_ (le_div_succ _ _ (by unfold D; positivity))
       have hD:=D_pos
       rw [Nat.factorial_succ,le_div_iff₀ (by push_cast; positivity)]
       push_cast
       calc μ ^ (k + 1) / ((k + 1) * (k.factorial : ℝ)) * S * (D * (k + 1))
           = (μ ^ k / k.factorial * S) * (μ * D):=by rw [pow_succ]; field_simp
         _=(μ ^ k / k.factorial * S) * mn:=by rw [div_mul_cancel₀ _ hD.ne']
         _ ≤ a * mn:=by gcongr
     · refine le_trans ?_ (le_div_succ _ _ (by unfold D; positivity))
       have hD:=D_pos
       rw [le_div_iff₀ hD]
       push_cast
       calc μ * z ^ (k + 1) * S * D = (μ * z ^ k * S) * (z * D) := by ring
         _=(μ * z ^ k * S) * zn:=by rw [div_mul_cancel₀ _ hD.ne']
         _ ≤ y * zn:=by gcongr
lemma powU_sound : ∀ (b x : ℕ) (X : ℝ),0 ≤ X→ X * S ≤ x→ X ^ 2 ^ b * S ≤ powU b x
 | 0,x,X,_,h=>by simpa [powU] using h
 | b + 1,x,X,h0,h=>by
   have hS:=S_pos
   rw [pow_succ',pow_mul]
   refine powU_sound b _ (X ^ 2) (by positivity) (le_trans ?_ (le_div_succ _ _ (by unfold S; positivity)))
   rw [le_div_iff₀ hS]
   push_cast
   calc X ^ 2 * S * S = (X * S) * (X * S) := by ring
     _ ≤ _:=by gcongr
lemma exL_sound (ln : ℕ) : ∀ f j t : ℕ,(t : ℝ) ≤ ((ln : ℝ) / D) ^ j / j.factorial * S→
   (exL ln f j t : ℝ) ≤ (∑ i ∈ Ico j (j + f + 1),((ln : ℝ) / D) ^ i / i.factorial) * S
 | 0,j,t,h=>by simpa [exL] using h
 | f + 1,j,t,h=>by
   have hD:=D_pos
   rw [sum_eq_sum_Ico_succ_bot (by omega),add_mul]
   simp only [exL]; rw [Nat.cast_add]
   have e : j + (f + 1) + 1=j + 1 + f + 1:=by ring
   rw [e]
   refine add_le_add h (exL_sound ln f (j + 1) _ ?_)
   refine (Nat.cast_div_le).trans ?_
   rw [div_le_iff₀ (by unfold D; positivity),Nat.factorial_succ]
   push_cast
   calc (t : ℝ) * ln ≤ (((ln : ℝ) / D) ^ j / j.factorial * S) * ln := by gcongr
     _=_:=by rw [pow_succ]; field_simp
theorem check_sound (b n T mn zn f e : ℕ) (h : check b n T mn zn f e=true) :
   pT (Fin (2 ^ b)) n n (T + 1) ≤ 1023 / 2 ^ (e + 10):=by
 simp only [check,Bool.and_eq_true,Nat.ble_eq] at h
 obtain ⟨⟨⟨⟨h1,hL⟩,hz⟩,hzD⟩,hf⟩:=h
 have hS:=S_pos
 have hD:=D_pos
 set L:=exL (2 ^ b * mn) n 0 S
 set P:=powU b (phiU mn zn f f 0 S (S * mn / D + 1))
 have hz' : (0 : ℝ) < zn := by exact_mod_cast hz
 have hL' : (0 : ℝ) < L := by exact_mod_cast hL
 set p:=pT (Fin (2 ^ b)) n n (T + 1)
 have hp : 0 ≤ p:=pr_nonneg _
 have hf' : 2 * ((mn : ℝ) / D) ≤ f + 1 := by
   rw [← mul_div_assoc,div_le_iff₀ hD]; exact_mod_cast hf
 have : Nonempty (Fin (2 ^ b)):=⟨⟨0,by positivity⟩⟩
 have main := pT_le (R := Fin (2 ^ b)) ((zn : ℝ) / D) ((mn : ℝ) / D) (by positivity)
   (by rw [div_le_one hD]; exact_mod_cast hzD) (by positivity) n n T
 rw [Fintype.card_fin] at main
 have a1 : phi ((zn : ℝ) / D) ((mn : ℝ) / D) n n * S ≤ phiU mn zn f f 0 S (S * mn / D + 1):=by
   have := phiU_sound mn zn f n (n + 1) hzD hf' f 0 S (S * mn / D + 1) (by simp) (by
     refine le_trans (le_of_eq ?_) (le_div_succ _ _ (by unfold D; positivity))
     push_cast; ring) (by simpa using hf')
   rwa [← range_eq_Ico] at this
 have phi0 : 0 ≤ phi ((zn : ℝ) / D) ((mn : ℝ) / D) n n :=
   sum_nonneg fun k _=>mul_nonneg (by positivity) (ex_nonneg _ (by positivity))
 have a2:=powU_sound b _ _ phi0 a1
 have a3 : (L : ℝ) ≤ ex n (((2 ^ b : ℕ) : ℝ) * ((mn : ℝ) / D)) * S:=by
   have:=exL_sound (2 ^ b * mn) n 0 S (by simp)
   rw [← range_eq_Ico,zero_add] at this
   convert this using 2
   unfold ex
   refine sum_congr rfl fun i _ => ?_
   congr 2
   push_cast; ring
 set E:=ex n (((2 ^ b : ℕ) : ℝ) * ((mn : ℝ) / D))
 have hE : 0 ≤ E:=ex_nonneg _ (by positivity)
 have h1' : (P : ℝ) * S * D ^ T * 2 ^ (e + 10) ≤ 1023 * zn ^ T * (L * L) := by exact_mod_cast h1
 have key : p * 2 ^ (e + 10) * ((zn : ℝ) ^ T * (L * L)) ≤ 1023 * ((zn : ℝ) ^ T * (L * L)):=by
   calc p * 2 ^ (e + 10) * ((zn : ℝ) ^ T * (L * L))
       ≤ p * 2 ^ (e + 10) * ((zn : ℝ) ^ T * ((E * S) * (E * S))):=by gcongr
     _=(p * ((zn : ℝ) / D) ^ T * (E * E)) * (S * S * D ^ T * 2 ^ (e + 10)):=by
         rw [div_pow]; field_simp
     _ ≤ phi ((zn : ℝ) / D) ((mn : ℝ) / D) n n ^ 2 ^ b * (S * S * D ^ T * 2 ^ (e + 10)):=by
         exact mul_le_mul_of_nonneg_right main (by positivity)
     _=(phi ((zn : ℝ) / D) ((mn : ℝ) / D) n n ^ 2 ^ b * S) * (S * D ^ T * 2 ^ (e + 10)):=by ring
     _ ≤ P * (S * D ^ T * 2 ^ (e + 10)):=mul_le_mul_of_nonneg_right a2 (by positivity)
     _=P * S * D ^ T * 2 ^ (e + 10):=by ring
     _ ≤ 1023 * zn ^ T * (L * L):=h1'
     _=_:=by ring
 rw [le_div_iff₀ (by positivity)]
 exact le_of_mul_le_mul_right key (by positivity)
end Num
end ShrincsGolfCandidate.Match
end ExtractedSearchNum
section ExtractedSearchRaw
open Finset BigOperators
namespace ShrincsGolfCandidate.Match
section raw
variable {V R γ : Type*} [Fintype V] [Fintype R] [Fintype γ] [DecidableEq R] [DecidableEq V]
  [DecidableEq γ]
lemma pr_coord_le [Nonempty V] {N : Type*} [DecidableEq N] (π : V→ N) (κ : ℝ)
    (hκ : ∀ y,(#{v | π v=y} : ℝ) ≤ κ * Fintype.card V) (a : γ) (φ : (γ → V)→ N) (G : (γ → V)→ Prop)
    (hφ : ∀ h v,φ (Function.update h a v) = φ h) (hG : ∀ h v,G (Function.update h a v) ↔ G h) :
    pr (fun h => π (h a) = φ h∧G h) ≤ κ * pr G:=by
  classical
  have hV : (0 : ℝ) < Fintype.card V:=by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have e : ∀ h,(π (h a) = φ h∧G h) ↔ ∃ v ∈ (univ : Finset V),h a=v∧(π v = φ h∧G h) :=
    fun h=>⟨fun H=>⟨h a,mem_univ _,rfl,H⟩,fun ⟨v,_,e,H⟩=>by rw [e]; exact H⟩
  have step : ∀ v,pr (fun h : γ → V=>h a=v∧(π v = φ h∧G h))
      = pr (fun h : γ → V => π v = φ h∧G h) / Fintype.card V:=fun v =>
    pr_coord a (fun _=>v) (fun h => π v = φ h∧G h) (fun _ _=>rfl) fun h u=>by rw [hφ,hG]
  calc pr (fun h => π (h a) = φ h ∧ G h)
      ≤ ∑ v,pr (fun h : γ → V=>h a=v∧(π v = φ h∧G h)):=by
        unfold pr
        rw [← expect_sum_comm]
        refine ex_le_ex fun h => ?_
        exact (ind_le (Q:=h a=h a∧(π (h a) = φ h∧G h)) fun H=>⟨rfl,H⟩).trans (single_le_sum
          (f:=fun v => @ite ℝ (h a=v∧(π v = φ h∧G h)) (Classical.propDecidable _) 1 0)
          (fun v _=>by split_ifs <;> norm_num) (mem_univ (h a)))
    _ = 𝔼 h : γ → V,(∑ v,if π v = φ h∧G h then (1 : ℝ) else 0) / Fintype.card V:=by
        rw [sum_congr rfl fun v _=>step v,← expect_div,expect_sum_comm,sum_div]
        refine sum_congr rfl fun v _ => ?_
        congr 1
        exact expect_congr rfl fun h _=>by congr
    _ ≤ 𝔼 h : γ → V,κ * (if G h then (1 : ℝ) else 0):=by
        refine ex_le_ex fun h => ?_
        by_cases hg : G h
        · simp only [hg,and_true,if_true,mul_one]
          rw [div_le_iff₀ hV,sum_boole]
          exact hκ (φ h)
        · simp [hg]
    _ = κ * pr G:=by rw [← mul_expect]; rfl
theorem node_raw [Nonempty V] {N : Type*} [DecidableEq N] (π : V→ N) (κ : ℝ) (hκ : ∀ y,(#{v | π v=y} : ℝ) ≤ κ * Fintype.card V)
    (res : N→ R) (hb : Bal fun v=>res (π v)) (U I J : Finset γ) (hd : Disjoint I J)
    (hI : I ⊆ U) (hJ : J ⊆ U) {n M T : ℕ} (hn : n ≤ #I) (hm : n ≤ #J) (hM : #U ≤ M) (δ : ℝ)
    (d1 : pT R (n - 2) n T ≤ δ) (d2 : pT R (n - 1) (n - 1) T ≤ δ) (d3 : pT R n (n - 2) T ≤ δ) :
    pr (fun h : γ → V=>cntU res U I J (fun x => π (h x)) < T) ≤ pT R n n T
      + (M : ℝ) ^ 2 * (κ * δ)
      + (M : ℝ) ^ 4 * κ ^ 2:=by
  classical
  have hV : (0 : ℝ) < Fintype.card V:=by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have κ0 : 0 ≤ κ := by
    have:=(Nat.cast_nonneg (α := ℝ) _).trans (hκ (π (Classical.arbitrary V)))
    exact nonneg_of_mul_nonneg_left this hV
  set E1 : (γ → V)→ Prop:=fun h=>cntS (fun v=>res (π v)) I J h < T
  set E2 : γ × γ → (γ → V)→ Prop:=fun a h => π (h a.1) = π (h a.2)∧cntS (fun v=>res (π v)) (I \ {a.1,a.2}) (J \ {a.1,a.2}) h < T
  set E3 : (γ × γ) × (γ × γ)→ (γ → V)→ Prop:=fun a h => π (h a.1.1) = π (h a.1.2) ∧ π (h a.2.1) = π (h a.2.2)
  set Q : Finset ((γ × γ) × (γ × γ)):=(U.offDiag ×ˢ U.offDiag).filter
    fun a=>a.1.1 ≠ a.2.1∧a.1.1 ≠ a.2.2
  have cover : ∀ h : γ → V,cntU res U I J (fun x => π (h x)) < T→
      (E1 h ∨ ∃ a ∈ U.offDiag,E2 a h) ∨ ∃ a ∈ Q,E3 a h:=by
    intro h hlt
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨h1,h2⟩,h3⟩:=hcon
    by_cases hc : ∃ a ∈ U.offDiag,π (h a.1) = π (h a.2)
    · obtain ⟨a,ha,hab⟩:=hc
      have h2' : T ≤ cntS (fun v => res (π v)) (I \ {a.1, a.2}) (J \ {a.1, a.2}) h := by
        by_contra hh; exact h2 a ha ⟨hab,not_le.1 hh⟩
      have hu : ∀ x ∈ U,x ≠ a.1→ x ≠ a.2→ Uniq U (fun x => π (h x)) x:=by
        intro x hx hx1 hx2 y hy hyx hyv
        refine h3 ((x,y),a) ?_ ⟨hyv.symm,hab⟩
        simp only [Q,mem_filter,mem_product,mem_offDiag]
        exact ⟨⟨⟨hx,hy,hyx.symm⟩,mem_offDiag.1 ha⟩,hx1,hx2⟩
      refine absurd (h2'.trans (card_le_card ?_)) (not_le.2 hlt)
      intro p hp
      simp only [mem_filter,mem_product,mem_sdiff,mem_insert,mem_singleton,not_or] at hp ⊢
      obtain ⟨⟨⟨p1,p2,p3⟩,p4,p5,p6⟩,p7⟩:=hp
      exact ⟨⟨p1,p4⟩,hu _ (hI p1) p2 p3,hu _ (hJ p4) p5 p6,p7⟩
    · push Not at hc
      have hu : ∀ x ∈ U,Uniq U (fun x => π (h x)) x:=fun x hx y hy hyx=>hc (y,x) (mem_offDiag.2 ⟨hy,hx,hyx⟩)
      refine absurd ((not_lt.1 h1).trans (card_le_card ?_)) (not_le.2 hlt)
      intro p hp
      simp only [mem_filter,mem_product] at hp ⊢
      exact ⟨hp.1,hu _ (hI hp.1.1),hu _ (hJ hp.1.2),hp.2⟩
  have cU : (#U.offDiag : ℝ) ≤ (M : ℝ) ^ 2:=by
    have : #U.offDiag ≤ M ^ 2:=by
      rw [offDiag_card,sq]; exact (Nat.sub_le _ _).trans (Nat.mul_le_mul hM hM)
    exact_mod_cast this
  have cQ : (#Q : ℝ) ≤ (M : ℝ) ^ 4:=by
    calc (#Q : ℝ) ≤ #U.offDiag * #U.offDiag := by
          exact_mod_cast (card_filter_le _ _).trans (card_product _ _).le
      _ ≤ (M : ℝ) ^ 2 * (M : ℝ) ^ 2:=by gcongr
      _=_:=by ring
  have b1 : pr E1 ≤ pT R n n T:=pr_cntS_le (fun v=>res (π v)) hb I J hd hn hm
  have b2 : pr (fun h => ∃ a ∈ U.offDiag,E2 a h) ≤
      #U.offDiag * (κ * δ):=by
    refine pr_exists _ _ _ fun a ha => ?_
    obtain ⟨_,_,hne⟩:=mem_offDiag.1 ha
    have sz : ∀ K : Finset γ,#K - #(({a.1,a.2} : Finset γ) ∩ K) ≤ #(K \ {a.1,a.2}):=fun K=>by
      have:=card_sdiff_add_card_inter K {a.1,a.2}
      rw [inter_comm] at this
      omega
    have two : #(({a.1,a.2} : Finset γ) ∩ I) + #(({a.1,a.2} : Finset γ) ∩ J) ≤ 2:=by
      rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_right
        (disjoint_of_subset_right inter_subset_right hd))]
      exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans card_le_two
    have sI:=sz I
    have sJ:=sz J
    have hd' := disjoint_of_subset_left (sdiff_subset (s := I) (t := {a.1, a.2}))
      (disjoint_of_subset_right (sdiff_subset (s:=J) (t:={a.1,a.2})) hd)
    have main : pr (fun h=>cntS (fun v=>res (π v)) (I \ {a.1,a.2}) (J \ {a.1,a.2}) h < T) ≤ δ := by
      rcases (by omega : #(({a.1, a.2} : Finset γ) ∩ I) = 0 ∨ (#(({a.1, a.2} : Finset γ) ∩ I) ≤ 1 ∧
          #(({a.1,a.2} : Finset γ) ∩ J) ≤ 1) ∨ #(({a.1,a.2} : Finset γ) ∩ J)=0) with h | h | h
      · exact (pr_cntS_le (fun v => res (π v)) hb _ _ hd' (by omega) (by omega)).trans d3
      · exact (pr_cntS_le (fun v => res (π v)) hb _ _ hd' (by omega) (by omega)).trans d2
      · exact (pr_cntS_le (fun v => res (π v)) hb _ _ hd' (by omega) (by omega)).trans d1
    refine (pr_coord_le π κ hκ a.1 (fun h => π (h a.2))
      (fun h=>cntS (fun v=>res (π v)) (I \ {a.1,a.2}) (J \ {a.1,a.2}) h < T) ?_ ?_).trans
      (mul_le_mul_of_nonneg_left main κ0)
    · intro h v; simp [Function.update_of_ne hne.symm]
    · intro h v
      have : cntS (fun v=>res (π v)) (I \ {a.1,a.2}) (J \ {a.1,a.2}) (Function.update h a.1 v)
          = cntS (fun v=>res (π v)) (I \ {a.1,a.2}) (J \ {a.1,a.2}) h:=by
        unfold cntS
        congr 1
        refine filter_congr fun p hp => ?_
        simp only [mem_product,mem_sdiff,mem_insert,mem_singleton,not_or] at hp
        rw [Function.update_of_ne hp.1.2.1,Function.update_of_ne hp.2.2.1]
      rw [this]
  have b3 : pr (fun h => ∃ a ∈ Q,E3 a h) ≤ #Q * κ ^ 2:=by
    refine pr_exists _ _ _ fun a ha => ?_
    simp only [Q,mem_filter,mem_product,mem_offDiag] at ha
    obtain ⟨⟨⟨_,_,n1⟩,_,_,n2⟩,n3,n4⟩:=ha
    have one : pr (fun h : γ → V => π (h a.2.1) = π (h a.2.2)) ≤ κ := by
      have:=pr_coord_le π κ hκ a.2.1 (fun h => π (h a.2.2)) (fun _=>True)
        (fun h v=>by simp [Function.update_of_ne n2.symm]) (fun _ _=>Iff.rfl)
      simp only [and_true] at this
      exact this.trans (mul_le_of_le_one_right κ0 (pr_le_one _))
    refine (pr_coord_le π κ hκ a.1.1 (fun h => π (h a.1.2)) (fun h => π (h a.2.1) = π (h a.2.2)) ?_ ?_).trans
      ((mul_le_mul_of_nonneg_left one κ0).trans (le_of_eq (sq κ).symm))
    · intro h v; simp [Function.update_of_ne n1.symm]
    · intro h v; simp [Function.update_of_ne n3.symm,Function.update_of_ne n4.symm]
  have p0 : 0 ≤ κ * δ := mul_nonneg κ0 ((pr_nonneg _).trans d1)
  calc _ ≤ _ := pr_mono cover
    _ ≤ (pr E1 + pr fun h => ∃ a ∈ U.offDiag,E2 a h) + pr fun h => ∃ a ∈ Q,E3 a h :=
        (pr_or _ _).trans (add_le_add_left (pr_or _ _) _)
    _ ≤ _:=add_le_add (add_le_add b1 (b2.trans (mul_le_mul_of_nonneg_right cU p0)))
        (b3.trans (mul_le_mul_of_nonneg_right cQ (by positivity)))
end raw
end ShrincsGolfCandidate.Match
end ExtractedSearchRaw
section ExtractedSearchShape
open Finset BigOperators
namespace ShrincsGolfCandidate.Match
inductive Shp
 | tip (r : ℕ)
 | join (b n : ℕ) (l r : Shp)
namespace Shp
def cap : Shp→ ℕ
 | tip r=>r
 | join _ n _ _=>n
def WF : Shp→ Prop
 | tip _=>True
 | join _ n l r=>0 < n∧0 < l.cap∧l.cap=r.cap∧l.WF∧r.WF
def Inp (N : Type) : Shp→ Type
 | tip r=>Fin r
 | join _ _ _ _=>N × N
def Orc (N V : Type) : Shp→ Type
 | tip _=>Unit
 | join _ _ l r=>(Orc N V l × (Inp N l→ V)) × (Orc N V r × (Inp N r→ V))
variable {N V : Type}
instance Inp.fin [Fintype N] : ∀ s,Fintype (Inp N s)
 | tip r=>inferInstanceAs (Fintype (Fin r))
 | join _ _ _ _=>inferInstanceAs (Fintype (N × N))
instance Inp.dec [DecidableEq N] : ∀ s,DecidableEq (Inp N s)
 | tip r=>inferInstanceAs (DecidableEq (Fin r))
 | join _ _ _ _=>inferInstanceAs (DecidableEq (N × N))
noncomputable instance Orc.fin [Fintype N] [DecidableEq N] [Fintype V] : ∀ s,Fintype (Orc N V s)
 | tip _=>inferInstanceAs (Fintype Unit)
 | join _ _ l r =>
  letI:=Orc.fin l
  letI:=Orc.fin r
  inferInstanceAs (Fintype ((Orc N V l × (Inp N l→ V)) × (Orc N V r × (Inp N r→ V))))
instance Orc.ne [Nonempty V] : ∀ s,Nonempty (Orc N V s)
 | tip _=>inferInstanceAs (Nonempty Unit)
 | join _ _ l r =>
  haveI:=Orc.ne l
  haveI:=Orc.ne r
  inferInstanceAs (Nonempty ((Orc N V l × (Inp N l→ V)) × (Orc N V r × (Inp N r→ V))))
def spl (N V : Type) (b n : ℕ) (l r : Shp) :
  (Orc N V l × Orc N V r) × (Inp N l ⊕ Inp N r→ V) ≃ Orc N V (join b n l r) :=
 ((Equiv.refl _).prodCongr (Equiv.sumArrowEquivProdArrow _ _ V)).trans (Equiv.prodProdProdComm _ _ _ _)
end Shp
open Shp
section disc
variable {V : Type}
def newp (r : V→ V→ Bool) (xs ys : List V) (s : ℕ) : List (V × V) :=
 if s % 2=0 then xs[s / 2]?.toList.flatMap fun x=>((ys.take (s / 2)).filter fun y=>r x y).map fun y=>(x,y)
 else ys[s / 2]?.toList.flatMap fun y=>((xs.take (s / 2 + 1)).filter fun x=>r x y).map fun x=>(x,y)
def disc (r : V→ V→ Bool) (xs ys : List V) : ℕ → List (V × V)
 | 0=>[]
 | s + 1=>disc r xs ys s ++ newp r xs ys s
def tauH (r : V→ V→ Bool) (xs ys : List V) (T : ℕ) : ℕ :=
 #{s ∈ range (xs.length + ys.length) | (disc r xs ys s).length < T}
lemma disc_prefix (r : V → V → Bool) (xs ys : List V) {s s' : ℕ} (h : s ≤ s') :
    disc r xs ys s <+: disc r xs ys s' := by
  induction s',h using Nat.le_induction with
  | base=>exact List.prefix_rfl
  | succ m _ ih=>exact ih.trans (List.prefix_append _ _)
lemma lt_tauH (r : V→ V→ Bool) (xs ys : List V) (T s : ℕ) :
   s < tauH r xs ys T ↔ s < xs.length + ys.length∧(disc r xs ys s).length < T:=by
 classical
 set K:=xs.length + ys.length
 have dc : ∀ a b,a ≤ b→ (disc r xs ys b).length < T→ (disc r xs ys a).length < T :=
   fun a b h hb=>((disc_prefix r xs ys h).length_le).trans_lt hb
 constructor
 · intro h
   by_contra hc
   have : {u ∈ range K | (disc r xs ys u).length < T} ⊆ range s:=by
     intro u hu
     rw [mem_filter,mem_range] at hu
     rw [mem_range]
     by_contra hus
     exact hc ⟨by omega,dc s u (by omega) hu.2⟩
   have:=card_le_card this
   rw [card_range] at this
   exact absurd h (not_lt.2 this)
 · rintro ⟨h1,h2⟩
   have : range (s + 1) ⊆ {u ∈ range K | (disc r xs ys u).length < T}:=by
     intro u hu
     rw [mem_range] at hu
     exact mem_filter.2 ⟨mem_range.2 (by omega),dc u s (by omega) h2⟩
   have:=card_le_card this
   rw [card_range] at this
   exact this
theorem disc_take (r : V→ V→ Bool) (xs ys : List V) (T : ℕ)
   (h : T ≤ (disc r xs ys (xs.length + ys.length)).length) :
   (disc r xs ys (xs.length + ys.length)).take T=(disc r xs ys (tauH r xs ys T)).take T:=by
 set K:=xs.length + ys.length
 have hle : tauH r xs ys T ≤ K:=(card_filter_le _ _).trans (card_range _).le
 have hT : T ≤ (disc r xs ys (tauH r xs ys T)).length:=by
   by_contra hc
   rcases lt_or_eq_of_le hle with hk | hk
   · exact absurd ((lt_tauH r xs ys T _).2 ⟨hk,not_le.1 hc⟩) (lt_irrefl _)
   · rw [hk] at hc; exact hc h
 obtain ⟨t,ht⟩:=disc_prefix r xs ys hle
 rw [← ht,List.take_append_of_le_length hT]
lemma mem_take_of (l : List V) {i k : ℕ} {x : V} (h : i < k) (hx : l[i]? = some x) : x ∈ l.take k :=
  List.mem_of_getElem? (i:=i) (by rw [List.getElem?_take,if_pos h,hx])
lemma notMem_take_of (l : List V) (hl : l.Nodup) {i : ℕ} {x : V} (hx : l[i]? = some x) : x ∉ l.take i:=by
  intro h
  obtain ⟨j,hj⟩:=List.mem_iff_getElem?.1 h
  rw [List.getElem?_take] at hj
  split_ifs at hj with hji
  obtain ⟨h1,e1⟩:=List.getElem?_eq_some_iff.1 hx
  obtain ⟨h2,e2⟩:=List.getElem?_eq_some_iff.1 hj
  have:=(List.Nodup.getElem_inj_iff hl).1 (e1.trans e2.symm)
  omega
lemma mem_disc (r : V→ V→ Bool) (xs ys : List V) : ∀ s p,p ∈ disc r xs ys s→
   r p.1 p.2=true∧p.1 ∈ xs.take ((s + 1) / 2)∧p.2 ∈ ys.take (s / 2)
 | 0,p,h=>by simp [disc] at h
 | s + 1,p,h=>by
   rcases List.mem_append.1 h with h | h
   · obtain ⟨a,b,c⟩:=mem_disc r xs ys s p h
     exact ⟨a,(List.take_subset_take_left xs (by omega)) b,(List.take_subset_take_left ys (by omega)) c⟩
   · unfold newp at h
     split_ifs at h with hs
     · simp only [List.mem_flatMap,Option.mem_toList,List.mem_map,List.mem_filter] at h
       obtain ⟨x,hx,y,⟨hy,e⟩,rfl⟩:=h
       refine ⟨e,?_,(List.take_subset_take_left ys (by omega)) hy⟩
       exact mem_take_of xs (by omega) hx
     · simp only [List.mem_flatMap,Option.mem_toList,List.mem_map,List.mem_filter] at h
       obtain ⟨y,hy,x,⟨hx,e⟩,rfl⟩:=h
       refine ⟨e,(List.take_subset_take_left xs (by omega)) hx,?_⟩
       exact mem_take_of ys (by omega) hy
lemma disc_nodup (r : V→ V→ Bool) (xs ys : List V) (hx : xs.Nodup) (hy : ys.Nodup) :
   ∀ s,(disc r xs ys s).Nodup
 | 0=>List.nodup_nil
 | s + 1=>by
   refine List.nodup_append'.2 ⟨disc_nodup r xs ys hx hy s,?_,?_⟩
   · unfold newp
     split_ifs
     · cases xs[s / 2]? with
       | none=>simp
       | some x =>
         simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
         exact ((hy.sublist (List.take_sublist _ _)).filter _).map fun a b h=>(Prod.mk.inj h).2
     · cases ys[s / 2]? with
       | none=>simp
       | some y =>
         simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
         exact ((hx.sublist (List.take_sublist _ _)).filter _).map fun a b h=>(Prod.mk.inj h).1
   · intro p hp hq
     obtain ⟨_,h1,h2⟩:=mem_disc r xs ys s p hp
     unfold newp at hq
     split_ifs at hq with hs
     · simp only [List.mem_flatMap,Option.mem_toList,List.mem_map,List.mem_filter] at hq
       obtain ⟨x,hx',y,_,rfl⟩:=hq
       rw [show (s + 1) / 2=s / 2 by omega] at h1
       exact notMem_take_of xs hx hx' h1
     · simp only [List.mem_flatMap,Option.mem_toList,List.mem_map,List.mem_filter] at hq
       obtain ⟨y,hy',x,_,rfl⟩:=hq
       exact notMem_take_of ys hy hy' h2
lemma length_filter_range (P : ℕ → Bool) (m : ℕ) :
  ((List.range m).filter P).length = ∑ i ∈ range m,if P i then 1 else 0:=by
 induction m with
 | zero=>rfl
 | succ m ih =>
  rw [List.range_succ,List.filter_append,List.length_append,ih,sum_range_succ]
  cases h : P m <;> simp [h]
lemma disc_length (r : V→ V→ Bool) (F G : ℕ → V) (n : ℕ) : ∀ s ≤ n + n,
   (disc r ((List.range n).map F) ((List.range n).map G) s).length
     = ∑ i ∈ range ((s + 1) / 2),∑ j ∈ range (s / 2),if r (F i) (G j) then 1 else 0
 | 0,_=>rfl
 | s + 1,h=>by
   have tk : ∀ (H : ℕ → V) k,k ≤ n→ ((List.range n).map H).take k=(List.range k).map H:=by
     intro H k hk; rw [← List.map_take,List.take_range,min_eq_left hk]
   have gt : ∀ (H : ℕ → V) k,k < n→ ((List.range n).map H)[k]? = some (H k):=by
     intro H k hk; simp [hk]
   simp only [disc,List.length_append]
   rw [disc_length r F G n s (by omega)]
   unfold newp
   split_ifs with hs
   · rw [gt F _ (by omega), tk G _ (by omega)]
     simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_map,
       List.filter_map,length_filter_range,Function.comp]
     rw [show (s + 1 + 1) / 2=s / 2 + 1 by omega,show (s + 1) / 2=s / 2 by omega,sum_range_succ]
   · rw [gt G _ (by omega), tk F _ (by omega)]
     simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_map,
       List.filter_map,length_filter_range,Function.comp]
     rw [show (s + 1 + 1) / 2=s / 2 + 1 by omega,show (s + 1) / 2=s / 2 + 1 by omega]
     simp only [sum_range_succ _ (s / 2),sum_add_distrib]
     ring
end disc
lemma abel (G : ℕ → ℝ) (K τ : ℕ) (h : τ ≤ K) :
  G τ = G 0 + ∑ s ∈ range K,(if s < τ then (1 : ℝ) else 0) * (G (s + 1) - G s):=by
 have : ∑ s ∈ range K,(if s < τ then (1 : ℝ) else 0) * (G (s + 1) - G s)
   = ∑ s ∈ range τ,(G (s + 1) - G s):=by
  simp only [ite_mul,one_mul,zero_mul]
  rw [← sum_filter]
  congr 1
  ext s; simp only [mem_filter,mem_range]; omega
 rw [this,sum_range_sub]; ring
section values
variable {N V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
def eqr {b : ℕ} (res : N→ Fin (2 ^ b)) (x y : N) : Bool:=decide (res x=res y)
lemma pr_disc_le {b : ℕ} (π : V→ N) (res : N→ Fin (2 ^ b)) (hb : Bal fun v=>res (π v)) (n s T : ℕ) (hs : s ≤ n + n) :
    pr (fun h : Fin n ⊕ Fin n→ V=>(disc (eqr res) (List.ofFn fun i => π (h (Sum.inl i)))
      (List.ofFn fun i => π (h (Sum.inr i))) s).length < T) ≤ pT (Fin (2 ^ b)) ((s + 1) / 2) (s / 2) T:=by
  classical
  set v0 : N := π (Classical.arbitrary V)
  set I : Finset (Fin n ⊕ Fin n):=({i : Fin n | i.1 < (s + 1) / 2} : Finset _).map .inl
  set J : Finset (Fin n ⊕ Fin n):=({i : Fin n | i.1 < s / 2} : Finset _).map .inr
  have cI : ∀ k ≤ n,#({i : Fin n | i.1 < k} : Finset _)=k:=by
    intro k hk
    refine Eq.trans ?_ (card_range k)
    refine card_bij (fun i _=>i.1) (fun i hi=>mem_range.2 (mem_filter.1 hi).2)
      (fun i _ j _ h=>Fin.ext h) fun j hj=>⟨⟨j,(mem_range.1 hj).trans_le hk⟩,?_,rfl⟩
    simpa using hj
  refine le_trans (pr_mono fun h hh => ?_) (pr_cntS_le (fun v => res (π v)) hb I J (by rw [disjoint_left]; simp [I, J])
    (by rw [card_map,cI _ (by omega)]) (by rw [card_map,cI _ (by omega)]))
  refine lt_of_le_of_lt (le_of_eq ?_) hh
  have e : ∀ f : Fin n→ N,List.ofFn f=(List.range n).map fun i=>if hi : i < n then f ⟨i,hi⟩ else v0:=by
    intro f
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have : i < n:=by simpa using h1
    simp [this]
  rw [e,e,disc_length _ _ _ _ _ hs,← sum_product',sum_boole]
  simp only [Nat.cast_id,cntS]
  symm
  refine card_bij' (fun p hp => (Sum.inl ⟨p.1, ?_⟩, Sum.inr ⟨p.2, ?_⟩))
    (fun q _=>(q.1.elim (fun i=>i.1) (fun i=>i.1),q.2.elim (fun i=>i.1) (fun i=>i.1))) ?_ ?_ ?_ ?_
  · have:=(mem_product.1 (mem_filter.1 hp).1).1; rw [mem_range] at this; omega
  · have:=(mem_product.1 (mem_filter.1 hp).1).2; rw [mem_range] at this; omega
  · intro p hp
    simp only [mem_filter,mem_product,mem_range,eqr,decide_eq_true_eq] at hp
    have a1 : p.1 < n:=by omega
    have a2 : p.2 < n:=by omega
    simp only [a1,a2,dif_pos] at hp
    simp [I,J,hp.1.1,hp.1.2,hp.2]
  · rintro ⟨q1,q2⟩ hq
    simp only [I,J,mem_filter,mem_product,mem_map,mem_univ,true_and] at hq
    obtain ⟨⟨⟨a,ha,rfl⟩,⟨b,hb',rfl⟩⟩,e⟩:=hq
    simp [eqr,ha,hb',a.2,b.2] at e ⊢
    exact e
  · intro p hp; rfl
  · rintro ⟨q1,q2⟩ hq
    simp only [I,J,mem_filter,mem_product,mem_map,mem_univ,true_and] at hq
    obtain ⟨⟨⟨a,ha,rfl⟩,⟨b,hb',rfl⟩⟩,e⟩:=hq
    rfl
end values
end ShrincsGolfCandidate.Match
end ExtractedSearchShape
section ExtractedSearchAll
open Finset BigOperators
namespace ShrincsGolfCandidate.Match
open Shp
section
variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] (π : V→ N) (res : ∀ b,N→ Fin (2 ^ b))
def lst : ∀ s : Shp,Orc N V s→ List (Inp N s)
 | tip r,_=>List.finRange r
 | join b n l r,o =>
  let xs:=(lst l o.1.1).map fun i => π (o.1.2 i)
  let ys:=(lst r o.2.1).map fun i => π (o.2.2 i)
  (disc (eqr (res b)) xs ys (xs.length + ys.length)).take n
def vls (s : Shp) (p : Orc N V s × (Inp N s→ V)) : List N:=(lst π res s p.1).map fun i => π (p.2 i)
def Goodn : ∀ s : Shp,Orc N V s→ Prop
 | tip _,_=>True
 | join b n l r,o=>(Goodn l o.1.1∧Goodn r o.2.1)∧(vls π res l o.1).Nodup∧(vls π res r o.2).Nodup ∧
  n ≤ (disc (eqr (res b)) (vls π res l o.1) (vls π res r o.2)
   ((vls π res l o.1).length + (vls π res r o.2).length)).length
def lzy : ∀ s : Shp,ℕ → Orc N V s→ ℕ
 | tip _,_,_=>0
 | join b _ l r,T,o =>
  let τ := tauH (eqr (res b)) (vls π res l o.1) (vls π res r o.2) T
  τ + lzy l ((τ + 1) / 2) o.1.1 + lzy r (τ / 2) o.2.1
lemma Goodn.len : ∀ {s : Shp} {o : Orc N V s},Goodn π res s o→ (lst π res s o).length=s.cap
  | tip _,_,_=>List.length_finRange
  | join _ _ _ _,_,h=>List.length_take.trans (min_eq_left h.2.2.2)
lemma Goodn.nodup : ∀ {s : Shp} {o : Orc N V s},Goodn π res s o→ (lst π res s o).Nodup
  | tip _,_,_=>List.nodup_finRange _
  | join _ _ _ _,_,h=>(disc_nodup _ _ _ h.2.1 h.2.2.1 _).sublist (List.take_sublist _ _)
lemma lst_le : ∀ (s : Shp) (o : Orc N V s),(lst π res s o).length ≤ s.cap
 | tip _,_=>List.length_finRange.le
 | join _ _ _ _,_=>List.length_take_le _ _
def cndP (b : ℕ) (l r : Shp) (I U : Finset (Inp N l)) (I' U' : Finset (Inp N r)) (h : Inp N l → V)
  (h' : Inp N r → V) : Finset (N × N) :=
 ((I ×ˢ I').filter fun p : Inp N l × Inp N r => Uniq U (fun x => π (h x)) p.1 ∧ Uniq U' (fun x => π (h' x)) p.2 ∧
  res b (π (h p.1)) = res b (π (h' p.2))).image fun p : Inp N l × Inp N r => (π (h p.1), π (h' p.2))
structure Scan where
 I : ∀ s,Orc N V s→ Finset (Inp N s)
 U : ∀ s,Orc N V s→ Finset (Inp N s)
 sub : ∀ s o,I s o ⊆ U s o
 cardU : ∀ s o,#(U s o) ≤ 2 * s.cap
 tip : ∀ r o,r ≤ #(I (tip r) o)
 mem : ∀ b n l r (o : Orc N V (join b n l r)),
  I (join b n l r) o ⊆ cndP π res b l r (I l o.1.1) (U l o.1.1) (I r o.2.1) (U r o.2.1) o.1.2 o.2.2
 enough : ∀ b n l r (o : Orc N V (join b n l r)),
  n ≤ #(cndP π res b l r (I l o.1.1) (U l o.1.1) (I r o.2.1) (U r o.2.1) o.1.2 o.2.2)→ n ≤ #(I (join b n l r) o)
variable {π res} (A : Scan π res)
def cnd (b n : ℕ) (l r : Shp) (o : Orc N V (join b n l r)) : Finset (N × N) :=
 cndP π res b l r (A.I l o.1.1) (A.U l o.1.1) (A.I r o.2.1) (A.U r o.2.1) o.1.2 o.2.2
def Fulln : ∀ s : Shp,Orc N V s→ Prop
 | .tip _,_=>True
 | .join b n l r,o=>Fulln l o.1.1∧Fulln r o.2.1∧n ≤ #(cnd A b n l r o)
lemma Fulln.card : ∀ {s : Shp} {o : Orc N V s},Fulln A s o→ s.cap ≤ #(A.I s o)
  | .tip r,o,_=>A.tip r o
  | .join b n l r,o,h=>A.enough b n l r o h.2.2
def Tree : ∀ s : Shp,Orc N V s→ Inp N s→ Prop
 | .tip _,_,_=>True
 | .join b _ l r,o,x => ∃ i ∈ A.I l o.1.1,∃ j ∈ A.I r o.2.1,
  Uniq (A.U l o.1.1) (fun x => π (o.1.2 x)) i∧Uniq (A.U r o.2.1) (fun x => π (o.2.2 x)) j ∧
  res b (π (o.1.2 i))=res b (π (o.2.2 j))∧x=(π (o.1.2 i),π (o.2.2 j))∧Tree l o.1.1 i∧Tree r o.2.1 j
lemma tree_of_mem : ∀ (s : Shp) (o : Orc N V s),∀ x ∈ A.I s o,Tree A s o x
 | .tip _,_,_,_=>trivial
 | .join b n l r,o,x,hx=>by
  obtain ⟨p,hp,rfl⟩:=mem_image.1 (A.mem b n l r o hx)
  simp only [mem_filter,mem_product] at hp
  exact ⟨p.1,hp.1.1,p.2,hp.1.2,hp.2.1,hp.2.2.1,hp.2.2.2,rfl,tree_of_mem l _ _ hp.1.1,
   tree_of_mem r _ _ hp.1.2⟩
theorem Fulln.tree {s : Shp} {o : Orc N V s} (h : Fulln A s o) (hs : 0 < s.cap) : ∃ x,Tree A s o x:=by
  obtain ⟨x,hx⟩:=card_pos.1 (hs.trans_le (Fulln.card A h))
  exact ⟨x,tree_of_mem A s o x hx⟩
def BalAt (π : V→ N) (res : ∀ b,N→ Fin (2 ^ b)) : Shp→ Prop
 | .tip _=>True
 | .join b _ l r=>Bal (fun v=>res b (π v))∧BalAt π res l∧BalAt π res r
noncomputable def pE (b m n : ℕ) : ℝ :=
 max (pT (Fin (2 ^ b)) (m - 2) m n) (max (pT (Fin (2 ^ b)) (m - 1) (m - 1) n) (pT (Fin (2 ^ b)) m (m - 2) n))
noncomputable def errF (κ : ℝ) : Shp→ ℝ
 | tip _=>0
 | join b n l r=>errF κ l + errF κ r + (pT (Fin (2 ^ b)) l.cap l.cap n
   + ((4 * l.cap : ℕ) : ℝ) ^ 2 * (κ * pE b l.cap n) + ((4 * l.cap : ℕ) : ℝ) ^ 4 * κ ^ 2)
lemma cnd_ge (b n : ℕ) (l r : Shp) (o : Orc N V (join b n l r)) :
   cntU (res b) ((A.U l o.1.1).disjSum (A.U r o.2.1)) ((A.I l o.1.1).map .inl)
     ((A.I r o.2.1).map .inr) (fun x => π (Sum.elim o.1.2 o.2.2 x)) ≤ #(cnd A b n l r o):=by
 unfold cnd cndP
 rw [card_image_of_injOn]
 · refine card_le_card_of_surjOn (fun p=>(Sum.inl p.1,Sum.inr p.2)) ?_
   intro q hq
   simp only [coe_filter,mem_product,mem_map,Set.mem_setOf_eq,Function.Embedding.inl_apply,
     Function.Embedding.inr_apply] at hq
   obtain ⟨q1,q2⟩:=q
   obtain ⟨⟨⟨i,hi,rfl⟩,⟨j,hj,rfl⟩⟩,u1,u2,e⟩:=hq
   refine ⟨(i,j),?_,rfl⟩
   simp only [coe_filter,mem_product,Set.mem_setOf_eq]
   refine ⟨⟨hi,hj⟩,fun y hy hne => ?_,fun y hy hne => ?_,e⟩
   · exact u1 (Sum.inl y) (inl_mem_disjSum.2 hy) (by simpa using hne)
   · exact u2 (Sum.inr y) (inr_mem_disjSum.2 hy) (by simpa using hne)
 · rintro ⟨a,b⟩ hp ⟨a',b'⟩ hq he
   simp only [coe_filter,mem_product,Set.mem_setOf_eq] at hp hq
   simp only [Prod.mk.injEq] at he ⊢
   constructor
   · by_contra hne; exact hq.2.1 a (A.sub _ _ hp.1.1) hne he.1
   · by_contra hne; exact hq.2.2.1 b (A.sub _ _ hp.1.2) hne he.2
lemma pr_join [Nonempty V] (b n : ℕ) (l r : Shp) (Gl : Orc N V l→ Prop) (Gr : Orc N V r→ Prop)
   (Q : Orc N V (join b n l r)→ Prop) (x y e : ℝ) (hl : pr (fun o => ¬ Gl o) ≤ x)
   (hr : pr (fun o => ¬ Gr o) ≤ y) (he0 : 0 ≤ e)
   (he : ∀ s : Orc N V l × Orc N V r,Gl s.1→ Gr s.2→ pr (fun h => ¬ Q (spl N V b n l r (s,h))) ≤ e) :
   pr (fun o : Orc N V (join b n l r) => ¬ ((Gl o.1.1∧Gr o.2.1)∧Q o)) ≤ x + y + e:=by
 classical
 have h1 : pr (fun o : Orc N V (join b n l r) => ¬ Gl o.1.1) ≤ x :=
   (le_of_eq ((pr_fst (Ω := Orc N V l × (Inp N l → V)) (Ω' := Orc N V r × (Inp N r → V))
     fun p => ¬ Gl p.1).trans (pr_fst fun s => ¬ Gl s))).trans hl
 have h2 : pr (fun o : Orc N V (join b n l r) => ¬ Gr o.2.1) ≤ y :=
   (le_of_eq ((pr_snd (Ω := Orc N V l × (Inp N l → V)) (Ω' := Orc N V r × (Inp N r → V))
     fun p => ¬ Gr p.1).trans (pr_fst fun s => ¬ Gr s))).trans hr
 have h3 : pr (fun o : Orc N V (join b n l r)=>(Gl o.1.1∧Gr o.2.1) ∧ ¬ Q o) ≤ e:=by
   rw [← pr_equiv (spl N V b n l r)]
   refine pr_prod_le _ _ fun s => ?_
   by_cases hg : Gl s.1∧Gr s.2
   · exact (pr_mono fun h hh=>hh.2).trans (he s hg.1 hg.2)
   · refine le_trans (le_of_eq ?_) he0
     rw [pr_congr (Q:=fun _=>False) fun h=>⟨fun hh=>hg hh.1,False.elim⟩]
     simp [pr]
 refine (pr_mono (Q:=fun o : Orc N V (join b n l r) =>
   (¬ Gl o.1.1 ∨ ¬ Gr o.2.1)∨((Gl o.1.1∧Gr o.2.1) ∧ ¬ Q o)) fun o ho=>by tauto).trans ?_
 exact (pr_or _ _).trans (add_le_add ((pr_or _ _).trans (add_le_add h1 h2)) h3)
theorem full_fail [Nonempty V] (κ : ℝ) (hκ : ∀ y,(#{v | π v=y} : ℝ) ≤ κ * Fintype.card V)
    : ∀ s : Shp,s.WF→ BalAt π res s→
    pr (fun o : Orc N V s => ¬ Fulln A s o) ≤ errF κ s
  | tip _,_,_=>by
    refine le_of_eq ?_
    rw [pr_congr (Q:=fun _=>False) fun o=>by simp [Fulln]]
    simp [pr,errF]
  | join b n l r,hw,hb=>by
    obtain ⟨_,_,hc,hl,hr⟩:=hw
    have pn : ∀ i j,0 ≤ pT (Fin (2 ^ b)) i j n:=fun _ _=>pr_nonneg _
    have κ0 : 0 ≤ κ := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg (α := ℝ) _).trans
      (hκ (π (Classical.arbitrary V)))) (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V))
    have pe : 0 ≤ pE b l.cap n:=(pn _ _).trans (le_max_left _ _)
    rw [pr_congr (Q:=fun o : Orc N V (join b n l r) =>
      ¬ ((Fulln A l o.1.1∧Fulln A r o.2.1)∧n ≤ #(cnd A b n l r o)))
      fun o=>by simp only [Fulln]; tauto]
    refine pr_join b n l r _ _ _ _ _ _ (full_fail κ hκ l hl hb.2.1) (full_fail κ hκ r hr hb.2.2) ?_ fun s h1 h2 => ?_
    · have:=pn l.cap l.cap
      positivity
    · have c1:=Fulln.card A h1
      have c2:=Fulln.card A h2
      refine le_trans (pr_mono fun h hh => ?_) (node_raw (V:=V) π κ hκ (res b) hb.1
        ((A.U l s.1).disjSum (A.U r s.2)) ((A.I l s.1).map .inl)
        ((A.I r s.2).map .inr) ?_ ?_ ?_ (n:=l.cap) (M:=4 * l.cap) (T:=n) ?_ ?_ ?_ (pE b l.cap n)
        (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)))
      · have:=cnd_ge A b n l r (spl N V b n l r (s,h))
        have e2 : Sum.elim (spl N V b n l r (s,h)).1.2 (spl N V b n l r (s,h)).2.2=h:=Sum.elim_comp_inl_inr h
        rw [e2] at this
        exact this.trans_lt (not_le.1 hh)
      · rw [disjoint_left]; simp
      · intro x hx
        obtain ⟨i,hi,rfl⟩:=mem_map.1 hx
        exact inl_mem_disjSum.2 (A.sub _ _ hi)
      · intro x hx
        obtain ⟨i,hi,rfl⟩:=mem_map.1 hx
        exact inr_mem_disjSum.2 (A.sub _ _ hi)
      · rw [card_map]; exact c1
      · rw [card_map,hc]; exact c2
      · rw [card_disjSum]
        have:=A.cardU l s.1
        have:=A.cardU r s.2
        omega
variable (π res)
omit A
lemma ex_vals [Nonempty V] (b n : ℕ) (l r : Shp) (hc : l.cap=r.cap) (s : Orc N V l × Orc N V r)
   (h1 : Goodn π res l s.1) (h2 : Goodn π res r s.2) (F : List N→ List N→ ℝ) :
   𝔼 h : Inp N l ⊕ Inp N r→ V,F (vls π res l (spl N V b n l r (s,h)).1)
       (vls π res r (spl N V b n l r (s,h)).2)
     = 𝔼 h : Fin l.cap ⊕ Fin l.cap→ V,F (List.ofFn fun i => π (h (Sum.inl i)))
         (List.ofFn fun i => π (h (Sum.inr i))):=by
 have l1:=Goodn.len π res h1
 have l2:=(Goodn.len π res h2).trans hc.symm
 set e1 : Fin l.cap→ Inp N l:=fun i=>(lst π res l s.1)[i.1]'(by rw [l1]; exact i.2)
 set e2 : Fin l.cap→ Inp N r:=fun i=>(lst π res r s.2)[i.1]'(by rw [l2]; exact i.2)
 have i1 : Function.Injective e1:=fun i j h =>
   Fin.ext ((List.Nodup.getElem_inj_iff (Goodn.nodup π res h1)).1 h)
 have i2 : Function.Injective e2:=fun i j h =>
   Fin.ext ((List.Nodup.getElem_inj_iff (Goodn.nodup π res h2)).1 h)
 have he : Function.Injective (Sum.elim (Sum.inl ∘ e1) (Sum.inr ∘ e2) :
     Fin l.cap ⊕ Fin l.cap→ Inp N l ⊕ Inp N r) :=
   (Sum.inl_injective.comp i1).sumElim (Sum.inr_injective.comp i2) fun a b h=>by simp at h
 have key := ex_pull (V := V) (id : V → V) (fun v => by simp [filter_eq']) _ he
   (fun f=>F (List.ofFn fun i => π (f (Sum.inl i))) (List.ofFn fun i => π (f (Sum.inr i))))
 rw [← key]
 refine expect_congr rfl fun h _ => ?_
 have a1 : vls π res l (spl N V b n l r (s,h)).1=List.ofFn fun i => π (h (Sum.inl (e1 i))):=by
   have : vls π res l (spl N V b n l r (s,h)).1=(lst π res l s.1).map fun i => π (h (Sum.inl i)):=rfl
   rw [this]
   exact List.ext_getElem (by simp [l1]) fun i hi hi' => by simp [e1]
 have a2 : vls π res r (spl N V b n l r (s,h)).2=List.ofFn fun i => π (h (Sum.inr (e2 i))):=by
   have : vls π res r (spl N V b n l r (s,h)).2=(lst π res r s.2).map fun i => π (h (Sum.inr i)):=rfl
   rw [this]
   exact List.ext_getElem (by simp [l2]) fun i hi hi' => by simp [e2]
 rw [a1,a2]; rfl
noncomputable def errG (κ : ℝ) : Shp→ ℝ
 | tip _=>0
 | join b n l r=>errG κ l + errG κ r + (pT (Fin (2 ^ b)) l.cap l.cap n + ((2 * l.cap : ℕ) : ℝ) ^ 2 * κ)
theorem good_fail [Nonempty V] (κ : ℝ) (hκ : ∀ y,(#{v | π v=y} : ℝ) ≤ κ * Fintype.card V)
    : ∀ s : Shp,s.WF→ BalAt π res s→
    pr (fun o : Orc N V s => ¬ Goodn π res s o) ≤ errG κ s
  | tip _,_,_=>by
    refine le_of_eq ?_
    rw [pr_congr (Q:=fun _=>False) fun o=>by simp [Goodn]]
    simp [pr,errG]
  | join b n l r,hw,hb=>by
    classical
    obtain ⟨_,_,hc,hl,hr⟩:=hw
    have p0 : 0 ≤ pT (Fin (2 ^ b)) l.cap l.cap n:=pr_nonneg _
    have κ0 : 0 ≤ κ := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg (α := ℝ) _).trans
      (hκ (π (Classical.arbitrary V)))) (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V))
    refine pr_join b n l r _ _ (fun o=>(vls π res l o.1).Nodup∧(vls π res r o.2).Nodup ∧
      n ≤ (disc (eqr (res b)) (vls π res l o.1) (vls π res r o.2)
        ((vls π res l o.1).length + (vls π res r o.2).length)).length) _ _ _ (good_fail κ hκ l hl hb.2.1) (good_fail κ hκ r hr hb.2.2)
      (by positivity) fun s h1 h2 => ?_
    have key:=ex_vals π res b n l r hc s h1 h2 (fun xs ys=>if ¬ (xs.Nodup∧ys.Nodup ∧
      n ≤ (disc (eqr (res b)) xs ys (xs.length + ys.length)).length) then (1 : ℝ) else 0)
    refine le_trans (le_of_eq ?_) (le_trans (le_of_eq key) ?_)
    · exact expect_congr rfl fun h _=>by congr
    · refine le_trans (le_of_eq (b:=pr fun h : Fin l.cap ⊕ Fin l.cap→ V =>
        ¬ ((List.ofFn fun i => π (h (Sum.inl i))).Nodup∧(List.ofFn fun i => π (h (Sum.inr i))).Nodup ∧
          n ≤ (disc (eqr (res b)) (List.ofFn fun i => π (h (Sum.inl i))) (List.ofFn fun i => π (h (Sum.inr i)))
            ((List.ofFn fun i => π (h (Sum.inl i))).length + (List.ofFn fun i => π (h (Sum.inr i))).length)).length)) ?_) ?_
      · exact expect_congr rfl fun h _=>by congr
      · refine le_trans (pr_mono (Q:=fun h : Fin l.cap ⊕ Fin l.cap→ V =>
          (disc (eqr (res b)) (List.ofFn fun i => π (h (Sum.inl i))) (List.ofFn fun i => π (h (Sum.inr i)))
            (l.cap + l.cap)).length < n ∨ ∃ a ∈ (univ : Finset (Fin l.cap ⊕ Fin l.cap)).offDiag,π (h a.1) = π (h a.2))
          fun h hh => ?_) ((pr_or _ _).trans (add_le_add ?_ ?_))
        · by_contra hcon
          push Not at hcon
          obtain ⟨h3,h4⟩:=hcon
          refine hh ⟨List.nodup_ofFn.2 fun i j e => ?_,List.nodup_ofFn.2 fun i j e => ?_,by simpa using h3⟩
          · by_contra hne
            exact h4 (Sum.inl i,Sum.inl j) (by simpa using hne) e
          · by_contra hne
            exact h4 (Sum.inr i,Sum.inr j) (by simpa using hne) e
        · refine (pr_disc_le π (res b) hb.1 l.cap (l.cap + l.cap) n le_rfl).trans (le_of_eq ?_)
          rw [show (l.cap + l.cap + 1) / 2=l.cap by omega,show (l.cap + l.cap) / 2=l.cap by omega]
        · refine (pr_exists _ _ κ fun a ha => ?_).trans
            (mul_le_mul_of_nonneg_right ?_ κ0)
          · obtain ⟨_,_,hne⟩:=mem_offDiag.1 ha
            have:=pr_coord_le π κ hκ a.1 (fun h => π (h a.2)) (fun _=>True)
              (fun h v=>by simp [Function.update_of_ne hne.symm]) (fun _ _=>Iff.rfl)
            simp only [and_true] at this
            exact this.trans (mul_le_of_le_one_right κ0 (pr_le_one _))
          · have : #(univ : Finset (Fin l.cap ⊕ Fin l.cap)).offDiag ≤ (2 * l.cap) ^ 2:=by
              rw [offDiag_card,card_univ,Fintype.card_sum,Fintype.card_fin,sq,two_mul]
              exact Nat.sub_le _ _
            exact_mod_cast this
open Classical in
noncomputable def Mo (z : ℝ) (s : Shp) (T : ℕ) : ℝ :=
 𝔼 o : Orc N V s,if Goodn π res s o then z ^ lzy π res s T o else 0
lemma Mo_tip (z : ℝ) (r T : ℕ) : Mo π res z (tip r) T=1:=by
 classical
 have h : ∀ o : Orc N V (tip r),(if Goodn π res (tip r) o then z ^ lzy π res (tip r) T o else 0)=1:=by
  intro o
  rw [if_pos (show Goodn π res (tip r) o from trivial)]
  exact pow_zero z
 have : Nonempty (Orc N V (tip r)):=⟨()⟩
 unfold Mo
 rw [← Fintype.expect_const (ι := Orc N V (tip r)) (1 : ℝ)]
 exact expect_congr rfl fun o _=>by rw [← h o]
theorem Mo_join [Nonempty V] (z : ℝ) (hz : 1 ≤ z) (b n T : ℕ) (l r : Shp)
   (hb : Bal fun v=>res b (π v))
   (hc : l.cap=r.cap) (A B : ℕ → ℝ) (hA : ∀ j ≤ l.cap,Mo π res z l j ≤ A j)
   (hB : ∀ j ≤ l.cap,Mo π res z r j ≤ B j) (q : ℕ → ℝ)
   (hq : ∀ s < l.cap + l.cap,pT (Fin (2 ^ b)) ((s + 1) / 2) (s / 2) T ≤ q s)
   (hG : ∀ s < l.cap + l.cap,z ^ s * (A ((s + 1) / 2) * B (s / 2))
     ≤ z ^ (s + 1) * (A ((s + 1 + 1) / 2) * B ((s + 1) / 2))) :
   Mo π res z (join b n l r) T ≤ A 0 * B 0 + ∑ s ∈ range (l.cap + l.cap),q s *
     (z ^ (s + 1) * (A ((s + 1 + 1) / 2) * B ((s + 1) / 2)) - z ^ s * (A ((s + 1) / 2) * B (s / 2))):=by
 classical
 have z0 : 0 < z:=by linarith
 set G : ℕ → ℝ := fun s=>z ^ s * (A ((s + 1) / 2) * B (s / 2))
 set gl : ℕ → Orc N V l→ ℝ := fun j o=>if Goodn π res l o then z ^ lzy π res l j o else 0
 set gr : ℕ → Orc N V r→ ℝ := fun j o=>if Goodn π res r o then z ^ lzy π res r j o else 0
 have l0 : ∀ j o,0 ≤ gl j o:=fun j o=>by simp only [gl]; split_ifs <;> positivity
 have r0 : ∀ j o,0 ≤ gr j o:=fun j o=>by simp only [gr]; split_ifs <;> positivity
 set τ : List N→ List N→ ℕ := fun xs ys=>tauH (eqr (res b)) xs ys T
 set X : (Fin l.cap ⊕ Fin l.cap→ V)→ List N:=fun h=>List.ofFn fun i => π (h (Sum.inl i))
 set Y : (Fin l.cap ⊕ Fin l.cap→ V)→ List N:=fun h=>List.ofFn fun i => π (h (Sum.inr i))
 have hτ : ∀ h,τ (X h) (Y h) ≤ l.cap + l.cap:=fun h =>
   (card_filter_le _ _).trans (by simp [X,Y])
 calc Mo π res z (join b n l r) T
     = 𝔼 s : Orc N V l × Orc N V r,𝔼 h : Inp N l ⊕ Inp N r→ V,
         if Goodn π res (join b n l r) (spl N V b n l r (s,h))
         then z ^ lzy π res (join b n l r) T (spl N V b n l r (s,h)) else 0:=by
       rw [Mo,← ex_equiv (spl N V b n l r),ex_prod]
   _ ≤ 𝔼 s : Orc N V l × Orc N V r,𝔼 h : Fin l.cap ⊕ Fin l.cap→ V,
         z ^ τ (X h) (Y h) * (gl ((τ (X h) (Y h) + 1) / 2) s.1 * gr (τ (X h) (Y h) / 2) s.2):=by
       refine ex_le_ex fun s => ?_
       by_cases hg : Goodn π res l s.1∧Goodn π res r s.2
       · rw [← ex_vals π res b n l r hc s hg.1 hg.2 (fun xs ys =>
           z ^ τ xs ys * (gl ((τ xs ys + 1) / 2) s.1 * gr (τ xs ys / 2) s.2))]
         refine ex_le_ex fun h => ?_
         simp only [gl,gr,hg.1,hg.2,if_true]
         rw [← pow_add,← pow_add]
         split_ifs
         · refine le_of_eq (congrArg (z ^ ·) ?_)
           simp only [lzy]
           rw [add_assoc]; rfl
         · positivity
       · have nz : ∀ h,¬ Goodn π res (join b n l r) (spl N V b n l r (s,h)):=fun h hh=>hg hh.1
         simp only [nz,if_false]
         rw [Finset.expect_const_zero]
         exact expect_nonneg fun h _=>mul_nonneg (by positivity) (mul_nonneg (l0 _ _) (r0 _ _))
   _ = 𝔼 h : Fin l.cap ⊕ Fin l.cap→ V,z ^ τ (X h) (Y h) *
         (Mo π res z l ((τ (X h) (Y h) + 1) / 2) * Mo π res z r (τ (X h) (Y h) / 2)):=by
       rw [expect_comm]
       refine expect_congr rfl fun h _ => ?_
       rw [← mul_expect,ex_prod]
       congr 1
       simp only [← mul_expect,← expect_mul]
       rfl
   _ ≤ 𝔼 h : Fin l.cap ⊕ Fin l.cap→ V,G (τ (X h) (Y h)):=by
       refine ex_le_ex fun h => ?_
       have:=hτ h
       have a1:=hA ((τ (X h) (Y h) + 1) / 2) (by omega)
       have a2:=hB (τ (X h) (Y h) / 2) (by omega)
       have m1 : 0 ≤ Mo π res z l ((τ (X h) (Y h) + 1) / 2):=expect_nonneg fun o _=>l0 _ o
       have m2 : 0 ≤ Mo π res z r (τ (X h) (Y h) / 2):=expect_nonneg fun o _=>r0 _ o
       exact mul_le_mul_of_nonneg_left (mul_le_mul a1 a2 m2 (m1.trans a1)) (by positivity)
   _=G 0 + ∑ s ∈ range (l.cap + l.cap),pr (fun h=>s < τ (X h) (Y h)) * (G (s + 1) - G s):=by
       rw [expect_congr rfl fun h _=>abel G _ _ (hτ h),expect_add_distrib,Fintype.expect_const,
         expect_sum_comm]
       congr 1
       refine sum_congr rfl fun s _ => ?_
       rw [← expect_mul]
       congr 1
       exact expect_congr rfl fun h _=>by congr
   _ ≤ G 0 + ∑ s ∈ range (l.cap + l.cap),q s * (G (s + 1) - G s):=by
       refine add_le_add_right (sum_le_sum fun s hs => ?_) _
       rw [mem_range] at hs
       refine mul_le_mul_of_nonneg_right (le_trans ?_ (hq s hs)) (sub_nonneg.2 (hG s hs))
       exact (pr_mono fun h hh=>((lt_tauH _ _ _ _ _).1 hh).2).trans (pr_disc_le π (res b) hb l.cap s T hs.le)
   _=_:=by simp [G]
theorem total_moment [Nonempty V] (z : ℝ) (hz : 1 ≤ z) (s : Shp) (C : ℕ) (Q : Orc N V s→ ℕ)
   (hgood : ∀ o,Goodn π res s o→ Q o ≤ lzy π res s 1 o) (hC : ∀ o,Q o ≤ C) :
   𝔼 o,z ^ Q o ≤ Mo π res z s 1 + pr (fun o : Orc N V s => ¬ Goodn π res s o) * z ^ C:=by
 classical
 rw [Mo,pr,expect_mul,← expect_add_distrib]
 refine ex_le_ex fun o => ?_
 by_cases h : Goodn π res s o
 · simp only [h,if_true,not_true,if_false,zero_mul,add_zero]
   exact pow_le_pow_right₀ hz (hgood o h)
 · simp only [h,if_false,not_false_iff,if_true,one_mul,zero_add]
   exact pow_le_pow_right₀ hz (hC o)
end
lemma iid_sq {R : Type*} [Fintype R] [Nonempty R] (h : R→ ℝ) (h0 : 𝔼 r,h r=0) : ∀ n : ℕ,
    𝔼 f : Fin n→ R,∑ i,h (f i)=0 ∧ 𝔼 f : Fin n→ R,(∑ i,h (f i)) ^ 2=n * 𝔼 r,h r ^ 2
  | 0=>by simp
  | n + 1=>by
    obtain ⟨a,b⟩:=iid_sq h h0 n
    have sp : ∀ F : ℝ → ℝ,𝔼 f : Fin (n + 1)→ R,F (∑ i,h (f i))
        = 𝔼 x : R,𝔼 f : Fin n→ R,F (h x + ∑ i,h (f i)):=by
      intro F
      rw [← ex_equiv (Fin.consEquiv fun _ : Fin (n + 1)=>R),ex_prod]
      refine expect_congr rfl fun x _=>expect_congr rfl fun f _ => ?_
      rw [Fin.sum_univ_succ]; simp [Fin.consEquiv]
    constructor
    · have:=sp id
      simp only [id] at this
      rw [this]
      simp only [expect_add_distrib,Fintype.expect_const,a,h0,add_zero]
    · rw [sp fun x=>x ^ 2]
      have e : ∀ x : R,𝔼 f : Fin n→ R,(h x + ∑ i,h (f i)) ^ 2=h x ^ 2 + n * 𝔼 r,h r ^ 2:=by
        intro x
        have : ∀ f : Fin n→ R,(h x + ∑ i,h (f i)) ^ 2
            = h x ^ 2 + (2 * h x) * ∑ i,h (f i) + (∑ i,h (f i)) ^ 2:=fun f=>by ring
        simp only [this]
        rw [expect_add_distrib,expect_add_distrib,Fintype.expect_const,← mul_expect,a,b]; ring
      simp only [e]
      rw [expect_add_distrib,Fintype.expect_const]; push_cast; ring
lemma ex_hit {R : Type*} [Fintype R] [DecidableEq R] (r : R) :
    𝔼 x : R,(if x=r then (1 : ℝ) else 0)=1 / Fintype.card R:=by
  rw [Fintype.expect_eq_sum_div_card]; simp
lemma cnt_var {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R] (n m : ℕ) :
    𝔼 p : (Fin n→ R) × (Fin m→ R),((cnt p.1 p.2 : ℝ) - n * m / Fintype.card R)=0 ∧
    𝔼 p : (Fin n→ R) × (Fin m→ R),((cnt p.1 p.2 : ℝ) - n * m / Fintype.card R) ^ 2
      = n * m / Fintype.card R * (1 - 1 / Fintype.card R):=by
  have hc : (Fintype.card R : ℝ) ≠ 0:=by exact_mod_cast Fintype.card_ne_zero
  set c : ℝ := (Fintype.card R : ℝ)
  set k : R→ R→ ℝ := fun r x=>(if x=r then (1 : ℝ) else 0) - 1 / c
  have k0 : ∀ r,𝔼 x,k r x=0:=fun r=>by
    simp only [k]; rw [expect_sub_distrib,ex_hit,Fintype.expect_const,sub_self]
  have k2 : ∀ r,𝔼 x,k r x ^ 2=1 / c * (1 - 1 / c):=by
    intro r
    have : ∀ x,k r x ^ 2=(1 - 2 / c) * (if x=r then (1 : ℝ) else 0) + 1 / c ^ 2:=by
      intro x; simp only [k]; split_ifs <;> field_simp <;> ring
    simp only [this]
    rw [expect_add_distrib,← mul_expect,ex_hit,Fintype.expect_const]
    simp only [show (Fintype.card R : ℝ)=c from rfl]
    field_simp; ring
  have s0 : ∀ x,𝔼 r,k r x=0:=fun x=>by
    have : ∀ r,k r x=k x r:=fun r=>by simp only [k,eq_comm]
    simp only [this]; exact k0 x
  have e : ∀ p : (Fin n→ R) × (Fin m→ R),(cnt p.1 p.2 : ℝ) - n * m / c = ∑ i,∑ j,k (p.1 i) (p.2 j):=by
    intro p
    have : (cnt p.1 p.2 : ℝ) = ∑ i,∑ j,if p.2 j=p.1 i then (1 : ℝ) else 0:=by
      rw [← Fintype.sum_prod_type' (f := fun i j => if p.2 j = p.1 i then (1 : ℝ) else 0), sum_boole]
      simp only [cnt,eq_comm]
    simp only [k,sum_sub_distrib,this,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  simp only [e]
  have h0 : ∀ g : Fin m→ R,𝔼 r,∑ j,k r (g j)=0:=fun g=>by
    rw [expect_sum_comm]; simp [s0]
  have sw : ∀ F : (Fin n→ R) × (Fin m→ R)→ ℝ,𝔼 p,F p = 𝔼 g,𝔼 f,F (f,g):=fun F=>by
    rw [ex_prod,expect_comm]
  constructor
  · rw [sw]
    have : ∀ g : Fin m→ R,𝔼 f : Fin n→ R,∑ i,∑ j,k (f i) (g j)=0 :=
      fun g=>(iid_sq (fun r => ∑ j,k r (g j)) (h0 g) n).1
    simp only [this,Finset.expect_const_zero]
  · rw [sw]
    have : ∀ g : Fin m→ R,𝔼 f : Fin n→ R,(∑ i,∑ j,k (f i) (g j)) ^ 2
        = n * 𝔼 r,(∑ j,k r (g j)) ^ 2:=fun g=>(iid_sq (fun r => ∑ j,k r (g j)) (h0 g) n).2
    simp only [this]
    rw [← mul_expect,expect_comm]
    have : ∀ r,𝔼 g : Fin m→ R,(∑ j,k r (g j)) ^ 2=m * (1 / c * (1 - 1 / c)):=fun r=>by
      rw [(iid_sq (k r) (k0 r) m).2,k2]
    simp only [this]
    rw [Fintype.expect_const]; ring
theorem cantelli {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R] (n m T : ℕ) (μ v : ℝ)
    (hμ : μ = n * m / Fintype.card R) (hv : v = μ * (1 - 1 / Fintype.card R)) (hT : (T : ℝ) - 1 < μ) :
    pT R n m T ≤ v / (v + (μ - T + 1) ^ 2):=by
  classical
  obtain ⟨h1,h2⟩:=cnt_var (R:=R) n m
  rw [← hμ] at h1 h2
  rw [← hv] at h2
  have ha : 0 < μ - T + 1:=by linarith
  set a := μ - T + 1
  have v0 : 0 ≤ v:=by rw [← h2]; exact expect_nonneg fun _ _=>by positivity
  have au : 0 < a + v / a:=by positivity
  have key : pT R n m T ≤ 𝔼 p : (Fin n→ R) × (Fin m→ R),
      ((v / a) ^ 2 - 2 * (v / a) * ((cnt p.1 p.2 : ℝ) - μ) + ((cnt p.1 p.2 : ℝ) - μ) ^ 2) / (a + v / a) ^ 2:=by
    refine ex_le_ex fun p => ?_
    have e : (v / a) ^ 2 - 2 * (v / a) * ((cnt p.1 p.2 : ℝ) - μ) + ((cnt p.1 p.2 : ℝ) - μ) ^ 2
        = (μ - cnt p.1 p.2 + v / a) ^ 2:=by ring
    rw [e]
    split_ifs with h
    · rw [le_div_iff₀ (by positivity), one_mul]
      have : (cnt p.1 p.2 : ℝ) + 1 ≤ T:=by exact_mod_cast h
      exact pow_le_pow_left₀ au.le (by simp only [a]; linarith) 2
    · positivity
  refine key.trans (le_of_eq ?_)
  rw [← expect_div,expect_add_distrib,expect_sub_distrib,← mul_expect,h1,h2,Fintype.expect_const]
  have : v + a ^ 2 ≠ 0:=by positivity
  field_simp
  ring
end ShrincsGolfCandidate.Match
end ExtractedSearchAll
section ExtractedSearchCaps
open Finset BigOperators
namespace ShrincsGolfCandidate.Match
open Shp
namespace Caps
def ckRoot (β n t e : ℕ) : Bool :=
 Nat.ble ((2 ^ β - 1) ^ n * 2 ^ 64) (t * (2 ^ β) ^ n) && Nat.ble t (2 ^ 64) && Nat.ble n (2 ^ β) &&
  Nat.ble ((t * 2 ^ β + (2 ^ 64 - t) * n) ^ n * 2 ^ (e + 10)) (1023 * (2 ^ 64 * 2 ^ β) ^ n)
theorem ckRoot_sound (β n t e : ℕ) (h : ckRoot β n t e=true) :
   pT (Fin (2 ^ β)) n n 1 ≤ 1023 / 2 ^ (e + 10):=by
 simp only [ckRoot,Bool.and_eq_true,Nat.ble_eq] at h
 obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=h
 have one : 1 ≤ 2 ^ β := Nat.one_le_two_pow
 have : Nonempty (Fin (2 ^ β)):=⟨⟨0,by omega⟩⟩
 have h1' : ((2 : ℝ) ^ β - 1) ^ n * 2 ^ 64 ≤ t * (2 ^ β) ^ n := by
   have : (((2 ^ β - 1) ^ n * 2 ^ 64 : ℕ) : ℝ) ≤ ((t * (2 ^ β) ^ n : ℕ) : ℝ):=Nat.cast_le.2 h1
   rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub one] at this
   push_cast at this; norm_num at this ⊢; exact this
 have h2' : (t : ℝ) ≤ 2 ^ 64 := by exact_mod_cast h2
 have h4' : (((t : ℝ) * 2 ^ β + (2 ^ 64 - t) * n) ^ n * 2 ^ (e + 10)) ≤ 1023 * (2 ^ 64 * 2 ^ β) ^ n := by
   have : (((t * 2 ^ β + (2 ^ 64 - t) * n) ^ n * 2 ^ (e + 10) : ℕ) : ℝ) ≤
     ((1023 * (2 ^ 64 * 2 ^ β) ^ n : ℕ) : ℝ):=Nat.cast_le.2 h4
   rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h2] at this
   push_cast at this; norm_num at this ⊢; exact this
 have := pT_one_le (R := Fin (2 ^ β)) n n (by simpa using h3) (t / 2 ^ 64)
   (by rw [div_le_one (by positivity)]; exact h2') (by
     rw [Fintype.card_fin,le_div_iff₀ (by positivity)]
     have e1 : (1 - 1 / (((2 ^ β : ℕ)) : ℝ))=((2 : ℝ) ^ β - 1) / 2 ^ β := by push_cast; field_simp
     rw [e1,div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
     exact h1')
 refine this.trans ?_
 rw [Fintype.card_fin,le_div_iff₀ (by positivity)]
 have e2 : (t : ℝ) / 2 ^ 64 + (1 - t / 2 ^ 64) * (n / ((2 ^ β : ℕ) : ℝ))
     = (t * 2 ^ β + (2 ^ 64 - t) * n) / (2 ^ 64 * 2 ^ β):=by push_cast; field_simp
 rw [e2,div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
 exact h4'
noncomputable def jt (κ : ℝ) (b m n : ℕ) : ℝ := pT (Fin (2 ^ b)) m m n
 + ((4 * m : ℕ) : ℝ) ^ 2 * (κ * pE b m n) + ((4 * m : ℕ) : ℝ) ^ 4 * κ ^ 2
lemma pE_le (b m n : ℕ) : pE b m n ≤ pT (Fin (2 ^ b)) (m - 2) (m - 2) n:=by
 have : Nonempty (Fin (2 ^ b)):=⟨⟨0,by positivity⟩⟩
 exact max_le (pT_anti le_rfl (by omega) n) (max_le (pT_anti (by omega) (by omega) n) (pT_anti (by omega) le_rfl n))
lemma jt_le (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) (b m n e : ℕ) (hm : m ≤ 8000) (he : e ≤ 180)
  (h1 : pT (Fin (2 ^ b)) m m n ≤ 1023 / 2 ^ (e + 10))
  (h2 : pT (Fin (2 ^ b)) (m - 2) (m - 2) n ≤ 1023 / 2 ^ (100 + 10)) : jt κ b m n ≤ 1 / 2 ^ e:=by
 have hm' : ((4 * m : ℕ) : ℝ) ≤ 2 ^ 15 := by
  have : 4 * m ≤ 2 ^ 15:=by omega
  exact_mod_cast this
 have e0 : 0 ≤ pE b m n:=(pr_nonneg _).trans (le_max_left _ _)
 have a1 : κ * pE b m n ≤ 1 / 2 ^ 126 * (1023 / 2 ^ (100 + 10)) :=
  mul_le_mul hv ((pE_le b m n).trans h2) e0 (by positivity)
 have a2 : ((4 * m : ℕ) : ℝ) ^ 2 * (κ * pE b m n) ≤ (2 ^ 15) ^ 2 * (1 / 2 ^ 126 * (1023 / 2 ^ (100 + 10))) :=
  (mul_le_mul_of_nonneg_left a1 (by positivity)).trans (by gcongr)
 have a3 : ((4 * m : ℕ) : ℝ) ^ 4 * κ ^ 2 ≤ (2 ^ 15) ^ 4 * (1 / 2 ^ 126) ^ 2:=by gcongr
 have a4 : (2 ^ 15 : ℝ) ^ 2 * (1 / 2 ^ 126 * (1023 / 2 ^ (100 + 10))) + (2 ^ 15) ^ 4 * (1 / 2 ^ 126) ^ 2
   ≤ 1 / 2 ^ (180 + 10):=by norm_num
 have a5 : (1 : ℝ) / 2 ^ (180 + 10) ≤ 1 / 2 ^ (e + 10) :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
 have a6 : (1 : ℝ) / 2 ^ e=1023 / 2 ^ (e + 10) + 1 / 2 ^ (e + 10):=by rw [pow_add]; field_simp; norm_num
 unfold jt
 linarith
lemma jt_zero (κ : ℝ) (κ0 : 0 ≤ κ) (hv : κ ≤ 1 / 2 ^ 126) (m n : ℕ) (hm : m ≤ 64) (h : n ≤ m * (m - 2)) (h' : n ≤ (m - 1) * (m - 1))
  (h'' : n ≤ m * m) : jt κ 0 m n ≤ 1 / 2 ^ 200 := by
 have z : ∀ i j,n ≤ i * j→ pT (Fin (2 ^ 0)) i j n=0:=by
  intro i j hij
  have : ∀ p : (Fin i→ Fin (2 ^ 0)) × (Fin j→ Fin (2 ^ 0)),cnt p.1 p.2=i * j:=by
   intro p
   have e : ∀ q : Fin i × Fin j,p.1 q.1=p.2 q.2:=fun q=>Subsingleton.elim (α := Fin 1) _ _
   simp [cnt,e]
  rw [pT,pr_congr (Q:=fun _=>False) fun p=>by rw [this]; simpa using hij]
  simp [pr]
 have pe : pE 0 m n=0:=by
  rw [pE,z _ _ (by rw [mul_comm]; exact h),z _ _ h',z _ _ h]; simp
 have hm' : ((4 * m : ℕ) : ℝ) ≤ 2 ^ 8 := by
  have : 4 * m ≤ 2 ^ 8:=by omega
  exact_mod_cast this
 have a3 : ((4 * m : ℕ) : ℝ) ^ 4 * κ ^ 2 ≤ (2 ^ 8) ^ 4 * (1 / 2 ^ 126) ^ 2:=by gcongr
 rw [jt,z _ _ h'',pe]
 norm_num at a3 ⊢
 linarith
def tot (L : List (ℕ × ℕ × ℕ × ℕ)) : Shp→ Option ℕ
 | tip _=>some 0
 | join b n l r => match L.find? (fun e => e.1 == b && e.2.1 == l.cap && e.2.2.1 == n), tot L l, tot L r with
   | some e,some x,some y=>some (x + y + e.2.2.2)
   | _,_,_=>none
lemma errF_le (κ : ℝ) (L : List (ℕ × ℕ × ℕ × ℕ)) (hL : ∀ e ∈ L,jt κ e.1 e.2.1 e.2.2.1 ≤ e.2.2.2 / 2 ^ 200) :
   ∀ (s : Shp) (k : ℕ),tot L s=some k→ errF κ s ≤ k / 2 ^ 200
 | tip _,k,h=>by
   simp only [tot,Option.some.injEq] at h
   simp [errF,← h]
 | join b n l r,k,h=>by
   unfold tot at h
   split at h
   · rename_i e x y h1 h2 h3
     have m:=List.mem_of_find?_eq_some h1
     have p:=List.find?_some h1
     simp only [Bool.and_eq_true,beq_iff_eq] at p
     obtain ⟨⟨p1,p2⟩,p3⟩:=p
     have a:=hL e m
     rw [p1,p2,p3] at a
     have b1:=errF_le κ L hL l x h2
     have b2:=errF_le κ L hL r y h3
     simp only [Option.some.injEq] at h
     rw [← h]; push_cast
     have : errF κ (join b n l r)=errF κ l + errF κ r + jt κ b l.cap n:=rfl
     rw [this,add_div,add_div]
     linarith
   · simp at h
end Caps
end ShrincsGolfCandidate.Match
end ExtractedSearchCaps
end

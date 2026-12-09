import ShrincsGolfCandidate.S2795.PairKDSound

/-!
# Counting lemma for the second moment (`KLaw.lean`)

For fixed leaves `r` the number of covered (own words, target word) is `cC (open levels) (own signatures per distance)`. Its square is therefore
summed over the leaves in product form: own signatures times other signatures, one term for each set of open levels.
-/
namespace P512S
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
open Finset
section
attribute [local instance 10] Classical.propDecidable

/-- Distance class of a leaf: level of the parting, 3 at the same leaf. -/
def cls (l x : Leaf) : Fin 4 := if x = l then 3 else Fin.ofNat 4 (dvl l x)
/-- Words of one own signature per distance class. -/
def W4 (a b c : ℕ) : Fin 4 → ℕ := ![wd 0 a b c, wd 1 a b c, wd 2 a b c, Tc a b c]

theorem cls_ne : ∀ l x : Leaf, x ≠ l → (cls l x).val = dvl l x := by decide +kernel

theorem own_cls (a b c : ℕ) (l x : Leaf) : ∑ w, ind (okS ![a, b, c] l x w) = W4 a b c (cls l x) := by
  rw [own_leaf]
  by_cases h : x = l
  · subst h
    have : agree 3 x x := rfl
    rw [if_pos this, show cls x x = 3 from if_pos rfl]; rfl
  · obtain ⟨h4, h3, h2, h1⟩ := dvl_agree l x (Ne.symm h)
    have e := cls_ne l x h
    simp only [h3, h2, h1, if_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    generalize cls l x = k at e
    generalize dvl l x = d at e h4
    subst e
    fin_cases k <;> simp [W4, wd] at h4 ⊢ <;> congr

/-! ### Own signatures: sums over functions by number of values per class -/

/-- Number of values per class. -/
def cnt {F : Type} [Fintype F] (l : Leaf) (r : F → Leaf) : Fin 4 → ℕ := ∑ i, Pi.single (cls l (r i)) 1

theorem prod_cnt {F : Type} [Fintype F] (l : Leaf) (r : F → Leaf) (f : Fin 4 → ℤ) : ∏ i, f (cls l (r i)) = ∏ j, f j ^ cnt l r j := by
  simp only [cnt, Finset.sum_apply, ← Finset.prod_pow_eq_pow_sum]
  rw [prod_comm]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_eq_single (cls l (r i)) (fun j _ hj => by rw [Pi.single_eq_of_ne hj, pow_zero]) (fun h => absurd (mem_univ _) h), Pi.single_eq_same, pow_one]

abbrev Fk := (Fin 4 → ℕ) → ℤ
/-- Shift in one class, times a weight. -/
def Sh (j : Fin 4) (u : ℤ) : Module.End ℤ Fk where
  toFun c k := u * c (k + Pi.single j 1)
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

theorem Sh_comm (i j : Fin 4) (u v : ℤ) : Commute (Sh i u) (Sh j v) := by
  refine LinearMap.ext fun c => funext fun k => ?_
  change u * (v * c (k + Pi.single i 1 + Pi.single j 1)) = v * (u * c (k + Pi.single j 1 + Pi.single i 1))
  rw [add_right_comm]; ring
theorem Sh_pow (j : Fin 4) (u : ℤ) (n : ℕ) (c : Fk) (k : Fin 4 → ℕ) : (Sh j u ^ n) c k = u ^ n * c (k + Pi.single j n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change u * (Sh j u ^ n) c (k + Pi.single j 1) = _
    rw [ih, add_assoc, ← Pi.single_add, add_comm 1 n]; ring

theorem sum_op (l : Leaf) (w : Leaf → ℤ) (c : Fk) (n : ℕ) (k : Fin 4 → ℕ) :
    ∑ r : Fin n → Leaf, c (k + cnt l r) * ∏ i, w (r i) = ((∑ x, Sh (cls l x) (w x)) ^ n) c k := by
  induction n generalizing k with
  | zero => simp [cnt]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, LinearMap.sum_apply, Finset.sum_apply, ← (Fin.consEquiv fun _ => Leaf).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    change _ = w x * ((∑ x, Sh (cls l x) (w x)) ^ n) c (k + Pi.single (cls l x) 1)
    rw [← ih, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, cnt, Fin.sum_univ_succ, add_assoc]
    ring

/-- Weight of one class. -/
noncomputable def uc (l : Leaf) (w : Leaf → ℤ) (j : Fin 4) : ℤ := ∑ x, if cls l x = j then w x else 0

theorem op_four (l : Leaf) (w : Leaf → ℤ) : ∑ x, Sh (cls l x) (w x) = Sh 0 (uc l w 0) + (Sh 1 (uc l w 1) + (Sh 2 (uc l w 2) + Sh 3 (uc l w 3))) := by
  refine LinearMap.ext fun c => funext fun k => ?_
  rw [LinearMap.sum_apply, Finset.sum_apply]
  change ∑ x, w x * c (k + Pi.single (cls l x) 1) = uc l w 0 * c (k + Pi.single 0 1) + (uc l w 1 * c (k + Pi.single 1 1) +
    (uc l w 2 * c (k + Pi.single 2 1) + uc l w 3 * c (k + Pi.single 3 1)))
  simp only [uc, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  generalize cls l x = j
  fin_cases j <;> simp

/-- **Own signatures**: a function of the class numbers, summed over all leaves. -/
theorem sum_cnt {F : Type} [Fintype F] [DecidableEq F] (l : Leaf) (w : Leaf → ℤ) (c : Fk) : ∑ r : F → Leaf, c (cnt l r) * ∏ i, w (r i) =
    ∑ i ∈ range (Fintype.card F + 1), ∑ j ∈ range (Fintype.card F - i + 1), ∑ k ∈ range (Fintype.card F - i - j + 1),
      (((Fintype.card F).choose i * (Fintype.card F - i).choose j * (Fintype.card F - i - j).choose k : ℕ) : ℤ) *
        (c ![i, j, k, Fintype.card F - i - j - k] * (uc l w 0 ^ i * (uc l w 1 ^ j * (uc l w 2 ^ k * uc l w 3 ^ (Fintype.card F - i - j - k))))) := by
  generalize hn : Fintype.card F = n
  have e := Fintype.equivFinOfCardEq hn
  have h0 : ∑ r : F → Leaf, c (cnt l r) * ∏ i, w (r i) = ∑ r : Fin n → Leaf, c (cnt l r) * ∏ i, w (r i) := by
    refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl Leaf)) _ _ fun r => ?_
    have h1 : cnt l r = cnt l (e.arrowCongr (Equiv.refl Leaf) r) := by
      unfold cnt
      exact Fintype.sum_equiv e _ _ fun i => by simp
    rw [h1]
    congr 1
    exact Fintype.prod_equiv e _ _ fun i => by simp
  have h := sum_op l w c n 0
  simp only [zero_add] at h
  rw [h0, h, op_four, (((Sh_comm 0 1 _ _).add_right ((Sh_comm 0 2 _ _).add_right (Sh_comm 0 3 _ _)))).add_pow, LinearMap.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [((Sh_comm 1 2 _ _).add_right (Sh_comm 1 3 _ _)).add_pow, mul_sum, sum_mul, LinearMap.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [(Sh_comm 2 3 _ _).add_pow, mul_sum, sum_mul, mul_sum, sum_mul, LinearMap.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  simp only [Module.End.mul_apply, Module.End.natCast_apply, map_nsmul, Pi.smul_apply, Sh_pow]
  have e : (0 + Pi.single 0 i + Pi.single 1 j + Pi.single 2 k + Pi.single 3 (n - i - j - k) : Fin 4 → ℕ) = ![i, j, k, n - i - j - k] := by
    funext t; fin_cases t <;> simp
  rw [e]
  simp only [nsmul_eq_mul]
  push_cast; ring

/-! ### Other signatures: the set of open levels -/

/-- Levels that the other signatures leave open. -/
noncomputable def opn {F : Type} (l : Leaf) (r : F → Leaf) : Finset (Fin 3) := univ.filter fun d => ¬ ∀ x ∈ Dl l d, ∃ i, r i = x

/-- Other signatures that leave exactly the levels `S` open. -/
noncomputable def EW (l : Leaf) (w : Leaf → ℤ) (b : ℕ) (S : Finset (Fin 3)) : ℤ := ∑ T, if S ⊆ T then (-1) ^ (T \ S).card * FW l T w b else 0

theorem ex_chk : ∀ N S : Finset (Fin 3), (∑ T, if S ⊆ T then (-1) ^ (T \ S).card * (if T ⊆ N then 1 else 0) else 0 : ℤ) = if N = S then 1 else 0 := by
  decide +kernel

theorem foreignE {F : Type} [Fintype F] [DecidableEq F] (l : Leaf) (S : Finset (Fin 3)) (w : Leaf → ℤ) :
    ∑ r : F → Leaf, (if opn l r = S then 1 else 0) * ∏ i, w (r i) = EW l w (Fintype.card F) S := by
  have e1 : ∀ (r : F → Leaf) T, ind (∀ d ∈ T, ¬ ∀ x ∈ Dl l d, ∃ i, r i = x) = if T ⊆ opn l r then 1 else 0 := fun r T => by
    have : (∀ d ∈ T, ¬ ∀ x ∈ Dl l d, ∃ i, r i = x) ↔ T ⊆ opn l r := by
      simp only [opn, subset_iff, mem_filter, mem_univ, true_and]
    rw [ind_iff this]; unfold ind; congr
  unfold EW
  simp_rw [← foreignW, e1]
  have e2 : ∀ r : F → Leaf, (if opn l r = S then 1 else 0 : ℤ) = ∑ T, if S ⊆ T then (-1) ^ (T \ S).card * (if T ⊆ opn l r then 1 else 0) else 0 := fun r => by
    have := ex_chk (opn l r) S
    convert this.symm
  simp_rw [e2, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  split_ifs
  · rw [mul_sum]; exact sum_congr rfl fun r _ => by ring
  · simp

/-! ### The second moment -/
variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- Covered (own words, target word), if the other signatures leave the levels `S` open and `k j` own signatures have distance class `j`. -/
noncomputable def cC (S : Finset (Fin 3)) (k : Fin 4 → ℕ) : ℤ := ∑ a ∈ range 10, ∑ b ∈ range 10, ∑ c ∈ range 8,
  if fl a b c ⊆ S then nu (fun a b c => (gT a b c : ℤ)) a b c * ∏ j, (W4 a b c j : ℤ) ^ k j else 0

/-- **Fixed leaves.** -/
theorem fixR (M : Finset Z) (l : Leaf) (r : Z → Leaf) : ∑ v : M → Wd, (tw M l r v : ℤ) =
    cC (opn l fun i : {i // i ∉ M} => r i) (cnt l fun i : M => r i) := by
  have c0 : ∀ v, tau M l r v 0 ≤ 9 := fun v => tau_cap M l r v 0
  have c1 : ∀ v, tau M l r v 1 ≤ 9 := fun v => tau_cap M l r v 1
  have c2 : ∀ v, tau M l r v 2 ≤ 7 := fun v => tau_cap M l r v 2
  have e : ∀ v, (tw M l r v : ℤ) = (fun a b c => (gT a b c : ℤ)) (tau M l r v 0) (tau M l r v 1) (tau M l r v 2) := fun v =>
    congrArg Nat.cast (if_pos ⟨Nat.lt_succ_of_le (c0 v), Nat.lt_succ_of_le (c1 v), Nat.lt_succ_of_le (c2 v)⟩ : gT _ _ _ = tw M l r v).symm
  simp_rw [e, fun v => mob (fun a b c => (gT a b c : ℤ)) (n0 := 10) (n1 := 10) (n2 := 8) (fun b c => by simp [gT]) (fun a c => by simp [gT])
    (fun a b => by simp [gT]) ((c0 v).trans (by norm_num : 9 ≤ 10)) ((c1 v).trans (by norm_num : 9 ≤ 10)) ((c2 v).trans (by norm_num : 7 ≤ 8))]
  unfold cC
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c hc => ?_
  rw [mem_range] at ha hb hc
  rw [← mul_sum]
  let t : Fin 3 → ℕ := ![a, b, c]
  have ht : ∀ j, t j ≤ cp j + 1 := fun j => by fin_cases j <;> simp [t, cp] <;> omega
  have hF : (∀ j ∈ (univ.filter fun j => t j ≤ cp j), ¬ ∀ x ∈ Dl l j, ∃ i : {i : Z // i ∉ M}, r i = x) ↔
      fl a b c ⊆ opn l fun i : {i // i ∉ M} => r i := by
    simp only [opn, subset_iff, mem_filter, mem_univ, true_and, fl, t]
  have e2 : ∀ v : M → Wd, ind (tau M l r v 0 ≤ a) * ind (tau M l r v 1 ≤ b) * ind (tau M l r v 2 ≤ c) =
      (∏ i : M, ind (okS t l (r i) (v i))) * ind (fl a b c ⊆ opn l fun i : {i // i ∉ M} => r i) := fun v => by
    have h := tau_le M l r v t ht
    rw [← ind_and, ← ind_and, ind_iff (show _ ↔ ∀ j, tau M l r v j ≤ t j by
      rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]; simp [t, and_assoc]), ind_iff h, ind_and, ind_all, ind_iff hF]
  simp_rw [e2, ← sum_mul]
  have e3 : ∑ v : M → Wd, ∏ i : M, ind (okS t l (r i) (v i)) = ∏ j, (W4 a b c j : ℤ) ^ cnt l (fun i : M => r i) j := by
    rw [← prod_cnt l (fun i : M => r i) fun j => (W4 a b c j : ℤ)]
    simp_rw [← own_cls]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [e3]
  split_ifs with h
  · rw [ind_t h, mul_one]
  · rw [ind_f h, mul_zero, mul_zero]

/-- Own part of the second moment for the open levels `S`. -/
noncomputable def DW (l : Leaf) (w : Leaf → ℤ) (n : ℕ) (S : Finset (Fin 3)) : ℤ :=
  ∑ i ∈ range (n + 1), ∑ j ∈ range (n - i + 1), ∑ k ∈ range (n - i - j + 1), ((n.choose i * (n - i).choose j * (n - i - j).choose k : ℕ) : ℤ) *
    (cC S ![i, j, k, n - i - j - k] ^ 2 * (uc l w 0 ^ i * (uc l w 1 ^ j * (uc l w 2 ^ k * uc l w 3 ^ (n - i - j - k)))))

/-- **Counting lemma for the second moment**, any weight per leaf. -/
theorem countQ (M : Finset Z) (l : Leaf) (w : Leaf → ℤ) : ∑ r : Z → Leaf, (∑ v : M → Wd, (tw M l r v : ℤ)) ^ 2 * ∏ i, w (r i) =
    ∑ S, DW l w M.card S * EW l w (Fintype.card Z - M.card) S := by
  have e1 : ∀ r : Z → Leaf, (∑ v : M → Wd, (tw M l r v : ℤ)) ^ 2 * ∏ i, w (r i) = ∑ S,
      (cC S (cnt l fun i : M => r i) ^ 2 * ∏ i : M, w (r i)) *
        ((if opn l (fun i : {i // i ∉ M} => r i) = S then 1 else 0) * ∏ i : {i // i ∉ M}, w (r i)) := fun r => by
    rw [fixR, prod_split M, sum_eq_single (opn l fun i : {i // i ∉ M} => r i) (fun S _ hS => by rw [if_neg hS.symm]; ring)
      (fun h => absurd (mem_univ _) h), if_pos rfl]
    ring
  simp_rw [e1]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  have e2 := Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (fun i => i ∈ M) fun _ : Z => Leaf)
    (fun r => (cC S (cnt l fun i : M => r i) ^ 2 * ∏ i : M, w (r i)) *
        ((if opn l (fun i : {i // i ∉ M} => r i) = S then 1 else 0) * ∏ i : {i // i ∉ M}, w (r i)))
    (fun q => (cC S (cnt l q.1) ^ 2 * ∏ i, w (q.1 i)) * ((if opn l q.2 = S then 1 else 0) * ∏ i, w (q.2 i))) fun r => rfl
  rw [e2, Fintype.sum_prod_type]
  simp_rw [← mul_sum]
  have h1 := sum_cnt (F := M) l w fun k => cC S k ^ 2
  rw [Fintype.card_coe] at h1
  have h2 := foreignE (F := {i // i ∉ M}) l S w
  rw [Fintype.card_subtype_compl, Fintype.card_coe] at h2
  refine (sum_congr rfl fun x _ => congrArg _ h2).trans ?_
  rw [← sum_mul, h1]
  rfl
end
end P512S

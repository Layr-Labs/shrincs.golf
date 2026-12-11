import ShrincsGolfCandidate.S2795.PathOwn
import ShrincsGolfCandidate.S2795.PairED
/-! # The two codes of rounds 0 and 1, and the coefficients of the other signatures (`PathCode.lean`) -/
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
namespace P512E
open Finset
open ShrincsGolfCandidate.M167_2832.SplitFast (force force_eq force1 force1_eq nth mp mp_eq nth_map cond_ble)
open ShrincsGolfCandidate.M167_2832.SplitRun (force3)
open P512 (dt)
open P512S (rl force3_eq at3 dt_rl list_rl)

/-- Weighted words of rounds 0 and 1: 255 words each, matching `PairR0Def`/`PairR1Def`. -/
abbrev Om0 := P512S.Wd0
abbrev Om1 := P512S.Wd1
def dg0 (w : Om0) : Fin 4 → ℕ := P512S.dig0 w
def dg1 (w : Om1) : Fin 4 → ℕ := P512S.dig1 w
theorem card0 : Fintype.card Om0 = 255 := Fintype.card_fin 255
theorem card1 : Fintype.card Om1 = 255 := Fintype.card_fin 255
instance : Nonempty Om0 := ⟨0⟩
instance : Nonempty Om1 := ⟨0⟩

theorem f4 (p : Fin 4 → Prop) : (∀ j, p j) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 := by rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]; simp
private theorem cap0_ok : ∀ w : Om0, ∀ j : Fin 4, dg0 w j ≤ (![4, 6, 8, 8] : Fin 4 → ℕ) j := by decide +kernel
private theorem cap1_ok : ∀ w : Om1, ∀ j : Fin 4, dg1 w j ≤ (![6, 7, 7, 4] : Fin 4 → ℕ) j := by decide +kernel
private theorem nth_eq_get {α : Type} (d : α) : ∀ (l : List α) (n : ℕ), nth d l n = P512G.get d l n
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: t, n + 1 => nth_eq_get d t n
private theorem g4_eq (A : P512G.T4) (a b c d : ℕ) : g4 A a b c d = P512G.g4 A a b c d := by
  unfold g4 P512G.g4; simp only [nth_eq_get]

theorem code0 : CodeOK dg0 (g4 P512G.N0) 255 4 6 8 8 where
  cap := cap0_ok
  card := card0
  wb a ha b hb c hc d hd := by
    let t : ℕ → ℕ := fun k => if k = 0 then a else if k = 1 then b else if k = 2 then c else d
    have ht : ∀ k < 4, t k ≤ P512G.get 0 [4, 6, 8, 8] k + 1 := fun k hk => by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp [t, P512G.get_eq] <;> omega
    have hN := P512G.cd0.N t ht
    rw [g4_eq]
    symm
    change (P512G.g4 P512G.N0 (t 0) (t 1) (t 2) (t 3) : ℤ) = _
    rw [hN]
    unfold P512G.NN Tc
    refine sum_congr rfl fun w _ => ?_
    have hiff : (∀ k < 4, P512G.D0 w k < t k) ↔ (∀ j : Fin 4, dg0 w j < ![a, b, c, d] j) := by
      constructor
      · intro h j; have h' := h j.val j.isLt; fin_cases j <;> simpa [dg0, P512G.dig0_eq, t] using h'
      · intro h k hk
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · simpa [dg0, P512G.dig0_eq, t] using h 0
        · simpa [dg0, P512G.dig0_eq, t] using h 1
        · simpa [dg0, P512G.dig0_eq, t] using h 2
        · simpa [dg0, P512G.dig0_eq, t] using h 3
    by_cases h : ∀ k < 4, P512G.D0 w k < t k
    · rw [P512G.ind_t h, ind_t (hiff.mp h)]
    · rw [P512G.ind_f h, ind_f (fun h' => h (hiff.mpr h'))]
theorem code1 : CodeOK dg1 (g4 P512G.N1) 255 6 7 7 4 where
  cap := cap1_ok
  card := card1
  wb a ha b hb c hc d hd := by
    let t : ℕ → ℕ := fun k => if k = 0 then a else if k = 1 then b else if k = 2 then c else d
    have ht : ∀ k < 4, t k ≤ P512G.get 0 [6, 7, 7, 4] k + 1 := fun k hk => by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp [t, P512G.get_eq] <;> omega
    have hN := P512G.cd1.N t ht
    rw [g4_eq]
    symm
    change (P512G.g4 P512G.N1 (t 0) (t 1) (t 2) (t 3) : ℤ) = _
    rw [hN]
    unfold P512G.NN Tc
    refine sum_congr rfl fun w _ => ?_
    have hiff : (∀ k < 4, P512G.D1 w k < t k) ↔ (∀ j : Fin 4, dg1 w j < ![a, b, c, d] j) := by
      constructor
      · intro h j; have h' := h j.val j.isLt; fin_cases j <;> simpa [dg1, P512G.dig1_eq, t] using h'
      · intro h k hk
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · simpa [dg1, P512G.dig1_eq, t] using h 0
        · simpa [dg1, P512G.dig1_eq, t] using h 1
        · simpa [dg1, P512G.dig1_eq, t] using h 2
        · simpa [dg1, P512G.dig1_eq, t] using h 3
    by_cases h : ∀ k < 4, P512G.D1 w k < t k
    · rw [P512G.ind_t h, ind_t (hiff.mp h)]
    · rw [P512G.ind_f h, ind_f (fun h' => h (hiff.mpr h'))]

/-! ### Leaves by level -/
theorem lev8 : (∀ d : Fin 4, eL 8 d = ![1, 0, 0, 0] d ∧ rL 8 d = ![7, 4, 2, 1] d) ∧ tE 8 = 1 ∧ tR 8 = 14 := by decide +kernel
theorem lev4 : (∀ d : Fin 4, eL 4 d = ![2, 1, 0, 0] d ∧ rL 4 d = ![6, 3, 2, 1] d) ∧ tE 4 = 3 ∧ tR 4 = 12 := by decide +kernel
theorem ow1_eq (m W neg : ℕ) (k : List (List (List ℕ)) → ℕ) : ow1 m W neg k = k (OWT (g4 P512G.N1) 255 m W neg 6 7 7 4 ((2 ^ W) ^ 16 + 7) 4 2 1) := by
  unfold ow1 OWT; simp only [force_eq, force4_eq, force3_eq]; rfl
theorem ow0_eq (m W neg : ℕ) (k : List (List (List ℕ)) → ℕ) : ow0 m W neg k = k (OWT (g4 P512G.N0) 255 m W neg 4 6 8 8 (2 * (2 ^ W) ^ 16 + 6) ((2 ^ W) ^ 16 + 3) 2 1) := by
  unfold ow0 OWT; simp only [force_eq, force4_eq, force3_eq]; rfl
/-- Grid value of the program. -/
noncomputable def gV (N m W : ℕ) (T : ℤ) : ℤ := (gZ m (sN N) (2 ^ W) T.toNat : ℤ)
theorem own1 (m W : ℕ) {v w S : ℕ} (hv : v + w < 8) (hS : S < 16) : (at3 (OWT (g4 P512G.N1) 255 m W 0 6 7 7 4 ((2 ^ W) ^ 16 + 7) 4 2 1) v w S : ℤ) - at3 (OWT (g4 P512G.N1) 255 m W 1 6 7 7 4 ((2 ^ W) ^ 16 + 7) 4 2 1) v w S =
    OZ dg1 ![6, 7, 7, 4] 8 (gV 255 m W) (((2 ^ W) ^ 16 : ℕ) : ℤ) v w S := own_ok code1 (fun d => by rw [(lev8.1 d).1, (lev8.1 d).2]; fin_cases d <;> simp) m W hv hS
theorem own0 (m W : ℕ) {v w S : ℕ} (hv : v + w < 8) (hS : S < 16) : (at3 (OWT (g4 P512G.N0) 255 m W 0 4 6 8 8 (2 * (2 ^ W) ^ 16 + 6) ((2 ^ W) ^ 16 + 3) 2 1) v w S : ℤ) - at3 (OWT (g4 P512G.N0) 255 m W 1 4 6 8 8 (2 * (2 ^ W) ^ 16 + 6) ((2 ^ W) ^ 16 + 3) 2 1) v w S =
    OZ dg0 ![4, 6, 8, 8] 4 (gV 255 m W) (((2 ^ W) ^ 16 : ℕ) : ℤ) v w S := own_ok code0 (fun d => by rw [(lev4.1 d).1, (lev4.1 d).2]; fin_cases d <;> simp) m W hv hS

/-! ### Other signatures -/
/-- Coefficient of `((tE - i) V + (tR - j)) ^ b` for the levels `S`. -/
def cfZ (mo S i j : ℕ) : ℤ := ∑ Q ∈ (Sb4 S).powerset, (-1) ^ Q.card * (((nE mo Q).choose i * (-1) ^ i) * ((nR mo Q).choose j * (-1) ^ j))
/-- Shape and values of the coefficient lists. -/
def CfOK (mo tE tR : ℕ) (CP CN : List (List ℕ)) : Prop := ∀ S < 16, (nth [] CP S).length = (tE + 1) * (tR + 1) ∧ (nth [] CN S).length = (tE + 1) * (tR + 1) ∧
  ∀ i < tE + 1, ∀ j < tR + 1, cfZ mo S i j = ((nth 0 (nth [] CP S) (i * (tR + 1) + j) : ℕ) : ℤ) - (nth 0 (nth [] CN S) (i * (tR + 1) + j) : ℕ)
theorem cf1 : CfOK 8 1 14 CP1 CN1 := by unfold CfOK; decide +kernel
theorem cf0 : CfOK 4 3 12 CP0 CN0 := by unfold CfOK; decide +kernel
theorem nER : ∀ Q, (nE 8 Q ≤ 1 ∧ nR 8 Q ≤ 14) ∧ nE 4 Q ≤ 3 ∧ nR 4 Q ≤ 12 := by decide +kernel

theorem sum_rmul {R : Type} [AddCommMonoid R] (f : ℕ → R) (b : ℕ) : ∀ a, ∑ k ∈ range (a * b), f k = ∑ i ∈ range a, ∑ j ∈ range b, f (i * b + j)
  | 0 => by simp
  | a + 1 => by rw [Nat.succ_mul, sum_range_add, sum_rmul f b a, sum_range_succ]
theorem FS_cf {mo te tr : ℕ} (h1 : tE mo = te) (h2 : tR mo = tr) (hQ : ∀ Q, nE mo Q ≤ te ∧ nR mo Q ≤ tr) (S n : ℕ) (V : ℤ) :
    FS mo (Sb4 S) n 0 V = ∑ i ∈ range (te + 1), ∑ j ∈ range (tr + 1), cfZ mo S i j * ((te - i) * V + (tr - j)) ^ n := by
  unfold FS cfZ
  simp only [sum_mul]
  have e : ∀ Q : Finset (Fin 4), (-1 : ℤ) ^ Q.card * ∑ i ∈ range (nE mo Q + 1), ∑ j ∈ range (nR mo Q + 1), ((nE mo Q).choose i * (-1) ^ i) * ((nR mo Q).choose j * (-1) ^ j) * (0 + ((tE mo : ℤ) - i) * V + ((tR mo : ℤ) - j)) ^ n =
      ∑ i ∈ range (te + 1), ∑ j ∈ range (tr + 1), (-1) ^ Q.card * (((nE mo Q).choose i * (-1) ^ i) * ((nR mo Q).choose j * (-1) ^ j)) * ((te - i) * V + (tr - j)) ^ n := fun Q => by
    rw [h1, h2, mul_sum]
    refine (sum_subset (range_subset_range.mpr (Nat.succ_le_succ (hQ Q).1)) fun i _ hi => ?_).trans (sum_congr rfl fun i _ => ?_)
    · rw [mem_range] at hi; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · rw [mul_sum]
      refine (sum_subset (range_subset_range.mpr (Nat.succ_le_succ (hQ Q).2)) fun j _ hj => ?_).trans (sum_congr rfl fun j _ => ?_)
      · rw [mem_range] at hj; rw [Nat.choose_eq_zero_of_lt (show nR mo Q < j by omega)]; simp
      · rw [zero_add]; ring
  rw [sum_congr rfl fun Q _ => e Q, sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

theorem FS_nn {mo : ℕ} (hm : Mo mo) (S : Finset (Fin 4)) (n V : ℕ) : 0 ≤ FS mo S n 0 (V : ℤ) := by
  rw [← Fintype.card_fin n, ← foreign hm 0 S 0 (V : ℤ)]
  refine sum_nonneg fun r _ => mul_nonneg (ind_nn _) (prod_nonneg fun i _ => ?_)
  unfold yw; split_ifs <;> positivity

/-- **The program's table of other signatures.** -/
theorem frG_ok {mo te tr : ℕ} (hm : Mo mo) (h1 : tE mo = te) (h2 : tR mo = tr) (hQ : ∀ Q, nE mo Q ≤ te ∧ nR mo Q ≤ tr) {CP CN : List (List ℕ)} (hc : CfOK mo te tr CP CN) (q V : ℕ) {n S : ℕ} (hn : n ≤ q) (hS : S < 16) :
    ((nth 0 (nth [] (frG (bsL te tr V) CP CN q) n) S : ℕ) : ℤ) = FS mo (Sb4 S) n 0 V := by
  obtain ⟨l1, l2, c⟩ := hc S hS
  unfold frG
  rw [tb_rl, nth_rl _ _ (Nat.lt_succ_of_le hn), force1_eq, tb_rl, nth_rl _ _ hS]
  set K := (te + 1) * (tr + 1) with hK
  have b : mp (fun a => Nat.pow a n) (bsL te tr V) = rl K fun k => ((te - k / (tr + 1)) * V + (tr - k % (tr + 1))) ^ n := by unfold bsL; rw [tb_rl, mp_rl]; rfl
  have d : ∀ C : List ℕ, C.length = K → (dt C (rl K fun k => ((te - k / (tr + 1)) * V + (tr - k % (tr + 1))) ^ n) : ℤ) = ∑ i ∈ range (te + 1), ∑ j ∈ range (tr + 1), ((nth 0 C (i * (tr + 1) + j) : ℕ) : ℤ) * ((te - i) * V + (tr - j)) ^ n := fun C hC => by
    conv_lhs => rw [list_rl 0 C, hC]
    rw [dt_rl _ _ _ _ le_rfl, hK, sum_rmul]
    push_cast
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [mem_range] at hi hj
    have e1 : (i * (tr + 1) + j) / (tr + 1) = i := by rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]
    have e2 : (i * (tr + 1) + j) % (tr + 1) = j := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    rw [e1, e2, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  have nn := FS_nn hm (Sb4 S) n V
  have key : FS mo (Sb4 S) n 0 (V : ℤ) = (dt (nth [] CP S) (rl K fun k => ((te - k / (tr + 1)) * V + (tr - k % (tr + 1))) ^ n) : ℤ) - dt (nth [] CN S) (rl K fun k => ((te - k / (tr + 1)) * V + (tr - k % (tr + 1))) ^ n) := by
    rw [FS_cf h1 h2 hQ, d _ l1, d _ l2, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j hj => by rw [c i (mem_range.mp hi) j (mem_range.mp hj)]; ring
  rw [b]
  change ((dt _ _ - dt _ _ : ℕ) : ℤ) = _
  rw [key] at nn ⊢
  omega
end P512E

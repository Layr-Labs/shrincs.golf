-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairLastNum
import ShrincsGolfCandidate.S2795.PairChain
/-!
# Start integers of the pair table against the real last round (`LInv.lean`)

`startC Q S` compares the start tables `S` with the moments `lu`, `lv`. If it holds, `S` bounds the last round at every load `q ≤ Q` (`start_ok`).
-/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option linter.unusedSectionVars false
namespace P512L
open P512S PD0 P512
open ShrincsGolfCandidate.M167_2832.SplitFast (nth)
open Finset

noncomputable def upC : List ℕ → Bool := fun l => allL (fun a => Nat.ble (nth 0 l a) (nth 0 l (Nat.succ a))) (List.range 28)
theorem up_le {l : List ℕ} (h : upC l = true) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 28) : nth 0 l a ≤ nth 0 l b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact (ih (by omega)).trans (Nat.le_of_ble_eq_true (allL_ok h b (List.mem_range.mpr (by omega))))
theorem upu : upC lu = true := by decide +kernel
theorem upv : upC lv = true := by decide +kernel

/-- Largest owner load that the table reads at `(c, b)`. -/
noncomputable def top (c b : ℕ) : ℕ := cond (Nat.ble 8 c) (Nat.add c b) c
/-- `l a / 2 ^ 96` is at most the entry of `V`, at scale `2 ^ e`. -/
noncomputable def tabC (Q e : ℕ) (l : List ℕ) (V : T3) : Bool := fn (Nat.pow 2 e) fun x => fn (Nat.pow 2 96) fun y => allL (fun c => allL (fun b =>
  fn1 (nth [] (nth [] V c) b) fun r => fn (Nat.mul (nth 0 l (top c b)) x) fun z => allL (fun h => Nat.ble z (Nat.mul (nth 0 r h) y)) (List.range (Nat.succ (Nat.sub (Nat.sub Q c) b))))
    (List.range (Nat.succ (Nat.sub Q c)))) (List.range (Nat.succ (Nat.min Q 8)))
theorem tab_ok {Q e : ℕ} {l : List ℕ} {V : T3} (u : upC l = true) (h : tabC Q e l V = true) (hQ : Q ≤ 28) {a b c : ℕ} (hq : a + b + c ≤ Q) :
    ((nth 0 l a : ℕ) : ℚ) / 2 ^ 96 ≤ tabQ V e a b c := by
  unfold tabC at h
  simp only [fn_eq, fn1_eq] at h
  have h := Nat.le_of_ble_eq_true (allL_ok (allL_ok (allL_ok h (min a 8) (List.mem_range.mpr (show min a 8 < min Q 8 + 1 by omega))) (a + b - min a 8)
    (List.mem_range.mpr (show a + b - min a 8 < Q - min a 8 + 1 by omega))) c (List.mem_range.mpr (show c < Q - min a 8 - (a + b - min a 8) + 1 by omega)))
  have t : a ≤ top (min a 8) (a + b - min a 8) ∧ top (min a 8) (a + b - min a 8) ≤ 28 := by
    unfold top
    by_cases k : 8 ≤ min a 8
    · rw [Nat.ble_eq_true_of_le k, cond_true, Nat.add_eq]; omega
    · rw [Bool.eq_false_iff.mpr fun e => k (Nat.le_of_ble_eq_true e), cond_false]; omega
  have m := up_le u t.1 t.2
  change nth 0 l _ * 2 ^ e ≤ at3' V (min a 8) (a + b - min a 8) c * 2 ^ 96 at h
  have h := (Nat.mul_le_mul_right (2 ^ e) m).trans h
  unfold tabQ
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

/-- Products: `l a * l a' / 2 ^ 192 ≤ E a a' * w / 2 ^ e`. -/
noncomputable def prC (Q e w : ℕ) (l : List ℕ) (E : List (List ℕ)) : Bool := fn (Nat.pow 2 e) fun x => fn (Nat.pow 2 192) fun y => allL (fun a =>
  fn1 (nth [] E a) fun r => fn (Nat.mul (nth 0 l a) x) fun z => allL (fun b => Nat.ble (Nat.mul z (nth 0 l b)) (Nat.mul (Nat.mul (nth 0 r b) w) y)) (List.range (Nat.succ (Nat.sub Q a)))) (List.range (Nat.succ Q))
theorem pr_ok {Q e w : ℕ} {l : List ℕ} {E : List (List ℕ)} (h : prC Q e w l E = true) {a b : ℕ} (hq : a + b ≤ Q) :
    ((nth 0 l a : ℕ) : ℚ) / 2 ^ 96 * (((nth 0 l b : ℕ) : ℚ) / 2 ^ 96) ≤ ((nth 0 (nth [] E a) b : ℕ) : ℚ) * w / 2 ^ e := by
  unfold prC at h
  simp only [fn_eq, fn1_eq] at h
  have h := allL_ok (allL_ok h a (List.mem_range.mpr (show a < Q + 1 by omega))) b (List.mem_range.mpr (show b < Q - a + 1 by omega))
  simp only [Nat.mul_eq, Nat.pow_eq] at h
  have h := Nat.le_of_ble_eq_true h
  have h : ((nth 0 l a : ℕ) : ℚ) * 2 ^ e * ((nth 0 l b : ℕ) : ℚ) ≤ ((nth 0 (nth [] E a) b : ℕ) : ℚ) * w * 2 ^ 192 := by exact_mod_cast h
  rw [div_mul_div_comm, ← pow_add, show 96 + 96 = 192 from rfl, div_le_div_iff₀ (by positivity) (by positivity)]
  generalize (2 : ℚ) ^ 192 = z at *
  linarith

/-- **The check of the start integers.** -/
noncomputable def startC (Q : ℕ) (S : St) : Bool :=
  cond (tabC Q S.eW lu S.W) (cond (tabC Q S.eY lu S.Y) (cond (tabC Q S.eV lv S.V) (cond (prC Q (Nat.add S.eE 20) 1048577 lu S.E) (cond (prC Q (Nat.mul 2 S.h1) 1 lu S.n1.E)
    (cond (Nat.ble 65536 S.e2) (cond (Nat.ble 65536 S.e1) (cond (Nat.ble 65536 S.n1.be) (cond (Nat.ble 65536 S.n1.e1) (Nat.ble 65536 S.n1.e0) false) false) false) false) false) false) false) false) false

theorem one_pw {e : ℕ} (h : Nat.ble 65536 e = true) (n : ℕ) : 1 ≤ ((e : ℚ) / 2 ^ 16) ^ n := one_le_pow₀ (by
  rw [le_div_iff₀ (by positivity), one_mul]; have := Nat.le_of_ble_eq_true h; exact_mod_cast this)

variable {I : Type} [Fintype I] [DecidableEq I]
/-- **The start integers bound the real last round** at every load `q ≤ Q ≤ 28`, for any local table `KT`. -/
theorem start_ok {Q q : ℕ} (hq : q ≤ Q) (hQ : Q ≤ 28) {S : St} (c : startC Q S = true) (KT : T3) (hI : Fintype.card I = q) : InvP q KT S (I := I) lastP lastO := by
  unfold startC at c
  obtain ⟨cW, c⟩ := cond_tt c
  obtain ⟨cY, c⟩ := cond_tt c
  obtain ⟨cV, c⟩ := cond_tt c
  obtain ⟨cE, c⟩ := cond_tt c
  obtain ⟨cN, c⟩ := cond_tt c
  obtain ⟨c2, c⟩ := cond_tt c
  obtain ⟨c1, c⟩ := cond_tt c
  obtain ⟨n1, c⟩ := cond_tt c
  obtain ⟨n2, n3⟩ := cond_tt c
  have lq : ∀ (p : I → Owner) t, sA p t + sB p t + sH p t ≤ Q := fun p t => (lqI hI p t).trans hq
  have l28 : ∀ (p : I → Owner) t, sA p t ≤ 28 := fun p t => by have := lq p t; omega
  have nn : ∀ (V : T3) (e a b h : ℕ), 0 ≤ tabQ V e a b h := fun V e a b h => tabN_nn V e a b h
  have lp : ∀ (l : List ℕ) a, 0 ≤ ((nth 0 l a : ℕ) : ℚ) / 2 ^ 96 := fun l a => by positivity
  have tab : ∀ {V : T3} {e : ℕ}, tabC Q e lu V = true → ∀ (p : I → Owner) {t t' : Owner}, t.2.2 ≠ t'.2.2 →
      lastP p t t' ≤ tabQ V e (sA p t) (sB p t) (sH p t) * tabQ V e (sA p t') (sB p t') (sH p t') := fun h p t t' ht => by
    rw [lastP_diff p fun e => ht (by rw [e])]
    have r0 : 0 ≤ r1 (sA p t') := r1_nn p t'
    exact mul_le_mul ((num28 (l28 p t)).1.trans (tab_ok upu h hQ (lq p t))) ((num28 (l28 p t')).1.trans (tab_ok upu h hQ (lq p t'))) r0 (nn _ _ _ _ _)
  have two : ∀ (p : I → Owner) {t t' : Owner}, t ≠ t' → lastP p t t' ≤ ((nth 0 lu (sA p t) : ℕ) : ℚ) / 2 ^ 96 * (((nth 0 lu (sA p t') : ℕ) : ℚ) / 2 ^ 96) := fun p t t' ht => by
    rw [lastP_diff p ht]
    exact mul_le_mul (num28 (l28 p t)).1 (num28 (l28 p t')).1 (r1_nn p t') (lp _ _)
  have sm : ∀ (p : I → Owner) {t t' : Owner}, t ≠ t' → sA p t + sA p t' ≤ Q := fun p t t' ht => by
    unfold sA
    rw [← card_union_of_disjoint (dA p ht)]
    exact (card_le_univ _).trans (hI.le.trans hq)
  have fv : ∀ (f : FamL) g a b a' b' (h C : ℕ), 0 ≤ mrg (k1Q KT) (famQ f g) a b a' b' * (famQ f g).v ^ h * (famQ f g).u ^ C := fun f g a b a' b' h C => by
    unfold mrg Fam.v Fam.u famQ k1Q kdQ; positivity
  refine ⟨fun p t t' ht => ?_, fun p t t' ht => ?_, fun p t t' ht => tab cY p ht, fun p t => ?_, fun p t => nn _ _ _ _ _, fun p t t' hg ht => ?_, fun p t t' hl hg => ?_⟩
  · refine (tab cW p ht).trans ?_
    simp only [d0B, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have x := mul_nonneg (nn S.X S.eG (sA p t) (sB p t) (sH p t)) (nn S.X S.eG (sA p t') (sB p t') (sH p t'))
    have y := fv S.f1 S.g1 (sA p t) (sB p t) (sA p t') (sB p t') (sH p t + sH p t') (q - (clL p t).card - (clL p t').card)
    have z := fv S.f2 S.g2 (sA p t) (sB p t) (sA p t') (sB p t') (sH p t + sH p t') (q - (clL p t).card - (clL p t').card)
    linarith
  · refine (tab cW p ht).trans ?_
    simp only [d0B, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have x := mul_nonneg (nn S.G S.eG (sA p t) (sB p t) (sH p t)) (nn S.G S.eG (sA p t') (sB p t') (sH p t'))
    linarith
  · rw [lastP_same]
    exact (num28 (l28 p t)).2.trans (tab_ok upv cV hQ (lq p t))
  · refine (two p ht).trans ((pr_ok cE (sm p ht)).trans ?_)
    unfold m2E
    have a := one_pw c2 ((clG p t).card - sA p t - sA p t')
    have b := one_pw c1 (sH p t)
    have z : 0 ≤ ((nth 0 (nth [] S.E (sA p t)) (sA p t') : ℕ) : ℚ) * 1048577 / 2 ^ (S.eE + 20) := by positivity
    rw [mul_assoc]
    exact le_mul_of_one_le_right z (one_le_mul_of_one_le_of_one_le a b)
  · refine (two p fun e => hg (by rw [e])).trans ((pr_ok cN (sm p fun e => hg (by rw [e]))).trans ?_)
    simp only [m1B, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have y : 0 ≤ (famQ S.n2 S.h2).E (sA p t) (sA p t') * (famQ S.n2 S.h2).be ^ (sB p t + sB p t') * (famQ S.n2 S.h2).e1 ^ ((clL p t).card - (clG p t).card - (clG p t').card) *
        (famQ S.n2 S.h2).e0 ^ (q - (clL p t).card) := by unfold famQ; positivity
    refine le_add_of_le_of_nonneg ?_ y
    have a := one_pw n1 (sB p t + sB p t')
    have b := one_pw n2 ((clL p t).card - (clG p t).card - (clG p t').card)
    have d := one_pw n3 (q - (clL p t).card)
    unfold famQ
    rw [Nat.cast_one, mul_one, mul_assoc, mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le a (one_le_mul_of_one_le_of_one_le b d))
end P512L

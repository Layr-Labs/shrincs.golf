-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairMLoc
/-! Soundness of the kernel program of step M: different leaves. -/
set_option exponentiation.threshold 4000
set_option linter.unusedVariables false
namespace P512S
open PD0 P512
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_lt pack_mul pack_sum pack_add pack_succ pack_congr)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth nth_eq nth_map mp mp_eq cond_ble forceL_eq)
open Finset

/-! ### Integers -/
/-- Product part of one slot. -/
noncomputable def prVM (q : ℕ) (TS : List (List (List ℕ))) (X : ℕ → ℕ → ℕ → ℕ) (s h i : ℕ) : ℕ :=
  ∑ x ∈ range (s + 1), (∑ j ∈ range (s + 1 - x - x), tss TS s x j i * vv q X s h (x + j)) * vv q X s h x
/-- Merge part of one slot. -/
noncomputable def mgV (q d : ℕ) (KT TS : List (List (List ℕ))) (f : FamL) (s h i : ℕ) : ℕ :=
  ∑ x ∈ range (s / 2 + 1), ∑ j ∈ range (s + 1 - x - x), tss TS s x j i * pw (kU f) (2 ^ 24) (s - x - x - j) * ctE q d KT f h x j
noncomputable def ddV (q : ℕ) (z : MSc) (KT TS : List (List (List ℕ))) (f1 f2 : FamL) (W X : ℕ → ℕ → ℕ → ℕ) (s h i : ℕ) : ℕ :=
  prVM q TS W s h i * 2 ^ z.A + prVM q TS X s h i * 2 ^ z.B +
    (mgV q z.d1 KT TS f1 s h i * (pw (kO f1) (2 ^ 24) (q - s - h) * 2 ^ z.c1) + mgV q z.d2 KT TS f2 s h i * (pw (kO f2) (2 ^ 24) (q - s - h) * 2 ^ z.c2))

theorem prV_eq {Q q : ℕ} {K2 : List (List ℕ)} {TS : List (List (List ℕ))} (hC : mtC Q K2 TS = true) {s : ℕ} (hs : s ≤ Q) (X : ℕ → ℕ → ℕ → ℕ) (h : ℕ) :
    dt2 (nth [] TS s) (rl (s + 1) (vv q X s h)) = pack 256 (min s 8 + 1) (prVM q TS X s h) := by
  rw [(mtC_ok hC hs).2.1, dt2_rl _ _ _ _ fun x _ => by omega]
  simp only [pack_mul, pack_sum]
  rfl

theorem prV_lt {Q q : ℕ} (hq : q ≤ 28) {K2 : List (List ℕ)} {TS : List (List (List ℕ))} (hC : mtC Q K2 TS = true) {X : ℕ → ℕ → ℕ → ℕ}
    (hX : ∀ c b h, c ≤ 8 → c + b + h ≤ q → X c b h < 2 ^ 64) {s h : ℕ} (hs : s ≤ Q) (hh : s + h ≤ q) (i : ℕ) : prVM q TS X s h i ≤ 29 * (29 * (2 ^ 42 * 2 ^ 70) * 2 ^ 70) := by
  have t := (mtC_ok hC hs).2.2.2
  refine sum29 (by omega) fun x hx => Nat.mul_le_mul (sum29 (by omega) fun j hj => Nat.mul_le_mul (t x (by omega) j hj i).le ?_) ?_ <;>
  exact vv_lt hq hX hh (by omega)

theorem tsU_eq {Q q : ℕ} (hQ : q ≤ Q) {K2 : List (List ℕ)} {TS : List (List (List ℕ))} (hC : mtC Q K2 TS = true) (f : FamL) :
    tsU q TS (pws (kU f) (q + 1) (2 ^ 24)) = rl (q + 1) fun s => rl (s / 2 + 1) fun x => rl (s + 1 - x - x) fun j =>
      pack 256 (min s 8 + 1) fun i => tss TS s x j i * pw (kU f) (2 ^ 24) (s - x - x - j) := by
  unfold tsU
  rw [mp_eq, pws_eq]
  refine rl_congr rfl fun s hs => ?_
  rw [mp_eq]
  refine rl_congr rfl fun x hx => ?_
  rw [mp_eq]
  refine rl_congr rfl fun j hj => ?_
  have hs' : s < q + 1 := hs
  have hx' : x < s / 2 + 1 := hx
  have hj' : j < s + 1 - x - x := hj
  rw [(mtC_ok hC (show s ≤ Q by omega)).2.1, nth_map [] _ (by omega), nth_map 0 _ hj',
    show Nat.sub (Nat.sub (Nat.sub s x) x) j = s - x - x - j from rfl, nth_map 0 _ (by omega)]
  exact pack_mul _ _ _

theorem mgV_eq {q d s h : ℕ} (hs : s + h ≤ q) (KT TS : List (List (List ℕ))) (f : FamL) :
    ddt (rl (s / 2 + 1) fun x => rl (s + 1 - x - x) fun j => pack 256 (min s 8 + 1) fun i => tss TS s x j i * pw (kU f) (2 ^ 24) (s - x - x - j))
      (rl ((q - h) / 2 + 1) fun x => rl (q - h - x - x + 1) (ctE q d KT f h x)) = pack 256 (min s 8 + 1) (mgV q d KT TS f s h) := by
  rw [ddt_rl _ _ _ _ _ _ (by omega) fun x hx => by omega]
  simp only [pack_mul, pack_sum]
  rfl

theorem mgV_lt {Q q d : ℕ} (hq : q ≤ 28) {K2 : List (List ℕ)} {KT TS : List (List (List ℕ))} (hC : mtC Q K2 TS = true) {f : FamL}
    (he : ∀ h x i, h ≤ q → x ≤ (q - h) / 2 → i ≤ q - h - x - x → ctE q d KT f h x i < 2 ^ 66) (hu : ∀ n ≤ q, pw (kU f) (2 ^ 24) n < 2 ^ 46)
    {s h : ℕ} (hs : s ≤ Q) (hh : s + h ≤ q) (i : ℕ) : mgV q d KT TS f s h i ≤ 29 * (29 * (2 ^ 42 * 2 ^ 46 * 2 ^ 66)) := by
  have t := (mtC_ok hC hs).2.2.2
  exact sum29 (by omega) fun x hx => sum29 (by omega) fun j hj => Nat.mul_le_mul (Nat.mul_le_mul (t x (by omega) j hj i).le (hu _ (by omega)).le)
    (he _ _ _ (by omega) (by omega) (by omega)).le

/-- **Different leaves: the program computes `ddV` and no slot overflows.** -/
theorem mDD_ok {Q q : ℕ} (hQ : q ≤ Q) (hq : q ≤ 28) {K2 : List (List ℕ)} {KT TS : List (List (List ℕ))} (hC : mtC Q K2 TS = true) {z : MSc} {f1 f2 : FamL}
    {W X : List (List (List ℕ))} {w x : ℕ → ℕ → ℕ → ℕ} (hW : Rep q W w) (hX : Rep q X x) (bW : ∀ c b h, c ≤ 8 → c + b + h ≤ q → w c b h < 2 ^ 64)
    (bX : ∀ c b h, c ≤ 8 → c + b + h ≤ q → x c b h < 2 ^ 64) {k : List (List ℕ) → ℕ}
    (hk : mDD q z (binL q) (cntr q 65536 KT) TS f1 f2 W X k ≠ 0) :
    mDD q z (binL q) (cntr q 65536 KT) TS f1 f2 W X k = k (rl (q + 1) fun s => rl (q - s + 1) fun h => pack 256 (min s 8 + 1) (ddV q z KT TS f1 f2 w x s h)) ∧
      ∀ s h i, s + h ≤ q → ddV q z KT TS f1 f2 w x s h i < 2 ^ 253 := by
  unfold mDD at hk ⊢
  simp only [fn1_eq, fn2_eq, fn3_eq] at hk ⊢
  obtain ⟨b1, hk⟩ := cond_ne hk
  rw [cond_tr _ _ b1]
  obtain ⟨z1, b1⟩ := cond_tt b1
  obtain ⟨z2, b1⟩ := cond_tt b1
  obtain ⟨z3, z4⟩ := cond_tt b1
  replace z1 := Nat.le_of_ble_eq_true z1
  replace z2 := Nat.le_of_ble_eq_true z2
  replace z3 := Nat.le_of_ble_eq_true z3
  replace z4 := Nat.le_of_ble_eq_true z4
  obtain ⟨e1, t1, _⟩ := ctr_eq hq KT f1 hk
  rw [e1] at hk ⊢
  obtain ⟨e2, t2, _⟩ := ctr_eq hq KT f2 hk
  rw [e2] at hk ⊢
  obtain ⟨b5, hk⟩ := cond_ne hk
  rw [cond_tr _ _ b5]
  have pl : ∀ K, pws K (Nat.succ q) (Nat.pow 2 24) ∈ [pws (kU f1) (Nat.succ q) (Nat.pow 2 24), pws (kU f2) (Nat.succ q) (Nat.pow 2 24),
      pws (kO f1) (Nat.succ q) (Nat.pow 2 24), pws (kO f2) (Nat.succ q) (Nat.pow 2 24)] → ∀ n ≤ q, pw K (2 ^ 24) n < 2 ^ 46 := fun K hK n hn => by
    have := allL_ok b5 _ hK
    refine below_ok this ?_
    rw [pws_eq]
    exact mem_rl (f := pw K (Nat.pow 2 24)) (Nat.lt_succ_of_le hn)
  have p1 := pl (kU f1) (by simp)
  have p2 := pl (kU f2) (by simp)
  have p3 := pl (kO f1) (by simp)
  have p4 := pl (kO f2) (by simp)
  have lt : ∀ s h i, s + h ≤ q → ddV q z KT TS f1 f2 w x s h i < 2 ^ 253 := fun s h i hs => by
    have a1 := Nat.mul_le_mul (prV_lt hq hC bW (show s ≤ Q by omega) hs i) (Nat.pow_le_pow_right (n := 2) (by norm_num) z1)
    have a2 := Nat.mul_le_mul (prV_lt hq hC bX (show s ≤ Q by omega) hs i) (Nat.pow_le_pow_right (n := 2) (by norm_num) z2)
    have a3 := Nat.mul_le_mul (mgV_lt hq hC t1 p1 (show s ≤ Q by omega) hs i) (Nat.mul_le_mul (p3 (q - s - h) (by omega)).le (Nat.pow_le_pow_right (n := 2) (by norm_num) z3))
    have a4 := Nat.mul_le_mul (mgV_lt hq hC t2 p2 (show s ≤ Q by omega) hs i) (Nat.mul_le_mul (p4 (q - s - h) (by omega)).le (Nat.pow_le_pow_right (n := 2) (by norm_num) z4))
    exact (Nat.add_le_add (Nat.add_le_add a1 a2) (Nat.add_le_add a3 a4)).trans_lt (by norm_num)
  refine ⟨?_, lt⟩
  refine mapF_eq _ (fun s => rl (q - s + 1) fun h => pack 256 (min s 8 + 1) (ddV q z KT TS f1 f2 w x s h)) _ (fun s hs k => ?_) k
  rw [fn_eq]
  have hs' := List.mem_range.mp hs
  refine mapF_eq _ (fun h => pack 256 (min s 8 + 1) (ddV q z KT TS f1 f2 w x s h)) _ (fun h hh k => ?_) k
  have hh' : h < q - s + 1 := List.mem_range.mp hh
  rw [fn_eq]
  refine congrArg k ?_
  have u1 := ubar_eq (show s + h ≤ q by omega) hW
  have u2 := ubar_eq (show s + h ≤ q by omega) hX
  have T : ∀ f, nth [] (tsU q TS (pws (kU f) (q + 1) (2 ^ 24))) s = _ := fun f =>
    (congrArg (fun l => nth [] l s) (tsU_eq hQ hC f)).trans (nth_map [] _ (by omega))
  have v1 := (congrArg (dt2 (nth [] TS s)) u1).trans (prV_eq hC (show s ≤ Q by omega) w h)
  have v2 := (congrArg (dt2 (nth [] TS s)) u2).trans (prV_eq hC (show s ≤ Q by omega) x h)
  have E : ∀ f d, nth [] (rl (q + 1) fun h => rl ((q - h) / 2 + 1) fun x => rl (q - h - x - x + 1) (ctE q d KT f h x)) h = _ := fun f d => nth_map [] _ (by omega)
  have v3 := (congrArg₂ ddt (T f1) (E f1 z.d1)).trans (mgV_eq (show s + h ≤ q by omega) KT TS f1)
  have v4 := (congrArg₂ ddt (T f2) (E f2 z.d2)).trans (mgV_eq (show s + h ≤ q by omega) KT TS f2)
  have o : ∀ f, nth 0 (pws (kO f) (Nat.succ q) (Nat.pow 2 24)) (Nat.sub (Nat.sub q s) h) = pw (kO f) (2 ^ 24) (q - s - h) := fun f => by
    rw [pws_eq]; exact nth_map 0 _ (show q - s - h < q + 1 by omega)
  have fin : pack 256 (min s 8 + 1) (ddV q z KT TS f1 f2 w x s h) =
      pack 256 (min s 8 + 1) (prVM q TS w s h) * 2 ^ z.A + pack 256 (min s 8 + 1) (prVM q TS x s h) * 2 ^ z.B +
      (pack 256 (min s 8 + 1) (mgV q z.d1 KT TS f1 s h) * (pw (kO f1) (2 ^ 24) (q - s - h) * 2 ^ z.c1) +
        pack 256 (min s 8 + 1) (mgV q z.d2 KT TS f2 s h) * (pw (kO f2) (2 ^ 24) (q - s - h) * 2 ^ z.c2)) := by
    simp only [pack_mul, pack_add]; rfl
  rw [fin, ← v1, ← v2, ← v3, ← v4, ← o, ← o]
  rfl
end P512S

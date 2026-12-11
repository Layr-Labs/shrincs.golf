import ShrincsGolfCandidate.S2795.PairMStep
import ShrincsGolfCandidate.S2795.PairMProg
/-! Soundness of the contraction `ctr` of the merge terms. -/
set_option exponentiation.threshold 4000
set_option linter.unusedVariables false
namespace P512S
open PD0 P512
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_lt pack_mul pack_sum pack_add pack_succ pack_congr)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth nth_eq nth_map mp mp_eq cond_ble forceL_eq)
open Finset

theorem pack_mulL (W n c : ℕ) (f : ℕ → ℕ) : c * pack W n f = pack W n fun i => c * f i := by
  rw [mul_comm, pack_mul]; exact pack_congr fun i _ => mul_comm _ _

theorem below_ok {L : ℕ} {l : List ℕ} (h : below L l = true) {a : ℕ} (ha : a ∈ l) : a < L := Nat.le_of_ble_eq_true (allL_ok h a ha)
theorem min8 (s : ℕ) : cond (Nat.ble s 7) s 8 = min s 8 := by rw [cond_ble]; split_ifs <;> omega

theorem sum29 {n B : ℕ} {f : ℕ → ℕ} (hn : n ≤ 29) (h : ∀ i < n, f i ≤ B) : ∑ i ∈ range n, f i ≤ 29 * B :=
  (sum_le_card_nsmul _ _ B fun i hi => h i (mem_range.mp hi)).trans (by rw [card_range, smul_eq_mul]; exact Nat.mul_le_mul_right _ hn)

/-- Upper bound `a / b` by the rounded quotient. -/
theorem cdiv_ge (a : ℕ) {b : ℕ} (h : 0 < b) : (a : ℚ) / b ≤ (cdiv a b : ℕ) := by
  have e : a ≤ cdiv a b * b := by
    have d := Nat.div_add_mod (a + (b - 1)) b
    have m := Nat.mod_lt (a + (b - 1)) h
    change a ≤ (a + (b - 1)) / b * b
    rw [mul_comm]; omega
  rw [div_le_iff₀ (by exact_mod_cast h)]; exact_mod_cast e

/-! ### The one-target law with its weight -/
/-- Entry of `ktS`. -/
noncomputable def kS (q : ℕ) (KT : List (List (List ℕ))) (f : FamL) (s c x : ℕ) : ℕ :=
  cdiv (nth 0 (nth [] (cntr q 65536 KT) s) x / (2 ^ 384) ^ (min s 8 - c) % 2 ^ 128 * pw f.e0 (2 ^ 24) (s - x)) (2 ^ 38)

theorem ktS_eq (q : ℕ) (KT : List (List (List ℕ))) (f : FamL) : ktS q (cntr q 65536 KT) f = rl (q + 1) fun s => rl (min s 8 + 1) fun c => rl (s + 1) (kS q KT f s c) := by
  unfold ktS
  beta_reduce
  rw [mp_eq, pws_eq]
  refine rl_congr rfl fun s hs => ?_
  rw [mp_eq, n9]
  refine rl_congr rfl fun c hc => ?_
  rw [mp_eq]
  refine rl_congr rfl fun x hx => ?_
  rw [min8, show Nat.sub s x = s - x from rfl, nth_map 0 _ (by omega)]
  rfl

theorem kS_ge {Q q : ℕ} (hQ : q ≤ Q) (hq : q ≤ 28) {KT : List (List (List ℕ))} (hK : KTchk Q KT = true) (hl : lowR q 65536 (cntr q 65536 KT) = true)
    (f : FamL) (g : ℕ) {a b x : ℕ} (hs : a + b ≤ q) (hx : x ≤ a + b) :
    2 ^ 50 * (k1N KT a b x * (famN f g).e0 ^ (a + b - x)) ≤ kS q KT f (a + b) (min a 8) x := by
  refine le_trans ?_ (cdiv_ge _ (by positivity))
  have hi : 3 * (min (a + b) 8 - min a 8) + 0 < nS (a + b) := by rw [nS_eq]; omega
  have lt : ∀ i < nS (a + b), mm 65536 KT (a + b) x i < 2 ^ 128 := fun i hi =>
    ((single_le_sum (f := fun x => mm 65536 KT (a + b) x i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hx))).trans_lt
      (lowR_ok hQ hq hK hl _ hs i hi)).trans (by norm_num)
  have e : nth 0 (nth [] (cntr q 65536 KT) (a + b)) x / (2 ^ 384) ^ (min (a + b) 8 - min a 8) % 2 ^ 128 =
      mm 65536 KT (a + b) x (3 * (min (a + b) 8 - min a 8) + 0) := by
    rw [cntr_nth hQ hK, nth_map [] _ (by omega), nth_map 0 _ (by omega), p384]
    exact slot_pack lt hi
  rw [e]
  have m1 := mm_ge 65536 KT 0 a b x
  have m2 := pw_le f.e0 (a + b - x) (2 ^ 24)
  have ek : mK (kdN KT) ((65536 : ℕ) / 2 ^ 16 : ℚ) 0 a b x = k1N KT a b x := by
    unfold mK k1N; exact sum_congr rfl fun y _ => by norm_num
  rw [ek] at m1
  have k0 := k1N_nn KT a b x
  push_cast at m1 m2 ⊢
  rw [le_div_iff₀ (by positivity)]
  have := mul_le_mul m1 m2 (by positivity) (Nat.cast_nonneg _)
  refine le_trans (le_of_eq ?_) this
  simp only [famN]; ring

/-- Entry of `rowK`, 0 outside the table. -/
noncomputable def kv (q : ℕ) (KT : List (List (List ℕ))) (f : FamL) (z k x : ℕ) : ℕ := if z + k ≤ q ∧ x ≤ z + k then kS q KT f (z + k) (min z 8) x else 0

theorem rowK_eq {q : ℕ} (KT : List (List (List ℕ))) (f : FamL) (z k : ℕ) : rowK (ktS q (cntr q 65536 KT) f) z k =
    if z + k ≤ q then rl (z + k + 1) (kS q KT f (z + k) (min z 8)) else [] := by
  unfold rowK
  rw [min8, ktS_eq, show Nat.add z k = z + k from rfl]
  split_ifs with h
  · rw [nth_map [] _ (by omega), nth_map [] _ (by omega)]
  · have : nth [] (rl (q + 1) fun s => rl (min s 8 + 1) fun c => rl (s + 1) (kS q KT f s c)) (z + k) = [] := by
      rw [nth_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
    rw [this]; rfl

theorem rowK_nth {q : ℕ} (KT : List (List (List ℕ))) (f : FamL) (z k x : ℕ) : nth 0 (rowK (ktS q (cntr q 65536 KT) f) z k) x = kv q KT f z k x := by
  rw [rowK_eq]; unfold kv
  by_cases h : z + k ≤ q
  · by_cases h2 : x ≤ z + k
    · rw [if_pos h, if_pos ⟨h, h2⟩, nth_map 0 _ (by omega)]
    · rw [if_pos h, if_neg (by tauto), nth_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
  · rw [if_neg h, if_neg (by tauto)]; rfl

theorem axp_eq (p : ℕ) (k : List ℕ → ℕ) : ∀ (r : List ℕ) (m : ℕ) (f : ℕ → ℕ), r.length ≤ m → axp p r (rl m f) k = k (rl m fun i => f i + nth 0 r i * p) := by
  intro r
  induction r generalizing k with
  | nil => intro m f _; exact congrArg k (rl_congr rfl fun i _ => by simp [nth_eq])
  | cons a r ih =>
    intro m f h
    obtain ⟨m, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by simp at h; omega⟩
    have e : axp p (a :: r) (rl (m + 1) f) k = axp p r (tl (rl (m + 1) f)) fun t => k ((nth 0 (rl (m + 1) f) 0 + a * p) :: t) := rfl
    rw [e, tl_rl, ih _ m _ (by simpa using h), nth_map 0 _ (by omega), rl_succ]
    refine congrArg k (congrArg₂ List.cons ?_ (rl_congr rfl fun i _ => ?_))
    · rw [nth_eq]; rfl
    · rw [nth_eq, nth_eq]; rfl

/-- Slots of `PK[b][x]`. -/
noncomputable def pv (q : ℕ) (KT : List (List (List ℕ))) (f : FamL) (b x i : ℕ) : ℕ := if i = 0 then ∑ z ∈ range (q + 1), kv q KT f z b x else kv q KT f (i - 1) b x

theorem pack_salt (W : ℕ) (f : ℕ → ℕ) (n : ℕ) : ∑ z ∈ range n, f z * ((2 ^ W) ^ (z + 1) + 1) =
    pack W (n + 1) fun i => if i = 0 then ∑ z ∈ range n, f z else f (i - 1) := by
  rw [pack_succ]
  generalize hB : 2 ^ W = B
  simp only [mul_add, mul_one, sum_add_distrib, if_true, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
  rw [add_comm]
  congr 1
  unfold pack; rw [hB, mul_sum]
  exact sum_congr rfl fun z _ => by rw [pow_succ]; ring
theorem sltW_eq (z : ℕ) : sltW z = (2 ^ 448) ^ (z + 1) + 1 := by unfold sltW; rw [Nat.add_eq, Nat.pow_eq, Nat.pow_eq]

theorem pkK_zero (w : ℕ → ℕ) (KS : List (List (List ℕ))) (m b : ℕ) (k : List ℕ → ℕ) : pkK w KS m b 0 k = k (mp (fun _ => 0) (List.range m)) := rfl
theorem pkK_succ (w : ℕ → ℕ) (KS : List (List (List ℕ))) (m b n : ℕ) (k : List ℕ → ℕ) :
    pkK w KS m b (n + 1) k = pkK w KS m b n fun acc => fn (w n) fun p => axp p (rowK KS n b) acc k := rfl

theorem pkK_eq {q : ℕ} (KT : List (List (List ℕ))) (f : FamL) (b : ℕ) (k : List ℕ → ℕ) :
    pkK sltW (ktS q (cntr q 65536 KT) f) (q + 1) b (q + 1) k = k (rl (q + 1) fun x => pack 448 (q + 2) (pv q KT f b x)) := by
  have key : ∀ n k, pkK sltW (ktS q (cntr q 65536 KT) f) (q + 1) b n k = k (rl (q + 1) fun x => ∑ z ∈ range n, kv q KT f z b x * sltW z) := by
    intro n
    induction n with
    | zero =>
      intro k
      rw [pkK_zero, mp_eq]
      simp only [range_zero, sum_empty]
    | succ n ih =>
      intro k
      rw [pkK_succ, ih, fn_eq, axp_eq]
      · refine congrArg k (rl_congr rfl fun x _ => ?_)
        rw [rowK_nth, sum_range_succ]
      · rw [rowK_eq]; split_ifs
        · simp; omega
        · simp
  rw [key]
  refine congrArg k (rl_congr rfl fun x _ => ?_)
  simp only [sltW_eq]
  rw [pack_salt 448 (fun z => kv q KT f z b x) (q + 1)]
  rfl

/-! ### Slots of the contraction -/
noncomputable def eN (f : FamL) (x y : ℕ) : ℕ := max (nth 0 (nth [] f.E x) y) (nth 0 (nth [] f.E y) x)
theorem syE_eq (q : ℕ) (f : FamL) : syE q f.E = rl (q + 1) fun x => rl (q - x + 1) (eN f x) := by
  unfold syE; rw [mp_eq]; refine rl_congr rfl fun x _ => ?_
  rw [mp_eq]; exact rl_congr rfl fun y _ => mx2_eq _ _
noncomputable def wN2 (f : FamL) (h j : ℕ) : ℕ := h.choose j * pw (6 * (7 * f.e0 + f.e1) / 8 + 1) (2 ^ 30) (h - j)
theorem wTs_eq (q : ℕ) (f : FamL) : wTs q f = rl (q + 1) fun h => rl (h + 1) (wN2 f h) := by
  unfold wTs; beta_reduce; rw [mp_eq, pws_eq]; refine rl_congr rfl fun h hh => ?_
  rw [mp_eq]; refine rl_congr rfl fun j hj => ?_
  rw [show Nat.sub h j = h - j from rfl, nth_map 0 _ (by omega)]; rfl
theorem chT_eq (q : ℕ) : chT q = rl (q + 1) fun h => rl (h + 1) fun j => h.choose j := by
  unfold chT; rw [mp_eq]; exact rl_congr rfl fun h hh => mp_eq _ _

/-- Slot `i` of the contraction at `h`, `x`. -/
noncomputable def ctS (q : ℕ) (KT : List (List (List ℕ))) (f : FamL) (h x i : ℕ) : ℕ := ∑ j ∈ range (h + 1), h.choose j * ∑ α ∈ range (x + j + 1), kS q KT f (x + j) (min x 8) α *
  ∑ k ∈ range (h - j + 1), wN2 f (h - j) k * ∑ β ∈ range (q - α + 1), eN f α β * pv q KT f k β i
noncomputable def ctE (q d : ℕ) (KT : List (List (List ℕ))) (f : FamL) (h x i : ℕ) : ℕ := ctS q KT f h x (x + i + 1) / 2 ^ (130 + d + 3 * h) + 1

theorem mem_rl {α : Type} {n : ℕ} {f : ℕ → α} {i : ℕ} (h : i < n) : f i ∈ rl n f := List.mem_map.mpr ⟨i, List.mem_range.mpr h, rfl⟩

theorem ctr_eq {q d : ℕ} (hq : q ≤ 28) (KT : List (List (List ℕ))) (f : FamL) {k : List (List (List ℕ)) → ℕ} (hk : ctr q d (chT q) (cntr q 65536 KT) f k ≠ 0) :
    ctr q d (chT q) (cntr q 65536 KT) f k = k (rl (q + 1) fun h => rl ((q - h) / 2 + 1) fun x => rl (q - h - x - x + 1) (ctE q d KT f h x)) ∧
    (∀ h x i, h ≤ q → x ≤ (q - h) / 2 → i ≤ q - h - x - x → ctE q d KT f h x i < 2 ^ 66) ∧ ∀ h x i, h ≤ q → x ≤ (q - h) / 2 → i < q + 2 → ctS q KT f h x i < 2 ^ 448 := by
  unfold ctr at hk ⊢
  simp only [fn_eq, fn1_eq, fn2_eq, fn3_eq] at hk ⊢
  obtain ⟨b1, hk⟩ := cond_ne hk
  rw [cond_tr _ _ b1]
  obtain ⟨b2, hk⟩ := cond_ne hk
  rw [cond_tr _ _ b2]
  obtain ⟨b3, hk⟩ := cond_ne hk
  rw [cond_tr _ _ b3]
  have kS_lt : ∀ s c x, s ≤ q → c ≤ min s 8 → x ≤ s → kS q KT f s c x < 2 ^ 60 := fun s c x h1 h2 h3 => by
    rw [ktS_eq] at b1
    exact below_ok (allL_ok (allL_ok b1 _ (mem_rl (Nat.lt_succ_of_le h1))) _ (mem_rl (Nat.lt_succ_of_le h2))) (mem_rl (Nat.lt_succ_of_le h3))
  have w_lt : ∀ h j, h ≤ q → j ≤ h → wN2 f h j < 2 ^ 120 := fun h j h1 h2 => by
    rw [wTs_eq] at b2; exact below_ok (allL_ok b2 _ (mem_rl (Nat.lt_succ_of_le h1))) (mem_rl (Nat.lt_succ_of_le h2))
  have e_lt : ∀ x y, x ≤ q → y ≤ q - x → eN f x y < 2 ^ 112 := fun x y h1 h2 => by
    rw [syE_eq] at b3; exact below_ok (allL_ok b3 _ (mem_rl (Nat.lt_succ_of_le h1))) (mem_rl (Nat.lt_succ_of_le h2))
  have kv_lt : ∀ z b x, kv q KT f z b x ≤ 2 ^ 60 := fun z b x => by
    unfold kv; split_ifs with h
    · exact (kS_lt _ _ _ h.1 (by omega) h.2).le
    · positivity
  have pv_lt : ∀ b x i, pv q KT f b x i ≤ 29 * 2 ^ 60 := fun b x i => by
    unfold pv; split_ifs
    · exact sum29 (by omega) fun z _ => kv_lt _ _ _
    · exact (kv_lt _ _ _).trans (by norm_num)
  have S_lt : ∀ h x i, h ≤ q → x ≤ (q - h) / 2 → ctS q KT f h x i < 2 ^ 448 := fun h x i h1 h2 => by
    have : ctS q KT f h x i ≤ 29 * (2 ^ 28 * (29 * (2 ^ 60 * (29 * (2 ^ 120 * (29 * (2 ^ 112 * (29 * 2 ^ 60)))))))) := by
      refine sum29 (by omega) fun j hj => Nat.mul_le_mul ((Nat.choose_le_two_pow h j).trans (Nat.pow_le_pow_right (by norm_num) (by omega))) ?_
      refine sum29 (by omega) fun α hα => Nat.mul_le_mul (kS_lt _ _ _ (by omega) (by omega) (by omega)).le ?_
      refine sum29 (by omega) fun k hk => Nat.mul_le_mul (w_lt _ _ (by omega) (by omega)).le ?_
      exact sum29 (by omega) fun β hβ => Nat.mul_le_mul (e_lt _ _ (by omega) (by omega)).le (pv_lt _ _ _)
    exact this.trans_lt (by norm_num)
  have e1 := fun k => mapF_eq (fun b k => pkK sltW (ktS q (cntr q 65536 KT) f) (Nat.succ q) b (Nat.succ q) k)
    (fun b => rl (q + 1) fun x => pack 448 (q + 2) (pv q KT f b x)) (List.range (Nat.succ q)) (fun b _ k => pkK_eq KT f b k) k
  rw [e1] at hk ⊢
  have e2 : (mp (fun a => mp (fun l => dt (nth [] (syE q f.E) a) l) (tk (Nat.succ (Nat.sub q a)) ((List.range (Nat.succ q)).map fun b => rl (q + 1) fun x => pack 448 (q + 2) (pv q KT f b x))))
      (List.range (Nat.succ q))) = rl (q + 1) fun α => rl (q - α + 1) fun k => pack 448 (q + 2) fun i => ∑ β ∈ range (q - α + 1), eN f α β * pv q KT f k β i := by
    rw [mp_eq, syE_eq]
    refine rl_congr rfl fun α hα => ?_
    rw [show tk (Nat.succ (Nat.sub q α)) ((List.range (Nat.succ q)).map fun b => rl (q + 1) fun x => pack 448 (q + 2) (pv q KT f b x)) = _ from
      tk_rl (q - α + 1) (q + 1) _ (by omega), mp_eq, List.map_map]
    refine rl_congr rfl fun k _ => ?_
    simp only [Function.comp_apply]
    rw [nth_map [] _ (by omega), dt_rl _ _ _ _ (by omega)]
    simp only [pack_mulL, pack_sum]
  rw [e2] at hk ⊢
  have e3 : (mp (fun n => mp (fun l => dt (nth [] (wTs q f) n) l) (tk (Nat.succ (Nat.sub q n)) (rl (q + 1) fun α => rl (q - α + 1) fun k => pack 448 (q + 2) fun i =>
      ∑ β ∈ range (q - α + 1), eN f α β * pv q KT f k β i))) (List.range (Nat.succ q))) = rl (q + 1) fun n => rl (q - n + 1) fun α => pack 448 (q + 2) fun i =>
      ∑ k ∈ range (n + 1), wN2 f n k * ∑ β ∈ range (q - α + 1), eN f α β * pv q KT f k β i := by
    rw [mp_eq, wTs_eq]
    refine rl_congr rfl fun n hn => ?_
    rw [show Nat.succ (Nat.sub q n) = q - n + 1 from rfl, tk_rl _ _ _ (by omega), mp_eq, List.map_map]
    refine rl_congr rfl fun α hα => ?_
    simp only [Function.comp_apply]
    rw [nth_map [] _ (by omega), dt_rl _ _ _ _ (by omega)]
    simp only [pack_mulL, pack_sum]
  rw [e3] at hk ⊢
  have e4 := fun k => mapF_eq (fun h k => mapF (fun x k => k (mp (fun i => Nat.succ (Nat.div (Nat.mod (Nat.div (dt (nth [] (chT q) h) (mp (fun j => dt (rowK (ktS q (cntr q 65536 KT) f) x j)
        (nth [] (rl (q + 1) fun n => rl (q - n + 1) fun α => pack 448 (q + 2) fun i => ∑ k ∈ range (n + 1), wN2 f n k * ∑ β ∈ range (q - α + 1), eN f α β * pv q KT f k β i) (Nat.sub h j)))
        (List.range (Nat.succ h)))) (Nat.pow (Nat.pow 2 448) (Nat.succ (Nat.add x i)))) (Nat.pow 2 448)) (Nat.pow 2 (Nat.add (Nat.add 130 d) (Nat.mul 3 h)))))
        (List.range (Nat.succ (Nat.sub (Nat.sub (Nat.sub q h) x) x)))))
      (List.range (Nat.succ (Nat.div (Nat.sub q h) 2))) k) (fun h => rl ((q - h) / 2 + 1) fun x => rl (q - h - x - x + 1) (ctE q d KT f h x)) (List.range (Nat.succ q)) (fun h hh k => by
    have hh' := List.mem_range.mp hh
    refine mapF_eq _ (fun x => rl (q - h - x - x + 1) (ctE q d KT f h x)) _ (fun x hx k => congrArg k ?_) k
    have hx' : x < (q - h) / 2 + 1 := List.mem_range.mp hx
    rw [mp_eq]
    refine rl_congr rfl fun i hi => ?_
    have hi' : i < q - h - x - x + 1 := hi
    have eN' : dt (nth [] (chT q) h) (mp (fun j => dt (rowK (ktS q (cntr q 65536 KT) f) x j)
        (nth [] (rl (q + 1) fun n => rl (q - n + 1) fun α => pack 448 (q + 2) fun i => ∑ k ∈ range (n + 1), wN2 f n k * ∑ β ∈ range (q - α + 1), eN f α β * pv q KT f k β i) (Nat.sub h j)))
        (List.range (Nat.succ h))) = pack 448 (q + 2) (ctS q KT f h x) := by
      rw [chT_eq, nth_map [] _ (by omega), mp_eq]
      refine (dt_rl _ _ _ _ le_rfl).trans ?_
      have : ∀ j ∈ range (h + 1), h.choose j * dt (rowK (ktS q (cntr q 65536 KT) f) x j)
          (nth [] (rl (q + 1) fun n => rl (q - n + 1) fun α => pack 448 (q + 2) fun i => ∑ k ∈ range (n + 1), wN2 f n k * ∑ β ∈ range (q - α + 1), eN f α β * pv q KT f k β i) (Nat.sub h j)) =
          pack 448 (q + 2) fun i => h.choose j * ∑ α ∈ range (x + j + 1), kS q KT f (x + j) (min x 8) α *
            ∑ k ∈ range (h - j + 1), wN2 f (h - j) k * ∑ β ∈ range (q - α + 1), eN f α β * pv q KT f k β i := fun j hj => by
        rw [mem_range] at hj
        rw [show Nat.sub h j = h - j from rfl, nth_map [] _ (by omega), rowK_eq, if_pos (by omega), dt_rl _ _ _ _ (by omega)]
        simp only [pack_mulL, pack_sum]
      rw [sum_congr rfl this, pack_sum]; rfl
    rw [eN']
    have := slot_pack (W := 448) (n := q + 2) (f := ctS q KT f h x) (fun i _ => S_lt h x i (by omega) (by omega)) (i := x + i + 1) (by omega)
    change slot 448 (pack 448 (q + 2) (ctS q KT f h x)) (x + i + 1) / _ + 1 = _
    rw [this]; rfl) k
  rw [e4] at hk ⊢
  obtain ⟨b4, hk⟩ := cond_ne hk
  rw [cond_tr _ _ b4]
  refine ⟨rfl, fun h x i h1 h2 h3 => ?_, fun h x i h1 h2 _ => S_lt h x i h1 h2⟩
  exact below_ok (allL_ok (allL_ok b4 _ (mem_rl (Nat.lt_succ_of_le h1))) _ (mem_rl (Nat.lt_succ_of_le h2))) (mem_rl (Nat.lt_succ_of_le h3))
end P512S

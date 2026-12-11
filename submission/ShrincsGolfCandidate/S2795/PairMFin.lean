import ShrincsGolfCandidate.S2795.PairMSound
/-! Soundness of the kernel program of step M: values, same leaf, one whole round. -/
set_option exponentiation.threshold 4000
set_option linter.unusedVariables false
namespace P512S
open PD0 P512
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_lt pack_mul pack_sum pack_add pack_succ pack_congr)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth nth_eq nth_map mp mp_eq cond_ble forceL_eq)
open Finset

/-! ### Laws of the literals -/
/-- Same-leaf law stored in `K2`; owner loads above 8 use slot 8. -/
noncomputable def k2Q (K2 : List (List ℕ)) (a b x : ℕ) : ℚ := (k2s K2 (a + b) x (min (a + b) 8 - min a 8) : ℕ) / 2 ^ 40
/-- `TS[s][x][z - x]` bounds the two-leaf law, summed over the seven other leaves, for `(x, z)` and `(z, x)` together (once if `x = z`). -/
def TSlit (q : ℕ) (L : List (List (List ℕ))) : Prop := ∃ TS, TSOK q TS ∧ ∀ a b x z, a + b ≤ q → x ≤ z → x + z ≤ a + b →
  ks7 TS a b x z + (if x < z then ks7 TS a b z x else 0) ≤ (tss L (a + b) x (z - x) (min (a + b) 8 - min a 8) : ℕ) / 2 ^ 40

/-! ### Different leaves -/
noncomputable def vN (q : ℕ) (z : MSc) (KT : List (List (List ℕ))) (f1 f2 : FamL) (W X : ℕ → ℕ → ℕ → ℕ) (s h x j : ℕ) : ℕ :=
  vv q W s h (x + j) * vv q W s h x * 2 ^ z.A + vv q X s h (x + j) * vv q X s h x * 2 ^ z.B +
    (pw (kU f1) (2 ^ 24) (s - x - x - j) * ctE q z.d1 KT f1 h x j * (pw (kO f1) (2 ^ 24) (q - s - h) * 2 ^ z.c1) +
     pw (kU f2) (2 ^ 24) (s - x - x - j) * ctE q z.d2 KT f2 h x j * (pw (kO f2) (2 ^ 24) (q - s - h) * 2 ^ z.c2))

theorem ddV_eq (q : ℕ) (z : MSc) (KT TS : List (List (List ℕ))) (f1 f2 : FamL) (W X : ℕ → ℕ → ℕ → ℕ) (s h i : ℕ) :
    ddV q z KT TS f1 f2 W X s h i = ∑ x ∈ range (s + 1), ∑ j ∈ range (s + 1 - x - x), tss TS s x j i * vN q z KT f1 f2 W X s h x j := by
  have m : ∀ d f, mgV q d KT TS f s h i = ∑ x ∈ range (s + 1), ∑ j ∈ range (s + 1 - x - x), tss TS s x j i * pw (kU f) (2 ^ 24) (s - x - x - j) * ctE q d KT f h x j := fun d f => by
    unfold mgV
    refine sum_subset (range_subset_range.mpr (by omega)) fun x _ hx => ?_
    rw [mem_range] at hx
    rw [show s + 1 - x - x = 0 by omega]; rfl
  unfold ddV prVM
  rw [m, m]
  simp only [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun j _ => ?_
  unfold vN
  generalize 2 ^ z.A = A, 2 ^ z.B = B, 2 ^ z.c1 = C, 2 ^ z.c2 = D
  ring

theorem cMg_nn (KT : List (List (List ℕ))) (f : FamL) (g x u h : ℕ) : 0 ≤ cMg (k1N KT) (symF (famN f g)) x u h := by
  have u0 : 0 ≤ (symF (famN f g)).u := by unfold Fam.u symF famN; positivity
  refine sum_nonneg fun a _ => sum_nonneg fun b _ => mul_nonneg (by positivity) (sum_nonneg fun α _ => sum_nonneg fun β _ => ?_)
  refine mul_nonneg (mul_nonneg (mul_nonneg (k1N_nn _ _ _ _) (k1N_nn _ _ _ _)) ?_) ?_
  · simp only [symF, famN]; positivity
  · simp only [symF, famN]; positivity

/-- One family. -/
theorem fam_val {Q q d : ℕ} (hQ : q ≤ Q) (hq : q ≤ 28) {KT : List (List (List ℕ))} (hK : KTchk Q KT = true) (hl : lowR q 65536 (cntr q 65536 KT) = true)
    (f : FamL) {g c T : ℕ} (hT : T + d = 48 + 2 * g + c) {h x j : ℕ} (hs : x + (x + j) + h ≤ q) (n o : ℕ) :
    cMg (k1N KT) (symF (famN f g)) x (x + j) h * (symF (famN f g)).u ^ n * ((6 * (symF (famN f g)).u + 2 * (symF (famN f g)).v) / 8) ^ o * 2 ^ T ≤
      ((pw (kU f) (2 ^ 24) n * ctE q d KT f h x j * (pw (kO f) (2 ^ 24) o * 2 ^ c) : ℕ) : ℚ) := by
  have e := ctE_ge (d := d) hQ hq hK hl f g hs
  have ok : (famN f g).u = (symF (famN f g)).u := rfl
  have u0 : 0 ≤ (symF (famN f g)).u := by unfold Fam.u symF famN; positivity
  have v0 : 0 ≤ (symF (famN f g)).v := by unfold Fam.v symF famN; positivity
  have c0 := cMg_nn KT f g x (x + j) h
  have U : (symF (famN f g)).u ≤ ((kU f : ℕ) : ℚ) / 2 ^ 16 := by
    have d := div_up (7 * f.e0 + f.e1) (b := 8) (by norm_num)
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right d (by positivity))
    unfold Fam.u symF famN; push_cast; ring
  have O : (6 * (symF (famN f g)).u + 2 * (symF (famN f g)).v) / 8 ≤ ((kO f : ℕ) : ℚ) / 2 ^ 16 := by
    have d := div_up (6 * (7 * f.e0 + f.e1) + 2 * (7 * f.e0 + f.be)) (b := 64) (by norm_num)
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right d (by positivity))
    unfold Fam.u Fam.v symF famN; push_cast; ring
  have p1 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u0 U n) (show (0 : ℚ) ≤ ((2 ^ 24 : ℕ) : ℚ) by positivity)).trans (pw_le (kU f) n (2 ^ 24))
  have p2 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) O o) (show (0 : ℚ) ≤ ((2 ^ 24 : ℕ) : ℚ) by positivity)).trans (pw_le (kO f) o (2 ^ 24))
  push_cast at p1 p2 ⊢
  generalize (ctE q d KT f h x j : ℚ) = E at *
  generalize (pw (kU f) (2 ^ 24) n : ℚ) = P at *
  generalize (pw (kO f) (2 ^ 24) o : ℚ) = R at *
  generalize cMg (k1N KT) (symF (famN f g)) x (x + j) h = M at *
  have q1 : 0 ≤ (symF (famN f g)).u ^ n := pow_nonneg u0 _
  have q2 : 0 ≤ ((6 * (symF (famN f g)).u + 2 * (symF (famN f g)).v) / 8) ^ o := by positivity
  generalize (symF (famN f g)).u ^ n = a at *
  generalize ((6 * (symF (famN f g)).u + 2 * (symF (famN f g)).v) / 8) ^ o = b at *
  have E0 : 0 ≤ 2 ^ d * E := (by positivity : 0 ≤ M * 2 ^ (2 * g)).trans e
  have P0 : 0 ≤ P := (by positivity : (0 : ℚ) ≤ 16777216 * a).trans (by linarith [p1])
  have m1 := mul_le_mul e p1 (by positivity) E0
  have m2 := mul_le_mul m1 p2 (by positivity) (mul_nonneg E0 P0)
  have m3 := mul_le_mul_of_nonneg_right m2 (show (0 : ℚ) ≤ 2 ^ c by positivity)
  refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) (m3.trans (le_of_eq ?_))) (show (0 : ℚ) < 2 ^ d by positivity)
  · have : (2 : ℚ) ^ T * 2 ^ d = 2 ^ 24 * 2 ^ 24 * 2 ^ (2 * g) * 2 ^ c := by rw [← pow_add, hT, pow_add, pow_add]; norm_num
    rw [mul_assoc _ ((2 : ℚ) ^ T), this]; ring
  · ring

theorem diff_val {Q q : ℕ} (hQ : q ≤ Q) (hq : q ≤ 28) {KT L : List (List (List ℕ))} (hK : KTchk Q KT = true) (hl : lowR q 65536 (cntr q 65536 KT) = true)
    {TS : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ}
    (hL : ∀ a b x z, a + b ≤ q → x ≤ z → x + z ≤ a + b → ks7 TS a b x z + (if x < z then ks7 TS a b z x else 0) ≤
      (tss L (a + b) x (z - x) (min (a + b) 8 - min a 8) : ℕ) / 2 ^ 40) {z : MSc} {f1 f2 : FamL} {W X : List (List (List ℕ))} {w y : ℕ → ℕ → ℕ → ℕ}
    (hW : Rep q W w) (hX : Rep q X y) {eW eX g1 g2 T : ℕ} (tA : T = 2 * eW + z.A) (tB : T = 2 * eX + z.B) (t1 : T + z.d1 = 48 + 2 * g1 + z.c1)
    (t2 : T + z.d2 = 48 + 2 * g2 + z.c2) {a b h : ℕ} (hs : a + b + h ≤ q) :
    (∑ x ∈ range (a + b + 1), ∑ u ∈ range (a + b - x + 1), ks7 TS a b x u *
      mD (k1N KT) [tabN W eW, tabN X eX] [symF (famN f1 g1), symF (famN f2 g2)] (a + b) x u h (q - a - b - h)) * 2 ^ (40 + T) ≤
      ddV q z KT L f1 f2 w y (a + b) h (min (a + b) 8 - min a 8) := by
  obtain ⟨s, es⟩ : ∃ s, s = a + b := ⟨_, rfl⟩
  have hL' := hL a b
  rw [Nat.sub_sub q a b]
  rw [← es] at hs hL' ⊢
  set i := min s 8 - min a 8
  set o := q - s - h with ho
  let v : ℕ → ℕ → ℚ := fun x u => mD (k1N KT) [tabN W eW, tabN X eX] [symF (famN f1 g1), symF (famN f2 g2)] s x u h o
  have sym : ∀ x u, v x u = v u x := fun x u => by
    simp only [v, mD, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [cMg_comm _ _ x u, cMg_comm _ _ x u, show s - x - u = s - u - x by omega, mul_comm (barK 1 (tabN W eW) x h o), mul_comm (barK 1 (tabN X eX) x h o)]
  have b0 : ∀ V e x, 0 ≤ barK 1 (tabN V e) x h o := fun V e x => by rw [barK_one]; exact mb_nonneg fun _ _ _ _ => tabN_nn _ _ _ _ _
  have le : ∀ x j, x + (x + j) ≤ s → v x (x + j) * 2 ^ T ≤ vN q z KT f1 f2 w y s h x j := fun x j hx => by
    have g1' := vv_ge hW eW (show s + h ≤ q by omega) (show x ≤ s by omega)
    have g2' := vv_ge hW eW (show s + h ≤ q by omega) (show x + j ≤ s by omega)
    have g3 := vv_ge hX eX (show s + h ≤ q by omega) (show x ≤ s by omega)
    have g4 := vv_ge hX eX (show s + h ≤ q by omega) (show x + j ≤ s by omega)
    rw [← ho] at g1' g2' g3 g4
    have P : ∀ (V : List (List (List ℕ))) (e A : ℕ) (p r : ℕ), T = 2 * e + A → 2 ^ e * barK 1 (tabN V e) x h o ≤ p → 2 ^ e * barK 1 (tabN V e) (x + j) h o ≤ r →
        barK 1 (tabN V e) x h o * barK 1 (tabN V e) (x + j) h o * 2 ^ T ≤ ((r * p * 2 ^ A : ℕ) : ℚ) := fun V e A p r hT h1 h2 => by
      have n1 := b0 V e x
      have n2 := b0 V e (x + j)
      have m := mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 (by positivity) (Nat.cast_nonneg r)) (show (0 : ℚ) ≤ 2 ^ A by positivity)
      push_cast
      refine le_trans (le_of_eq ?_) m
      rw [hT, show 2 * e + A = e + e + A by ring, pow_add, pow_add]; ring
    have q1 := P W eW z.A _ _ tA g1' g2'
    have q2 := P X eX z.B _ _ tB g3 g4
    have q3 := fam_val hQ hq hK hl f1 t1 (show x + (x + j) + h ≤ q by omega) (s - x - x - j) o
    have q4 := fam_val hQ hq hK hl f2 t2 (show x + (x + j) + h ≤ q by omega) (s - x - x - j) o
    simp only [v, mD, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [show s - x - (x + j) = s - x - x - j by omega]
    unfold vN
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, add_mul, add_mul, add_mul]
    exact add_le_add (add_le_add q1 q2) (add_le_add q3 q4)
  have n0 : ∀ f g x u n, 0 ≤ cMg (k1N KT) (symF (famN f g)) x u h * (symF (famN f g)).u ^ n * ((6 * (symF (famN f g)).u + 2 * (symF (famN f g)).v) / 8) ^ o := fun f g x u n => by
    have c0 := cMg_nn KT f g x u h
    have u0 : 0 ≤ (symF (famN f g)).u := by unfold Fam.u symF famN; positivity
    have v0 : 0 ≤ (symF (famN f g)).v := by unfold Fam.v symF famN; positivity
    positivity
  have v0 : ∀ x j, x + (x + j) ≤ s → 0 ≤ v x (x + j) := fun x j hx => by
    simp only [v, mD, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact add_nonneg (add_nonneg (mul_nonneg (b0 _ _ _) (b0 _ _ _)) (mul_nonneg (b0 _ _ _) (b0 _ _ _))) (add_nonneg (n0 _ _ _ _ _) (n0 _ _ _ _ _))
  rw [fold_sym s (ks7 TS a b) v sym, ddV_eq, sum_mul]
  push_cast
  refine sum_le_sum fun x hx => ?_
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [mem_range] at hx hj
  have l := hL' x (x + j) (by omega) (by omega) (by omega)
  rw [Nat.add_sub_cancel_left, le_div_iff₀ (by positivity)] at l
  have m := mul_le_mul l (le x j (by omega)) (mul_nonneg (v0 x j (by omega)) (by positivity)) (Nat.cast_nonneg _)
  refine le_trans (le_of_eq ?_) m
  rw [pow_add]; ring

/-! ### Same leaf, next table -/
/-- Entry of the next table. -/
noncomputable def nV (q c t : ℕ) (K2 : List (List ℕ)) (D : ℕ → ℕ → ℕ → ℕ) (X : ℕ → ℕ → ℕ → ℕ) (o b h : ℕ) : ℕ :=
  (D (o + b) h (min (o + b) 8 - o) + (∑ x ∈ range (o + b + 1), k2s K2 (o + b) x (min (o + b) 8 - o) * vv q X (o + b) h x) * 2 ^ c) / 2 ^ t + 1

theorem mVV_ok {Q q c t : ℕ} (hQ : q ≤ Q) (hq : q ≤ 28) {K2 : List (List ℕ)} {TS : List (List (List ℕ))} (hC : mtC Q K2 TS = true) {D : ℕ → ℕ → ℕ → ℕ}
    (hD : ∀ s h i, s + h ≤ q → D s h i < 2 ^ 253) {V : List (List (List ℕ))} {X : ℕ → ℕ → ℕ → ℕ} (hV : Rep q V X) (bV : ∀ c b h, c ≤ 8 → c + b + h ≤ q → X c b h < 2 ^ 64)
    {k : List (List (List ℕ)) → ℕ}
    (hk : mVV q c t (binL q) K2 (rl (q + 1) fun s => rl (q - s + 1) fun h => pack 256 (min s 8 + 1) (D s h)) V k ≠ 0) :
    ∃ V', mVV q c t (binL q) K2 (rl (q + 1) fun s => rl (q - s + 1) fun h => pack 256 (min s 8 + 1) (D s h)) V k = k V' ∧ Rep q V' (nV q c t K2 D X) := by
  unfold mVV at hk ⊢
  simp only [fn2_eq, fn3_eq] at hk ⊢
  obtain ⟨b1, _⟩ := cond_ne hk
  rw [cond_tr _ _ b1, fn_eq]
  have hc := Nat.le_of_ble_eq_true b1
  let R : ℕ → ℕ → List ℕ := fun s h => rl (min s 8 + 1) fun o => nV q c t K2 D X o (s - o) h
  let WW : List (List (List ℕ)) := rl (q + 1) fun s => rl (q - s + 1) fun h => R s h
  refine ⟨mp (fun c => mp (mp fun r => nth 0 r c) (dp c WW)) (List.range 9), ?_, ?_⟩
  · refine mapF_eq _ (fun s => rl (q - s + 1) fun h => R s h) _ (fun s hs k => ?_) _
    rw [fn_eq]
    have hs' := List.mem_range.mp hs
    refine mapF_eq _ (R s) _ (fun h hh k => ?_) k
    have hh' : h < q - s + 1 := List.mem_range.mp hh
    rw [fn1_eq, fn_eq, n9, urow_eq, List.append_nil]
    refine congrArg k (rl_congr rfl fun o ho => ?_)
    let N : ℕ → ℕ := fun i => D s h i + (∑ x ∈ range (s + 1), k2s K2 s x i * vv q X s h x) * 2 ^ c
    have u := ubar_eq (show s + h ≤ q by omega) hV
    obtain ⟨m1, _, m3, _⟩ := mtC_ok hC (show s ≤ Q by omega)
    have d : dt (nth [] K2 s) (rl (s + 1) (vv q X s h)) = pack 256 (min s 8 + 1) fun i => ∑ x ∈ range (s + 1), k2s K2 s x i * vv q X s h x := by
      rw [m1, dt_rl _ _ _ _ le_rfl]
      simp only [pack_mul, pack_sum]
    have lt : ∀ i < min s 8 + 1, N i < 2 ^ 256 := fun i _ => by
      have a1 : (∑ x ∈ range (s + 1), k2s K2 s x i * vv q X s h x) * 2 ^ c ≤ 29 * (2 ^ 42 * 2 ^ 70) * 2 ^ 130 :=
        Nat.mul_le_mul (sum29 (by omega) fun x hx => Nat.mul_le_mul (m3 x (by omega) i).le (vv_lt hq bV (by omega) (by omega))) (Nat.pow_le_pow_right (by norm_num) hc)
      exact (Nat.add_lt_add_of_lt_of_le (hD s h i (by omega)) a1).trans (by norm_num)
    have e : nth 0 (nth [] (rl (q + 1) fun s => rl (q - s + 1) fun h => pack 256 (min s 8 + 1) (D s h)) s) h +
        dt (nth [] K2 s) (rl (s + 1) (vv q X s h)) * 2 ^ c = pack 256 (min s 8 + 1) N := by
      rw [nth_map [] _ (by omega), nth_map 0 _ hh', d, pack_mul, pack_add]
    have sl := slot_pack lt (i := min s 8 - o) (by omega)
    rw [← e, ← u] at sl
    have g : nV q c t K2 D X o (s - o) h = N (min s 8 - o) / 2 ^ t + 1 := by
      unfold nV; rw [show o + (s - o) = s by omega]
    rw [g, ← sl, show min s 8 + 1 - 1 - o = min s 8 - o by omega]
    rfl
  · intro c' hc hcq
    rw [mp_eq, nth_map [] _ (by omega), mp_eq, dp_rl _ _ _ (by omega), List.map_map]
    refine rl_congr (by omega) fun b hb => ?_
    refine (mp_eq _ _).trans ?_
    rw [List.map_map]
    refine rl_congr (by omega) fun h _ => ?_
    refine (nth_map 0 _ (by omega)).trans ?_
    rw [Nat.add_sub_cancel_left]

/-- The whole value of step M is below the next table. -/
theorem m_val {q c t : ℕ} {K2 : List (List ℕ)} {D : ℕ → ℕ → ℕ → ℕ} {V V' : List (List (List ℕ))} {X : ℕ → ℕ → ℕ → ℕ} (hV : Rep q V X) (hV' : Rep q V' (nV q c t K2 D X))
    {TS : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} {K1 : ℕ → ℕ → ℕ → ℚ} {Ws : List Tab} {fs : List Fam} {T eV e' : ℕ} (hT : T = eV + c) (he : 40 + T = e' + t) {a b h : ℕ} (hs : a + b + h ≤ q)
    (hD : (∑ x ∈ range (a + b + 1), ∑ u ∈ range (a + b - x + 1), ks7 TS a b x u * mD K1 Ws fs (a + b) x u h (q - a - b - h)) * 2 ^ (40 + T) ≤
      D (a + b) h (min (a + b) 8 - min a 8)) :
    mV (k2Q K2) TS K1 Ws fs (tabN V eV) q a b h ≤ tabN V' e' a b h := by
  have e3 : tabN V' e' a b h = ((at3 V' (min a 8) (a + b - min a 8) h : ℕ) : ℚ) / 2 ^ e' := rfl
  rw [e3, at3_rep hV' (min_le_right a 8) (by omega)]
  unfold nV
  rw [show min a 8 + (a + b - min a 8) = a + b by omega]
  set i := min (a + b) 8 - min a 8 with hi
  have u := div_up (D (a + b) h i + (∑ x ∈ range (a + b + 1), k2s K2 (a + b) x i * vv q X (a + b) h x) * 2 ^ c) (b := 2 ^ t) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ u
  push_cast
  rw [le_div_iff₀ (by positivity), mul_assoc, ← pow_add, ← he]
  unfold mV
  rw [add_mul, add_comm]
  refine add_le_add hD ?_
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun x hx => ?_
  rw [mem_range] at hx
  have g := vv_ge hV eV (show a + b + h ≤ q by omega) (show x ≤ a + b by omega)
  rw [← Nat.sub_sub q a b] at g
  have m := mul_le_mul_of_nonneg_left g (show (0 : ℚ) ≤ (k2s K2 (a + b) x i : ℚ) * 2 ^ c from mul_nonneg (Nat.cast_nonneg _) (by positivity))
  refine le_trans (le_of_eq ?_) (m.trans (le_of_eq (by ring)))
  unfold k2Q
  rw [← hi, hT, pow_add, pow_add]
  have : (2 : ℚ) ^ 40 ≠ 0 := by positivity
  field_simp

/-! ### One whole round -/
/-- Checks of the input tables: shape, 64 bits, and `W`, `X` increasing in both directions. -/
noncomputable def mIn (q : ℕ) (W X V O : List (List (List ℕ))) : Bool :=
  cond (allL (shpC q) [W, X, V, O]) (cond (allL bigC [W, X, V, O]) (cond (monC q W) (monC q X) false) false) false
/-- **One round of step M** from literal tables: next `V` (whole value) and next `O` (part with `t'` different from `t`). -/
noncomputable def mR (q : ℕ) (z : MSc) (cV tV cO tO : ℕ) (KT TS : List (List (List ℕ))) (K2 : List (List ℕ)) (f1 f2 : FamL) (W X V O : List (List (List ℕ)))
    (k : List (List (List ℕ)) → List (List (List ℕ)) → ℕ) : ℕ :=
  fn3 W fun W => fn3 X fun X => fn3 V fun V => fn3 O fun O => cond (mIn q W X V O) (
  fn3 KT fun KT => fn2 (cntr q 65536 KT) fun P1 => cond (lowR q 65536 P1) (
  fn3 TS fun TS => fn2 K2 fun K2 => fn2 (binL q) fun bins =>
  mDD q z bins P1 TS f1 f2 W X fun D => mVV q cV tV bins K2 D V fun V => mVV q cO tO bins K2 D O fun O => k V O) 0) 0

theorem d0_sym {q : ℕ} {I : Type} [Fintype I] [DecidableEq I] {K1 : ℕ → ℕ → ℕ → ℚ} (k0 : ∀ a b x, 0 ≤ K1 a b x) {Ws : List Tab} {f1 f2 : Fam} (h1 : f1.Ok q) (h2 : f2.Ok q)
    {Φ : (I → Owner) → Owner → Owner → ℚ} (d : D0OK q Φ (d0B K1 Ws [f1, f2])) : D0OK q Φ (d0B K1 Ws [symF f1, symF f2]) := fun p t t' ht => by
  refine (d p t t' ht).trans ?_
  unfold d0B
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have F : ∀ f : Fam, f.Ok q → ∀ a b a' b' n C, mrg K1 f a b a' b' * f.v ^ n * f.u ^ C ≤ mrg K1 (symF f) a b a' b' * (symF f).v ^ n * (symF f).u ^ C :=
    fun f ok a b a' b' n C => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mrg_symF k0 ok.e00.le _ _ _ _) (pow_nonneg ok.v0 _)) (pow_nonneg ok.u0 _)
  exact add_le_add le_rfl (add_le_add (F f1 h1 _ _ _ _ _ _) (add_le_add (F f2 h2 _ _ _ _ _ _) le_rfl))

theorem symF_ok {q : ℕ} {f : Fam} (ok : f.Ok q) : (symF f).Ok q := ⟨fun x y h => le_max_of_le_left (ok.E0 x y h), ok.be0, ok.e10, ok.e00⟩

/-- **The kernel program of step M is sound** for every load `q ≤ 28`. Open: the laws of the local literals and the bounds after the round. -/
theorem mR_sound {Q q : ℕ} (hQ : q ≤ Q) (hq : q ≤ 28) {KT TS : List (List (List ℕ))} {K2 : List (List ℕ)} (hK : KTchk Q KT = true) (hC : mtC Q K2 TS = true)
    (l2 : K2OKm q (k2Q K2)) (lS : TSlit q TS) {z : MSc} {cV tV cO tO : ℕ} {f1 f2 : FamL} (p1 : 0 < f1.e0) (p2 : 0 < f2.e0) {W X V O : List (List (List ℕ))}
    {k : List (List (List ℕ)) → List (List (List ℕ)) → ℕ} {T eW eX g1 g2 eV eO eV' eO' : ℕ} (tA : T = 2 * eW + z.A) (tB : T = 2 * eX + z.B)
    (t1 : T + z.d1 = 48 + 2 * g1 + z.c1) (t2 : T + z.d2 = 48 + 2 * g2 + z.c2) (t3 : T = eV + cV) (t4 : T = eO + cO) (t5 : 40 + T = eV' + tV) (t6 : 40 + T = eO' + tO)
    (run : mR q z cV tV cO tO KT TS K2 f1 f2 W X V O k ≠ 0) : ∃ V' O', mR q z cV tV cO tO KT TS K2 f1 f2 W X V O k = k V' O' ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = q → ∀ Φ : (I → Owner) → Owner → Owner → ℚ,
        D0OK q Φ (d0B (k1Q KT) [tabQ W eW, tabQ X eX] [famQ f1 g1, famQ f2 g2]) →
        (MOK Φ (tabQ V eV) → MOK (pairRound Φ) (tabQ V' eV')) ∧ ∀ Ψ, OwnOK Ψ (tabQ O eO) → OwnOK (ownRound Φ Ψ) (tabQ O' eO') := by
  obtain ⟨TS', hS, hL⟩ := lS
  unfold mR at run ⊢
  simp only [fn2_eq, fn3_eq] at run ⊢
  obtain ⟨c1, run⟩ := cond_ne run
  rw [cond_tr _ _ c1]
  obtain ⟨hl, run⟩ := cond_ne run
  rw [cond_tr _ _ hl]
  obtain ⟨s1, c1⟩ := cond_tt c1
  obtain ⟨s2, c1⟩ := cond_tt c1
  obtain ⟨mW, mX⟩ := cond_tt c1
  have R : ∀ U ∈ [W, X, V, O], Rep q U (at3 U) := fun U hU => shp_rep (allL_ok s1 U hU)
  have B : ∀ U ∈ [W, X, V, O], ∀ c b h, c ≤ 8 → c + b + h ≤ q → at3 U c b h < 2 ^ 64 := fun U hU c b h _ _ => bigC_ok (allL_ok s2 U hU) c b h
  have rW := R W (by simp); have rX := R X (by simp); have rV := R V (by simp); have rO := R O (by simp)
  obtain ⟨e1, lt⟩ := mDD_ok hQ hq hC rW rX (B W (by simp)) (B X (by simp)) run
  rw [e1] at run ⊢
  obtain ⟨V', e2, rV'⟩ := mVV_ok hQ hq hC lt rV (B V (by simp)) run
  rw [e2] at run ⊢
  obtain ⟨O', e3, rO'⟩ := mVV_ok hQ hq hC lt rO (B O (by simp)) run
  rw [e3]
  refine ⟨V', O', rfl, fun {I} _ _ hI Φ d => ?_⟩
  have k0 := k1N_nn KT
  have o1 := famN_ok q g1 p1
  have o2 := famN_ok q g2 p2
  have d' := d0_sym (K1 := k1N KT) k0 o1 o2 d
  have hWs : ∀ F ∈ [tabN W eW, tabN X eX], YOk q F := fun F hF => by
    rcases List.mem_cons.mp hF with rfl | hF
    · exact monC_ok mW eW
    · rw [List.mem_singleton.mp hF]; exact monC_ok mX eX
  have hfs : ∀ f ∈ [symF (famN f1 g1), symF (famN f2 g2)], f.Ok q := fun f hf => by
    rcases List.mem_cons.mp hf with rfl | hf
    · exact symF_ok o1
    · rw [List.mem_singleton.mp hf]; exact symF_ok o2
  have lq : ∀ (p : I → Owner) t, sA p t + sB p t + sH p t ≤ q := fun p t => by rw [← card_L, ← hI]; exact card_le_univ _
  have val := fun (a b h : ℕ) (hs : a + b + h ≤ q) => diff_val (f1 := f1) (f2 := f2) hQ hq hK hl hL rW rX tA tB t1 t2 hs
  exact ⟨fun m p t => (m_step_whole hI l2 hS k0 (fun _ _ _ _ => tabN_nn _ _ _ _ _) hWs hfs d' m p t).trans (m_val rV rV' t3 t5 (lq p t) (val _ _ _ (lq p t))),
    fun Ψ m p t => (m_step hI l2 hS k0 (fun _ _ _ _ => tabN_nn _ _ _ _ _) hWs hfs d' m p t).trans (m_val rO rO' t4 t6 (lq p t) (val _ _ _ (lq p t)))⟩
end P512S

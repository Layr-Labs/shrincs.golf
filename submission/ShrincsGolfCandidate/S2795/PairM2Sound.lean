import ShrincsGolfCandidate.S2795.PairM2Prog
/-! Soundness of the kernel program `m2R` of step M2. -/
set_option exponentiation.threshold 4000
set_option linter.unusedVariables false
namespace P512S
open PD0 P512
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_lt pack_mul pack_sum pack_add)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth nth_eq nth_map mp mp_eq cond_ble forceL_eq sum_range_map)
open Finset

/-- All entries below `2 ^ 64`. -/
noncomputable def bigC (V : List (List (List ℕ))) : Bool := allL (allL (allL fun a => Nat.ble (Nat.succ a) (Nat.pow 2 64))) V
/-- `V[c][b][h]` increases in `h` and in `b`. -/
noncomputable def monC (q : ℕ) (V : List (List (List ℕ))) : Bool := allL (fun c => allL (fun b => allL (fun h =>
    cond (Nat.ble (nth 0 (nth [] (nth [] V c) b) h) (nth 0 (nth [] (nth [] V c) b) (Nat.succ h)))
      (Nat.ble (nth 0 (nth [] (nth [] V c) b) h) (nth 0 (nth [] (nth [] V c) (Nat.succ b)) h)) false)
  (List.range (Nat.sub (Nat.sub q c) b))) (List.range (Nat.sub q c))) (List.range 9)
noncomputable def mxL (l : List ℕ) : ℕ := List.rec 0 (fun a _ ih => mx2 a ih) l
/-- Right sides: `np[s]` slots, and no slot of `R[s] * pe[h]` overflows. -/
noncomputable def rhsC (q : ℕ) (R pe np : List ℕ) : Bool := allL (fun s => cond (Nat.beq (nth 0 np s) (topP s 9))
  (fn (Nat.div (Nat.pow 2 192) (Nat.succ (mxL (tk (Nat.succ (Nat.sub q s)) pe)))) fun L => cond (Nat.ble 1 L) (slotG L (topP s 9) (nth 0 R s)) false) false) (List.range (Nat.succ q))
/-- All checks of one round. -/
noncomputable def m2C (q : ℕ) (R pe np : List ℕ) (Y V : List (List (List ℕ))) : Bool :=
  cond (shpC q Y) (cond (shpC q V) (cond (bigC Y) (cond (bigC V) (cond (monC q Y) (rhsC q R pe np) false) false) false) false) false

theorem nth_dflt {α : Type} (d : α) {l : List α} {i : ℕ} (h : l.length ≤ i) : nth d l i = d := by
  rw [nth_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem bigC_ok {V : List (List (List ℕ))} (h : bigC V = true) (a b c : ℕ) : at3 V a b c < 2 ^ 64 := by
  unfold at3
  by_cases h1 : a < V.length
  · by_cases h2 : b < (nth [] V a).length
    · by_cases h3 : c < (nth [] (nth [] V a) b).length
      · exact Nat.le_of_ble_eq_true (allL_ok (allL_ok (allL_ok h _ (nth_mem [] h1)) _ (nth_mem [] h2)) _ (nth_mem 0 h3))
      · rw [nth_dflt 0 (not_lt.mp h3)]; norm_num
    · rw [nth_dflt [] (not_lt.mp h2)]; norm_num [nth]
  · rw [nth_dflt [] (not_lt.mp h1)]; norm_num [nth]

theorem monC_ok {q : ℕ} {V : List (List (List ℕ))} (h : monC q V = true) (e : ℕ) : YOk q (tabN V e) := by
  have key : ∀ a b h, a + b + h + 1 ≤ q → at3 V (min a 8) (a + b - min a 8) h ≤ at3 V (min a 8) (a + b - min a 8) (h + 1) ∧
      at3 V (min a 8) (a + b - min a 8) h ≤ at3 V (min a 8) (a + b - min a 8 + 1) h := fun a b x hq => by
    have h1 := allL_ok (allL_ok (allL_ok h (min a 8) (List.mem_range.mpr (by omega))) (a + b - min a 8)
      (List.mem_range.mpr (show _ < q - min a 8 by omega))) x (List.mem_range.mpr (show _ < q - min a 8 - (a + b - min a 8) by omega))
    obtain ⟨h2, h3⟩ := cond_tt h1
    exact ⟨Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3⟩
  refine ⟨fun a b h _ => tabN_nn _ _ _ _ _, fun a b x hq => ?_, fun a b x hq => ?_⟩
  · unfold tabN
    rw [show a + (b + 1) - min a 8 = a + b - min a 8 + 1 by omega]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (key a b x hq).2) (by positivity)
  · exact div_le_div_of_nonneg_right (by exact_mod_cast (key a b x hq).1) (by positivity)

theorem mxL_ge : ∀ (l : List ℕ) (i : ℕ), nth 0 l i ≤ mxL l
  | [], i => by rw [nth_dflt 0 (by simp)]; exact Nat.zero_le _
  | a :: l, i => by
    have e : mxL (a :: l) = max a (mxL l) := mx2_eq _ _
    rw [e]
    cases i with
    | zero => exact le_max_left _ _
    | succ i => exact (show nth 0 (a :: l) (i + 1) = nth 0 l i by rw [nth_eq, nth_eq]; simp) ▸ (mxL_ge l i).trans (le_max_right _ _)

theorem nth_tk : ∀ (n i : ℕ) (l : List ℕ), i < n → nth 0 (tk n l) i = nth 0 l i
  | 0, _, _, h => absurd h (by omega)
  | n + 1, i, [], _ => rfl
  | n + 1, 0, a :: l, _ => rfl
  | n + 1, i + 1, a :: l, h => nth_tk n i l (by omega)

/-- Slots of the right side. -/
theorem rhs_ok {q : ℕ} {R pe np : List ℕ} (h : rhsC q R pe np = true) {s : ℕ} {x : ℕ} (hs : s + x ≤ q) : nth 0 np s = topP s 9 ∧
    ∀ i < topP s 9, slot 192 (nth 0 R s * nth 0 pe x) i = slot 192 (nth 0 R s) i * nth 0 pe x := by
  obtain ⟨h1, h2⟩ := cond_tt (allL_ok h s (List.mem_range.mpr (by omega)))
  rw [fn_eq] at h2
  obtain ⟨h3, h4⟩ := cond_tt h2
  refine ⟨Nat.eq_of_beq_eq_true h1, fun i hi => ?_⟩
  obtain ⟨a, b⟩ := slotG_ok (Nat.le_of_ble_eq_true h3) _ _ h4
  have lt : ∀ i, slot 192 (nth 0 R s) i * nth 0 pe x < 2 ^ 192 := fun i => by
    have c : slot 192 (nth 0 R s) i < 2 ^ 192 / (mxL (tk (q - s + 1) pe) + 1) := b i
    have m := mxL_ge (tk (q - s + 1) pe) x
    rw [nth_tk _ _ _ (by omega)] at m
    have d := Nat.div_mul_le_self (2 ^ 192) (mxL (tk (q - s + 1) pe) + 1)
    have P : 0 < 2 ^ 192 / (mxL (tk (q - s + 1) pe) + 1) := Nat.le_of_ble_eq_true h3
    calc _ ≤ slot 192 (nth 0 R s) i * (mxL (tk (q - s + 1) pe) + 1) := Nat.mul_le_mul_left _ (by omega)
      _ < 2 ^ 192 / (mxL (tk (q - s + 1) pe) + 1) * (mxL (tk (q - s + 1) pe) + 1) := Nat.mul_lt_mul_of_pos_right c (by omega)
      _ ≤ _ := d
  conv_lhs => rw [a, pack_mul]
  exact slot_pack (fun j _ => lt j) hi

theorem ubar_eq {q s h : ℕ} (hs : s + h ≤ q) {V : List (List (List ℕ))} {X : ℕ → ℕ → ℕ → ℕ} (hV : Rep q V X) :
    ubar (2 ^ (40 + 3 * (q - s))) (nth [] (wHs q 65536) h) s (ext q (q - s - h) (nth [] (mp (lay q (binL q) V) (List.range (q + 1))) (q - s - h))) =
      rl (s + 1) (vv q X s h) := by
  rw [mp_eq, nth_map [] _ (by omega), lay_nth (by omega) hV, ext_eq, wHs_nth (by omega)]
  unfold ubar
  rw [tk_rl _ _ _ (by simp only [Nat.succ_eq_add_one]; omega), mp_eq, List.map_map]
  refine rl_congr rfl fun x hx => ?_
  change dt (rl (h + 1) (whN 65536 h)) (rl (q - (q - s - h) - x + 1) fun j => LL X (q - s - h) (min x 8) (x + j - min x 8)) / _ + 1 = _
  rw [dt_rl _ _ _ _ (by omega)]; rfl

/-- **No slot overflows**: slot `i` of the left side is the integer sum. -/
theorem lhs_slot {Q q : ℕ} (hQ : q ≤ Q) (hq : q ≤ 28) {TJ : List (List ℕ)} {SQ : List (List (List ℕ))} (hC : SQchk Q TJ SQ = true) {s t : ℕ} (hs : s ≤ q)
    (ht : t ≤ 60) {U W : ℕ → ℕ} (hU : ∀ x ≤ s, U x ≤ 2 ^ 70) (hW : ∀ x ≤ s, W x ≤ 2 ^ 70) {i : ℕ} (hi : i < topP s 9) :
    slot 192 (2 ^ t * dt (nth [] TJ s) (rl (s + 1) W) + dt2 (nth [] SQ s) (rl (s + 1) U)) i =
      2 ^ t * ∑ x ∈ range (s + 1), slot 192 (nth 0 (nth [] TJ s) x) i * W x +
      ∑ x ∈ range (s + 1), (∑ j ∈ range (s + 1 - x - x), slot 192 (at3 SQ s x j) i * U (x + j)) * U x := by
  obtain ⟨c1, c2, c3, c4⟩ := sqchk_ok hC (hs.trans hQ)
  have e1 : dt (nth [] TJ s) (rl (s + 1) W) = pack 192 (topP s 9) fun i => ∑ x ∈ range (s + 1), slot 192 (nth 0 (nth [] TJ s) x) i * W x := by
    conv_lhs => rw [c1]
    rw [dt_rl _ _ _ _ le_rfl, ← pack_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [mem_range] at hx
    conv_lhs => rw [(c3 x (by omega)).1]
    exact pack_mul _ _ _
  have e2 : dt2 (nth [] SQ s) (rl (s + 1) U) = pack 192 (topP s 9) fun i =>
      ∑ x ∈ range (s + 1), (∑ j ∈ range (s + 1 - x - x), slot 192 (at3 SQ s x j) i * U (x + j)) * U x := by
    rw [c2, dt2_rl _ _ _ _ fun x _ => by omega, ← pack_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [mem_range] at hx
    rw [← pack_mul, ← pack_sum]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    conv_lhs => rw [(c4 x (by omega) j hj).1]
    exact pack_mul _ _ _
  rw [e1, e2, mul_comm (2 ^ t), pack_mul, pack_add, slot_pack (fun k _ => ?_) hi, mul_comm (2 ^ t)]
  have b1 : ∑ x ∈ range (s + 1), slot 192 (nth 0 (nth [] TJ s) x) k * W x ≤ 29 * (2 ^ 42 * 2 ^ 70) := by
    refine (sum_le_card_nsmul _ _ (2 ^ 42 * 2 ^ 70) fun x hx => ?_).trans (by rw [card_range, smul_eq_mul]; exact Nat.mul_le_mul_right _ (by omega))
    rw [mem_range] at hx
    exact Nat.mul_le_mul ((c3 x (by omega)).2 k).le (hW x (by omega))
  have b2 : ∑ x ∈ range (s + 1), (∑ j ∈ range (s + 1 - x - x), slot 192 (at3 SQ s x j) k * U (x + j)) * U x ≤ 29 * (29 * (2 ^ 42 * 2 ^ 70) * 2 ^ 70) := by
    refine (sum_le_card_nsmul _ _ (29 * (2 ^ 42 * 2 ^ 70) * 2 ^ 70) fun x hx => ?_).trans (by rw [card_range, smul_eq_mul]; exact Nat.mul_le_mul_right _ (by omega))
    rw [mem_range] at hx
    refine Nat.mul_le_mul ((sum_le_card_nsmul _ _ (2 ^ 42 * 2 ^ 70) fun j hj => ?_).trans
      (by rw [card_range, smul_eq_mul]; exact Nat.mul_le_mul_right _ (by omega))) (hU x (by omega))
    rw [mem_range] at hj
    exact Nat.mul_le_mul ((c4 x (by omega) j hj).2 k).le (hU _ (by omega))
  have b3 : (2 : ℕ) ^ t ≤ 2 ^ 60 := Nat.pow_le_pow_right (by norm_num) ht
  calc _ ≤ 29 * (2 ^ 42 * 2 ^ 70) * 2 ^ 60 + 29 * (29 * (2 ^ 42 * 2 ^ 70) * 2 ^ 70) := add_le_add (Nat.mul_le_mul b1 b3) b2
    _ < _ := by norm_num

/-- The value of step M2 is at most the right side of the program. -/
theorem m2R_val {Q q : ℕ} (hQ : q ≤ Q) (hq : q ≤ 28) {TJ : List (List ℕ)} {SQ Y V : List (List (List ℕ))} (hC : SQchk Q TJ SQ = true)
    {R pe np : List ℕ} (hc : m2C q R pe np Y V = true) {t eY eV : ℕ} (ht : t ≤ 60) (te : 2 * eY = t + eV)
    (run : m2R q (binL q) TJ SQ R pe np (Nat.pow 2 t) Y V = true) {KS w : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} (hw : RootOK q KS w)
    (hl : ∀ a a' c x u, a + a' + c ≤ q → x ≤ u → x + u ≤ a + a' + c → w a a' c x u + (if x < u then w a a' c u x else 0) ≤
      (slot 192 (at3 SQ (a + a' + c) x (u - x)) (pos2 (a + a' + c) a a') : ℕ) / 2 ^ 40)
    {a a' c H : ℕ} (hs : a + a' + c + H ≤ q) :
    m2V (tjQ TJ) w (tabQ V eV) (tabQ Y eY) q a a' c H ≤
      (slot 192 (nth 0 R (a + a' + c)) (pos2 (a + a' + c) a a') * nth 0 pe H : ℕ) / 2 ^ (40 + 2 * eY) := by
  obtain ⟨sY, hc⟩ := cond_tt hc
  obtain ⟨sV, hc⟩ := cond_tt hc
  obtain ⟨bY, hc⟩ := cond_tt hc
  obtain ⟨bV, hc⟩ := cond_tt hc
  obtain ⟨_, hr⟩ := cond_tt hc
  have rY := shp_rep sY
  have rV := shp_rep sV
  obtain ⟨s, es⟩ : ∃ s, s = a + a' + c := ⟨_, rfl⟩
  obtain ⟨i, ei⟩ : ∃ i, i = pos2 s a a' := ⟨_, rfl⟩
  have hi : i < topP s 9 := ei ▸ pos2_lt (by omega)
  have hl' := hl a a' c
  unfold m2V tjQ
  rw [← es] at hs hl' ⊢
  rw [← ei] at hl' ⊢
  let U := vv q (at3 Y) s H
  let W := vv q (at3 V) s H
  have hU : ∀ x ≤ s, U x ≤ 2 ^ 70 := fun x hx => vv_lt hq (fun c b h _ _ => bigC_ok bY c b h) hs hx
  have hW : ∀ x ≤ s, W x ≤ 2 ^ 70 := fun x hx => vv_lt hq (fun c b h _ _ => bigC_ok bV c b h) hs hx
  have gU : ∀ x ≤ s, 2 ^ eY * barK 1 (tabQ Y eY) x H (q - s - H) ≤ U x := fun x hx => vv_ge rY eY hs hx
  have gW : ∀ x ≤ s, 2 ^ eV * barK 1 (tabQ V eV) x H (q - s - H) ≤ W x := fun x hx => vv_ge rV eV hs hx
  have g0 : ∀ x ≤ s, 0 ≤ barK 1 (tabQ Y eY) x H (q - s - H) := fun x _ => by
    rw [barK_one]; exact mb_nonneg fun _ _ _ _ => tabN_nn _ _ _ _ _
  -- the check at `s`, `H`
  have key : 2 ^ t * ∑ x ∈ range (s + 1), slot 192 (nth 0 (nth [] TJ s) x) i * W x +
      ∑ x ∈ range (s + 1), (∑ j ∈ range (s + 1 - x - x), slot 192 (at3 SQ s x j) i * U (x + j)) * U x ≤ slot 192 (nth 0 R s) i * nth 0 pe H := by
    unfold m2R at run
    simp only [fn2_eq, fn3_eq, fn_eq, fn1_eq] at run
    have r1 := allL_ok run s (List.mem_range.mpr (by omega))
    have r2 := allL_ok r1 H (List.mem_range.mpr (show H < q - s + 1 by omega))
    obtain ⟨n1, n2⟩ := rhs_ok hr hs
    have r3 := sleq_ok _ _ _ r2 i (by rw [n1]; exact hi)
    have u1 := ubar_eq hs rY
    have u2 := ubar_eq hs rV
    refine le_trans (le_of_eq ?_) (r3.trans_eq (n2 i hi))
    rw [← lhs_slot hQ hq hC (show s ≤ q by omega) ht hU hW hi]
    exact congrArg (fun z => slot 192 z i) (congrArg₂ (fun a b => 2 ^ t * dt (nth [] TJ s) a + dt2 (nth [] SQ s) b) u2.symm u1.symm)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (Nat.cast_le.mpr key)
  push_cast
  rw [fold_sum, add_mul]
  refine add_le_add ?_ ?_
  · rw [sum_mul, mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [mem_range] at hx
    have := mul_le_mul_of_nonneg_left (gW x (by omega)) (show (0 : ℚ) ≤ (slot 192 (nth 0 (nth [] TJ s) x) i : ℚ) * 2 ^ t by positivity)
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
    rw [te, pow_add, pow_add]; field_simp
  · rw [sum_mul]
    refine sum_le_sum fun x hx => ?_
    rw [sum_mul, sum_mul]
    refine sum_le_sum fun j hj => ?_
    rw [mem_range] at hx hj
    have l := hl' x (x + j) (by omega) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left, le_div_iff₀ (by positivity)] at l
    have g1 := gU x (by omega)
    have g2 := gU (x + j) (by omega)
    have z1 := g0 x (by omega)
    have z2 := g0 (x + j) (by omega)
    have uu := mul_le_mul g1 g2 (by positivity) (Nat.cast_nonneg _)
    calc _ = ((w a a' c x (x + j) + if x < x + j then w a a' c (x + j) x else 0) * 2 ^ 40) *
          (2 ^ eY * barK 1 (tabQ Y eY) x H (q - s - H) * (2 ^ eY * barK 1 (tabQ Y eY) (x + j) H (q - s - H))) := by
          rw [show 40 + 2 * eY = 40 + eY + eY by ring, pow_add, pow_add]; ring
      _ ≤ (slot 192 (at3 SQ s x j) i : ℚ) * ((U x : ℚ) * (U (x + j) : ℚ)) := mul_le_mul l uu (by positivity) (by positivity)
      _ = _ := by ring

/-- The right side fits under `E a a' * e2 ^ c * e1 ^ H` (with `E` raised by `2 ^ -20`). -/
noncomputable def fitC (q g : ℕ) (R pe : List ℕ) (E : List (List ℕ)) (e2 e1 : ℕ) : Bool :=
  cond (allL (fun h => Nat.ble (Nat.mul (nth 0 pe h) (Nat.pow 2 (Nat.mul 16 h))) (Nat.mul (Nat.pow 2 30) (Nat.pow e1 h))) (List.range (Nat.succ q)))
  (allL (fun s => allL (fun a => allL (fun a' => Nat.ble
      (Nat.mul (Nat.mod (Nat.div (nth 0 R s) (Nat.pow (Nat.pow 2 192) (pos2 s a a'))) (Nat.pow 2 192)) (Nat.pow 2 (Nat.mul 16 (Nat.sub (Nat.sub s a) a'))))
      (Nat.mul (Nat.mul (nth 0 (nth [] E a) a') 1048577) (Nat.mul (Nat.pow 2 g) (Nat.pow e2 (Nat.sub (Nat.sub s a) a')))))
    (List.range (Nat.succ (Nat.sub s a)))) (List.range (Nat.succ s))) (List.range (Nat.succ q))) false

/-- Bound M2 in the form of the next steps. -/
noncomputable def m2E (E : List (List ℕ)) (eE e2 e1 : ℕ) (a a' c H : ℕ) : ℚ :=
  ((nth 0 (nth [] E a) a' : ℕ) : ℚ) * 1048577 / 2 ^ (eE + 20) * ((e2 : ℚ) / 2 ^ 16) ^ c * ((e1 : ℚ) / 2 ^ 16) ^ H

theorem fitC_ok {q g : ℕ} {R pe : List ℕ} {E : List (List ℕ)} {e2 e1 : ℕ} (h : fitC q g R pe E e2 e1 = true) {eE eY : ℕ} (ee : 40 + 2 * eY = eE + 20 + g + 30)
    {a a' c H : ℕ} (hs : a + a' + c + H ≤ q) :
    ((slot 192 (nth 0 R (a + a' + c)) (pos2 (a + a' + c) a a') * nth 0 pe H : ℕ) : ℚ) / 2 ^ (40 + 2 * eY) ≤ m2E E eE e2 e1 a a' c H := by
  obtain ⟨h1, h2⟩ := cond_tt h
  have p1 : nth 0 pe H * 2 ^ (16 * H) ≤ 2 ^ 30 * e1 ^ H := Nat.le_of_ble_eq_true (allL_ok h1 H (List.mem_range.mpr (by omega)))
  have p2 := Nat.le_of_ble_eq_true (allL_ok (allL_ok (allL_ok h2 (a + a' + c) (List.mem_range.mpr (by omega))) a (List.mem_range.mpr (by omega))) a'
    (List.mem_range.mpr (show a' < a + a' + c - a + 1 by omega)))
  have e : a + a' + c - a - a' = c := by omega
  change slot 192 (nth 0 R (a + a' + c)) (pos2 (a + a' + c) a a') * 2 ^ (16 * (a + a' + c - a - a')) ≤
    nth 0 (nth [] E a) a' * 1048577 * (2 ^ g * e2 ^ (a + a' + c - a - a')) at p2
  rw [e] at p2
  have p := Nat.mul_le_mul p2 p1
  generalize slot 192 (nth 0 R (a + a' + c)) (pos2 (a + a' + c) a a') = S at p ⊢
  have p' : (S : ℚ) * 2 ^ (16 * c) * ((nth 0 pe H : ℕ) * 2 ^ (16 * H)) ≤ (nth 0 (nth [] E a) a' : ℕ) * 1048577 * (2 ^ g * e2 ^ c) * (2 ^ 30 * e1 ^ H) := by exact_mod_cast p
  unfold m2E
  rw [div_pow, div_pow, ← pow_mul, ← pow_mul, ee, div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have := mul_le_mul_of_nonneg_right p' (show (0 : ℚ) ≤ 2 ^ (eE + 20) by positivity)
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
  · ring
  · rw [pow_add _ (eE + 20 + g) 30, pow_add _ (eE + 20) g]; ring

/-- **The kernel program of step M2 is sound.** Open: the laws of the local literals (`TJOK`, `KSOK`, `SQOK`) and the bounds after the round. -/
theorem m2R_sound {Q q : ℕ} (hQ : q ≤ Q) (hq : q ≤ 28) {TJ : List (List ℕ)} {SQ Y V : List (List (List ℕ))} (hC : SQchk Q TJ SQ = true)
    {KS : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} (lJ : TJOK q (tjQ TJ)) (lS : KSOK q KS) (lR : SQOK q KS SQ)
    {R pe np : List ℕ} {E : List (List ℕ)} {t eY eV g eE e2 e1 : ℕ} (hc : m2C q R pe np Y V = true) (hf : fitC q g R pe E e2 e1 = true) (ht : t ≤ 60)
    (te : 2 * eY = t + eV) (ee : 40 + 2 * eY = eE + 20 + g + 30) (run : m2R q (binL q) TJ SQ R pe np (Nat.pow 2 t) Y V = true)
    {I : Type} [Fintype I] [DecidableEq I] (hI : Fintype.card I = q) {Φ : (I → Owner) → Owner → Owner → ℚ}
    (d : D0OK q Φ fun a b h a' b' h' _ => tabQ Y eY a b h * tabQ Y eY a' b' h') (m : MOK Φ (tabQ V eV)) :
    M2OK (pairRound Φ) (m2E E eE e2 e1) := by
  obtain ⟨w, hw, hl⟩ := lR
  have mY : monC q Y = true := (cond_tt (cond_tt (cond_tt (cond_tt (cond_tt hc).2).2).2).2).1
  intro p u u' h1 h2
  have eG : clG p u' = clG p u := by unfold clG; rw [h1]
  have aa : sA p u + sA p u' ≤ (clG p u).card := by
    unfold sA
    rw [← card_union_of_disjoint]
    · exact card_le_card (union_subset (clA_sub p u) (eG ▸ clA_sub p u'))
    · rw [disjoint_left]; intro i; simp only [clA, mem_filter, mem_univ, true_and]; intro h3 h4; exact h2 (h3.symm.trans h4)
  have L := card_L p u
  have G := card_G p u
  have LU := card_le_univ (clL p u)
  rw [hI] at LU
  have hs : sA p u + sA p u' + ((clG p u).card - sA p u - sA p u') + sH p u ≤ q := by omega
  exact (m2_step hI lJ lS hw (fun _ _ _ _ => tabN_nn _ _ _ _ _) (monC_ok mY eY) d m p u u' h1 h2).trans
    ((m2R_val hQ hq hC hc ht te run hw hl hs).trans (fitC_ok hf ee hs))
end P512S

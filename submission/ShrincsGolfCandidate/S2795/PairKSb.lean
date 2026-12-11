import ShrincsGolfCandidate.S2795.PairKSa
/-! # Programs for rounds 0 and 1 are right: scalar products and merge families (`PairKSb.lean`) -/
namespace P512K
open P512S Finset PowerSeries
open P512G hiding cond_ble an_eq
open scoped Nat
set_option exponentiation.threshold 100000
theorem B7e : B7 = 2 ^ 144 := rfl
theorem B9e : B9 = 2 ^ 640 := rfl
theorem tab_map {α : Type} (n : ℕ) (f : ℕ → α) : tab n f = (List.range n).map f := by rw [tab, mp_eq]
/-! ### Scalar products -/
theorem dt_tab {w B s m m' : ℕ} {f g : ℕ → ℕ} (hw : B = 2 ^ w) (hf : ∀ x ≤ s, f x ≤ m) (hg : ∀ x ≤ s, g x ≤ m') (hB : (s + 1) * (m * m') < B) : dt w s (pk B (tab (s + 1) f)) (rk B (tab (s + 1) g) 0) = ∑ x ∈ range (s + 1), f x * g x := by
  have := dt_eq (L := List.range (s + 1)) (f := f) (g := g) (m := m) (m' := m') hw (fun a ha => hf a (by simpa [Nat.lt_succ_iff] using ha)) (fun a ha => hg a (by simpa [Nat.lt_succ_iff] using ha)) (by rwa [List.length_range]) (by simp)
  rw [List.length_range, Nat.add_sub_cancel] at this
  rw [tab_map, tab_map, this, sumR]
theorem ix_eq (s : ℕ) : ix s = (List.range (s + 1)).flatMap fun x => (List.range (s - x + 1)).map fun z => (x, z) := by
  unfold ix; rw [fm_eq]; congr 1; funext x; rw [mp_eq]; rfl
theorem ix_mem {s : ℕ} {t : ℕ × ℕ} : t ∈ ix s ↔ t.1 + t.2 ≤ s := by
  rw [ix_eq]; simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨x, hx, z, hz, rfl⟩; dsimp only; omega
  · intro h; exact ⟨t.1, by omega, t.2, by omega, rfl⟩
theorem ix_sum {M : Type*} [AddCommMonoid M] (s : ℕ) (f : ℕ × ℕ → M) : ((ix s).map f).sum = ∑ x ∈ range (s + 1), ∑ z ∈ range (s - x + 1), f (x, z) := by
  have : ∀ l : List ℕ, ((l.flatMap fun x => (List.range (s - x + 1)).map fun z => (x, z)).map f).sum = (l.map fun x => ∑ z ∈ range (s - x + 1), f (x, z)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons, List.map_map, ← sumR]; rfl
  rw [ix_eq, this, sumR]
theorem ix_len {s : ℕ} (hs : s ≤ 28) : (ix s).length - 1 = ln s ∧ (ix s).length ≤ 435 ∧ ix s ≠ [] := by
  have : ∀ s ≤ 28, (ix s).length - 1 = ln s ∧ (ix s).length ≤ 435 ∧ 0 < (ix s).length := by decide +kernel
  obtain ⟨a, b, c⟩ := this s hs
  exact ⟨a, b, List.length_pos_iff.mp c⟩
theorem dt_ix {s m m' : ℕ} {f g : ℕ × ℕ → ℕ} (hs : s ≤ 28) (hf : ∀ t ∈ ix s, f t ≤ m) (hg : ∀ t ∈ ix s, g t ≤ m') (hB : 435 * (m * m') < B7) :
    dt 144 (ln s) (pk B7 (mp f (ix s))) (rk B7 (mp g (ix s)) 0) = ∑ x ∈ range (s + 1), ∑ z ∈ range (s - x + 1), f (x, z) * g (x, z) := by
  obtain ⟨a, b, c⟩ := ix_len hs
  rw [← a, mp_eq, mp_eq, dt_eq B7e hf hg (lt_of_le_of_lt (Nat.mul_le_mul_right _ b) hB) c, ix_sum]

/-! ### Bilinear forms in series -/
theorem C_cm (c : ℚ) (p : PS) (n : ℕ) : coeff n (C c * p) = c * coeff n p := coeff_C_mul _ _ _
/-- `∑ E y y' P y P' y'` over `y + y' ≤ q`. -/
noncomputable def sE (q : ℕ) (E : ℕ → ℕ → ℚ) (P P' : ℕ → PS) : PS := ∑ y' ∈ range (q + 1), (∑ y ∈ range (q - y' + 1), C (E y y') * P y) * P' y'
theorem sE_cm (q : ℕ) (E : ℕ → ℕ → ℚ) (P P' : ℕ → PS) (i : ℕ) : coeff i (sE q E P P') = ∑ j ∈ range (i + 1), ∑ y' ∈ range (q + 1), ∑ y ∈ range (q - y' + 1), E y y' * coeff j (P y) * coeff (i - j) (P' y') := by
  unfold sE
  rw [map_sum, sum_comm]
  refine sum_congr rfl fun y' _ => ?_
  rw [cm]
  exact sum_congr rfl fun j _ => by rw [map_sum, sum_mul]; exact sum_congr rfl fun y _ => by rw [C_cm]
theorem mul_le_cm {a b c : PS} {n : ℕ} (h : ∀ i ≤ n, coeff i a ≤ coeff i b) (hc : ∀ i ≤ n, 0 ≤ coeff i c) : coeff n (a * c) ≤ coeff n (b * c) := by
  rw [cm, cm]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (h i (by have := mem_range.mp hi; omega)) (hc _ (by omega))
theorem eS_pp {B q m mE : ℕ} {s t : ℚ} {E : T2} {E' : ℕ → ℕ → ℚ} {N : List ℕ} {P : ℕ → PS} (hN : ∀ y ≤ q, PP B q m s (get 0 N y) (P y)) (s0 : 0 ≤ s) (hE : ∀ y y', y + y' ≤ q → 0 ≤ E' y y' ∧ E' y y' * t ≤ get 0 (get [] E y) y' ∧ get 0 (get [] E y) y' ≤ mE) {y' : ℕ} (hy : y' ≤ q) :
    PP B q ((q + 1) * (mE * m)) (t * s) (get 0 (eS q E N) y') (∑ y ∈ range (q - y' + 1), C (E' y y') * P y) := by
  have e : get 0 (eS q E N) y' = ∑ y ∈ range (q - y' + 1), get 0 (get [] E y) y' * get 0 N y := by
    unfold eS; rw [get_tab _ _ (Nat.lt_succ_of_le hy), P512G.an_eq, zero_add, sumR]; rfl
  rw [e]
  refine (PP.sum (m := mE * m) fun y h => ?_).mono (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨a, b, c⟩ := hE y y' (by omega)
  exact ((hN y (by omega)).smul a s0 b).mono (Nat.mul_le_mul_right _ c)
theorem mT_eq (q N M : ℕ) : mT (w9 *. Nat.succ q) N M = N * M % B9 ^ (q + 1) := by
  unfold mT; rw [md_eq, B9e, ← pow_mul]; rfl
theorem tp_eq (q N : ℕ) : tp q N = N / B9 ^ q := by unfold tp; rw [sr_eq, B9e, ← pow_mul]; rfl
theorem sl_eq (N k : ℕ) : sl N k = N / B9 ^ k % B9 := by unfold sl; rw [md_eq, sr_eq, B9e, ← pow_mul]; rfl
theorem mS_pp {B q m m' : ℕ} {s s' : ℚ} {N N' : List ℕ} {P P' : ℕ → PS} (hN : ∀ y ≤ q, PP B q m s (get 0 N y) (P y)) (hN' : ∀ y ≤ q, PP B q m' s' (get 0 N' y) (P' y)) (s0' : 0 ≤ s') (hb : B = B9) (hB : (q + 1) * (m * m') < B) :
    PP B q ((q + 1) * ((q + 1) * (m * m'))) (s * s') (mS q (w9 *. Nat.succ q) N N') (∑ y ∈ range (q + 1), P y * P' y) := by
  have e : mS q (w9 *. Nat.succ q) N N' = ∑ y ∈ range (q + 1), get 0 N y * get 0 N' y % B ^ (q + 1) := by unfold mS; rw [P512G.an_eq, zero_add, sumR]; exact sum_congr rfl fun y _ => by rw [hb, mT_eq]
  rw [e]
  exact PP.sum fun y hy => (hN y (by omega)).mul (hN' y (by omega)) s0' hB
theorem ex_nn {γ : ℚ} (h : 0 ≤ γ) (i : ℕ) : 0 ≤ coeff i (ex γ) := by rw [ex, coeff_mk]; positivity
theorem fct_eq (n : ℕ) : fct n = n ! := by induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]; rfl
/-- The series of the signatures that count nowhere. -/
theorem eL_pp {B q n d m : ℕ} {γ : ℚ} (d0 : 0 < d) (hγ : γ = n / d) (h : bd m (eL q n d) = true) : PP B q m (2 ^ 56) (pk B (eL q n d)) (ex γ) := by
  refine PP.tab fun i hi => ⟨bd_tab h i (by omega), ex_nn (by rw [hγ]; positivity) i, ?_⟩
  rw [ex, coeff_mk, hγ, div_pow]
  refine le_trans (le_of_eq ?_) (cl_le (by nrm; rw [fct_eq]; positivity))
  nrm; rw [fct_eq]; push_cast; have := f0 i; field_simp; norm_num

theorem gm2 (f : List ℕ → ℕ) (h : f [] = 0) (T : P512K.T3) (x y : ℕ) : get 0 (get [] (mp (fun R => mp f R) T) x) y = f (get [] (get [] T x) y) := by
  have g : ∀ {α β : Type} (f : α → β) (d : α) (l : List α) (i : ℕ), get (f d) (mp f l) i = f (get d l i) := fun f d l i => by rw [get_eq, get_eq, mp_eq, List.getD_map]
  have a := g (fun R => mp f R) [] T x
  change get [] _ x = _ at a
  rw [a, ← h]; exact g f [] _ y
/-! ### Merge families of round 2 -/
noncomputable def qS (q : ℕ) (K : ℕ → ℕ → ℕ → ℚ) (e0 : ℚ) (x y : ℕ) : PS := mk fun j => if x + j ≤ q ∧ y ≤ x + j then K x j y * e0 ^ (x + j - y) / j ! else 0
theorem qS_le {q : ℕ} {K : ℕ → ℕ → ℕ → ℚ} {f : Fam} {x z i : ℕ} (h : x + z + i ≤ q) : coeff i (g2 1 1 fun j k => mrg K f x j z k) = coeff i (sE q f.E (qS q K f.e0 x) (qS q K f.e0 z)) := by
  rw [g2, coeff_mk, sE_cm]
  refine sum_congr rfl fun j hj => ?_
  have hj := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [one_pow, one_pow, one_mul, one_mul]
  have e : ∀ y' ∈ range (q + 1), (∑ y ∈ range (q - y' + 1), f.E y y' * coeff j (qS q K f.e0 x y) * coeff (i - j) (qS q K f.e0 z y')) =
      if y' ≤ z + (i - j) then ∑ y ∈ range (x + j + 1), K x j y * K z (i - j) y' * f.E y y' * f.e0 ^ (x + j - y + (z + (i - j) - y')) / (j ! * (i - j)!) else 0 := fun y' _ => by
    split_ifs with h'
    · rw [← cut (show x + j ≤ q - y' by omega)]
      refine sum_congr rfl fun y _ => ?_
      rw [qS, qS, coeff_mk, coeff_mk, if_pos (show z + (i - j) ≤ q ∧ y' ≤ z + (i - j) by omega)]
      by_cases hy : y ≤ x + j
      · rw [if_pos ⟨by omega, hy⟩, if_pos hy, pow_add]; have := f0 j; have := f0 (i - j); field_simp
      · rw [if_neg fun h => hy h.2, if_neg hy]; ring
    · refine sum_eq_zero fun y _ => ?_
      rw [qS, qS, coeff_mk, coeff_mk, if_neg (c := z + (i - j) ≤ q ∧ _) fun h => h' h.2, mul_zero]
  rw [sum_congr rfl e, cut (by omega), sum_comm]
  unfold mrg
  simp only [sum_div]
/-! ### Rows of a table as series -/
theorem zh_get (a : ℕ) (r s : List ℕ) : (zh a r s).length = s.length ∧ ∀ y < s.length, get 0 (zh a r s) y = get 0 r y * a + B9 * get 0 s y := by
  induction r generalizing s with
  | nil =>
    have e : zh a [] s = s.map fun s => B9 * s := mp_eq _ _
    rw [e]; refine ⟨List.length_map _, fun y hy => ?_⟩
    rw [get_eq, get_eq, get_eq]; simp [List.getD_eq_getElem?_getD, hy]
  | cons b r ih => cases s with
    | nil => exact ⟨rfl, fun y hy => absurd hy (Nat.not_lt_zero _)⟩
    | cons c s =>
      have e : zh a (b :: r) (c :: s) = (b * a + B9 * c) :: zh a r s := rfl
      rw [e]; refine ⟨by rw [List.length_cons, (ih s).1]; rfl, fun y hy => ?_⟩
      cases y with
      | zero => rfl
      | succ y => exact (ih s).2 y (Nat.lt_of_succ_lt_succ hy)
theorem tl_get {α : Type} (d : α) (l : List α) (i : ℕ) : get d (List.tail l) i = get d l (i + 1) := by rw [get_eq, get_eq]; cases l <;> simp
theorem hz_get (z : List ℕ) (hz0 : ∀ y, get 0 z y = 0) (n : ℕ) (l : T2) (w : List ℕ) : (hz z n l w).length = z.length ∧ ∀ y < z.length, get 0 (hz z n l w) y = pv B9 n fun j => get 0 (get [] l j) y * get 0 w j := by
  induction n generalizing l w with
  | zero => exact ⟨rfl, fun y _ => hz0 y⟩
  | succ n ih =>
    have e : hz z (n + 1) l w = zh (get 0 w 0) (get [] l 0) (hz z n (List.tail l) (List.tail w)) := by
      change ev l (fun l => ev w fun w => fL (hz z n (List.tail l) (List.tail w)) fun s => zh (get 0 w 0) (get [] l 0) s) = _
      rw [ev_eq, ev_eq, fL_eq]
    obtain ⟨a, b⟩ := ih (List.tail l) (List.tail w)
    obtain ⟨a', b'⟩ := zh_get (get 0 w 0) (get [] l 0) (hz z n (List.tail l) (List.tail w))
    rw [e]; refine ⟨a'.trans a, fun y hy => ?_⟩
    rw [b' y (by omega), b y hy, pv_succ]
    simp only [tl_get]
theorem drp_get {α : Type} (d : α) (k : ℕ) (l : List α) (i : ℕ) : get d (drp k l) i = get d l (k + i) := by
  induction k generalizing l with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih => exact (ih (List.tail l)).trans (by rw [tl_get]; congr 1; omega)
theorem qT_get {q x y : ℕ} (K : P512K.T3) (w : List ℕ) (hx : x ≤ q) (hy : y ≤ q) : get 0 (get [] (qT q K w) x) y = pv B9 (q - x + 1) fun j => rd3 K x j y * get 0 w j := by
  have e : get [] (qT q K w) x = hz (tab (q + 1) fun _ => 0) (q - x + 1) (drp (x - min x 8) (get [] K (min x 8))) w := by
    unfold qT; rw [fL_eq, get_tab _ _ (Nat.lt_succ_of_le hx), fL_eq, mn_eq]; rfl
  have z : ∀ y, get 0 (tab (q + 1) fun _ => 0) y = 0 := fun y => by
    rcases get_mem 0 (tab (q + 1) fun _ => 0) y with h | h
    · obtain ⟨_, _, h⟩ := mem_tab.mp h; exact h.symm
    · exact h
  have l : (tab (q + 1) fun _ => 0).length = q + 1 := by rw [tab_map]; simp
  rw [e, (hz_get _ z _ _ _).2 y (by omega)]
  refine pv_congr fun j _ => ?_
  rw [drp_get, rd3_eq, rw3]; congr 4; omega
theorem qT_pp {q x y m : ℕ} {s : ℚ} {K : P512K.T3} {w : List ℕ} {p : PS} (hx : x ≤ q) (hy : y ≤ q) (h : ∀ j, x + j ≤ q → rd3 K x j y * get 0 w j ≤ m ∧ 0 ≤ coeff j p ∧ coeff j p * s ≤ (rd3 K x j y * get 0 w j : ℕ)) (h0 : ∀ j, ¬ x + j ≤ q → coeff j p = 0) :
    PP B9 q m s (get 0 (get [] (qT q K w) x) y) p := by
  refine ⟨fun j => if x + j ≤ q then rd3 K x j y * get 0 w j else 0, ?_, fun j _ => ?_⟩
  · have a := pv_split B9 (q - x + 1) x fun j => if x + j ≤ q then rd3 K x j y * get 0 w j else 0
    rw [show q - x + 1 + x = q + 1 by omega] at a
    rw [qT_get K w hx hy, a, show (pv B9 x fun i => if x + (q - x + 1 + i) ≤ q then rd3 K x (q - x + 1 + i) y * get 0 w (q - x + 1 + i) else 0) = 0 from sum_eq_zero fun i _ => by dsimp only; rw [if_neg (by omega), zero_mul], mul_zero, add_zero]
    exact pv_congr fun i hi => (if_pos (by omega)).symm
  · dsimp only
    split_ifs with c
    · exact h j c
    · rw [h0 j c]; simp
/-- Weights `(b / 16) ^ j / j!` at scale `2 ^ 48`. -/
theorem wj_ge (b j : ℕ) : ((b : ℚ) / 16) ^ j / j ! * 2 ^ 48 ≤ cl (b ^. j *. 2 ^. 48) (16 ^. j *. fct j) := by
  refine cl_ge (by nrm; rw [fct_eq]; positivity) (le_of_eq ?_)
  nrm; rw [fct_eq, div_pow]; push_cast; have := f0 j; field_simp; norm_num
/-- Round 2: one leaf. -/
theorem kE_pp {q e0 : ℕ} {e : ℚ} {K1 : P512K.T3} {K : ℕ → ℕ → ℕ → ℚ} (he : e = e0 / 2 ^ 16) (k0 : ∀ a b x, 0 ≤ K a b x) (hK : ∀ a b x, a + b ≤ 28 → x ≤ a + b → K a b x ≤ rd3 K1 a b x / 2 ^ 40) (hq : q ≤ 28) {P : P512K.T3}
    (hP : P = kE q K1 (tab (Nat.succ q) fun k => cl (e0 ^. k *. 2 ^. 24) (2 ^. (16 *. k)))) (hb : bd3 (2 ^ 80) P = true) {x y : ℕ} (hx : x ≤ q) (hy : y ≤ q) :
    PP B9 q (2 ^ 128) (2 ^ 112) (get 0 (get [] (qT q P (tab (Nat.succ q) fun j => cl (2 ^. 48) (fct j))) x) y) (qS q K e x y) := by
  have e1 : 0 ≤ e := by rw [he]; positivity
  refine qT_pp hx hy (fun j hj => ?_) fun j hj => by rw [qS, coeff_mk, if_neg fun h => hj h.1]
  rw [get_tab _ _ (show j < Nat.succ q by omega), qS, coeff_mk]
  have w0 : (1 : ℚ) / j ! * 2 ^ 48 ≤ cl (2 ^. 48) (fct j) := cl_ge (by rw [fct_eq]; positivity) (le_of_eq (by rw [fct_eq]; nrm; push_cast; have := f0 j; field_simp; norm_num))
  have w1 : cl (2 ^. 48) (fct j) ≤ 2 ^ 48 := by
    have f1 : 0 < fct j := by rw [fct_eq]; positivity
    change (2 ^ 48 + (fct j - 1)) / fct j ≤ 2 ^ 48
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul f1]
    have : 2 ^ 48 ≤ 2 ^ 48 * fct j := Nat.le_mul_of_pos_right _ f1
    rw [Nat.succ_mul]; omega
  refine ⟨(Nat.mul_le_mul (bd3_ok hb _ _ _) w1).trans (by norm_num), ?_⟩
  by_cases h2 : y ≤ x + j
  · rw [if_pos ⟨hj, h2⟩]
    have r : rd3 P x j y = rd3 K1 x j y * cl (e0 ^ (x + j - y) * 2 ^ 24) (2 ^ (16 * (x + j - y))) := by
      rw [hP, rd3_eq, rd3_eq, rw3, rw3, kE, get_tab _ _ (show min x 8 < Nat.succ (mn q 8) by rw [mn_eq]; omega), ev_eq]
      nrm
      rw [get_tab _ _ (by omega), ev_eq, get_tab _ _ (by omega), get_tab _ _ (by omega), show min x 8 + (x + j - min x 8) - y = x + j - y by omega]
    have p0 : e ^ (x + j - y) * 2 ^ 24 ≤ cl (e0 ^ (x + j - y) * 2 ^ 24) (2 ^ (16 * (x + j - y))) := cl_ge (by positivity) (le_of_eq (by rw [he, div_pow, pow_mul]; push_cast; field_simp; norm_num; ring))
    refine ⟨div_nonneg (mul_nonneg (k0 _ _ _) (by positivity)) (by positivity), ?_⟩
    have a := hK x j y (by omega) h2
    rw [le_div_iff₀ (by positivity)] at a
    rw [r]; push_cast
    refine le_trans (le_of_eq ?_) (mul_le_mul (mul_le_mul a p0 (by positivity) (by positivity)) w0 (by positivity) (by positivity))
    ring
  · rw [if_neg fun h => h2 h.2]; exact ⟨le_rfl, by rw [zero_mul]; positivity⟩
end P512K

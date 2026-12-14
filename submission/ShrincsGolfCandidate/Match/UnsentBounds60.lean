import ShrincsGolfCandidate.Match.UnsentFraction60

/-! Sparse root bounds for HT layers zero and two. -/
namespace Next60.Cost.Fraction
open ShrincsGolfCandidate.Match.Cost Mart Finset
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.Match (Shp BalAt)
noncomputable section
set_option maxRecDepth 100000

/-- Evaluate a root grid directly at selected lengths. This avoids
materializing both halves and all intermediate powers in the kernel. -/
def point (zn : ℕ) (f g : ℕ → ℕ) (s : ℕ) :=
  up (up (pwU zn 15 s) (f ((s+1)/2))) (g (s/2))

def sample (zn E : ℕ) (f g step : ℕ → ℕ) (n : ℕ) : ℕ → Pl :=
  Nat.rec (motive := fun _ => ℕ → Pl) (fun _ => .nil)
    (fun _ ih s => cond (Nat.ble s E)
      (fn (point zn f g s) fun x => .cons s x (fn (s+1+step s) ih)) .nil) n

def rootStep (s : ℕ) := cond (Nat.blt s 600) 11
  (cond (Nat.blt s 8000) (2+s/580) 39)

def sparseTest (zn E : ℕ) (f g step u : ℕ → ℕ) (n price : ℕ) :=
  Nat.ble (run u (point zn f g E) (sample zn E f g step n 2) W 0) (price * W)

def tilt (J : Jn) := uv (2^J.b) J.E0 J.E1

theorem Hull.sound {b N T : ℕ} {l : Pl} {G : ℕ → ℝ} (h : Hull)
    (hn : 2 ≤ N) (hm : ∀ s < N, G s ≤ G (s+1))
    (hg : Sq Nat.mul N G 2 l) (ht : 0 < T) (ok : h.valid b l = true) :
    rhs N b G T ≤ (h.atD b T : ℝ) / S := by
  induction h with
  | ray a m v => exact line_ok hn hm hg ok ht
  | fork i a d ha hd =>
    obtain ⟨le,ri⟩ := Bool.and_eq_true_iff.mp ok
    rw [Hull.atD]
    cases Nat.ble T i
    · exact hd ri
    · exact ha le

theorem curve_ok {C n zn b k : ℕ} {z : ℝ} {A B : List ℕ}
    (hz : 1 ≤ z) (hu : z * S ≤ zn) (a : Tb A) (d : Tb B)
    (hc : 0 < C) (ha : C < A.length) (hd : C < B.length)
    {early : ℕ → ℕ} {h : Hull}
    (ok : h.valid b (grid Nat.mul zn C A B) = true)
    (init : ∀ i, 1 ≤ i → i ≤ k → cdf b (grid Nat.mul zn C A B) i ≤ early i) :
    Bounds b C n z A B (row (curve b k early h) n) := by
  have hm := cost_mono hz a.1 d.1 ha hd
  have hg := grid_ok Nat.mul (zero_le_one.trans hz) hu hc ha hd
  refine of_bound a d ?_
  intro T ht _
  unfold curve
  cases e : Nat.ble T k
  · exact h.sound (by omega) hm hg ht ok
  · exact (cdf_ok (by omega) hm hg ht).trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (init _ ht (Nat.le_of_ble_eq_true e))) S_pos.le)

/-- A monotone majorant of the scalar formula also dominates the
running maximum used by the join. -/
theorem fill_le {f g : ℕ → ℕ} (n i x : ℕ)
    (hx : x ≤ g i) (hm : ∀ j, i ≤ j → j < i+n → g j ≤ g (j+1))
    (hf : ∀ j, i < j → j ≤ i+n → f j ≤ g j) :
    ∀ j ≤ n, (fill f n i x).getD j 0 ≤ g (i+j) := by
  induction n generalizing i x with
  | zero =>
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact hx
  | succ n ih =>
    rintro (_|j) hj
    · exact hx
    · let y := cond (Nat.ble x (f (i+1))) (f (i+1)) x
      have hy : y ≤ g (i+1) := by
        unfold y
        cases Nat.ble x (f (i+1))
        · exact hx.trans (hm i le_rfl (by omega))
        · exact hf (i+1) (by omega) (by omega)
      change (x :: fill f n (i+1) y).getD (j+1) 0 ≤ _
      rw [List.getD_cons_succ, show i+(j+1) = i+1+j by omega]
      exact ih _ _ hy (fun k a b => hm k (by omega) (by omega))
        (fun k a b => hf k (by omega) (by omega)) j (by omega)

def Major (n : ℕ) (A : List ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i, 0 < i → i ≤ n → A.getD i 0 ≤ f i

theorem major_row {n : ℕ} {f : ℕ → ℕ} (h : S ≤ f 1)
    (hm : ∀ j, 1 ≤ j → j < n → f j ≤ f (j+1)) : Major n (row f n) f := by
  let g := fun j => if j = 0 then S else f j
  intro i hi hu
  have e := fill_le (f := f) (g := g) n 0 S le_rfl (by
    rintro (_|j) _ hj
    · exact h
    · exact hm (j+1) (by omega) (by omega)) (by
    intro j hj _
    simp [g,hj.ne']) i hu
  simpa only [row, g, Nat.zero_add, if_neg hi.ne'] using e

theorem point_ok {zn C : ℕ} {z : ℝ} {A B : List ℕ} {f g : ℕ → ℕ}
    (hz : 1 ≤ z) (hu : z * S ≤ zn) (ha : Major C A f) (hb : Major C B g)
    (hc : 2*C < 2^15) (s : ℕ) (hs : 2 ≤ s) (h : s ≤ 2*C) :
    cost z A B s * S ≤ point zn f g s := by
  have up_mono {a b c d : ℕ} (h1 : a ≤ c) (h2 : b ≤ d) : up a b ≤ up c d :=
    Nat.succ_le_succ (Nat.div_le_div_right (Nat.mul_le_mul h1 h2))
  refine (cost_ge (z := z) (zero_le_one.trans hz)
    (pwU_ge (zero_le_one.trans hz) hu 15 _ (h.trans_lt hc))).trans ?_
  exact_mod_cast up_mono (up_mono le_rfl (ha _ (by omega) (by omega))) (hb _ (by omega) (by omega))

theorem sample_ok {E zn : ℕ} {f g G} (step : ℕ → ℕ)
    (p : ∀ s, 2 ≤ s → s ≤ E → G s * (S : ℝ) ≤ point zn f g s)
    (n s t : ℕ) (hs : 2 ≤ s) (ht : t < s) :
    Okp Nat.add E G t (sample zn E f g step n s) := by
  induction n generalizing s t with
  | zero => exact True.intro
  | succ n ih =>
    change Okp _ _ _ _ (cond (Nat.ble s E)
      (.cons s (point zn f g s) (sample zn E f g step n (s+1+step s))) .nil)
    cases e : Nat.ble s E
    · exact True.intro
    · have h := Nat.le_of_ble_eq_true e
      exact ⟨⟨s,h,(Kadd s).symm,p s hs h⟩,ht,ih _ _ (by omega) (by omega)⟩

open ShrincsGolfCandidate.Match

theorem sparse_ok {zn C : ℕ} {z : ℝ} {A B : List ℕ} {f g : ℕ → ℕ}
    (hz : 1 ≤ z) (hu : z * S ≤ zn) (ha : Major C A f) (hb : Major C B g)
    (hc : 2*C < 2^15) (cp : 0 < C)
    (ma : Mon A) (mb : Mon B) (la : C < A.length) (lb : C < B.length)
    {P : ℕ → ℝ} (p1 : P 0 ≤ 1) (anti : ∀ i j, i ≤ j → P j ≤ P i)
    {u : ℕ → ℕ} (pu : ∀ s ≤ 2*C, P s ≤ u s / (W : ℝ))
    {step : ℕ → ℕ} {n price : ℕ}
    (check : sparseTest zn (2*C) f g step u n price = true) :
    cost z A B 0 + ∑ s ∈ Finset.range (2*C), P s *
      (cost z A B (s+1) - cost z A B s) ≤ price / S := by
  have p := point_ok hz hu ha hb hc
  have key := run_ok (key := Nat.add) (cost_mono hz ma mb la lb) anti (u := u)
    (fun s hs => by rw [Kadd]; exact pu s hs) (p _ (by omega) le_rfl)
    (fun s t h => by rw [Kadd,Kadd] at h; exact h.le) _ 0 0 W 0
    (sample_ok step p n 2 0 le_rfl (by decide)) (by rw [Kadd]) (Nat.zero_le _)
    (by rw [div_self W_pos.ne']; exact p1)
  have e := le_trans key (Nat.cast_le (α := ℝ) |>.mpr (Nat.le_of_ble_eq_true check))
  rw [Nat.cast_zero, zero_add, div_self W_pos.ne', one_mul, Dd, ← Finset.range_eq_Ico, Nat.cast_mul] at e
  rw [le_div_iff₀ S_pos]
  refine le_of_mul_le_mul_left ?_ W_pos
  linarith only [e]

theorem sparse_pay {za zn : ℕ} {J : Jn} {A B : List ℕ} {f g : ℕ → ℕ}
    (ok : J.ok za zn = true) {z : ℝ} (hz : 1 ≤ z) (lo : za ≤ z * S) (hu : z * S ≤ zn)
    (ha : Major J.C A f) (hb : Major J.C B g) (hc : 2*J.C < 2^15) (cp : 0 < J.C)
    (ma : Mon A) (mb : Mon B) (la : J.C < A.length) (lb : J.C < B.length)
    {step : ℕ → ℕ} {n : ℕ}
    (check : sparseTest zn (2*J.C) f g step (tilt J) n J.R0 = true) :
    RootPay J z A B := by
  let x := (J.B : ℝ) / Tt
  let y := 1 - (1 - x) * z
  have h : J.Good z x y := J.good ok hz lo hu rfl rfl
  have xp : 0 ≤ x := by unfold x; positivity
  let P := fun s : ℕ => sv (Fin (2 ^ J.b)) y ((s+1)/2) (s/2)
  have anti : ∀ i j, i ≤ j → P j ≤ P i :=
    fun i j h' => sv_anti h.y0.le h.y1 (by omega) (by omega)
  have p1 : P 0 ≤ 1 := le_of_eq (by simp [P,sv,cnt])
  refine ⟨h,⟨la,lb⟩,le_trans (mul_le_mul_of_nonneg_left ?_
    (div_nonneg (mul_nonneg xp (zero_le_one.trans hz)) h.y0.le)) h.mul⟩
  refine sparse_ok hz hu ha hb hc cp ma mb la lb p1 anti ?_ check
  intro s _
  exact uv_ok (by positivity) h.e0 h.e1 ((anti 0 s (Nat.zero_le s)).trans p1)
    (fun hs => (sv_le h.y0.le h.y1 _ _ hs (r := ((2 ^ J.b : ℕ) : ℝ))
      (by rw [Fintype.card_fin])).trans (le_of_eq rfl))

section
set_option maxRecDepth 150000
set_option maxHeartbeats 2000000

theorem major9 : Major 8735 out9H face9 := by
  refine major_row (by decide) ?_
  intro j hj hu
  by_cases a : j < 3001
  · exact segment_ok mono9a j hj a
  by_cases b : j < 6001
  · exact segment_ok mono9b j (by omega) b
  · exact segment_ok mono9c j (by omega) hu
theorem rootHT0 : sparseTest rate (2*8735) face9 face9 rootStep
    (tilt (params 0)) 1146 (params 0).R0 = true := by decide +kernel

theorem upper0 {z : ℝ} (hz : 1 ≤ z) (lo : (18446798701602677371 : ℕ) ≤ z * S)
    (hu : z * S ≤ rate) :
    Bounds 5 147 385 z first5 first5 out5H ∧
    Bounds 7 385 833 z out5H out5H out7H ∧
    Bounds 8 833 2222 z out7H out7H out8H ∧
    Bounds 9 2222 8735 z out8H out8H out9H ∧
    RootPay (params 0) z out9H out9H := by
  have t : Tb first5 := (row_ok _ _).1
  have l : 147 < first5.length := by rw [first5, (row_ok _ _).2.1]; decide
  have p : Bounds 5 147 385 z first5 first5 out5H := by
    refine curve_ok hz hu t t (by decide) l l hull5H_ok ?_
    intro i hi he
    by_cases a : i < 41
    · exact segment_ok start5Ha i hi a
    by_cases b : i < 81
    · exact segment_ok start5Hb i (by omega) b
    by_cases c : i < 121
    · exact segment_ok start5Hc i (by omega) c
    · exact segment_ok start5Hd i (by omega) (by omega)
  have q : Bounds 7 385 833 z out5H out5H out7H :=
    curve_ok hz hu p.1 p.1 (by decide) p.2.1 p.2.1 hull7H_ok
      (fun i a b => segment_ok start7H_ok i a (by omega))
  have r : Bounds 8 833 2222 z out7H out7H out8H :=
    curve_ok hz hu q.1 q.1 (by decide) q.2.1 q.2.1 hull8H_ok
      (fun i a b => segment_ok start8H_ok i a (by omega))
  have u : Bounds 9 2222 8735 z out8H out8H out9H :=
    curve_ok hz hu r.1 r.1 (by decide) r.2.1 r.2.1 hull9H_ok
      (fun i a b => segment_ok start9H_ok i a (by omega))
  exact ⟨p,q,r,u,sparse_pay (params_ok 0 (by decide)).1 hz lo hu major9 major9
    (by decide) (by decide) u.1.1 u.1.1 u.2.1 u.2.1 rootHT0⟩
end

section
set_option maxRecDepth 150000
set_option maxHeartbeats 2000000

theorem majorT : Major 9148 out9T faceT := by
  refine major_row (by decide) ?_
  intro j hj hu
  by_cases a : j < 3101
  · exact segment_ok monoTa j hj a
  by_cases b : j < 6201
  · exact segment_ok monoTb j (by omega) b
  · exact segment_ok monoTc j (by omega) hu

theorem rootHT2 : sparseTest rate (2*9148) faceT faceT stepT
    (tilt (params 2)) 454 (params 2).R0 = true := by decide +kernel

def half2 := double 9 9148 (double 8 2275 (double 7 844 (double 6 389
  (double 5 204 (double 3 118 (double 4 59 (double 0 62 (.tip 8))))))))

theorem shape2 : tr 2 = .join 6 (mT 2) half2 half2 := by rfl

theorem half2_bd {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    [Nonempty V] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)} {z : ℝ}
    (hz : 1 ≤ z) (lo : (18446798701602677371 : ℕ) ≤ z * S) (hu : z * S ≤ rate)
    (bal : BalAt π res half2) :
    Tb out9T ∧ Bd π res z half2 out9T ∧ RootPay (params 2) z out9T out9T := by
  have b8 := bal.2.1
  have b7 := b8.2.1
  have b6 := b7.2.1
  have b5 := b6.2.1
  have b3 := b5.2.1
  have b4 := b3.2.1
  have b0 := b4.2.1
  have tip : Bd π res z (.tip 8) t0 := by
    intro j hj
    rw [ShrincsGolfCandidate.Match.Mo_tip, t0_get j (le_trans hj (by decide)), div_self S_pos.ne']
  have len : 8 < t0.length := by rw [t0,List.length_replicate]; decide
  have a : Bounds 0 8 62 z t0 t0 pairT :=
    zeroRow_ok hz hu t0_tb t0_tb (by decide) len len
  have d : Bounds 4 62 59 z pairT pairT fourT :=
    tail_ok hz hu a.1 a.1 (by decide) a.2.1 a.2.1
  have e : Bounds 3 59 118 z fourT fourT out3T := by
    refine curve_ok hz hu d.1 d.1 (by decide) d.2.1 d.2.1 hull3T_ok ?_
    intro i hi he
    by_cases small : i < 41
    · exact segment_ok start3Ta i hi small
    · exact segment_ok start3Tb i (by omega) (by omega)
  have f : Bounds 5 118 204 z out3T out3T out5T := by
    refine curve_ok hz hu e.1 e.1 (by decide) e.2.1 e.2.1 hull5T_ok ?_
    intro i hi he
    by_cases small : i < 41
    · exact segment_ok start5Ta i hi small
    by_cases med : i < 81
    · exact segment_ok start5Tb i (by omega) med
    by_cases big : i < 121
    · exact segment_ok start5Tc i (by omega) big
    · exact segment_ok start5Td i (by omega) (by omega)
  have p : Bounds 6 204 389 z out5T out5T out6T :=
    curve_ok hz hu f.1 f.1 (by decide) f.2.1 f.2.1 hull6T_ok
      (fun i a b => segment_ok start6T_ok i a (by omega))
  have q : Bounds 7 389 844 z out6T out6T out7T :=
    curve_ok hz hu p.1 p.1 (by decide) p.2.1 p.2.1 hull7T_ok
      (fun i a b => segment_ok start7T_ok i a (by omega))
  have r : Bounds 8 844 2275 z out7T out7T out8T :=
    curve_ok hz hu q.1 q.1 (by decide) q.2.1 q.2.1 hull8T_ok
      (fun i a b => segment_ok start8T_ok i a (by omega))
  have u : Bounds 9 2275 9148 z out8T out8T out9T :=
    curve_ok hz hu r.1 r.1 (by decide) r.2.1 r.2.1 hull9T_ok
      (fun i a b => segment_ok start9T_ok i a (by omega))
  have pa := a.join hz t0_tb t0_tb len len rfl rfl b0 tip tip
  have pd := d.join hz a.1 a.1 a.2.1 a.2.1 rfl rfl b4 pa pa
  have pe := e.join hz d.1 d.1 d.2.1 d.2.1 rfl rfl b3 pd pd
  have pf := f.join hz e.1 e.1 e.2.1 e.2.1 rfl rfl b5 pe pe
  have pp := p.join hz f.1 f.1 f.2.1 f.2.1 rfl rfl b6 pf pf
  have pq := q.join hz p.1 p.1 p.2.1 p.2.1 rfl rfl b7 pp pp
  have pr := r.join hz q.1 q.1 q.2.1 q.2.1 rfl rfl b8 pq pq
  exact ⟨u.1,u.join hz r.1 r.1 r.2.1 r.2.1 rfl rfl bal pr pr,
    sparse_pay (params_ok 2 (by decide)).1 hz lo hu majorT majorT
      (by decide) (by decide) u.1.1 u.1.1 u.2.1 u.2.1 rootHT2⟩
end

end
end Next60.Cost.Fraction

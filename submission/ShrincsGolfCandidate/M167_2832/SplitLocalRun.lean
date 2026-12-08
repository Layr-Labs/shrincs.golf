import ShrincsGolfCandidate.M167_2832.SplitLocal
import ShrincsGolfCandidate.M167_2832.SplitLocalProg

/-!
# Heavy-path split: the bucket law as a program (`SplitLocalRun.lean`)

The program `KtabF is0` (`SplitLocalProg.lean`) lists `Ksplit is0 z m j` for `z ≤ 20`, `m ≤ min z 6`, `j ≤ z` (`ktabF_eq`).
-/

namespace ShrincsGolfCandidate.M167_2832.SplitLocal

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000

/-! ### The program computes the specification -/

open Finset FracCell

theorem beqF {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false :=
  Bool.eq_false_iff.mpr fun h' => h (Nat.eq_of_beq_eq_true h')

theorem get_mp {α β : Type} (f : α → β) {d : α} {d' : β} (h : f d = d') (l : List α) (i : ℕ) :
    get d' (mp f l) i = f (get d l i) := by
  induction l generalizing i with
  | nil => exact h.symm
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem get_lt {α β : Type} (f : α → β) (d : α) (d' : β) (l : List α) {i : ℕ} (hi : i < l.length) :
    get d' (mp f l) i = f (get d l i) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (by simpa using hi)

theorem get_eq {α : Type} (d : α) (l : List α) (i : ℕ) : get d l i = l.getD i d := by
  induction l generalizing i with
  | nil => simp [get]
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact (ih i).trans (by simp)

theorem get_tab {α : Type} (d : α) {n i : ℕ} (f : ℕ → α) (hi : i < n) : get d (tab n f) i = f i := by
  rw [tab, get_lt f 0 d _ (by simpa using hi), get_eq]
  simp [hi]

theorem ac_eq {α : Type} (f : α → ℕ) (l : List α) (s : ℕ) : ac f l s = s + (l.map f).sum := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    refine (fN_eq _ _).trans ((ih _).trans ?_)
    rw [List.map_cons, List.sum_cons, Nat.add_eq, add_assoc]

theorem sumR {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem gv_eq (N T : ℕ) : gv N T = tX N T := by
  cases T with
  | zero => exact (Nat.zero_mul _).symm
  | succ T =>
    show (T + 1) * 2 ^ (320 * (220 - bkt N (T + 1))) = (T + 1) * (2 ^ 320) ^ (220 - bkt N (T + 1))
    rw [pow_mul]

theorem fo_sum {α γ M : Type*} [AddCommMonoid M] (Φ : γ → M) {f : α → γ → γ} {q : α → M} {l : List α}
    (h : ∀ a ∈ l, ∀ r, Φ (f a r) = q a + Φ r) (r : γ) :
    Φ (List.foldr f r l) = (l.map q).sum + Φ r := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons, h a (by simp), ih fun b hb => h b (List.mem_cons_of_mem _ hb), List.map_cons, List.sum_cons,
      add_assoc]

theorem fo_eq {α β : Type} (f : α → β → β) (r : β) (l : List α) : fo f r l = List.foldr f r l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (f a) ih

/-- Signed sum over a list of points. -/
def Phi (v o : ℕ) (l : List (List ℕ)) : ℤ :=
  (l.map fun e => ((e.getD 0 0 : ℤ) - (e.getD 1 0 : ℤ)) * ((e.getD 2 0 ^ v * e.getD 3 0 ^ o : ℕ) : ℤ)).sum

/-- Sum over a list of points of one sign. -/
def Psi (v o : ℕ) (l : List (List ℕ)) : ℕ := (l.map fun e => e.getD 0 0 * (e.getD 1 0 ^ v * e.getD 2 0 ^ o)).sum

theorem spl_eq (v o : ℕ) (l : List (List ℕ)) :
    (Psi v o (spl 0 1 l) : ℤ) - (Psi v o (spl 1 0 l) : ℤ) = Phi v o l := by
  simp only [spl, fo_eq, get_eq]
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.foldr_cons, List.foldr_cons, Phi, List.map_cons, List.sum_cons, ← Phi, ← ih]
    generalize List.foldr _ [] l = r1
    generalize List.foldr _ [] l = r2
    rcases lt_trichotomy (e.getD 0 0) (e.getD 1 0) with h | h | h
    · rw [Nat.ble_eq_true_of_le h.le, Bool.eq_false_iff.mpr fun h' => absurd (Nat.le_of_ble_eq_true h') (by omega)]
      simp only [cond_true, cond_false, Psi, List.map_cons, List.sum_cons, List.getD_cons_zero, List.getD_cons_succ,
        Nat.sub_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_sub h.le]
      ring
    · rw [h, Nat.ble_eq_true_of_le le_rfl]; simp
    · rw [Nat.ble_eq_true_of_le h.le, Bool.eq_false_iff.mpr fun h' => absurd (Nat.le_of_ble_eq_true h') (by omega)]
      simp only [cond_true, cond_false, Psi, List.map_cons, List.sum_cons, List.getD_cons_zero, List.getD_cons_succ,
        Nat.sub_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_sub h.le]
      ring

theorem nz_eq (v : ℕ) {o : ℕ} (ho : o ≠ 0) (l : List (List ℕ)) : Psi v o (nz l) = Psi v o l := by
  simp only [nz, fo_eq, get_eq]
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.foldr_cons]
    by_cases h : e.getD 2 0 = 0
    · rw [h, show Nat.beq 0 0 = true from rfl, cond_true, ih]
      rw [Psi, Psi, List.map_cons, List.sum_cons, h, zero_pow ho, mul_zero, mul_zero, zero_add]
    · rw [beqF h, cond_false]
      simp only [Psi, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]

theorem t28_eq {v o : ℕ} (h : v + o ≤ 6) (l : List (List ℕ)) : get 0 (get [] (t28 l) v) o = Psi v o l := by
  rw [t28, f2_eq, get_tab _ _ (by omega), get_tab _ _ (by rw [Nat.sub_eq]; omega), ac_eq, zero_add]
  simp only [get_eq]
  by_cases ho : o = 0
  · subst ho; rfl
  · rw [beqF ho, cond_false, ← nz_eq v ho]; rfl

/-! #### The grid sum, split by flags -/

/-- Sum over the coordinates with flag `s`. -/
noncomputable def LS (s : Bool) (n : ℕ) (f : ℕ → ℤ) : ℤ := ((rg s n).map f).sum

theorem LS_split (n : ℕ) (f : ℕ → ℤ) : ∑ a ∈ range (n + 1), f a = LS true n f + LS false n f := by
  rw [sum_range_succ, ← sumR]; simp [LS, rg]

theorem LS_add (s : Bool) (n : ℕ) (f g : ℕ → ℤ) : LS s n (fun a => f a + g a) = LS s n f + LS s n g :=
  List.sum_map_add

theorem LS_congr {s : Bool} {n : ℕ} {f g : ℕ → ℤ} (h : ∀ a, a ≤ n → decide (a < n) = s → f a = g a) :
    LS s n f = LS s n g := by
  refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
  cases s
  · simp only [rg, cond_false, List.mem_singleton] at ha
    exact h a ha.le (by simp [ha])
  · simp only [rg, cond_true, List.mem_range] at ha
    exact h a ha.le (by simp [ha])

theorem LS_mul (s : Bool) (n : ℕ) (f : ℕ → ℤ) (x : ℤ) : LS s n (fun a => f a * x) = LS s n f * x :=
  List.sum_map_mul_right ..

theorem mem_rg {s : Bool} {n a : ℕ} (h : a ∈ rg s n) : a ≤ n := by
  cases s
  · simp only [rg, cond_false, List.mem_singleton] at h; exact h.le
  · simp only [rg, cond_true, List.mem_range] at h; exact h.le

section Grid
variable (T : ℕ → ℕ → ℕ → ℕ → ℕ) (n0 n1 n2 n3 : ℕ)

/-- Sum over the grid points with flags `s`. -/
noncomputable def SS (g : Tab) (v o : ℕ) (s : Bool × Bool × Bool × Bool) : ℤ :=
  LS s.1 n0 fun a => LS s.2.1 n1 fun b => LS s.2.2.1 n2 fun c => LS s.2.2.2 n3 fun d =>
    nu g a b c d * ((T a b c d ^ v * pbn T n0 n1 n2 n3 a b c d ^ o : ℕ) : ℤ)

theorem piece (g : Tab) (v o u : ℕ) (s0 s1 s2 s3 : Bool) :
    (LS s0 n0 fun a => LS s1 n1 fun b => LS s2 n2 fun c => LS s3 n3 fun d => tm T n0 n1 n2 n3 g v o u a b c d) =
      SS T n0 n1 n2 n3 g v o (s0, s1, s2, s3) * mI (bs s0 s1 s2 s3) u := by
  simp only [SS, ← LS_mul]
  refine LS_congr fun a _ ha => LS_congr fun b _ hb => LS_congr fun c _ hc => LS_congr fun d _ hd => ?_
  rw [tm, ha, hb, hc, hd]

theorem cl_eq (g : Tab) (v o u : ℕ) : cl T n0 n1 n2 n3 g v o u =
    (FL.map fun s => SS T n0 n1 n2 n3 g v o s * mI (bs s.1 s.2.1 s.2.2.1 s.2.2.2) u).sum := by
  simp only [cl, LS_split, LS_add, piece, FL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

end Grid

/-! #### Points -/

section Run
variable {T : ℕ → ℕ → ℕ → ℕ → ℕ} {n0 n1 n2 n3 : ℕ} {TT : A4}
  (hT : ∀ a b c d, g4 TT a b c d = if a ≤ n0 ∧ b ≤ n1 ∧ c ≤ n2 ∧ d ≤ n3 then T a b c d else 0)
include hT

theorem g4_G (N a b c d : ℕ) : (g4 (mp (mp (mp (mp (gv N)))) TT) a b c d : ℤ) =
    onG T n0 n1 n2 n3 (fun t => (tX N t : ℤ)) a b c d := by
  have h : g4 (mp (mp (mp (mp (gv N)))) TT) a b c d = gv N (g4 TT a b c d) := by
    unfold g4
    rw [get_mp (mp (mp (mp (gv N)))) (d := []) (d' := []) rfl, get_mp (mp (mp (gv N))) (d := []) (d' := []) rfl,
      get_mp (mp (gv N)) (d := []) (d' := []) rfl, get_mp (gv N) (d := 0) (d' := 0) rfl]
  rw [h, hT, gv_eq, onG]
  split_ifs
  · rfl
  · simp [tX]

theorem pdv_eq {a b c d : ℕ} (ha : a ≤ n0) (hb : b ≤ n1) (hc : c ≤ n2) :
    pdv TT n0 n1 n2 n3 a b c d = pbn T n0 n1 n2 n3 a b c d := by
  have e : ∀ (x y k : ℕ), cond (Nat.beq x y) k 0 = if x = y then k else 0 := by
    intro x y k
    by_cases h : x = y
    · subst h; simp
    · rw [beqF h, if_neg h]; rfl
  simp only [pdv, e, hT, ha, hb, hc, le_refl, and_self, if_true]
  rfl

theorem pt_eq (N v o : ℕ) {a b c d : ℕ} (ha : a ≤ n0) (hb : b ≤ n1) (hc : c ≤ n2) (hd : d ≤ n3) (r : List (List ℕ)) :
    Phi v o (pt TT (mp (mp (mp (mp (gv N)))) TT) n0 n1 n2 n3 a b c d r) =
      nu (onG T n0 n1 n2 n3 fun t => (tX N t : ℤ)) a b c d *
        ((T a b c d ^ v * pbn T n0 n1 n2 n3 a b c d ^ o : ℕ) : ℤ) + Phi v o r := by
  have hP : ((Nat.add (c3 (mp (mp (mp (mp (gv N)))) TT) b b.succ c c.succ d d.succ a)
      (c3 (mp (mp (mp (mp (gv N)))) TT) b b.succ c c.succ d.succ d a.succ) : ℕ) : ℤ) =
      cP (onG T n0 n1 n2 n3 fun t => (tX N t : ℤ)) a b c d := by
    simp only [c3, c2, cP, Nat.add_eq, Nat.cast_add, g4_G hT, Nat.succ_eq_add_one]
  have hN : ((Nat.add (c3 (mp (mp (mp (mp (gv N)))) TT) b b.succ c c.succ d.succ d a)
      (c3 (mp (mp (mp (mp (gv N)))) TT) b b.succ c c.succ d d.succ a.succ) : ℕ) : ℤ) =
      cN (onG T n0 n1 n2 n3 fun t => (tX N t : ℤ)) a b c d := by
    simp only [c3, c2, cN, Nat.add_eq, Nat.cast_add, g4_G hT, Nat.succ_eq_add_one]
  have hl : ∀ {β : Type} (n : ℕ) (k : ℕ → β), lt n k = k n := fun _ _ => rfl
  simp only [pt, hl, fN_eq]
  rw [nu, ← hP, ← hN, pdv_eq hT ha hb hc, hT, if_pos ⟨ha, hb, hc, hd⟩]
  generalize Nat.add _ _ = p
  generalize Nat.add _ _ = n
  by_cases h : p = n
  · subst h; simp
  · rw [beqF h, cond_false, Phi, List.map_cons, List.sum_cons]; rfl

theorem pts_eq (N v o : ℕ) (s : Bool × Bool × Bool × Bool) :
    Phi v o (pts TT (mp (mp (mp (mp (gv N)))) TT) n0 n1 n2 n3 s) =
      SS T n0 n1 n2 n3 (onG T n0 n1 n2 n3 fun t => (tX N t : ℤ)) v o s := by
  simp only [pts, fo_eq]
  refine (fo_sum (Phi v o) (fun a ha r => fo_sum (Phi v o) (fun b hb r => fo_sum (Phi v o) (fun c hc r =>
    fo_sum (Phi v o) (fun d hd r => pt_eq hT N v o (mem_rg ha) (mem_rg hb) (mem_rg hc) (mem_rg hd) r) r) r) r) []).trans ?_
  exact add_zero _

end Run

/-! #### Cells and entries -/

theorem M15_eq : ∀ u < 21, ∀ i < 16, ((get 0 (get [] M15 u) i : ℕ) : ℤ) =
    mI (bs (FL.getD i default).1 (FL.getD i default).2.1 (FL.getD i default).2.2.1 (FL.getD i default).2.2.2) u := by
  decide +kernel

theorem pas_eq : ∀ n < 21, ∀ k < 21, get 0 (get [] pas n) k = n.choose k := by decide +kernel

theorem cells_eq (h : Bool × Bool × Bool × Bool → List (List ℕ)) {u v o : ℕ} (hu : u < 21) (ho : v + o ≤ 6) :
    get 0 (get [] (get [] (cells (mp t28 (mp h FL))) u) v) o =
      ∑ i ∈ range 16, get 0 (get [] M15 u) i * Psi v o (h (FL.getD i default)) := by
  rw [cells, get_tab _ _ hu, get_tab _ _ (by omega), get_tab _ _ (by rw [Nat.sub_eq]; omega), ac_eq, zero_add, sumR]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have hl : FL.length = 16 := rfl
  have hm : (mp h FL).length = 16 := rfl
  rw [get_lt t28 [] [] (mp h FL) (by omega), get_lt h default [] FL (by omega), t28_eq ho, get_eq default]
  rfl

theorem ke_eq (C : List (List (List ℕ))) (F : ℕ → ℕ → ℕ → ℕ)
    (hC : ∀ u v o, u < 21 → v + o ≤ 6 → get 0 (get [] (get [] C u) v) o = F v o u) {z m j : ℕ} (hz : z ≤ 20)
    (hmz : m ≤ z) (hm : m ≤ 6) (hj : j ≤ z) :
    ke C z m j = ∑ v ∈ range (j + 1), m.choose v * (z - m).choose (j - v) * F v (m - v) (z - m - (j - v)) := by
  have hc : (cond (Nat.ble j m) j m) = min j m := by
    by_cases h : j ≤ m
    · rw [Nat.ble_eq_true_of_le h, cond_true, min_eq_left h]
    · rw [Bool.eq_false_iff.mpr fun h' => h (Nat.le_of_ble_eq_true h'), cond_false, min_eq_right (by omega)]
  rw [ke, ac_eq, zero_add, sumR, hc]
  refine Eq.trans (sum_congr rfl fun v hv => ?_) (sum_subset (range_mono (by omega)) fun v hv hv' => ?_)
  · rw [mem_range] at hv
    simp only [Nat.sub_eq, Nat.mul_eq]
    rw [pas_eq m (by omega) v (by omega), pas_eq (z - m) (by omega) (j - v) (by omega), hC _ _ _ (by omega) (by omega)]
  · rw [mem_range] at hv hv'
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul, zero_mul]

theorem run_eq {R : Type*} [Fintype R] (word : R → Fin 4 → ℕ) {n0 n1 n2 n3 : ℕ} {TT : A4}
    (hT : ∀ a b c d, g4 TT a b c d = if a ≤ n0 ∧ b ≤ n1 ∧ c ≤ n2 ∧ d ≤ n3 then Tn word a b c d else 0) (lg : ℕ)
    {z m j : ℕ} (hz : z ≤ 20) (hmz : m ≤ z) (hm : m ≤ 6) (hj : j ≤ z) :
    get 0 (get [] (get [] (run TT n0 n1 n2 n3 lg) z) m) j = Kof word n0 n1 n2 n3 lg z m j := by
  have hc : (cond (Nat.ble z 6) z 6) = min z 6 := by
    by_cases h : z ≤ 6
    · rw [Nat.ble_eq_true_of_le h, cond_true, min_eq_left h]
    · rw [Bool.eq_false_iff.mpr fun h' => h (Nat.le_of_ble_eq_true h'), cond_false, min_eq_right (by omega)]
  have hmp : ∀ (f : List (List ℕ) → List (List ℕ)) (g : Bool × Bool × Bool × Bool → List (List ℕ)),
    mp f (mp g FL) = mp (fun s => f (g s)) FL := fun f g => rfl
  simp only [run, f4_eq, f3_eq]
  rw [hmp (spl 0 1), hmp (spl 1 0), ktab, get_tab _ _ (by omega), get_tab _ _ (by rw [hc]; omega), get_tab _ _ (by omega)]
  rw [ke_eq _ _ (fun u v o hu ho => cells_eq _ hu ho) hz hmz hm hj,
    ke_eq _ _ (fun u v o hu ho => cells_eq _ hu ho) hz hmz hm hj, Kof]
  refine congrArg (· * 2 ^ (77 - lg * (m + 1))) ?_
  rw [Nat.sub_eq, ← Int.toNat_sub]
  congr 1
  rw [Ev]
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun v hv => ?_
  rw [mem_range] at hv
  by_cases hvm : v ≤ m
  · rw [← mul_sub, ← sum_sub_distrib, cl_eq, show FL = (List.range 16).map fun i => FL.getD i default from rfl,
      List.map_map, sumR]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [← mul_sub, ← show FL = (List.range 16).map fun i => FL.getD i default from rfl, spl_eq, pts_eq hT,
      M15_eq _ (by omega) i hi, mul_comm]
    rfl
  · rw [Nat.choose_eq_zero_of_lt (show m < v by omega)]; simp

/-! ### The literal tables of cumulative weights -/

open BgsCode

/-- Weight of the words in `l` with digits below `(b, c, d)`. -/
noncomputable def row (b c d : ℕ) (l : List (List ℕ)) : ℕ :=
  fo (fun e r => cond (Nat.blt (get 0 e 0) b) (cond (Nat.blt (get 0 e 1) c) (cond (Nat.blt (get 0 e 2) d)
    (Nat.add (get 0 e 3) r) r) r) r) 0 l

/-- One step of the table in the first digit. -/
noncomputable def stp (Q : List (List (List ℕ))) (TT : A4) (n1 n2 n3 i : ℕ) : Bool :=
  (List.range (n1 + 1)).all fun b => (List.range (n2 + 1)).all fun c => (List.range (n3 + 1)).all fun d =>
    Nat.beq (g4 TT (Nat.succ i) b c d) (Nat.add (g4 TT i b c d) (row b c d (get [] Q i)))

/-- The table vanishes at first coordinate 0 and has the right size. -/
def shp (TT : A4) (n0 n1 n2 n3 : ℕ) : Bool :=
  TT.length == n0 + 1 && TT.all (fun x => x.length == n1 + 1 && x.all fun y => y.length == n2 + 1 &&
    y.all fun w => w.length == n3 + 1) && (TT.headD []).all fun x => x.all fun y => y.all (· == 0)

theorem stp0 : ∀ i < 7, stp Q0 TT0 9 10 10 i = true := by decide +kernel
theorem stpM : ∀ i < 7, stp QM TTM 8 8 5 i = true := by decide +kernel
theorem shp0 : shp TT0 7 9 10 10 = true := by decide +kernel
theorem shpM : shp TTM 7 8 8 5 = true := by decide +kernel

/-- Words with weights, rebuilt from `Q`. -/
def unQ (Q : List (List (List ℕ))) (n0 : ℕ) : List (List ℕ × ℕ) :=
  (List.range n0).flatMap fun i => (Q.getD i []).map fun e => ([i, e.getD 0 0, e.getD 1 0, e.getD 2 0], e.getD 3 0)

theorem unQ0 : (enumCW4L (cap0 0) (cap0 1) (cap0 2) (cap0 3) BGS_E0).zip BGS_W0_LEX = unQ Q0 7 := by decide +kernel
theorem unQM : (enumCW4L (capM 0) (capM 1) (capM 2) (capM 3) BGS_EM).zip BGS_WM_LEX = unQ QM 7 := by decide +kernel

/-- The word lies below the grid point. -/
abbrev lw (a b c d : ℕ) (e : List ℕ) : Prop := e.getD 0 0 < a ∧ e.getD 1 0 < b ∧ e.getD 2 0 < c ∧ e.getD 3 0 < d

theorem row_eq (a b c d i : ℕ) (l : List (List ℕ)) :
    ((l.map fun e => ([i, e.getD 0 0, e.getD 1 0, e.getD 2 0], e.getD 3 0)).map fun p : List ℕ × ℕ =>
      if lw a b c d p.1 then p.2 else 0).sum = if i < a then row b c d l else 0 := by
  have hb : ∀ {x y : ℕ}, Nat.blt x y = decide (x < y) := fun {x y} => by
    by_cases h : x < y
    · rw [decide_eq_true h]; exact Nat.ble_eq_true_of_le h
    · rw [decide_eq_false h]; exact Bool.eq_false_iff.mpr fun h' => h (Nat.le_of_ble_eq_true h')
  simp only [row, fo_eq, get_eq, hb]
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.foldr_cons]
    simp only [lw, List.getD_cons_zero, List.getD_cons_succ, Nat.add_eq, Bool.cond_decide]
    split_ifs <;> omega

theorem unQ_sum (Q : List (List (List ℕ))) {n0 a : ℕ} (b c d : ℕ) (ha : a ≤ n0) :
    ((unQ Q n0).map fun p => if lw a b c d p.1 then p.2 else 0).sum = ∑ i ∈ range a, row b c d (get [] Q i) := by
  have h : ∀ n, ((unQ Q n).map fun p => if lw a b c d p.1 then p.2 else 0).sum =
      ∑ i ∈ range n, if i < a then row b c d (get [] Q i) else 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [unQ, List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ← unQ, ih, sum_range_succ,
        List.flatMap_singleton, row_eq, get_eq]
  rw [h, ← sum_subset (range_mono ha) fun i _ hi => if_neg (by simpa using hi)]
  exact sum_congr rfl fun i hi => if_pos (mem_range.mp hi)

theorem lit_eq {Q : List (List (List ℕ))} {TT : A4} {n0 n1 n2 n3 : ℕ} (T : ℕ → ℕ → ℕ → ℕ → ℕ)
    (h1 : ∀ i < n0, stp Q TT n1 n2 n3 i = true) (h2 : shp TT n0 n1 n2 n3 = true)
    (h3 : ∀ a b c d, T a b c d = ((unQ Q n0).map fun p => if lw a b c d p.1 then p.2 else 0).sum) (a b c d : ℕ) :
    g4 TT a b c d = if a ≤ n0 ∧ b ≤ n1 ∧ c ≤ n2 ∧ d ≤ n3 then T a b c d else 0 := by
  simp only [shp, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h2
  obtain ⟨⟨s0, s1⟩, s2⟩ := h2
  split_ifs with h
  · obtain ⟨ha, hb, hc, hd⟩ := h
    rw [h3, unQ_sum Q b c d ha]
    clear h3
    induction a with
    | zero =>
      rw [sum_range_zero, g4]
      cases TT with
      | nil => rfl
      | cons x TT =>
        show get 0 (get [] (get [] x b) c) d = 0
        simp only [List.headD_cons] at s2
        simp only [get_eq, List.getD_eq_getElem?_getD]
        rcases e1 : x[b]? with _ | y
        · simp
        · rcases e2 : y[c]? with _ | w
          · simp [e2]
          · rcases e3 : w[d]? with _ | v
            · simp [e2, e3]
            · simpa [e2, e3] using s2 y (List.mem_of_getElem? e1) w (List.mem_of_getElem? e2) v
                (List.mem_of_getElem? e3)
    | succ a ih =>
      have h := h1 a (by omega)
      simp only [stp, List.all_eq_true, List.mem_range] at h
      have h := Nat.eq_of_beq_eq_true (h b (by omega) c (by omega) d (by omega))
      rw [sum_range_succ, ← ih (by omega)]
      exact h
  · simp only [g4, get_eq, List.getD_eq_getElem?_getD]
    rcases e0 : TT[a]? with _ | x
    · simp
    · have l0 := (List.getElem?_eq_some_iff.mp e0).1
      have m0 := s1 x (List.mem_of_getElem? e0)
      rcases e1 : x[b]? with _ | y
      · simp [e1]
      · have l1 := (List.getElem?_eq_some_iff.mp e1).1
        have m1 := m0.2 y (List.mem_of_getElem? e1)
        rcases e2 : y[c]? with _ | w
        · simp [e1, e2]
        · have l2 := (List.getElem?_eq_some_iff.mp e2).1
          have m2 := m1.2 w (List.mem_of_getElem? e2)
          rcases e3 : w[d]? with _ | v
          · simp [e1, e2, e3]
          · have l3 := (List.getElem?_eq_some_iff.mp e3).1
            exact absurd ⟨by omega, by omega, by omega, by omega⟩ h

theorem card_fib {R W : Type*} [Fintype R] [Fintype W] [DecidableEq W] (f : R → W) (P : W → Prop) [DecidablePred P]
    (F : W → ℕ) (hF : ∀ w, (univ.filter fun x => f x = w).card = F w) :
    (univ.filter fun x => P (f x)).card = ∑ w, if P w then F w else 0 := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun w _ => ?_
  rw [filter_filter]
  split_ifs with h
  · rw [← hF w]
    exact congrArg card (filter_congr fun x _ => ⟨fun h => h.2, fun h' => ⟨by rw [h']; exact h, h'⟩⟩)
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro x - ⟨h1, h2⟩
    exact h (h2 ▸ h1)

theorem map_zipW {α : Type*} (l : List α) (g : α → ℕ) {l' : List ℕ} (h : l.map g = l') (φ : α → ℕ → ℕ) :
    l.map (fun x => φ x (g x)) = (l.zip l').map fun p => φ p.1 p.2 := by
  subst h
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem Tn0 (a b c d : ℕ) : Tn w0 a b c d = ((unQ Q0 7).map fun p => if lw a b c d p.1 then p.2 else 0).sum := by
  classical
  rw [← unQ0, ← map_zipW _ _ bgsWeight_enum_shape0 fun e w => if lw a b c d e then w else 0, ← BgsWOrder.enumCW0_eq,
    ← OccLocal.sum_validCW0_eq_enum]
  exact card_fib OccDPBridge.rkWord0 (fun w => lw a b c d (cwDigits w)) bgsW0 fun w => by
    convert OccDPBridge.card_rkWord0_fiber w

theorem TnM (a b c d : ℕ) : Tn wM a b c d = ((unQ QM 7).map fun p => if lw a b c d p.1 then p.2 else 0).sum := by
  classical
  rw [← unQM, ← map_zipW _ _ bgsWeight_enum_shapeM fun e w => if lw a b c d e then w else 0, ← BgsWOrder.enumCWM_eq,
    ← OccLocal.sum_validCWM_eq_enum]
  exact card_fib OccDPBridge.rkWordM (fun w => lw a b c d (cwDigits w)) bgsWM fun w => by
    convert OccDPBridge.card_rkWordM_fiber w

/-- **The program lists the packed bucket law.** -/
theorem ktabF_eq (is0 : Bool) {z m j : ℕ} (hz : z ≤ 20) (hmz : m ≤ z) (hm : m ≤ 6) (hj : j ≤ z) :
    get 0 (get [] (get [] (KtabF is0) z) m) j = Ksplit is0 z m j := by
  cases is0
  · exact run_eq wM (lit_eq (Tn wM) stpM shpM TnM) 11 hz hmz hm hj
  · exact run_eq w0 (lit_eq (Tn w0) stp0 shp0 Tn0) 9 hz hmz hm hj

/-- The same with `List.getD`. -/
theorem ktabF_getD (is0 : Bool) {z m j : ℕ} (hz : z ≤ 20) (hmz : m ≤ z) (hm : m ≤ 6) (hj : j ≤ z) :
    (((KtabF is0).getD z []).getD m []).getD j 0 = Ksplit is0 z m j := by
  rw [← ktabF_eq is0 hz hmz hm hj]; simp only [get_eq]

end ShrincsGolfCandidate.M167_2832.SplitLocal

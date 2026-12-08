import ShrincsGolfCandidate.S2795.PathStart
import ShrincsGolfCandidate.S2795.PathMidC
import ShrincsGolfCandidate.S2795.PairLastNum
set_option debug.skipKernelTC true
/-! # From the last round to the start sums, with checkpoints (`PathMid.lean`)

`At2 j V`: the literal `V` is the program's table after `j` middle rounds. `At1 V`: the same after round 1, with its meaning. `fin_ok`: the start sums bound the model. -/
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
namespace P512E
set_option linter.unusedSectionVars false
open Finset
open ShrincsGolfCandidate.M167_2832.SplitFast (force force_eq force1 force1_eq force2 force2_eq nth mp mp_eq nth_map cond_ble)
open ShrincsGolfCandidate.M167_2832.SplitRun (force3)
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_congr)
open P512 (binL init)
open P512S (rl rl_congr force3_eq at3 slot slot_pack itU Rep Shape MassK Row8 LawOK kd iterK iterK_eq rdP Bd rounds_ok mN mass_itU kchk_ok tchk_ok Tchk Mchk init_rep scQ scQ_ok law_ok)

/-! ### The last round -/
/-- Score of the last round by owner load. -/
noncomputable def ls (a : ℕ) : ℕ := nth 0 [0, 18, 6, 4, 3, 2, 2, 2] a
def TA : List ℕ := [0, 139479380434912032537903185 * 2 ^ 44 * (2 ^ 250) ^ 18, 6953506356230165085991069972 * 2 ^ 44 * (2 ^ 250) ^ 6, 16658892064718176530233700251 * 2 ^ 44 * (2 ^ 250) ^ 4, 25133773766912660085140059649 * 2 ^ 44 * (2 ^ 250) ^ 3,
  32170748976347957640283000943 * 2 ^ 44 * (2 ^ 250) ^ 2, 37954862989522774491407143478 * 2 ^ 44 * (2 ^ 250) ^ 2, 42706373653688958125492685755 * 2 ^ 44 * (2 ^ 250) ^ 2, 2 ^ 140]
def TB : List ℕ := [0, 247231807783327952002403 * 2 ^ 69 * (2 ^ 275) ^ 18, 986118116261673110252834331 * 2 ^ 69 * (2 ^ 275) ^ 6, 4535796263724582038520914355 * 2 ^ 69 * (2 ^ 275) ^ 4, 9498243850359473084982839346 * 2 ^ 69 * (2 ^ 275) ^ 3,
  14860842727332807357583065014 * 2 ^ 69 * (2 ^ 275) ^ 2, 20063123989442841300513573274 * 2 ^ 69 * (2 ^ 275) ^ 2, 24854903889573366068617532986 * 2 ^ 69 * (2 ^ 275) ^ 2, 2 ^ 165]
/-- Everything that depends on the moment `p + 1`: middle width, scale, local table, last round. -/
structure Mo2 where
  p : ℕ
  W0 : ℕ
  W : ℕ
  Pw : ℕ
  E : ℕ
  K : List (List (List ℕ))
  T : List ℕ
  L : ℕ → ℚ
noncomputable def mA : Mo2 := ⟨0, 250, 288, 146, 140, KA, TA, P512L.r1⟩
noncomputable def mB : Mo2 := ⟨1, 275, 313, 171, 165, KB, TB, P512L.r2⟩
structure MOK (μ : Mo2) : Prop where
  hp : μ.p ≤ 1
  sh : Shape 28 μ.K fun s c x => pack μ.W0 12 (kd μ.W0 μ.K s c x)
  ms : MassK 28 11 (kd μ.W0 μ.K)
  r8 : Row8 28 (kd μ.W0 μ.K)
  top : ∀ s c x e, s ≤ 28 → c ≤ s → c ≤ 8 → x ≤ s → 11 < e → kd μ.W0 μ.K s c x e = 0
  law : LawOK scQ (μ.p + 1) 28 (kd μ.W0 μ.K)
  tc : Tchk μ.W0 (50 + μ.p) μ.E μ.T = true
  L0 : ∀ a, 0 ≤ μ.L a
  last : ∀ a ≤ 28, min (ls a) 50 < 50 + μ.p → μ.L a * 2 ^ μ.E ≤ slot μ.W0 (nth 0 μ.T (min a 8)) (min (ls a) 50)
  wd : ∀ q ≤ 28, WOK (μ.p + 1) μ.W μ.Pw q
  mm : (2 ^ 14 + 1) * 2 ^ (3 * 28 + 10) * mN (50 + μ.p) μ.E 12 + 2 ^ (3 * 28 + 24) < 2 ^ μ.W0
  m1 : 2 ^ (4 * 28 + 33) * (2 * mN (50 + μ.p) μ.E 12 + (50 + μ.p)) + 2 ^ (4 * 28 + 32) < 2 ^ μ.W
  m0 : 2 * (2 * mN (50 + μ.p) μ.E 12 + (50 + μ.p)) + (50 + μ.p) < 2 ^ μ.W - 1
  w0 : 108 ≤ μ.W0

section
open P512S (Owner clA sA)
open P512L
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg)
attribute [local instance 10] Classical.propDecidable
theorem cL_01 {I : Type} [Fintype I] [DecidableEq I] (p : I → Owner) (t : Owner) (h : I → SigL) : 0 ≤ cL p t h ∧ cL p t h ≤ 1 := by
  refine ⟨umean_nonneg fun _ => by split_ifs <;> norm_num, ?_⟩
  refine (umean_mono (g := fun _ => (1 : ℚ)) fun _ => by split_ifs <;> norm_num).trans (le_of_eq ?_)
  have : Nonempty SigL := ⟨(0, 0)⟩
  exact umean_const _ _
theorem r12_01 (a : ℕ) : (0 ≤ r1 a ∧ r1 a ≤ 1) ∧ 0 ≤ r2 a ∧ r2 a ≤ 1 := by
  have e : sA (fun _ : Fin a => ((0, 0, 0) : Owner)) (0, 0, 0) = a := by simp [sA, clA]
  have h1 := r1_eq (fun _ : Fin a => ((0, 0, 0) : Owner)) (0, 0, 0)
  have h2 := lastP_same (fun _ : Fin a => ((0, 0, 0) : Owner)) (0, 0, 0)
  rw [e] at h1 h2
  have ne : Nonempty SigL := ⟨(0, 0)⟩
  have c := cL_01 (fun _ : Fin a => ((0, 0, 0) : Owner)) (0, 0, 0)
  rw [h1, ← h2]
  unfold lastP
  exact ⟨⟨umean_nonneg fun h => (c h).1, (umean_mono fun h => (c h).2).trans (le_of_eq (umean_const _ _))⟩, umean_nonneg fun h => mul_nonneg (c h).1 (c h).1,
    (umean_mono fun h => mul_le_one₀ (c h).2 (c h).1 (c h).2).trans (le_of_eq (umean_const _ _))⟩
end
/-- The literals of the last round. -/
theorem lastT : ∀ a : Fin 8, nth 0 P512L.lu a.val * 2 ^ 44 ≤ slot 250 (nth 0 TA a.val) (ls a.val) ∧ nth 0 P512L.lv a.val * 2 ^ 69 ≤ slot 275 (nth 0 TB a.val) (ls a.val) := by decide +kernel
theorem ls_le : ∀ a : Fin 8, ls a.val ≤ 18 := by decide +kernel
theorem ls8 {a : ℕ} (h : 8 ≤ a) : ls a = 0 := by unfold ls; obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h; rw [add_comm]; rfl
theorem last_of {E W : ℕ} {T : List ℕ} {L : ℕ → ℚ} {lu : List ℕ} {d : ℕ} (hd : 96 + d = E) (h1 : ∀ a, L a ≤ 1) (h : ∀ a ≤ 28, L a ≤ ((nth 0 lu a : ℕ) : ℚ) / 2 ^ 96)
    (hT : ∀ a : Fin 8, nth 0 lu a.val * 2 ^ d ≤ slot W (nth 0 T a.val) (ls a.val)) (h8 : slot W (nth 0 T 8) 0 = 2 ^ E) : ∀ a ≤ 28, L a * 2 ^ E ≤ slot W (nth 0 T (min a 8)) (min (ls a) 50) := fun a ha => by
  rcases Nat.lt_or_ge a 8 with c | c
  · have l := ls_le ⟨a, c⟩
    have t := hT ⟨a, c⟩
    simp only at l t
    rw [min_eq_left c.le, min_eq_left (by omega)]
    have e : (2 : ℚ) ^ E = 2 ^ 96 * 2 ^ d := by rw [← pow_add, hd]
    calc L a * 2 ^ E ≤ ((nth 0 lu a : ℕ) : ℚ) / 2 ^ 96 * 2 ^ E := mul_le_mul_of_nonneg_right (h a ha) (by positivity)
      _ = ((nth 0 lu a * 2 ^ d : ℕ) : ℚ) := by rw [e]; push_cast; field_simp
      _ ≤ _ := by exact_mod_cast t
  · rw [min_eq_right c, ls8 c, Nat.zero_min, h8]
    push_cast
    exact mul_le_of_le_one_left (by positivity) (h1 a)

theorem okA : MOK mA := by
  obtain ⟨a, b, c, d⟩ := kchk_ok kcA
  exact ⟨by decide, a, b, c, d, law_ok (m := 1) scQ_ok le_rfl (by norm_num) lcA, by change Tchk 250 50 140 TA = true; decide +kernel, fun a => (r12_01 a).1.1,
    fun a ha _ => last_of (d := 44) rfl (fun a => (r12_01 a).1.2) (fun a ha => (P512L.num28 ha).1) (fun a => (lastT a).1) (by decide +kernel) a ha, fun q hq => wA hq, by change (2 ^ 14 + 1) * 2 ^ (3 * 28 + 10) * mN 50 140 12 + 2 ^ (3 * 28 + 24) < 2 ^ 250; decide +kernel,
    by change 2 ^ (4 * 28 + 33) * (2 * mN 50 140 12 + 50) + 2 ^ (4 * 28 + 32) < 2 ^ 288; decide +kernel, by change 2 * (2 * mN 50 140 12 + 50) + 50 < 2 ^ 288 - 1; decide +kernel, by decide⟩
theorem okB : MOK mB := by
  obtain ⟨a, b, c, d⟩ := kchk_ok kcB
  exact ⟨by decide, a, b, c, d, law_ok (m := 2) scQ_ok one_le_two (by norm_num) lcB, by change Tchk 275 51 165 TB = true; decide +kernel, fun a => (r12_01 a).2.1,
    fun a ha _ => last_of (d := 69) rfl (fun a => (r12_01 a).2.2) (fun a ha => (P512L.num28 ha).2) (fun a => (lastT a).2) (by decide +kernel) a ha, fun q hq => wB hq, by change (2 ^ 14 + 1) * 2 ^ (3 * 28 + 10) * mN 51 165 12 + 2 ^ (3 * 28 + 24) < 2 ^ 275; decide +kernel,
    by change 2 ^ (4 * 28 + 33) * (2 * mN 51 165 12 + 51) + 2 ^ (4 * 28 + 32) < 2 ^ 313; decide +kernel, by change 2 * (2 * mN 51 165 12 + 51) + 51 < 2 ^ 313 - 1; decide +kernel, by decide⟩

/-! ### Middle rounds -/
variable {μ : Mo2} {q : ℕ}
/-- The recursion after `j` middle rounds. -/
noncomputable def itM (μ : Mo2) (q j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ := itU 50 (50 + μ.p) 11 q (kd μ.W0 μ.K) (fun c => slot μ.W0 (nth 0 μ.T c)) j
def At2 (μ : Mo2) (q j : ℕ) (V : List (List (List ℕ))) : Prop := Rep q V fun c b h => pack μ.W0 (50 + μ.p) (itM μ q j c b h)
theorem sh_mono {q' : ℕ} {K : List (List (List ℕ))} {k : ℕ → ℕ → ℕ → ℕ} (h : Shape q' K k) (hq : q ≤ q') : Shape q K k := fun s hs => h s (hs.trans hq)
theorem ms_mono {q' D : ℕ} {w : ℕ → ℕ → ℕ → ℕ → ℕ} (h : MassK q' D w) (hq : q ≤ q') : MassK q D w := fun s c hs => h s c (hs.trans hq)

theorem at2_0 (H : MOK μ) : At2 μ q 0 (init q μ.T) := fun c hc hcq => by
  rw [init_rep q μ.T c hc hcq]
  exact rl_congr rfl fun b _ => rl_congr rfl fun h _ => (tchk_ok H.tc c).1
/-- `n` middle rounds as a program. -/
noncomputable def midP (μ : Mo2) (q n : ℕ) (V : List (List (List ℕ))) (k : List (List (List ℕ)) → ℕ) : ℕ :=
  force (Nat.pow 2 (Nat.mul μ.W0 50)) fun X => force (Nat.pow 2 (Nat.add (Nat.mul 3 q) 24)) fun sh =>
  force (Nat.mul (P512.ones μ.W0 (Nat.add 50 μ.p)) (Nat.sub sh 1)) fun rn =>
  force (Nat.mul (P512.ones μ.W0 (Nat.add 50 μ.p)) (Nat.sub (Nat.pow 2 (Nat.sub μ.W0 (Nat.add (Nat.mul 3 q) 24))) 1)) fun ms =>
  force (Nat.sub (Nat.pow 2 μ.W0) 1) fun B => force2 (binL q) fun bins => force3 V fun V =>
  iterK k q bins (Nat.rec (P512.rdA X rn sh ms) (fun _ _ => P512.rdB X B rn sh ms) μ.p) μ.K n V
theorem mid_ok (H : MOK μ) (hq : q ≤ 28) {j n : ℕ} (hj : j + n ≤ 12) {V : List (List (List ℕ))} (hV : At2 μ q j V) : ∃ V', At2 μ q (j + n) V' ∧ ∀ k, midP μ q n V k = k V' := by
  have e : ∀ k, midP μ q n V k = iterK k q (binL q) (rdP μ.p μ.W0 50 q) μ.K n V := fun k => by
    unfold midP
    simp only [force_eq, force2_eq, force3_eq]
    rfl
  simp only [e]
  refine iterK_eq (E := μ.E) (N := 12) H.hp (by have := H.w0; omega) (sh_mono H.sh hq) (ms_mono H.ms hq) (fun c _ => (tchk_ok H.tc c).2) (lt_of_le_of_lt ?_ H.mm) n j hj V hV
  gcongr <;> omega
theorem mid_lit (H : MOK μ) (hq : q ≤ 28) {j n i : ℕ} (hi : j + n = i) (hj : i ≤ 12) {V C : List (List (List ℕ))} (hV : At2 μ q j V) (h : midP μ q n V (fun R => bN (eq3 R C)) = 1) : At2 μ q i C := by
  subst hi
  obtain ⟨V', a, b⟩ := mid_ok H hq hj hV
  rw [b] at h
  rwa [eq3_ok (bN_ok h)] at a

/-! ### To wider slots, scores downwards -/
noncomputable def cv (W W0 q n : ℕ) (V : List (List (List ℕ))) (k : List (List (List ℕ)) → ℕ) : ℕ := force (Nat.sub (Nat.pow 2 W0) 1) fun M =>
  force3 (tb (c9 q) fun c => tb (Nat.succ (Nat.sub q c)) fun b => tb (Nat.succ (Nat.sub (Nat.sub q c) b)) fun h => conv W W0 M n (nth 0 (nth [] (nth [] V c) b) h)) k
theorem conv_eq {W W0 n : ℕ} {u : ℕ → ℕ} (hu : ∀ i < n, u i < 2 ^ W0) : conv W W0 (2 ^ W0 - 1) n (pack W0 n u) = pkD W n u := by
  have h : ∀ m ≤ n, (Nat.rec (motive := fun _ => ℕ) 0 (fun j ih => Nat.add ih (Nat.shiftLeft (Nat.land (Nat.shiftRight (pack W0 n u) (Nat.mul W0 j)) (2 ^ W0 - 1)) (Nat.mul W (Nat.sub (Nat.sub n 1) j)))) m : ℕ) = ∑ i ∈ range m, u i * (2 ^ W) ^ (n - 1 - i) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [sum_range_succ, ← ih (by omega)]
      change Nat.add _ (Nat.shiftLeft (Nat.land (Nat.shiftRight _ (W0 * m)) _) (W * (n - 1 - m))) = _
      have e : Nat.land (Nat.shiftRight (pack W0 n u) (W0 * m)) (2 ^ W0 - 1) = u m := by
        refine (Nat.and_two_pow_sub_one_eq_mod _ _).trans ?_
        rw [← slot_pack hu (show m < n by omega)]
        unfold slot
        rw [← pow_mul]; exact congrArg (· % 2 ^ W0) (Nat.shiftRight_eq_div_pow _ _)
      rw [e, shl, pow_mul]; rfl
  rw [pkD_sum]; exact h n le_rfl
/-- The table handed to round 1, zero outside the states. -/
noncomputable def U2G (μ : Mo2) (q c b h i : ℕ) : ℕ := if c ≤ 8 ∧ c + b + h ≤ q then itM μ q 12 c b h i else 0
theorem U2_mass (H : MOK μ) (hq : q ≤ 28) (c b h : ℕ) : ∑ i ∈ range (50 + μ.p), U2G μ q c b h i ≤ mN (50 + μ.p) μ.E 12 := by
  unfold U2G
  split_ifs with hr
  · exact mass_itU (ms_mono H.ms hq) (fun c _ => (tchk_ok H.tc c).2) 12 c b h hr.1 hr.2
  · simp
theorem cv_ok (H : MOK μ) (hq : q ≤ 28) {V : List (List (List ℕ))} (hV : At2 μ q 12 V) : ∃ V', (∀ k, cv μ.W μ.W0 q (50 + μ.p) V k = k V') ∧ RepE q V' fun c b h => pkD μ.W (50 + μ.p) (U2G μ q c b h) := by
  refine ⟨rl (min q 8 + 1) fun c => rl (q - c + 1) fun b => rl (q - c - b + 1) fun h => pkD μ.W (50 + μ.p) (U2G μ q c b h), fun k => ?_, rfl⟩
  unfold cv
  rw [force_eq, force3_eq, tb_rl, c9_eq]
  refine congrArg k (rl_congr rfl fun c hc => ?_)
  rw [tb_rl]
  refine rl_congr rfl fun b hb => ?_
  rw [tb_rl]
  refine rl_congr rfl fun h hh => ?_
  simp only [Nat.sub_eq, Nat.succ_eq_add_one] at hb hh
  rw [hV c (by omega) (by omega), nth_rl _ _ hb, nth_rl _ _ hh]
  have big : mN (50 + μ.p) μ.E 12 < 2 ^ μ.W0 := lt_of_le_of_lt ((Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_right _ _)) H.mm
  have m := U2_mass H hq c b h
  have e : ∀ i, U2G μ q c b h i = itM μ q 12 c b h i := fun i => if_pos (by omega)
  simp only [e] at m
  refine (conv_eq fun i hi => lt_of_le_of_lt ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)).trans m) big).trans (pkD_congr fun i _ => (e i).symm)

/-! ### Rounds 1 and 0 -/
/-- `V` is the table after round 1. -/
def At1 (μ : Mo2) (q : ℕ) (V : List (List (List ℕ))) : Prop := ∃ U : ℕ → ℕ → ℕ → ℕ → ℕ, RepE q V (fun c b h => pkD μ.W (50 + μ.p) (U c b h)) ∧ (∀ c b h, ∑ i ∈ range (50 + μ.p), U c b h i ≤ 2 * mN (50 + μ.p) μ.E 12 + (50 + μ.p)) ∧
  ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = q → Bd1 I ls μ.L scQ (μ.p + 1) 50 (50 + μ.p) μ.E 12 U
/-- `V` is the table after the middle rounds in the slots of rounds 0 and 1. -/
def At2w (μ : Mo2) (q : ℕ) (V : List (List (List ℕ))) : Prop := RepE q V fun c b h => pkD μ.W (50 + μ.p) (U2G μ q c b h)
/-- The last middle rounds and the new slots. -/
noncomputable def midW (μ : Mo2) (q n : ℕ) (V : List (List (List ℕ))) (k : List (List (List ℕ)) → ℕ) : ℕ := midP μ q n V fun V => cv μ.W μ.W0 q (Nat.add 50 μ.p) V k
theorem midW_ok (H : MOK μ) (hq : q ≤ 28) {j n : ℕ} (hj : j + n = 12) {V : List (List (List ℕ))} (hV : At2 μ q j V) : ∃ V', At2w μ q V' ∧ ∀ k, midW μ q n V k = k V' := by
  obtain ⟨V', a, b⟩ := mid_ok H hq (n := n) hj.le hV
  rw [hj] at a
  obtain ⟨V1, c, d⟩ := cv_ok H hq a
  exact ⟨V1, d, fun k => (b _).trans (c k)⟩
theorem midW_lit (H : MOK μ) (hq : q ≤ 28) {j n : ℕ} (hj : j + n = 12) {V C : List (List (List ℕ))} (hV : At2 μ q j V) (h : midW μ q n V (fun R => bN (eq3 R C)) = 1) : At2w μ q C := by
  obtain ⟨V', a, b⟩ := midW_ok H hq hj hV
  rw [b] at h
  rwa [eq3_ok (bN_ok h)] at a
theorem le4 {q a b W : ℕ} (hq : q ≤ 28) (hab : a ≤ b) (h : 2 ^ (4 * 28 + 33) * b + 2 ^ (4 * 28 + 32) < 2 ^ W) : 2 ^ (4 * q + 33) * a + 2 ^ (4 * q + 32) < 2 ^ W := by
  refine lt_of_le_of_lt ?_ h
  gcongr <;> omega
theorem r1_ok (H : MOK μ) (hq : q ≤ 28) {V : List (List (List ℕ))} (hV : At2w μ q V) : ∃ V', At1 μ q V' ∧ ∀ k, run1 μ.p μ.W μ.Pw 50 q (O1 (μ.p + 1) μ.W 0) (O1 (μ.p + 1) μ.W 1) V k = k V' := by
  obtain ⟨V2, U', c, d, e, f⟩ := run1_ok H.hp (H.wd q hq) (le4 hq (by omega) H.m1) (U2_mass H hq) hV
  refine ⟨V2, ⟨U', d, e, fun {I} _ _ hI => f hI H.L0 fun p t l i hi => ?_⟩, c⟩
  refine (rounds_ok (I := I) hI (by have := H.hp; omega) H.L0 (H.law.mono hq) (fun s x hs => H.r8 s x (hs.trans hq)) (fun s c x e hs => H.top s c x e (hs.trans hq)) (T := fun c => slot μ.W0 (nth 0 μ.T c))
    (fun a ha => H.last a (ha.trans hq)) 12 p t l i hi).trans (le_of_eq ?_)
  have h1 := card_le_card (P512S.clA_sub p t)
  have h2 := card_le_card (P512S.clG_sub p t)
  have h3 : (P512S.clL p t).card ≤ q := hI ▸ card_le_univ _
  unfold U2G; rw [if_pos (by omega)]; rfl
theorem r1_lit (H : MOK μ) (hq : q ≤ 28) {V C P N : List (List (List ℕ))} (hV : At2w μ q V) (hO : O1 (μ.p + 1) μ.W 0 = P ∧ O1 (μ.p + 1) μ.W 1 = N) (h : run1 μ.p μ.W μ.Pw 50 q P N V (fun R => bN (eq3 R C)) = 1) : At1 μ q C := by
  obtain ⟨V', a, b⟩ := r1_ok H hq hV
  rw [← hO.1, ← hO.2, b] at h
  rwa [eq3_ok (bN_ok h)] at a

/-- Result of round 0: the start sums bound the model. -/
def Goal0 (μ : Mo2) (q : ℕ) (R : List (List (List ℕ))) : Prop := ∀ {ng g n2 n3 lo cn : ℕ}, NG ng n2 n3 → g = 1 ∨ g = 2 → lo + cn ≤ 50 + μ.p → ∀ {P : ℕ → Prop}, (∀ z, P z → 50 + μ.p - lo - cn ≤ min z 50 ∧ min z 50 < 50 + μ.p - lo) →
  ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = q → MB I ls μ.L scQ (μ.p + 1) 12 ng g P ((fin μ.W q (g - 1) n2 n3 lo cn R : ℕ) / ((ng : ℚ) ^ q * 2 ^ μ.E))
theorem r0_ok (H : MOK μ) (hq : q ≤ 28) {V P N : List (List (List ℕ))} (hV : At1 μ q V) (hO : O0 (μ.p + 1) μ.W 0 = P ∧ O0 (μ.p + 1) μ.W 1 = N) : ∃ R, Goal0 μ q R ∧ ∀ k, run0 μ.p μ.W μ.Pw 50 q P N V k = k R := by
  obtain ⟨U, a, b, c⟩ := hV
  obtain ⟨U', d, e, f⟩ := run0_ok H.hp (H.wd q hq) (le4 hq le_rfl H.m1) b a
  rw [hO.1, hO.2] at d
  refine ⟨_, fun {ng g n2 n3 lo cn} hn hg hl {P} hP {I} _ _ hI => ?_, d⟩
  exact start_ok hn hI (by have := H.hp; omega) hl rfl (by omega) H.m0 (fun s h hs => e (g - 1) (by omega) s h hs) H.L0 (f hI hn.le hg H.L0 (c hI)) hP
end P512E

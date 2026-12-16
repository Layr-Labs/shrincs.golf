-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.UnsentBounds60

/-! Second-moment survival bound for the six tilted roots. -/
namespace ShrincsGolfCandidate.Match.Cost
open Finset BigOperators
noncomputable section

private theorem taylor {x a : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (ha : 0 ≤ a)
    (ha' : a ≤ 1) (n : ℕ) :
    x ^ n ≤ a ^ n + n * a ^ (n-1) * (x-a) + (n : ℝ) * (n-1) / 2 * (x-a)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_sub_one, Nat.cast_succ] at ih ⊢
      have hh := mul_le_mul_of_nonneg_right (show a ^ k ≤ 1 from pow_le_one₀ ha ha') (sq_nonneg (x-a))
      have ht := mul_le_mul_of_nonneg_right hx' (sq_nonneg (x-a))
      rw [pow_succ x (k+1)]
      apply (mul_le_mul_of_nonneg_right ih hx).trans
      rw [pow_succ a (k+1), pow_succ a k]
      linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (k : ℝ)+1 by positivity),
        mul_le_mul_of_nonneg_left ht (show 0 ≤ ((k : ℝ)+1)*k/2 by positivity)]

private theorem mean_pow {Ω : Type*} [Fintype Ω] [Nonempty Ω] (X : Ω → ℝ)
    (hx : ∀ i, 0 ≤ X i) (hx' : ∀ i, X i ≤ 1) {a : ℝ} (e : 𝔼 i, X i = a) (n : ℕ) :
    𝔼 i, X i ^ n ≤ a ^ n + (n : ℝ) * (n-1) / 2 * ((𝔼 i, X i ^ 2) - a^2) := by
  have ha : 0 ≤ a := e ▸ expect_nonneg fun i _ => hx i
  have ha' : a ≤ 1 := by rw [← e]; exact (ex_le_ex hx').trans_eq (Fintype.expect_const _)
  have v : 𝔼 i, (X i - a)^2 = (𝔼 i, X i ^ 2) - a^2 := by
    rw [expect_congr rfl fun i _ => show (X i - a)^2 = X i ^ 2 - 2*a*X i + a^2 by ring,
      expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const, e]
    ring
  apply (ex_le_ex fun i => taylor (hx i) (hx' i) ha ha' n).trans_eq
  rw [expect_add_distrib, expect_add_distrib, ← mul_expect, ← mul_expect, v,
    expect_sub_distrib, Fintype.expect_const, Fintype.expect_const, e]
  ring

variable {R : Type*} [Fintype R] [Nonempty R] [DecidableEq R]

omit [Nonempty R] [DecidableEq R] in
private theorem iid (F : R → ℝ) (n : ℕ) :
    𝔼 f : Fin n → R, ∏ i, F (f i) = (𝔼 a, F a) ^ n := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_pow, Fintype.sum_pow]
  simp

private def K (y : ℝ) (r a : R) : ℝ := if r = a then 1-y else 1

omit [Nonempty R] in
private theorem atom (a : R) (y : ℝ) :
    𝔼 r, (if r = a then y else 0) = y / Fintype.card R := by
  rw [Fintype.expect_eq_sum_div_card]
  simp

private theorem single (a : R) (y : ℝ) :
    𝔼 r, K y r a = 1 - y / Fintype.card R := by
  rw [expect_congr rfl fun r _ =>
    show K y r a = 1 - (if r = a then y else 0) by unfold K; split <;> simp,
    expect_sub_distrib, Fintype.expect_const, atom]

private theorem pair (a b : R) (y : ℝ) :
    𝔼 r, K y r a * K y r b =
      1 - 2*y / Fintype.card R + (if a = b then y^2 else 0) / Fintype.card R := by
  have e (r : R) : K y r a * K y r b = 1 - (if r = a then y else 0) -
      (if r = b then y else 0) + (if r = a then (if a = b then y^2 else 0) else 0) := by
    by_cases h : r = a
    · subst r
      unfold K
      split_ifs <;> ring
    · unfold K
      split_ifs <;> ring
  rw [expect_congr rfl fun r _ => e r, expect_add_distrib, expect_sub_distrib,
    expect_sub_distrib, Fintype.expect_const, atom, atom, atom]
  ring

private def X (y : ℝ) {n : ℕ} (f : Fin n → R) : ℝ := 𝔼 a, ∏ i, K y (f i) a

private theorem first (R : Type*) [Fintype R] [Nonempty R] [DecidableEq R] (y : ℝ) (n : ℕ) :
    𝔼 f : Fin n → R, X y f = (1 - y / Fintype.card R) ^ n := by
  unfold X
  rw [expect_comm]
  refine Eq.trans ?_ (Fintype.expect_const (ι := R) _)
  refine expect_congr rfl fun a _ => ?_
  rw [iid (fun r => K y r a), single]

private theorem second (R : Type*) [Fintype R] [Nonempty R] [DecidableEq R]
    (y c : ℝ) (hc : c = Fintype.card R) (n : ℕ) :
    𝔼 f : Fin n → R, X y f ^ 2 =
      ((1 - 2*y/c + y^2/c)^n + (c-1)*(1-2*y/c)^n) / c := by
  have hp : 0 < c := by rw [hc]; exact_mod_cast Fintype.card_pos
  have e (f : Fin n → R) : X y f ^ 2 =
      𝔼 a, 𝔼 b, ∏ i, K y (f i) a * K y (f i) b := by
    simp only [X, sq, prod_mul_distrib, ← mul_expect, ← expect_mul]
  rw [expect_congr rfl fun f _ => e f, expect_comm]
  refine Eq.trans ?_ (Fintype.expect_const (ι := R) _)
  refine expect_congr rfl fun a _ => ?_
  rw [expect_comm]
  have moment (b : R) : 𝔼 f : Fin n → R, ∏ i, K y (f i) a * K y (f i) b =
      (1-2*y/c)^n + if b = a then (1-2*y/c+y^2/c)^n - (1-2*y/c)^n else 0 := by
    rw [iid (fun r => K y r a * K y r b), pair, ← hc]
    by_cases h : b = a
    · subst b; simp
    · simp [h, Ne.symm h]
  rw [expect_congr rfl fun b _ => moment b, expect_add_distrib, Fintype.expect_const, atom, ← hc]
  field_simp
  ring

/-- Average over one list first. Two test residues are either equal or distinct,
so the second moment costs just two powers. -/
theorem sv_second (R : Type*) [Fintype R] [Nonempty R] [DecidableEq R]
    {y c : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) (hc : c = Fintype.card R) (n m : ℕ) :
    sv R y n m ≤ ((1-y/c)^n)^m + (m : ℝ) * (m-1) / 2 *
      (((1-2*y/c+y^2/c)^n + (c-1)*(1-2*y/c)^n)/c - ((1-y/c)^n)^2) := by
  have e (f : Fin n → R) : 𝔼 g : Fin m → R, (1-y) ^ cnt f g = X y f ^ m := by
    rw [X, ← iid]
    refine expect_congr rfl fun g _ => ?_
    rw [← wt_eq, wt, prod_comm]
    rfl
  have hx (f : Fin n → R) : 0 ≤ X y f :=
    expect_nonneg fun a _ => prod_nonneg fun i _ => by unfold K; split <;> linarith
  have hx' (f : Fin n → R) : X y f ≤ 1 := by
    refine le_trans (b := 𝔼 _ : R, (1 : ℝ)) (ex_le_ex fun a => ?_) (Fintype.expect_const _).le
    exact prod_le_one (fun i _ => by unfold K; split <;> linarith)
      (fun i _ => by unfold K; split <;> linarith)
  rw [sv, ex_prod, expect_congr rfl fun f _ => e f]
  have h := mean_pow _ hx hx' (first R y n) m
  rw [second R y c hc n, ← hc] at h
  exact h

/-- Low bits first. The accumulator is rounded only at set bits. -/
def roll (mul : ℕ → ℕ → ℕ) (f : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ a => a)
    (fun _ ih n x a => ih (Nat.div n 2) (mul x x)
      (cond (Nat.beq (n%2) 1) (mul a x) a)) f

private theorem roll_up {x a : ℝ} {u v : ℕ} (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hu : x * S ≤ u) (hv : a * S ≤ v) (f n : ℕ) (hn : n < 2 ^ f) :
    a * x ^ n * S ≤ roll up f n u v := by
  induction f generalizing n x a u v with
  | zero =>
    have : n = 0 := by simpa using hn
    simpa [this, roll] using hv
  | succ f ih =>
    obtain ⟨hl, ⟨e,he⟩ | ⟨e,he⟩⟩ := half n f hn
    · change _ ≤ (roll up f (n/2) (up u u) (cond (Nat.beq (n%2) 1) (up v u) v) : ℝ)
      rw [(beq_one n).1 e, cond_true]
      refine le_trans (le_of_eq ?_) (ih (mul_nonneg hx hx) (mul_nonneg ha hx)
        (up_ge hx hx hu hu) (up_ge ha hx hv hu) _ hl)
      conv_lhs => rw [he, pow_succ, pow_add]
      rw [mul_pow]; ring
    · change _ ≤ (roll up f (n/2) (up u u) (cond (Nat.beq (n%2) 1) (up v u) v) : ℝ)
      rw [(beq_one n).2 e, cond_false]
      refine le_trans (le_of_eq ?_) (ih (mul_nonneg hx hx) ha (up_ge hx hx hu hu) hv _ hl)
      conv_lhs => rw [he, pow_add]
      rw [mul_pow]

private theorem roll_dn {x a : ℝ} {u v : ℕ} (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hu : u ≤ x * S) (hv : v ≤ a * S) (f n : ℕ) (hn : n < 2 ^ f) :
    (roll dn f n u v : ℝ) ≤ a * x ^ n * S := by
  induction f generalizing n x a u v with
  | zero =>
    have : n = 0 := by simpa using hn
    simpa [this, roll] using hv
  | succ f ih =>
    obtain ⟨hl, ⟨e,he⟩ | ⟨e,he⟩⟩ := half n f hn
    · change (roll dn f (n/2) (dn u u) (cond (Nat.beq (n%2) 1) (dn v u) v) : ℝ) ≤ _
      rw [(beq_one n).1 e, cond_true]
      apply (ih (mul_nonneg hx hx) (mul_nonneg ha hx)
        (dn_le hx hu hu) (dn_le ha hv hu) _ hl).trans_eq
      conv_rhs => rw [he, pow_succ, pow_add]
      rw [mul_pow]; ring
    · change (roll dn f (n/2) (dn u u) (cond (Nat.beq (n%2) 1) (dn v u) v) : ℝ) ≤ _
      rw [(beq_one n).2 e, cond_false]
      apply (ih (mul_nonneg hx hx) ha (dn_le hx hu hu) hv _ hl).trans_eq
      conv_rhs => rw [he, pow_add]
      rw [mul_pow]

def upper (x n : ℕ) := roll up 14 n x S
def lower (x n : ℕ) := roll dn 14 n x S

private theorem upper_ok {x : ℝ} {u n : ℕ} (hx : 0 ≤ x) (hu : x*S ≤ u) (hn : n < 2^14) :
    x ^ n * S ≤ upper u n := by
  simpa [upper] using roll_up hx zero_le_one hu (v := S) (by simp) _ _ hn

private theorem lower_ok {x : ℝ} {u n : ℕ} (hx : 0 ≤ x) (hu : u ≤ x*S) (hn : n < 2^14) :
    (lower u n : ℝ) ≤ x ^ n * S := by
  simpa [lower] using roll_dn hx zero_le_one hu (v := S) (by simp) _ _ hn

structure TiltRow where
  (c a b h : ℕ)

def TiltRow.Valid (t : TiltRow) (y : ℝ) : Prop :=
  0 ≤ y ∧ y ≤ 1 ∧ 2 ≤ t.c ∧ (t.a - 1 : ℕ) ≤ (1-y/t.c)*S ∧
  (1-y/t.c)*S ≤ t.a ∧ (1-2*y/t.c+y^2/t.c)*S ≤ t.b ∧ (1-2*y/t.c)*S ≤ t.h

def ceilBy (x c : ℕ) := (x+c-1)/c

private theorem ceilBy_ok (x : ℕ) {c : ℕ} (hc : 0 < c) : (x : ℝ) / c ≤ ceilBy x c := by
  rw [div_le_iff₀' (by positivity)]
  have h := Nat.lt_mul_div_succ (x+c-1) hc
  rw [Nat.mul_add, Nat.mul_one] at h
  unfold ceilBy
  exact_mod_cast (show x ≤ c * ((x+c-1)/c) by omega)

def TiltRow.sharp (t : TiltRow) (n m : ℕ) :=
  let low := lower (t.a-1) n
  let variance := ceilBy (upper t.b n + (t.c-1)*upper t.h n) t.c - dn low low
  upper (upper t.a n) m + (m*(m-1)/2) * variance

theorem TiltRow.sharp_ok {t : TiltRow} {y : ℝ} (ht : t.Valid y) {n m : ℕ}
    (hn : n < 2^14) (hm : m < 2^14) :
    sv (Fin t.c) y n m * S ≤ t.sharp n m := by
  obtain ⟨hy,hy',hc,hl,ha,hb,hh⟩ := ht
  have hc' : (2 : ℝ) ≤ t.c := by exact_mod_cast hc
  have cp : (0 : ℝ) < t.c := by linarith
  have ha0 : 0 ≤ 1-y/t.c := sub_nonneg.mpr ((div_le_one cp).mpr (by linarith))
  have hh0 : 0 ≤ 1-2*y/t.c := sub_nonneg.mpr ((div_le_one cp).mpr (by linarith))
  have hb0 := add_nonneg hh0 (div_nonneg (sq_nonneg y) cp.le)
  have pa := upper_ok (pow_nonneg ha0 n) (upper_ok ha0 ha hn) hm
  have pl := lower_ok ha0 hl hn
  have pd := dn_le (pow_nonneg ha0 n) pl pl
  rw [← sq] at pd
  have pe : (((1-2*y/t.c+y^2/t.c)^n + (t.c-1 : ℝ)*(1-2*y/t.c)^n)/t.c)*S ≤
      (ceilBy (upper t.b n + (t.c-1)*upper t.h n) t.c : ℝ) := by
    rw [div_mul_eq_mul_div, add_mul, mul_assoc ((t.c : ℝ)-1)]
    refine le_trans ?_ (ceilBy_ok _ (by omega))
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ t.c), Nat.cast_one]
    exact div_le_div_of_nonneg_right (add_le_add (upper_ok hb0 hb hn)
      (mul_le_mul_of_nonneg_left (upper_ok hh0 hh hn) (by linarith))) cp.le
  have : NeZero t.c := ⟨by omega⟩
  apply (mul_le_mul_of_nonneg_right
    (sv_second (Fin t.c) hy hy' (c := t.c) (by simp) n m) S_pos.le).trans
  unfold sharp
  rw [add_mul, mul_assoc, sub_mul, Nat.cast_add, Nat.cast_mul, ← Nat.choose_two_right,
    ← Nat.cast_choose_two]
  refine add_le_add pa (mul_le_mul_of_nonneg_left ((sub_le_sub pe pd).trans ?_) (by positivity))
  rw [sub_le_iff_le_add, ← Nat.cast_add]
  exact Nat.cast_le.mpr (by omega)

end
end ShrincsGolfCandidate.Match.Cost

namespace Next60.Cost.Fraction
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost Finset
open ShrincsGolfCandidate.S2769.BudU (zr zr_one hit)
open ShrincsGolfCandidate.S2769.Signer (zS_rate)
open Match2769 (signRate hitRate)
noncomputable section

/-- Indexed by hit layer. All three owner searches use layer zero. -/
def sharpRow : ℕ → TiltRow
  | 0 => ⟨80,18446739858134919417,18446735642637356947,18446735642560287218⟩
  | 1 => ⟨72,18446740318659543653,18446736563664571355,18446736563609535689⟩
  | 2 => ⟨90,18446740326532100773,18446736579423156355,18446736579354649929⟩
  | _ => ⟨80,18446740574825213327,18446737075993967080,18446737075940875037⟩

def expRow : ℕ → Jn
  | 0 => ⟨80,0,473745028920173995515474596455925977275,337245970575923,337245970575948,18446739858135882789,18446744073748086481,0,0⟩
  | 1 => ⟨72,0,392889444391512422138486925880869034950,270363600573377,270363600573402,18446740318660308037,18446744073737069449,0,0⟩
  | 2 => ⟨90,0,473745028920173995515474596455925977275,337245970575923,337245970575948,18446740326532861955,18446744073743804829,0,0⟩
  | _ => ⟨80,0,404431202107092258669396803548313844225,279910747063172,279910747063197,18446740574825876977,18446744073736097638,0,0⟩

theorem sharp_params {l : ℕ} (hl : l < 4) :
    (sharpRow l).Valid ((expRow l).yn / (S : ℝ)) ∧
    bins (expRow l).b = (sharpRow l).c ∧
    (expRow l).ok 18446798701602677371 18446798701602677395 = true := by
  interval_cases l <;> refine ⟨?_,rfl,by decide +kernel⟩ <;>
    norm_num [TiltRow.Valid,sharpRow,expRow,S]

theorem exp_params {l : ℕ} (hl : l < 4) :
    (expRow l).Good zr (hit l) (tiltedRate l) ∧
    (expRow l).yn / (S : ℝ) ≤ tiltedRate l := by
  have he : (hit l : ℝ) = ((expRow l).B : ℝ) / Tt := by
    rw [hit_eq hl]
    interval_cases l <;> norm_num [hitRate, Match2769.KH, Match2769.A, Match2769.NS, expRow, Tt]
  have g := Jn.good (sharp_params hl).2.2 zr_one zS_rate.2 zS_rate.1 he rfl
  refine ⟨g,?_⟩
  have hz : zr ≤ (signRate : ℝ) := by
    have hu : zr * S ≤ (18446798701602677395 : ℕ) := zS_rate.1
    norm_num [S] at hu
    norm_num [signRate]
    linarith
  apply le_trans _ (sub_le_sub_left (mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr g.x1)) (1 : ℝ))
  rw [he]
  interval_cases l <;> norm_num [S,expRow,signRate,Tt]

def surv (l s : ℕ) := sv (Fin (bins (expRow l).b)) (tiltedRate l) ((s+1)/2) (s/2)

def survU (l s : ℕ) := mn ((sharpRow l).sharp ((s+1)/2) (s/2)) (tilt (expRow l) s * W)

theorem surv_anti {l : ℕ} (hl : l < 4) (s t : ℕ) (h : s ≤ t) : surv l t ≤ surv l s := by
  have g := (exp_params hl).1
  have : NeZero (bins (expRow l).b) := ⟨(bins_pos _).ne'⟩
  exact sv_anti g.y0.le g.y1 (by omega) (by omega)

theorem surv_one {l : ℕ} (hl : l < 4) (s : ℕ) : surv l s ≤ 1 := by
  have g := (exp_params hl).1
  have : NeZero (bins (expRow l).b) := ⟨(bins_pos _).ne'⟩
  unfold surv sv
  refine (ex_le_ex (g := fun _ => (1 : ℝ)) ?_).trans_eq (Fintype.expect_const _)
  exact fun p => pow_le_one₀ (sub_nonneg.mpr g.y1) (sub_le_self _ g.y0.le)

theorem survU_ok {l : ℕ} (hl : l < 4) {s : ℕ} (hs : s < 32767) :
    surv l s * S ≤ survU l s := by
  obtain ⟨ht,he,_⟩ := sharp_params hl
  obtain ⟨g,hg⟩ := exp_params hl
  have : NeZero (bins (expRow l).b) := ⟨(bins_pos _).ne'⟩
  unfold survU mn
  cases Nat.ble _ _
  · have h := uv_ok (s := s) (bins_pos _) g.e0 g.e1 (surv_one hl s)
      (fun hm => sv_le g.y0.le g.y1 _ _ hm (by simp))
    rw [le_div_iff₀ W_pos] at h
    rw [cond_false, Nat.cast_mul, show (S : ℝ) = W * W by norm_num [S,W], ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h W_pos.le
  · rw [cond_true]
    apply le_trans _ (TiltRow.sharp_ok ht (by omega) (by omega))
    apply mul_le_mul_of_nonneg_right _ S_pos.le
    unfold surv
    rw [he]
    exact ex_le_ex fun p => pow_le_pow_left₀ (sub_nonneg.mpr g.y1) (sub_le_sub_left hg 1) _

/-- Use both words of the survival numerator by applying the ordinary
accumulator to W times the probability. -/
theorem tilted_blocks {E l gE R : ℕ} {G : ℕ → ℝ} {grid : Pl}
    (hl : l < 4) (hE : E < 32767) (hm : ∀ s < E, G s ≤ G (s+1))
    (he : G E * S ≤ gE) (hg : Okp Nat.add E G 0 grid)
    (ok : run (survU l) gE grid S 0 ≤ R*S) :
    tilted (expRow l).b E (tiltedRate l) G ≤ (R : ℝ) / S := by
  let P := fun s => (W : ℝ) * surv l s
  have ws : (W : ℝ) * W = S := by norm_num [S,W]
  have sw : (S : ℝ) / W = W := (div_eq_iff W_pos.ne').mpr ws.symm
  have hi : P 0 ≤ (S : ℝ)/W := by
    rw [sw]
    exact mul_le_of_le_one_right W_pos.le (surv_one hl _)
  have ant : ∀ s t, s ≤ t → P t ≤ P s := fun s t h =>
    mul_le_mul_of_nonneg_left (surv_anti hl s t h) W_pos.le
  have hu : ∀ s ≤ E, P s ≤ survU l (Ky Nat.add s) / (W : ℝ) := by
    intro s hs
    rw [Kadd, le_div_iff₀ W_pos]
    unfold P
    rw [mul_comm _ (surv l s), mul_assoc, ws]
    exact survU_ok hl (hs.trans_lt hE)
  have h := run_ok hm ant hu he (fun s t h => by rw [Kadd,Kadd] at h; exact h.le)
    grid 0 0 S 0 hg (by rw [Kadd]) (Nat.zero_le _) hi
  have h' := le_trans h (Nat.cast_le (α := ℝ) |>.mpr ok)
  have e : Dd E G P 0 + (S : ℝ) / W * G 0 = W * tilted (expRow l).b E (tiltedRate l) G := by
    rw [sw, Dd, ← range_eq_Ico, add_comm, tilted, mul_add, mul_sum]
    simp only [P, surv, mul_assoc]
  rw [Nat.cast_zero, zero_add, e, Nat.cast_mul, ← mul_assoc, mul_right_comm (W : ℝ) _ (W : ℝ), ws] at h'
  rw [le_div_iff₀ S_pos]
  exact le_of_mul_le_mul_right (by convert h' using 1; ring) S_pos

def dense (p : ℕ → ℕ) (k : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ ih s => fn (p s) fun x => x :: fn (s+1) ih) k

variable {p f g : ℕ → ℕ} {R E l s k q a q' a' : ℕ}

lemma dense_ok {G : ℕ → ℝ} (hp : ∀ t, 2 ≤ t → t ≤ E → G t * S ≤ p t)
    (hs : 2 ≤ s) (hk : s+k ≤ E+1) :
    PricesAt E G s (dense p k s) ∧ (dense p k s).length = k := by
  induction k generalizing s with
  | zero => exact ⟨True.intro, rfl⟩
  | succ k ih =>
    obtain ⟨rest,len⟩ := ih (s:=s+1) (by omega) (by omega)
    exact ⟨⟨by omega,hp s hs (by omega),rest⟩, congrArg Nat.succ len⟩

def Paid (l E : ℕ) (p : ℕ → ℕ) (R s q a : ℕ) : Prop :=
  ∀ G : ℕ → ℝ, (∀ t, 2 ≤ t → t ≤ E → G t * S ≤ p t) →
    ∃ grid, Okp Nat.add E G (s-1) grid ∧ run (survU l) (p E) grid q a ≤ R * S

theorem Paid.finish (h : a + q * p E ≤ R * S) : Paid l E p R s q a :=
  fun _ _ => ⟨.nil, True.intro, h⟩

theorem Paid.step (hs : 2 ≤ s) (hk : s+k ≤ E+1)
    (ok : priceBlock (survU l) (dense p k s) s q a = (q', a'))
    (rest : Paid l E p R (s+k) q' a') : Paid l E p R s q a := by
  intro G hp
  obtain ⟨grid,hg,h⟩ := rest G hp
  obtain ⟨hv,len⟩ := dense_ok hp hs hk
  refine ⟨putPrices s (dense p k s) grid, putPrices_ok (by omega) hv (by rwa [len]), ?_⟩
  rw [priceBlock_run ok]
  exact h

theorem Paid.root {C : ℕ} {A B : List ℕ} (hl : l < 4) (hc : 0 < C) (he : 2*C < 32767)
    (ma : Mon A) (mb : Mon B) (la : C < A.length) (lb : C < B.length)
    (hf : Major C A f) (hg : Major C B g)
    (ok : Paid l (2*C) (point 18446798701602677395 f g) R 2 S 0) :
    tilted (expRow l).b (2*C) (tiltedRate l) (cost zr A B) ≤ (R:ℝ)/S := by
  have hp := point_ok zr_one zS_rate.1 hf hg (by omega)
  obtain ⟨grid,hgrid,h⟩ := ok _ hp
  exact tilted_blocks hl he (cost_mono zr_one ma mb la lb) (hp _ (by omega) le_rfl)
    (hgrid.mono (Nat.zero_le _)) h

end
end Next60.Cost.Fraction

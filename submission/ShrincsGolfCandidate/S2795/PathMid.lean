import ShrincsGolfCandidate.S2795.PathStart
import ShrincsGolfCandidate.S2795.PathMidK
import ShrincsGolfCandidate.S2795.PairSound
import ShrincsGolfCandidate.S2795.PairLaw4
import ShrincsGolfCandidate.S2795.PairLastNum
set_option debug.skipKernelTC true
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
noncomputable def ls (a : ℕ) : ℕ := nth 0 [0, 18, 6, 4, 3, 2, 2, 2] a
def TA : List ℕ := [0, 139479380434912032537903185 * 2 ^ 44 * (2 ^ 250) ^ 18, 6953506356230165085991069972 * 2 ^ 44 * (2 ^ 250) ^ 6, 16658892064718176530233700251 * 2 ^ 44 * (2 ^ 250) ^ 4, 25133773766912660085140059649 * 2 ^ 44 * (2 ^ 250) ^ 3,
  32170748976347957640283000943 * 2 ^ 44 * (2 ^ 250) ^ 2, 37954862989522774491407143478 * 2 ^ 44 * (2 ^ 250) ^ 2, 42706373653688958125492685755 * 2 ^ 44 * (2 ^ 250) ^ 2, 2 ^ 140]
def TB : List ℕ := [0, 247231807783327952002403 * 2 ^ 69 * (2 ^ 275) ^ 18, 986118116261673110252834331 * 2 ^ 69 * (2 ^ 275) ^ 6, 4535796263724582038520914355 * 2 ^ 69 * (2 ^ 275) ^ 4, 9498243850359473084982839346 * 2 ^ 69 * (2 ^ 275) ^ 3,
  14860842727332807357583065014 * 2 ^ 69 * (2 ^ 275) ^ 2, 20063123989442841300513573274 * 2 ^ 69 * (2 ^ 275) ^ 2, 24854903889573366068617532986 * 2 ^ 69 * (2 ^ 275) ^ 2, 2 ^ 165]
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
end
variable {μ : Mo2} {q : ℕ}
noncomputable def itM (μ : Mo2) (q j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ := itU 50 (50 + μ.p) 11 q (kd μ.W0 μ.K) (fun c => slot μ.W0 (nth 0 μ.T c)) j
def At2 (μ : Mo2) (q j : ℕ) (V : List (List (List ℕ))) : Prop := Rep q V fun c b h => pack μ.W0 (50 + μ.p) (itM μ q j c b h)
noncomputable def midP (μ : Mo2) (q n : ℕ) (V : List (List (List ℕ))) (k : List (List (List ℕ)) → ℕ) : ℕ :=
  force (Nat.pow 2 (Nat.mul μ.W0 50)) fun X => force (Nat.pow 2 (Nat.add (Nat.mul 3 q) 24)) fun sh =>
  force (Nat.mul (P512.ones μ.W0 (Nat.add 50 μ.p)) (Nat.sub sh 1)) fun rn =>
  force (Nat.mul (P512.ones μ.W0 (Nat.add 50 μ.p)) (Nat.sub (Nat.pow 2 (Nat.sub μ.W0 (Nat.add (Nat.mul 3 q) 24))) 1)) fun ms =>
  force (Nat.sub (Nat.pow 2 μ.W0) 1) fun B => force2 (binL q) fun bins => force3 V fun V =>
  iterK k q bins (Nat.rec (P512.rdA X rn sh ms) (fun _ _ => P512.rdB X B rn sh ms) μ.p) μ.K n V
noncomputable def cv (W W0 q n : ℕ) (V : List (List (List ℕ))) (k : List (List (List ℕ)) → ℕ) : ℕ := force (Nat.sub (Nat.pow 2 W0) 1) fun M =>
  force3 (tb (c9 q) fun c => tb (Nat.succ (Nat.sub q c)) fun b => tb (Nat.succ (Nat.sub (Nat.sub q c) b)) fun h => conv W W0 M n (nth 0 (nth [] (nth [] V c) b) h)) k
noncomputable def U2G (μ : Mo2) (q c b h i : ℕ) : ℕ := if c ≤ 8 ∧ c + b + h ≤ q then itM μ q 12 c b h i else 0
def At1 (μ : Mo2) (q : ℕ) (V : List (List (List ℕ))) : Prop := ∃ U : ℕ → ℕ → ℕ → ℕ → ℕ, RepE q V (fun c b h => pkD μ.W (50 + μ.p) (U c b h)) ∧ (∀ c b h, ∑ i ∈ range (50 + μ.p), U c b h i ≤ 2 * mN (50 + μ.p) μ.E 12 + (50 + μ.p)) ∧
  ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = q → Bd1 I ls μ.L scQ (μ.p + 1) 50 (50 + μ.p) μ.E 12 U
def At2w (μ : Mo2) (q : ℕ) (V : List (List (List ℕ))) : Prop := RepE q V fun c b h => pkD μ.W (50 + μ.p) (U2G μ q c b h)
noncomputable def midW (μ : Mo2) (q n : ℕ) (V : List (List (List ℕ))) (k : List (List (List ℕ)) → ℕ) : ℕ := midP μ q n V fun V => cv μ.W μ.W0 q (Nat.add 50 μ.p) V k
def Goal0 (μ : Mo2) (q : ℕ) (R : List (List (List ℕ))) : Prop := ∀ {ng g n2 n3 lo cn : ℕ}, NG ng n2 n3 → g = 1 ∨ g = 2 → lo + cn ≤ 50 + μ.p → ∀ {P : ℕ → Prop}, (∀ z, P z → 50 + μ.p - lo - cn ≤ min z 50 ∧ min z 50 < 50 + μ.p - lo) →
  ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = q → MB I ls μ.L scQ (μ.p + 1) 12 ng g P ((fin μ.W q (g - 1) n2 n3 lo cn R : ℕ) / ((ng : ℚ) ^ q * 2 ^ μ.E))
end P512E

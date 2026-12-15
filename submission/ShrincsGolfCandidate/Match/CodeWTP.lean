import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.Match.CodeWTB
import ShrincsGolfCandidate.Match.CodeWTC
import Lean.Elab.Term
import ShrincsGolfCandidate.S2795.PathMidGen
import ShrincsGolfCandidate.Match.CodeWTA

/-! Inlined from `ShrincsGolfCandidate.Match.CodeWPathG` (entry-count cut, TOP-C). -/
section
/-! # Weighted middle code: generator of the local path tables (`CodeWPathG.lean`). Only what depends on the code; the rest is used from `S2795`. -/
/-! ### `S2795/PathMidGen.lean` -/
section
/-! # Local tables of the middle rounds as numerals, computed while a file is elaborated (`PathMidGen.lean`)

Nothing here is trusted: `lawC` and `Kchk` check the tables in the kernel. -/
open Lean
namespace PWE
open P512E hiding Bd0 Bd1 MB S0 S1 S2 Th1 X0 X1 X1_nn X2 X2_nn bd0_ok bd1_ok midE midZ run0_ok run1_ok start_ok
open P512L hiding TT ckT cka gt lawC own pb pt pts sT
open PWL
open ShrincsGolfCandidate.M167_2832.SplitLocal
/-- Exact numerators of `lawC` at load 28, `70000` bits for each own load `a < 8` and foreign load `b ≤ 28`. -/
noncomputable def midZ (m W : ℕ) : ℕ := fN (Nat.pow 2 W) fun B => fN (Nat.pow B 12) fun Y => f3 (mp (mp (mp (gt m B))) TT) fun G =>
  f2 (pts G Y) fun L => f3 (tab 8 fun S => fil S L) fun LL => f2 (P512L.own LL 1) fun AP => f2 (P512L.own LL 2) fun AN =>
  f2 (frn 28 Y) fun F => pk2 28 70000 (tab 8 fun a => tab 29 fun b => Nat.sub (zp AP F a b) (zp AN F a b))
/-- `[s][a][x]`: the law in 12 slots of `WK` bits, rounded up at `2 ^ 24`; row 8 is binomial. -/
def midE (m W WK Z : ℕ) : Expr := Id.run do
  let nat := mkConst ``Nat
  let mut K := #[]
  for s in [0:29] do
    let mut R := #[]
    for a in [0:min s 8 + 1] do
      let z := (Z >>> (70000 * (29 * a + (s - a)))) % 2 ^ 70000
      let d := 255 ^ (m + a)
      R := R.push (lsE nat ((List.range (s + 1)).map fun x => mkRawNatLit (if a = 8 then Nat.choose s x * 7 ^ (s - x) * 2 ^ 24 else if a + x = 0 then 0 else
        (List.range 12).foldl (fun n e => n + (((z >>> (W * (12 * x + e))) % 2 ^ W * 2 ^ 24 + d - 1) / d) <<< (WK * e)) 0)))
    K := K.push (lsE (ltE nat) R.toList)
  return lsE (ltE (ltE nat)) K.toList
end PWE
open Lean in
open Elab in
open Term in
/-- `midKW% m W WK`: the local table for moment `m`. -/
elab "midKW%" m:num W:num WK:num : term => do
  let .ok (.lit (.natVal N)) := Kernel.whnf (← getEnv) {} (mkApp2 (Lean.mkConst ``PWE.midZ) (mkRawNatLit m.getNat) (mkRawNatLit W.getNat)) | throwError "no numeral"
  return PWE.midE m.getNat W.getNat WK.getNat N
end
end

set_option Elab.async false
/-! # Weighted middle code: paths (`CodeWTP.lean`). Only what depends on the code; the rest is used from `S2795`. -/
/-! ### `S2795/PathMidK.lean` -/
section
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
namespace PWE
open P512E hiding At1 Bd0 Bd1 Goal0 KA KB Ld MB MB.mono MOK MOK.L0 MOK.hp MOK.last MOK.law MOK.m0 MOK.m1 MOK.mk MOK.mm MOK.ms MOK.r8 MOK.sh MOK.tc MOK.top MOK.w0 MOK.wd S0 S1 S2 Th1 U2_mass X0 X1 X1_nn X2 X2_nn at2_0 bd0_ok bd1_ok cL_01 cv_ok ld0 ld1 ld2 mA mB midE midW_lit midW_ok midZ mid_lit mid_ok r0_ok r12_01 r1_lit r1_ok run0_ok run1_ok start_ok TA TB lastT
noncomputable def KA : List (List (List ℕ)) := midKW% 1 160 250
noncomputable def KB : List (List (List ℕ)) := midKW% 2 160 275
end PWE
end

/-! ### `S2795/PathMidC.lean` -/
section
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
namespace PWE
open P512E hiding At1 Bd0 Bd1 Goal0 KA KB Ld MB MB.mono MOK MOK.L0 MOK.hp MOK.last MOK.law MOK.m0 MOK.m1 MOK.mk MOK.mm MOK.ms MOK.r8 MOK.sh MOK.tc MOK.top MOK.w0 MOK.wd S0 S1 S2 Th1 U2_mass X0 X1 X1_nn X2 X2_nn at2_0 bd0_ok bd1_ok cL_01 cv_ok ld0 ld1 ld2 mA mB midE midW_lit midW_ok midZ mid_lit mid_ok r0_ok r12_01 r1_lit r1_ok run0_ok run1_ok start_ok TA TB lastT
theorem lcA : PWL.lawC 1 160 250 28 KA = true := by decide +kernel
theorem lcB : PWL.lawC 2 160 275 28 KB = true := by decide +kernel
theorem kcA : P512S.Kchk 28 250 11 KA = true := by decide +kernel
theorem kcB : P512S.Kchk 28 275 11 KB = true := by decide +kernel
end PWE
end

/-! ### `S2795/PathMid.lean` -/
section
/-! # From the last round to the start sums, with checkpoints (`PathMid.lean`)

`At2 j V`: the literal `V` is the program's table after `j` middle rounds. `At1 V`: the same after round 1, with its meaning. `fin_ok`: the start sums bound the model. -/
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
namespace PWE
open P512E hiding At1 Bd0 Bd1 Goal0 KA KB Ld MB MB.mono MOK MOK.L0 MOK.hp MOK.last MOK.law MOK.m0 MOK.m1 MOK.mk MOK.mm MOK.ms MOK.r8 MOK.sh MOK.tc MOK.top MOK.w0 MOK.wd S0 S1 S2 Th1 U2_mass X0 X1 X1_nn X2 X2_nn at2_0 bd0_ok bd1_ok cL_01 cv_ok ld0 ld1 ld2 mA mB midE midW_lit midW_ok midZ mid_lit mid_ok r0_ok r12_01 r1_lit r1_ok run0_ok run1_ok start_ok TA TB lastT
set_option linter.unusedSectionVars false
open Finset
open ShrincsGolfCandidate.M167_2832.SplitFast (force force_eq force1 force1_eq force2 force2_eq nth mp mp_eq nth_map cond_ble)
open ShrincsGolfCandidate.M167_2832.SplitRun (force3)
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_congr)
open P512 (binL init)
open P512S (rl rl_congr force3_eq at3 slot slot_pack itU Rep Shape MassK Row8 kd iterK iterK_eq rdP mN mass_itU kchk_ok tchk_ok Tchk Mchk init_rep)
open PWS (LawOK Bd rounds_ok scQ scQ_ok law_ok)

/-! ### The last round -/
def TA : List ℕ := [0, 194034369556272137820405600 * 2 ^ 44 * (2 ^ 250) ^ 18, 6309818577375794017668251584 * 2 ^ 44 * (2 ^ 250) ^ 6, 16179847769405319579221911941 * 2 ^ 44 * (2 ^ 250) ^ 4, 24826317940631321871688007610 * 2 ^ 44 * (2 ^ 250) ^ 3, 31967673613796401124708109123 * 2 ^ 44 * (2 ^ 250) ^ 2, 37811859158259341282955128948 * 2 ^ 44 * (2 ^ 250) ^ 2, 42599369521724364301597745343 * 2 ^ 44 * (2 ^ 250) ^ 2, 2 ^ 140]
def TB : List ℕ := [0, 529477848405932373496444 * 2 ^ 69 * (2 ^ 275) ^ 18, 776350702514240218458688861 * 2 ^ 69 * (2 ^ 275) ^ 6, 4303207811558760967752861745 * 2 ^ 69 * (2 ^ 275) ^ 4, 9307877857150768383689174493 * 2 ^ 69 * (2 ^ 275) ^ 3, 14710791492572794941317241213 * 2 ^ 69 * (2 ^ 275) ^ 2, 19941971114301599127018063588 * 2 ^ 69 * (2 ^ 275) ^ 2, 24754408099880462670425349643 * 2 ^ 69 * (2 ^ 275) ^ 2, 2 ^ 165]
theorem lastT : ∀ a : Fin 8, nth 0 PWL.lu a.val * 2 ^ 44 ≤ slot 250 (nth 0 TA a.val) (ls a.val) ∧ nth 0 PWL.lv a.val * 2 ^ 69 ≤ slot 275 (nth 0 TB a.val) (ls a.val) := by decide +kernel
noncomputable def mA : Mo2 := ⟨0, 250, 288, 146, 140, KA, TA, PWL.r1⟩
noncomputable def mB : Mo2 := ⟨1, 275, 313, 171, 165, KB, TB, PWL.r2⟩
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
open P512L hiding HH S1 S2 SH SS TT TbOk U0 U0_le U1 U1_le U2 U2_le bN cA cH cL cL_eq cL_real cS ckT cka cnt cnt_A cnt_H cnt_S conv covLast_iff dg dg_spec eA_eq eH_eq eS_eq gt lastP lastP_diff lastP_same lawC lst lst_dig lst_leaf mean_far mean_n mean_sib mean_sq meetL meet_iff nQ nQ_c0 nQ_full nQ_row nQ_sum nU nU_far nU_sib nU_z np np_ok num28 num_ok own ownT ownT_child owner_lt pb pt pts r1 r1_eq r1_nn r2 sA_ok sH_ok sS_ok sT sum_if t1 t2 t3 tN tNQ tN_U u0 u0_le u1 u1_le u2 u2_le u_sib w14 NP SigL eA eH eS ex3 lu lv mean3 mean_all mean_ind mean_prod mean_two npC numC num_ck
open PWL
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

theorem okA : MOK mA := by
  obtain ⟨a, b, c, d⟩ := kchk_ok kcA
  exact ⟨by decide, a, b, c, d, law_ok (m := 1) scQ_ok le_rfl (by norm_num) lcA, by change Tchk 250 50 140 TA = true; decide +kernel, fun a => (r12_01 a).1.1,
    fun a ha _ => last_of (d := 44) rfl (fun a => (r12_01 a).1.2) (fun a ha => (PWL.num28 ha).1) (fun a => (lastT a).1) (by decide +kernel) a ha, fun q hq => wA hq, by change (2 ^ 14 + 1) * 2 ^ (3 * 28 + 10) * mN 50 140 12 + 2 ^ (3 * 28 + 24) < 2 ^ 250; decide +kernel,
    by change 2 ^ (4 * 28 + 33) * (2 * mN 50 140 12 + 50) + 2 ^ (4 * 28 + 32) < 2 ^ 288; decide +kernel, by change 2 * (2 * mN 50 140 12 + 50) + 50 < 2 ^ 288 - 1; decide +kernel, by decide⟩
theorem okB : MOK mB := by
  obtain ⟨a, b, c, d⟩ := kchk_ok kcB
  exact ⟨by decide, a, b, c, d, law_ok (m := 2) scQ_ok one_le_two (by norm_num) lcB, by change Tchk 275 51 165 TB = true; decide +kernel, fun a => (r12_01 a).2.1,
    fun a ha _ => last_of (d := 69) rfl (fun a => (r12_01 a).2.2) (fun a ha => (PWL.num28 ha).2) (fun a => (lastT a).2) (by decide +kernel) a ha, fun q hq => wB hq, by change (2 ^ 14 + 1) * 2 ^ (3 * 28 + 10) * mN 51 165 12 + 2 ^ (3 * 28 + 24) < 2 ^ 275; decide +kernel,
    by change 2 ^ (4 * 28 + 33) * (2 * mN 51 165 12 + 51) + 2 ^ (4 * 28 + 32) < 2 ^ 313; decide +kernel, by change 2 * (2 * mN 51 165 12 + 51) + 51 < 2 ^ 313 - 1; decide +kernel, by decide⟩

/-! ### Middle rounds -/
variable {μ : Mo2} {q : ℕ}

theorem at2_0 (H : MOK μ) : At2 μ q 0 (init q μ.T) := fun c hc hcq => by
  rw [init_rep q μ.T c hc hcq]
  exact rl_congr rfl fun b _ => rl_congr rfl fun h _ => (tchk_ok H.tc c).1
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
theorem midW_ok (H : MOK μ) (hq : q ≤ 28) {j n : ℕ} (hj : j + n = 12) {V : List (List (List ℕ))} (hV : At2 μ q j V) : ∃ V', At2w μ q V' ∧ ∀ k, midW μ q n V k = k V' := by
  obtain ⟨V', a, b⟩ := mid_ok H hq (n := n) hj.le hV
  rw [hj] at a
  obtain ⟨V1, c, d⟩ := cv_ok H hq a
  exact ⟨V1, d, fun k => (b _).trans (c k)⟩
theorem midW_lit (H : MOK μ) (hq : q ≤ 28) {j n : ℕ} (hj : j + n = 12) {V C : List (List (List ℕ))} (hV : At2 μ q j V) (h : midW μ q n V (fun R => bN (eq3 R C)) = 1) : At2w μ q C := by
  obtain ⟨V', a, b⟩ := midW_ok H hq hj hV
  rw [b] at h
  rwa [eq3_ok (bN_ok h)] at a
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
end PWE
end

/-! ### `S2795/PathReal.lean` -/
section
/-! # Covered share of a path, round by round (`PathReal.lean`)

`rs r`: share of the words of round `r` that the signatures `H` cover, for a target with owner `o` and leaf `l`. `pathCov_eq`: `pathCov` is the product of the rounds. -/
set_option maxRecDepth 100000
namespace PWF
open P512E hiding At1 Bd0 Bd1 Goal0 KA KB Ld MB MB.mono MOK MOK.L0 MOK.hp MOK.last MOK.law MOK.m0 MOK.m1 MOK.mk MOK.mm MOK.ms MOK.r8 MOK.sh MOK.tc MOK.top MOK.w0 MOK.wd S0 S1 S2 Th1 U2_mass X0 X1 X1_nn X2 X2_nn at2_0 bd0_ok bd1_ok cL_01 cn8 cv_ok ind_all ld0 ld1 ld2 mA mB midE midW_lit midW_ok midZ mid_lit mid_ok own1 ownT r0_ok r12_01 r1_lit r1_ok run0_ok run1_ok start_ok TA TB lastT
open PWE
set_option linter.unusedSectionVars false
open Finset
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_congr umean_mul_right umean_mul_left umean_nonneg umean_prod umean_equiv)
open ShrincsGolfCandidate.CodeW (Choice owner roundL roundN digitsOf child coveredAt coveredD coveredLast opened meets pathCov ofPath)
open ShrincsGolfCandidate.CodeW.Mean (dgt owner_lt leaf_lt owner_succ leaf_eq digit_eq)
open P512S (Owner Leaf agree ownM clG clA shift)
open PWS (Wd dig covZ frZ frc)
open P512L (ownT ownT_inj)
open PWL (ownT_child)

/-! ### Words -/
def W0 (k : Fin 255) : Om0 := k
def W1 (k : Fin 255) : Om1 := k
def W2 (k : Fin 255) : Wd := k
theorem W0_dg : ∀ k j, dg0 (W0 k) j = dgt 0 k j := by decide +kernel
theorem W1_dg : ∀ k j, dg1 (W1 k) j = dgt 1 k j := by decide +kernel
theorem W2_dg : ∀ k j, dig (W2 k) j = dgt 2 k j := by decide +kernel
theorem W0_inj : Function.Injective W0 := fun _ _ h => h
theorem W1_inj : Function.Injective W1 := fun _ _ h => h
theorem W2_inj : Function.Injective W2 := fun _ _ h => h
theorem W0_bij : Function.Bijective W0 := Function.bijective_id
theorem W1_bij : Function.Bijective W1 := Function.bijective_id
theorem W2_bij : Function.Bijective W2 := Function.bijective_id
theorem mid_r {r : ℕ} (h : 2 ≤ r) (h' : r < 14) : roundL r = 3 ∧ roundN r = 255 ∧ ∀ k d, dgt r k d = dgt 2 k d := by
  have c : ShrincsGolfCandidate.CodeW.caps r = ShrincsGolfCandidate.CodeW.caps 2 ∧ ShrincsGolfCandidate.CodeW.roundE r = ShrincsGolfCandidate.CodeW.roundE 2 ∧ ShrincsGolfCandidate.CodeW.roundWt r = ShrincsGolfCandidate.CodeW.roundWt 2 := by
    unfold ShrincsGolfCandidate.CodeW.caps ShrincsGolfCandidate.CodeW.roundE ShrincsGolfCandidate.CodeW.roundWt
    simp only [if_neg (show ¬ r = 0 by omega), if_neg (show ¬ r = 1 by omega), if_neg (show ¬ r < 2 by omega), if_pos h']; exact ⟨rfl, rfl, rfl⟩
  refine ⟨by unfold roundL; rw [if_neg (by omega), if_pos h'], rfl, fun k d => ?_⟩
  unfold dgt digitsOf ShrincsGolfCandidate.CodeW.words; rw [c.1, c.2.1, c.2.2]

section
attribute [local instance 10] Classical.propDecidable
variable {I : Type} [Fintype I] [DecidableEq I]

/-! ### One round in numbers -/
/-- Round `r < 14` covers word `k` of a target with owner `o` and leaf `l`; `p`, `lf`, `dv`: owners, leaves, digits of the signatures. -/
def Cn (L o l : ℕ) (p lf : I → ℕ) (dv : I → ℕ → ℕ) (dk : ℕ → ℕ) : Prop :=
  (∀ d < L, (∃ i, p i = o ∧ ShrincsGolfCandidate.CodeW.agr L d l (lf i) ∧ (¬ ShrincsGolfCandidate.CodeW.agr L (d + 1) l (lf i) ∨ dk d ≤ dv i d)) ∨
    ∀ x < 2 ^ L, ShrincsGolfCandidate.CodeW.agr L d l x → ¬ ShrincsGolfCandidate.CodeW.agr L (d + 1) l x → ∃ i, (p i * 2 ^ L + lf i) % 512 = (o * 2 ^ L + x) % 512) ∧
  ((∃ i, p i = o) ∨ ∃ i, (p i * 2 ^ L + lf i) % 512 = (o * 2 ^ L + l) % 512)

theorem cn16 {Om : Type} [Fintype Om] (dg : Om → Fin 4 → ℕ) (p : I → ℕ) (o : ℕ) (l : L16) (r : I → L16) (v : I → Om) (w : Om) (dv : I → ℕ → ℕ) (dk : ℕ → ℕ) (h1 : ∀ i (j : Fin 4), dg (v i) j = dv i j) (h2 : ∀ j : Fin 4, dg w j = dk j) :
    cov4 dg (oM p o) l (fun i => r i.val) (fun i => v i.val.val) w ↔ Cn 4 o l p (fun i => (r i).val) dv dk := by
  have op : ∀ x : L16, (∃ i : cm 32 p o, r i.val = x) ↔ ∃ i, (p i * 2 ^ 4 + (r i).val) % 512 = (o * 2 ^ 4 + x.val) % 512 := fun x => by
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      have : p i % 32 = o % 32 := (mem_filter.mp hi).2
      exact ⟨i, by dsimp only; omega⟩
    · rintro ⟨i, hi⟩
      have a := (r i).isLt; have b := x.isLt
      exact ⟨⟨i, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩, Fin.ext (by dsimp only; omega)⟩
  have ow : ∀ P : I → Prop, (∃ i : oM p o, P i.val.val) ↔ ∃ i, p i = o ∧ P i := fun P => by
    constructor
    · rintro ⟨⟨⟨i, hi⟩, hm⟩, h⟩; exact ⟨i, (mem_filter.mp hm).2, h⟩
    · rintro ⟨i, e, h⟩; exact ⟨⟨⟨i, mem_filter.mpr ⟨mem_univ _, by rw [e]⟩⟩, mem_filter.mpr ⟨mem_univ _, e⟩⟩, h⟩
  unfold cov4 Cn
  refine and_congr ⟨fun h d hd => ?_, fun h j => ?_⟩ (or_congr ?_ (op l))
  · refine (h ⟨d, hd⟩).imp (fun a => ?_) fun a x hx e1 e2 => (op ⟨x, hx⟩).mp (a ⟨x, hx⟩ e1 e2)
    obtain ⟨i, e, a1, a2⟩ := (ow fun i => agr d l (r i) ∧ (¬ agr (d + 1) l (r i) ∨ dg w ⟨d, hd⟩ ≤ dg (v i) ⟨d, hd⟩)).mp a
    refine ⟨i, e, a1, a2.imp id fun a => ?_⟩
    rwa [h1, h2] at a
  · refine (h j.val j.isLt).imp (fun a => ?_) fun a x e1 e2 => (op x).mpr (a x.val x.isLt e1 e2)
    obtain ⟨i, e, a1, a2⟩ := a
    refine (ow fun i => agr j l (r i) ∧ (¬ agr (j + 1) l (r i) ∨ dg w j ≤ dg (v i) j)).mpr ⟨i, e, a1, a2.imp id fun a => ?_⟩
    rwa [h1, h2]
  · constructor
    · rintro ⟨i, hi⟩; exact ⟨i.val, (mem_filter.mp hi).2⟩
    · rintro ⟨i, e⟩; exact ⟨⟨i, mem_filter.mpr ⟨mem_univ _, by rw [e]⟩⟩, mem_filter.mpr ⟨mem_univ _, e⟩⟩

theorem cn8 (p : I → ℕ) (o : ℕ) (hp : ∀ i, p i < 512) (ho : o < 512) (l : Leaf) (r : I → Leaf) (v : I → Wd) (w : Wd) (dv : I → ℕ → ℕ) (dk : ℕ → ℕ) (h1 : ∀ i (j : Fin 3), dig (v i) j = dv i j) (h2 : ∀ j : Fin 3, dig w j = dk j) :
    covZ (ownM (fun i => ownT (p i)) (ownT o)) l (fun i => r i.val) (fun i => v i.val.val) w ↔ Cn 3 o l p (fun i => (r i).val) dv dk := by
  have g : ∀ a, (ownT a).2 = (ownT o).2 ↔ a % 64 = o % 64 := fun a => by unfold ownT; simp only [Prod.mk.injEq, Fin.mk.injEq]; omega
  have op : ∀ x : Leaf, (∃ i : clG (fun i => ownT (p i)) (ownT o), r i.val = x) ↔ ∃ i, (p i * 2 ^ 3 + (r i).val) % 512 = (o * 2 ^ 3 + x.val) % 512 := fun x => by
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      have := (g _).mp (mem_filter.mp hi).2
      exact ⟨i, by dsimp only; omega⟩
    · rintro ⟨i, hi⟩
      have a := (r i).isLt; have b := x.isLt
      exact ⟨⟨i, mem_filter.mpr ⟨mem_univ _, (g _).mpr (by omega)⟩⟩, Fin.ext (by dsimp only; omega)⟩
  have ow : ∀ P : I → Prop, (∃ i : ownM (fun i => ownT (p i)) (ownT o), P i.val.val) ↔ ∃ i, p i = o ∧ P i := fun P => by
    constructor
    · rintro ⟨⟨⟨i, hi⟩, hm⟩, h⟩; exact ⟨i, (ownT_inj (hp i) ho).mp (mem_filter.mp hm).2, h⟩
    · rintro ⟨i, e, h⟩; exact ⟨⟨⟨i, mem_filter.mpr ⟨mem_univ _, by beta_reduce; rw [e]⟩⟩, mem_filter.mpr ⟨mem_univ _, by beta_reduce; rw [e]⟩⟩, h⟩
  unfold covZ Cn
  refine and_congr ⟨fun h d hd => ?_, fun h j => ?_⟩ (or_congr ?_ (op l))
  · refine (h ⟨d, hd⟩).imp (fun a => ?_) fun a x hx e1 e2 => (op ⟨x, hx⟩).mp (a ⟨x, hx⟩ e1 e2)
    obtain ⟨i, e, a1, a2⟩ := (ow fun i => agree d l (r i) ∧ (¬ agree (d + 1) l (r i) ∨ dig w ⟨d, hd⟩ ≤ dig (v i) ⟨d, hd⟩)).mp a
    refine ⟨i, e, a1, a2.imp id fun a => ?_⟩
    rwa [h1, h2] at a
  · refine (h j.val j.isLt).imp (fun a => ?_) fun a x e1 e2 => (op x).mpr (a x.val x.isLt e1 e2)
    obtain ⟨i, e, a1, a2⟩ := a
    refine (ow fun i => agree j l (r i) ∧ (¬ agree (j + 1) l (r i) ∨ dig w j ≤ dig (v i) j)).mpr ⟨i, e, a1, a2.imp id fun a => ?_⟩
    rwa [h1, h2]
  · have := ow fun _ => True
    simp only [and_true] at this
    rw [← this]
    exact ⟨fun ⟨i, hi⟩ => ⟨⟨i, hi⟩, trivial⟩, fun ⟨i, _⟩ => ⟨i.val, i.2⟩⟩

/-- Real covered share of round `r < 14`. -/
noncomputable def rs (U : ℕ) (H : I → Choice) (o l r : ℕ) : ℚ := umean (Fin (roundN r)) fun k => if Cn (roundL r) o l (fun i => owner U (H i) r) (fun i => (H i).leaf r) (fun i d => (H i).digit r d) (dgt r k.val) then 1 else 0
theorem um_bij {A B : Type} [Fintype A] [Fintype B] {f : A → B} (hf : Function.Bijective f) (g : B → ℚ) : umean B g = umean A fun a => g (f a) := (umean_equiv (Equiv.ofBijective f hf) g).symm
theorem um_pi {n : ℕ} (A : Fin n → Type) [∀ r, Fintype (A r)] (f : ∀ r, A r → ℚ) : umean (∀ r, A r) (fun w => ∏ r, f r (w r)) = ∏ r, umean (A r) (f r) := by
  unfold umean; rw [← Fintype.prod_sum, Fintype.card_pi, Nat.cast_prod, prod_div_distrib]
theorem ind_all {n : ℕ} (P : Fin n → Prop) : (if ∀ r, P r then (1 : ℚ) else 0) = ∏ r, if P r then 1 else 0 := by
  by_cases h : ∀ r, P r
  · rw [if_pos h]; exact (prod_eq_one fun r _ => if_pos (h r)).symm
  · rw [if_neg h]; obtain ⟨r, hr⟩ := not_forall.mp h; exact (prod_eq_zero (mem_univ r) (if_neg hr)).symm

/-- Leaf and word of a signature in round 0, in round 1, in a middle round. -/
def lf16 (c : Choice) (r : ℕ) : L16 := Fin.ofNat 16 (c.leaf r)
def lf8 (c : Choice) (r : ℕ) : Leaf := Fin.ofNat 8 (c.leaf r)
def wd0 (c : Choice) : Om0 := W0 (c.wd 0)
def wd1 (c : Choice) : Om1 := W1 (c.wd 1)
def wd2 (c : Choice) (r : ℕ) : Wd := if h : 2 ≤ r ∧ r < 14 then W2 (Fin.cast (mid_r h.1 h.2).2.1 (c.wd ⟨r, by omega⟩)) else W2 0
theorem rs0 (U : ℕ) (H : I → Choice) (o : ℕ) (l : L16) : shr dg0 (fun i => owner U (H i) 0) o l (fun i => lf16 (H i) 0) (fun i => wd0 (H i)) = rs U H o l 0 := by
  have e : ∀ c : Choice, (lf16 c 0).val = c.leaf 0 := fun c => Nat.mod_eq_of_lt (leaf_lt c 0)
  unfold shr fr4 rs
  rw [um_bij W0_bij]
  refine umean_congr fun k => if_congr ?_ rfl rfl
  rw [cn16 dg0 _ o l (fun i => lf16 (H i) 0) (fun i => wd0 (H i)) (W0 k) (fun i d => (H i).digit 0 d) (dgt 0 k.val) (fun i j => (W0_dg _ j).trans (digit_eq (H i) 0 j).symm) fun j => W0_dg k j]
  simp only [e]; rfl
theorem rs1 (U : ℕ) (H : I → Choice) (o : ℕ) (l : L16) : shr dg1 (fun i => owner U (H i) 1) o l (fun i => lf16 (H i) 1) (fun i => wd1 (H i)) = rs U H o l 1 := by
  have e : ∀ c : Choice, (lf16 c 1).val = c.leaf 1 := fun c => Nat.mod_eq_of_lt (leaf_lt c 1)
  unfold shr fr4 rs
  rw [um_bij W1_bij]
  refine umean_congr fun k => if_congr ?_ rfl rfl
  rw [cn16 dg1 _ o l (fun i => lf16 (H i) 1) (fun i => wd1 (H i)) (W1 k) (fun i d => (H i).digit 1 d) (dgt 1 k.val) (fun i j => (W1_dg _ j).trans (digit_eq (H i) 1 j).symm) fun j => W1_dg k j]
  simp only [e]; rfl
theorem lf8_val {r : ℕ} (h : 2 ≤ r) (h' : r < 14) (c : Choice) : (lf8 c r).val = c.leaf r := by
  have := leaf_lt c r
  rw [(mid_r h h').1] at this
  exact Nat.mod_eq_of_lt this
theorem rs2 {U : ℕ} (hU : U = 16 ∨ U = 32 ∨ U = 64) (H : I → Choice) {o r : ℕ} (ho : o < 512) (h : 2 ≤ r) (h' : r < 14) (l : Leaf) : frc (fun i => ownT (owner U (H i) r)) (ownT o) l (fun i => lf8 (H i) r) (fun i => wd2 (H i) r) = rs U H o l r := by
  obtain ⟨a, b, c⟩ := mid_r h h'
  have e : ∀ x : Choice, (lf8 x r).val = x.leaf r := lf8_val h h'
  unfold frc frZ rs
  rw [um_bij W2_bij, um_bij (finCongr b).bijective]
  refine umean_congr fun k => if_congr ?_ rfl rfl
  rw [cn8 (fun i => owner U (H i) r) o (fun i => (owner_lt hU (H i)).2.2 r) ho l (fun i => lf8 (H i) r) (fun i => wd2 (H i) r) (W2 (finCongr b k)) (fun i d => (H i).digit r d) (dgt r k.val) (fun i j => ?_) fun j => ?_, a]
  · simp only [e]
  · unfold wd2; rw [dif_pos ⟨h, h'⟩, W2_dg]
    exact ((digit_eq (H i) ⟨r, by omega⟩ j).trans (c _ _)).symm
  · rw [W2_dg, c]; rfl

/-! ### All rounds -/
/-- Owner and leaf of a path, read from any target on it. -/
def pT {U : ℕ} [NeZero U] (p : ShrincsGolfCandidate.CodeW.Pth U) : Choice := ofPath p 0 fun _ => 0
theorem pT_leaf {U : ℕ} [NeZero U] (p : ShrincsGolfCandidate.CodeW.Pth U) (l w) {r : ℕ} (hr : r < 14) : (ofPath p l w).leaf r = (pT p).leaf r := by
  unfold pT Choice.leaf ofPath; simp only [dif_pos (show r < 15 by omega), dif_pos hr]
theorem pT_owner {U : ℕ} [NeZero U] (p : ShrincsGolfCandidate.CodeW.Pth U) (l w) : ∀ r ≤ 14, owner U (ofPath p l w) r = owner U (pT p) r
  | 0, _ => rfl
  | r + 1, h => by rw [owner_succ _ _ (by omega), owner_succ _ _ (by omega), pT_owner p l w r (by omega), pT_leaf p l w (by omega)]
/-- Share of the last round. -/
noncomputable def rL14 {U : ℕ} [NeZero U] (H : I → Choice) (p : ShrincsGolfCandidate.CodeW.Pth U) : ℚ := PWL.cL (fun i => ownT (owner U (H i) 14)) (ownT (owner U (pT p) 14)) fun i => PWL.lst (H i)

theorem pathCov_eq {U : ℕ} [NeZero U] (H : I → Choice) (p : ShrincsGolfCandidate.CodeW.Pth U) : pathCov U (Set.range H) p = (∏ r ∈ range 14, rs U H (owner U (pT p) r) ((pT p).leaf r) r) * rL14 H p := by
  -- one round
  have c : ∀ l (w : (r : Fin 15) → Fin (roundN r)), coveredD U (Set.range H) (ofPath p l w) ↔ ∀ r : Fin 15, if r.val < 14 then Cn (roundL r) (owner U (pT p) r) ((pT p).leaf r) (fun i => owner U (H i) r) (fun i => (H i).leaf r) (fun i d => (H i).digit r d) (dgt r (w r).val) else
      coveredLast U (Set.range H) (ofPath p l w) := fun l w => by
    have one : ∀ r : Fin 15, r.val < 14 → ((coveredAt U (Set.range H) (opened U (Set.range H)) (ofPath p l w) r ∧ (opened U (Set.range H) r (owner U (ofPath p l w) r) ∨ opened U (Set.range H) (r + 1) (owner U (ofPath p l w) (r + 1)))) ↔
        Cn (roundL r) (owner U (pT p) r) ((pT p).leaf r) (fun i => owner U (H i) r) (fun i => (H i).leaf r) (fun i d => (H i).digit r d) (dgt r (w r).val)) := fun r hr => by
      have d1 : ∀ d, (ofPath p l w).digit r d = dgt r (w r).val d := fun d => digit_eq _ r d
      unfold coveredAt opened meets Cn
      simp only [Set.exists_range_iff, d1, pT_leaf p l w hr, pT_owner p l w r hr.le, owner_succ _ _ (show r.val < 15 from r.isLt), child]
    constructor
    · intro h r
      split_ifs with hr
      · exact (one r hr).mp (h.1 r hr)
      · exact h.2
    · intro h
      refine ⟨fun r hr => (one ⟨r, by omega⟩ hr).mpr ?_, ?_⟩
      · have := h ⟨r, by omega⟩; rwa [if_pos hr] at this
      · have := h 14; rwa [if_neg (by decide)] at this
  set G : Fin 4 → (r : Fin 15) → Fin (roundN r) → ℚ := fun l r k => if (if r.val < 14 then Cn (roundL r) (owner U (pT p) r) ((pT p).leaf r) (fun i => owner U (H i) r) (fun i => (H i).leaf r) (fun i d => (H i).digit r d) (dgt r k.val) else
      ∀ d < 3, ∃ i, ownT (owner U (H i) 14) = ownT (owner U (pT p) 14) ∧ PWL.meetL d (l, Fin.ofNat 255 k.val) (PWL.lst (H i))) then 1 else 0 with hG
  have e1 : ∀ l (w : (r : Fin 15) → Fin (roundN r)), (if coveredD U (Set.range H) (ofPath p l w) then (1 : ℚ) else 0) = ∏ r, G l r (w r) := fun l w => by
    rw [if_congr (c l w) rfl rfl, ind_all]
    refine prod_congr rfl fun r _ => ?_
    simp only [hG]
    by_cases hr : r.val < 14
    · simp only [hr, if_true]
    · obtain rfl : r = 14 := Fin.ext (by have := r.isLt; change r.val = 14; omega)
      have l2 : PWL.lst (ofPath p l w) = (l, Fin.ofNat 255 (w 14).val) := Prod.ext (Fin.ext (Nat.mod_eq_of_lt l.isLt)) (Fin.ext (Nat.mod_eq_of_lt (w 14).isLt).symm)
      have h14 : ¬ (14 : Fin 15).val < 14 := by decide
      simp only [h14, if_false]
      refine if_congr ?_ rfl rfl
      rw [PWL.covLast_iff, l2, pT_owner p l w 14 le_rfl]
  have e2 : pathCov U (Set.range H) p = umean (Fin 4) fun l => umean ((r : Fin 15) → Fin (roundN r)) fun w => ∏ r, G l r (w r) := by
    refine Eq.trans ?_ (umean_prod (A := Fin 4) (B := (r : Fin 15) → Fin (roundN r)) fun x => ∏ r, G x.1 r (x.2 r))
    unfold pathCov ShrincsGolfCandidate.CodeW.umean umean
    refine congrArg (· / _) (sum_congr rfl fun x _ => ?_)
    refine Eq.trans ?_ (e1 x.1 x.2); congr
  rw [e2, umean_congr fun l => um_pi _ (G l)]
  simp only [Fin.prod_univ_castSucc (n := 14)]
  have e3 : ∀ l, ∏ r : Fin 14, umean (Fin (roundN r.castSucc)) (G l r.castSucc) = ∏ r ∈ range 14, rs U H (owner U (pT p) r) ((pT p).leaf r) r := fun l => by
    rw [← Fin.prod_univ_eq_prod_range (fun r => rs U H (owner U (pT p) r) ((pT p).leaf r) r) 14]
    refine prod_congr rfl fun r _ => ?_
    have hr : r.castSucc.val < 14 := r.isLt
    simp only [hG, hr, if_true]; rfl
  simp only [e3, umean_mul_left]
  refine congrArg _ ?_
  unfold rL14 PWL.cL
  rw [umean_prod]
  refine umean_congr fun l => ?_
  have h14 : ¬ (Fin.last 14).val < 14 := by decide
  simp only [hG, h14, if_false]
  refine umean_congr fun k => ?_
  have : Fin.ofNat 255 k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
  rw [this]; congr
end
end PWF
end

/-! ### `S2795/PathFin.lean` -/
section
/-! # One load: the kernel check (`PathFin.lean`) -/
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
namespace PWE
open P512E hiding At1 Bd0 Bd1 Goal0 KA KB Ld MB MB.mono MOK MOK.L0 MOK.hp MOK.last MOK.law MOK.m0 MOK.m1 MOK.mk MOK.mm MOK.ms MOK.r8 MOK.sh MOK.tc MOK.top MOK.w0 MOK.wd S0 S1 S2 Th1 U2_mass X0 X1 X1_nn X2 X2_nn at2_0 bd0_ok bd1_ok cL_01 cv_ok ld0 ld1 ld2 mA mB midE midW_lit midW_ok midZ mid_lit mid_ok r0_ok r12_01 r1_lit r1_ok run0_ok run1_ok start_ok TA TB lastT
open Finset
open PWS (scQ)
open ShrincsGolfCandidate.M167_2832.SplitFast (force force_eq force1 nth mp)

/-- **One load, one moment**: the three model bounds. -/
def Ld (μ : Mo2) (q t t' t'' h h' h'' : ℕ) : Prop := ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = q → MB I ls μ.L scQ (μ.p + 1) 12 16 1 (Pm μ.p t) ((h : ℚ) / 2 ^ μ.E) ∧
  MB I ls μ.L scQ (μ.p + 1) 12 32 1 (Pm μ.p t') ((h' : ℚ) / 2 ^ μ.E) ∧ MB I ls μ.L scQ (μ.p + 1) 12 32 2 (Pm μ.p t'') ((h'' : ℚ) / 2 ^ μ.E)
theorem MB.mono {I : Type} [Fintype I] [DecidableEq I] {ls : ℕ → ℕ} {L : ℕ → ℚ} {sc : ℚ → ℕ} {m k ng g : ℕ} {P : ℕ → Prop} {a b : ℚ} (h : MB I ls L sc m k ng g P a) (hab : a ≤ b) : MB I ls L sc m k ng g P b := fun tw te l0 l π => (h tw te l0 l π).trans hab

/-- From the table after round 1. -/
theorem ld1 {μ : Mo2} (H : MOK μ) {q t t' t'' h h' h'' : ℕ} (hq : q ≤ 28) (ht : t ≤ 50 ∧ t' ≤ 50 ∧ t'' ≤ 50) {V P N : List (List (List ℕ))} (hV : At1 μ q V) (hO : O0 (μ.p + 1) μ.W 0 = P ∧ O0 (μ.p + 1) μ.W 1 = N)
    (c : run0 μ.p μ.W μ.Pw 50 q P N V (P512E.cmp μ q t t' t'' h h' h'') = 1) : Ld μ q t t' t'' h h' h'' := by
  obtain ⟨R, a, b⟩ := r0_ok H hq hV hO
  rw [b] at c
  unfold P512E.cmp at c
  rw [force_eq, force_eq] at c
  intro I _ _ hI
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp H.hp with h0 | h0
  · rw [show Nat.ble μ.p 0 = true by rw [h0]; rfl, cond_true] at c
    obtain ⟨c1, c2, c3⟩ := c3 c
    have hp : ∀ t ≤ 50, ∀ z, Pm μ.p t z → 50 + μ.p - (50 - t) - t ≤ min z 50 ∧ min z 50 < 50 + μ.p - (50 - t) := fun t ht z hz => by unfold Pm at hz; rw [if_pos h0] at hz; omega
    exact ⟨(a ng16 (Or.inl rfl) (by omega) (hp t ht.1) hI).mono (dv (by norm_num) (Nat.le_of_ble_eq_true c1)), (a ng32 (Or.inl rfl) (by omega) (hp t' ht.2.1) hI).mono (dv (by norm_num) (Nat.le_of_ble_eq_true c2)),
      (a ng32 (Or.inr rfl) (by omega) (hp t'' ht.2.2) hI).mono (dv (by norm_num) (Nat.le_of_ble_eq_true c3))⟩
  · rw [show Nat.ble μ.p 0 = false by rw [h0]; rfl, cond_false] at c
    obtain ⟨c1, c2, c3⟩ := c3 c
    have hp : ∀ t ≤ 50, ∀ z, Pm μ.p t z → 50 + μ.p - 0 - (51 - t) ≤ min z 50 ∧ min z 50 < 50 + μ.p - 0 := fun t ht z hz => by unfold Pm at hz; rw [if_neg (by omega)] at hz; omega
    exact ⟨(a ng16 (Or.inl rfl) (by omega) (hp t ht.1) hI).mono (dv (by norm_num) (Nat.le_of_ble_eq_true c1)), (a ng32 (Or.inl rfl) (by omega) (hp t' ht.2.1) hI).mono (dv (by norm_num) (Nat.le_of_ble_eq_true c2)),
      (a ng32 (Or.inr rfl) (by omega) (hp t'' ht.2.2) hI).mono (dv (by norm_num) (Nat.le_of_ble_eq_true c3))⟩
/-- From the table after the middle rounds. -/
theorem ld2 {μ : Mo2} (H : MOK μ) {q t t' t'' h h' h'' : ℕ} (hq : q ≤ 28) (ht : t ≤ 50 ∧ t' ≤ 50 ∧ t'' ≤ 50) {V P N P' N' : List (List (List ℕ))} (hV : At2w μ q V) (hO' : O1 (μ.p + 1) μ.W 0 = P' ∧ O1 (μ.p + 1) μ.W 1 = N') (hO : O0 (μ.p + 1) μ.W 0 = P ∧ O0 (μ.p + 1) μ.W 1 = N)
    (c : run1 μ.p μ.W μ.Pw 50 q P' N' V (fun V => run0 μ.p μ.W μ.Pw 50 q P N V (P512E.cmp μ q t t' t'' h h' h'')) = 1) : Ld μ q t t' t'' h h' h'' := by
  obtain ⟨V', a, b⟩ := r1_ok H hq hV
  rw [hO'.1, hO'.2] at b
  rw [b] at c
  exact ld1 H hq ht a hO c
/-- In one piece. -/
theorem ld0 {μ : Mo2} (H : MOK μ) {q t t' t'' h h' h'' : ℕ} (hq : q ≤ 28) (ht : t ≤ 50 ∧ t' ≤ 50 ∧ t'' ≤ 50) {P N P' N' : List (List (List ℕ))} (hO' : O1 (μ.p + 1) μ.W 0 = P' ∧ O1 (μ.p + 1) μ.W 1 = N') (hO : O0 (μ.p + 1) μ.W 0 = P ∧ O0 (μ.p + 1) μ.W 1 = N)
    (c : midW μ q 12 (P512.init q μ.T) (fun V => run1 μ.p μ.W μ.Pw 50 q P' N' V fun V => run0 μ.p μ.W μ.Pw 50 q P N V (P512E.cmp μ q t t' t'' h h' h'')) = 1) : Ld μ q t t' t'' h h' h'' := by
  obtain ⟨V, a, b⟩ := midW_ok H hq (j := 0) (n := 12) rfl (at2_0 H)
  rw [b] at c
  exact ld2 H hq ht a hO' hO c
end PWE
end

/-! ### `S2795/PathLink.lean` -/
section
/-! # From the model to `PathLe` (`PathLink.lean`) -/
set_option maxRecDepth 100000
namespace PWF
set_option linter.unusedSectionVars false
open P512E hiding At1 Bd0 Bd1 Goal0 KA KB Ld MB MB.mono MOK MOK.L0 MOK.hp MOK.last MOK.law MOK.m0 MOK.m1 MOK.mk MOK.mm MOK.ms MOK.r8 MOK.sh MOK.tc MOK.top MOK.w0 MOK.wd S0 S1 S2 Th1 U2_mass X0 X1 X1_nn X2 X2_nn at2_0 bd0_ok bd1_ok cL_01 cn8 cv_ok ind_all ld0 ld1 ld2 mA mB midE midW_lit midW_ok midZ mid_lit mid_ok own1 ownT r0_ok r12_01 r1_lit r1_ok run0_ok run1_ok start_ok TA TB lastT
open PWE
open Finset
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_congr umean_mul_right umean_mul_left umean_nonneg umean_prod umean_equiv)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm funProdEquiv)
open ShrincsGolfCandidate.CodeW (Choice owner roundL roundN child pathCov ofPath PathLe card_choice)
open ShrincsGolfCandidate.CodeW.Mean (dgt owner_lt leaf_lt owner_succ leaf_eq digit_eq)
open P512S (Owner Leaf clA shift sA)
open PWS (Wd Tape pre load frc scQ instTape)
open P512L (ownT ownT_inj)
open PWL (ownT_child SigL cL lst)

section
attribute [local instance 10] Classical.propDecidable
variable {I : Type} [Fintype I] [DecidableEq I]

/-! ### Middle rounds of a choice -/
def tp : (k r : ℕ) → Choice → Tape k
  | 0, _, _ => ()
  | k + 1, r, c => ((lf8 c r, wd2 c r), tp k (r + 1) c)
def tpP : (k r : ℕ) → Choice → P512S.Pth k
  | 0, _, _ => ()
  | k + 1, r, c => (lf8 c r, tpP k (r + 1) c)
/-- Owner after `k` middle rounds. -/
def endO : (k : ℕ) → Owner → Tape k → Owner
  | 0, o, _ => o
  | k + 1, o, h => endO k (shift o h.1.1) h.2
def endP : (k : ℕ) → Owner → P512S.Pth k → Owner
  | 0, o, _ => o
  | k + 1, o, l => endP k (shift o l.1) l.2
theorem load_end : ∀ (k : ℕ) (p : I → Owner) (t : Owner) (l : P512S.Pth k) (h : I → Tape k), load k p t l h = (clA (fun i => endO k (p i) (h i)) (endP k t l)).card
  | 0, _, _, _, _ => rfl
  | k + 1, p, t, l, h => load_end k (fun i => shift (p i) (h i).1.1) (shift t l.1) l.2 fun i => (h i).2
theorem own_step (U : ℕ) (c : Choice) {r : ℕ} (h : 2 ≤ r) (h' : r < 14) : shift (ownT (owner U c r)) (lf8 c r) = ownT (owner U c (r + 1)) := by
  rw [← ownT_child h h', lf8_val h h', owner_succ U c (by omega)]; rfl
theorem end_real (U : ℕ) (c : Choice) : ∀ (k r : ℕ), 2 ≤ r → r + k = 14 → endO k (ownT (owner U c r)) (tp k r c) = ownT (owner U c 14) ∧ endP k (ownT (owner U c r)) (tpP k r c) = ownT (owner U c 14)
  | 0, r, _, h => by rw [add_zero] at h; subst h; exact ⟨rfl, rfl⟩
  | k + 1, r, h2, h => by
    have := end_real U c k (r + 1) (by omega) (by omega)
    rw [← own_step U c h2 (by omega)] at this
    exact this
theorem pre_real {U : ℕ} (hU : U = 16 ∨ U = 32 ∨ U = 64) (H : I → Choice) (T : Choice) : ∀ (k r : ℕ), 2 ≤ r → r + k = 14 →
    pre k (fun i => ownT (owner U (H i) r)) (ownT (owner U T r)) (tpP k r T) (fun i => tp k r (H i)) = ∏ j ∈ range k, rs U H (owner U T (r + j)) (T.leaf (r + j)) (r + j)
  | 0, _, _, _ => rfl
  | k + 1, r, h2, h => by
    have ih := pre_real hU H T k (r + 1) (by omega) (by omega)
    have f := rs2 hU H ((owner_lt hU T).2.2 r) h2 (by omega) (lf8 T r)
    rw [lf8_val h2 (by omega)] at f
    rw [prod_range_succ', mul_comm]
    simp only [← own_step U _ h2 (show r < 14 by omega)] at ih
    refine Eq.trans (congrArg₂ (· * ·) f ih) ?_
    exact congrArg _ (prod_congr rfl fun j _ => by rw [show r + 1 + j = r + (j + 1) by omega])

/-! ### A choice as model data -/
structure Cs (U m ng g : ℕ) : Prop where
  u : U = 16 ∨ U = 32 ∨ U = 64
  e : (m = 4 ∧ ng = 16 ∧ g = 1 ∧ U = 16) ∨ (m = 2 ∧ ng = 32 ∧ g = 1 ∧ U = 32) ∨ (m = 1 ∧ ng = 32 ∧ g = 2 ∧ U = 64)
theorem Cs.lt {U m ng g : ℕ} (h : Cs U m ng g) (x : ℕ) : x % U % 32 < ng ∧ x % U / 32 < g ∧ (x < 64 → x / U < m) := by
  rcases h.e with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> omega
theorem c16 : Cs 16 4 16 1 := ⟨Or.inl rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
theorem c32 : Cs 32 2 32 1 := ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
theorem c64 : Cs 64 1 32 2 := ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩
theorem um_fp {A B : Type} [Fintype A] [Fintype B] (F : (I → A × B) → ℚ) : umean (I → A × B) F = umean (I → A) fun a => umean (I → B) fun b => F fun i => (a i, b i) := by
  rw [← umean_equiv (funProdEquiv I A B).symm, umean_prod]; rfl
variable {U m ng g k : ℕ}
abbrev Dt (ng g k : ℕ) : Type := Fin ng × L16 × (Fin g × Om0) × ((L16 × Om1) × Tape k) × SigL
def dw (h : Cs U m ng g) (c : Choice) : Fin ng := ⟨c.u.val % U % 32, (h.lt _).1⟩
def de (h : Cs U m ng g) (c : Choice) : Fin g := ⟨c.u.val % U / 32, (h.lt _).2.1⟩
def dat (h : Cs U m ng g) (k : ℕ) (c : Choice) : Dt ng g k := (dw h c, lf16 c 0, (de h c, wd0 c), ((lf16 c 1, wd1 c), tp k 2 c), lst c)
theorem tp_inj {c c' : Choice} : ∀ (k r : ℕ), 2 ≤ r → r + k = 14 → tp k r c = tp k r c' → ∀ s, r ≤ s → s < 14 → c.leaf s = c'.leaf s ∧ wd2 c s = wd2 c' s
  | 0, _, _, h, _, s, hs, hs' => by omega
  | k + 1, r, h2, h, e, s, hs, hs' => by
    have e1 : ((lf8 c r, wd2 c r), tp k (r + 1) c) = ((lf8 c' r, wd2 c' r), tp k (r + 1) c') := e
    simp only [Prod.mk.injEq] at e1
    rcases Nat.eq_or_lt_of_le hs with rfl | hs
    · exact ⟨by rw [← lf8_val h2 hs', ← lf8_val h2 hs', e1.1.1], e1.1.2⟩
    · exact tp_inj k (r + 1) (by omega) (by omega) e1.2 s hs hs'
theorem card_tape : ∀ k, Fintype.card (Tape k) = 2040 ^ k
  | 0 => rfl
  | k + 1 => by
    have e : Fintype.card (Tape (k + 1)) = Fintype.card ((Leaf × Wd) × Tape k) := rfl
    rw [e, Fintype.card_prod, Fintype.card_prod, PWS.card_wd, Fintype.card_fin, card_tape k, pow_succ]; ring
theorem dat_bij (h : Cs U m ng g) (hk : 2 + k = 14) : Function.Bijective fun c : Choice => ((⟨c.u.val / U, (h.lt _).2.2 c.u.isLt⟩ : Fin m), dat h k c) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun c c' e => ?_, ?_⟩
  · simp only [dat, dw, de, Prod.mk.injEq, Fin.mk.injEq] at e
    obtain ⟨e1, e2, l0, ⟨e3, w0⟩, ⟨⟨l1, w1⟩, t⟩, la⟩ := e
    have hu : c.u.val = c'.u.val := by
      rcases h.u with rfl | rfl | rfl <;> omega
    have t' := tp_inj k 2 le_rfl hk t
    have v16 : ∀ (c : Choice) r, r < 2 → (lf16 c r).val = c.leaf r := fun c r hr => Nat.mod_eq_of_lt (by have := leaf_lt c r; rwa [show roundL r = 4 from if_pos hr] at this)
    have lf : ∀ r : Fin 15, c.lf r = c'.lf r ∧ c.wd r = c'.wd r := fun r => by
      rcases lt_or_ge r.val 14 with h14 | h14
      · rcases lt_or_ge r.val 2 with h2 | h2
        · have : r = 0 ∨ r = 1 := by rcases r with ⟨r, hr⟩; simp only [Fin.ext_iff]; change r = 0 ∨ r = 1; simp only at h2; omega
          rcases this with rfl | rfl
          · refine ⟨Fin.ext ?_, W0_inj w0⟩
            rw [← leaf_eq, ← leaf_eq]; exact (v16 c 0 (by omega)).symm.trans ((congrArg Fin.val l0).trans (v16 c' 0 (by omega)))
          · refine ⟨Fin.ext ?_, W1_inj w1⟩
            rw [← leaf_eq, ← leaf_eq]; exact (v16 c 1 (by omega)).symm.trans ((congrArg Fin.val l1).trans (v16 c' 1 (by omega)))
        · obtain ⟨a, b⟩ := t' r.val h2 h14
          refine ⟨Fin.ext (by rw [← leaf_eq, ← leaf_eq]; exact a), ?_⟩
          unfold wd2 at b
          rw [dif_pos ⟨h2, h14⟩, dif_pos ⟨h2, h14⟩] at b
          exact Fin.cast_injective _ (W2_inj b)
      · obtain rfl : r = 14 := Fin.ext (by have := r.isLt; change r.val = 14; omega)
        have := Prod.mk.inj la
        exact ⟨Fin.cast_injective _ this.1, Fin.cast_injective _ this.2⟩
    obtain ⟨u, l, w⟩ := c
    obtain ⟨u', l', w'⟩ := c'
    simp only [Choice.mk.injEq]
    exact ⟨Fin.ext hu, funext fun r => (lf r).1, funext fun r => (lf r).2⟩
  · have c : Fintype.card (Fin m × Dt ng g k) = m * (ng * (16 * ((g * 255) * (((16 * 255) * 2040 ^ k) * (4 * 255))))) := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, card_tape k, card0]
      simp only [Fintype.card_prod, Fintype.card_fin]
    obtain rfl : k = 12 := by omega
    rw [card_choice, c]
    rcases h.e with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> norm_num

/-- The mean over choices as a mean over model data. -/
theorem um_dat (h : Cs U m ng g) (hk : 2 + k = 14) (F : (I → Dt ng g k) → ℚ) : umean (I → Choice) (fun H => F fun i => dat h k (H i)) =
    umean (I → Fin ng) fun w => umean (I → L16) fun r => umean (I → Fin g × Om0) fun z => umean (Th1 I k) fun θ => umean (I → SigL) fun s => F fun i => (w i, r i, z i, (θ.1 i, θ.2 i), s i) := by
  have ne : Nonempty (I → Fin m) := ⟨fun _ => ⟨0, by rcases h.e with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num⟩⟩
  have e := umean_equiv (Equiv.piCongrRight fun _ : I => Equiv.ofBijective _ (dat_bij h hk)) fun x => F fun i => (x i).2
  refine e.trans ?_
  rw [um_fp]
  refine (umean_const (I → Fin m) (umean (I → Dt ng g k) F)).trans ?_
  simp only [um_fp (I := I), umean_prod]

/-! ### Value of a path -/
variable [NeZero U]
/-- Score of the path `p` under the signatures `H`: rounds 0 to 13, and the owner load of the last one. -/
noncomputable def scH (h : Cs U m ng g) (k : ℕ) (H : I → Choice) (p : ShrincsGolfCandidate.CodeW.Pth U) : ℕ :=
  S0 ls scQ (fun i => dw h (H i)) (dw h (pT p)) (de h (pT p)) (lf16 (pT p) 0) (lf16 (pT p) 1) (tpP k 2 (pT p)) (fun i => lf16 (H i) 0) (fun i => (de h (H i), wd0 (H i))) (fun i => (lf16 (H i) 1, wd1 (H i)), fun i => tp k 2 (H i))

theorem v16 (c : Choice) {r : ℕ} (hr : r < 2) : (lf16 c r).val = c.leaf r := Nat.mod_eq_of_lt (by have := leaf_lt c r; rwa [show roundL r = 4 from if_pos hr] at this)
theorem own1 (h : Cs U m ng g) (c : Choice) : nx (dw h c).val (lf16 c 0) = owner U c 1 := by
  rw [owner_succ U c (by omega)]
  unfold nx; rw [v16 c (by omega)]
  change (c.u.val % U % 32 * 16 + _) % 512 = (c.u.val % U * 2 ^ 4 + _) % 512; omega
theorem own2' (U : ℕ) (c : Choice) : nxO (owner U c 1) (lf16 c 1) = ownT (owner U c 2) := by
  have e : nx (owner U c 1) (lf16 c 1) = owner U c 2 := by
    rw [owner_succ U c (by omega)]; unfold nx; rw [v16 c (by omega)]; rfl
  unfold nxO; rw [e]; rfl
theorem own2 (h : Cs U m ng g) (c : Choice) : nxO (nx (dw h c).val (lf16 c 0)) (lf16 c 1) = ownT (owner U c 2) := by rw [own1 h c, own2']
theorem X0_real (h : Cs U m ng g) (hk : 2 + k = 14) (L : ℕ → ℚ) (μ : ℕ) (H : I → Choice) (T : Choice) :
    X0 L μ (fun i => dw h (H i)) (dw h T) (de h T) (lf16 T 0) (lf16 T 1) (tpP k 2 T) (fun i => lf16 (H i) 0) (fun i => (de h (H i), wd0 (H i))) (fun i => (lf16 (H i) 1, wd1 (H i)), fun i => tp k 2 (H i)) =
      (∏ r ∈ range 14, rs U H (owner U T r) (T.leaf r) r) ^ μ * L (clA (fun i => ownT (owner U (H i) 14)) (ownT (owner U T 14))).card := by
  have a0 : ∀ c, ow0' (dw h c) (de h c) = owner U c 0 := fun c => by
    change c.u.val % U % 32 + 32 * (c.u.val % U / 32) = c.u.val % U; omega
  unfold X0 X1 X2
  simp only [a0, own1 h, own2' U]
  rw [rs0, rs1, v16 T (by omega), v16 T (by omega), pre_real h.u H T k 2 le_rfl hk, load_end, (end_real U T k 2 le_rfl hk).2]
  simp only [(end_real U _ k 2 le_rfl hk).1]
  have e : ∏ r ∈ range 14, rs U H (owner U T r) (T.leaf r) r = rs U H (owner U T 0) (T.leaf 0) 0 * (rs U H (owner U T 1) (T.leaf 1) 1 * ∏ j ∈ range k, rs U H (owner U T (2 + j)) (T.leaf (2 + j)) (2 + j)) := by
    rw [← hk, prod_range_add, prod_range_succ, prod_range_one, mul_assoc]
  rw [e, mul_pow, mul_pow]; ring

/-- **One moment of `pathCov`** over the signatures whose score satisfies `P`. -/
theorem mom_real (h : Cs U m ng g) (hk : 2 + k = 14) {L : ℕ → ℚ} {μ : ℕ} (hL : ∀ (p : I → Owner) (t : Owner), umean (I → SigL) (fun s => cL p t s ^ μ) = L (clA p t).card) {P : ℕ → Prop} {B : ℚ} (hB : MB I ls L scQ μ k ng g P B)
    (p : ShrincsGolfCandidate.CodeW.Pth U) : umean (I → Choice) (fun H => if P (scH h k H p) then pathCov U (Set.range H) p ^ μ else 0) ≤ B := by
  set T := pT p with hT
  -- as a function of the model data
  let X : (I → Dt ng g k) → (ℕ → ℚ) → ℚ := fun D L => if P (S0 ls scQ (fun i => (D i).1) (dw h T) (de h T) (lf16 T 0) (lf16 T 1) (tpP k 2 T) (fun i => (D i).2.1) (fun i => (D i).2.2.1) (fun i => (D i).2.2.2.1.1, fun i => (D i).2.2.2.1.2)) then
    X0 L μ (fun i => (D i).1) (dw h T) (de h T) (lf16 T 0) (lf16 T 1) (tpP k 2 T) (fun i => (D i).2.1) (fun i => (D i).2.2.1) (fun i => (D i).2.2.2.1.1, fun i => (D i).2.2.2.1.2) else 0
  let eo : Dt ng g k → Owner := fun d => endO k (nxO (nx d.1.val d.2.1) d.2.2.2.1.1.1) d.2.2.2.1.2
  let tO : Owner := endP k (nxO (nx (dw h T).val (lf16 T 0)) (lf16 T 1)) (tpP k 2 T)
  let F : (I → Dt ng g k) → ℚ := fun D => X D (fun _ => 1) * cL (fun i => eo (D i)) tO (fun i => (D i).2.2.2.2) ^ μ
  have e0 : ∀ c, endO k (nxO (nx (dw h c).val (lf16 c 0)) (lf16 c 1)) (tp k 2 c) = ownT (owner U c 14) ∧ endP k (nxO (nx (dw h c).val (lf16 c 0)) (lf16 c 1)) (tpP k 2 c) = ownT (owner U c 14) := fun c => by
    rw [own2 h c]; exact end_real U c k 2 le_rfl hk
  have e1 : ∀ H : I → Choice, (if P (scH h k H p) then pathCov U (Set.range H) p ^ μ else 0) = F fun i => dat h k (H i) := fun H => by
    have x := X0_real h hk (fun _ => 1) μ H T
    have c : cL (fun i => eo (dat h k (H i))) tO (fun i => (dat h k (H i)).2.2.2.2) = rL14 H p := by
      unfold rL14
      exact congrArg₂ (fun a b => cL a b fun i => lst (H i)) (funext fun i => (e0 (H i)).1) (e0 T).2
    change _ = (if P (scH h k H p) then X0 (fun _ => 1) μ (fun i => dw h (H i)) (dw h T) (de h T) (lf16 T 0) (lf16 T 1) (tpP k 2 T) (fun i => lf16 (H i) 0) (fun i => (de h (H i), wd0 (H i))) (fun i => (lf16 (H i) 1, wd1 (H i)), fun i => tp k 2 (H i)) else 0) * cL (fun i => eo (dat h k (H i))) tO (fun i => (dat h k (H i)).2.2.2.2) ^ μ
    rw [c, x, pathCov_eq, mul_pow, mul_one]
    split_ifs
    · rfl
    · rw [zero_mul]
  rw [umean_congr e1, um_dat h hk F]
  refine le_trans (le_of_eq ?_) (hB (dw h T) (de h T) (lf16 T 0) (lf16 T 1) (tpP k 2 T))
  refine umean_congr fun w => umean_congr fun r => umean_congr fun z => umean_congr fun θ => ?_
  simp only [F]
  refine (umean_mul_left (X (fun i => (w i, r i, z i, (θ.1 i, θ.2 i), (0, 0))) fun _ => 1) fun s => cL (fun i => eo (w i, r i, z i, (θ.1 i, θ.2 i), (0, 0))) tO s ^ μ).trans ?_
  rw [hL]
  simp only [X]
  split_ifs
  · unfold X0 X1 X2; rw [load_end]; simp only [mul_one, mul_assoc]; rfl
  · rw [zero_mul]

/-- **One load**: both moments in the form of `PathLe`. -/
theorem path_of (h : Cs U m ng g) {q t : ℕ} {a b : ℚ} (hA : MB (Fin q) ls PWL.r1 scQ 1 12 ng g (fun z => z < t) a) (hB : MB (Fin q) ls PWL.r2 scQ 2 12 ng g (fun z => t ≤ z) b) : PathLe U q a b := by
  have ne : Nonempty (ShrincsGolfCandidate.CodeW.Pth U) := ⟨(⟨0, Nat.pos_of_ne_zero (NeZero.ne U)⟩, fun _ => ⟨0, by positivity⟩)⟩
  refine ⟨fun H p => scH h 12 H p < t, ?_, ?_⟩
  · refine (umean_comm _).le.trans (le_trans (umean_mono (g := fun _ => a) fun p => ?_) (umean_const _ a).le)
    refine le_trans (le_of_eq (umean_congr fun H => ?_)) (mom_real h (k := 12) rfl (fun p t => by simp only [pow_one]; exact (PWL.r1_eq p t).symm) hA p)
    rw [pow_one]
  · refine (umean_comm _).le.trans (le_trans (umean_mono (g := fun _ => b) fun p => ?_) (umean_const _ b).le)
    refine le_trans (le_of_eq (umean_congr fun H => ?_)) (mom_real h (k := 12) rfl (fun p t => by simp only [sq]; exact PWL.lastP_same p t) hB p)
    by_cases c : scH h 12 H p < t
    · rw [if_pos c, if_neg (Nat.not_le.mpr c)]
    · rw [if_neg c, if_pos (Nat.not_lt.mp c)]

/-- **One load, all three numbers of first owners**, from the kernel checks of `PathFin.lean`. -/
theorem path3 {q t t' t'' a a' a'' b b' b'' : ℕ} (A : Ld mA q t t' t'' a a' a'') (B : Ld mB q t t' t'' b b' b'') :
    PathLe 16 q ((a : ℚ) / 2 ^ 140) ((b : ℚ) / 2 ^ 165) ∧ PathLe 32 q ((a' : ℚ) / 2 ^ 140) ((b' : ℚ) / 2 ^ 165) ∧ PathLe 64 q ((a'' : ℚ) / 2 ^ 140) ((b'' : ℚ) / 2 ^ 165) := by
  obtain ⟨a1, a2, a3⟩ := A (I := Fin q) (Fintype.card_fin q)
  obtain ⟨b1, b2, b3⟩ := B (I := Fin q) (Fintype.card_fin q)
  have pA : ∀ t, Pm mA.p t = fun z => z < t := fun t => funext fun z => if_pos rfl
  have pB : ∀ t, Pm mB.p t = fun z => t ≤ z := fun t => funext fun z => if_neg one_ne_zero
  rw [pA] at a1 a2 a3
  rw [pB] at b1 b2 b3
  exact ⟨path_of c16 a1 b1, path_of c32 a2 b2, path_of c64 a3 b3⟩
end
end PWF
end

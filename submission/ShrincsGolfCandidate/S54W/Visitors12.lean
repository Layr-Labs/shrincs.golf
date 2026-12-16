-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Series12
import ShrincsGolfCandidate.S54W.Cuts10
import ShrincsGolfCandidate.S2795.PairKVc
import ShrincsGolfCandidate.S54W.Books11

section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Local11
open Finset P512S P512P P512K P512V
open P512G (Lf t3 t4 get rZ jT pF)
open P512Z (Ser Two Mat Cls cH cD lv fo)
noncomputable section
def tFS0 : Lf → List (List ℕ) := P512G.pk [(4, tFS0_4), (8, tFS0_8)]
def tFP0 : Lf → List (List ℕ) := P512G.pk [(4, tFP0_4), (8, tFP0_8)]
def tFQ0 : Lf → List (List ℕ) := P512G.pk [(0, tFQ0_0)]
def tFS1 : Lf → List (List ℕ) := P512G.pk [(4, tFS1_4), (8, tFS1_8)]
def tFP1 : Lf → List (List ℕ) := P512G.pk [(4, tFP1_4), (8, tFP1_8)]
def tFQ1 : Lf → List (List ℕ) := P512G.pk [(0, tFQ1_0)]
def tFS2 : Lf → List (List ℕ) := P512G.pk [(4, tFS2_4), (8, tFS2_8)]
def tFP2 : Lf → List (List ℕ) := P512G.pk [(4, tFP2_4), (8, tFP2_8)]
def tFQ2 : Lf → List (List ℕ) := P512G.pk [(0, tFQ2_0)]
def tFS3 : Lf → List (List ℕ) := P512G.pk [(1, tFS3_1), (2, tFS3_2), (5, tFS3_5), (6, tFS3_6), (9, tFS3_9), (10, tFS3_10)]
def tFP3 : Lf → List (List ℕ) := P512G.pk [(1, tFP3_1), (2, tFP3_2), (5, tFP3_5), (6, tFP3_6), (9, tFP3_9), (10, tFP3_10)]
def tFQ3 : Lf → List (List ℕ) := P512G.pk [(1, tFQ3_1), (2, tFQ3_2), (5, tFQ3_5), (6, tFQ3_6), (9, tFQ3_9), (10, tFQ3_10)]
def tFS4 : Lf → List (List ℕ) := P512G.pk [(1, tFS4_1), (2, tFS4_2), (5, tFS4_5), (6, tFS4_6), (9, tFS4_9), (10, tFS4_10)]
def tFP4 : Lf → List (List ℕ) := P512G.pk [(1, tFP4_1), (2, tFP4_2), (5, tFP4_5), (6, tFP4_6), (9, tFP4_9), (10, tFP4_10)]
def tFQ4 : Lf → List (List ℕ) := P512G.pk [(1, tFQ4_1), (2, tFQ4_2), (5, tFQ4_5), (6, tFQ4_6), (9, tFQ4_9), (10, tFQ4_10)]
def tPSx : Lf → List (List ℕ) := P512G.pk [(4, tPS_4), (8, tPS_8), (1, tPS_1), (2, tPS_2), (5, tPS_5), (6, tPS_6), (9, tPS_9), (10, tPS_10)]
def tPPx : Lf → List (List ℕ) := P512G.pk [(4, tPP_4), (8, tPP_8), (1, tPP_1), (2, tPP_2), (5, tPP_5), (6, tPP_6), (9, tPP_9), (10, tPP_10)]
def tPQx : Lf → List (List ℕ) := P512G.pk [(0, tPQ_0), (1, tPQ_1), (2, tPQ_2), (5, tPQ_5), (6, tPQ_6), (9, tPQ_9), (10, tPQ_10)]
def L0 : R0T where
  K2 := t3 10 Head0.tK2
  J := jT 8 1 tJ0 tJ0b
  KU := t3 10 Head0.tKU
  FS f e := fun N x z => t4 10 (pF [tFS0, tFS1, tFS2, tFS3, tFS4] f (rZ e)) N 0 x z
  FP f e := t3 10 (pF [tFP0, tFP1, tFP2, tFP3, tFP4] f (rZ e))
  FQ f e := t3 10 (if e.val % 4 = 0 then pF [tFQ0, tFQ1, tFQ2, tFQ3, tFQ4] f 0 else pF [tFQ0, tFQ1, tFQ2, tFQ3, tFQ4] f (rZ e))
  PS e := fun N x z => t4 10 (tPSx (rZ e)) N 0 x z
  PP e := t3 10 (tPPx (rZ e))
  PQ e := t3 10 (if e.val % 4 = 0 then tPQx 0 else tPQx (rZ e))
theorem fo_0 (D : Dt1) (e : L16) : L0.FS (fo D 0) e = (fun N x z => t4 10 (tFS0 (rZ e)) N 0 x z) ∧ L0.FP (fo D 0) e = t3 10 (tFP0 (rZ e)) ∧
    (e.val % 4 = 0 → L0.FQ (fo D 0) e = t3 10 (tFQ0 0)) ∧ (¬ e.val % 4 = 0 → L0.FQ (fo D 0) e = t3 10 (tFQ0 (rZ e))) := by
  simp only [L0, P512G.pF, (ix_fo D).1]
  exact ⟨rfl, rfl, fun h => by rw [if_pos h]; rfl, fun h => by rw [if_neg h]; rfl⟩
theorem fo_1 (D : Dt1) (e : L16) : L0.FS (fo D 1) e = (fun N x z => t4 10 (tFS1 (rZ e)) N 0 x z) ∧ L0.FP (fo D 1) e = t3 10 (tFP1 (rZ e)) ∧
    (e.val % 4 = 0 → L0.FQ (fo D 1) e = t3 10 (tFQ1 0)) ∧ (¬ e.val % 4 = 0 → L0.FQ (fo D 1) e = t3 10 (tFQ1 (rZ e))) := by
  simp only [L0, P512G.pF, (ix_fo D).2.1]
  exact ⟨rfl, rfl, fun h => by rw [if_pos h]; rfl, fun h => by rw [if_neg h]; rfl⟩
theorem fo_2 (D : Dt1) (e : L16) : L0.FS (fo D 2) e = (fun N x z => t4 10 (tFS2 (rZ e)) N 0 x z) ∧ L0.FP (fo D 2) e = t3 10 (tFP2 (rZ e)) ∧
    (e.val % 4 = 0 → L0.FQ (fo D 2) e = t3 10 (tFQ2 0)) ∧ (¬ e.val % 4 = 0 → L0.FQ (fo D 2) e = t3 10 (tFQ2 (rZ e))) := by
  simp only [L0, P512G.pF, (ix_fo D).2.2.1]
  exact ⟨rfl, rfl, fun h => by rw [if_pos h]; rfl, fun h => by rw [if_neg h]; rfl⟩
theorem fo_3 (D : Dt1) (e : L16) : L0.FS (fo D 3) e = (fun N x z => t4 10 (tFS3 (rZ e)) N 0 x z) ∧ L0.FP (fo D 3) e = t3 10 (tFP3 (rZ e)) ∧
    (e.val % 4 = 0 → L0.FQ (fo D 3) e = t3 10 (tFQ3 0)) ∧ (¬ e.val % 4 = 0 → L0.FQ (fo D 3) e = t3 10 (tFQ3 (rZ e))) := by
  simp only [L0, P512G.pF, (ix_fo D).2.2.2.1]
  exact ⟨rfl, rfl, fun h => by rw [if_pos h]; rfl, fun h => by rw [if_neg h]; rfl⟩
theorem fo_4 (D : Dt1) (e : L16) : L0.FS (fo D 4) e = (fun N x z => t4 10 (tFS4 (rZ e)) N 0 x z) ∧ L0.FP (fo D 4) e = t3 10 (tFP4 (rZ e)) ∧
    (e.val % 4 = 0 → L0.FQ (fo D 4) e = t3 10 (tFQ4 0)) ∧ (¬ e.val % 4 = 0 → L0.FQ (fo D 4) e = t3 10 (tFQ4 (rZ e))) := by
  simp only [L0, P512G.pF, (ix_fo D).2.2.2.2]
  exact ⟨rfl, rfl, fun h => by rw [if_pos h]; rfl, fun h => by rw [if_neg h]; rfl⟩
/-- **Literals that do not depend on `g`.** -/
theorem z_lc (D : Dt1) : P512Z.LcOK L0 D Wide.L0r where
  K i hi := by interval_cases i <;> decide +kernel
  S i hi := by
    interval_cases i
    · simp only [(fo_0 D _).1]; exact tG_ok sF0_eq (si_H tFS0)
    · simp only [(fo_1 D _).1]; exact tG_ok sF1_eq (si_H tFS1)
    · simp only [(fo_2 D _).1]; exact tG_ok sF2_eq (si_H tFS2)
    · simp only [(fo_3 D _).1]; exact tG_ok sF3_eq (si_D tFS3)
    · simp only [(fo_4 D _).1]; exact tG_ok sF4_eq (si_D tFS4)
  SH := pG_ok sPH_eq (si_H tPSx) (by decide +kernel)
  SD := pG_ok sPD_eq (si_D tPSx) (by decide +kernel)
theorem z_lg1 (D : Dt1) : P512Z.LgOK L0 D Wide.L0r.J 1 Groups.Lgr1 where
  K2 := se aK2_1_eq (by decide)
  J h := absurd rfl h
  KU := se aKU_1_eq (by decide)
  FP i hi := by
    interval_cases i
    · exact cls_e (cls_H tFP0 (se aFP0_4_1_eq (by decide)) (se aFP0_8_1_eq (by decide))) rfl fun e _ => by rw [(fo_0 D e).2.1]
    · exact cls_e (cls_H tFP1 (se aFP1_4_1_eq (by decide)) (se aFP1_8_1_eq (by decide))) rfl fun e _ => by rw [(fo_1 D e).2.1]
    · exact cls_e (cls_H tFP2 (se aFP2_4_1_eq (by decide)) (se aFP2_8_1_eq (by decide))) rfl fun e _ => by rw [(fo_2 D e).2.1]
    · exact cls_e (cls_D tFP3 (se aFP3_1_1_eq (by decide)) (se aFP3_2_1_eq (by decide)) (se aFP3_5_1_eq (by decide)) (se aFP3_6_1_eq (by decide)) (se aFP3_9_1_eq (by decide)) (se aFP3_10_1_eq (by decide))) cD0 fun e _ => by rw [(fo_3 D e).2.1]
    · exact cls_e (cls_D tFP4 (se aFP4_1_1_eq (by decide)) (se aFP4_2_1_eq (by decide)) (se aFP4_5_1_eq (by decide)) (se aFP4_6_1_eq (by decide)) (se aFP4_9_1_eq (by decide)) (se aFP4_10_1_eq (by decide))) cD0 fun e _ => by rw [(fo_4 D e).2.1]
  FQ i hi := by
    interval_cases i
    · exact cls_e (cls_0 (se aFQ0_0_1_eq (by decide))) rfl fun e he => by rw [(fo_0 D e).2.2.1 (mH he)]; rfl
    · exact cls_e (cls_0 (se aFQ1_0_1_eq (by decide))) rfl fun e he => by rw [(fo_1 D e).2.2.1 (mH he)]; rfl
    · exact cls_e (cls_0 (se aFQ2_0_1_eq (by decide))) rfl fun e he => by rw [(fo_2 D e).2.2.1 (mH he)]; rfl
    · exact cls_e (cls_D tFQ3 (se aFQ3_1_1_eq (by decide)) (se aFQ3_2_1_eq (by decide)) (se aFQ3_5_1_eq (by decide)) (se aFQ3_6_1_eq (by decide)) (se aFQ3_9_1_eq (by decide)) (se aFQ3_10_1_eq (by decide))) rfl fun e he => by rw [(fo_3 D e).2.2.2 (mD he)]
    · exact cls_e (cls_D tFQ4 (se aFQ4_1_1_eq (by decide)) (se aFQ4_2_1_eq (by decide)) (se aFQ4_5_1_eq (by decide)) (se aFQ4_6_1_eq (by decide)) (se aFQ4_9_1_eq (by decide)) (se aFQ4_10_1_eq (by decide))) rfl fun e he => by rw [(fo_4 D e).2.2.2 (mD he)]
  PPH := cls_H tPPx (se aPP_4_1_eq (by decide)) (se aPP_8_1_eq (by decide))
  PPD := cls_e (cls_D tPPx (se aPP_1_1_eq (by decide)) (se aPP_2_1_eq (by decide)) (se aPP_5_1_eq (by decide)) (se aPP_6_1_eq (by decide)) (se aPP_9_1_eq (by decide)) (se aPP_10_1_eq (by decide))) cD0 fun _ _ => rfl
  PQH := cls_e (cls_0 (se aPQ_0_1_eq (by decide))) rfl fun e he => by simp only [L0, if_pos (mH he)]; rfl
  PQD := cls_e (cls_D tPQx (se aPQ_1_1_eq (by decide)) (se aPQ_2_1_eq (by decide)) (se aPQ_5_1_eq (by decide)) (se aPQ_6_1_eq (by decide)) (se aPQ_9_1_eq (by decide)) (se aPQ_10_1_eq (by decide))) rfl fun e he => by simp only [L0, if_neg (mD he)]
/-- **Literals for `g = 2`.** -/
theorem z_lg2 (D : Dt1) : P512Z.LgOK L0 D Wide.L0r.J 2 Wide.Lgr2 where
  K2 := se aK2_2_eq (by decide)
  J h := by change Ser Wide.aJ0 _; rw [← aJ0_eq]; exact aJ_ok _ _
  KU := se aKU_2_eq (by decide)
  FP i hi := by
    interval_cases i
    · exact cls_e (cls_H tFP0 (se aFP0_4_2_eq (by decide)) (se aFP0_8_2_eq (by decide))) rfl fun e _ => by rw [(fo_0 D e).2.1]
    · exact cls_e (cls_H tFP1 (se aFP1_4_2_eq (by decide)) (se aFP1_8_2_eq (by decide))) rfl fun e _ => by rw [(fo_1 D e).2.1]
    · exact cls_e (cls_H tFP2 (se aFP2_4_2_eq (by decide)) (se aFP2_8_2_eq (by decide))) rfl fun e _ => by rw [(fo_2 D e).2.1]
    · exact cls_e (cls_D tFP3 (se aFP3_1_2_eq (by decide)) (se aFP3_2_2_eq (by decide)) (se aFP3_5_2_eq (by decide)) (se aFP3_6_2_eq (by decide)) (se aFP3_9_2_eq (by decide)) (se aFP3_10_2_eq (by decide))) cD0 fun e _ => by rw [(fo_3 D e).2.1]
    · exact cls_e (cls_D tFP4 (se aFP4_1_2_eq (by decide)) (se aFP4_2_2_eq (by decide)) (se aFP4_5_2_eq (by decide)) (se aFP4_6_2_eq (by decide)) (se aFP4_9_2_eq (by decide)) (se aFP4_10_2_eq (by decide))) cD0 fun e _ => by rw [(fo_4 D e).2.1]
  FQ i hi := by
    interval_cases i
    · exact cls_e (cls_0 (se aFQ0_0_2_eq (by decide))) rfl fun e he => by rw [(fo_0 D e).2.2.1 (mH he)]; rfl
    · exact cls_e (cls_0 (se aFQ1_0_2_eq (by decide))) rfl fun e he => by rw [(fo_1 D e).2.2.1 (mH he)]; rfl
    · exact cls_e (cls_0 (se aFQ2_0_2_eq (by decide))) rfl fun e he => by rw [(fo_2 D e).2.2.1 (mH he)]; rfl
    · exact cls_e (cls_D tFQ3 (se aFQ3_1_2_eq (by decide)) (se aFQ3_2_2_eq (by decide)) (se aFQ3_5_2_eq (by decide)) (se aFQ3_6_2_eq (by decide)) (se aFQ3_9_2_eq (by decide)) (se aFQ3_10_2_eq (by decide))) rfl fun e he => by rw [(fo_3 D e).2.2.2 (mD he)]
    · exact cls_e (cls_D tFQ4 (se aFQ4_1_2_eq (by decide)) (se aFQ4_2_2_eq (by decide)) (se aFQ4_5_2_eq (by decide)) (se aFQ4_6_2_eq (by decide)) (se aFQ4_9_2_eq (by decide)) (se aFQ4_10_2_eq (by decide))) rfl fun e he => by rw [(fo_4 D e).2.2.2 (mD he)]
  PPH := cls_H tPPx (se aPP_4_2_eq (by decide)) (se aPP_8_2_eq (by decide))
  PPD := cls_e (cls_D tPPx (se aPP_1_2_eq (by decide)) (se aPP_2_2_eq (by decide)) (se aPP_5_2_eq (by decide)) (se aPP_6_2_eq (by decide)) (se aPP_9_2_eq (by decide)) (se aPP_10_2_eq (by decide))) cD0 fun _ _ => rfl
  PQH := cls_e (cls_0 (se aPQ_0_2_eq (by decide))) rfl fun e he => by simp only [L0, if_pos (mH he)]; rfl
  PQD := cls_e (cls_D tPQx (se aPQ_1_2_eq (by decide)) (se aPQ_2_2_eq (by decide)) (se aPQ_5_2_eq (by decide)) (se aPQ_6_2_eq (by decide)) (se aPQ_9_2_eq (by decide)) (se aPQ_10_2_eq (by decide))) rfl fun e he => by simp only [L0, if_neg (mD he)]
end
end Pair54.Local11
end

section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Local11
open P512G Finset
open P512S hiding pF
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean)
attribute [local instance 10] Classical.propDecidable
noncomputable section
theorem card0 : Fintype.card Rank = 512 := Fintype.card_fin 512
-- Fractions over labelled ranks, with one visitor assignment shared by both tests.
def single {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : Lf) (r : Z → Lf) : ℚ :=
  (c1 (digits Row.first) M l r : ℚ) / (Fintype.card Rank : ℚ) ^ (M.card + 1)
def paired {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l m : Lf) (r : Z → Lf) : ℚ :=
  (cn2 (digits Row.first) M l m r : ℚ) / (Fintype.card Rank : ℚ) ^ (M.card + 2)
def T1OK (q : ℕ) (w : L16 → ℚ) (K : Tb3) : Prop := ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : L16) (x : ℕ),
  Fintype.card Z ≤ q → x ≤ Fintype.card Z → (umean (Z → L16) fun r => if hs univ {l} r = x then single M l r * ∏ i, w (dx l (r i)) else 0) ≤
    K M.card (Fintype.card Z - M.card) x
/-- One owner, one leaf, two words. -/
def T2OK (q : ℕ) (w : L16 → ℚ) (K : Tb3) : Prop := ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : L16) (x : ℕ),
  Fintype.card Z ≤ q → x ≤ Fintype.card Z → (umean (Z → L16) fun r => if hs univ {l} r = x then paired M l l r * ∏ i, w (dx l (r i)) else 0) ≤
    K M.card (Fintype.card Z - M.card) x
/-- Two owners of one group, one leaf. -/
def TGOK (q : ℕ) (w : L16 → ℚ) (J : Tb4) : Prop := ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (M M' : Finset Z) (l : L16) (x : ℕ), Disjoint M M' →
  Fintype.card Z ≤ q → x ≤ Fintype.card Z → (umean (Z → L16) fun r => if hs univ {l} r = x then single M l r * single M' l r * ∏ i, w (dx l (r i)) else 0) ≤
    J M.card M'.card (Fintype.card Z - M.card - M'.card) x
/-- One owner that signed for the whole group, leaves `l` and `l xor e`: `T N x z`. -/
def TLOK (q : ℕ) (e : L16) (w : L16 → ℚ) (T : Tb3) : Prop := ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (l : L16) (x z : ℕ), Fintype.card Z ≤ q → x + z ≤ Fintype.card Z →
  (umean (Z → L16) fun r => if hs univ {l} r = x ∧ hs univ {dx l e} r = z then paired univ l (dx l e) r * ∏ i, w (dx l (r i)) else 0) ≤ T (Fintype.card Z) x z

structure Valid (q : ℕ) (X : R1T) (L : R0T) : Prop where
  k2 : T2OK q (wt 0 1 X.kO 1) L.K2
  j : TGOK q (wt 0 1 X.kM 1) L.J
  ku : T1OK q (wt 0 1 X.kU 1) L.KU
  fs : ∀ e, e ≠ 0 → ∀ f ∈ X.fs e, TLOK q e (wt e 1 f.t f.v) (L.FS f e)
  fp : ∀ e, e ≠ 0 → ∀ f ∈ X.fs e, T1OK q (wt e f.k f.t f.v) (L.FP f e)
  fq : ∀ e, ∀ f ∈ X.fs e, T1OK q (wt e f.t f.t f.v) (L.FQ f e)
  ps : ∀ e, e ≠ 0 → TLOK q e (wt e 1 (X.kk e) 1) (L.PS e)
  pp : ∀ e, e ≠ 0 → T1OK q (wt e X.kb (X.kk e) 1) (L.PP e)
  pq : ∀ e, T1OK q (wt e (X.kk e) (X.kk e) 1) (L.PQ e)

section
variable {B d : ℕ} {T : List (List ℕ)} {k t v : ℕ} {ke τ ν : ℚ}
/-- `T1OK`. -/
theorem t1_of (e : Lf) (k0 : 0 ≤ ke) (t0 : 0 ≤ τ) (v0 : 0 ≤ ν) (hk : ke ≤ k / 1024) (ht : τ ≤ t / 1024) (hv : ν ≤ v / 1024) (ck : chO 10 29 28 512 1 B P64 Q40 (wL (rZ e).val k t v) Head0.local1 T = true) :
    T1OK 28 (P512S.wt e ke τ ν) (t3 10 T) := fun Z _ _ M l x hq hx => by
  rw [← card0] at ck
  have := fin1 cd0 (tg1 cd0) Head0.grid1 (by norm_num) (by rw [pow_one]) (by norm_num) (by norm_num) Q40_pos ck M hq (fun _ => by omega) hx (sZ_aut e l) (fun x => P512S.wt e ke τ ν (dx l x)) (fun x => wt_nonneg e k0 t0 v0 _)
    (wt_sZ hk ht hv) (fun r => single M l r) fun r => by rw [sZ_0]; exact le_rfl
  rw [sZ_0] at this; exact this
/-- `T2OK`. -/
theorem t2_of (e : Lf) (k0 : 0 ≤ ke) (t0 : 0 ≤ τ) (v0 : 0 ≤ ν) (hk : ke ≤ k / 1024) (ht : τ ≤ t / 1024) (hv : ν ≤ v / 1024) (ck : chO 10 29 28 512 2 B P64 Q40 (wL (rZ e).val k t v) Head0.local2 T = true) :
    T2OK 28 (P512S.wt e ke τ ν) (t3 10 T) := fun Z _ _ M l x hq hx => by
  rw [← card0] at ck
  have := fin1 cd0 (tg2 cd0) Head0.grid2 le_rfl (by rw [Fintype.card_prod, pow_two]) (by norm_num) (by norm_num) Q40_pos ck M hq (fun _ => by omega) hx (sZ_aut e l) (fun x => P512S.wt e ke τ ν (dx l x)) (fun x => wt_nonneg e k0 t0 v0 _)
    (wt_sZ hk ht hv) (fun r => paired M l l r) fun r => by rw [sZ_0, ← cn2_mx]; exact le_rfl
  rw [sZ_0] at this; exact this
/-- `TLOK`. -/
theorem tl_of {G : List T4} {C : List (List T4)} (e : Lf) (he : rZ e ≠ 0) (hd : lv 0 (rZ e) = d) (hG : gTB Head0.ranks [4,6,8,8] d = G) (hC : gTC Head0.ranks [4,6,8,8] d = C) (t0 : 0 ≤ τ) (v0 : 0 ≤ ν) (ht : τ ≤ t / 1024) (hv : ν ≤ v / 1024)
    (ck : chT 10 1 28 512 B P64 Q40 (wL (rZ e).val 1024 t v) (rZ e).val d G C T = true) : TLOK 28 e (P512S.wt e 1 τ ν) (fun N x z => t4 10 T N 0 x z) := fun Z _ _ l x z hq hx => by
  rw [← card0] at ck
  have := fin2 cd0 he hd hG hC (by norm_num) (by norm_num) (by norm_num) Q40_pos ck (univ : Finset Z) hq (fun _ => by rw [card_univ]; omega) hx (sZ_aut e l) (fun x => P512S.wt e 1 τ ν (dx l x)) (fun x => wt_nonneg e zero_le_one t0 v0 _)
    (wt_sZ (by norm_num) ht hv) (fun r => paired univ l (dx l e) r) fun r => by rw [sZ_0, sZ_e]; exact le_rfl
  rw [sZ_0, sZ_e, card_univ, Nat.sub_self] at this; exact this
end

variable {B B' : ℕ} {T PI : List (List (List ℕ))} {Tb : List (List ℕ)}
theorem tg_of (hR : PIg = PI) (e : Lf) {k t v : ℕ} {ke τ ν : ℚ} (k0 : 0 ≤ ke) (t0 : 0 ≤ τ) (v0 : 0 ≤ ν) (hk : ke ≤ k / 1024) (ht : τ ≤ t / 1024) (hv : ν ≤ v / 1024)
    (ck : chJ [0,1,2,3,4,5,6,7] 8 1 28 512 B P64 Q40 (wL (rZ e).val k t v) PI Head0.local1 T = true) (cb : chO 8 29 28 512 1 B' P64 Q40 (wL (rZ e).val k t v) Head0.local1 Tb = true) :
    TGOK 28 (P512S.wt e ke τ ν) (jT 8 1 T Tb) := fun Z _ _ M M' l x dj hq hx => by
  rw [← card0] at ck cb
  have := finJ cd0 (n := 1) Head0.grid1 (by norm_num) (by norm_num) (fun {M M'} dj ha ha' hn x hx => lawJ cd0 hR Head0.grid1 ck dj hq (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) ha ha' hn hx) cb dj hq hx (sZ_aut e l) (fun x => P512S.wt e ke τ ν (dx l x)) (fun x => wt_nonneg e k0 t0 v0 _) (wt_sZ hk ht hv) (fun M r => single M l r) (fun M r => div_nonneg (by norm_cast; exact c1_nonneg M l r) (by positivity)) fun M r => by rw [sZ_0]; exact le_rfl
  rw [sZ_0] at this; exact this
theorem FS0_ok (e : Lf) (h : e.val % 4 = 0) (he : e ≠ 0) : TLOK 28 e (P512S.wt e 1 (1233 / 1024) (1058 / 1024)) (fun N x z => t4 10 (tFS0 (rZ e)) N 0 x z) := by
  rcases rZ_H e h he with c | c
  · exact tl_of (B := Head0.wide) (d := 1) (t := 1233) (v := 1058) e (by rw [c]; decide) (by rw [c]; decide) B01_eq C01_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS0_4_ok)
  · exact tl_of (B := Head0.wide) (d := 0) (t := 1233) (v := 1058) e (by rw [c]; decide) (by rw [c]; decide) B00_eq C00_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS0_8_ok)
theorem FP0_ok (e : Lf) (h : e.val % 4 = 0) (he : e ≠ 0) : T1OK 28 (P512S.wt e (3431 / 1024) (1233 / 1024) (1058 / 1024)) (t3 10 (tFP0 (rZ e))) := by
  refine t1_of (B := Head0.wide) (k := 3431) (t := 1233) (v := 1058) e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  rcases rZ_H e h he with c | c <;> rw [c]
  exacts [tFP0_4_ok, tFP0_8_ok]
theorem FQ0_ok (e : Lf) (h : e.val % 4 = 0) : T1OK 28 (P512S.wt e (1233 / 1024) (1233 / 1024) (1058 / 1024)) (t3 10 (tFQ0 0)) := by
  rw [wt_H h]; exact t1_of (B := Head0.wide) (k := 1233) (t := 1233) (v := 1058) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [rZ_0]; exact tFQ0_0_ok)
theorem FS1_ok (e : Lf) (h : e.val % 4 = 0) (he : e ≠ 0) : TLOK 28 e (P512S.wt e 1 (1256 / 1024) (1102 / 1024)) (fun N x z => t4 10 (tFS1 (rZ e)) N 0 x z) := by
  rcases rZ_H e h he with c | c
  · exact tl_of (B := Head0.wide) (d := 1) (t := 1256) (v := 1102) e (by rw [c]; decide) (by rw [c]; decide) B01_eq C01_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS1_4_ok)
  · exact tl_of (B := Head0.wide) (d := 0) (t := 1256) (v := 1102) e (by rw [c]; decide) (by rw [c]; decide) B00_eq C00_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS1_8_ok)
theorem FP1_ok (e : Lf) (h : e.val % 4 = 0) (he : e ≠ 0) : T1OK 28 (P512S.wt e 4 (1256 / 1024) (1102 / 1024)) (t3 10 (tFP1 (rZ e))) := by
  refine t1_of (B := Head0.wide) (k := 4096) (t := 1256) (v := 1102) e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  rcases rZ_H e h he with c | c <;> rw [c]
  exacts [tFP1_4_ok, tFP1_8_ok]
theorem FQ1_ok (e : Lf) (h : e.val % 4 = 0) : T1OK 28 (P512S.wt e (1256 / 1024) (1256 / 1024) (1102 / 1024)) (t3 10 (tFQ1 0)) := by
  rw [wt_H h]; exact t1_of (B := Head0.wide) (k := 1256) (t := 1256) (v := 1102) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [rZ_0]; exact tFQ1_0_ok)
theorem FS2_ok (e : Lf) (h : e.val % 4 = 0) (he : e ≠ 0) : TLOK 28 e (P512S.wt e 1 (1353 / 1024) (1073 / 1024)) (fun N x z => t4 10 (tFS2 (rZ e)) N 0 x z) := by
  rcases rZ_H e h he with c | c
  · exact tl_of (B := Head0.wide) (d := 1) (t := 1353) (v := 1073) e (by rw [c]; decide) (by rw [c]; decide) B01_eq C01_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS2_4_ok)
  · exact tl_of (B := Head0.wide) (d := 0) (t := 1353) (v := 1073) e (by rw [c]; decide) (by rw [c]; decide) B00_eq C00_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS2_8_ok)
theorem FP2_ok (e : Lf) (h : e.val % 4 = 0) (he : e ≠ 0) : T1OK 28 (P512S.wt e 4 (1353 / 1024) (1073 / 1024)) (t3 10 (tFP2 (rZ e))) := by
  refine t1_of (B := Head0.wide) (k := 4096) (t := 1353) (v := 1073) e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  rcases rZ_H e h he with c | c <;> rw [c]
  exacts [tFP2_4_ok, tFP2_8_ok]
theorem FQ2_ok (e : Lf) (h : e.val % 4 = 0) : T1OK 28 (P512S.wt e (1353 / 1024) (1353 / 1024) (1073 / 1024)) (t3 10 (tFQ2 0)) := by
  rw [wt_H h]; exact t1_of (B := Head0.wide) (k := 1353) (t := 1353) (v := 1073) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [rZ_0]; exact tFQ2_0_ok)
theorem FS3_ok (e : Lf) (h : e.val % 4 ≠ 0) : TLOK 28 e (P512S.wt e 1 (1179 / 1024) (1102 / 1024)) (fun N x z => t4 10 (tFS3 (rZ e)) N 0 x z) := by
  rcases rZ_D e h with c | c | c | c | c | c
  · exact tl_of (B := Head0.wide) (d := 3) (t := 1179) (v := 1102) e (by rw [c]; decide) (by rw [c]; decide) B03_eq C03_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS3_1_ok)
  · exact tl_of (B := Head0.wide) (d := 2) (t := 1179) (v := 1102) e (by rw [c]; decide) (by rw [c]; decide) B02_eq C02_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS3_2_ok)
  · exact tl_of (B := Head0.wide) (d := 1) (t := 1179) (v := 1102) e (by rw [c]; decide) (by rw [c]; decide) B01_eq C01_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS3_5_ok)
  · exact tl_of (B := Head0.wide) (d := 1) (t := 1179) (v := 1102) e (by rw [c]; decide) (by rw [c]; decide) B01_eq C01_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS3_6_ok)
  · exact tl_of (B := Head0.wide) (d := 0) (t := 1179) (v := 1102) e (by rw [c]; decide) (by rw [c]; decide) B00_eq C00_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS3_9_ok)
  · exact tl_of (B := Head0.wide) (d := 0) (t := 1179) (v := 1102) e (by rw [c]; decide) (by rw [c]; decide) B00_eq C00_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS3_10_ok)
theorem FP3_ok (e : Lf) (h : e.val % 4 ≠ 0) : T1OK 28 (P512S.wt e 4 (1179 / 1024) (1102 / 1024)) (t3 10 (tFP3 (rZ e))) := by
  refine t1_of (B := Head0.wide) (k := 4096) (t := 1179) (v := 1102) e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  rcases rZ_D e h with c | c | c | c | c | c <;> rw [c]
  exacts [tFP3_1_ok, tFP3_2_ok, tFP3_5_ok, tFP3_6_ok, tFP3_9_ok, tFP3_10_ok]
theorem FQ3_ok (e : Lf) (h : e.val % 4 ≠ 0) : T1OK 28 (P512S.wt e (1179 / 1024) (1179 / 1024) (1102 / 1024)) (t3 10 (tFQ3 (rZ e))) := by
  refine t1_of (B := Head0.wide) (k := 1179) (t := 1179) (v := 1102) e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  rcases rZ_D e h with c | c | c | c | c | c <;> rw [c]
  exacts [tFQ3_1_ok, tFQ3_2_ok, tFQ3_5_ok, tFQ3_6_ok, tFQ3_9_ok, tFQ3_10_ok]
theorem FS4_ok (e : Lf) (h : e.val % 4 ≠ 0) : TLOK 28 e (P512S.wt e 1 (1213 / 1024) (1073 / 1024)) (fun N x z => t4 10 (tFS4 (rZ e)) N 0 x z) := by
  rcases rZ_D e h with c | c | c | c | c | c
  · exact tl_of (B := Head0.wide) (d := 3) (t := 1213) (v := 1073) e (by rw [c]; decide) (by rw [c]; decide) B03_eq C03_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS4_1_ok)
  · exact tl_of (B := Head0.wide) (d := 2) (t := 1213) (v := 1073) e (by rw [c]; decide) (by rw [c]; decide) B02_eq C02_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS4_2_ok)
  · exact tl_of (B := Head0.wide) (d := 1) (t := 1213) (v := 1073) e (by rw [c]; decide) (by rw [c]; decide) B01_eq C01_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS4_5_ok)
  · exact tl_of (B := Head0.wide) (d := 1) (t := 1213) (v := 1073) e (by rw [c]; decide) (by rw [c]; decide) B01_eq C01_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS4_6_ok)
  · exact tl_of (B := Head0.wide) (d := 0) (t := 1213) (v := 1073) e (by rw [c]; decide) (by rw [c]; decide) B00_eq C00_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS4_9_ok)
  · exact tl_of (B := Head0.wide) (d := 0) (t := 1213) (v := 1073) e (by rw [c]; decide) (by rw [c]; decide) B00_eq C00_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tFS4_10_ok)
theorem FP4_ok (e : Lf) (h : e.val % 4 ≠ 0) : T1OK 28 (P512S.wt e 4 (1213 / 1024) (1073 / 1024)) (t3 10 (tFP4 (rZ e))) := by
  refine t1_of (B := Head0.wide) (k := 4096) (t := 1213) (v := 1073) e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  rcases rZ_D e h with c | c | c | c | c | c <;> rw [c]
  exacts [tFP4_1_ok, tFP4_2_ok, tFP4_5_ok, tFP4_6_ok, tFP4_9_ok, tFP4_10_ok]
theorem FQ4_ok (e : Lf) (h : e.val % 4 ≠ 0) : T1OK 28 (P512S.wt e (1213 / 1024) (1213 / 1024) (1073 / 1024)) (t3 10 (tFQ4 (rZ e))) := by
  refine t1_of (B := Head0.wide) (k := 1213) (t := 1213) (v := 1073) e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  rcases rZ_D e h with c | c | c | c | c | c <;> rw [c]
  exacts [tFQ4_1_ok, tFQ4_2_ok, tFQ4_5_ok, tFQ4_6_ok, tFQ4_9_ok, tFQ4_10_ok]
theorem PSH_ok (e : Lf) (h : e.val % 4 = 0) (he : e ≠ 0) : TLOK 28 e (P512S.wt e 1 ((1229 / 1024) ^ 2) 1) (fun N x z => t4 10 (tPSx (rZ e)) N 0 x z) := by
  rcases rZ_H e h he with c | c
  · rw [c]; exact tl_of (B := Head0.wide) (d := 1) (t := 1476) (v := 1024) (T := tPS_4) e (by rw [c]; decide) (by rw [c]; decide) B01_eq C01_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tPS_4_ok)
  · rw [c]; exact tl_of (B := Head0.wide) (d := 0) (t := 1476) (v := 1024) (T := tPS_8) e (by rw [c]; decide) (by rw [c]; decide) B00_eq C00_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tPS_8_ok)
theorem PPH_ok (e : Lf) (h : e.val % 4 = 0) (he : e ≠ 0) : T1OK 28 (P512S.wt e 4 ((1229 / 1024) ^ 2) 1) (t3 10 (tPPx (rZ e))) := by
  refine t1_of (B := Head0.wide) (k := 4096) (t := 1476) (v := 1024) e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  rcases rZ_H e h he with c | c <;> rw [c]
  exacts [tPP_4_ok, tPP_8_ok]
theorem PSD_ok (e : Lf) (h : e.val % 4 ≠ 0) : TLOK 28 e (P512S.wt e 1 (1229 / 1024) 1) (fun N x z => t4 10 (tPSx (rZ e)) N 0 x z) := by
  rcases rZ_D e h with c | c | c | c | c | c
  · rw [c]; exact tl_of (B := Head0.wide) (d := 3) (t := 1229) (v := 1024) (T := tPS_1) e (by rw [c]; decide) (by rw [c]; decide) B03_eq C03_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tPS_1_ok)
  · rw [c]; exact tl_of (B := Head0.wide) (d := 2) (t := 1229) (v := 1024) (T := tPS_2) e (by rw [c]; decide) (by rw [c]; decide) B02_eq C02_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tPS_2_ok)
  · rw [c]; exact tl_of (B := Head0.wide) (d := 1) (t := 1229) (v := 1024) (T := tPS_5) e (by rw [c]; decide) (by rw [c]; decide) B01_eq C01_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tPS_5_ok)
  · rw [c]; exact tl_of (B := Head0.wide) (d := 1) (t := 1229) (v := 1024) (T := tPS_6) e (by rw [c]; decide) (by rw [c]; decide) B01_eq C01_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tPS_6_ok)
  · rw [c]; exact tl_of (B := Head0.wide) (d := 0) (t := 1229) (v := 1024) (T := tPS_9) e (by rw [c]; decide) (by rw [c]; decide) B00_eq C00_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tPS_9_ok)
  · rw [c]; exact tl_of (B := Head0.wide) (d := 0) (t := 1229) (v := 1024) (T := tPS_10) e (by rw [c]; decide) (by rw [c]; decide) B00_eq C00_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c]; exact tPS_10_ok)
theorem PPD_ok (e : Lf) (h : e.val % 4 ≠ 0) : T1OK 28 (P512S.wt e 4 (1229 / 1024) 1) (t3 10 (tPPx (rZ e))) := by
  refine t1_of (B := Head0.wide) (k := 4096) (t := 1229) (v := 1024) e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  rcases rZ_D e h with c | c | c | c | c | c <;> rw [c]
  exacts [tPP_1_ok, tPP_2_ok, tPP_5_ok, tPP_6_ok, tPP_9_ok, tPP_10_ok]
theorem PQH_ok (e : Lf) (h : e.val % 4 = 0) : T1OK 28 (P512S.wt e ((1229 / 1024) ^ 2) ((1229 / 1024) ^ 2) 1) (t3 10 (tPQx 0)) := by
  rw [wt_H h]; exact t1_of (B := Head0.wide) (k := 1476) (t := 1476) (v := 1024) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [rZ_0]; exact tPQ_0_ok)
theorem PQD_ok (e : Lf) (h : e.val % 4 ≠ 0) : T1OK 28 (P512S.wt e (1229 / 1024) (1229 / 1024) 1) (t3 10 (tPQx (rZ e))) := by
  refine t1_of (B := Head0.wide) (k := 1229) (t := 1229) (v := 1024) e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  rcases rZ_D e h with c | c | c | c | c | c <;> rw [c]
  exacts [tPQ_1_ok, tPQ_2_ok, tPQ_5_ok, tPQ_6_ok, tPQ_9_ok, tPQ_10_ok]
/-- **The local tables of round 0.** -/
theorem L0_ok {X : R1T} (w : W1 X) : Valid 28 X L0 where
  k2 := by rw [w.kO]; exact t2_of (B := Head0.wide) (k := 1024) (t := 1382) (v := 1024) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [rZ_0]; exact Head0.tK2_ok)
  j := by
    rw [w.kM]
    exact tg_of (B := Head0.wide) (B' := Head0.wide) (k := 1024) (t := 1434) (v := 1024) PI_eq 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [rZ_0]; exact tJ0_ok0) (by rw [rZ_0]; exact tJ0b_ok)
  ku := by rw [w.kU]; exact t1_of (B := Head0.wide) (k := 1024) (t := 1229) (v := 1024) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [rZ_0]; exact Head0.tKU_ok)
  fs e he f hf := by
    obtain ⟨i0, i1, i2, i3, i4⟩ := ixF_ok f
    unfold R1T.fs at hf
    split_ifs at hf with h
    · rcases w.fH f hf with c | c | c <;> simp only [Prod.mk.injEq] at c <;> obtain ⟨c1, c2, c3⟩ := c
      · rw [c2, c3]; simp only [L0, pF, i0 c2 c3]; exact FS0_ok e h he
      · rw [c2, c3]; simp only [L0, pF, i1 c2 c3]; exact FS1_ok e h he
      · rw [c2, c3]; simp only [L0, pF, i2 c2 c3]; exact FS2_ok e h he
    · rcases w.fD f hf with c | c <;> simp only [Prod.mk.injEq] at c <;> obtain ⟨c1, c2, c3⟩ := c
      · rw [c2, c3]; simp only [L0, pF, i3 c2 c3]; exact FS3_ok e h
      · rw [c2, c3]; simp only [L0, pF, i4 c2 c3]; exact FS4_ok e h
  fp e he f hf := by
    obtain ⟨i0, i1, i2, i3, i4⟩ := ixF_ok f
    unfold R1T.fs at hf
    split_ifs at hf with h
    · rcases w.fH f hf with c | c | c <;> simp only [Prod.mk.injEq] at c <;> obtain ⟨c1, c2, c3⟩ := c
      · rw [c1, c2, c3]; simp only [L0, pF, i0 c2 c3]; exact FP0_ok e h he
      · rw [c1, c2, c3]; simp only [L0, pF, i1 c2 c3]; exact FP1_ok e h he
      · rw [c1, c2, c3]; simp only [L0, pF, i2 c2 c3]; exact FP2_ok e h he
    · rcases w.fD f hf with c | c <;> simp only [Prod.mk.injEq] at c <;> obtain ⟨c1, c2, c3⟩ := c
      · rw [c1, c2, c3]; simp only [L0, pF, i3 c2 c3]; exact FP3_ok e h
      · rw [c1, c2, c3]; simp only [L0, pF, i4 c2 c3]; exact FP4_ok e h
  fq e f hf := by
    obtain ⟨i0, i1, i2, i3, i4⟩ := ixF_ok f
    unfold R1T.fs at hf
    split_ifs at hf with h
    · rcases w.fH f hf with c | c | c <;> simp only [Prod.mk.injEq] at c <;> obtain ⟨c1, c2, c3⟩ := c
      · rw [c2, c3]; simp only [L0, if_pos h, pF, i0 c2 c3]; exact FQ0_ok e h
      · rw [c2, c3]; simp only [L0, if_pos h, pF, i1 c2 c3]; exact FQ1_ok e h
      · rw [c2, c3]; simp only [L0, if_pos h, pF, i2 c2 c3]; exact FQ2_ok e h
    · rcases w.fD f hf with c | c <;> simp only [Prod.mk.injEq] at c <;> obtain ⟨c1, c2, c3⟩ := c
      · rw [c2, c3]; simp only [L0, if_neg h, pF, i3 c2 c3]; exact FQ3_ok e h
      · rw [c2, c3]; simp only [L0, if_neg h, pF, i4 c2 c3]; exact FQ4_ok e h
  ps e he := by
    unfold R1T.kk
    rw [w.kh]
    by_cases h : e.val % 4 = 0
    · simp only [L0, if_pos h]; exact PSH_ok e h he
    · simp only [L0, if_neg h]; exact PSD_ok e h
  pp e he := by
    unfold R1T.kk
    rw [w.kb, w.kh]
    by_cases h : e.val % 4 = 0
    · simp only [L0, if_pos h]; exact PPH_ok e h he
    · simp only [L0, if_neg h]; exact PPD_ok e h
  pq e := by
    unfold R1T.kk
    rw [w.kh]
    by_cases h : e.val % 4 = 0
    · simp only [L0, if_pos h]; exact PQH_ok e h
    · simp only [L0, if_neg h]; exact PQD_ok e h
theorem weights (D : P512P.Dt1) : W1 D.X where
  kO := rfl
  kM := rfl
  kU := rfl
  kb := rfl
  kh := rfl
  fH f hf := by
    simp only [P512P.Dt1.X, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl|rfl|rfl
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  fD f hf := by
    simp only [P512P.Dt1.X, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl|rfl
    exacts [Or.inl rfl, Or.inr rfl]

theorem occupancy (D : P512P.Dt1) : Valid 28 D.X L0 := L0_ok (weights D)
end
end Pair54.Local11
end

section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Local11
open Row P512K P512P P512S
noncomputable section

def Head (c : Cut) : Prop :=
  ∀ D : Dt1, P512Z.LcOK L0 D c.A ∧ P512Z.LgOK L0 D c.A.J c.mult c.G

theorem choose {S : St} {c w : Ck} {A : Ls0} {i : Nat}
    (sh : A.SH = Wide.sPH) (sd : A.SD = Wide.sPD) (s : A.S = Wide.L0r.S)
    (k : ∀ j < 5, bd3 (2 ^ 60) (P512G.get [] A.K j) = true) :
    Head (chooseCut S c w A i) := by
  intro D
  have h := z_lc D
  have a : P512Z.LcOK L0 D A :=
    ⟨k,by rw [s]; exact h.S,by rw [sh]; exact h.SH,by rw [sd]; exact h.SD⟩
  unfold chooseCut
  split_ifs
  · exact ⟨a,⟨(z_lg1 D).K2, fun ne => (ne rfl).elim, (z_lg1 D).KU, (z_lg1 D).FP,
      (z_lg1 D).FQ, (z_lg1 D).PPH, (z_lg1 D).PPD, (z_lg1 D).PQH, (z_lg1 D).PQD⟩⟩
  · exact ⟨h,z_lg1 D⟩
  · exact ⟨h,z_lg2 D⟩

theorem head28 (i : Nat) : Head (selected 28 i) := by
  rw [selected]
  refine choose (A := Split.L0r) rfl rfl rfl ?_
  intro j hj
  interval_cases j <;> decide +kernel
theorem head27 (i : Nat) : Head (selected 27 i) := by
  rw [selected]
  refine choose (A := Split.Test27.L0r) rfl rfl rfl ?_
  intro j hj
  interval_cases j <;> decide +kernel
theorem head26 (i : Nat) : Head (selected 26 i) := by
  rw [selected]
  refine choose (A := Split.Test26.L0r) rfl rfl rfl ?_
  intro j hj
  interval_cases j <;> decide +kernel
theorem head25 (i : Nat) : Head (selected 25 i) := by
  rw [selected]
  refine choose (A := Split.Test25.L0r) rfl rfl rfl ?_
  intro j hj
  interval_cases j <;> decide +kernel
theorem head24 (i : Nat) : Head (selected 24 i) := by
  rw [selected]
  refine choose (A := Split.Test24.L0r) rfl rfl rfl ?_
  intro j hj
  interval_cases j <;> decide +kernel
theorem head23 (i : Nat) : Head (selected 23 i) := by
  rw [selected]
  refine choose (A := Split.Test23.L0r) rfl rfl rfl ?_
  intro j hj
  interval_cases j <;> decide +kernel
theorem head22 (i : Nat) : Head (selected 22 i) := by
  rw [selected]
  refine choose (A := Split.Test22.L0r) rfl rfl rfl ?_
  intro j hj
  interval_cases j <;> decide +kernel
theorem head21 (i : Nat) : Head (selected 21 i) := by
  rw [selected]
  refine choose (A := Split.Test21.L0r) rfl rfl rfl ?_
  intro j hj
  interval_cases j <;> decide +kernel
theorem head20 (i : Nat) : Head (selected 20 i) := by
  rw [selected]
  refine choose (A := Split.Test20.L0r) rfl rfl rfl ?_
  intro j hj
  interval_cases j <;> decide +kernel
theorem head19 (i : Nat) : Head (selected 19 i) := by
  rw [selected]
  refine choose (A := Split.Test19.L0r) rfl rfl rfl ?_
  intro j hj
  interval_cases j <;> decide +kernel
theorem head18 (i : Nat) : Head (selected 18 i) := by
  rw [selected]
  refine choose (A := Split.Test18.L0r) rfl rfl rfl ?_
  intro j hj
  interval_cases j <;> decide +kernel
theorem head17 (i : Nat) : Head (selected 17 i) := by
  rw [selected]
  refine choose (A := Split.Test17.L0r) rfl rfl rfl ?_
  intro j hj
  interval_cases j <;> decide +kernel
theorem head16 (i : Nat) : Head (selected 16 i) := by
  rw [selected]
  refine choose (A := Split.Test16.L0r) rfl rfl rfl ?_
  intro j hj
  interval_cases j <;> decide +kernel
theorem head15 (i : Nat) : Head (selected 15 i) := by
  rw [selected]
  refine choose (A := Split.Test15.L0r) rfl rfl rfl ?_
  intro j hj
  interval_cases j <;> decide +kernel
theorem head14 (i : Nat) : Head (selected 14 i) := by
  rw [selected]
  refine choose (A := Split.Test14.L0r) rfl rfl rfl ?_
  intro j hj
  interval_cases j <;> decide +kernel
theorem head13 (i : Nat) : Head (selected 13 i) := by
  rw [selected]
  refine choose (A := Split.Test13.L0r) rfl rfl rfl ?_
  intro j hj
  interval_cases j <;> decide +kernel
theorem head12 (i : Nat) : Head (selected 12 i) := by
  rw [selected]
  refine choose (A := Split.Test12.L0r) rfl rfl rfl ?_
  intro j hj
  interval_cases j <;> decide +kernel
theorem head11 (i : Nat) : Head (selected 11 i) := by
  rw [selected]
  refine choose (A := Split.Test11.L0r) rfl rfl rfl ?_
  intro j hj
  interval_cases j <;> decide +kernel
theorem head10 (i : Nat) : Head (selected 10 i) := by
  rw [selected]
  refine choose (A := Split.Test10.L0r) rfl rfl rfl ?_
  intro j hj
  interval_cases j <;> decide +kernel
theorem head9 (i : Nat) : Head (selected 9 i) := by
  rw [selected]
  refine choose (A := Split.Test9.L0r) rfl rfl rfl ?_
  intro j hj
  interval_cases j <;> decide +kernel
theorem head8 (i : Nat) : Head (selected 8 i) := by
  rw [selected]
  refine choose (A := Split.Test8.L0r) rfl rfl rfl ?_
  intro j hj
  interval_cases j <;> decide +kernel
theorem head7 (i : Nat) : Head (selected 7 i) := by
  rw [selected]
  refine choose (A := Split.Test7.L0r) rfl rfl rfl ?_
  intro j hj
  interval_cases j <;> decide +kernel
theorem head6 (i : Nat) : Head (selected 6 i) := by
  rw [selected]
  refine choose (A := Split.Test6.L0r) rfl rfl rfl ?_
  intro j hj
  interval_cases j <;> decide +kernel
theorem head5 (i : Nat) : Head (selected 5 i) := by
  rw [selected]
  refine choose (A := Split.Test5.L0r) rfl rfl rfl ?_
  intro j hj
  interval_cases j <;> decide +kernel
theorem head4 (i : Nat) : Head (selected 4 i) := by
  rw [selected]
  refine choose (A := Split.Test4.L0r) rfl rfl rfl ?_
  intro j hj
  interval_cases j <;> decide +kernel
theorem head3 (i : Nat) : Head (selected 3 i) := by
  rw [selected]
  refine choose (A := Split.Test3.L0r) rfl rfl rfl ?_
  intro j hj
  interval_cases j <;> decide +kernel
theorem head2 (i : Nat) : Head (selected 2 i) := by
  rw [selected]
  refine choose (A := Split.Test2.L0r) rfl rfl rfl ?_
  intro j hj
  interval_cases j <;> decide +kernel
theorem allHeads {q : Nat} (lo : 2 ≤ q) (hi : q ≤ 28) (i : Nat) : Head (selected q i) := by
  interval_cases q
  · exact head2 i
  · exact head3 i
  · exact head4 i
  · exact head5 i
  · exact head6 i
  · exact head7 i
  · exact head8 i
  · exact head9 i
  · exact head10 i
  · exact head11 i
  · exact head12 i
  · exact head13 i
  · exact head14 i
  · exact head15 i
  · exact head16 i
  · exact head17 i
  · exact head18 i
  · exact head19 i
  · exact head20 i
  · exact head21 i
  · exact head22 i
  · exact head23 i
  · exact head24 i
  · exact head25 i
  · exact head26 i
  · exact head27 i
  · exact head28 i

theorem price_bound {q i : Nat} (lo : 2 ≤ q) (hi : q ≤ 28) (route : i < 3) :
    price q (selected q i) L0 ≤ Loss.units 320 (Window.source7 i q).raw := by
  have h := allHeads lo hi i (hand q (selected q i))
  exact paid hi (cuts lo hi route) h.1 h.2

-- The remaining raw inequality is about the actual off-diagonal path sum.
def PathBound (U q i : Nat) :=
  paths (exactLaw (U := U) (q := q)) ≤ price q (selected q i) L0

theorem raw {U q i : Nat} (lo : 2 ≤ q) (hi : q ≤ 28) (route : i < 3)
    (path : PathBound U q i) : PairLe U q (Loss.units 320 (Window.source7 i q).raw) := by
  unfold PairLe
  rw [raw_eq]
  exact le_trans path (price_bound lo hi route)

end
end Pair54.Local11
namespace Pair54.Local11
open Row P512G Finset ShrincsGolfCandidate.CodeW
noncomputable section
attribute [local instance 10] Classical.propDecidable
variable {U q : ℕ} {r : Fin 15}

def headRank (hr : r.val < 2) : Slot r ≃ Rank where
  toFun := rank hr
  invFun v := (⟨0,by split <;> decide⟩,⟨v.val,by simpa [hr] using v.isLt⟩)
  left_inv a := Prod.ext (Fin.ext (by change 0 = a.1.val; have h : a.1.val < 1 := (by simpa [show r.val < 14 by omega] using a.1.isLt); omega)) rfl
  right_inv _ := rfl

theorem restrict_mean (M : Finset (Fin q)) (hr : r.val < 2) (f : (M → Rank) → ℚ) :
    umean (Fin q → Slot r) (fun b => f (fun i => rank hr (b i))) = umean (M → Rank) f := by
  let e := (Equiv.arrowCongr (Equiv.refl (Fin q)) (headRank hr)).trans
    (Equiv.piEquivPiSubtypeProd (fun i => i ∈ M) (fun _ => Rank))
  refine (umean_equiv e (fun x => f x.1)).trans ?_
  rw [umean_prod]
  simp only [umean_const]


-- Children of two head owners can coincide only in the same residue class modulo 32.
def peers (o : Fin q → ℕ) (a : ℕ) :=
  univ.filter fun i => o i % 32 = a % 32
def exactSet (o : Fin q → ℕ) (a : ℕ) := univ.filter fun i => o i = a
def withinOwner (o : Fin q → ℕ) (a : ℕ) : Finset (peers o a) :=
  univ.filter fun i => o i.val = a
def indexSet (o : Fin q → ℕ) (a : ℕ) : withinOwner o a ≃ exactSet o a where
  toFun i := ⟨i.val.val,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp i.property).2⟩⟩
  invFun i :=
    let h := (mem_filter.mp i.property).2
    ⟨⟨i.val,mem_filter.mpr ⟨mem_univ _,congrArg (· % 32) h⟩⟩,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def byOwner (v : Visitors U q) (r : Fin 15) := fun i => own (v i) r.val
theorem grouped (hr : r.val < 2) {s : Bool} {v : Visitors U q} {p : Pth U}
    {b : Fin q → Slot r} {a : Slot r} (h : direct s v p r b a) :
    P512G.cov (digits (book U s r.val)) (withinOwner (byOwner v r) (own p r.val)) (digits (book U s r.val) (rank hr a))
      (tip hr p) (fun i => tip hr (v i.val)) (fun i => rank hr (b i.val.val)) := by
  intro k hk
  have hk := mem_range.mp hk
  have hl : roundL r.val = 4 := if_pos hr
  have h14 : r.val < 14 := by omega
  rcases h.2 k (by simpa only [if_pos h14,hl] using hk) with ⟨i,hi,hh⟩ | ⟨_,ho⟩
  · left
    refine ⟨⟨⟨i,mem_filter.mpr ⟨mem_univ _,congrArg (· % 32) hi⟩⟩,mem_filter.mpr ⟨mem_univ _,hi⟩⟩,?_⟩
    have d := depth (tip hr p) (tip hr (v i)) k hk
    simp only [help,leaf,hl,if_pos h14] at hh
    rcases hh with ⟨ha,hb⟩ | ⟨e,_⟩
    · exact ⟨d.1.mp ha,hb.imp (fun hn => d.2.mp ⟨ha,hn⟩) id⟩
    · omega
  · right
    intro x hx
    have d := (depth (tip hr p) x k hk).2.mpr (mem_Dk.mp hx)
    rw [hl] at ho
    obtain ⟨i,hi⟩ := ho x.val x.isLt d.1 d.2
    rw [own] at hi
    unfold ShrincsGolfCandidate.CodeW.child at hi
    rw [hl] at hi
    have hu := (tip hr (v i)).isLt
    change lf (v i) r.val < 16 at hu
    norm_num at hi
    have same : own (v i) r.val % 32 = own p r.val % 32 := by omega
    refine ⟨⟨i,mem_filter.mpr ⟨mem_univ _,same⟩⟩,Fin.ext ?_⟩
    change lf (v i) r.val = x.val
    omega
def probAt {Z : Type} [Fintype Z] [DecidableEq Z] (ws : Row.CDF.Words) (M : Finset Z) (l : Lf) (z : Z → Lf) (b : M → Rank) :=
  umean Rank fun a => (ind (P512G.cov (digits ws) M (digits ws a) l z b) : ℚ)

theorem shared {Z : Type} [Fintype Z] [DecidableEq Z] (ws : Row.CDF.Words) (M : Finset Z) (l m : Lf) (z : Z → Lf) :
    umean (M → Rank) (fun b => probAt ws M l z b * probAt ws M m z b) =
      (cn2 (digits ws) M l m z : ℚ) / (Fintype.card Rank : ℚ) ^ (M.card + 2) := by
  unfold probAt umean cn2
  rw [Fintype.card_fun, Fintype.card_coe, pow_add, pow_two]
  push_cast
  simp only [div_mul_div_comm, ← sum_div, sum_mul_sum]
  rw [div_div]
  <;> rw [mul_comm _ ((Fintype.card Rank : ℚ) ^ M.card)]

theorem average {Z : Type} [Fintype Z] [DecidableEq Z] (ws : Row.CDF.Words) (M : Finset Z) (l : Lf) (z : Z → Lf) :
    umean (M → Rank) (probAt ws M l z) =
      (c1 (digits ws) M l z : ℚ) / (Fintype.card Rank : ℚ) ^ (M.card + 1) := by
  unfold probAt umean c1
  rw [Fintype.card_fun, Fintype.card_coe, pow_succ]
  push_cast
  rw [← sum_div, sum_comm, div_div]
  <;> rw [mul_comm _ ((Fintype.card Rank : ℚ) ^ M.card)]


def localTest (ws : Row.CDF.Words) (o : Fin q → ℕ) (a : ℕ) (l : Lf) (z : Fin q → Lf)
    (b : exactSet o a → Rank) :=
  probAt ws (withinOwner o a) l (fun i => z i.val) (fun i => b (indexSet o a i))

def firstMoment (ws : Row.CDF.Words) (o : Fin q → ℕ) (a : ℕ) (l : Lf) (z : Fin q → Lf) :=
  let M := withinOwner o a
  (c1 (digits ws) M l (fun i => z i.val) : ℚ) / (Fintype.card Rank : ℚ) ^ (M.card + 1)

def pairMoment (ws : Row.CDF.Words) (o : Fin q → ℕ) (a : ℕ) (l m : Lf) (z : Fin q → Lf) :=
  let M := withinOwner o a
  (cn2 (digits ws) M l m (fun i => z i.val) : ℚ) / (Fintype.card Rank : ℚ) ^ (M.card + 2)

theorem localSingle (ws : Row.CDF.Words) (o : Fin q → ℕ) (a : ℕ) (l : Lf) (z : Fin q → Lf) :
    umean (exactSet o a → Rank) (localTest ws o a l z) = firstMoment ws o a l z := by
  refine (umean_equiv (Equiv.arrowCongr (indexSet o a).symm (Equiv.refl Rank))
    (probAt ws (withinOwner o a) l (fun i => z i.val))).trans ?_
  exact average _ _ _ _

theorem localPair (ws : Row.CDF.Words) (o : Fin q → ℕ) (a : ℕ) (l m : Lf) (z : Fin q → Lf) :
    umean (exactSet o a → Rank) (fun b => localTest ws o a l z b * localTest ws o a m z b) =
      pairMoment ws o a l m z := by
  refine (umean_equiv (Equiv.arrowCongr (indexSet o a).symm (Equiv.refl Rank))
    (fun b => probAt ws (withinOwner o a) l (fun i => z i.val) b *
      probAt ws (withinOwner o a) m (fun i => z i.val) b)).trans ?_
  exact shared _ _ _ _ _
theorem direct_le (hr : r.val < 2) (s : Bool) (v : Visitors U q) (p : Pth U) (b : Fin q → Slot r) :
    frac s v p r b ≤ localTest (book U s r.val) (byOwner v r) (own p r.val) (tip hr p)
      (fun i => tip hr (v i)) (fun i => rank hr (b i)) := by
  unfold localTest probAt
  rw [← umean_equiv (headRank hr)]
  refine umean_mono fun a => ?_
  split
  next h => erw [show (headRank hr) a = rank hr a by rfl, ind_t (grouped hr h),Int.cast_one]
  next => exact (by norm_cast; exact ind_nonneg _)

theorem sameOwner {p y : Pth U} (s t : Bool) (v : Visitors U q)
    (hr : r.val < 2) (h : own p r.val = own y r.val)
    (he : book U s r.val = book U t r.val) :
    joint s t v p y r ≤
      pairMoment (book U s r.val) (byOwner v r) (own p r.val) (tip hr p) (tip hr y)
        (fun i => tip hr (v i)) := by
  rw [← localPair, ← restrict_mean (exactSet (byOwner v r) (own p r.val)) hr]
  refine umean_mono fun b => ?_
  have z := direct_le hr t v y b
  rw [← he, ← h] at z
  exact mul_le_mul (direct_le hr s v p b) z (umean_nonneg fun a => by split <;> norm_num)
    (umean_nonneg fun _ => (by norm_cast; exact ind_nonneg _))

theorem separate (M N : Finset (Fin q)) (hd : Disjoint M N)
    (f : (M → Rank) → ℚ) (g : (N → Rank) → ℚ) :
    umean (Fin q → Rank) (fun b => f (fun i => b i) * g (fun i => b i)) =
    umean (M → Rank) f * umean (N → Rank) g := by
  let e := Equiv.piEquivPiSubtypeProd (fun i : Fin q => i ∈ M) (fun _ => Rank)
  let proj := fun a : ({i : Fin q // i ∉ M} → Rank) => fun i : N =>
    a ⟨i.val,disjoint_right.mp hd i.property⟩

  calc
    _ = umean ((M → Rank) × ({i : Fin q // i ∉ M} → Rank)) (fun x => f x.1 * g (proj x.2)) :=
      umean_equiv e (fun x => f x.1 * g (proj x.2))
    _ = umean (M → Rank) f * umean _ (fun a => g (proj a)) := by
      exact umean_prod_mul f (fun a => g (proj a))
    _ = _ := by
      congr 1
      have eq := umean_equiv e (fun x => g (proj x.2))
      rw [umean_prod] at eq; simp only [umean_const] at eq
      rw [← eq]
      let e' := Equiv.piEquivPiSubtypeProd (fun i : Fin q => i ∈ N) (fun _ => Rank)
      refine (umean_equiv e' (fun x => g x.1)).trans ?_
      rw [umean_prod]; simp only [umean_const]

theorem different {p y : Pth U} (s t : Bool) (v : Visitors U q)
    (hr : r.val < 2) (h : own p r.val ≠ own y r.val) :
    joint s t v p y r ≤
      firstMoment (book U s r.val) (byOwner v r) (own p r.val) (tip hr p) (fun i => tip hr (v i)) *
      firstMoment (book U t r.val) (byOwner v r) (own y r.val) (tip hr y) (fun i => tip hr (v i)) := by
  have hd : Disjoint (exactSet (byOwner v r) (own p r.val)) (exactSet (byOwner v r) (own y r.val)) :=
    disjoint_left.mpr fun _ a b => h ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  rw [← localSingle, ← localSingle, ← separate _ _ hd]
  let e := Equiv.arrowCongr (Equiv.refl (Fin q)) (headRank hr)
  rw [← umean_equiv e]
  exact umean_mono fun b => mul_le_mul (direct_le hr s v p b) (direct_le hr t v y b)
    (umean_nonneg fun a => by split <;> norm_num)
    (umean_nonneg fun _ => (by norm_cast; exact ind_nonneg _))

-- Keep labels fixed during each sum. A pointwise maximum of two books would
-- charge the worse one separately for every realization of the visitor leaves.
def charge (v : Visitors U q) (p y : Pth U) (r : Fin 15) : ℚ :=
  if hr : r.val < 2 then
    let o := byOwner v r
    let l := tip hr p
    let m := tip hr y
    let z := fun i => tip hr (v i)
    if own p r.val = own y r.val then
      pairMoment (book U (lane p) r.val) o (own p r.val) l m z
    else firstMoment (book U (lane p) r.val) o (own p r.val) l z *
      firstMoment (book U (lane y) r.val) o (own y r.val) m z
  else exactLaw v p y r

theorem dominates (v : Visitors U q) (p y : Pth U) (r : Fin 15) :
    exactLaw v p y r ≤ charge v p y r := by
  unfold charge
  split
  next hr =>
    dsimp only
    split
    next h =>
      apply sameOwner _ _ _ hr h
      rcases (show r.val = 0 ∨ r.val = 1 by omega) with hz|ho
      · rw [hz]; rfl
      · rw [ho] at h
        rw [same_lane y p h]
    next h => exact different _ _ _ hr h
  next => exact le_rfl

theorem reduce_paths : paths (exactLaw (U := U) (q := q)) ≤ paths (charge (U := U) (q := q)) := by
  refine umean_mono fun v => umean_mono fun p => sum_le_sum fun y _ => ?_
  split
  · exact le_rfl
  have h (s : Bool) (z : Pth U) (r : Fin 15) (b : Fin q → Slot r) :
      0 ≤ frac s v z r b := umean_nonneg fun _ => by split <;> norm_num
  exact prod_le_prod (fun r _ => umean_nonneg fun b =>
    mul_nonneg (h _ _ _ b) (h _ _ _ b)) (fun r _ => dominates v p y r)
end
end Pair54.Local11
namespace Pair54.Local11
open Row P512G Finset ShrincsGolfCandidate.CodeW
noncomputable section
variable {U q : ℕ}

-- The first path is averaged. The second is summed, including its suffix.
def cost {A : Type} [Fintype A] (f : (Fin q → A) → A → A → ℚ) :=
  umean (Fin q → A) fun w => umean A fun x => ∑ y, f w x y

theorem cost_congr {A : Type} [Fintype A] {f g : (Fin q → A) → A → A → ℚ}
    (h : ∀ w x y, f w x y = g w x y) : cost f = cost g :=
  congrArg cost (funext fun w => funext fun x => funext fun y => h w x y)

theorem pull {A : Type} [Fintype A] (c : ℚ) (f : (Fin q → A) → A → A → ℚ) :
    cost (fun w x y => c * f w x y) = c * cost f := by
  simp only [cost, ← mul_sum, umean_mul_left]

theorem switch {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℚ) :
    (umean A fun a => umean B (f a)) = umean B fun b => umean A fun a => f a b := by
  unfold umean
  rw [← sum_div, ← sum_div, sum_comm, div_div, div_div, mul_comm]

theorem disintegrate {A B V : Type} [Fintype A] [Fintype B] [Fintype V] (e : A × B ≃ V)
    (f : (Fin q → V) → V → V → ℚ) :
    cost f = cost (fun w x y => cost (fun z t u =>
      f (fun i => e (w i,z i)) (e (x,t)) (e (y,u)))) := by
  let d := (Equiv.arrowProdEquivProdArrow (Fin q) (fun _ => A) (fun _ => B)).symm.trans
    (Equiv.arrowCongr (Equiv.refl _) e)
  unfold cost
  rw [← umean_equiv d, umean_prod]
  refine umean_congr fun w => ?_
  simp_rw [← umean_equiv e, umean_prod, ← e.sum_comp, Fintype.sum_prod_type]
  rw [switch]
  refine umean_congr fun x => ?_
  simp_rw [umean_sum]
  rfl

abbrev Start (U : ℕ) := Fin U × Lf
abbrev Rest := (i : Fin 13) → Fin (2 ^ roundL i.succ)
abbrev Back := (i : Fin 12) → Fin (2 ^ roundL i.succ.succ)

def split0 : Start U × Rest ≃ Pth U :=
  (Equiv.prodAssoc (Fin U) Lf Rest).trans (Equiv.prodCongr (Equiv.refl _)
    (Fin.consEquiv (fun i : Fin 14 => Fin (2 ^ roundL i))))
def split1 : Lf × Back ≃ Rest :=
  Fin.consEquiv (fun i : Fin 13 => Fin (2 ^ roundL i.succ))
def make (x : Start U) (l : Lf) (t : Back) := split0 (x,split1 (l,t))

def front (w : Fin q → Start U) (x y : Start U) :=
  let o := fun i => (w i).1.val
  let z := fun i => (w i).2
  if x.1.val = y.1.val then pairMoment Row.first o x.1.val x.2 y.2 z
  else firstMoment Row.first o x.1.val x.2 z * firstMoment Row.first o y.1.val y.2 z

def owner1 (x : Start U) := child 0 x.1.val x.2.val
def label (x : Start U) := decide (x.1.val / 2 % 8 < 3)
def mid (w : Fin q → Start U) (x y : Start U) (z : Fin q → Lf) (l m : Lf) :=
  let o := fun i => owner1 (w i)
  if owner1 x = owner1 y then
    pairMoment (book U (label x) 1) o (owner1 x) l m z
  else firstMoment (book U (label x) 1) o (owner1 x) l z *
    firstMoment (book U (label y) 1) o (owner1 y) m z

-- The two labels are functions of the starts. Neither is resampled at the second head.
def suffix (w : Fin q → Start U) (x y : Start U) (z : Fin q → Lf) (l m : Lf) :=
  cost (fun (b : Fin q → Back) t u =>
    if y = x ∧ m = l ∧ u = t then 0 else
      ∏ j : Fin 13, exactLaw (fun i => make (w i) (z i) (b i)) (make x l t) (make y m u) j.succ.succ)
def remaining (w : Fin q → Start U) (x y : Start U) :=
  cost (fun z l m => mid w x y z l m * suffix w x y z l m)
def heads (U q : ℕ) :=
  cost (fun (w : Fin q → Start U) x y => front w x y * remaining w x y)

theorem factor_paths : paths (charge (U := U) (q := q)) = heads U q := by
  change cost (fun (v : Visitors U q) p y => if y = p then 0 else ∏ r, charge v p y r) = _
  rw [disintegrate split0]
  refine cost_congr fun w x y => ?_
  rw [disintegrate split1]
  unfold remaining
  rw [← pull]
  refine cost_congr fun z l m => ?_
  unfold suffix
  rw [← pull, ← pull]
  refine cost_congr fun b t u => ?_
  simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  split
  · simp
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  refine congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ ?_)
  · rfl
  · rfl
  apply prod_congr rfl
  intro j _
  unfold charge
  rw [dif_neg (show ¬j.succ.succ.val < 2 by simp)]
  rfl
end
end Pair54.Local11
namespace Pair54.Local11
open Row P512S Finset ShrincsGolfCandidate.CodeW
noncomputable section
variable {U q go g : ℕ}

def encode (h : g * (go * 2) = U) : Own0 (go * 2) g ≃ Fin U :=
  (Equiv.prodComm _ _).trans (finProdFinEquiv.trans (finCongr h))

def cells (q go g : ℕ) (X : R1T) (L : R0T)
    (t s : Own0 (go * 2) g) (l m : L16) : ℚ :=
  if s.1 = t.1 then
    if m = l then
      if s.2 = t.2 then bin1 q (dB q (go * 2) (Lg g L.K2) (mF go X.MO))
      else bin1 q (dB q (go * 2) (Lj g L.J) (mF go X.MT))
    else selfE q go X L (dx l m)
  else if s.1.val % 2 = t.1.val % 2 then
    if m = l then bin2 q (pB q (go * 2) (Lg g L.KU) (uF go X.U))
    else pairE q go g X (celP go) L.FP L.PP (dx l m)
  else pairE q go g X (celQ go) L.FQ L.PQ (dx l m)

theorem bill (X : R1T) (L : R0T) (t : Own0 (go * 2) g) (l : L16) :
    (∑ s, ∑ m, cells q go g X L t s l m) = r0B q go g X L := by
  obtain ⟨u, a⟩ := t
  set D1 := bin1 q (dB q (go * 2) (Lg g L.K2) (mF go X.MO))
  set D2 := bin1 q (dB q (go * 2) (Lj g L.J) (mF go X.MT))
  set Sf := ∑ e ∈ univ.erase 0, selfE q go X L e
  set Pp := bin2 q (pB q (go * 2) (Lg g L.KU) (uF go X.U)) + ∑ e ∈ univ.erase 0, pairE q go g X (celP go) L.FP L.PP e
  set Qq := ∑ e, pairE q go g X (celQ go) L.FQ L.PQ e
  have one : ∀ s : Own0 (go * 2) g, (∑ m, cells q go g X L (u,a) s l m) =
      if s.1 = u then (if s.2 = a then D1 else D2) + Sf else if s.1.val % 2 = u.val % 2 then Pp else Qq := by
    rintro ⟨w,b⟩
    by_cases hw : w = u
    · simp only [cells, hw, if_true]
      rw [← add_sum_erase _ _ (mem_univ l), if_pos rfl, show Sf = _ from (sumdx' l (selfE q go X L)).symm]
      exact congrArg (_ + ·) (sum_congr rfl fun m hm => if_neg (mem_erase.mp hm).1)
    simp only [cells, if_neg hw]
    by_cases hp : w.val % 2 = u.val % 2
    · simp only [if_pos hp]
      unfold Pp
      rw [← add_sum_erase _ _ (mem_univ l), if_pos rfl, ← sumdx' l]
      exact congrArg (_ + ·) (sum_congr rfl fun m hm => if_neg (mem_erase.mp hm).1)
    simp only [if_neg hp]
    exact sumdx l _
  rw [sum_congr rfl (fun s _ => one s)]
  rw [Fintype.sum_prod_type]
  have inner : ∀ w : Fin (go * 2), ∑ b : Fin g, (if w = u then (if b = a then D1 else D2) + Sf else if w.val % 2 = u.val % 2 then Pp else Qq) =
      if w = u then D1 + (g - 1) * D2 + g * Sf else if w.val % 2 = u.val % 2 then g * Pp else g * Qq := fun w => by
    split_ifs
    · have e : ∀ b : Fin g, (if b = a then D1 else D2) + Sf = (if b = a then D1 - D2 else 0) + (D2 + Sf) := fun b => by split_ifs <;> ring
      rw [sum_congr rfl fun b _ => e b, sum_add_distrib, sum_ite_eq' univ a]; simp; ring
    · simp
    · simp
  rw [sum_congr rfl fun w _ => inner w, sum_grp]
  unfold r0B
  ring

def visit (q : ℕ) (x y : Start U) :=
  umean (Fin q → Start U) fun w => front w x y * remaining w x y

def Cases (U q : ℕ) (c : Cut) : Prop :=
  ∀ h : c.mult * (c.groups * 2) = U, ∀ t s l m,
    visit q (encode h t,l) (encode h s,m) ≤ cells q c.groups c.mult (hand q c).X L0 t s l m

theorem assemble {c : Cut} (nz : 0 < U) (h : c.mult * (c.groups * 2) = U)
    (hc : Cases U q c) : heads U q ≤ price q c L0 := by
  have : NeZero U := ⟨by omega⟩
  unfold heads cost
  rw [switch]
  refine (umean_mono fun x => ?_).trans_eq (umean_const (Start U) (price q c L0))
  rw [umean_sum]
  obtain ⟨p,l⟩ := x
  obtain ⟨t,rfl⟩ := (encode h).surjective p
  change (∑ y : Start U, visit q (encode h t,l) y) ≤ _
  rw [Fintype.sum_prod_type, ← (encode h).sum_comp]
  exact (sum_le_sum fun s _ => sum_le_sum fun m _ => hc h t s l m).trans_eq (bill _ _ t l)

theorem shape {q i : ℕ} (lo : 2 ≤ q) (hi : q ≤ 28) (route : i < 3) :
    (selected q i).mult * ((selected q i).groups * 2) = owners i := by
  interval_cases i <;> interval_cases q <;> rfl

theorem from_cases {q i : ℕ} (lo : 2 ≤ q) (hi : q ≤ 28) (route : i < 3)
    (hc : Cases (owners i) q (selected q i)) :
    PairLe (owners i) q (Loss.units 320 (Window.source7 i q).raw) := by
  apply raw lo hi route
  exact (reduce_paths.trans_eq factor_paths).trans (assemble (by unfold owners; positivity) (shape lo hi route) hc)
end
end Pair54.Local11
namespace Pair54.Local11
open Row Window
open Loss (units)
open ShrincsGolfCandidate.CodeW (Pth umean umean_prod)
noncomputable section
def Inputs (U q i : Nat) (s : Source) : Prop :=
  marginal U q 1 ≤ units 200 s.mean ∧ marginal U q 2 ≤ units 232 s.sec ∧
  Marginal.Bins (coverage (U := U) (q := q)) s.bins (Marginal.uniform _) ∧
  (2 ≤ q → Cases U q (selected q i)) ∧
  Counts s.fork (forkShare : Cost U q) ∧
  Counts s.next2 (earlyShare : Cost U q) ∧
  Counts s.next3 (lateShare : Cost U q)

theorem split_entry {U i j a b h l p : Nat} {s : Source} (hu : Lane.Route U) (same : U = owners i)
    (hi : i < 3) (hj : j < 28) (hs : s = source7 i (j+1))
    (hc : Clip.clip a b s.sec s.mean h l s.bins = true)
    (hp : Clip.pair a b s.raw s.f s.x s.y p s.fork s.next2 s.next3 = true)
    (hin : Inputs U (j+1) i s) :
    SplitLe U (j+1) (units 140 h) (units 165 l) (units 320 p) := by
  obtain ⟨hm,hv,hb,law,hf,he,ht⟩ := hin
  have mi : Marginal.Inputs (coverage (U := U) (q := j+1)) s := by
    refine ⟨?_,?_,hb⟩
    · rw [← marginal_eq hu] at hm
      simp only [pow_one] at hm
      exact hm
    · rw [← marginal_eq hu] at hv
      exact hv
  obtain ⟨m,x,y⟩ := Marginal.marginals (x := coverage (U := U) (q := j+1)) hc (fun z => nn z.1 z.2) mi
  obtain ⟨mh,ml⟩ := clip_round (s := s) hc m x y
  rw [umean_prod] at mh ml
  refine split_counted hp mh ml ?_ hf he ht
  rw [hs]
  by_cases lo : 2 ≤ j+1
  · subst U; exact from_cases lo (by omega) hi (law lo)
  · exact all_raw (by omega) (by omega) hi (fun hh => (lo hh).elim)

def Assumptions : Prop :=
  ∀ i < 3, ∀ j < 28, Inputs (owners i) (j+1) i (source7 i (j+1))

theorem routes (hin : Assumptions) : Row.Valid dataNew := by
  intro i hi j hj
  have h : Lane.Route (owners i) ∧ ∃ a b, linked a b (records i) (dataNew.getD i []) ∧
      (dataNew.getD i []).length = 28 := by
    interval_cases i
    · exact ⟨Or.inl rfl,_,_,link0New,routes9.2.2.2.1⟩
    · exact ⟨Or.inr (Or.inl rfl),_,_,link1New,routes9.2.1.2.1⟩
    · exact ⟨Or.inr (Or.inr rfl),_,_,link2New,routes9.1.2.1⟩
  obtain ⟨hu,a,b,hk,hlen⟩ := h
  obtain ⟨s,h,l,p,hs,hv⟩ := entry9 hk j (by rwa [hlen])
  have eq : source7 i (j+1) = s := by
    unfold source7
    simp only [Nat.add_sub_cancel]
    unfold records at hs
    rw [List.getD_eq_getElem?_getD, hs]; rfl
  obtain ⟨hc,hp⟩ := linked_at hk hs hv
  have facts := hin i hi j hj
  rw [eq] at facts
  have cell := split_entry hu rfl hi hj eq.symm hc hp facts
  have ve : (dataNew.getD i []).getD j [] = [h,l,p] := by
    rw [List.getD_eq_getElem?_getD,hv]; rfl
  unfold bound
  rw [ve]
  exact cell

theorem gates (hin : Assumptions) : Gates := by
  have h := routes hin
  exact ⟨⟨dataNew,h,sizeG,values9.1⟩,
   ⟨dataNew,h,sizeH,values9.2.1⟩,
   ⟨dataNew,h,sizeI,values9.2.2.1⟩,
   ⟨dataNew,h,sizeJ,values9.2.2.2.1⟩,
   ⟨dataNew,h,sizeK,values9.2.2.2.2.1⟩,
   ⟨dataNew,h,sizeL,values9.2.2.2.2.2.1⟩,
   ⟨dataNew,h,sizeM,values9.2.2.2.2.2.2.1⟩,
   ⟨dataNew,h,sizeN,values9.2.2.2.2.2.2.2.1⟩,
   ⟨dataNew,h,sizeO,values9.2.2.2.2.2.2.2.2⟩⟩
end
end Pair54.Local11
end

section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
set_option linter.unusedSectionVars false
namespace Pair54.Local11
open P512S hiding q1 q2 q1_nonneg q2_nonneg q2_all law1 law2 lawJ cv2 cv2_one cv2_two own2J farG selfG diagM diagU T1OK T2OK TGOK TLOK
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_split_finset umean_restrict_finset funProdEquiv)
open Finset Function
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {n g go : ℕ}
variable {Z : Type} [Fintype Z] [DecidableEq Z]
abbrev target := @probAt Z _ _ Row.first
theorem target_nn (M : Finset Z) (l : L16) (r : Z → L16) (v : M → Rank) :
    0 ≤ target M l r v := umean_nonneg fun _ => by norm_cast; exact P512G.ind_nonneg _

theorem grow {M N : Finset Z} (h : M ⊆ N) (l : L16) (r : Z → L16) (v : Z → Rank) :
    target M l r (fun i => v i.val) ≤ target N l r fun i => v i.val := by
  refine umean_mono fun a => ?_
  have imp : P512G.cov (digits Row.first) M (digits Row.first a) l r (fun i => v i.val) →
      P512G.cov (digits Row.first) N (digits Row.first a) l r (fun i => v i.val) :=
    fun H k hk => (H k hk).imp (fun ⟨i,hi⟩ => ⟨⟨i.val,h i.property⟩,hi⟩) id
  norm_cast
  by_cases hk : P512G.cov (digits Row.first) M (digits Row.first a) l r (fun i => v i.val)
  · rw [P512G.ind_t hk,P512G.ind_t (imp hk)]
  · rw [P512G.ind_f hk]; exact P512G.ind_nonneg _

theorem single_up (M : Finset Z) (l : L16) (r : Z → L16) :
    single M l r = umean (Z → Rank) fun v => target M l r fun i => v i.val :=
  (average Row.first M l r).symm.trans (umean_restrict_finset M _).symm

theorem paired_up (M : Finset Z) (l m : L16) (r : Z → L16) :
    paired M l m r = umean (Z → Rank) fun v =>
      target M l r (fun i => v i.val) * target M m r fun i => v i.val :=
  (shared Row.first M l m r).symm.trans (umean_restrict_finset M fun b =>
    target M l r b * target M m r b).symm

theorem single_nonneg (M : Finset Z) (l : L16) (r : Z → L16) : 0 ≤ single M l r := by
  rw [single_up]; exact umean_nonneg fun _ => target_nn _ _ _ _
theorem paired_nonneg (M : Finset Z) (l m : L16) (r : Z → L16) : 0 ≤ paired M l m r := by
  rw [paired_up]; exact umean_nonneg fun _ => mul_nonneg (target_nn _ _ _ _) (target_nn _ _ _ _)
theorem single_mul {M M' : Finset Z} (d : Disjoint M M') (l m : L16) (r : Z → L16) :
    umean (Z → Rank) (fun v => target M l r (fun i => v i.val) * target M' m r fun i => v i.val) = single M l r * single M' m r := by
  rw [single_up, single_up]
  have D : ∀ (M : Finset Z) l, Dep M fun v : Z → Rank => target M l r fun i => v i.val := fun M l v v' h => by
    show target M l r _ = target M l r _
    congr 1; exact funext fun i => h i.val i.2
  exact indep (D M l) (D M' m) d
theorem paired_all (M : Finset Z) (l m : L16) (r : Z → L16) : paired M l m r ≤ paired univ l m r := by
  rw [paired_up, paired_up]
  exact umean_mono fun v => mul_le_mul (grow (subset_univ _) l r v) (grow (subset_univ _) m r v) (target_nn _ _ _ _) (target_nn _ _ _ _)
theorem single_all {M M' : Finset Z} (d : Disjoint M M') (l m : L16) (r : Z → L16) : single M l r * single M' m r ≤ paired univ l m r := by
  rw [← single_mul d, paired_up]
  exact umean_mono fun v => mul_le_mul (grow (subset_univ _) l r v) (grow (subset_univ _) m r v) (target_nn _ _ _ _) (target_nn _ _ _ _)

noncomputable def q1 (a : Fin g) (l : L16) (r : Z → L16) : ℚ := umean (Z → Fin g) fun e => single (ow a e) l r
noncomputable def q2 (a b : Fin g) (l m : L16) (r : Z → L16) : ℚ := umean (Z → Fin g) fun e => if a = b then paired (ow a e) l m r else single (ow a e) l r * single (ow b e) m r
theorem q1_nonneg (a : Fin g) (l : L16) (r : Z → L16) : 0 ≤ q1 a l r := umean_nonneg fun _ => single_nonneg _ _ _
theorem q2_nonneg (a b : Fin g) (l m : L16) (r : Z → L16) : 0 ≤ q2 a b l m r := umean_nonneg fun _ => by
  split_ifs
  · exact paired_nonneg _ _ _ _
  · exact mul_nonneg (single_nonneg _ _ _) (single_nonneg _ _ _)
theorem q2_all (a b : Fin g) (l m : L16) (r : Z → L16) : q2 a b l m r ≤ paired univ l m r := by
  have : Nonempty (Fin g) := ⟨a⟩
  refine (umean_mono fun e => ?_).trans_eq (umean_const (Z → Fin g) _)
  split_ifs with h
  · exact paired_all _ _ _ _
  · exact single_all (ow_dis h e) _ _ _

theorem law1 {q : ℕ} {w : L16 → ℚ} {K : Tb3} (h : T1OK q w K) (a : Fin g) (l : L16) {x : ℕ} (hq : Fintype.card Z ≤ q) (hx : x ≤ Fintype.card Z) :
    umean (Z → L16) (fun r => if hs univ {l} r = x then q1 a l r * ∏ i, w (dx l (r i)) else 0) ≤ Lg g K (Fintype.card Z) x := by
  unfold q1 Lg
  rw [pullE, ← mean_g a fun m => K m (Fintype.card Z - m) x]
  exact umean_mono fun e => h Z (ow a e) l x hq hx
theorem law2 {q : ℕ} {w : L16 → ℚ} {K : Tb3} (h : T2OK q w K) (a : Fin g) (l : L16) {x : ℕ} (hq : Fintype.card Z ≤ q) (hx : x ≤ Fintype.card Z) :
    umean (Z → L16) (fun r => if hs univ {l} r = x then q2 a a l l r * ∏ i, w (dx l (r i)) else 0) ≤ Lg g K (Fintype.card Z) x := by
  unfold q2 Lg
  simp only [if_true]
  rw [pullE, ← mean_g a fun m => K m (Fintype.card Z - m) x]
  exact umean_mono fun e => h Z (ow a e) l x hq hx
theorem lawJ {q : ℕ} {w : L16 → ℚ} {J : Tb4} (h : TGOK q w J) {a b : Fin g} (ab : a ≠ b) (l : L16) {x : ℕ} (hq : Fintype.card Z ≤ q) (hx : x ≤ Fintype.card Z) :
    umean (Z → L16) (fun r => if hs univ {l} r = x then q2 a b l l r * ∏ i, w (dx l (r i)) else 0) ≤ Lj g J (Fintype.card Z) x := by
  unfold q2 Lj
  simp only [if_neg ab]
  rw [pullE, ← mean_gg ab fun m m' => J m m' (Fintype.card Z - m - m') x]
  exact umean_mono fun e => h Z (ow a e) (ow b e) l x (ow_dis ab e) hq hx

-- Average only the owner indices. Rank averaging is already in single and paired.
def cv2 (P : I → Own1 n) (t s : Own0 n g) (l m : L16) : ℚ := umean (I → Fin g) fun e =>
  let A := univ.filter fun i => (P i).1 = t.1
  let B := univ.filter fun i => (P i).1 = s.1
  let M := ow t.2 fun i : A => e i.val
  let N := ow s.2 fun i : B => e i.val
  if t = s then paired M l m (lf A P) else single M l (lf A P) * single N m (lf B P)

theorem inGroup {P : I → Own1 n} {u : Fin n} {S : Finset I}
    (h1 : ∀ i ∈ S, P i ∈ Wc u) (h2 : ∀ i, i ∉ S → P i ∉ Wc u) :
    (univ.filter fun i => (P i).1 = u) = S := by
  ext i
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => by by_contra c; exact h2 i c (mem_filter.mpr ⟨mem_univ _,h⟩),
    fun h => (mem_filter.mp (h1 i h)).2⟩
theorem cv2_one {P : I → Own1 n} {u : Fin n} {S : Finset I} (h1 : ∀ i ∈ S, P i ∈ Wc u) (h2 : ∀ i, i ∉ S → P i ∉ Wc u) (a b : Fin g) (l m : L16) :
    cv2 P (u, a) (u, b) l m = q2 a b l m (lf S P) := by
  have : Nonempty (Fin g) := ⟨a⟩
  unfold cv2 q2
  simp only [Prod.mk.injEq, true_and]
  erw [inGroup h1 h2]
  exact umean_restrict_finset S fun e => if a = b then paired (ow a e) l m (lf S P)
    else single (ow a e) l (lf S P) * single (ow b e) m (lf S P)

theorem cv2_two {P : I → Own1 n} {u u' : Fin n} {S S' : Finset I} (hu : u ≠ u') (d : Disjoint S S') (h1 : ∀ i ∈ S, P i ∈ Wc u) (h2 : ∀ i, i ∉ S → P i ∉ Wc u) (h1' : ∀ i ∈ S', P i ∈ Wc u')
    (h2' : ∀ i, i ∉ S' → P i ∉ Wc u') (a b : Fin g) (l m : L16) : cv2 P (u, a) (u', b) l m = q1 a l (lf S P) * q1 b m (lf S' P) := by
  have : Nonempty (Fin g) := ⟨a⟩
  unfold cv2
  simp only [Prod.mk.injEq, hu, false_and, if_false]
  have i1 := inGroup h1 h2
  have i2 := inGroup h1' h2'
  erw [i1,i2]
  have D' : ∀ (S : Finset I) (a : Fin g) l, Dep S fun e : I → Fin g => single (ow a fun i : S => e i.val) l (lf S P) := fun S a l e e' h => by
    show single (ow a _) l _ = single (ow a _) l _
    rw [show (fun i : S => e i.val) = fun i : S => e' i.val from funext fun i => h i.val i.2]
  rw [indep (D' S a l) (D' S' b m) d, umean_restrict_finset S fun e => single (ow a e) l (lf S P), umean_restrict_finset S' fun e => single (ow b e) m (lf S' P)]
  rfl

theorem own2J [NeZero n] {q : ℕ} {cl : Own1 n → Fin 8} {u u' : Fin n} {l m : L16} (h0 : ∀ x, cl (u, x) = 0 ↔ x ∈ ({l} : Finset L16)) (h1 : ∀ x, cl (u, x) ≠ 1)
    (h0' : ∀ x, cl (u', x) ≠ 0) (h1' : ∀ x, cl (u', x) = 1 ↔ x ∈ ({m} : Finset L16)) {w8 : Fin 8 → ℚ} {w : L16 → ℚ} (w0 : ∀ j, 0 ≤ w8 j) (hw : ∀ x, w8 (cl (u, x)) = w (dx l x))
    (hw' : ∀ x, w8 (cl (u', x)) = w (dx m x)) {K : Tb3} (hK : T1OK q w K) {S S' : Finset I} (d : Disjoint S S') (hq : S.card + S'.card ≤ q) (a b : Fin g) {k : ℕ × ℕ}
    (hk : k ∈ range (S.card + 1) ×ˢ range (S'.card + 1)) :
    umean (I → Own1 n) (fun P => if (nc cl (S ∪ S') P 0, nc cl (S ∪ S') P 1) = k then
      inC (Wc u) S P * inC (Wc u') S' P * (q1 a l (lf S P) * q1 b m (lf S' P)) * ∏ i ∈ S ∪ S', w8 (cl (P i)) else 0) ≤
      (1 / n) ^ (S.card + S'.card) * (Lg g K S.card k.1 * Lg g K S'.card k.2) := by
  obtain ⟨k1, k2⟩ := mem_product.mp hk
  rw [mem_range] at k1 k2
  let f : (I → Own1 n) → ℚ := fun P => inC (Wc u) S P * if hs univ {l} (lf S P) = k.1 then q1 a l (lf S P) * ∏ i, w (dx l (lf S P i)) else 0
  let f' : (I → Own1 n) → ℚ := fun P => inC (Wc u') S' P * if hs univ {m} (lf S' P) = k.2 then q1 b m (lf S' P) * ∏ i, w (dx m (lf S' P i)) else 0
  have fd : Dep S f := fun P P' h => by simp only [f, inC_dep _ S P P' h, lf_dep S P P' h]
  have fd' : Dep S' f' := fun P P' h => by simp only [f', inC_dep _ S' P P' h, lf_dep S' P P' h]
  have e : ∀ P, (if (nc cl (S ∪ S') P 0, nc cl (S ∪ S') P 1) = k then inC (Wc u) S P * inC (Wc u') S' P * (q1 a l (lf S P) * q1 b m (lf S' P)) * ∏ i ∈ S ∪ S', w8 (cl (P i)) else 0) = f P * f' P := fun P => by
    simp only [f, f']
    rw [inC_eq, inC_eq]
    by_cases hP : ∀ i ∈ S, P i ∈ Wc u
    · by_cases hP' : ∀ i ∈ S', P i ∈ Wc u'
      · have un : ∀ j, nc cl (S ∪ S') P j = nc cl S P j + nc cl S' P j := fun j => hs_union d _ P
        have emp : ∀ x : L16, False ↔ x ∈ (∅ : Finset L16) := fun x => by simp
        rw [if_pos hP, if_pos hP', un, un, nc_lf h0 hP, nc_lf h1' hP', nc_lf (j := 1) (Q := ∅) (fun x => by simp [h1 x]) hP, nc_lf (j := 0) (Q := ∅) (fun x => by simp [h0' x]) hP',
          hs_empty, hs_empty, add_zero, zero_add, prod_union d, pr_lf hw hP, pr_lf hw' hP']
        by_cases e1 : hs univ {l} (lf S P) = k.1
        · by_cases e2 : hs univ {m} (lf S' P) = k.2
          · rw [if_pos (Prod.ext e1 e2), if_pos e1, if_pos e2]; ring
          · rw [if_neg (fun h => e2 (congrArg Prod.snd h)), if_neg e2]; ring
        · rw [if_neg (fun h => e1 (congrArg Prod.fst h)), if_neg e1]; ring
      · simp [if_neg hP']
    · simp [if_neg hP]
  rw [umean_congr e, indep fd fd' d]
  have W : ∀ (S : Finset I) (r : S → L16) (l : L16) (u : Fin n), (∀ x, w8 (cl (u, x)) = w (dx l x)) → 0 ≤ ∏ i, w (dx l (r i)) := fun S r l u h => prod_nonneg fun i _ => by rw [← h]; exact w0 _
  have g1 : umean (I → Own1 n) f = _ := ownE u S fun r => if hs univ {l} r = k.1 then q1 a l r * ∏ i, w (dx l (r i)) else 0
  have g2 : umean (I → Own1 n) f' = _ := ownE u' S' fun r => if hs univ {m} r = k.2 then q1 b m r * ∏ i, w (dx m (r i)) else 0
  have c1 := Fintype.card_coe S
  have c2 := Fintype.card_coe S'
  have l1 := law1 (Z := S) hK a l (x := k.1) (by omega) (by omega)
  have l2 := law1 (Z := S') hK b m (x := k.2) (by omega) (by omega)
  rw [c1] at l1
  rw [c2] at l2
  have n2 : 0 ≤ umean (S' → L16) fun r => if hs univ {m} r = k.2 then q1 b m r * ∏ i, w (dx m (r i)) else 0 := umean_nonneg fun r => by
    split_ifs
    · exact mul_nonneg (q1_nonneg _ _ _) (W S' r m u' hw')
    · exact le_rfl
  have n1 : 0 ≤ umean (S → L16) fun r => if hs univ {l} r = k.1 then q1 a l r * ∏ i, w (dx l (r i)) else 0 := umean_nonneg fun r => by
    split_ifs
    · exact mul_nonneg (q1_nonneg _ _ _) (W S r l u hw)
    · exact le_rfl
  rw [g1, g2, pow_add, mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul l1 l2 n2 (n1.trans l1)) (by positivity)

theorem farG [NeZero (go * 2)] {q : ℕ} (hI : Fintype.card I = q) {X : R1T} (hX : X.Ok q) {Φ : (I → Own1 (go * 2)) → Own1 (go * 2) → Own1 (go * 2) → ℚ} {Ψ : (I → Own1 (go * 2)) → Own1 (go * 2) → ℚ}
    (hV : Val1 q X Φ Ψ) {u u' : Fin (go * 2)} (hu : u ≠ u') {l m : L16} (hg : ¬ (u.val % 2 = u'.val % 2 ∧ l = m)) {C : Cel} (hC : CelOK go C (u, l) (u', m))
    {wf : Fm0 → L16 → ℚ} {wp : L16 → ℚ} (hw : ∀ f x, wF f (clF (u, l) (u', m) (u, x)) = wf f (dx l x)) (hw' : ∀ f x, wF f (clF (u, l) (u', m) (u', x)) = wf f (dx m x))
    (hp : ∀ x, wP X.kb X.kh (clF (u, l) (u', m) (u, x)) = wp (dx l x)) (hp' : ∀ x, wP X.kb X.kh (clF (u, l) (u', m) (u', x)) = wp (dx m x)) {F : Fm0 → L16 → Tb3} {Pt : L16 → Tb3}
    (hF : ∀ f ∈ X.fs (dx l m), T1OK q (wf f) (F f (dx l m))) (hP : T1OK q wp (Pt (dx l m))) (a b : Fin g) :
    umean (I → Own1 (go * 2)) (fun P => cv2 P (u, a) (u', b) l m * Φ P (u, l) (u', m)) ≤ pairE q go g X C F Pt (dx l m) := by
  set e := dx l m with he
  set cl := clF (u, l) (u', m) with hcl
  have h0 : ∀ x, cl (u, x) = 0 ↔ x ∈ ({l} : Finset L16) := fun x => by
    simp only [hcl, clF, ca, mem_singleton, Prod.mk.injEq, true_and]; split_ifs <;> simp_all
  have h1 : ∀ x, cl (u, x) ≠ 1 := fun x => by
    simp only [hcl, clF, ca, Prod.mk.injEq, hu, false_and, if_false]; split_ifs <;> simp
  have h0' : ∀ x, cl (u', x) ≠ 0 := fun x => by
    simp only [hcl, clF, ca, Prod.mk.injEq, hu.symm, false_and, if_false]; split_ifs <;> simp
  have h1' : ∀ x, cl (u', x) = 1 ↔ x ∈ ({m} : Finset L16) := fun x => by
    simp only [hcl, clF, ca, mem_singleton, Prod.mk.injEq, hu.symm, false_and, if_false, true_and]; split_ifs <;> simp_all
  have hE : ∀ c ∈ Ec u u', cl c ≠ 0 ∧ cl c ≠ 1 := fun c hc => by
    simp only [Ec, Wc, mem_compl, mem_union, mem_filter, mem_univ, true_and, not_or] at hc
    simp only [hcl, clF, ca]
    rw [if_neg fun h => hc.1 (by rw [h]), if_neg fun h => hc.2 (by rw [h])]
    split_ifs <;> simp
  have kb0 : 0 ≤ X.kb := zero_le_one.trans (hX.b e).k1
  have kh0 : 0 ≤ X.kh := zero_le_one.trans (hX.h e).k1
  obtain ⟨c2, c3, c4, c5, c6, c7, o0⟩ := hC
  have key := cond2 hu (fun P => cv2 P (u, a) (u', b) l m * Φ P (u, l) (u', m))
    (fun N M => ((X.fs e).map fun f => pB q (go * 2) (Lg g (F f e)) (fF go C e f) N M).sum + pB q (go * 2) (Lg g (Pt e)) (pF go C e (X.P e)) N M) fun S S' d => ?_
  · rw [hI, bin2_add, bin2_list] at key
    exact key
  have cU : (S ∪ S').card = S.card + S'.card := card_union_of_disjoint d
  have cq : S.card + S'.card ≤ q := by rw [← cU, ← hI]; exact card_le_univ _
  let c : (I → Own1 (go * 2)) → ℚ := fun P => inC (Wc u) S P * inC (Wc u') S' P * (q1 a l (lf S P) * q1 b m (lf S' P))
  have c0 : ∀ P, 0 ≤ c P := fun P => mul_nonneg (mul_nonneg (inC_nn _ _ _) (inC_nn _ _ _)) (mul_nonneg (q1_nonneg _ _ _) (q1_nonneg _ _ _))
  have dep : Dep (S ∪ S') c := fun P P' h => by
    have e1 : ∀ i ∈ S, P i = P' i := fun i hi => h i (mem_union_left _ hi)
    have e2 : ∀ i ∈ S', P i = P' i := fun i hi => h i (mem_union_right _ hi)
    simp only [c, inC_dep _ S P P' e1, inC_dep _ S' P P' e2, lf_dep S P P' e1, lf_dep S' P P' e2]
  have M := farX hI (cl := cl) (E := Ec u u') hE c2 c3 c4 c5 c6 c7 o0 (U := S ∪ S') (c := c) (X := fun P => Φ P (u, l) (u', m)) c0 dep (K := range (S.card + 1) ×ˢ range (S'.card + 1))
    (fun P hP => by
      have l1 := left_ne_zero_of_mul hP
      have p1 := inC_ne (left_ne_zero_of_mul l1)
      have p2 := inC_ne (right_ne_zero_of_mul l1)
      have un : ∀ j, nc cl (S ∪ S') P j = nc cl S P j + nc cl S' P j := fun j => hs_union d _ P
      rw [un, un, nc_lf h0 p1, nc_lf h1' p2, nc_lf (j := 1) (Q := ∅) (fun x => by simp [h1 x]) p1, nc_lf (j := 0) (Q := ∅) (fun x => by simp [h0' x]) p2, hs_empty, hs_empty, add_zero, zero_add]
      have b1 := hs_le univ {l} (lf S P)
      have b2 := hs_le univ {m} (lf S' P)
      rw [card_univ, Fintype.card_coe] at b1 b2
      simp only [mem_product, mem_range]; omega)
    (fun k hk => by simp only [mem_product, mem_range] at hk; omega) (hX.f e) (hX.b e) (hX.h e) (fun P _ => val_F hI hV hg P)
    (J := fun f k => (1 / (go * 2 : ℕ)) ^ (S.card + S'.card) * (Lg g (F f e) S.card k.1 * Lg g (F f e) S'.card k.2))
    (JP := fun k => (1 / (go * 2 : ℕ)) ^ (S.card + S'.card) * (Lg g (Pt e) S.card k.1 * Lg g (Pt e) S'.card k.2))
    (fun f hf k hk => own2J h0 h1 h0' h1' (wF0 (hX.f e f hf)) (hw f) (hw' f) (hF f hf) d cq a b hk)
    (fun k hk => own2J h0 h1 h0' h1' (wP0 kb0 kh0) hp hp' hP d cq a b hk)
  refine le_trans (le_of_eq (umean_congr fun P => ?_)) (M.trans_eq ?_)
  · -- coverage on the event
    simp only [c]
    change inC (Wc u) S P * inC (Wc u') S' P * inC (Ec u u') (S ∪ S')ᶜ P * _ = _
    rw [inC_eq, inC_eq, inC_eq]
    by_cases p1 : ∀ i ∈ S, P i ∈ Wc u
    · by_cases p2 : ∀ i ∈ S', P i ∈ Wc u'
      · by_cases p3 : ∀ i ∈ (S ∪ S')ᶜ, P i ∈ Ec u u'
        · have dW : ∀ x, x ∈ Wc u → x ∉ Wc u' := fun x h h' => hu ((mem_filter.mp h).2.symm.trans (mem_filter.mp h').2)
          have r : ∀ i, i ∉ S → i ∉ S' → P i ∉ Wc u ∧ P i ∉ Wc u' := fun i h1 h2 => by simpa [Ec] using p3 i (by simp [h1, h2])
          rw [cv2_two hu d p1 (fun i hi => by
            by_cases h : i ∈ S'
            · exact fun h' => dW _ h' (p2 i h)
            · exact (r i hi h).1) p2 (fun i hi => by
            by_cases h : i ∈ S
            · exact dW _ (p1 i h)
            · exact (r i h hi).2) a b l m, if_pos p1, if_pos p2, if_pos p3]; ring
        · rw [if_neg p3]; ring
      · rw [if_neg p2]; ring
    · rw [if_neg p1]; ring
  · have cs : q - (S ∪ S').card = q - S.card - S'.card := by rw [cU, Nat.sub_sub]
    unfold pB fF pF
    rw [cA, cs]
    congr 1
    · refine congrArg List.sum (List.map_congr_left fun f _ => ?_)
      rw [sum_product, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun z _ => by ring
    · rw [sum_product, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun z _ => by ring
theorem selfG [NeZero (go * 2)] (h2 : 2 ≤ go) {q : ℕ} (hI : Fintype.card I = q) {X : R1T} (hX : X.Ok q) {Φ : (I → Own1 (go * 2)) → Own1 (go * 2) → Own1 (go * 2) → ℚ}
    {Ψ : (I → Own1 (go * 2)) → Own1 (go * 2) → ℚ} (hV : Val1 q X Φ Ψ) {L : R0T} (hL : Valid q X L) (u : Fin (go * 2)) {l m : L16} (hlm : l ≠ m) (a b : Fin g) :
    umean (I → Own1 (go * 2)) (fun P => cv2 P (u, a) (u, b) l m * Φ P (u, l) (u, m)) ≤ selfE q go X L (dx l m) := by
  set e := dx l m with he
  have e0 : e ≠ 0 := fun h => hlm ((dx0 l m).mp h).symm
  have em : dx l e = m := dx_inv l m
  set cl := clF (u, l) (u, m) with hcl
  have h0 : ∀ x, cl (u, x) = 0 ↔ x ∈ ({l} : Finset L16) := fun x => by
    simp only [hcl, clF, ca, mem_singleton, Prod.mk.injEq, true_and]; split_ifs <;> simp_all
  have h1 : ∀ x, cl (u, x) = 1 ↔ x ∈ ({m} : Finset L16) := fun x => by
    simp only [hcl, clF, ca, mem_singleton, Prod.mk.injEq, true_and]; split_ifs <;> simp_all
  have hE : ∀ c ∈ Ec u u, cl c ≠ 0 ∧ cl c ≠ 1 := fun c hc => by
    simp only [Ec, Wc, mem_compl, mem_union, mem_filter, mem_univ, true_and, not_or] at hc
    simp only [hcl, clF, ca]
    rw [if_neg fun h => hc.1 (by rw [h]), if_neg fun h => hc.2 (by rw [h])]
    split_ifs <;> simp
  have hw : ∀ (f : Fm0) x, wF f (cl (u, x)) = wt e 1 f.t f.v (dx l x) := fun f x => by
    rw [he, wt_dx]; simp only [hcl, clF, ca, Prod.mk.injEq, true_and, decide_true]
    split_ifs <;> simp_all [wF]
  have hp : ∀ x, wP X.kb X.kh (cl (u, x)) = wt e 1 (X.kk e) 1 (dx l x) := fun x => by
    rw [he, wt_dx]; simp only [hcl, clF, ca, R1T.kk, dx4, Prod.mk.injEq, true_and, decide_true, eq_comm (a := m.val % 4)]
    split_ifs <;> simp_all [wP]
  obtain ⟨c2, c3, c4, c5, c6, c7, o0⟩ := celS_ok h2 u hlm
  have key := cond1 u (fun P => cv2 P (u, a) (u, b) l m * Φ P (u, l) (u, m))
    (fun N => ((X.fs e).map fun f => tB q (go * 2) (L.FS f e) (fF go (celS go) e f) N).sum + tB q (go * 2) (L.PS e) (pF go (celS go) e (X.P e)) N) fun S => ?_
  · rw [hI, bin1_add, bin1_list] at key
    exact key
  have cq : S.card ≤ q := hI ▸ card_le_univ _
  have cZ := Fintype.card_coe S
  let c : (I → Own1 (go * 2)) → ℚ := fun P => inC (Wc u) S P * paired univ l m (lf S P)
  have c0 : ∀ P, 0 ≤ c P := fun P => mul_nonneg (inC_nn _ _ _) (paired_nonneg _ _ _ _)
  have law : ∀ (w8 : Fin 8 → ℚ) (w : L16 → ℚ) (T : Tb3), (∀ x, w8 (cl (u, x)) = w (dx l x)) → TLOK q e w T → ∀ k ∈ Kx S.card,
      umean (I → Own1 (go * 2)) (fun P => if (nc cl S P 0, nc cl S P 1) = k then c P * ∏ i ∈ S, w8 (cl (P i)) else 0) ≤ (1 / (go * 2 : ℕ)) ^ S.card * T S.card k.1 k.2 :=
    fun w8 w T hw hT k hk => by
      simp only [Kx, mem_filter] at hk
      have := hT S l k.1 k.2 (by omega) (by omega)
      rw [em, cZ] at this
      refine (own1J h0 h1 hw S (paired univ l m) k).trans_le (mul_le_mul_of_nonneg_left (le_trans (le_of_eq (umean_congr fun r => ?_)) this) (by positivity))
      simp only [Prod.ext_iff]
  have M := farX hI (cl := cl) (E := Ec u u) hE c2 c3 c4 c5 c6 c7 o0 (U := S) (c := c) (X := fun P => vF (X.fs e) (X.P e) (nc cl univ P)) c0
    (fun P P' h => by simp only [c, inC_dep _ S P P' h, lf_dep S P P' h]) (K := Kx S.card)
    (fun P hP => by
      have p1 := inC_ne (left_ne_zero_of_mul hP)
      rw [nc_lf h0 p1, nc_lf h1 p1]
      have := two_le S hlm (lf S P)
      simp only [Kx, mem_filter, mem_product, mem_range]; omega)
    (fun k hk => (mem_filter.mp hk).2) (hX.f e) (hX.b e) (hX.h e) (fun P _ => le_rfl)
    (J := fun f k => (1 / (go * 2 : ℕ)) ^ S.card * L.FS f e S.card k.1 k.2) (JP := fun k => (1 / (go * 2 : ℕ)) ^ S.card * L.PS e S.card k.1 k.2)
    (fun f hf k hk => law _ _ _ (hw f) (hL.fs e e0 f hf) k hk) (fun k hk => law _ _ _ hp (hL.ps e e0) k hk)
  refine le_trans (umean_mono fun P => ?_) (M.trans_eq ?_)
  · simp only [c]
    rw [Ec_self, mul_assoc, mul_assoc]
    refine inC_le fun p1 => ?_
    rw [mul_left_comm (paired univ l m (lf S P))]
    refine inC_le fun p2 => ?_
    rw [cv2_one p1 (out1 (by rw [Ec_self]; exact p2)) a b l m]
    have s := nc_sum cl univ P
    rw [card_univ, hI] at s
    have v := val_F hI hV (t := (u, l)) (t' := (u, m)) (fun h => hlm h.2) P
    exact (mul_le_mul_of_nonneg_left v (q2_nonneg _ _ _ _ _)).trans (mul_le_mul_of_nonneg_right (q2_all _ _ _ _ _) (vF_nn (hX.f e) (hX.b e).nn s))
  · unfold tB fF pF
    rw [cA]
    congr 1
    · refine congrArg List.sum (List.map_congr_left fun f _ => ?_)
      rw [← sumK S.card fun x z => L.FS f e S.card x z * fmV f (32 * go) (celS go).b ((celS go).c e + 2 * (celS go).d e) ((celS go).o go e) x z (q - S.card), mul_sum]
      exact sum_congr rfl fun k _ => by ring
    · rw [← sumK S.card fun x z => L.PS e S.card x z * prV (X.P e x) (X.P e z) (32 * go) (2 * (celS go).b + 2 * (celS go).d e + (celS go).o go e) (celS go).b ((celS go).d e) ((celS go).c e) (q - S.card), mul_sum]
      exact sum_congr rfl fun k _ => by ring

theorem diagM [NeZero (go * 2)] (h2 : 2 ≤ go) {q : ℕ} (hI : Fintype.card I = q) {κ : ℚ} {M : Tab} (hM : HClo q κ M) {Θ : (I → Own1 (go * 2)) → ℚ} (u : Fin (go * 2)) (l : L16)
    (hΘ : ∀ P, Θ P ≤ M (s1A P (u, l)) (s1B P (u, l)) (s1H P (u, l))) {a b : Fin g} {T : ℕ → ℕ → ℚ}
    (hT : ∀ (S : Finset I) (x : ℕ), x ≤ S.card → umean (S → L16) (fun r => if hs univ {l} r = x then q2 a b l l r * ∏ i, wt 0 1 κ 1 (dx l (r i)) else 0) ≤ T S.card x) :
    umean (I → Own1 (go * 2)) (fun P => cv2 P (u, a) (u, b) l l * Θ P) ≤ bin1 q (dB q (go * 2) T (mF go M)) := by
  set cl := clM (u, l) (u, l) with hcl
  have k0 : 0 ≤ κ := zero_le_one.trans hM.k1
  have h0 : ∀ x, cl (u, x) = 0 ↔ x ∈ ({l} : Finset L16) := fun x => by
    simp only [hcl, clM, cm, mem_singleton, Prod.mk.injEq, true_and]; split_ifs <;> simp_all
  have h1 : ∀ c, cl c ≠ 1 := fun c => by simp only [hcl, clM, cm]; split_ifs <;> simp_all
  have h2' : ∀ x, cl (u, x) = 2 ↔ x ∈ (∅ : Finset L16) := fun x => by
    simp only [hcl, clM, cm, Prod.mk.injEq, true_and, notMem_empty, iff_false]; split_ifs <;> simp_all
  have hE : ∀ c ∈ Ec u u, cl c ≠ 0 ∧ cl c ≠ 1 := fun c hc => by
    simp only [Ec, Wc, mem_compl, mem_union, mem_filter, mem_univ, true_and, not_or] at hc
    refine ⟨?_, h1 c⟩
    simp only [hcl, clM, cm]
    rw [if_neg fun h => hc.1 (by rw [h]), if_neg fun h => hc.2 (by rw [h])]
    split_ifs <;> simp
  have hw : ∀ x, w5 κ (cl (u, x)) = wt 0 1 κ 1 (dx l x) := fun x => by
    rw [wt0_dx]; simp only [hcl, clM, cm, Prod.mk.injEq, true_and]; split_ifs <;> simp_all [w5]
  have key := cond1 u (fun P => cv2 P (u, a) (u, b) l l * Θ P) (dB q (go * 2) T (mF go M)) fun S => ?_
  · rwa [hI] at key
  have cZ := Fintype.card_coe S
  let c : (I → Own1 (go * 2)) → ℚ := fun P => inC (Wc u) S P * q2 a b l l (lf S P)
  have D := diagX hI (cl := cl) (E := Ec u u) hE (U := S) (c := c) (X := Θ) (fun P => mul_nonneg (inC_nn _ _ _) (q2_nonneg _ _ _ _ _))
    (fun P P' h => by simp only [c, inC_dep _ S P P' h, lf_dep S P P' h]) (fun P hP => by rw [nc_lf h2' (inC_ne (left_ne_zero_of_mul hP)), hs_empty]) (K := range (S.card + 1) ×ˢ {0})
    (fun P _ => by
      have := hs_le S (fib cl 0) P
      simp only [mem_product, mem_range, mem_singleton]
      exact ⟨Nat.lt_succ_of_le this, nc_zero h1 S P⟩)
    (fun k hk => by simp only [mem_product, mem_range, mem_singleton] at hk; omega) (G := fun x _ b h => M x b h) k0 (fun x z b h hq => hM.nn _ _ _ (by omega)) (fun x z b h hq => hM.clo _ _ _ (by omega))
    (fun P _ => by
      obtain ⟨a1, _, a3, a4⟩ := stM (t := (u, l)) (t' := (u, l)) ⟨rfl, rfl⟩ P
      have z := nc_zero h1 univ P
      simp only [← hcl] at a1 a3 a4
      have g1 := card1G P (u, l)
      have := hΘ P
      rwa [a1, a4, show s1B P (u, l) = nc cl univ P 2 by omega] at this)
    (J := fun k => (1 / (go * 2 : ℕ)) ^ S.card * T S.card k.1)
    (fun k hk => by
      simp only [mem_product, mem_range, mem_singleton] at hk
      simp only [w5_prod]
      refine (own1J h0 (Q := ∅) (fun x => by simp [h1]) hw S (q2 a b l l) k).trans_le (mul_le_mul_of_nonneg_left (le_trans (le_of_eq (umean_congr fun r => ?_)) (hT S k.1 (by omega))) (by positivity))
      simp only [Prod.ext_iff, hs_empty, hk.2, and_true])
  have g1 : (1 : ℕ) ≤ go := by omega
  have e2 : ((fib cl 2 ∩ Ec u u).card : ℚ) = go - 1 := by
    have := celM (t := (u, l)) (t' := (u, l)) 2
    rw [(cnt_m _ _).1, (cnt_m _ _).2] at this
    rw [this]; simp [Nat.cast_sub g1]
  have e5 : ((fib cl 5 ∩ Ec u u).card : ℚ) = 7 * go - 3 := by
    have := celM (t := (u, l)) (t' := (u, l)) 5
    rw [(cnt_m _ _).1, (cnt_m _ _).2] at this
    rw [this]; simp [Nat.cast_sub g1]; ring
  rw [e2, e5, cardE, cA, sum_product] at D
  simp only [sum_singleton, pair_eq_singleton, card_singleton, Nat.cast_one, mul_one] at D
  refine le_trans (le_of_eq (umean_congr fun P => ?_)) (D.trans_eq ?_)
  · simp only [c]
    rw [Ec_self, mul_assoc, mul_assoc]
    refine inC_congr fun p1 => ?_
    rw [mul_left_comm (q2 a b l l (lf S P))]
    refine inC_congr fun p2 => ?_
    rw [cv2_one p1 (out1 (by rw [Ec_self]; exact p2)) a b l l]
  · unfold dB mF
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by ring

theorem diagU [NeZero (go * 2)] (h2 : 2 ≤ go) {q : ℕ} (hI : Fintype.card I = q) {X : R1T} (hX : X.Ok q) {Φ : (I → Own1 (go * 2)) → Own1 (go * 2) → Own1 (go * 2) → ℚ}
    {Ψ : (I → Own1 (go * 2)) → Own1 (go * 2) → ℚ} (hV : Val1 q X Φ Ψ) {L : R0T} (hL : Valid q X L) {u u' : Fin (go * 2)} (hu : u ≠ u') (hp : u'.val % 2 = u.val % 2) (l : L16) (a b : Fin g) :
    umean (I → Own1 (go * 2)) (fun P => cv2 P (u, a) (u', b) l l * Φ P (u, l) (u', l)) ≤ bin2 q (pB q (go * 2) (Lg g L.KU) (uF go X.U)) := by
  set cl := clM (u, l) (u', l) with hcl
  have k0 := hX.ku
  have h0 : ∀ x, cl (u, x) = 0 ↔ x ∈ ({l} : Finset L16) := fun x => by
    simp only [hcl, clM, cm, mem_singleton, Prod.mk.injEq, true_and]; split_ifs <;> simp_all
  have h1 : ∀ x, cl (u, x) ≠ 1 := fun x => by simp only [hcl, clM, cm, Prod.mk.injEq, hu, false_and, if_false]; split_ifs <;> simp
  have h0' : ∀ x, cl (u', x) ≠ 0 := fun x => by simp only [hcl, clM, cm, Prod.mk.injEq, hu.symm, false_and, if_false]; split_ifs <;> simp
  have h1' : ∀ x, cl (u', x) = 1 ↔ x ∈ ({l} : Finset L16) := fun x => by
    simp only [hcl, clM, cm, mem_singleton, Prod.mk.injEq, hu.symm, false_and, if_false, true_and]; split_ifs <;> simp_all
  have h2' : ∀ x, cl (u, x) = 2 ↔ x ∈ (∅ : Finset L16) := fun x => by
    simp only [hcl, clM, cm, Prod.mk.injEq, hu, false_and, if_false, true_and, notMem_empty, iff_false]; split_ifs <;> simp_all
  have h2'' : ∀ x, cl (u', x) = 2 ↔ x ∈ (∅ : Finset L16) := fun x => by
    simp only [hcl, clM, cm, Prod.mk.injEq, hu.symm, false_and, if_false, true_and, notMem_empty, iff_false]; split_ifs <;> simp_all
  have hE : ∀ c ∈ Ec u u', cl c ≠ 0 ∧ cl c ≠ 1 := fun c hc => by
    simp only [Ec, Wc, mem_compl, mem_union, mem_filter, mem_univ, true_and, not_or] at hc
    simp only [hcl, clM, cm]
    rw [if_neg fun h => hc.1 (by rw [h]), if_neg fun h => hc.2 (by rw [h])]
    split_ifs <;> simp
  have hw : ∀ x, w5 X.kU (cl (u, x)) = wt 0 1 X.kU 1 (dx l x) := fun x => by
    rw [wt0_dx]; simp only [hcl, clM, cm, Prod.mk.injEq, hu, false_and, if_false, true_and]; split_ifs <;> simp_all [w5]
  have hw' : ∀ x, w5 X.kU (cl (u', x)) = wt 0 1 X.kU 1 (dx l x) := fun x => by
    rw [wt0_dx]; simp only [hcl, clM, cm, Prod.mk.injEq, hu.symm, false_and, if_false, true_and]; split_ifs <;> simp_all [w5]
  have w0 : ∀ j, 0 ≤ w5 X.kU j := fun j => by fin_cases j <;> simp [w5, k0]
  have key := cond2 hu (fun P => cv2 P (u, a) (u', b) l l * Φ P (u, l) (u', l)) (pB q (go * 2) (Lg g L.KU) (uF go X.U)) fun S S' d => ?_
  · rwa [hI] at key
  have cU : (S ∪ S').card = S.card + S'.card := card_union_of_disjoint d
  have cq : S.card + S'.card ≤ q := by rw [← cU, ← hI]; exact card_le_univ _
  let c : (I → Own1 (go * 2)) → ℚ := fun P => inC (Wc u) S P * inC (Wc u') S' P * (q1 a l (lf S P) * q1 b l (lf S' P))
  have un : ∀ P j, nc cl (S ∪ S') P j = nc cl S P j + nc cl S' P j := fun P j => hs_union d _ P
  have D := diagX hI (cl := cl) (E := Ec u u') hE (U := S ∪ S') (c := c) (X := fun P => Φ P (u, l) (u', l))
    (fun P => mul_nonneg (mul_nonneg (inC_nn _ _ _) (inC_nn _ _ _)) (mul_nonneg (q1_nonneg _ _ _) (q1_nonneg _ _ _)))
    (fun P P' h => by
      have e1 : ∀ i ∈ S, P i = P' i := fun i hi => h i (mem_union_left _ hi)
      have e2 : ∀ i ∈ S', P i = P' i := fun i hi => h i (mem_union_right _ hi)
      simp only [c, inC_dep _ S P P' e1, inC_dep _ S' P P' e2, lf_dep S P P' e1, lf_dep S' P P' e2])
    (fun P hP => by
      have l1 := left_ne_zero_of_mul hP
      rw [un, nc_lf h2' (inC_ne (left_ne_zero_of_mul l1)), nc_lf h2'' (inC_ne (right_ne_zero_of_mul l1)), hs_empty, hs_empty]) (K := range (S.card + 1) ×ˢ range (S'.card + 1))
    (fun P hP => by
      have l1 := left_ne_zero_of_mul hP
      have p1 := inC_ne (left_ne_zero_of_mul l1)
      have p2 := inC_ne (right_ne_zero_of_mul l1)
      rw [un, un, nc_lf h0 p1, nc_lf h1' p2, nc_lf (j := 1) (Q := ∅) (fun x => by simp [h1 x]) p1, nc_lf (j := 0) (Q := ∅) (fun x => by simp [h0' x]) p2, hs_empty, hs_empty, add_zero, zero_add]
      have b1 := hs_le univ {l} (lf S P)
      have b2 := hs_le univ {l} (lf S' P)
      rw [card_univ, Fintype.card_coe] at b1 b2
      simp only [mem_product, mem_range]; omega)
    (fun k hk => by simp only [mem_product, mem_range] at hk; omega) k0 hX.u0 hX.uc
    (fun P _ => by
      have hg : u.val % 2 = u'.val % 2 ∧ l = l := ⟨hp.symm, rfl⟩
      have hne : ((u, l) : Own1 (go * 2)) ≠ (u', l) := fun h => hu (congrArg Prod.fst h)
      obtain ⟨a1, a2, a3, a4⟩ := stM (t := (u, l)) (t' := (u', l)) hg P
      have := hV.u P (u, l) (u', l) hg hne
      rwa [a1, a2 hne, a3, a4, show nc (clM (u, l) (u', l)) univ P 0 + nc (clM (u, l) (u', l)) univ P 1 + nc (clM (u, l) (u', l)) univ P 2 - nc (clM (u, l) (u', l)) univ P 0 -
        nc (clM (u, l) (u', l)) univ P 1 = nc (clM (u, l) (u', l)) univ P 2 by omega] at this)
    (J := fun k => (1 / (go * 2 : ℕ)) ^ (S.card + S'.card) * (Lg g L.KU S.card k.1 * Lg g L.KU S'.card k.2))
    (fun k hk => by simp only [w5_prod]; exact own2J h0 h1 h0' h1' w0 hw hw' hL.ku d cq a b hk)
  have e2 : ((fib cl 2 ∩ Ec u u').card : ℚ) = go - 2 := by
    have := celM (t := (u, l)) (t' := (u', l)) 2
    rw [(cnt_m _ _).1, (cnt_m _ _).2] at this
    rw [this]; simp [Nat.cast_sub h2, hu, hp]
  have e5 : ((fib cl 5 ∩ Ec u u').card : ℚ) = 7 * go - 6 := by
    have := celM (t := (u, l)) (t' := (u', l)) 5
    rw [(cnt_m _ _).1, (cnt_m _ _).2] at this
    rw [this]; simp [Nat.cast_sub h2, hu, hp]; ring
  rw [e2, e5, cardE, cA, card_pair hu] at D
  refine le_trans (le_of_eq (umean_congr fun P => ?_)) (D.trans_eq ?_)
  · simp only [c]
    change inC (Wc u) S P * inC (Wc u') S' P * inC (Ec u u') (S ∪ S')ᶜ P * _ = _
    rw [inC_eq, inC_eq, inC_eq]
    by_cases p1 : ∀ i ∈ S, P i ∈ Wc u
    · by_cases p2 : ∀ i ∈ S', P i ∈ Wc u'
      · by_cases p3 : ∀ i ∈ (S ∪ S')ᶜ, P i ∈ Ec u u'
        · have dW : ∀ x, x ∈ Wc u → x ∉ Wc u' := fun x h h' => hu ((mem_filter.mp h).2.symm.trans (mem_filter.mp h').2)
          have r : ∀ i, i ∉ S → i ∉ S' → P i ∉ Wc u ∧ P i ∉ Wc u' := fun i h1 h2 => by simpa [Ec] using p3 i (by simp [h1, h2])
          rw [cv2_two hu d p1 (fun i hi => by
            by_cases h : i ∈ S'
            · exact fun h' => dW _ h' (p2 i h)
            · exact (r i hi h).1) p2 (fun i hi => by
            by_cases h : i ∈ S
            · exact dW _ (p1 i h)
            · exact (r i h hi).2) a b l l, if_pos p1, if_pos p2, if_pos p3]; ring
        · rw [if_neg p3]; ring
      · rw [if_neg p2]; ring
    · rw [if_neg p1]; ring
  · unfold pB uF
    rw [cU, ← Nat.sub_sub, sum_product, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [show (16 * (2 : ℕ) : ℚ) = 32 by norm_num]; ring

-- Price a fixed ordered pair before summing over the second target.
theorem oneCell (h2 : 2 ≤ go) {q : ℕ} (hI : Fintype.card I = q) {X : R1T}
    (hX : X.Ok q) {L : R0T} (hL : Valid q X L)
    {Φ : (I → Own1 (go * 2)) → Own1 (go * 2) → Own1 (go * 2) → ℚ}
    {Ψ : (I → Own1 (go * 2)) → Own1 (go * 2) → ℚ} (hV : Val1 q X Φ Ψ)
    (t s : Own0 (go * 2) g) (l m : L16) :
    umean (I → Own1 (go * 2)) (fun P => cv2 P t s l m *
      if s = t ∧ m = l then Ψ P (nx0 t l) else Φ P (nx0 t l) (nx0 s m)) ≤ cells q go g X L t s l m := by
  have nz : NeZero (go * 2) := ⟨by omega⟩
  obtain ⟨u,a⟩ := t
  obtain ⟨u',b⟩ := s
  unfold cells
  dsimp only
  by_cases hu : u' = u
  · subst hu
    rw [if_pos rfl]
    by_cases hm : m = l
    · subst hm
      rw [if_pos rfl]
      by_cases hb : b = a
      · subst hb
        simp only [and_self, if_true]
        exact diagM h2 hI hX.o u' m (fun P => hV.o P _) fun S x hx => by
          have c := Fintype.card_coe S
          have := law2 (Z := S) hL.k2 b m (x := x) (by rw [c, ← hI]; exact card_le_univ _) (by omega)
          rwa [c] at this
      · simp only [Prod.mk.injEq, hb, and_false, false_and, if_false]
        exact diagM h2 hI hX.m u' m (fun P => hV.m P _) fun S x hx => by
          have c := Fintype.card_coe S
          have := lawJ (Z := S) hL.j (Ne.symm hb) m (x := x) (by rw [c, ← hI]; exact card_le_univ _) (by omega)
          rwa [c] at this
    · simp only [hm, and_false, if_false]
      exact selfG h2 hI hX hV hL u' (Ne.symm hm) a b
  · simp only [Prod.mk.injEq, hu, false_and, if_false]
    by_cases hp : u'.val % 2 = u.val % 2
    · rw [if_pos hp]
      by_cases hm' : m = l
      · subst hm'; rw [if_pos rfl]; exact diagU h2 hI hX hV hL (Ne.symm hu) hp m a b
      rw [if_neg hm']
      have e0 : dx l m ≠ 0 := fun h => hm' ((dx0 l m).mp h)
      refine farG hI hX hV (Ne.symm hu) (fun h => hm' h.2.symm) (celP_ok h2 (Ne.symm hu) hp (Ne.symm hm')) (wf := fun f => wt (dx l m) f.k f.t f.v) (wp := wt (dx l m) X.kb (X.kk (dx l m)) 1)
        (fun f x => ?_) (fun f x => ?_) (fun x => ?_) (fun x => ?_) (hL.fp _ e0) (hL.pp _ e0) a b
      · rw [wt_dx]; simp only [clF, ca, Prod.mk.injEq, Ne.symm hu, false_and, if_false, true_and, decide_true, hp]
        split_ifs <;> simp_all [wF]
      · rw [dx_comm l m, wt_dx]; simp only [clF, ca, Prod.mk.injEq, hu, false_and, if_false, true_and, decide_true, hp]
        split_ifs <;> simp_all [wF]
      · rw [wt_dx]; simp only [clF, ca, R1T.kk, dx4, Prod.mk.injEq, Ne.symm hu, false_and, if_false, true_and, decide_true, hp, eq_comm (a := m.val % 4)]
        split_ifs <;> simp_all [wP]
      · rw [dx_comm l m, wt_dx]; simp only [clF, ca, R1T.kk, dx4, Prod.mk.injEq, hu, false_and, if_false, true_and, decide_true, hp, eq_comm (a := m.val % 4)]
        split_ifs <;> simp_all [wP]
    · rw [if_neg hp]
      refine farG hI hX hV (Ne.symm hu) (fun h => hp h.1.symm) (celQ_ok h2 hp l m) (wf := fun f => wt (dx l m) f.t f.t f.v) (wp := wt (dx l m) (X.kk (dx l m)) (X.kk (dx l m)) 1)
        (fun f x => ?_) (fun f x => ?_) (fun x => ?_) (fun x => ?_) (hL.fq _) (hL.pq _) a b
      · rw [wt_dx]; simp only [clF, ca, Prod.mk.injEq, Ne.symm hu, false_and, if_false, true_and, decide_true, Ne.symm hp]
        split_ifs <;> simp_all [wF]
      · rw [dx_comm l m, wt_dx]; simp only [clF, ca, Prod.mk.injEq, hu, false_and, if_false, true_and, decide_true, hp]
        split_ifs <;> simp_all [wF]
      · rw [wt_dx]; simp only [clF, ca, R1T.kk, dx4, Prod.mk.injEq, Ne.symm hu, false_and, if_false, true_and, decide_true, Ne.symm hp, eq_comm (a := m.val % 4)]
        split_ifs <;> simp_all [wP]
      · rw [dx_comm l m, wt_dx]; simp only [clF, ca, R1T.kk, dx4, Prod.mk.injEq, hu, false_and, if_false, true_and, decide_true, hp, eq_comm (a := m.val % 4)]
        split_ifs <;> simp_all [wP]
end
end Pair54.Local11
end

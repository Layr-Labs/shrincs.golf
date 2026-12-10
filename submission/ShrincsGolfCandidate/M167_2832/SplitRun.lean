import ShrincsGolfCandidate.M167_2832.SplitRunBase
import ShrincsGolfCandidate.M167_2832.SplitLocalRun
import ShrincsGolfCandidate.M167_2832.SplitClosure
import ShrincsGolfCandidate.M167_2832.SplitRun5

/-! # Heavy-path split: the path DP on the real tables (`SplitRun.lean`) -/

namespace ShrincsGolfCandidate.M167_2832.SplitRun

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.OccDPBridge
open ShrincsGolfCandidate.M167_2832.SplitDefs
open ShrincsGolfCandidate.M167_2832.SplitLaw
open ShrincsGolfCandidate.M167_2832.SplitDP
open ShrincsGolfCandidate.M167_2832.SplitFast
open ShrincsGolfCandidate.M167_2832.SplitData
open ShrincsGolfCandidate.M167_2832.SplitRunBase
open ShrincsGolfCandidate.M167_2832.PairDPLocalData (tvL1_256 tvL2_256)
open ShrincsGolfCandidate.M167_2832.SplitLocal (Ksplit ksplit_law KtabF ktabF_eq)

set_option exponentiation.threshold 3000

/-- Bucket law chosen from `KLaw`. -/
noncomputable def wK (is0 : Bool) (z m j : ℕ) : ℕ → ℕ := by
  classical
  exact if h : z ≤ 20 ∧ m ≤ z ∧ m ≤ 6 ∧ j ≤ z then
    (match is0 with
      | true => (ksplit_law z m j h.1 h.2.1 h.2.2.1 h.2.2.2).1.choose
      | false => (ksplit_law z m j h.1 h.2.1 h.2.2.1 h.2.2.2).2.choose)
  else fun _ => 0

theorem wok0 {q : ℕ} (hq : q ≤ 20) : WOK true rkWord0 q (wK true) := by
  intro z m hz hmz hm j hj Z _ _ M l hZ hM
  have h : z ≤ 20 ∧ m ≤ z ∧ m ≤ 6 ∧ j ≤ z := ⟨by omega, hmz, hm, hj⟩
  simp only [wK, dif_pos h]
  exact (ksplit_law z m j h.1 h.2.1 h.2.2.1 h.2.2.2).1.choose_spec.2 M l hZ hM

theorem wokM {q : ℕ} (hq : q ≤ 20) : WOK false rkWordM q (wK false) := by
  intro z m hz hmz hm j hj Z _ _ M l hZ hM
  have h : z ≤ 20 ∧ m ≤ z ∧ m ≤ 6 ∧ j ≤ z := ⟨by omega, hmz, hm, hj⟩
  simp only [wK, dif_pos h]
  exact (ksplit_law z m j h.1 h.2.1 h.2.2.1 h.2.2.2).2.choose_spec.2 M l hZ hM

theorem pk_eq (is0 : Bool) {z m j : ℕ} (hz : z ≤ 20) (hmz : m ≤ z) (hm : m ≤ 6) (hj : j ≤ z) :
    PK (wK is0) z m j = Ksplit is0 z m j := by
  have h : z ≤ 20 ∧ m ≤ z ∧ m ≤ 6 ∧ j ≤ z := ⟨hz, hmz, hm, hj⟩
  unfold PK
  simp only [w7, show m ≠ 7 by omega, if_false]
  cases is0
  · simp only [wK, dif_pos h]
    exact (ksplit_law z m j h.1 h.2.1 h.2.2.1 h.2.2.2).2.choose_spec.1.symm
  · simp only [wK, dif_pos h]
    exact (ksplit_law z m j h.1 h.2.1 h.2.2.1 h.2.2.2).1.choose_spec.1.symm

theorem pk7 (w : ℕ → ℕ → ℕ → ℕ → ℕ) (z j : ℕ) :
    PK w z 7 j = Nat.mul (Nat.mul (Nat.choose z j) (Nat.pow 15 (Nat.sub z j))) (Nat.mul (Nat.pow 2 77) (Nat.pow (Nat.pow 2 320) 220)) := by
  unfold PK
  rw [Finset.sum_eq_single 0]
  · simp only [w7, if_true]; exact mul_assoc _ _ _
  · intro b _ hb; simp [w7, hb]
  · simp

theorem force3_eq {β : Type} (l : List (List (List ℕ))) (k : List (List (List ℕ)) → β) : force3 l k = k l :=
  forceL_eq force2_eq l k

theorem ful_ok (is0 : Bool) {q : ℕ} (hq : q ≤ 20) : TOK q (ful q (KtabF is0)) (PK (wK is0)) := by
  intro z hz m hm hmz
  unfold ful
  rw [mp_eq, nth_map [] _ (Nat.lt_succ_of_le hz), mp_eq, nth_map [] _ (by rw [cond_ble]; split_ifs <;> omega)]
  by_cases h7 : m = 7
  · subst h7
    refine (mp_eq _ _).trans (List.map_congr_left fun j _ => (pk7 _ z j).symm)
  · rw [show Nat.beq m 7 = false from SplitLocal.beqF h7]
    refine (mp_eq _ _).trans (List.map_congr_left fun j hj => ?_)
    have hj' := List.mem_range.mp hj
    exact (ktabF_eq is0 (by omega) hmz (by omega) (by omega)).trans (pk_eq is0 (by omega) hmz (by omega) (by omega)).symm

theorem forceC_eq {β : Type} (c : Cst) (k : Cst → β) : forceC c k = k c := by
  unfold forceC; simp only [force_eq]

theorem iXp_eq (q : ℕ) : iXp q = iX q := by
  have h1 : ∀ m < 8, nth 0 t1 m = cd (tvL1_256 m) 96 := by decide +kernel
  have h2 : ∀ m < 8, nth 0 t2 m = tvL2_256 m := by decide +kernel
  unfold iXp iX
  rw [mp_eq, mp_eq]
  refine congrArg _ (List.map_congr_left fun m hm => ?_)
  rw [h1 m (List.mem_range.mp hm), h2 m (List.mem_range.mp hm)]

theorem iDp_eq (q : ℕ) : iDp q = iD q := by
  have h2 : ∀ m < 8, cd (nth 0 t2 m) 96 = tD m := by decide +kernel
  unfold iDp iD
  rw [mp_eq, mp_eq]
  exact congrArg _ (List.map_congr_left fun m hm => h2 m (List.mem_range.mp hm))

theorem dpq_ok {q : ℕ} (hq : q ≤ 20) : meanCost (Fin q) ≤ (dpq SplitLocal.K0L SplitLocal.KML q : ℚ) / 2 ^ 160 := by
  rw [← SplitLocal.tab0, ← SplitLocal.tabM]
  unfold dpq
  simp only [force3_eq, forceC_eq, force1_eq, force2_eq, iXp_eq, iDp_eq]
  exact run_sound hq (wok0 hq) (wokM hq) eF_ok (cst_ok q) (ful_ok false hq) (ful_ok true hq) (k2M_tok hq) (k20_tok hq)
    (bin_eq q) (init_ok q)

theorem cost_of {q n : ℕ} (hq : q ≤ 20) (h : Nat.ble (dpq SplitLocal.K0L SplitLocal.KML q) n = true) :
    meanCost (Fin q) ≤ (n : ℚ) / 2 ^ 160 :=
  (dpq_ok hq).trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.ble_eq.mp h) (by positivity))

/-- **The table bounds the mean split cost.** -/
theorem cost_ok {q : ℕ} (h1 : 1 ≤ q) (hq : q ≤ 20) : meanCost (Fin q) ≤ (SplitClosure.costTbl q : ℚ) / 2 ^ 160 := by
  have e : ∀ {q n : ℕ}, SplitClosure.costTbl q = n → q ≤ 20 → Nat.ble (dpq SplitLocal.K0L SplitLocal.KML q) n = true →
      meanCost (Fin q) ≤ (SplitClosure.costTbl q : ℚ) / 2 ^ 160 := fun h hq h' => by rw [h]; exact cost_of hq h'
  interval_cases q
  · exact e (by decide) hq chk1
  · exact e (by decide) hq chk2
  · exact e (by decide) hq chk3
  · exact e (by decide) hq chk4
  · exact e (by decide) hq chk5
  · exact e (by decide) hq chk6
  · exact e (by decide) hq chk7
  · exact e (by decide) hq chk8
  · exact e (by decide) hq chk9
  · exact e (by decide) hq chk10
  · exact e (by decide) hq chk11
  · exact e (by decide) hq chk12
  · exact e (by decide) hq chk13
  · exact e (by decide) hq chk14
  · exact e (by decide) hq chk15
  · exact e (by decide) hq chk16
  · exact e (by decide) hq chk17
  · exact e (by decide) hq chk18
  · exact e (by decide) hq chk19
  · exact e (by decide) hq chk20

end ShrincsGolfCandidate.M167_2832.SplitRun

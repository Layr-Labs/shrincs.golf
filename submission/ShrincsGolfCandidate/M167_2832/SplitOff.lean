import ShrincsGolfCandidate.M167_2832.SplitOffPath
import ShrincsGolfCandidate.M167_2832.SplitRunBase
import ShrincsGolfCandidate.M167_2832.SplitClosure

/-!
# Heavy-path split: off-diagonal second moment of one load (`SplitOff.lean`)

`runD` evaluates the same-path part `dlRoot` of the pair DP on lists. The kernel checks that it is at least `diagOwn`.
-/

namespace ShrincsGolfCandidate.M167_2832.SplitOff

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.PairDPKernel (k2Entry b16Exact)
open ShrincsGolfCandidate.M167_2832.PairDPLocalData (PUNIT Q_PAIR tvL2_256)
open ShrincsGolfCandidate.M167_2832.MergeSummary (pairTblJ pairValJ_eq)
open ShrincsGolfCandidate.M167_2832.SplitDefs
open ShrincsGolfCandidate.M167_2832.SplitFast
open ShrincsGolfCandidate.M167_2832.SplitData
open ShrincsGolfCandidate.M167_2832.SplitRunBase
open ShrincsGolfCandidate.M167_2832.SplitClosure (diagOwn)

set_option exponentiation.threshold 1000
set_option maxRecDepth 100000

/-! ### Program -/

noncomputable def zipL (l : List ℕ) : List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun _ => [])
    (fun a _ ih m => List.rec (motive := fun _ => List ℕ) []
      (fun b m' _ => Nat.div (Nat.add a (Nat.mul 15 b)) 16 :: ih m') m) l

theorem zipL_map (f g : ℕ → ℕ) (l : List ℕ) : zipL (l.map f) (l.map g) = l.map fun i => (f i + 15 * g i) / 16 := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons ((f a + 15 * g a) / 16)) ih

/-- Next binomial layer, rounded down. -/
noncomputable def layerL (l : List (List ℕ)) : List (List ℕ) :=
  List.rec (motive := fun _ => List (List ℕ)) [] (fun a t ih =>
    List.rec (motive := fun _ => List (List ℕ)) [] (fun b _ _ => zipL b a :: ih) t) l

theorem layerL_map (F : ℕ → ℕ → ℕ) : ∀ (n s : ℕ),
    layerL ((List.range' s (n + 1)).map fun a => (List.range 8).map (F a)) =
      (List.range' s n).map fun a => (List.range 8).map fun m => (F (a + 1) m + 15 * F a m) / 16
  | 0, s => rfl
  | n + 1, s => by
    have ih := layerL_map F n (s + 1)
    rw [List.range'_succ (s := s) (n := n + 1), List.range'_succ (s := s) (n := n), List.map_cons, List.map_cons, ← ih,
      ← zipL_map (F (s + 1)) (F s)]
    rw [List.range'_succ (s := s + 1) (n := n), List.map_cons]
    rfl

theorem layerL_mat (n : ℕ) (F : ℕ → ℕ → ℕ) :
    layerL (mat (n + 1) F) = mat n fun a m => (F (a + 1) m + 15 * F a m) / 16 := by
  unfold mat; rw [List.range_eq_range' (n := n + 1), List.range_eq_range' (n := n)]; exact layerL_map F n 0

noncomputable def rowL (K2 : List (List (List ℕ))) (z : ℕ) (pd : List ℕ) : List ℕ :=
  mp (fun m => cond (Nat.ble m z) (Nat.div (dot (nth [] (nth [] K2 z) m) pd 0) (Nat.mul 16 (Nat.pow 2 256))) 0) (List.range 8)

/-- Rows `n - 1` down to 0 of the next state. -/
noncomputable def loopL (K2 : List (List (List ℕ))) (k : List (List ℕ) → ℕ) (n : ℕ) : List (List ℕ) → List (List ℕ) → ℕ :=
  Nat.rec (motive := fun _ => List (List ℕ) → List (List ℕ) → ℕ) (fun _ o => k o)
    (fun z ih L o => force1 (pick L) fun pd => force1 (rowL K2 z pd) fun r => force2 (layerL L) fun L' => ih L' (r :: o)) n

noncomputable def iterL (q : ℕ) (K2 : List (List (List ℕ))) (k : List (List ℕ) → ℕ) (n : ℕ) : List (List ℕ) → ℕ :=
  Nat.rec (motive := fun _ => List (List ℕ) → ℕ) k (fun _ ih D => loopL K2 ih (Nat.succ q) D []) n

noncomputable def finL (q : ℕ) (D : List (List ℕ)) : ℕ :=
  force1 (mp (b16Exact q) (List.range (Nat.succ q))) fun b => Nat.div (dot b (pick D) 0) (Nat.mul 16 (Nat.pow 2 256))

/-- Ten middle rounds, round 0 and the start nibble. -/
noncomputable def runD (q : ℕ) : ℕ :=
  force2 (mp (fun _ => mp tvL2_256 (List.range 8)) (List.range (Nat.succ q))) fun D =>
    iterL q k2M (iterL q k20 (finL q) 1) 10 D

/-! ### The program computes `dlRoot` -/

theorem loopL_eq {q : ℕ} {is0 : Bool} {T : List (List (List ℕ))} (hT : TOK q T (k2Entry is0)) (v : ℕ → ℕ → ℕ)
    (k : List (List ℕ) → ℕ) : ∀ n ≤ q + 1, ∀ o,
    loopL T k n (mat n fun a m => esLow v (q + 1 - n) a m) o = k (mat n (dlStep q is0 v) ++ o) := by
  intro n
  induction n with
  | zero => intro _ o; rfl
  | succ z ih =>
    intro hz o
    have hq : q + 1 - (z + 1) = q - z := by omega
    have hq2 : q + 1 - z = q - z + 1 := by omega
    have hr : rowL T z (pick (mat (z + 1) fun a m => esLow v (q - z) a m)) = (List.range 8).map (dlStep q is0 v z) := by
      unfold rowL
      rw [mp_eq]
      refine List.map_congr_left fun m hm => ?_
      rw [List.mem_range] at hm
      rw [cond_ble, dlStep, min_eq_left (show m ≤ 7 by omega)]
      by_cases h : m ≤ z
      · rw [if_pos h, if_pos ⟨h, by omega⟩, hT z (by omega) m (by omega) h, pick_mat, dot_map, zero_add, sum_range_map]
        rfl
      · rw [if_neg h, if_neg fun h' => h h'.1]
    rw [hq]
    refine (force1_eq _ _).trans ((force1_eq _ _).trans ((force2_eq _ _).trans ?_))
    rw [hr, layerL_mat]
    have hl : (mat z fun a m => (esLow v (q - z) (a + 1) m + 15 * esLow v (q - z) a m) / 16) =
        mat z fun a m => esLow v (q + 1 - z) a m := by rw [hq2]; rfl
    rw [hl]
    refine (ih (by omega) _).trans ?_
    congr 1; simp [mat, List.range_succ]

theorem loopL_full {q : ℕ} {is0 : Bool} {T : List (List (List ℕ))} (hT : TOK q T (k2Entry is0)) (v : ℕ → ℕ → ℕ)
    (k : List (List ℕ) → ℕ) : loopL T k (Nat.succ q) (mat (q + 1) v) [] = k (mat (q + 1) (dlStep q is0 v)) := by
  have h := loopL_eq hT v k (q + 1) le_rfl []
  rw [Nat.sub_self, List.append_nil] at h
  exact h

theorem runD_eq {q : ℕ} (hq : q ≤ 20) : runD q = dlRoot q (dl q 11) := by
  have hit : ∀ n d k, d + n ≤ 10 → iterL q k2M k n (mat (q + 1) (dl q d)) = k (mat (q + 1) (dl q (d + n))) := by
    intro n
    induction n with
    | zero => intro d k _; rfl
    | succ n ih =>
      intro d k h
      refine (loopL_full (k2M_tok hq) (dl q d) (iterL q k2M k n)).trans ?_
      have hd : dlStep q false (dl q d) = dl q (d + 1) := by
        have : (d == 10) = false := by simp; omega
        rw [dl, this]
      rw [hd, ih (d + 1) k (by omega), show d + 1 + n = d + (n + 1) by omega]
  refine (force2_eq _ _).trans ?_
  have h0 : mp (fun _ => mp tvL2_256 (List.range 8)) (List.range (Nat.succ q)) = mat (q + 1) (dl q 0) := by
    rw [mp_eq, mp_eq]; rfl
  rw [h0, hit 10 0 _ (by omega)]
  refine (loopL_full (k20_tok hq) (dl q 10) (finL q)).trans ?_
  refine (force1_eq _ _).trans ?_
  rw [mp_eq, pick_mat, dot_map, zero_add, sum_range_map]
  rfl

/-! ### Kernel check -/

theorem runD_chk : ((List.range 21).all fun q => Nat.ble (diagOwn q) (runD q)) = true := by decide +kernel

/-- **Off-diagonal second moment of one load.** -/
theorem offF_le_tbl {q : ℕ} (h1 : 1 ≤ q) (hq : q ≤ 20) :
    offF (Fin q) ≤ ((pairTblJ q - diagOwn q : Nat) : ℚ) / 2 ^ 256 := by
  refine (offF_le MergeRun.mergeHypM (q := q) hq (hq.trans (by decide))).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have hv : PairDPKernel.rootProjPairDef q (MergeStep.stateJ MergeRun.JM q 11) = pairTblJ q := pairValJ_eq h1 hq
  rw [hv, ← runD_eq hq]
  exact_mod_cast Nat.sub_le_sub_left (Nat.ble_eq.mp (List.all_eq_true.mp runD_chk q (List.mem_range.mpr (by omega)))) _

end ShrincsGolfCandidate.M167_2832.SplitOff

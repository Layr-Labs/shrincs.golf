import ShrincsGolfCandidate.M167_2832.PairDPLocalCert
import ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids
import ShrincsGolfCandidate.M167_2832.BgsWOrder

/-!
# `M167_2832` (`B_7884_E10`) Certified Split-Leaf (`Vs sne`) `2^256` Local Bound (`PairDPKSplitCert.lean`)

Connects the pure-`Nat` `max`-shared, `pfGrid`-collapsed kernel certificates in `PairDPKSplitGrids`
(`checkV1V2Nat_all`) and the `2^256`-scaled tables in `PairDPKSplitData` (`locSplitGL256`) to:
- `guardlessLocSplitBound256`: exact 2-target split-leaf (`l1 ≠ l2`) Model E guardless local
  coverage average over `{p : Fin 16 × Fin 16 // p.1 ≠ p.2}` `≤ locSplitGL256 is0 v1 v2 o a1z a2z u / PUNIT`.
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPKSplitCert

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.OccLocal
open ShrincsGolfCandidate.M167_2832.OccLocalCert
open ShrincsGolfCandidate.M167_2832.PairDPLocalData
open ShrincsGolfCandidate.M167_2832.PairDPLocalGrids
open ShrincsGolfCandidate.M167_2832.PairDPKSplitData
open ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids
open scoped BigOperators

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 10000
set_option linter.constructorNameAsVariable false

/-! ### 1. Computable Finite Geometry, Bitmask & Table Facts (Before `Classical`) -/

abbrev f40 : Fin 4 := ⟨0, by decide⟩
abbrev f41 : Fin 4 := ⟨1, by decide⟩
abbrev f42 : Fin 4 := ⟨2, by decide⟩
abbrev f43 : Fin 4 := ⟨3, by decide⟩

abbrev NePair16 := {p : Fin 16 × Fin 16 // p.1 ≠ p.2}

theorem pUnit_pos_q : (0 : ℚ) < (PUNIT : ℚ) := by unfold PUNIT PBITS; positivity

theorem nePair_card_cert : Fintype.card NePair16 = 240 := by decide +kernel

theorem other2_card_cert :
    ∀ lp : NePair16, Fintype.card {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} = 14 := by decide +kernel

theorem nePair_fiber_card :
    ∀ ds : Fin 4,
      (Finset.univ.filter fun lp : NePair16 => inSibBlock ds lp.val.1 lp.val.2).card =
        16 * 2 ^ (3 - ds.val) := by decide +kernel

theorem inSibBlock_symm :
    ∀ (d : Fin 4) (l1 l2 : Fin 16), inSibBlock d l1 l2 ↔ inSibBlock d l2 l1 := by decide +kernel

theorem inSibBlock_not_same :
    ∀ (d : Fin 4) (l x : Fin 16), inSibBlock d l x → ¬ inSameSubtree d l x := by decide +kernel

theorem divDepth_lt_geom :
    ∀ (l1 l2 x : Fin 16) (ds d : Fin 4), inSibBlock ds l1 l2 → d.val < ds.val →
      (inSibBlock d l1 x ↔ inSibBlock d l2 x) ∧
      (inSameSubtree d l1 x ↔ inSameSubtree d l2 x) ∧
      inSameSubtree d l1 l2 ∧ ¬ inSibBlock d l1 l2 ∧
      (inSibBlock d l1 x → x ≠ l1 ∧ x ≠ l2) := by decide +kernel

theorem divDepth_gt_geom :
    ∀ (l1 l2 : Fin 16) (ds d : Fin 4), inSibBlock ds l1 l2 → ds.val < d.val →
      ¬ inSibBlock d l1 l2 ∧ ¬ inSameSubtree d l1 l2 := by decide +kernel

theorem divDepth_before_gl :
    ∀ (l x : Fin 16) (d j : Fin 4), inSibBlock d l x → j.val < d.val → inSameSubtree j l x := by decide +kernel

theorem divDepth_after_gl :
    ∀ (l x : Fin 16) (d j : Fin 4), inSibBlock d l x → d.val < j.val →
      ¬ inSibBlock j l x ∧ ¬ inSameSubtree j l x := by decide +kernel

theorem divDepth_other_cases :
    ∀ (l1 l2 x : Fin 16) (ds : Fin 4), inSibBlock ds l1 l2 → x ≠ l1 → x ≠ l2 →
      (∃ d : Fin 4, d.val < ds.val ∧ inSibBlock d l1 x ∧ inSibBlock d l2 x) ∨
      (∃ d : Fin 4, ds.val < d.val ∧ inSibBlock d l1 x ∧ inSibBlock ds l2 x) ∨
      (∃ d : Fin 4, ds.val < d.val ∧ inSibBlock ds l1 x ∧ inSibBlock d l2 x) := by decide +kernel

theorem sibBlock_ds_sdiff_eq :
    ∀ (l1 l2 : Fin 16) (ds : Fin 4), inSibBlock ds l1 l2 →
      sibBlockFinset l2 ds \ {l1} =
        (Finset.univ.filter fun d : Fin 4 => ds.val < d.val).biUnion (sibBlockFinset l1) := by decide +kernel

theorem sibBlock_3_unique :
    ∀ (l1 l2 x : Fin 16), inSibBlock f43 l1 l2 → (inSibBlock f43 l1 x ↔ x = l2) := by decide +kernel

theorem sibBlock_ds_l2_mem :
    ∀ (l1 l2 : Fin 16) (ds : Fin 4), inSibBlock ds l1 l2 → l2 ∈ sibBlockFinset l1 ds := by decide +kernel

theorem sibBlock_ne_disj_l2 :
    ∀ (l1 l2 x : Fin 16) (ds d : Fin 4), inSibBlock ds l1 l2 → d ≠ ds →
      inSibBlock d l1 x → x ≠ l1 ∧ x ≠ l2 := by decide +kernel

theorem sibBlock_sub_other2_sdiff :
    ∀ (l1 l2 x : Fin 16) (ds : Fin 4), inSibBlock ds l1 l2 →
      x ∈ sibBlockFinset l1 ds \ {l2} → x ≠ l1 ∧ x ≠ l2 := by decide +kernel

theorem sibBlock_sdiff_card :
    ∀ (l1 l2 : Fin 16) (ds : Fin 4), inSibBlock ds l1 l2 →
      (sibBlockFinset l1 ds \ {l2}).card = 2 ^ (3 - ds.val) - 1 := by decide +kernel

theorem sibBlock_disjoint_lt_gt :
    ∀ (l1 l2 : Fin 16) (ds d1 d2 : Fin 4), inSibBlock ds l1 l2 → d1.val < ds.val → ds.val < d2.val →
      Disjoint (sibBlockFinset l1 d1) (sibBlockFinset l1 d2) ∧
      Disjoint (sibBlockFinset l1 d1) (sibBlockFinset l2 d2) ∧
      Disjoint (sibBlockFinset l1 d1) (sibBlockFinset l1 ds \ {l2}) ∧
      Disjoint (sibBlockFinset l1 d1) (sibBlockFinset l2 ds \ {l1}) := by decide +kernel

theorem sibBlock_disjoint_sides :
    ∀ (l1 l2 : Fin 16) (ds d1 d2 : Fin 4), inSibBlock ds l1 l2 → ds.val < d1.val → ds.val < d2.val →
      Disjoint (sibBlockFinset l1 d1) (sibBlockFinset l2 d2) ∧
      Disjoint (sibBlockFinset l1 d1) (sibBlockFinset l1 ds \ {l2}) ∧
      Disjoint (sibBlockFinset l2 d2) (sibBlockFinset l2 ds \ {l1}) ∧
      Disjoint (sibBlockFinset l1 ds \ {l2}) (sibBlockFinset l2 ds \ {l1}) := by decide +kernel

theorem sibBlock_disjoint_same_side :
    ∀ (l : Fin 16) (d1 d2 : Fin 4), d1 ≠ d2 → Disjoint (sibBlockFinset l d1) (sibBlockFinset l d2) := by
  decide +kernel

theorem sibBlock_lt_eq :
    ∀ (l1 l2 : Fin 16) (ds d : Fin 4), inSibBlock ds l1 l2 → d.val < ds.val →
      sibBlockFinset l1 d = sibBlockFinset l2 d := by decide +kernel

theorem maskOfFinset_finsetOfMask_n :
    ∀ (n : Fin 5) (m : Fin (1 <<< n.val)), maskOfFinset (finsetOfMask (n := n.val) m.val) = m.val := by
  decide +kernel

theorem finsetOfMask_maskOfFinset_n :
    ∀ (n : Fin 5) (S : Finset (Fin n.val)), finsetOfMask (n := n.val) (maskOfFinset S) = S := by
  decide +kernel

theorem finsetOfMask_card_eq_pop4 :
    ∀ (n : Fin 5) (m : Fin (1 <<< n.val)), (finsetOfMask (n := n.val) m.val).card = pop4 m.val := by
  decide +kernel

theorem maskOfFinset_lt_n (n : Fin 5) (S : Finset (Fin n.val)) :
    maskOfFinset S < 1 <<< n.val := by
  unfold maskOfFinset
  have hle : ∑ i ∈ S, (1 <<< i.val) ≤ ∑ i : Fin n.val, (1 <<< i.val) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => Nat.zero_le _)
  have htot : ∑ i : Fin n.val, (1 <<< i.val) < 1 <<< n.val := by fin_cases n <;> decide
  omega

theorem pascal21_spec_all :
    (List.range (Q_PAIR + 1)).all (fun u =>
      (List.range (u + 1)).all fun r =>
        PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] pascal21 u) r == u.choose r) = true := by
  decide +kernel

theorem nsTab9_spec_all :
    (List.range 9).all (fun s =>
      (List.range (Q_PAIR + 1)).all fun r =>
        PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] nsTab9 s) r ==
          PairDPKSplitData.nonSurjCnt s r) = true := by
  decide +kernel

theorem pUFailTbl_len : pUFailTbl.length = 59 := by decide +kernel
theorem pUFailBlks_len : pUFailBlks.length = 59 := by decide +kernel

theorem ksNeedSwap_false_spec :
    ∀ (v1 v2 : Fin 7) (a1z a2z : Bool), v1.val + v2.val ≤ 6 →
      ksNeedSwap v1.val v2.val a1z a2z = false →
      v1.val ≤ v2.val ∧
      (v1.val = v2.val → (a1z = false ∧ a2z = false) ∨ (a1z = false ∧ a2z = true) ∨ (a1z = true ∧ a2z = true)) := by
  decide +kernel

theorem bit_or_shift_lt :
    ∀ (ds : Fin 4) (mu : Fin (1 <<< ds.val)) (m1h m2h : Fin (1 <<< (4 - ds.val))) (d : Fin 4),
      let M1 := mu.val ||| (m1h.val <<< ds.val)
      let M2 := m2h.val <<< ds.val
      M1 < 16 ∧ M2 < 16 ∧
      (d.val < ds.val →
        ((((M1 >>> d.val) &&& 1) == 1) || (((M2 >>> d.val) &&& 1) == 1)) = ((mu.val &&& (1 <<< d.val)) != 0)) ∧
      (ds.val ≤ d.val →
        (((M1 >>> d.val) &&& 1) == 1) = ((m1h.val &&& (1 <<< (d.val - ds.val))) != 0) ∧
        (((M2 >>> d.val) &&& 1) == 1) = ((m2h.val &&& (1 <<< (d.val - ds.val))) != 0)) := by
  decide +kernel

def cwLexLt (a b : Nat × Nat × Nat × Nat) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 &&
    (a.2.2.1 < b.2.2.1 || (a.2.2.1 == b.2.2.1 && a.2.2.2 < b.2.2.2)))))

def cwStrictSorted : List (Nat × Nat × Nat × Nat) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => cwLexLt a b && cwStrictSorted (b :: rest)

theorem cwLexLt_trans {a b c : Nat × Nat × Nat × Nat}
    (h1 : cwLexLt a b = true) (h2 : cwLexLt b c = true) : cwLexLt a c = true := by
  unfold cwLexLt at h1 h2 ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2 ⊢
  omega

theorem cwLexLt_ne {a b : Nat × Nat × Nat × Nat} (h : cwLexLt a b = true) : a ≠ b := by
  rintro rfl
  unfold cwLexLt at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  omega

theorem cwStrictSorted_lt_mem : ∀ (a : Nat × Nat × Nat × Nat) (xs : List (Nat × Nat × Nat × Nat)),
    cwStrictSorted (a :: xs) = true → ∀ b ∈ xs, cwLexLt a b = true
  | _, [], _, _, hb => nomatch hb
  | a, c :: rest, hs, b, hb => by
    simp only [cwStrictSorted, Bool.and_eq_true] at hs
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact hs.1
    · exact cwLexLt_trans hs.1 (cwStrictSorted_lt_mem c rest hs.2 b hmem)

theorem cwStrictSorted_nodup : ∀ (xs : List (Nat × Nat × Nat × Nat)), cwStrictSorted xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: rest, hs => by
    have hlt := cwStrictSorted_lt_mem a (b :: rest) hs
    simp only [cwStrictSorted, Bool.and_eq_true] at hs
    exact List.nodup_cons.mpr ⟨fun hmem => cwLexLt_ne (hlt a hmem) rfl, cwStrictSorted_nodup (b :: rest) hs.2⟩

theorem cws0Lit_props :
    (cws0Lit.map fun w => (w.1, w.2.1, w.2.2.1, w.2.2.2.1)).Nodup ∧
    (cws0Lit.map fun w => w.2.2.2.2).sum = 512 ∧
    cws0Lit.all (fun w => decide (w.1 < 7 ∧ w.2.1 < 9 ∧ w.2.2.1 < 10 ∧ w.2.2.2.1 < 10 ∧
      w.1 + w.2.1 + w.2.2.1 + w.2.2.2.1 = 11 ∧
      w.2.2.2.2 = getGrid4 wGrid0WLit w.1 w.2.1 w.2.2.1 w.2.2.2.1)) = true := by
  refine ⟨cwStrictSorted_nodup _ (by decide +kernel), by decide +kernel, by decide +kernel⟩

theorem cwsMLit_props :
    (cwsMLit.map fun w => (w.1, w.2.1, w.2.2.1, w.2.2.2.1)).Nodup ∧
    (cwsMLit.map fun w => w.2.2.2.2).sum = 2048 ∧
    cwsMLit.all (fun w => decide (w.1 < 7 ∧ w.2.1 < 8 ∧ w.2.2.1 < 8 ∧ w.2.2.2.1 < 5 ∧
      w.1 + w.2.1 + w.2.2.1 + w.2.2.2.1 = 9 ∧
      w.2.2.2.2 = getGrid4 wGridMWLit w.1 w.2.1 w.2.2.1 w.2.2.2.1)) = true := by
  refine ⟨cwStrictSorted_nodup _ (by decide +kernel), by decide +kernel, by decide +kernel⟩

theorem wt0_grid_chk_ks :
    (enumCW0.map (fun e => if OccLocalWCut0.wt0.getD (enumCW0.idxOf e) 0 =
      getGrid4 wGrid0WLit (e.getD 0 0) (e.getD 1 0) (e.getD 2 0) (e.getD 3 0) then 0 else 1)).sum = 0 := by
  decide +kernel

theorem wtM_grid_chk_ks :
    (enumCWM.map (fun e => if OccLocalWCutM.wtM.getD (enumCWM.idxOf e) 0 =
      getGrid4 wGridMWLit (e.getD 0 0) (e.getD 1 0) (e.getD 2 0) (e.getD 3 0) then 0 else 1)).sum = 0 := by
  decide +kernel

theorem nePair_exists_unique_ds :
    ∀ lp : NePair16, ∃ ds : Fin 4, inSibBlock ds lp.val.1 lp.val.2 ∧
      ∀ ds' : Fin 4, inSibBlock ds' lp.val.1 lp.val.2 → ds' = ds := by decide +kernel

theorem inSibBlock_irrefl : ∀ (d : Fin 4) (l : Fin 16), ¬ inSibBlock d l l := by decide +kernel

theorem inSibBlock_ds_of_gt :
    ∀ (l1 l2 x : Fin 16) (ds d : Fin 4), inSibBlock ds l1 l2 → ds.val < d.val →
      inSibBlock d l1 x → inSibBlock ds l2 x := by decide +kernel

theorem bit_sub_2 :
    ∀ (mu s : Fin 4),
      ((s.val &&& mu.val) == s.val) = true ↔
        finsetOfMask (n := 2) s.val ⊆ finsetOfMask (n := 2) mu.val := by decide +kernel

theorem bit_sub_2_parity :
    ∀ (s : Fin 4),
      (((s.val &&& 1) + ((s.val >>> 1) &&& 1)) % 2 == 0) = true ↔
        (finsetOfMask (n := 2) s.val).card % 2 = 0 := by decide +kernel

theorem bit_sub_2_coords :
    ∀ (s : Fin 4),
      (s.val &&& 1) = (if (⟨0, by decide⟩ : Fin 2) ∈ finsetOfMask (n := 2) s.val then 1 else 0) ∧
      ((s.val >>> 1) &&& 1) = (if (⟨1, by decide⟩ : Fin 2) ∈ finsetOfMask (n := 2) s.val then 1 else 0) := by
  decide +kernel

theorem aIdxs_mem_cert :
    ∀ (v1 v2 : Fin 7) (a1z a2z : Bool), v1.val + v2.val ≤ 6 →
      ksNeedSwap v1.val v2.val a1z a2z = false →
      ∃ aIdx : Fin 4,
        (aIdx.val, a1z, a2z) ∈
          (if v1.val == v2.val then [(0, false, false), (1, false, true), (3, true, true)]
           else [(0, false, false), (1, false, true), (2, true, false), (3, true, true)]) ∧
        (aIdx.val, a1z, a2z) ∈ [(0, false, false), (1, false, true), (2, true, false), (3, true, true)] := by
  decide +kernel

/-! ### 2. `List` Indexing & `pfGrid` Cardinality Lemmas -/

theorem splitListGet_eq {α : Type} (d : α) (xs : List α) (i : Nat) :
    PairDPKSplitData.listGet d xs i = PairDPLocalGrids.listGet d xs i := by
  induction xs generalizing i with
  | nil => rfl
  | cons a as ih => cases i with | zero => rfl | succ i' => exact ih i'

theorem splitListGetN_eq (xs : List Nat) (i : Nat) :
    PairDPKSplitData.listGetN xs i = PairDPLocalGrids.listGetN xs i := by
  induction xs generalizing i with
  | nil => rfl
  | cons a as ih => cases i with | zero => rfl | succ i' => exact ih i'

theorem listGetN_eq_listGet (xs : List Nat) (i : Nat) :
    PairDPLocalGrids.listGetN xs i = PairDPLocalGrids.listGet 0 xs i := by
  induction xs generalizing i with
  | nil => rfl
  | cons a as ih => cases i with | zero => rfl | succ i' => exact ih i'

theorem listGet_mem {α : Type} (d : α) (xs : List α) {i : Nat} (hi : i < xs.length) :
    PairDPLocalGrids.listGet d xs i ∈ xs := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => exact List.mem_cons_self ..
    | succ i' => exact List.mem_cons_of_mem a (ih (Nat.lt_of_succ_lt_succ hi))

theorem listGet_map {α β : Type} (d1 : α) (d2 : β) (f : α → β) (xs : List α) {i : Nat}
    (hi : i < xs.length) :
    PairDPLocalGrids.listGet d2 (xs.map f) i = f (PairDPLocalGrids.listGet d1 xs i) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih (Nat.lt_of_succ_lt_succ hi)

theorem listGetN_map {α : Type} (d : α) (f : α → Nat) (xs : List α) {i : Nat} (hi : i < xs.length) :
    PairDPLocalGrids.listGetN (xs.map f) i = f (PairDPLocalGrids.listGet d xs i) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih (Nat.lt_of_succ_lt_succ hi)

theorem listGet_range (n i : Nat) (hi : i < n) :
    PairDPLocalGrids.listGet 0 (List.range n) i = i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ]
    have happ : ∀ (xs ys : List Nat) (k : Nat), k < xs.length →
        PairDPLocalGrids.listGet 0 (xs ++ ys) k = PairDPLocalGrids.listGet 0 xs k := by
      intro xs ys; induction xs with
      | nil => intro k hk; simp at hk
      | cons a as iha => intro k hk; cases k with | zero => rfl | succ k' => exact iha k' (Nat.lt_of_succ_lt_succ hk)
    have happR : ∀ (xs ys : List Nat) (k : Nat), xs.length ≤ k →
        PairDPLocalGrids.listGet 0 (xs ++ ys) k = PairDPLocalGrids.listGet 0 ys (k - xs.length) := by
      intro xs ys; induction xs with
      | nil => intro k _; simp
      | cons a as iha =>
        intro k hk; cases k with
        | zero => simp at hk
        | succ k' => simpa [List.cons_append, PairDPLocalGrids.listGet, List.length_cons, Nat.succ_sub_succ] using iha k' (Nat.le_of_succ_le_succ hk)
    by_cases hlt : i < n
    · rw [happ _ _ i (by simp [hlt]), ih i hlt]
    · have heq : i = n := by omega
      subst heq
      rw [happR _ _ i (by simp), List.length_range, Nat.sub_self]; rfl

theorem listGet_map_range {α : Type} (d : α) (n : Nat) (f : Nat → α) {i : Nat} (hi : i < n) :
    PairDPLocalGrids.listGet d ((List.range n).map f) i = f i := by
  rw [listGet_map 0 d f (List.range n) (by simp [hi]), listGet_range n i hi]

theorem listGetN_map_range (n : Nat) (f : Nat → Nat) {i : Nat} (hi : i < n) :
    PairDPLocalGrids.listGetN ((List.range n).map f) i = f i := by
  rw [listGetN_map 0 f (List.range n) (by simp [hi]), listGet_range n i hi]

theorem listGet_replicate {α : Type} (d x : α) (n : Nat) {i : Nat} (hi : i < n) :
    PairDPLocalGrids.listGet d (List.replicate n x) i = x := by
  induction n generalizing i with
  | zero => omega
  | succ n ih => cases i with | zero => rfl | succ i' => exact ih (Nat.lt_of_succ_lt_succ hi)

theorem listGetN_replicate (x n : Nat) {i : Nat} (hi : i < n) :
    PairDPLocalGrids.listGetN (List.replicate n x) i = x := by
  induction n generalizing i with
  | zero => omega
  | succ n ih => cases i with | zero => rfl | succ i' => exact ih (Nat.lt_of_succ_lt_succ hi)

theorem listGet_append_left {α : Type} (d : α) (xs ys : List α) {i : Nat} (hi : i < xs.length) :
    PairDPLocalGrids.listGet d (xs ++ ys) i = PairDPLocalGrids.listGet d xs i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih => cases i with | zero => rfl | succ i' => exact ih (Nat.lt_of_succ_lt_succ hi)

theorem listGet_append_right {α : Type} (d : α) (xs ys : List α) {i : Nat} (hi : xs.length ≤ i) :
    PairDPLocalGrids.listGet d (xs ++ ys) i = PairDPLocalGrids.listGet d ys (i - xs.length) := by
  induction xs generalizing i with
  | nil => simp
  | cons a as ih =>
    cases i with
    | zero => simp at hi
    | succ i' =>
      simpa [List.cons_append, PairDPLocalGrids.listGet, List.length_cons, Nat.succ_sub_succ] using
        ih (Nat.le_of_succ_le_succ hi)

theorem listGet_flatMap_const {α β : Type} (d : β) (m : Nat) (xs : List α) (f : α → List β)
    (hlen : ∀ x ∈ xs, (f x).length = m) {i j : Nat} (hi : i < xs.length) (hj : j < m) :
    PairDPLocalGrids.listGet d (xs.flatMap f) (i * m + j) =
      PairDPLocalGrids.listGet d (f (PairDPLocalGrids.listGet (xs[0]'(by omega)) xs i)) j := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    have ha : (f a).length = m := hlen a (List.mem_cons_self ..)
    cases i with
    | zero =>
      simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, PairDPLocalGrids.listGet]
      rw [listGet_append_left d (f a) (as.flatMap f) (by omega)]
    | succ i' =>
      simp only [List.flatMap_cons, PairDPLocalGrids.listGet]
      have hge : (f a).length ≤ (i' + 1) * m + j := by rw [ha, Nat.succ_mul]; omega
      rw [listGet_append_right d (f a) (as.flatMap f) hge, ha,
          show (i' + 1) * m + j - m = i' * m + j by rw [Nat.succ_mul]; omega]
      have hi' : i' < as.length := Nat.lt_of_succ_lt_succ hi
      have hih := ih (fun x hx => hlen x (List.mem_cons_of_mem a hx)) hi'
      have hdef : ∀ (d1 d2 : α) (l : List α) (k : Nat), k < l.length →
          PairDPLocalGrids.listGet d1 l k = PairDPLocalGrids.listGet d2 l k := by
        intro d1 d2 l; induction l with
        | nil => intro k hk; simp at hk
        | cons _ _ ihd => intro k hk; cases k with | zero => rfl | succ k' => exact ihd k' (Nat.lt_of_succ_lt_succ hk)
      rw [hih, hdef _ a as i' hi']; rfl

theorem listGet_flatMap_range {α : Type} (d : α) (n m : Nat) (f : Nat → List α)
    (hlen : ∀ i < n, (f i).length = m) {i j : Nat} (hi : i < n) (hj : j < m) :
    PairDPLocalGrids.listGet d ((List.range n).flatMap f) (i * m + j) =
      PairDPLocalGrids.listGet d (f i) j := by
  have hlen' : ∀ x ∈ List.range n, (f x).length = m := fun x hx => hlen x (List.mem_range.mp hx)
  rw [listGet_flatMap_const d m (List.range n) f hlen' (by simp [hi]) hj]
  have hdef : ∀ (d1 d2 : Nat) (l : List Nat) (k : Nat), k < l.length →
      PairDPLocalGrids.listGet d1 l k = PairDPLocalGrids.listGet d2 l k := by
    intro d1 d2 l; induction l with
    | nil => intro k hk; simp at hk
    | cons _ _ ihd => intro k hk; cases k with | zero => rfl | succ k' => exact ihd k' (Nat.lt_of_succ_lt_succ hk)
  rw [hdef _ 0 (List.range n) i (by simp [hi]), listGet_range n i hi]

theorem listGetN_flatMap_range (n m : Nat) (f : Nat → List Nat)
    (hlen : ∀ i < n, (f i).length = m) {i j : Nat} (hi : i < n) (hj : j < m) :
    PairDPLocalGrids.listGetN ((List.range n).flatMap f) (i * m + j) =
      PairDPLocalGrids.listGetN (f i) j := by
  rw [listGetN_eq_listGet, listGetN_eq_listGet]
  exact listGet_flatMap_range 0 n m f hlen hi hj

theorem listGet_drop_head {α : Type} (d : α) (xs : List α) {k : Nat} (hk : k < xs.length) :
    (match xs.drop k with | x :: _ => x | [] => d) = PairDPLocalGrids.listGet d xs k := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons a as ih =>
    cases k with
    | zero => rfl
    | succ k' => simp [List.drop_succ_cons, PairDPLocalGrids.listGet]; exact ih (Nat.lt_of_succ_lt_succ hk)

theorem drop_tail_eq_drop_succ {α : Type} (xs : List α) (k : Nat) :
    (xs.drop k).tail = xs.drop (k + 1) := by
  induction xs generalizing k with
  | nil => simp
  | cons a as ih =>
    cases k with
    | zero => simp
    | succ k' => simpa [List.drop_succ_cons] using ih k'

theorem drop_eq_cons_get {α : Type} (d : α) (xs : List α) {k : Nat} (hk : k < xs.length) :
    xs.drop k = PairDPLocalGrids.listGet d xs k :: xs.drop (k + 1) := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons a as ih =>
    cases k with
    | zero => rfl
    | succ k' => simp [List.drop_succ_cons, PairDPLocalGrids.listGet]; exact ih (Nat.lt_of_succ_lt_succ hk)

/-! #### 2a. `pref4N` Prefix-Sum Characterization & `card_boundedCW_eq_pfGrid4` -/

theorem pref1Go_length {α : Type} (add : α → α → α) (acc : α) (xs : List α) :
    (pref1Go add acc xs).length = xs.length := by
  induction xs generalizing acc with
  | nil => rfl
  | cons a as ih => simp [pref1Go, ih]

theorem pref1_length {α : Type} (zero : α) (add : α → α → α) (xs : List α) :
    (pref1 zero add xs).length = xs.length + 1 := by
  simp [pref1, pref1Go_length]

theorem pref1Go_all {α : Type} (P : α → Prop) (add : α → α → α)
    (hadd : ∀ a b, P a → P b → P (add a b)) :
    ∀ (acc : α) (xs : List α), P acc → (∀ x ∈ xs, P x) → ∀ y ∈ pref1Go add acc xs, P y := by
  intro acc xs; induction xs generalizing acc with
  | nil => intro _ _ y hy; cases hy
  | cons a as ih =>
    intro hacc hxs y hy
    have ha : P a := hxs a (List.mem_cons_self ..)
    have hs : P (add acc a) := hadd acc a hacc ha
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact hs
    · exact ih (add acc a) hs (fun x hx => hxs x (List.mem_cons_of_mem a hx)) y hmem

theorem pref1_all {α : Type} (P : α → Prop) (zero : α) (add : α → α → α)
    (hz : P zero) (hadd : ∀ a b, P a → P b → P (add a b))
    (xs : List α) (hxs : ∀ x ∈ xs, P x) : ∀ y ∈ pref1 zero add xs, P y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hmem
  · exact hz
  · exact pref1Go_all P add hadd zero xs hz hxs y hmem

theorem pref1Go_proj {α : Type} (P : α → Prop) (zero : α) (add : α → α → α) (proj : α → Nat)
    (hadd : ∀ a b, P a → P b → P (add a b) ∧ proj (add a b) = proj a + proj b) :
    ∀ (acc : α) (xs : List α), P acc → (∀ x ∈ xs, P x) →
      ∀ r < xs.length, proj (PairDPLocalGrids.listGet zero (pref1Go add acc xs) r) =
        proj acc + ∑ i ∈ Finset.range (r + 1), proj (PairDPLocalGrids.listGet zero xs i) := by
  intro acc xs; induction xs generalizing acc with
  | nil => intro _ _ r hr; simp at hr
  | cons a as ih =>
    intro hacc hxs r hr
    have ha : P a := hxs a (List.mem_cons_self ..)
    have ⟨hPa, hproj⟩ := hadd acc a hacc ha
    cases r with
    | zero =>
      simp only [pref1Go, PairDPLocalGrids.listGet]
      rw [Finset.range_one, Finset.sum_singleton]
      exact hproj
    | succ r' =>
      simp only [pref1Go, PairDPLocalGrids.listGet]
      rw [ih (add acc a) hPa (fun x hx => hxs x (List.mem_cons_of_mem a hx)) r' (Nat.lt_of_succ_lt_succ hr)]
      rw [hproj, Finset.sum_range_succ' (f := fun i => proj (PairDPLocalGrids.listGet zero (a :: as) i))]
      simp only [PairDPLocalGrids.listGet]; omega

theorem pref1_proj {α : Type} (P : α → Prop) (zero : α) (add : α → α → α) (proj : α → Nat)
    (hzP : P zero) (hz0 : proj zero = 0)
    (hadd : ∀ a b, P a → P b → P (add a b) ∧ proj (add a b) = proj a + proj b)
    (xs : List α) (hxs : ∀ x ∈ xs, P x) :
    ∀ r ≤ xs.length, proj (PairDPLocalGrids.listGet zero (pref1 zero add xs) r) =
      ∑ i ∈ Finset.range r, proj (PairDPLocalGrids.listGet zero xs i) := by
  intro r hr
  cases r with
  | zero => simp [pref1, PairDPLocalGrids.listGet, hz0]
  | succ r' =>
    simp only [pref1, PairDPLocalGrids.listGet]
    rw [pref1Go_proj P zero add proj hadd zero xs hzP hxs r' (by omega), hz0, Nat.zero_add]

theorem zipWith2_length {α : Type} (f : α → α → α) (a b : List α) :
    (zipWith2 f a b).length = min a.length b.length := by
  induction a generalizing b with
  | nil => simp [zipWith2]
  | cons x xs ih => cases b with | nil => simp [zipWith2] | cons y ys => simp [zipWith2, ih]

theorem listGet_zipWith2 {α : Type} (d : α) (f : α → α → α) (a b : List α) {i : Nat}
    (ha : i < a.length) (hb : i < b.length) :
    PairDPLocalGrids.listGet d (zipWith2 f a b) i =
      f (PairDPLocalGrids.listGet d a i) (PairDPLocalGrids.listGet d b i) := by
  induction a generalizing b i with
  | nil => simp at ha
  | cons x xs ih =>
    cases b with
    | nil => simp at hb
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ i' => exact ih ys (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)

theorem reg1_iff (d0 : Nat) (g : List Nat) : PairDPLocalCert.reg1 d0 g = true ↔ g.length = d0 := by
  simp [PairDPLocalCert.reg1]

theorem reg2_iff (d0 d1 : Nat) (g : List (List Nat)) :
    PairDPLocalCert.reg2 d0 d1 g = true ↔ g.length = d0 ∧ ∀ x ∈ g, PairDPLocalCert.reg1 d1 x = true := by
  simp [PairDPLocalCert.reg2, List.all_eq_true]

theorem reg3_iff (d0 d1 d2 : Nat) (g : List (List (List Nat))) :
    PairDPLocalCert.reg3 d0 d1 d2 g = true ↔ g.length = d0 ∧ ∀ x ∈ g, PairDPLocalCert.reg2 d1 d2 x = true := by
  simp [PairDPLocalCert.reg3, List.all_eq_true]

theorem reg4_iff (d0 d1 d2 d3 : Nat) (g : List (List (List (List Nat)))) :
    PairDPLocalCert.reg4 d0 d1 d2 d3 g = true ↔ g.length = d0 ∧ ∀ x ∈ g, PairDPLocalCert.reg3 d1 d2 d3 x = true := by
  simp [PairDPLocalCert.reg4, List.all_eq_true]

theorem reg1_add1N {d : Nat} {a b : List Nat}
    (ha : PairDPLocalCert.reg1 d a = true) (hb : PairDPLocalCert.reg1 d b = true) :
    PairDPLocalCert.reg1 d (add1N a b) = true := by
  rw [reg1_iff] at ha hb ⊢; unfold add1N; rw [zipWith2_length, ha, hb, min_self]

theorem reg2_add2N {d0 d1 : Nat} {a b : List (List Nat)}
    (ha : PairDPLocalCert.reg2 d0 d1 a = true) (hb : PairDPLocalCert.reg2 d0 d1 b = true) :
    PairDPLocalCert.reg2 d0 d1 (add2N a b) = true := by
  rw [reg2_iff] at ha hb ⊢
  refine ⟨by unfold add2N; rw [zipWith2_length, ha.1, hb.1, min_self], fun x hx => ?_⟩
  have hmem : ∀ (l1 l2 : List (List Nat)), (∀ u ∈ l1, PairDPLocalCert.reg1 d1 u = true) →
      (∀ v ∈ l2, PairDPLocalCert.reg1 d1 v = true) → ∀ z ∈ add2N l1 l2, PairDPLocalCert.reg1 d1 z = true := by
    intro l1; induction l1 with
    | nil => intro l2 _ _ z hz; cases hz
    | cons u us ih =>
      intro l2 h1 h2 z hz; cases l2 with
      | nil => cases hz
      | cons v vs =>
        rcases List.mem_cons.mp hz with rfl | ht
        · exact reg1_add1N (h1 u (List.mem_cons_self ..)) (h2 v (List.mem_cons_self ..))
        · exact ih vs (fun x hx => h1 x (List.mem_cons_of_mem u hx)) (fun x hx => h2 x (List.mem_cons_of_mem v hx)) z ht
  exact hmem a b ha.2 hb.2 x hx

theorem reg3_add3N {d0 d1 d2 : Nat} {a b : List (List (List Nat))}
    (ha : PairDPLocalCert.reg3 d0 d1 d2 a = true) (hb : PairDPLocalCert.reg3 d0 d1 d2 b = true) :
    PairDPLocalCert.reg3 d0 d1 d2 (add3N a b) = true := by
  rw [reg3_iff] at ha hb ⊢
  refine ⟨by unfold add3N; rw [zipWith2_length, ha.1, hb.1, min_self], fun x hx => ?_⟩
  have hmem : ∀ (l1 l2 : List (List (List Nat))),
      (∀ u ∈ l1, PairDPLocalCert.reg2 d1 d2 u = true) → (∀ v ∈ l2, PairDPLocalCert.reg2 d1 d2 v = true) →
      ∀ z ∈ add3N l1 l2, PairDPLocalCert.reg2 d1 d2 z = true := by
    intro l1; induction l1 with
    | nil => intro l2 _ _ z hz; cases hz
    | cons u us ih =>
      intro l2 h1 h2 z hz; cases l2 with
      | nil => cases hz
      | cons v vs =>
        rcases List.mem_cons.mp hz with rfl | ht
        · exact reg2_add2N (h1 u (List.mem_cons_self ..)) (h2 v (List.mem_cons_self ..))
        · exact ih vs (fun x hx => h1 x (List.mem_cons_of_mem u hx)) (fun x hx => h2 x (List.mem_cons_of_mem v hx)) z ht
  exact hmem a b ha.2 hb.2 x hx

theorem reg1_replicate (d : Nat) : PairDPLocalCert.reg1 d (List.replicate d 0) = true := by
  rw [reg1_iff, List.length_replicate]

theorem reg2_replicate (d0 d1 : Nat) :
    PairDPLocalCert.reg2 d0 d1 (List.replicate d0 (List.replicate d1 0)) = true := by
  rw [reg2_iff]; refine ⟨List.length_replicate, fun x hx => ?_⟩
  rw [List.mem_replicate] at hx; rw [hx.2]; exact reg1_replicate d1

theorem reg3_replicate (d0 d1 d2 : Nat) :
    PairDPLocalCert.reg3 d0 d1 d2 (List.replicate d0 (List.replicate d1 (List.replicate d2 0))) = true := by
  rw [reg3_iff]; refine ⟨List.length_replicate, fun x hx => ?_⟩
  rw [List.mem_replicate] at hx; rw [hx.2]; exact reg2_replicate d1 d2

theorem reg1_pref1N {d0 : Nat} {xs : List Nat} (h : PairDPLocalCert.reg1 d0 xs = true) :
    PairDPLocalCert.reg1 (d0 + 1) (pref1N xs) = true := by
  rw [reg1_iff] at h ⊢; unfold pref1N; rw [pref1_length, h]

theorem reg2_pref2N {d0 d1 : Nat} {g : List (List Nat)} (h : PairDPLocalCert.reg2 d0 d1 g = true) :
    PairDPLocalCert.reg2 (d0 + 1) (d1 + 1) (pref2N d1 g) = true := by
  rw [reg2_iff] at h ⊢; unfold pref2N
  refine ⟨by rw [pref1_length, List.length_map, h.1], pref1_all (fun x => PairDPLocalCert.reg1 (d1 + 1) x = true) _ add1N
    (reg1_replicate (d1 + 1)) (fun _ _ ha hb => reg1_add1N ha hb) _ (fun y hy => ?_)⟩
  rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact reg1_pref1N (h.2 x hx)

theorem reg3_pref3N {d0 d1 d2 : Nat} {g : List (List (List Nat))} (h : PairDPLocalCert.reg3 d0 d1 d2 g = true) :
    PairDPLocalCert.reg3 (d0 + 1) (d1 + 1) (d2 + 1) (pref3N d1 d2 g) = true := by
  rw [reg3_iff] at h ⊢; unfold pref3N
  refine ⟨by rw [pref1_length, List.length_map, h.1], pref1_all (fun x => PairDPLocalCert.reg2 (d1 + 1) (d2 + 1) x = true) _ add2N
    (reg2_replicate (d1 + 1) (d2 + 1)) (fun _ _ ha hb => reg2_add2N ha hb) _ (fun y hy => ?_)⟩
  rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact reg2_pref2N (h.2 x hx)

theorem listGetN_pref1N {xs : List Nat} {r : Nat} (hr : r ≤ xs.length) :
    PairDPLocalGrids.listGetN (pref1N xs) r = ∑ i ∈ Finset.range r, PairDPLocalGrids.listGetN xs i := by
  have h := pref1_proj (fun _ => True) 0 (· + ·) id trivial rfl (fun _ _ _ _ => ⟨trivial, rfl⟩)
    xs (fun _ _ => trivial) r hr
  simpa [pref1N, listGetN_eq_listGet] using h

theorem listGet2_pref2N {d0 d1 : Nat} {g : List (List Nat)} (hg : PairDPLocalCert.reg2 d0 d1 g = true)
    {r0 r1 : Nat} (hr0 : r0 ≤ d0) (hr1 : r1 ≤ d1) :
    PairDPLocalGrids.listGetN (PairDPLocalGrids.listGet [] (pref2N d1 g) r0) r1 =
      ∑ i0 ∈ Finset.range r0, ∑ i1 ∈ Finset.range r1,
        PairDPLocalGrids.listGetN (PairDPLocalGrids.listGet [] g i0) i1 := by
  rw [reg2_iff] at hg
  have hzero : PairDPLocalGrids.listGetN (List.replicate (d1 + 1) 0) r1 = 0 := listGetN_replicate 0 (d1 + 1) (by omega)
  have hadd : ∀ a b : List Nat, PairDPLocalCert.reg1 (d1 + 1) a = true → PairDPLocalCert.reg1 (d1 + 1) b = true →
      PairDPLocalCert.reg1 (d1 + 1) (add1N a b) = true ∧
      PairDPLocalGrids.listGetN (add1N a b) r1 = PairDPLocalGrids.listGetN a r1 + PairDPLocalGrids.listGetN b r1 := by
    intro a b ha hb; refine ⟨reg1_add1N ha hb, ?_⟩
    rw [reg1_iff] at ha hb
    simpa only [add1N, listGetN_eq_listGet] using listGet_zipWith2 0 (· + ·) a b (by omega) (by omega)
  have hxs : ∀ y ∈ g.map pref1N, PairDPLocalCert.reg1 (d1 + 1) y = true := by
    intro y hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact reg1_pref1N (hg.2 x hx)
  have hp := pref1_proj (fun a => PairDPLocalCert.reg1 (d1 + 1) a = true) (List.replicate (d1 + 1) 0) add1N
    (fun a => PairDPLocalGrids.listGetN a r1) (reg1_replicate (d1 + 1)) hzero hadd (g.map pref1N) hxs r0
    (by rw [List.length_map, hg.1]; exact hr0)
  have hdef : PairDPLocalGrids.listGet [] (pref2N d1 g) r0 =
      PairDPLocalGrids.listGet (List.replicate (d1 + 1) 0) (pref2N d1 g) r0 := by
    have hlt : r0 < (pref2N d1 g).length := by unfold pref2N; rw [pref1_length, List.length_map, hg.1]; omega
    have hgen : ∀ {α : Type} (d1 d2 : α) (l : List α) (k : Nat), k < l.length →
        PairDPLocalGrids.listGet d1 l k = PairDPLocalGrids.listGet d2 l k := by
      intro α d1 d2 l; induction l with
      | nil => intro k hk; simp at hk
      | cons a as ih => intro k hk; cases k with | zero => rfl | succ k' => exact ih k' (Nat.lt_of_succ_lt_succ hk)
    exact hgen [] _ _ r0 hlt
  rw [hdef]; unfold pref2N at hp ⊢; rw [hp]
  refine Finset.sum_congr rfl fun i0 hi0 => ?_
  have hi0' : i0 < g.length := by rw [hg.1]; exact lt_of_lt_of_le (Finset.mem_range.mp hi0) hr0
  rw [listGet_map [] (List.replicate (d1 + 1) 0) pref1N g hi0']
  have hlen : (PairDPLocalGrids.listGet [] g i0).length = d1 := (reg1_iff d1 _).mp (hg.2 _ (listGet_mem [] g hi0'))
  exact listGetN_pref1N (by omega)

theorem getGrid3_pref3N {d0 d1 d2 : Nat} {g : List (List (List Nat))} (hg : PairDPLocalCert.reg3 d0 d1 d2 g = true)
    {r0 r1 r2 : Nat} (hr0 : r0 ≤ d0) (hr1 : r1 ≤ d1) (hr2 : r2 ≤ d2) :
    getGrid3 (pref3N d1 d2 g) r0 r1 r2 =
      ∑ i0 ∈ Finset.range r0, ∑ i1 ∈ Finset.range r1, ∑ i2 ∈ Finset.range r2, getGrid3 g i0 i1 i2 := by
  rw [reg3_iff] at hg
  let zero := List.replicate (d1 + 1) (List.replicate (d2 + 1) 0)
  have hzero : PairDPLocalGrids.listGetN (PairDPLocalGrids.listGet [] zero r1) r2 = 0 := by
    rw [listGet_replicate [] _ (d1 + 1) (by omega), listGetN_replicate 0 (d2 + 1) (by omega)]
  have hadd : ∀ a b : List (List Nat), PairDPLocalCert.reg2 (d1 + 1) (d2 + 1) a = true →
      PairDPLocalCert.reg2 (d1 + 1) (d2 + 1) b = true →
      PairDPLocalCert.reg2 (d1 + 1) (d2 + 1) (add2N a b) = true ∧
      PairDPLocalGrids.listGetN (PairDPLocalGrids.listGet [] (add2N a b) r1) r2 =
        PairDPLocalGrids.listGetN (PairDPLocalGrids.listGet [] a r1) r2 +
        PairDPLocalGrids.listGetN (PairDPLocalGrids.listGet [] b r1) r2 := by
    intro a b ha hb; refine ⟨reg2_add2N ha hb, ?_⟩
    rw [reg2_iff] at ha hb
    rw [show add2N a b = zipWith2 add1N a b from rfl, listGet_zipWith2 [] add1N a b (by omega) (by omega)]
    have ha1 := (reg1_iff _ _).mp (ha.2 _ (listGet_mem [] a (i := r1) (by omega)))
    have hb1 := (reg1_iff _ _).mp (hb.2 _ (listGet_mem [] b (i := r1) (by omega)))
    simpa only [add1N, listGetN_eq_listGet] using listGet_zipWith2 0 (· + ·) _ _ (by omega) (by omega)
  have hxs : ∀ y ∈ g.map (pref2N d2), PairDPLocalCert.reg2 (d1 + 1) (d2 + 1) y = true := by
    intro y hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact reg2_pref2N (hg.2 x hx)
  have hp := pref1_proj (fun a => PairDPLocalCert.reg2 (d1 + 1) (d2 + 1) a = true) zero add2N
    (fun a => PairDPLocalGrids.listGetN (PairDPLocalGrids.listGet [] a r1) r2) (reg2_replicate (d1 + 1) (d2 + 1))
    hzero hadd (g.map (pref2N d2)) hxs r0 (by rw [List.length_map, hg.1]; exact hr0)
  have hdef : PairDPLocalGrids.listGet [] (pref3N d1 d2 g) r0 = PairDPLocalGrids.listGet zero (pref3N d1 d2 g) r0 := by
    have hlt : r0 < (pref3N d1 d2 g).length := by unfold pref3N; rw [pref1_length, List.length_map, hg.1]; omega
    have hgen : ∀ {α : Type} (d1 d2 : α) (l : List α) (k : Nat), k < l.length →
        PairDPLocalGrids.listGet d1 l k = PairDPLocalGrids.listGet d2 l k := by
      intro α d1 d2 l; induction l with
      | nil => intro k hk; simp at hk
      | cons a as ih => intro k hk; cases k with | zero => rfl | succ k' => exact ih k' (Nat.lt_of_succ_lt_succ hk)
    exact hgen [] zero _ r0 hlt
  unfold getGrid3; rw [hdef]; unfold pref3N at hp ⊢; rw [hp]
  refine Finset.sum_congr rfl fun i0 hi0 => ?_
  have hi0' : i0 < g.length := by rw [hg.1]; exact lt_of_lt_of_le (Finset.mem_range.mp hi0) hr0
  rw [listGet_map [] zero (pref2N d2) g hi0']
  exact listGet2_pref2N (hg.2 _ (listGet_mem [] g hi0')) hr1 hr2

theorem getGrid4_pref4N {d0 d1 d2 d3 : Nat} {g : List (List (List (List Nat)))}
    (hg : PairDPLocalCert.reg4 d0 d1 d2 d3 g = true)
    {r0 r1 r2 r3 : Nat} (hr0 : r0 ≤ d0) (hr1 : r1 ≤ d1) (hr2 : r2 ≤ d2) (hr3 : r3 ≤ d3) :
    getGrid4 (pref4N d1 d2 d3 g) r0 r1 r2 r3 =
      ∑ i0 ∈ Finset.range r0, ∑ i1 ∈ Finset.range r1, ∑ i2 ∈ Finset.range r2, ∑ i3 ∈ Finset.range r3,
        getGrid4 g i0 i1 i2 i3 := by
  rw [reg4_iff] at hg
  let zero := List.replicate (d1 + 1) (List.replicate (d2 + 1) (List.replicate (d3 + 1) 0))
  have hzero : getGrid3 zero r1 r2 r3 = 0 := by
    unfold getGrid3
    rw [listGet_replicate [] _ (d1 + 1) (by omega), listGet_replicate [] _ (d2 + 1) (by omega),
        listGetN_replicate 0 (d3 + 1) (by omega)]
  have hadd : ∀ a b : List (List (List Nat)),
      PairDPLocalCert.reg3 (d1 + 1) (d2 + 1) (d3 + 1) a = true →
      PairDPLocalCert.reg3 (d1 + 1) (d2 + 1) (d3 + 1) b = true →
      PairDPLocalCert.reg3 (d1 + 1) (d2 + 1) (d3 + 1) (add3N a b) = true ∧
      getGrid3 (add3N a b) r1 r2 r3 = getGrid3 a r1 r2 r3 + getGrid3 b r1 r2 r3 := by
    intro a b ha hb; refine ⟨reg3_add3N ha hb, ?_⟩
    rw [reg3_iff] at ha hb; unfold getGrid3
    rw [show add3N a b = zipWith2 add2N a b from rfl, listGet_zipWith2 [] add2N a b (by omega) (by omega)]
    have ha2 := (reg2_iff _ _ _).mp (ha.2 _ (listGet_mem [] a (i := r1) (by omega)))
    have hb2 := (reg2_iff _ _ _).mp (hb.2 _ (listGet_mem [] b (i := r1) (by omega)))
    rw [show add2N _ _ = zipWith2 add1N _ _ from rfl, listGet_zipWith2 [] add1N _ _ (by omega) (by omega)]
    have ha1 := (reg1_iff _ _).mp (ha2.2 _ (listGet_mem [] _ (i := r2) (by omega)))
    have hb1 := (reg1_iff _ _).mp (hb2.2 _ (listGet_mem [] _ (i := r2) (by omega)))
    simpa only [add1N, listGetN_eq_listGet] using listGet_zipWith2 0 (· + ·) _ _ (by omega) (by omega)
  have hxs : ∀ y ∈ g.map (pref3N d2 d3), PairDPLocalCert.reg3 (d1 + 1) (d2 + 1) (d3 + 1) y = true := by
    intro y hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact reg3_pref3N (hg.2 x hx)
  have hp := pref1_proj (fun a => PairDPLocalCert.reg3 (d1 + 1) (d2 + 1) (d3 + 1) a = true) zero add3N
    (fun a => getGrid3 a r1 r2 r3) (reg3_replicate (d1 + 1) (d2 + 1) (d3 + 1)) hzero hadd
    (g.map (pref3N d2 d3)) hxs r0 (by rw [List.length_map, hg.1]; exact hr0)
  have hdef : PairDPLocalGrids.listGet [] (pref4N d1 d2 d3 g) r0 =
      PairDPLocalGrids.listGet zero (pref4N d1 d2 d3 g) r0 := by
    have hlt : r0 < (pref4N d1 d2 d3 g).length := by unfold pref4N; rw [pref1_length, List.length_map, hg.1]; omega
    have hgen : ∀ {α : Type} (d1 d2 : α) (l : List α) (k : Nat), k < l.length →
        PairDPLocalGrids.listGet d1 l k = PairDPLocalGrids.listGet d2 l k := by
      intro α d1 d2 l; induction l with
      | nil => intro k hk; simp at hk
      | cons a as ih => intro k hk; cases k with | zero => rfl | succ k' => exact ih k' (Nat.lt_of_succ_lt_succ hk)
    exact hgen [] zero _ r0 hlt
  unfold getGrid4; rw [hdef]; unfold pref4N at hp ⊢; rw [hp]
  refine Finset.sum_congr rfl fun i0 hi0 => ?_
  have hi0' : i0 < g.length := by rw [hg.1]; exact lt_of_lt_of_le (Finset.mem_range.mp hi0) hr0
  rw [listGet_map [] zero (pref3N d2 d3) g hi0']
  exact getGrid3_pref3N (hg.2 _ (listGet_mem [] g hi0')) hr1 hr2 hr3

theorem reg4_wGrid4 (c0 c1 c2 c3 E : Nat) (Wd : Nat → Nat → Nat → Nat → Nat) :
    PairDPLocalCert.reg4 (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) (wGrid4 c0 c1 c2 c3 E Wd) = true := by
  unfold wGrid4
  rw [reg4_iff]; refine ⟨by simp, fun x hx => ?_⟩
  rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
  rw [reg3_iff]; refine ⟨by simp, fun y hy => ?_⟩
  rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
  rw [reg2_iff]; refine ⟨by simp, fun z hz => ?_⟩
  rcases List.mem_map.mp hz with ⟨c, _, rfl⟩
  rw [reg1_iff]; simp

theorem reg4_pref4N {d0 d1 d2 d3 : Nat} {g : List (List (List (List Nat)))}
    (hg : PairDPLocalCert.reg4 d0 d1 d2 d3 g = true) :
    PairDPLocalCert.reg4 (d0 + 1) (d1 + 1) (d2 + 1) (d3 + 1) (pref4N d1 d2 d3 g) = true := by
  rw [reg4_iff] at hg ⊢
  unfold pref4N
  refine ⟨by rw [pref1_length, List.length_map, hg.1], ?_⟩
  exact pref1_all _ _ add3N (reg3_replicate (d1 + 1) (d2 + 1) (d3 + 1)) (fun _ _ ha hb => reg3_add3N ha hb)
    (g.map (pref3N d2 d3)) (fun y hy => by rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact reg3_pref3N (hg.2 x hx))

theorem reg4_pfGrid0 : PairDPLocalCert.reg4 8 10 11 11 pfGrid0Lit = true := by
  rw [← pfGrid0_ok]; exact reg4_pref4N (reg4_wGrid4 6 8 9 9 11 (getGrid4 wGrid0WLit))

theorem reg4_pfGridM : PairDPLocalCert.reg4 8 9 9 6 pfGridMLit = true := by
  rw [← pfGridM_ok]; exact reg4_pref4N (reg4_wGrid4 6 7 7 4 9 (getGrid4 wGridMWLit))

theorem getGrid4_wGrid4 {c0 c1 c2 c3 E i0 i1 i2 i3 : Nat} (Wd : Nat → Nat → Nat → Nat → Nat)
    (h0 : i0 ≤ c0) (h1 : i1 ≤ c1) (h2 : i2 ≤ c2) (h3 : i3 ≤ c3) :
    getGrid4 (wGrid4 c0 c1 c2 c3 E Wd) i0 i1 i2 i3 = if i0 + i1 + i2 + i3 = E then Wd i0 i1 i2 i3 else 0 := by
  unfold getGrid4 getGrid3 wGrid4
  rw [listGet_map_range [] (c0 + 1) _ (by omega),
      listGet_map_range [] (c1 + 1) _ (by omega),
      listGet_map_range [] (c2 + 1) _ (by omega),
      listGetN_map_range (c3 + 1) _ (by omega)]

/-! ### 3. Classical Core: Weighted Rank Slices, Disjoint Non-Surjection & Möbius on `max` -/

section ClassicalKSplitCert
attribute [local instance] Classical.decEq Classical.propDecidable

theorem wt0_eq_grid_ks (w : ValidCW shape0) :
    OccLocalWCut0.wt0.getD (enumCW0.idxOf (digOf hm0 w)) 0 =
      getGrid4 wGrid0WLit (w.val ⟨0, by decide⟩).val (w.val ⟨1, by decide⟩).val
        (w.val ⟨2, by decide⟩).val (w.val ⟨3, by decide⟩).val := by
  have h := row0_enum (fun e => if OccLocalWCut0.wt0.getD (enumCW0.idxOf e) 0 =
      getGrid4 wGrid0WLit (e.getD 0 0) (e.getD 1 0) (e.getD 2 0) (e.getD 3 0) then 0 else 1)
  rw [wt0_grid_chk_ks] at h
  have hw := (Finset.sum_eq_zero_iff.mp h) w (Finset.mem_univ w)
  split_ifs at hw with hc
  exact hc

theorem wtM_eq_grid_ks (w : ValidCW shapeM) :
    OccLocalWCutM.wtM.getD (enumCWM.idxOf (digOf hmM w)) 0 =
      getGrid4 wGridMWLit (w.val ⟨0, by decide⟩).val (w.val ⟨1, by decide⟩).val
        (w.val ⟨2, by decide⟩).val (w.val ⟨3, by decide⟩).val := by
  have h := rowM_enum (fun e => if OccLocalWCutM.wtM.getD (enumCWM.idxOf e) 0 =
      getGrid4 wGridMWLit (e.getD 0 0) (e.getD 1 0) (e.getD 2 0) (e.getD 3 0) then 0 else 1)
  rw [wtM_grid_chk_ks] at h
  have hw := (Finset.sum_eq_zero_iff.mp h) w (Finset.mem_univ w)
  split_ifs at hw with hc
  exact hc

theorem wsum_boundedCW_eq_pfGrid4W_ks {sh : BgsShape} (hm : sh.m = 4)
    (c0 c1 c2 c3 : Nat) (Wd : Nat → Nat → Nat → Nat → Nat) (W : ValidCW sh → Nat)
    (hW : ∀ w : ValidCW sh, W w = Wd (w.val ⟨0, by omega⟩).val (w.val ⟨1, by omega⟩).val
      (w.val ⟨2, by omega⟩).val (w.val ⟨3, by omega⟩).val)
    (pf : Pf4)
    (hc0 : sh.caps ⟨0, by omega⟩ = c0) (hc1 : sh.caps ⟨1, by omega⟩ = c1)
    (hc2 : sh.caps ⟨2, by omega⟩ = c2) (hc3 : sh.caps ⟨3, by omega⟩ = c3)
    (hpf : pref4N (c1 + 1) (c2 + 1) (c3 + 1) (wGrid4 c0 c1 c2 c3 sh.E Wd) = pf)
    {r0 r1 r2 r3 : Nat} (hr0 : r0 ≤ c0 + 1) (hr1 : r1 ≤ c1 + 1) (hr2 : r2 ≤ c2 + 1) (hr3 : r3 ≤ c3 + 1) :
    (∑ a ∈ boundedCW sh (fun i =>
      match i.val with | 0 => r0 | 1 => r1 | 2 => r2 | _ => r3), W a) =
    getGrid4 pf r0 r1 r2 r3 := by
  rw [← hpf, getGrid4_pref4N (reg4_wGrid4 c0 c1 c2 c3 sh.E Wd) hr0 hr1 hr2 hr3]
  have hsum : ∑ i0 ∈ Finset.range r0, ∑ i1 ∈ Finset.range r1, ∑ i2 ∈ Finset.range r2, ∑ i3 ∈ Finset.range r3,
      getGrid4 (wGrid4 c0 c1 c2 c3 sh.E Wd) i0 i1 i2 i3 =
      ∑ t ∈ (Finset.range r0 ×ˢ Finset.range r1 ×ˢ Finset.range r2 ×ˢ Finset.range r3).filter
        (fun t => t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = sh.E), Wd t.1 t.2.1 t.2.2.1 t.2.2.2 := by
    rw [Finset.sum_filter]; simp_rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i0 h0 => Finset.sum_congr rfl fun i1 h1 =>
      Finset.sum_congr rfl fun i2 h2 => Finset.sum_congr rfl fun i3 h3 => ?_
    simp only [Finset.mem_range] at h0 h1 h2 h3
    exact getGrid4_wGrid4 Wd (by omega) (by omega) (by omega) (by omega)
  rw [hsum]
  refine Finset.sum_bij (fun w _ =>
    ((w.val ⟨0, by omega⟩).val, (w.val ⟨1, by omega⟩).val, (w.val ⟨2, by omega⟩).val, (w.val ⟨3, by omega⟩).val)) ?_ ?_ ?_ ?_
  · intro w hw
    have hbd := (Finset.mem_filter.mp hw).2
    have hE : ∑ i : Fin sh.m, (w.val i).val = sh.E := w.property.2
    have hE4 : (w.val ⟨0, by omega⟩).val + (w.val ⟨1, by omega⟩).val +
        (w.val ⟨2, by omega⟩).val + (w.val ⟨3, by omega⟩).val = sh.E := by
      have heq : ∑ i : Fin sh.m, (w.val i).val = ∑ i : Fin 4, (w.val ⟨i.val, by omega⟩).val :=
        Fintype.sum_equiv (finCongr hm) _ _ fun _ => rfl
      rw [heq, Fin.sum_univ_four] at hE; exact hE
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by simpa using hbd ⟨0, by omega⟩),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by simpa using hbd ⟨1, by omega⟩),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by simpa using hbd ⟨2, by omega⟩),
      Finset.mem_range.mpr (by simpa using hbd ⟨3, by omega⟩)⟩⟩⟩, hE4⟩
  · intro w1 _ w2 _ heq
    simp only [Prod.mk.injEq] at heq
    apply Subtype.ext; funext i; rcases i with ⟨iv, hiv⟩
    have hiv4 : iv < 4 := by omega
    interval_cases iv <;> apply Fin.ext
    · exact heq.1
    · exact heq.2.1
    · exact heq.2.2.1
    · exact heq.2.2.2
  · intro ⟨a0, a1, a2, a3⟩ ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
    obtain ⟨⟨h0, h1, h2, h3⟩, hE⟩ := ht
    let w : ValidCW sh :=
      ⟨fun i => ⟨match i.val with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3,
        by
          rcases i with ⟨iv, hiv⟩; have hiv4 : iv < 4 := by omega
          interval_cases iv <;> (simp only; change _ < sh.E + 1; omega)⟩,
       ⟨fun i => by
          rcases i with ⟨iv, hiv⟩; have hiv4 : iv < 4 := by omega
          interval_cases iv
          · simpa [hc0] using (show a0 ≤ c0 by omega)
          · simpa [hc1] using (show a1 ≤ c1 by omega)
          · simpa [hc2] using (show a2 ≤ c2 by omega)
          · simpa [hc3] using (show a3 ≤ c3 by omega),
        by
          have heq : ∑ i : Fin sh.m, (match i.val with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3) =
              ∑ i : Fin 4, (match i.val with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3) :=
            Fintype.sum_equiv (finCongr hm) _ _ fun _ => rfl
          change ∑ i : Fin sh.m, _ = sh.E
          rw [heq, Fin.sum_univ_four]; exact hE⟩⟩
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
      rcases i with ⟨iv, hiv⟩; have hiv4 : iv < 4 := by omega
      interval_cases iv <;> (dsimp only [w]; omega)⟩, rfl⟩
  · intro w _; exact hW w

abbrev shOf (is0 : Bool) : BgsShape := if is0 then shape0 else shapeM
theorem shOf_m (is0 : Bool) : (shOf is0).m = 4 := by cases is0 <;> rfl
abbrev pfOf (is0 : Bool) : Pf4 := if is0 then pfGrid0Lit else pfGridMLit
abbrev wGridOf (is0 : Bool) : Pf4 := if is0 then wGrid0WLit else wGridMWLit
abbrev D0Of (_ : Bool) : Nat := 7
abbrev D1Of (is0 : Bool) : Nat := if is0 then 9 else 8
abbrev D2Of (is0 : Bool) : Nat := if is0 then 10 else 8
abbrev D3Of (is0 : Bool) : Nat := if is0 then 10 else 5
abbrev EOf (is0 : Bool) : Nat := if is0 then 11 else 9
abbrev NOf (is0 : Bool) : Nat := if is0 then 512 else 2048
abbrev RankOf (is0 : Bool) : Type := Fin (NOf is0)

noncomputable def rWordOf (is0 : Bool) : RankOf is0 → ValidCW (shOf is0) :=
  match is0 with
  | true => r0Word
  | false => rMWord

theorem shOf_E (is0 : Bool) : (shOf is0).E = EOf is0 := by cases is0 <;> rfl
theorem rankOf_card (is0 : Bool) : Fintype.card (RankOf is0) = NOf is0 := Fintype.card_fin _

theorem shOf_caps_eq (is0 : Bool) :
    (shOf is0).caps ⟨0, by rw [shOf_m]; omega⟩ + 1 = D0Of is0 ∧
    (shOf is0).caps ⟨1, by rw [shOf_m]; omega⟩ + 1 = D1Of is0 ∧
    (shOf is0).caps ⟨2, by rw [shOf_m]; omega⟩ + 1 = D2Of is0 ∧
    (shOf is0).caps ⟨3, by rw [shOf_m]; omega⟩ + 1 = D3Of is0 := by
  cases is0 <;> decide

theorem reg4_pfOf (is0 : Bool) :
    PairDPLocalCert.reg4 (D0Of is0 + 1) (D1Of is0 + 1) (D2Of is0 + 1) (D3Of is0 + 1) (pfOf is0) = true := by
  cases is0; exact reg4_pfGridM; exact reg4_pfGrid0

abbrev cwCoord {is0 : Bool} (w : ValidCW (shOf is0)) (k : Fin 4) : Nat :=
  (w.val ⟨k.val, by rw [shOf_m]; exact k.isLt⟩).val

noncomputable abbrev cwCoordR {is0 : Bool} (r : RankOf is0) (k : Fin 4) : Nat :=
  cwCoord (rWordOf is0 r) k

theorem cwCoord_lt (is0 : Bool) (w : ValidCW (shOf is0)) :
    cwCoord w f40 < D0Of is0 ∧ cwCoord w f41 < D1Of is0 ∧
    cwCoord w f42 < D2Of is0 ∧ cwCoord w f43 < D3Of is0 := by
  have h := w.property.1
  have hc := shOf_caps_eq is0
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 := h ⟨0, by rw [shOf_m]; omega⟩; dsimp only [cwCoord]; have := hc.1; omega
  · have h1 := h ⟨1, by rw [shOf_m]; omega⟩; dsimp only [cwCoord]; have := hc.2.1; omega
  · have h2 := h ⟨2, by rw [shOf_m]; omega⟩; dsimp only [cwCoord]; have := hc.2.2.1; omega
  · have h3 := h ⟨3, by rw [shOf_m]; omega⟩; dsimp only [cwCoord]; have := hc.2.2.2; omega

theorem cwCoordR_lt (is0 : Bool) (r : RankOf is0) :
    cwCoordR r f40 < D0Of is0 ∧ cwCoordR r f41 < D1Of is0 ∧
    cwCoordR r f42 < D2Of is0 ∧ cwCoordR r f43 < D3Of is0 :=
  cwCoord_lt is0 (rWordOf is0 r)

theorem cwCoord_sum (is0 : Bool) (w : ValidCW (shOf is0)) :
    cwCoord w f40 + cwCoord w f41 + cwCoord w f42 + cwCoord w f43 = EOf is0 := by
  have hE := w.property.2
  have heq : ∑ i : Fin (shOf is0).m, (w.val i).val = ∑ i : Fin 4, cwCoord w i :=
    Fintype.sum_equiv (finCongr (shOf_m is0)) _ _ fun _ => rfl
  rw [heq, Fin.sum_univ_four, shOf_E] at hE; exact hE

theorem rWordOf_fiber_eq_grid (is0 : Bool) (w : ValidCW (shOf is0)) :
    (Finset.univ.filter fun r : RankOf is0 => rWordOf is0 r = w).card =
      getGrid4 (wGridOf is0) (cwCoord w f40) (cwCoord w f41) (cwCoord w f42) (cwCoord w f43) := by
  cases is0
  · change (Finset.univ.filter fun r : Fin BGS_NM => rMWord r = w).card = _
    rw [card_rMWord_fiber w, BgsWOrder.bgsWM_hW w]; exact wtM_eq_grid_ks w
  · change (Finset.univ.filter fun r : Fin BGS_N0 => r0Word r = w).card = _
    rw [card_r0Word_fiber w, BgsWOrder.bgsW0_hW w]; exact wt0_eq_grid_ks w

theorem card_filter_box_eq_pfOf (is0 : Bool) {r0 r1 r2 r3 : Nat}
    (hr0 : r0 ≤ D0Of is0) (hr1 : r1 ≤ D1Of is0) (hr2 : r2 ≤ D2Of is0) (hr3 : r3 ≤ D3Of is0) :
    (Finset.univ.filter fun r : RankOf is0 =>
      cwCoordR r f40 < r0 ∧ cwCoordR r f41 < r1 ∧ cwCoordR r f42 < r2 ∧ cwCoordR r f43 < r3).card =
    getGrid4 (pfOf is0) r0 r1 r2 r3 := by
  let S : Finset (ValidCW (shOf is0)) :=
    boundedCW (shOf is0) (fun i => match i.val with | 0 => r0 | 1 => r1 | 2 => r2 | _ => r3)
  have hmem (r : RankOf is0) :
      (cwCoordR r f40 < r0 ∧ cwCoordR r f41 < r1 ∧ cwCoordR r f42 < r2 ∧ cwCoordR r f43 < r3) ↔
      rWordOf is0 r ∈ S := by
    simp only [S, boundedCW, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩ ⟨iv, hiv⟩
      have hiv4 : iv < 4 := by rw [shOf_m] at hiv; exact hiv
      interval_cases iv
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    · intro h
      exact ⟨by simpa [cwCoordR, cwCoord] using h ⟨0, by rw [shOf_m]; omega⟩,
             by simpa [cwCoordR, cwCoord] using h ⟨1, by rw [shOf_m]; omega⟩,
             by simpa [cwCoordR, cwCoord] using h ⟨2, by rw [shOf_m]; omega⟩,
             by simpa [cwCoordR, cwCoord] using h ⟨3, by rw [shOf_m]; omega⟩⟩
  have hset : (Finset.univ.filter fun r : RankOf is0 =>
      cwCoordR r f40 < r0 ∧ cwCoordR r f41 < r1 ∧ cwCoordR r f42 < r2 ∧ cwCoordR r f43 < r3) =
      Finset.univ.filter fun r : RankOf is0 => rWordOf is0 r ∈ S := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem]
  have hfibSum := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun r : RankOf is0 => rWordOf is0 r ∈ S) (t := S)
      (f := rWordOf is0) (fun r hr => Finset.mem_coe.mpr (Finset.mem_filter.mp hr).2)
  rw [hset, hfibSum]
  have hfib (w : ValidCW (shOf is0)) (hw : w ∈ S) :
      ((Finset.univ.filter fun r : RankOf is0 => rWordOf is0 r ∈ S).filter fun r => rWordOf is0 r = w).card =
      getGrid4 (wGridOf is0) (cwCoord w f40) (cwCoord w f41) (cwCoord w f42) (cwCoord w f43) := by
    rw [← rWordOf_fiber_eq_grid is0 w]
    congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hw, h⟩⟩
  rw [Finset.sum_congr rfl hfib]
  cases is0
  · exact wsum_boundedCW_eq_pfGrid4W_ks (sh := shapeM) rfl 6 7 7 4 (getGrid4 wGridMWLit)
      (fun w => getGrid4 wGridMWLit (cwCoord (is0 := false) w f40) (cwCoord (is0 := false) w f41)
        (cwCoord (is0 := false) w f42) (cwCoord (is0 := false) w f43))
      (fun _ => rfl) pfGridMLit rfl rfl rfl rfl pfGridM_ok hr0 hr1 hr2 hr3
  · exact wsum_boundedCW_eq_pfGrid4W_ks (sh := shape0) rfl 6 8 9 9 (getGrid4 wGrid0WLit)
      (fun w => getGrid4 wGrid0WLit (cwCoord (is0 := true) w f40) (cwCoord (is0 := true) w f41)
        (cwCoord (is0 := true) w f42) (cwCoord (is0 := true) w f43))
      (fun _ => rfl) pfGrid0Lit rfl rfl rfl rfl pfGrid0_ok hr0 hr1 hr2 hr3

theorem pfOf_full (is0 : Bool) :
    getGrid4 (pfOf is0) (D0Of is0) (D1Of is0) (D2Of is0) (D3Of is0) = NOf is0 := by
  rw [← card_filter_box_eq_pfOf is0 le_rfl le_rfl le_rfl le_rfl]
  have hall : (Finset.univ.filter fun r : RankOf is0 =>
      cwCoordR r f40 < D0Of is0 ∧ cwCoordR r f41 < D1Of is0 ∧
      cwCoordR r f42 < D2Of is0 ∧ cwCoordR r f43 < D3Of is0) = Finset.univ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact cwCoordR_lt is0 r
  rw [hall, Finset.card_univ, rankOf_card]

theorem pfOf_zero0 (is0 : Bool) (r1 r2 r3 : Nat) (h1 : r1 ≤ D1Of is0) (h2 : r2 ≤ D2Of is0) (h3 : r3 ≤ D3Of is0) :
    getGrid4 (pfOf is0) 0 r1 r2 r3 = 0 := by
  rw [← card_filter_box_eq_pfOf is0 (Nat.zero_le _) h1 h2 h3]
  simp

theorem pfOf_zero1 (is0 : Bool) (r0 r2 r3 : Nat) (h0 : r0 ≤ D0Of is0) (h2 : r2 ≤ D2Of is0) (h3 : r3 ≤ D3Of is0) :
    getGrid4 (pfOf is0) r0 0 r2 r3 = 0 := by
  rw [← card_filter_box_eq_pfOf is0 h0 (Nat.zero_le _) h2 h3]
  simp

theorem pfOf_zero2 (is0 : Bool) (r0 r1 r3 : Nat) (h0 : r0 ≤ D0Of is0) (h1 : r1 ≤ D1Of is0) (h3 : r3 ≤ D3Of is0) :
    getGrid4 (pfOf is0) r0 r1 0 r3 = 0 := by
  rw [← card_filter_box_eq_pfOf is0 h0 h1 (Nat.zero_le _) h3]
  simp

theorem pfOf_zero3 (is0 : Bool) (r0 r1 r2 : Nat) (h0 : r0 ≤ D0Of is0) (h1 : r1 ≤ D1Of is0) (h2 : r2 ≤ D2Of is0) :
    getGrid4 (pfOf is0) r0 r1 r2 0 = 0 := by
  rw [← card_filter_box_eq_pfOf is0 h0 h1 h2 (Nat.zero_le _)]
  simp

theorem card_slice_e1 (is0 : Bool) {r0 e1 : Nat} (hr0 : r0 ≤ D0Of is0) (he1 : e1 < D1Of is0) :
    (Finset.univ.filter fun r : RankOf is0 => cwCoordR r f40 < r0 ∧ cwCoordR r f41 = e1).card =
      getGrid4 (pfOf is0) r0 (e1 + 1) (D2Of is0) (D3Of is0) -
      getGrid4 (pfOf is0) r0 e1 (D2Of is0) (D3Of is0) := by
  have hA := card_filter_box_eq_pfOf is0 hr0 (show e1 + 1 ≤ D1Of is0 by omega) le_rfl le_rfl
  have hB := card_filter_box_eq_pfOf is0 hr0 (show e1 ≤ D1Of is0 by omega) le_rfl le_rfl
  rw [← hA, ← hB]
  have hsub : (Finset.univ.filter fun r : RankOf is0 =>
      cwCoordR r f40 < r0 ∧ cwCoordR r f41 < e1 ∧ cwCoordR r f42 < D2Of is0 ∧ cwCoordR r f43 < D3Of is0) ⊆
      (Finset.univ.filter fun r : RankOf is0 =>
      cwCoordR r f40 < r0 ∧ cwCoordR r f41 < e1 + 1 ∧ cwCoordR r f42 < D2Of is0 ∧ cwCoordR r f43 < D3Of is0) := by
    intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; omega
  rw [← Finset.card_sdiff_of_subset hsub]
  congr 1; ext r
  have hlt := cwCoordR_lt is0 r
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, hlt.2.2.1, hlt.2.2.2, and_true]
  omega

theorem card_slice_e2 (is0 : Bool) {r0 r1 e2 : Nat}
    (hr0 : r0 ≤ D0Of is0) (hr1 : r1 ≤ D1Of is0) (he2 : e2 < D2Of is0) :
    (Finset.univ.filter fun r : RankOf is0 =>
      cwCoordR r f40 < r0 ∧ cwCoordR r f41 < r1 ∧ cwCoordR r f42 = e2).card =
      getGrid4 (pfOf is0) r0 r1 (e2 + 1) (D3Of is0) -
      getGrid4 (pfOf is0) r0 r1 e2 (D3Of is0) := by
  have hA := card_filter_box_eq_pfOf is0 hr0 hr1 (show e2 + 1 ≤ D2Of is0 by omega) le_rfl
  have hB := card_filter_box_eq_pfOf is0 hr0 hr1 (show e2 ≤ D2Of is0 by omega) le_rfl
  rw [← hA, ← hB]
  have hsub : (Finset.univ.filter fun r : RankOf is0 =>
      cwCoordR r f40 < r0 ∧ cwCoordR r f41 < r1 ∧ cwCoordR r f42 < e2 ∧ cwCoordR r f43 < D3Of is0) ⊆
      (Finset.univ.filter fun r : RankOf is0 =>
      cwCoordR r f40 < r0 ∧ cwCoordR r f41 < r1 ∧ cwCoordR r f42 < e2 + 1 ∧ cwCoordR r f43 < D3Of is0) := by
    intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; omega
  rw [← Finset.card_sdiff_of_subset hsub]
  congr 1; ext r
  have hlt := cwCoordR_lt is0 r
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, hlt.2.2.2, and_true]
  omega

theorem card_slice_e3 (is0 : Bool) {r0 r1 r2 e3 : Nat}
    (hr0 : r0 ≤ D0Of is0) (hr1 : r1 ≤ D1Of is0) (hr2 : r2 ≤ D2Of is0) (he3 : e3 < D3Of is0) :
    (Finset.univ.filter fun r : RankOf is0 =>
      cwCoordR r f40 < r0 ∧ cwCoordR r f41 < r1 ∧ cwCoordR r f42 < r2 ∧ cwCoordR r f43 = e3).card =
      getGrid4 (pfOf is0) r0 r1 r2 (e3 + 1) -
      getGrid4 (pfOf is0) r0 r1 r2 e3 := by
  have hA := card_filter_box_eq_pfOf is0 hr0 hr1 hr2 (show e3 + 1 ≤ D3Of is0 by omega)
  have hB := card_filter_box_eq_pfOf is0 hr0 hr1 hr2 (show e3 ≤ D3Of is0 by omega)
  rw [← hA, ← hB]
  have hsub : (Finset.univ.filter fun r : RankOf is0 =>
      cwCoordR r f40 < r0 ∧ cwCoordR r f41 < r1 ∧ cwCoordR r f42 < r2 ∧ cwCoordR r f43 < e3) ⊆
      (Finset.univ.filter fun r : RankOf is0 =>
      cwCoordR r f40 < r0 ∧ cwCoordR r f41 < r1 ∧ cwCoordR r f42 < r2 ∧ cwCoordR r f43 < e3 + 1) := by
    intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; omega
  rw [← Finset.card_sdiff_of_subset hsub]
  congr 1; ext r
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

theorem card_slice_e23 (is0 : Bool) {r0 r1 e2 e3 : Nat}
    (hr0 : r0 ≤ D0Of is0) (hr1 : r1 ≤ D1Of is0) (he2 : e2 < D2Of is0) (he3 : e3 < D3Of is0) :
    (Finset.univ.filter fun r : RankOf is0 =>
      cwCoordR r f40 < r0 ∧ cwCoordR r f41 < r1 ∧ cwCoordR r f42 = e2 ∧ cwCoordR r f43 = e3).card =
      (getGrid4 (pfOf is0) r0 r1 (e2 + 1) (e3 + 1) + getGrid4 (pfOf is0) r0 r1 e2 e3) -
      (getGrid4 (pfOf is0) r0 r1 e2 (e3 + 1) + getGrid4 (pfOf is0) r0 r1 (e2 + 1) e3) := by
  have h11 := card_filter_box_eq_pfOf is0 hr0 hr1 (show e2 + 1 ≤ D2Of is0 by omega) (show e3 + 1 ≤ D3Of is0 by omega)
  have h00 := card_filter_box_eq_pfOf is0 hr0 hr1 (show e2 ≤ D2Of is0 by omega) (show e3 ≤ D3Of is0 by omega)
  have h01 := card_filter_box_eq_pfOf is0 hr0 hr1 (show e2 ≤ D2Of is0 by omega) (show e3 + 1 ≤ D3Of is0 by omega)
  have h10 := card_filter_box_eq_pfOf is0 hr0 hr1 (show e2 + 1 ≤ D2Of is0 by omega) (show e3 ≤ D3Of is0 by omega)
  rw [← h11, ← h00, ← h01, ← h10]
  have hadd :
      (Finset.univ.filter fun r : RankOf is0 => cwCoordR r f40 < r0 ∧ cwCoordR r f41 < r1 ∧ cwCoordR r f42 < e2 + 1 ∧ cwCoordR r f43 < e3 + 1).card +
      (Finset.univ.filter fun r : RankOf is0 => cwCoordR r f40 < r0 ∧ cwCoordR r f41 < r1 ∧ cwCoordR r f42 < e2 ∧ cwCoordR r f43 < e3).card =
      (Finset.univ.filter fun r : RankOf is0 => cwCoordR r f40 < r0 ∧ cwCoordR r f41 < r1 ∧ cwCoordR r f42 < e2 ∧ cwCoordR r f43 < e3 + 1).card +
      (Finset.univ.filter fun r : RankOf is0 => cwCoordR r f40 < r0 ∧ cwCoordR r f41 < r1 ∧ cwCoordR r f42 < e2 + 1 ∧ cwCoordR r f43 < e3).card +
      (Finset.univ.filter fun r : RankOf is0 => cwCoordR r f40 < r0 ∧ cwCoordR r f41 < r1 ∧ cwCoordR r f42 = e2 ∧ cwCoordR r f43 = e3).card := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> omega
  omega

/-! #### 3a. Disjoint-Block Non-Surjection Cardinality (`card_nonSurj_disjoint` -> `pUFailCnt`) -/

theorem pascal21_eq {u r : Nat} (hu : u ≤ Q_PAIR) (hr : r ≤ u) :
    PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] pascal21 u) r = u.choose r := by
  have h1 := List.all_eq_true.mp pascal21_spec_all u (List.mem_range.mpr (by omega))
  exact beq_iff_eq.mp (List.all_eq_true.mp h1 r (List.mem_range.mpr (by omega)))

theorem nsTab9_eq {s r : Nat} (hs : s ≤ 8) (hr : r ≤ Q_PAIR) :
    PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] nsTab9 s) r = PairDPKSplitData.nonSurjCnt s r := by
  have h1 := List.all_eq_true.mp nsTab9_spec_all s (List.mem_range.mpr (by omega))
  exact beq_iff_eq.mp (List.all_eq_true.mp h1 r (List.mem_range.mpr (by omega)))

theorem nonSurjCnt_split_eq {s r : Nat} (hs : s ≤ 8) (hr : r ≤ Q_PAIR) :
    PairDPKSplitData.nonSurjCnt s r = OccLocal.nonSurjCnt r s := by
  rw [OccLocal.nonSurjCnt_eq]
  unfold PairDPKSplitData.nonSurjCnt
  have hfold : ∀ m ≤ s + 1,
      (List.range m).foldl (fun (acc : Int) k =>
        let term : Int := (PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] pascal21 s) k : Int) *
          (((s - k) ^ r : Nat) : Int)
        if k % 2 == 1 then acc - term else acc + term) 0 =
      ∑ k ∈ Finset.range m, (-1 : Int) ^ k * (s.choose k : Int) * (((s - k) ^ r : Nat) : Int) := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Finset.sum_range_succ, ih (by omega)]
      dsimp only
      have hpc : PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] pascal21 s) m = s.choose m :=
        pascal21_eq (by unfold Q_PAIR; omega) (by omega)
      rw [hpc]
      rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have hmod : (t + t) % 2 = 0 := by omega
        simp [hmod, ← two_mul, pow_mul]
      · have hmod : (2 * t + 1) % 2 = 1 := by omega
        simp [hmod, pow_succ, pow_mul]; ring
  dsimp only
  rw [hfold (s + 1) le_rfl]
  change (((s ^ r : Nat) : Int) - OccLocal.surjIE r s).toNat = s ^ r - surjCard r s
  rw [← OccLocal.surjCard_eq_ie r s]
  have hle : surjCard r s ≤ s ^ r := OccLocal.surjCard_le_pow r s
  omega

def puStep (sz : Nat) (dp : List Nat) : List Nat :=
  (List.range (Q_PAIR + 1)).map fun u =>
    let cRow := PairDPKSplitData.listGet [] pascal21 u
    let nsRow := PairDPKSplitData.listGet [] nsTab9 sz
    (List.range (u + 1)).foldl (fun acc r =>
      acc + PairDPKSplitData.listGetN cRow r * PairDPKSplitData.listGetN nsRow r *
            PairDPKSplitData.listGetN dp (u - r)) 0

def buildPUFailRowFrom (tot : Nat) (blks : List Nat) : List Nat :=
  let used := blks.foldl (· + ·) 0
  let rest := tot - used
  let dp0 := (List.range (Q_PAIR + 1)).map fun u => rest ^ u
  blks.foldl (fun dp sz => puStep sz dp) dp0

theorem buildPUFailRow_eq_from (blks : List Nat) :
    buildPUFailRow blks = buildPUFailRowFrom 14 blks := rfl

theorem foldl_add_range_nat (n : Nat) (f : Nat → Nat) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ, ih]

theorem puStep_getN (sz : Nat) (dp : List Nat) {u : Nat} (hu : u ≤ Q_PAIR) :
    PairDPKSplitData.listGetN (puStep sz dp) u =
      ∑ r ∈ Finset.range (u + 1),
        u.choose r * PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] nsTab9 sz) r *
          PairDPKSplitData.listGetN dp (u - r) := by
  unfold puStep
  rw [splitListGetN_eq, listGetN_map_range (Q_PAIR + 1) _ (by omega), foldl_add_range_nat]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hru : r ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [pascal21_eq hu hru]

theorem puStep_comm (s1 s2 : Nat) (dp : List Nat) :
    puStep s1 (puStep s2 dp) = puStep s2 (puStep s1 dp) := by
  have hlen : (puStep s1 (puStep s2 dp)).length = Q_PAIR + 1 ∧
      (puStep s2 (puStep s1 dp)).length = Q_PAIR + 1 := by simp [puStep]
  apply List.ext_getElem (by omega)
  intro u hu1 hu2
  have hu : u ≤ Q_PAIR := by simp [puStep] at hu1; omega
  have hget : ∀ (xs : List Nat) (i : Nat) (hi : i < xs.length), xs[i]'hi = PairDPKSplitData.listGetN xs i := by
    intro xs; induction xs with
    | nil => intro i hi; simp at hi
    | cons a as ih => intro i hi; cases i with | zero => rfl | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)
  rw [hget _ u hu1, hget _ u hu2, puStep_getN s1 _ hu, puStep_getN s2 _ hu]
  have expand (a b : Nat) :
      ∑ r1 ∈ Finset.range (u + 1),
        u.choose r1 * PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] nsTab9 a) r1 *
          PairDPKSplitData.listGetN (puStep b dp) (u - r1) =
      ∑ p ∈ (Finset.range (u + 1) ×ˢ Finset.range (u + 1)).filter (fun p => p.1 + p.2 ≤ u),
        u.choose p.1 * (u - p.1).choose p.2 *
          PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] nsTab9 a) p.1 *
          PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] nsTab9 b) p.2 *
          PairDPKSplitData.listGetN dp (u - p.1 - p.2) := by
    have h1 : ∀ r1 ∈ Finset.range (u + 1),
        u.choose r1 * PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] nsTab9 a) r1 *
          PairDPKSplitData.listGetN (puStep b dp) (u - r1) =
        ∑ r2 ∈ Finset.range (u + 1),
          if r1 + r2 ≤ u then
            u.choose r1 * (u - r1).choose r2 *
              PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] nsTab9 a) r1 *
              PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] nsTab9 b) r2 *
              PairDPKSplitData.listGetN dp (u - r1 - r2)
          else 0 := by
      intro r1 hr1
      have hr1u : r1 ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr1)
      rw [puStep_getN b dp (by omega), Finset.mul_sum]
      rw [← Finset.sum_filter]
      have hfil : (Finset.range (u + 1)).filter (fun r2 => r1 + r2 ≤ u) = Finset.range (u - r1 + 1) := by
        ext r2; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfil]
      refine Finset.sum_congr rfl fun r2 _ => by ring
    rw [Finset.sum_congr rfl h1, ← Finset.sum_product', ← Finset.sum_filter]
  rw [expand s1 s2, expand s2 s1]
  refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro ⟨r1, r2⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; omega
  · intro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
  · intro ⟨r1, r2⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact ⟨(r2, r1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp.1.2,
      Finset.mem_range.mpr hp.1.1⟩, by omega⟩, rfl⟩
  · intro ⟨r1, r2⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    have hch : u.choose r1 * (u - r1).choose r2 = u.choose r2 * (u - r2).choose r1 := by
      have h1 := Nat.choose_mul (n := u) (k := r1 + r2) (s := r1) (by omega)
      have h2 := Nat.choose_mul (n := u) (k := r1 + r2) (s := r2) (by omega)
      rw [show r1 + r2 - r1 = r2 by omega] at h1
      rw [show r1 + r2 - r2 = r1 by omega] at h2
      have hsym : (r1 + r2).choose r1 = (r1 + r2).choose r2 := by
        rw [← Nat.choose_symm (by omega : r1 ≤ r1 + r2), show r1 + r2 - r1 = r2 by omega]
      rw [hsym] at h1
      have hmul : u.choose r1 * (u - r1).choose r2 = u.choose (r1 + r2) * (r1 + r2).choose r2 := by
        linarith
      have hmul2 : u.choose r2 * (u - r2).choose r1 = u.choose (r1 + r2) * (r1 + r2).choose r2 := by
        linarith
      omega
    have hsub : u - r1 - r2 = u - r2 - r1 := by omega
    rw [hsub]
    calc u.choose r1 * (u - r1).choose r2 *
          PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] nsTab9 s1) r1 *
          PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] nsTab9 s2) r2 *
          PairDPKSplitData.listGetN dp (u - r2 - r1)
        = (u.choose r1 * (u - r1).choose r2) *
          (PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] nsTab9 s1) r1 *
           PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] nsTab9 s2) r2 *
           PairDPKSplitData.listGetN dp (u - r2 - r1)) := by ring
      _ = (u.choose r2 * (u - r2).choose r1) *
          (PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] nsTab9 s1) r1 *
           PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] nsTab9 s2) r2 *
           PairDPKSplitData.listGetN dp (u - r2 - r1)) := by rw [hch]
      _ = _ := by ring

theorem foldl_puStep_insertSorted (x : Nat) (xs : List Nat) (dp : List Nat) :
    (insertSorted x xs).foldl (fun d sz => puStep sz d) dp =
      (x :: xs).foldl (fun d sz => puStep sz d) dp := by
  induction xs generalizing dp with
  | nil => rfl
  | cons y ys ih =>
    unfold insertSorted
    split_ifs with hxy
    · rfl
    · simp only [List.foldl_cons]
      rw [ih (puStep y dp), List.foldl_cons, puStep_comm x y dp]

theorem foldl_add_insertSorted (x : Nat) (xs : List Nat) (acc : Nat) :
    (insertSorted x xs).foldl (· + ·) acc = (x :: xs).foldl (· + ·) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons y ys ih =>
    unfold insertSorted
    split_ifs with hxy
    · rfl
    · simp only [List.foldl_cons]
      rw [ih (acc + y), List.foldl_cons, show acc + y + x = acc + x + y by omega]

theorem buildPUFailRow_sortNatList (xs : List Nat) :
    buildPUFailRow (sortNatList xs) = buildPUFailRow xs := by
  have hsum : ∀ l acc, (sortNatList l).foldl (· + ·) acc = l.foldl (· + ·) acc := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons a as ih =>
      intro acc; simp only [sortNatList, foldl_add_insertSorted, List.foldl_cons]; exact ih (acc + a)
  have hfold : ∀ l dp, (sortNatList l).foldl (fun d sz => puStep sz d) dp =
      l.foldl (fun d sz => puStep sz d) dp := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons a as ih =>
      intro dp; simp only [sortNatList, foldl_puStep_insertSorted, List.foldl_cons]; exact ih (puStep a dp)
  change (sortNatList xs).foldl (fun d sz => puStep sz d)
    ((List.range (Q_PAIR + 1)).map fun u => (14 - (sortNatList xs).foldl (· + ·) 0) ^ u) =
    xs.foldl (fun d sz => puStep sz d)
    ((List.range (Q_PAIR + 1)).map fun u => (14 - xs.foldl (· + ·) 0) ^ u)
  rw [hsum xs 0, hfold xs]

theorem card_nonSurj_disjoint (Ω : Finset (Fin 16)) (Bs : List (Finset (Fin 16)))
    (hdisj : Bs.Pairwise Disjoint) (hsub : ∀ B ∈ Bs, B ⊆ Ω ∧ B.card ≤ 8) :
    ∀ (U : Type) [Fintype U], Fintype.card U ≤ Q_PAIR →
      (Finset.univ.filter fun f : U → {x : Fin 16 // x ∈ Ω} =>
        ∀ B ∈ Bs, ¬ ∀ x ∈ B, ∃ i : U, (f i).val = x).card =
      PairDPKSplitData.listGetN (buildPUFailRowFrom Ω.card (Bs.map Finset.card)) (Fintype.card U) := by
  induction Bs using List.reverseRecOn generalizing Ω with
  | nil =>
    intro U _ hu
    simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, Finset.filter_true,
      Finset.card_univ, Fintype.card_fun, Fintype.card_coe, List.map_nil, buildPUFailRowFrom,
      List.foldl_nil, Nat.sub_zero]
    rw [splitListGetN_eq, listGetN_map_range (Q_PAIR + 1) _ (by omega)]
  | append_singleton Bs B ih =>
    intro U _ hu
    have hB_mem : B ∈ Bs ++ [B] := by simp
    have hB_sub : B ⊆ Ω := (hsub B hB_mem).1
    have hB_le8 : B.card ≤ 8 := (hsub B hB_mem).2
    have hBs_disj : Bs.Pairwise Disjoint := (List.pairwise_append.mp hdisj).1
    have hB_disj_all : ∀ B' ∈ Bs, Disjoint B' B := fun B' hB' =>
      (List.pairwise_append.mp hdisj).2.2 B' hB' B (List.mem_singleton.mpr rfl)
    have hBs_sub_sdiff : ∀ B' ∈ Bs, B' ⊆ Ω \ B ∧ B'.card ≤ 8 := by
      intro B' hB'
      have h1 := hsub B' (List.mem_append_left _ hB')
      refine ⟨fun x hx => Finset.mem_sdiff.mpr ⟨h1.1 hx, Finset.disjoint_left.mp (hB_disj_all B' hB') hx⟩, h1.2⟩
    have hsum_fold : ∀ (l : List Nat) (acc : Nat), l.foldl (· + ·) acc = acc + l.sum := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a as ihl => intro acc; simp only [List.foldl_cons, List.sum_cons, ihl]; omega
    have hdp_eq : buildPUFailRowFrom Ω.card ((Bs ++ [B]).map Finset.card) =
        puStep B.card (buildPUFailRowFrom (Ω \ B).card (Bs.map Finset.card)) := by
      unfold buildPUFailRowFrom
      rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
      congr 1; congr 1
      have hcard_sdiff : (Ω \ B).card = Ω.card - B.card := Finset.card_sdiff_of_subset hB_sub
      rw [hsum_fold, hsum_fold, List.sum_append, List.sum_singleton, hcard_sdiff]
      simp only [Nat.zero_add, Nat.sub_sub, Nat.add_comm]
    rw [hdp_eq, puStep_getN B.card _ hu]
    -- Fiberwise by `sB := {i : U | (f i).val ∈ B}`
    let pred (f : U → {x : Fin 16 // x ∈ Ω}) : Prop :=
      ∀ B' ∈ Bs ++ [B], ¬ ∀ x ∈ B', ∃ i : U, (f i).val = x
    let part (f : U → {x : Fin 16 // x ∈ Ω}) : Finset U := Finset.univ.filter fun i => (f i).val ∈ B
    rw [show (Finset.univ.filter fun f : U → {x : Fin 16 // x ∈ Ω} =>
        ∀ B' ∈ Bs ++ [B], ¬ ∀ x ∈ B', ∃ i : U, (f i).val = x) = Finset.univ.filter pred from rfl]
    rw [Finset.card_eq_sum_card_fiberwise (f := part) (t := (Finset.univ : Finset (Finset U)))
        (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
    have hfib (sB : Finset U) :
        ((Finset.univ.filter pred).filter fun f => part f = sB).card =
        PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] nsTab9 B.card) sB.card *
        PairDPKSplitData.listGetN (buildPUFailRowFrom (Ω \ B).card (Bs.map Finset.card))
          (Fintype.card U - sB.card) := by
      have hsB_le : sB.card ≤ Q_PAIR := le_trans (Finset.card_le_univ sB) hu
      let U1 := {i : U // i ∈ sB}
      let U2 := {i : U // i ∉ sB}
      have hc1 : Fintype.card U1 = sB.card := Fintype.card_coe sB
      have hc2 : Fintype.card U2 = Fintype.card U - sB.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe]
      have hcardB : (Finset.univ.filter fun g : U1 → {x : Fin 16 // x ∈ B} => ¬ Function.Surjective g).card =
          PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] nsTab9 B.card) sB.card := by
        rw [nsTab9_eq hB_le8 hsB_le, nonSurjCnt_split_eq hB_le8 hsB_le, ← OccLocal.card_nonSurj_fin sB.card B.card]
        have eU1 : U1 ≃ Fin sB.card := Fintype.equivFinOfCardEq hc1
        have eB : {x : Fin 16 // x ∈ B} ≃ Fin B.card := Fintype.equivFinOfCardEq (Fintype.card_coe B)
        refine Finset.card_bij (fun g _ => eB ∘ g ∘ eU1.symm) ?_ ?_ ?_
        · intro g hg; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hsurj => ?_⟩
          apply (Finset.mem_filter.mp hg).2; intro y
          obtain ⟨j, hj⟩ := hsurj (eB y); exact ⟨eU1.symm j, eB.injective hj⟩
        · intro g1 _ g2 _ heq; funext i; exact eB.injective (by simpa using congrFun heq (eU1 i))
        · intro h hh; refine ⟨eB.symm ∘ h ∘ eU1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hsurj => ?_⟩, ?_⟩
          · apply (Finset.mem_filter.mp hh).2; intro y
            obtain ⟨i, hi⟩ := hsurj (eB.symm y); exact ⟨eU1 i, by simpa using congrArg eB hi⟩
          · funext j; simp
      have hcardA := ih (Ω \ B) hBs_disj hBs_sub_sdiff U2 (by rw [hc2]; omega)
      rw [hc2] at hcardA
      rw [← hcardB, ← hcardA, ← Finset.card_product]
      let merge (g1 : U1 → {x : Fin 16 // x ∈ B}) (g2 : U2 → {x : Fin 16 // x ∈ Ω \ B}) :
          U → {x : Fin 16 // x ∈ Ω} := fun i =>
        if hi : i ∈ sB then ⟨(g1 ⟨i, hi⟩).val, hB_sub (g1 ⟨i, hi⟩).property⟩
        else ⟨(g2 ⟨i, hi⟩).val, (Finset.mem_sdiff.mp (g2 ⟨i, hi⟩).property).1⟩
      refine Finset.card_bij (fun p _ => merge p.1 p.2) ?_ ?_ ?_ |>.symm
      · rintro ⟨g1, g2⟩ hmem
        have hg1 := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
        have hg2 := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).2).2
        have hpart : part (merge g1 g2) = sB := by
          ext i; simp only [part, Finset.mem_filter, Finset.mem_univ, true_and, merge]
          split_ifs with hi
          · simp [hi, (g1 ⟨i, hi⟩).property]
          · simp [hi, (Finset.mem_sdiff.mp (g2 ⟨i, hi⟩).property).2]
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hpart⟩
        intro B' hB' hcov
        rcases List.mem_append.mp hB' with hB's | hB'eq
        · apply hg2 B' hB's; intro x hx
          obtain ⟨i, hi⟩ := hcov x hx
          by_cases his : i ∈ sB
          · simp only [merge, dif_pos his] at hi
            exact absurd (hi ▸ (g1 ⟨i, his⟩).property) (Finset.disjoint_left.mp (hB_disj_all B' hB's) hx)
          · simp only [merge, dif_neg his] at hi; exact ⟨⟨i, his⟩, hi⟩
        · rw [List.mem_singleton] at hB'eq; subst hB'eq
          apply hg1; intro ⟨x, hx⟩
          obtain ⟨i, hi⟩ := hcov x hx
          by_cases his : i ∈ sB
          · simp only [merge, dif_pos his] at hi; exact ⟨⟨i, his⟩, Subtype.ext hi⟩
          · simp only [merge, dif_neg his] at hi
            exact absurd (hi ▸ hx) (Finset.mem_sdiff.mp (g2 ⟨i, his⟩).property).2
      · rintro ⟨g1, g2⟩ _ ⟨g1', g2'⟩ _ heq
        refine Prod.ext (funext fun ⟨i, hi⟩ => Subtype.ext ?_) (funext fun ⟨i, hi⟩ => Subtype.ext ?_)
        · have h := congrArg Subtype.val (congrFun heq i); simpa [merge, dif_pos hi] using h
        · have h := congrArg Subtype.val (congrFun heq i); simpa [merge, dif_neg hi] using h
      · intro f hf
        have hpred := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
        have hpart : part f = sB := (Finset.mem_filter.mp hf).2
        have hmB (i : U1) : (f i.val).val ∈ B := by
          have : i.val ∈ part f := hpart.symm ▸ i.property
          exact (Finset.mem_filter.mp this).2
        have hmNB (i : U2) : (f i.val).val ∈ Ω \ B := by
          rcases i with ⟨u, hu2⟩
          refine Finset.mem_sdiff.mpr ⟨(f u).property, fun hmem => ?_⟩
          rw [← hpart] at hu2
          exact hu2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
        let g1 : U1 → {x : Fin 16 // x ∈ B} := fun i => ⟨(f i.val).val, hmB i⟩
        let g2 : U2 → {x : Fin 16 // x ∈ Ω \ B} := fun i => ⟨(f i.val).val, hmNB i⟩
        refine ⟨(g1, g2), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Finset.mem_filter.mpr ⟨by convert Finset.mem_univ g2, ?_⟩⟩, ?_⟩
        · intro hsurj; apply hpred B hB_mem; intro x hx
          obtain ⟨i, hi⟩ := hsurj ⟨x, hx⟩; exact ⟨i.val, congrArg Subtype.val hi⟩
        · intro B' hB' hcov; apply hpred B' (List.mem_append_left _ hB'); intro x hx
          obtain ⟨i, hi⟩ := hcov x hx; exact ⟨i.val, hi⟩
        · funext i; apply Subtype.ext; by_cases hi : i ∈ sB <;> simp [merge, hi, g1, g2]
    simp_rw [hfib]
    have hpartU : (Finset.univ : Finset (Finset U)) =
        (Finset.range (Fintype.card U + 1)).biUnion (fun r => (Finset.univ : Finset U).powersetCard r) := by
      ext s; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, true_iff]
      exact ⟨s.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s), rfl⟩
    rw [hpartU, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun r _ => ?_
      have hconst : ∀ s ∈ (Finset.univ : Finset U).powersetCard r,
          PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] nsTab9 B.card) s.card *
            PairDPKSplitData.listGetN (buildPUFailRowFrom (Ω \ B).card (Bs.map Finset.card))
              (Fintype.card U - s.card) =
          PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] nsTab9 B.card) r *
            PairDPKSplitData.listGetN (buildPUFailRowFrom (Ω \ B).card (Bs.map Finset.card))
              (Fintype.card U - r) := by
        intro s hs; rw [(Finset.mem_powersetCard.mp hs).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_univ, smul_eq_mul]; ring
    · intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]; intro s hsi hsj
      exact hij ((Finset.mem_powersetCard.mp hsi).2.symm.trans (Finset.mem_powersetCard.mp hsj).2)

def reqBlocks (l1 l2 : Fin 16) (ds : Fin 4) (M1 M2 : Nat) (a1z a2z : Bool) : List (Finset (Fin 16)) :=
  let b0 := (List.range ds.val).foldl (fun acc d =>
    if (((M1 >>> d) &&& 1) == 1) || (((M2 >>> d) &&& 1) == 1) then
      if h : d < 4 then acc ++ [sibBlockFinset l1 ⟨d, h⟩] else acc
    else acc) []
  let s1 := (List.range (3 - ds.val)).foldl (fun acc k =>
    let d := ds.val + 1 + k
    if ((M1 >>> d) &&& 1) == 1 then
      if h : d < 4 then acc ++ [sibBlockFinset l1 ⟨d, h⟩] else acc
    else acc) []
  let b1 :=
    if !s1.isEmpty then s1
    else if (((M2 >>> ds.val) &&& 1) == 1) && a1z && (1 <<< (3 - ds.val)) > 1 then
      [sibBlockFinset l2 ds \ {l1}]
    else []
  let s2 := (List.range (3 - ds.val)).foldl (fun acc k =>
    let d := ds.val + 1 + k
    if ((M2 >>> d) &&& 1) == 1 then
      if h : d < 4 then acc ++ [sibBlockFinset l2 ⟨d, h⟩] else acc
    else acc) []
  let b2 :=
    if !s2.isEmpty then s2
    else if (((M1 >>> ds.val) &&& 1) == 1) && a2z && (1 <<< (3 - ds.val)) > 1 then
      [sibBlockFinset l1 ds \ {l2}]
    else []
  b0 ++ b1 ++ b2

def other2Finset (l1 l2 : Fin 16) : Finset (Fin 16) :=
  Finset.univ.filter fun x => x ≠ l1 ∧ x ≠ l2

theorem reqBlocks_props (l1 l2 : Fin 16) (ds : Fin 4) (hds : inSibBlock ds l1 l2)
    (M1 M2 : Nat) (a1z a2z : Bool) :
    (reqBlocks l1 l2 ds M1 M2 a1z a2z).Pairwise Disjoint ∧
    (∀ B ∈ reqBlocks l1 l2 ds M1 M2 a1z a2z, B ⊆ other2Finset l1 l2 ∧ B.card ≤ 8) ∧
    (∀ blks, blksOf ds.val M1 M2 a1z a2z = some blks →
      (reqBlocks l1 l2 ds M1 M2 a1z a2z).map Finset.card = blks) := by
  -- Helper lemmas for each foldl list
  have hsh : ∀ k : Nat, 1 <<< k = 2 ^ k := fun k => by simp [Nat.shiftLeft_eq]
  have hfold_b0 : ∀ (n : Nat) (hn : n ≤ ds.val),
      let r := (List.range n).foldl (fun acc d =>
        if (((M1 >>> d) &&& 1) == 1) || (((M2 >>> d) &&& 1) == 1) then
          if h : d < 4 then acc ++ [sibBlockFinset l1 ⟨d, h⟩] else acc
        else acc) []
      let c := (List.range n).foldl (fun acc d =>
        if (((M1 >>> d) &&& 1) == 1) || (((M2 >>> d) &&& 1) == 1) then
          acc ++ [1 <<< (3 - d)]
        else acc) []
      r.map Finset.card = c ∧
      (∀ B ∈ r, ∃ d : Fin 4, d.val < n ∧ B = sibBlockFinset l1 d) ∧
      r.Pairwise Disjoint := by
    intro n; induction n with
    | zero => intro _; simp only [List.range_zero, List.foldl_nil]; exact ⟨rfl, (fun _ h => nomatch h), List.Pairwise.nil⟩
    | succ n ih =>
      intro hn
      have ⟨hmap, hmem, hpw⟩ := ih (by omega)
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      split_ifs with hbit hlt
      · refine ⟨by rw [List.map_append, List.map_singleton, hmap, sibBlock_card, hsh], ?_, ?_⟩
        · intro B hB; rcases List.mem_append.mp hB with h1 | h2
          · obtain ⟨d, hd, rfl⟩ := hmem B h1; exact ⟨d, by omega, rfl⟩
          · rw [List.mem_singleton] at h2; exact ⟨⟨n, hlt⟩, by dsimp only; omega, h2⟩
        · rw [List.pairwise_append]; refine ⟨hpw, List.pairwise_singleton _ _, fun B1 h1 B2 h2 => ?_⟩
          rw [List.mem_singleton] at h2; subst h2
          obtain ⟨d1, hd1, rfl⟩ := hmem B1 h1
          exact sibBlock_disjoint_same_side l1 d1 ⟨n, hlt⟩ (fun heq => by have := congrArg Fin.val heq; dsimp at this; omega)
      · omega
      · exact ⟨hmap, fun B hB => let ⟨d, hd, h⟩ := hmem B hB; ⟨d, by omega, h⟩, hpw⟩
  have hfold_s : ∀ (l : Fin 16) (M : Nat) (n : Nat) (hn : n ≤ 3 - ds.val),
      let r := (List.range n).foldl (fun acc k =>
        let d := ds.val + 1 + k
        if ((M >>> d) &&& 1) == 1 then
          if h : d < 4 then acc ++ [sibBlockFinset l ⟨d, h⟩] else acc
        else acc) []
      let c := (List.range n).foldl (fun acc k =>
        let d := ds.val + 1 + k
        if ((M >>> d) &&& 1) == 1 then acc ++ [1 <<< (3 - d)] else acc) []
      r.map Finset.card = c ∧
      (∀ B ∈ r, ∃ d : Fin 4, ds.val < d.val ∧ d.val < ds.val + 1 + n ∧ B = sibBlockFinset l d) ∧
      r.Pairwise Disjoint := by
    intro l M n; induction n with
    | zero => intro _; simp only [List.range_zero, List.foldl_nil]; exact ⟨rfl, (fun _ h => nomatch h), List.Pairwise.nil⟩
    | succ n ih =>
      intro hn
      have ⟨hmap, hmem, hpw⟩ := ih (by omega)
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      split_ifs with hbit hlt
      · refine ⟨by rw [List.map_append, List.map_singleton, hmap, sibBlock_card, hsh], ?_, ?_⟩
        · intro B hB; rcases List.mem_append.mp hB with h1 | h2
          · obtain ⟨d, hd1, hd2, rfl⟩ := hmem B h1; exact ⟨d, hd1, by omega, rfl⟩
          · rw [List.mem_singleton] at h2; exact ⟨⟨ds.val + 1 + n, hlt⟩, by dsimp only; omega, by dsimp only; omega, h2⟩
        · rw [List.pairwise_append]; refine ⟨hpw, List.pairwise_singleton _ _, fun B1 h1 B2 h2 => ?_⟩
          rw [List.mem_singleton] at h2; subst h2
          obtain ⟨d1, _, hd2, rfl⟩ := hmem B1 h1
          exact sibBlock_disjoint_same_side l d1 ⟨ds.val + 1 + n, hlt⟩ (fun heq => by have := congrArg Fin.val heq; dsimp at this; omega)
      · omega
      · exact ⟨hmap, fun B hB => let ⟨d, h1, h2, h⟩ := hmem B hB; ⟨d, h1, by omega, h⟩, hpw⟩
  obtain ⟨hb0_map, hb0_mem, hb0_pw⟩ := hfold_b0 ds.val le_rfl
  obtain ⟨hs1_map, hs1_mem, hs1_pw⟩ := hfold_s l1 M1 (3 - ds.val) le_rfl
  obtain ⟨hs2_map, hs2_mem, hs2_pw⟩ := hfold_s l2 M2 (3 - ds.val) le_rfl
  dsimp only [reqBlocks]
  set b0 := (List.range ds.val).foldl (fun acc d =>
    if (((M1 >>> d) &&& 1) == 1) || (((M2 >>> d) &&& 1) == 1) then
      if h : d < 4 then acc ++ [sibBlockFinset l1 ⟨d, h⟩] else acc
    else acc) []
  set s1 := (List.range (3 - ds.val)).foldl (fun acc k =>
    let d := ds.val + 1 + k
    if ((M1 >>> d) &&& 1) == 1 then
      if h : d < 4 then acc ++ [sibBlockFinset l1 ⟨d, h⟩] else acc
    else acc) []
  set s2 := (List.range (3 - ds.val)).foldl (fun acc k =>
    let d := ds.val + 1 + k
    if ((M2 >>> d) &&& 1) == 1 then
      if h : d < 4 then acc ++ [sibBlockFinset l2 ⟨d, h⟩] else acc
    else acc) []
  set b1 := if !s1.isEmpty then s1
    else if (((M2 >>> ds.val) &&& 1) == 1) && a1z && (1 <<< (3 - ds.val)) > 1 then [sibBlockFinset l2 ds \ {l1}] else []
  set b2 := if !s2.isEmpty then s2
    else if (((M1 >>> ds.val) &&& 1) == 1) && a2z && (1 <<< (3 - ds.val)) > 1 then [sibBlockFinset l1 ds \ {l2}] else []
  have hb1_pw : b1.Pairwise Disjoint := by
    dsimp only [b1]; split_ifs
    · exact hs1_pw
    · exact List.pairwise_singleton _ _
    · exact List.Pairwise.nil
  have hb2_pw : b2.Pairwise Disjoint := by
    dsimp only [b2]; split_ifs
    · exact hs2_pw
    · exact List.pairwise_singleton _ _
    · exact List.Pairwise.nil
  have hb1_mem : ∀ B ∈ b1, (∃ d : Fin 4, ds.val < d.val ∧ B = sibBlockFinset l1 d) ∨ B = sibBlockFinset l2 ds \ {l1} := by
    intro B hB; dsimp only [b1] at hB; split_ifs at hB
    · obtain ⟨d, hd, _, rfl⟩ := hs1_mem B hB; exact Or.inl ⟨d, hd, rfl⟩
    · rw [List.mem_singleton] at hB; exact Or.inr hB
    · cases hB
  have hb2_mem : ∀ B ∈ b2, (∃ d : Fin 4, ds.val < d.val ∧ B = sibBlockFinset l2 d) ∨ B = sibBlockFinset l1 ds \ {l2} := by
    intro B hB; dsimp only [b2] at hB; split_ifs at hB
    · obtain ⟨d, hd, _, rfl⟩ := hs2_mem B hB; exact Or.inl ⟨d, hd, rfl⟩
    · rw [List.mem_singleton] at hB; exact Or.inr hB
    · cases hB
  have hpw_all : (b0 ++ b1 ++ b2).Pairwise Disjoint := by
    rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨hb0_pw, hb1_pw, fun B0 h0 B1 h1 => ?_⟩, hb2_pw, fun B01 h01 B2 h2 => ?_⟩
    · obtain ⟨d0, hd0, rfl⟩ := hb0_mem B0 h0
      rcases hb1_mem B1 h1 with ⟨d1, hd1, rfl⟩ | rfl
      · exact (sibBlock_disjoint_lt_gt l1 l2 ds d0 d1 hds hd0 hd1).1
      · exact (sibBlock_disjoint_lt_gt l1 l2 ds d0 f43 hds hd0 (by
          have : ds.val < 3 := by
            dsimp only [b1] at h1; split_ifs at h1 with hc1 hc2
            · obtain ⟨d', hd', _, _⟩ := hs1_mem _ h1; omega
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
              have := hc2.2; fin_cases ds <;> simp at this ⊢
            · cases h1
          exact this)).2.2.2
    · rcases List.mem_append.mp h01 with h0 | h1
      · obtain ⟨d0, hd0, rfl⟩ := hb0_mem B01 h0
        rcases hb2_mem B2 h2 with ⟨d2, hd2, rfl⟩ | rfl
        · exact (sibBlock_disjoint_lt_gt l1 l2 ds d0 d2 hds hd0 hd2).2.1
        · exact (sibBlock_disjoint_lt_gt l1 l2 ds d0 f43 hds hd0 (by
            have : ds.val < 3 := by
              dsimp only [b2] at h2; split_ifs at h2 with hc1 hc2
              · obtain ⟨d', hd', _, _⟩ := hs2_mem _ h2; omega
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
                have := hc2.2; rw [hsh] at this; have hds4 := ds.isLt
                by_contra hge; have h3 : 3 - ds.val = 0 := by omega
                rw [h3] at this; omega
              · cases h2
            exact this)).2.2.1
      · rcases hb1_mem B01 h1 with ⟨d1, hd1, rfl⟩ | rfl
        · rcases hb2_mem B2 h2 with ⟨d2, hd2, rfl⟩ | rfl
          · exact (sibBlock_disjoint_sides l1 l2 ds d1 d2 hds hd1 hd2).1
          · exact (sibBlock_disjoint_sides l1 l2 ds d1 d1 hds hd1 hd1).2.1
        · rcases hb2_mem B2 h2 with ⟨d2, hd2, rfl⟩ | rfl
          · exact (sibBlock_disjoint_sides l1 l2 ds d2 d2 hds hd2 hd2).2.2.1.symm
          · have hlt3 : ds.val < 3 := by
              dsimp only [b1] at h1; split_ifs at h1 with hc1 hc2
              · obtain ⟨d', hd', _, _⟩ := hs1_mem _ h1; omega
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
                have := hc2.2; rw [hsh] at this; have hds4 := ds.isLt
                by_contra hge; have h3 : 3 - ds.val = 0 := by omega
                rw [h3] at this; omega
              · cases h1
            exact (sibBlock_disjoint_sides l1 l2 ds f43 f43 hds hlt3 hlt3).2.2.2.symm
  have hsub_all : ∀ B ∈ b0 ++ b1 ++ b2, B ⊆ other2Finset l1 l2 ∧ B.card ≤ 8 := by
    intro B hB
    have hpow8 (k : Nat) (hk : k ≤ 3) : 2 ^ k ≤ 8 := by interval_cases k <;> decide
    rcases List.mem_append.mp hB with h01 | h2
    · rcases List.mem_append.mp h01 with h0 | h1
      · obtain ⟨d, hd, rfl⟩ := hb0_mem B h0
        refine ⟨fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          sibBlock_ne_disj_l2 l1 l2 x ds d hds (fun heq => by rw [heq] at hd; omega) (Finset.mem_filter.mp hx).2⟩,
          by rw [sibBlock_card]; exact hpow8 _ (by omega)⟩
      · rcases hb1_mem B h1 with ⟨d, hd, rfl⟩ | rfl
        · refine ⟨fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            sibBlock_ne_disj_l2 l1 l2 x ds d hds (fun heq => by rw [heq] at hd; omega) (Finset.mem_filter.mp hx).2⟩,
            by rw [sibBlock_card]; exact hpow8 _ (by omega)⟩
        · refine ⟨fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            let h := sibBlock_sub_other2_sdiff l2 l1 x ds ((inSibBlock_symm ds l1 l2).mp hds) hx; ⟨h.2, h.1⟩⟩,
            by rw [sibBlock_sdiff_card l2 l1 ds ((inSibBlock_symm ds l1 l2).mp hds)]; have := hpow8 (3 - ds.val) (by omega); omega⟩
    · rcases hb2_mem B h2 with ⟨d, hd, rfl⟩ | rfl
      · refine ⟨fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          let h := sibBlock_ne_disj_l2 l2 l1 x ds d ((inSibBlock_symm ds l1 l2).mp hds)
            (fun heq => by rw [heq] at hd; omega) (Finset.mem_filter.mp hx).2; ⟨h.2, h.1⟩⟩,
          by rw [sibBlock_card]; exact hpow8 _ (by omega)⟩
      · refine ⟨fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, sibBlock_sub_other2_sdiff l1 l2 x ds hds hx⟩,
          by rw [sibBlock_sdiff_card l1 l2 ds hds]; have := hpow8 (3 - ds.val) (by omega); omega⟩
  refine ⟨hpw_all, hsub_all, fun blks hblks => ?_⟩
  unfold blksOf at hblks
  by_cases hnone : (ds.val == 3 && ((((M1 >>> 3) &&& 1) == 1 && a2z) || (((M2 >>> 3) &&& 1) == 1 && a1z))) = true
  · rw [if_pos hnone] at hblks; cases hblks
  · rw [if_neg hnone] at hblks
    injection hblks with hblks; subst hblks
    rw [List.map_append, List.map_append, hb0_map]
    congr 1
    · congr 1
      dsimp only [b1]
      have hempty : s1.isEmpty = (s1.map Finset.card).isEmpty := by cases s1 <;> rfl
      rw [← hs1_map, ← hempty]
      split_ifs
      · rfl
      · rw [List.map_singleton, sibBlock_sdiff_card l2 l1 ds ((inSibBlock_symm ds l1 l2).mp hds), hsh]
      · rfl
    · dsimp only [b2]
      have hempty : s2.isEmpty = (s2.map Finset.card).isEmpty := by cases s2 <;> rfl
      rw [← hs2_map, ← hempty]
      split_ifs
      · rfl
      · rw [List.map_singleton, sibBlock_sdiff_card l1 l2 ds hds, hsh]
      · rfl

theorem card_freshFail_eq_pUFailCnt {U : Type} [Fintype U] (hu : Fintype.card U ≤ Q_PAIR)
    (l1 l2 : Fin 16) (ds : Fin 4) (hds : inSibBlock ds l1 l2)
    (mu m1h m2h : Nat) (hmu : mu < 1 <<< ds.val) (hm1 : m1h < 1 <<< (4 - ds.val))
    (hm2 : m2h < 1 <<< (4 - ds.val)) (a1z a2z : Bool) :
    (Finset.univ.filter fun gu : U → {x : Fin 16 // x ≠ l1 ∧ x ≠ l2} =>
      (∀ d ∈ finsetOfMask (n := ds.val) mu,
        ¬ ∀ x : Fin 16, inSibBlock ⟨d.val, by omega⟩ l1 x → ∃ i : U, (gu i).val = x) ∧
      (∀ k ∈ finsetOfMask (n := 4 - ds.val) m1h,
        ¬ ∀ x : Fin 16, inSibBlock ⟨ds.val + k.val, by omega⟩ l1 x →
            (a2z = true ∧ x = l2) ∨ ∃ i : U, (gu i).val = x) ∧
      (∀ k ∈ finsetOfMask (n := 4 - ds.val) m2h,
        ¬ ∀ x : Fin 16, inSibBlock ⟨ds.val + k.val, by omega⟩ l2 x →
            (a1z = true ∧ x = l1) ∨ ∃ i : U, (gu i).val = x)).card =
    pUFailCnt ds.val (mu ||| (m1h <<< ds.val)) (m2h <<< ds.val) a1z a2z (Fintype.card U) := by
  set M1 := mu ||| (m1h <<< ds.val)
  set M2 := m2h <<< ds.val
  have hbits := bit_or_shift_lt ds ⟨mu, hmu⟩ ⟨m1h, hm1⟩ ⟨m2h, hm2⟩
  have hM1lt : M1 < 16 := (hbits f40).1
  have hM2lt : M2 < 16 := (hbits f40).2.1
  have hidx_spec := blksIdx_spec ds.val M1 M2 ds.isLt hM1lt hM2lt a1z a2z
  cases hopt : blksOf ds.val M1 M2 a1z a2z with
  | none =>
    have hoptS : blksOfSorted ds.val M1 M2 a1z a2z = none := by simp [blksOfSorted, hopt]
    rw [hoptS] at hidx_spec
    unfold pUFailCnt; rw [hidx_spec, if_neg (by omega)]
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro gu hgu
    have ⟨_, h1, h2⟩ := (Finset.mem_filter.mp hgu).2
    unfold blksOf at hopt
    by_cases hcond : (ds.val == 3 && ((((M1 >>> 3) &&& 1) == 1 && a2z) || (((M2 >>> 3) &&& 1) == 1 && a1z))) = true
    · rw [if_pos hcond] at hopt
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hcond
      have hds3 : ds = f43 := Fin.ext hcond.1
      subst hds3
      have h0lt : 0 < 4 - f43.val := by omega
      rcases hcond.2 with ⟨hm1_3, ha2⟩ | ⟨hm2_3, ha1⟩
      · have hmem : (⟨0, h0lt⟩ : Fin (4 - f43.val)) ∈ finsetOfMask m1h := by
          rw [mem_finsetOfMask]
          have hb := ((hbits f43).2.2.2 le_rfl).1
          rw [show f43.val - f43.val = 0 by rfl] at hb
          rw [← hb]; exact beq_iff_eq.mpr hm1_3
        apply h1 ⟨0, h0lt⟩ hmem
        intro x hx; left; exact ⟨ha2, (sibBlock_3_unique l1 l2 x hds).mp hx⟩
      · have hmem : (⟨0, h0lt⟩ : Fin (4 - f43.val)) ∈ finsetOfMask m2h := by
          rw [mem_finsetOfMask]
          have hb := ((hbits f43).2.2.2 le_rfl).2
          rw [show f43.val - f43.val = 0 by rfl] at hb
          rw [← hb]; exact beq_iff_eq.mpr hm2_3
        apply h2 ⟨0, h0lt⟩ hmem
        intro x hx; left; exact ⟨ha1, (sibBlock_3_unique l2 l1 x ((inSibBlock_symm f43 l1 l2).mp hds)).mp hx⟩
    · rw [if_neg hcond] at hopt; cases hopt
  | some blks =>
    have hoptS : blksOfSorted ds.val M1 M2 a1z a2z = some (sortNatList blks) := by
      simp [blksOfSorted, hopt]
    rw [hoptS] at hidx_spec
    obtain ⟨hidx_lt, hblks_eq⟩ := hidx_spec
    unfold pUFailCnt; rw [if_pos hidx_lt, pUFailTbl_eq, splitListGet_eq,
      listGet_map [] [] buildPUFailRow pUFailBlks (by rw [pUFailBlks_len]; exact hidx_lt),
      ← splitListGet_eq, hblks_eq, buildPUFailRow_sortNatList, buildPUFailRow_eq_from]
    obtain ⟨hpw, hsub, hmap⟩ := reqBlocks_props l1 l2 ds hds M1 M2 a1z a2z
    rw [← hmap blks hopt]
    have hΩcard : (other2Finset l1 l2).card = 14 := by
      have h1 := other2_card_cert ⟨(l1, l2), ne_of_inSibBlock ds l1 l2 hds |>.symm⟩
      rw [← h1, ← Fintype.card_coe (other2Finset l1 l2)]
      exact Fintype.card_congr
        { toFun := fun x => ⟨x.val, (Finset.mem_filter.mp x.property).2⟩
          invFun := fun x => ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [← hΩcard, ← card_nonSurj_disjoint (other2Finset l1 l2) (reqBlocks l1 l2 ds M1 M2 a1z a2z) hpw hsub U hu]
    -- Bijection between `{x // x ≠ l1 ∧ x ≠ l2}` and `{x // x ∈ other2Finset l1 l2}`
    let eΩ : {x : Fin 16 // x ≠ l1 ∧ x ≠ l2} ≃ {x : Fin 16 // x ∈ other2Finset l1 l2} :=
      { toFun := fun x => ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩
        invFun := fun x => ⟨x.val, (Finset.mem_filter.mp x.property).2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    refine Finset.card_bij (fun gu _ => eΩ ∘ gu) ?_ ?_ ?_
    · -- Forward: failing the 3 conditions implies failing every B ∈ reqBlocks
      intro gu hgu
      have ⟨h0, h1, h2⟩ := (Finset.mem_filter.mp hgu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun B hB hcov => ?_⟩
      -- Helper to inspect mem of foldl lists
      have hmem_b0 : ∀ (n : Nat),
          B ∈ (List.range n).foldl (fun acc d =>
            if (((M1 >>> d) &&& 1) == 1) || (((M2 >>> d) &&& 1) == 1) then
              if h : d < 4 then acc ++ [sibBlockFinset l1 ⟨d, h⟩] else acc
            else acc) [] →
          ∃ d : Fin 4, d.val < n ∧ ((((M1 >>> d.val) &&& 1) == 1) || (((M2 >>> d.val) &&& 1) == 1)) = true ∧
            B = sibBlockFinset l1 d := by
        intro n; induction n with
        | zero => intro h; cases h
        | succ n ihn =>
          simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          split_ifs with hc hlt
          · intro h; rcases List.mem_append.mp h with h' | h'
            · obtain ⟨d, hd, hb, rfl⟩ := ihn h'; exact ⟨d, by omega, hb, rfl⟩
            · rw [List.mem_singleton] at h'; exact ⟨⟨n, hlt⟩, by dsimp only; omega, hc, h'⟩
          · intro h; obtain ⟨d, hd, hb, rfl⟩ := ihn h; exact ⟨d, by omega, hb, rfl⟩
          · intro h; obtain ⟨d, hd, hb, rfl⟩ := ihn h; exact ⟨d, by omega, hb, rfl⟩
      have hmem_s : ∀ (l : Fin 16) (M : Nat) (n : Nat),
          B ∈ (List.range n).foldl (fun acc k =>
            let d := ds.val + 1 + k
            if ((M >>> d) &&& 1) == 1 then
              if h : d < 4 then acc ++ [sibBlockFinset l ⟨d, h⟩] else acc
            else acc) [] →
          ∃ d : Fin 4, ds.val < d.val ∧ (((M >>> d.val) &&& 1) == 1) = true ∧ B = sibBlockFinset l d := by
        intro l M n; induction n with
        | zero => intro h; cases h
        | succ n ihn =>
          simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          split_ifs with hc hlt
          · intro h; rcases List.mem_append.mp h with h' | h'
            · obtain ⟨d, hd, hb, rfl⟩ := ihn h'; exact ⟨d, hd, hb, rfl⟩
            · rw [List.mem_singleton] at h'; exact ⟨⟨ds.val + 1 + n, hlt⟩, by dsimp only; omega, hc, h'⟩
          · intro h; exact ihn h
          · intro h; exact ihn h
      unfold reqBlocks at hB
      rcases List.mem_append.mp hB with hB01 | hB2
      · rcases List.mem_append.mp hB01 with hB0 | hB1
        · obtain ⟨d, hd, hbit, rfl⟩ := hmem_b0 ds.val hB0
          have hmem : (⟨d.val, hd⟩ : Fin ds.val) ∈ finsetOfMask mu := by
            rw [mem_finsetOfMask]; rw [← (hbits d).2.2.1 hd]; exact hbit
          exact h0 ⟨d.val, hd⟩ hmem (fun x hx => hcov x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩))
        · split_ifs at hB1 with hs1ne hds2
          · obtain ⟨d, hd, hbit, rfl⟩ := hmem_s l1 M1 (3 - ds.val) hB1
            have hmem : (⟨d.val - ds.val, by omega⟩ : Fin (4 - ds.val)) ∈ finsetOfMask m1h := by
              rw [mem_finsetOfMask]; rw [← ((hbits d).2.2.2 (by omega)).1]; exact hbit
            apply h1 ⟨d.val - ds.val, by omega⟩ hmem
            intro x hx; right
            have hx' : inSibBlock d l1 x := by
              have : (⟨ds.val + (d.val - ds.val), by omega⟩ : Fin 4) = d := Fin.ext (by dsimp only; omega)
              rwa [this] at hx
            exact hcov x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩)
          · rw [List.mem_singleton] at hB1; subst hB1
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hds2
            have hmem : (⟨0, by omega⟩ : Fin (4 - ds.val)) ∈ finsetOfMask m2h := by
              rw [mem_finsetOfMask]
              have hb := ((hbits ds).2.2.2 le_rfl).2
              rw [Nat.sub_self] at hb; rw [← hb]; exact hds2.1.1
            apply h2 ⟨0, by omega⟩ hmem
            intro x hx
            have hx' : inSibBlock ds l2 x := by
              have : (⟨ds.val + 0, by omega⟩ : Fin 4) = ds := Fin.ext (by dsimp only; omega)
              rwa [this] at hx
            by_cases hxl1 : x = l1
            · exact Or.inl ⟨hds2.1.2, hxl1⟩
            · exact Or.inr (hcov x (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩, by simp [hxl1]⟩))
          · cases hB1
      · split_ifs at hB2 with hs2ne hds1
        · obtain ⟨d, hd, hbit, rfl⟩ := hmem_s l2 M2 (3 - ds.val) hB2
          have hmem : (⟨d.val - ds.val, by omega⟩ : Fin (4 - ds.val)) ∈ finsetOfMask m2h := by
            rw [mem_finsetOfMask]; rw [← ((hbits d).2.2.2 (by omega)).2]; exact hbit
          apply h2 ⟨d.val - ds.val, by omega⟩ hmem
          intro x hx; right
          have hx' : inSibBlock d l2 x := by
            have : (⟨ds.val + (d.val - ds.val), by omega⟩ : Fin 4) = d := Fin.ext (by dsimp only; omega)
            rwa [this] at hx
          exact hcov x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩)
        · rw [List.mem_singleton] at hB2; subst hB2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hds1
          have hmem : (⟨0, by omega⟩ : Fin (4 - ds.val)) ∈ finsetOfMask m1h := by
            rw [mem_finsetOfMask]
            have hb := ((hbits ds).2.2.2 le_rfl).1
            rw [Nat.sub_self] at hb; rw [← hb]; exact hds1.1.1
          apply h1 ⟨0, by omega⟩ hmem
          intro x hx
          have hx' : inSibBlock ds l1 x := by
            have : (⟨ds.val + 0, by omega⟩ : Fin 4) = ds := Fin.ext (by dsimp only; omega)
            rwa [this] at hx
          by_cases hxl2 : x = l2
          · exact Or.inl ⟨hds1.1.2, hxl2⟩
          · exact Or.inr (hcov x (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩, by simp [hxl2]⟩))
        · cases hB2
    · intro g1 _ g2 _ heq; funext i; exact eΩ.injective (congrFun heq i)
    · -- Backward: failing every B ∈ reqBlocks implies failing the 3 conditions!
      intro g hg
      have hallB := (Finset.mem_filter.mp hg).2
      refine ⟨eΩ.symm ∘ g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, by funext i; simp⟩
      · -- Helper: membership in b0
        have hin_b0 : ∀ (n : Nat) (d : Fin 4), d.val < n →
            ((((M1 >>> d.val) &&& 1) == 1) || (((M2 >>> d.val) &&& 1) == 1)) = true →
            sibBlockFinset l1 d ∈ (List.range n).foldl (fun acc i =>
              if (((M1 >>> i) &&& 1) == 1) || (((M2 >>> i) &&& 1) == 1) then
                if h : i < 4 then acc ++ [sibBlockFinset l1 ⟨i, h⟩] else acc
              else acc) [] := by
          intro n; induction n with
          | zero => intro d hd; omega
          | succ n ihn =>
            intro d hd hb
            simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            by_cases heq : d.val = n
            · have hlt : n < 4 := by omega
              have hd_eq : (⟨n, hlt⟩ : Fin 4) = d := Fin.ext heq.symm
              rw [if_pos (heq ▸ hb), dif_pos hlt, hd_eq]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
            · split_ifs
              · exact List.mem_append_left _ (ihn d (by omega) hb)
              · exact ihn d (by omega) hb
              · exact ihn d (by omega) hb
        intro d hd hcov
        have hbit : ((((M1 >>> d.val) &&& 1) == 1) || (((M2 >>> d.val) &&& 1) == 1)) = true := by
          rw [(hbits ⟨d.val, by omega⟩).2.2.1 d.isLt]; exact (mem_finsetOfMask mu d).mp hd
        have hmem : sibBlockFinset l1 ⟨d.val, by omega⟩ ∈ reqBlocks l1 l2 ds M1 M2 a1z a2z := by
          unfold reqBlocks; exact List.mem_append_left _ (List.mem_append_left _ (hin_b0 ds.val ⟨d.val, by omega⟩ d.isLt hbit))
        exact hallB _ hmem (fun x hx => hcov x (Finset.mem_filter.mp hx).2)
      · -- Helper: membership in s1
        have hin_s1 : ∀ (n : Nat) (d : Fin 4), ds.val < d.val → d.val < ds.val + 1 + n →
            (((M1 >>> d.val) &&& 1) == 1) = true →
            sibBlockFinset l1 d ∈ (List.range n).foldl (fun acc k =>
              let i := ds.val + 1 + k
              if ((M1 >>> i) &&& 1) == 1 then
                if h : i < 4 then acc ++ [sibBlockFinset l1 ⟨i, h⟩] else acc
              else acc) [] := by
          intro n; induction n with
          | zero => intro d h1 h2; omega
          | succ n ihn =>
            intro d h1 h2 hb
            simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            by_cases heq : d.val = ds.val + 1 + n
            · have hlt : ds.val + 1 + n < 4 := by omega
              have hd_eq : (⟨ds.val + 1 + n, hlt⟩ : Fin 4) = d := Fin.ext heq.symm
              rw [if_pos (heq ▸ hb), dif_pos hlt, hd_eq]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
            · split_ifs
              · exact List.mem_append_left _ (ihn d h1 (by omega) hb)
              · exact ihn d h1 (by omega) hb
              · exact ihn d h1 (by omega) hb
        have hin_s2 : ∀ (n : Nat) (d : Fin 4), ds.val < d.val → d.val < ds.val + 1 + n →
            (((M2 >>> d.val) &&& 1) == 1) = true →
            sibBlockFinset l2 d ∈ (List.range n).foldl (fun acc k =>
              let i := ds.val + 1 + k
              if ((M2 >>> i) &&& 1) == 1 then
                if h : i < 4 then acc ++ [sibBlockFinset l2 ⟨i, h⟩] else acc
              else acc) [] := by
          intro n; induction n with
          | zero => intro d h1 h2; omega
          | succ n ihn =>
            intro d h1 h2 hb
            simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            by_cases heq : d.val = ds.val + 1 + n
            · have hlt : ds.val + 1 + n < 4 := by omega
              have hd_eq : (⟨ds.val + 1 + n, hlt⟩ : Fin 4) = d := Fin.ext heq.symm
              rw [if_pos (heq ▸ hb), dif_pos hlt, hd_eq]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
            · split_ifs
              · exact List.mem_append_left _ (ihn d h1 (by omega) hb)
              · exact ihn d h1 (by omega) hb
              · exact ihn d h1 (by omega) hb
        intro k hk hcov
        have hdk : (((M1 >>> (ds.val + k.val)) &&& 1) == 1) = true := by
          have hb := ((hbits ⟨ds.val + k.val, by omega⟩).2.2.2 (by dsimp only; omega)).1
          dsimp only at hb
          have hsub : ds.val + k.val - ds.val = k.val := by omega
          rw [hsub] at hb; rw [hb]; exact (mem_finsetOfMask m1h k).mp hk
        by_cases hk0 : k.val = 0
        · -- Depth ds on target 1!
          have hds_eq : (⟨ds.val + k.val, by omega⟩ : Fin 4) = ds := Fin.ext (by dsimp only; omega)
          by_cases ha2 : a2z = true
          · have hds_lt3 : ds.val < 3 := by
              by_contra hge
              have hds3 : ds.val = 3 := by omega
              unfold blksOf at hopt
              have hbit3 : (((M1 >>> 3) &&& 1) == 1) = true := by simpa [hds3, hk0] using hdk
              have hcond : (ds.val == 3 && ((((M1 >>> 3) &&& 1) == 1 && a2z) || (((M2 >>> 3) &&& 1) == 1 && a1z))) = true := by
                rw [hds3, ha2, hbit3]; rfl
              rw [if_pos hcond] at hopt
              cases hopt
            set s2 := (List.range (3 - ds.val)).foldl (fun acc j =>
              let i := ds.val + 1 + j
              if ((M2 >>> i) &&& 1) == 1 then
                if h : i < 4 then acc ++ [sibBlockFinset l2 ⟨i, h⟩] else acc
              else acc) []
            by_cases hs2 : s2.isEmpty = true
            · have hmem : sibBlockFinset l1 ds \ {l2} ∈ reqBlocks l1 l2 ds M1 M2 a1z a2z := by
                unfold reqBlocks
                refine List.mem_append_right _ ?_
                change sibBlockFinset l1 ds \ {l2} ∈
                  if !s2.isEmpty then s2
                  else if (((M1 >>> ds.val) &&& 1) == 1) && a2z && (1 <<< (3 - ds.val)) > 1 then
                    [sibBlockFinset l1 ds \ {l2}]
                  else []
                rw [hs2]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                have hgt1 : (1 <<< (3 - ds.val)) > 1 := by
                  rw [Nat.shiftLeft_eq]
                  have : 2 ^ 1 ≤ 2 ^ (3 - ds.val) := Nat.pow_le_pow_right (by omega) (by omega)
                  omega
                have hbit_ds : (((M1 >>> ds.val) &&& 1) == 1) = true := by simpa [hk0] using hdk
                have hif : ((((M1 >>> ds.val) &&& 1) == 1) && a2z && decide ((1 <<< (3 - ds.val)) > 1)) = true := by
                  rw [hbit_ds, ha2, decide_eq_true hgt1]; rfl
                rw [if_pos hif]; exact List.mem_singleton.mpr rfl
              apply hallB _ hmem; intro x hx
              have hx1 := Finset.mem_sdiff.mp hx
              have hxne : x ≠ l2 := by simpa using hx1.2
              rcases hcov x (by rw [hds_eq]; exact (Finset.mem_filter.mp hx1.1).2) with ⟨_, hbad⟩ | ⟨i, hi⟩
              · exact absurd hbad hxne
              · exact ⟨i, hi⟩
            · -- s2 is nonempty -> some B ∈ s2 ⊆ sibBlock l1 ds \ {l2}, already in reqBlocks!
              cases hs2_eq : s2 with
              | nil => simp [hs2_eq] at hs2
              | cons B0 Bs0 =>
                have hB0_in_s2 : B0 ∈ s2 := by rw [hs2_eq]; exact List.mem_cons_self ..
                have hB0_in_req : B0 ∈ reqBlocks l1 l2 ds M1 M2 a1z a2z := by
                  unfold reqBlocks; refine List.mem_append_right _ ?_
                  change B0 ∈ if !s2.isEmpty then s2 else _
                  rw [hs2_eq]; simp
                have hB0_sub : B0 ⊆ sibBlockFinset l1 ds \ {l2} := by
                  -- B0 is sibBlock l2 d for some d > ds, hence ⊆ biUnion = sibBlock l1 ds \ {l2}
                  have hmem_s2 : ∀ (n : Nat), B0 ∈ (List.range n).foldl (fun acc j =>
                      let i := ds.val + 1 + j
                      if ((M2 >>> i) &&& 1) == 1 then
                        if h : i < 4 then acc ++ [sibBlockFinset l2 ⟨i, h⟩] else acc
                      else acc) [] → ∃ d : Fin 4, ds.val < d.val ∧ B0 = sibBlockFinset l2 d := by
                    intro n; induction n with
                    | zero => intro h; cases h
                    | succ n ihn =>
                      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
                      split_ifs with hc hlt
                      · intro h; rcases List.mem_append.mp h with h' | h'
                        · exact ihn h'
                        · rw [List.mem_singleton] at h'; exact ⟨⟨ds.val + 1 + n, hlt⟩, by dsimp only; omega, h'⟩
                      · exact ihn
                      · exact ihn
                  obtain ⟨d, hd, rfl⟩ := hmem_s2 (3 - ds.val) hB0_in_s2
                  rw [sibBlock_ds_sdiff_eq l2 l1 ds ((inSibBlock_symm ds l1 l2).mp hds)]
                  intro x hx; exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, hx⟩
                apply hallB B0 hB0_in_req; intro x hx
                have hx' := Finset.mem_sdiff.mp (hB0_sub hx)
                have hxne : x ≠ l2 := by simpa using hx'.2
                rcases hcov x (by rw [hds_eq]; exact (Finset.mem_filter.mp hx'.1).2) with ⟨_, hbad⟩ | ⟨i, hi⟩
                · exact absurd hbad hxne
                · exact ⟨i, hi⟩
          · -- a2z = false: x = l2 is in sibBlock ds l1, cannot be hit by gu!
            rcases hcov l2 (by rw [hds_eq]; exact hds) with ⟨hbad, _⟩ | ⟨i, hi⟩
            · exact absurd hbad ha2
            · exact (Finset.mem_filter.mp (g i).property).2.2 hi
        · -- k.val > 0 -> depth d > ds in s1!
          have hdgt : ds.val < (⟨ds.val + k.val, by omega⟩ : Fin 4).val := by dsimp only; omega
          have hmem_s1 : sibBlockFinset l1 ⟨ds.val + k.val, by omega⟩ ∈
              (List.range (3 - ds.val)).foldl (fun acc j =>
                let i := ds.val + 1 + j
                if ((M1 >>> i) &&& 1) == 1 then
                  if h : i < 4 then acc ++ [sibBlockFinset l1 ⟨i, h⟩] else acc
                else acc) [] :=
            hin_s1 (3 - ds.val) ⟨ds.val + k.val, by omega⟩ hdgt (by omega) hdk
          have hmem_req : sibBlockFinset l1 ⟨ds.val + k.val, by omega⟩ ∈ reqBlocks l1 l2 ds M1 M2 a1z a2z := by
            unfold reqBlocks; refine List.mem_append_left _ (List.mem_append_right _ ?_)
            have hne : ((List.range (3 - ds.val)).foldl (fun acc j =>
                let i := ds.val + 1 + j
                if ((M1 >>> i) &&& 1) == 1 then
                  if h : i < 4 then acc ++ [sibBlockFinset l1 ⟨i, h⟩] else acc
                else acc) []).isEmpty = false := by
              cases h : (List.range (3 - ds.val)).foldl _ [] with
              | nil => rw [h] at hmem_s1; cases hmem_s1
              | cons _ _ => rfl
            rw [hne]; simpa using hmem_s1
          apply hallB _ hmem_req; intro x hx
          have hxne := (sibBlock_ne_disj_l2 l1 l2 x ds ⟨ds.val + k.val, by omega⟩ hds
            (fun heq => by have := congrArg Fin.val heq; dsimp at this; omega) (Finset.mem_filter.mp hx).2).2
          rcases hcov x (Finset.mem_filter.mp hx).2 with ⟨_, hbad⟩ | ⟨i, hi⟩
          · exact absurd hbad hxne
          · exact ⟨i, hi⟩
      · -- Symmetric for target 2 (m2h)
        have hin_s2 : ∀ (n : Nat) (d : Fin 4), ds.val < d.val → d.val < ds.val + 1 + n →
            (((M2 >>> d.val) &&& 1) == 1) = true →
            sibBlockFinset l2 d ∈ (List.range n).foldl (fun acc k =>
              let i := ds.val + 1 + k
              if ((M2 >>> i) &&& 1) == 1 then
                if h : i < 4 then acc ++ [sibBlockFinset l2 ⟨i, h⟩] else acc
              else acc) [] := by
          intro n; induction n with
          | zero => intro d h1 h2; omega
          | succ n ihn =>
            intro d h1 h2 hb
            simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            by_cases heq : d.val = ds.val + 1 + n
            · have hlt : ds.val + 1 + n < 4 := by omega
              have hd_eq : (⟨ds.val + 1 + n, hlt⟩ : Fin 4) = d := Fin.ext heq.symm
              rw [if_pos (heq ▸ hb), dif_pos hlt, hd_eq]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
            · split_ifs
              · exact List.mem_append_left _ (ihn d h1 (by omega) hb)
              · exact ihn d h1 (by omega) hb
              · exact ihn d h1 (by omega) hb
        intro k hk hcov
        have hdk : (((M2 >>> (ds.val + k.val)) &&& 1) == 1) = true := by
          have hb := ((hbits ⟨ds.val + k.val, by omega⟩).2.2.2 (by dsimp only; omega)).2
          dsimp only at hb
          have hsub : ds.val + k.val - ds.val = k.val := by omega
          rw [hsub] at hb; rw [hb]; exact (mem_finsetOfMask m2h k).mp hk
        by_cases hk0 : k.val = 0
        · have hds_eq : (⟨ds.val + k.val, by omega⟩ : Fin 4) = ds := Fin.ext (by dsimp only; omega)
          by_cases ha1 : a1z = true
          · have hds_lt3 : ds.val < 3 := by
              by_contra hge
              have hds3 : ds.val = 3 := by omega
              unfold blksOf at hopt
              have hbit3 : (((M2 >>> 3) &&& 1) == 1) = true := by simpa [hds3, hk0] using hdk
              have hcond : (ds.val == 3 && ((((M1 >>> 3) &&& 1) == 1 && a2z) || (((M2 >>> 3) &&& 1) == 1 && a1z))) = true := by
                rw [hds3, ha1, hbit3]; simp
              rw [if_pos hcond] at hopt
              cases hopt
            set s1 := (List.range (3 - ds.val)).foldl (fun acc j =>
              let i := ds.val + 1 + j
              if ((M1 >>> i) &&& 1) == 1 then
                if h : i < 4 then acc ++ [sibBlockFinset l1 ⟨i, h⟩] else acc
              else acc) []
            by_cases hs1 : s1.isEmpty = true
            · have hmem : sibBlockFinset l2 ds \ {l1} ∈ reqBlocks l1 l2 ds M1 M2 a1z a2z := by
                unfold reqBlocks
                refine List.mem_append_left _ (List.mem_append_right _ ?_)
                change sibBlockFinset l2 ds \ {l1} ∈
                  if !s1.isEmpty then s1
                  else if (((M2 >>> ds.val) &&& 1) == 1) && a1z && (1 <<< (3 - ds.val)) > 1 then
                    [sibBlockFinset l2 ds \ {l1}]
                  else []
                rw [hs1]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                have hgt1 : (1 <<< (3 - ds.val)) > 1 := by
                  rw [Nat.shiftLeft_eq]
                  have : 2 ^ 1 ≤ 2 ^ (3 - ds.val) := Nat.pow_le_pow_right (by omega) (by omega)
                  omega
                have hbit_ds : (((M2 >>> ds.val) &&& 1) == 1) = true := by simpa [hk0] using hdk
                have hif : ((((M2 >>> ds.val) &&& 1) == 1) && a1z && decide ((1 <<< (3 - ds.val)) > 1)) = true := by
                  rw [hbit_ds, ha1, decide_eq_true hgt1]; rfl
                rw [if_pos hif]; exact List.mem_singleton.mpr rfl
              apply hallB _ hmem; intro x hx
              have hx1 := Finset.mem_sdiff.mp hx
              have hxne : x ≠ l1 := by simpa using hx1.2
              rcases hcov x (by rw [hds_eq]; exact (Finset.mem_filter.mp hx1.1).2) with ⟨_, hbad⟩ | ⟨i, hi⟩
              · exact absurd hbad hxne
              · exact ⟨i, hi⟩
            · cases hs1_eq : s1 with
              | nil => simp [hs1_eq] at hs1
              | cons B0 Bs0 =>
                have hB0_in_s1 : B0 ∈ s1 := by rw [hs1_eq]; exact List.mem_cons_self ..
                have hB0_in_req : B0 ∈ reqBlocks l1 l2 ds M1 M2 a1z a2z := by
                  unfold reqBlocks; refine List.mem_append_left _ (List.mem_append_right _ ?_)
                  change B0 ∈ if !s1.isEmpty then s1 else _
                  rw [hs1_eq]; simp
                have hB0_sub : B0 ⊆ sibBlockFinset l2 ds \ {l1} := by
                  have hmem_s1 : ∀ (n : Nat), B0 ∈ (List.range n).foldl (fun acc j =>
                      let i := ds.val + 1 + j
                      if ((M1 >>> i) &&& 1) == 1 then
                        if h : i < 4 then acc ++ [sibBlockFinset l1 ⟨i, h⟩] else acc
                      else acc) [] → ∃ d : Fin 4, ds.val < d.val ∧ B0 = sibBlockFinset l1 d := by
                    intro n; induction n with
                    | zero => intro h; cases h
                    | succ n ihn =>
                      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
                      split_ifs with hc hlt
                      · intro h; rcases List.mem_append.mp h with h' | h'
                        · exact ihn h'
                        · rw [List.mem_singleton] at h'; exact ⟨⟨ds.val + 1 + n, hlt⟩, by dsimp only; omega, h'⟩
                      · exact ihn
                      · exact ihn
                  obtain ⟨d, hd, rfl⟩ := hmem_s1 (3 - ds.val) hB0_in_s1
                  rw [sibBlock_ds_sdiff_eq l1 l2 ds hds]
                  intro x hx; exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, hx⟩
                apply hallB B0 hB0_in_req; intro x hx
                have hx' := Finset.mem_sdiff.mp (hB0_sub hx)
                have hxne : x ≠ l1 := by simpa using hx'.2
                rcases hcov x (by rw [hds_eq]; exact (Finset.mem_filter.mp hx'.1).2) with ⟨_, hbad⟩ | ⟨i, hi⟩
                · exact absurd hbad hxne
                · exact ⟨i, hi⟩
          · rcases hcov l1 (by rw [hds_eq]; exact (inSibBlock_symm ds l1 l2).mp hds) with ⟨hbad, _⟩ | ⟨i, hi⟩
            · exact absurd hbad ha1
            · exact (Finset.mem_filter.mp (g i).property).2.1 hi
        · have hdgt : ds.val < (⟨ds.val + k.val, by omega⟩ : Fin 4).val := by dsimp only; omega
          have hmem_s2 : sibBlockFinset l2 ⟨ds.val + k.val, by omega⟩ ∈
              (List.range (3 - ds.val)).foldl (fun acc j =>
                let i := ds.val + 1 + j
                if ((M2 >>> i) &&& 1) == 1 then
                  if h : i < 4 then acc ++ [sibBlockFinset l2 ⟨i, h⟩] else acc
                else acc) [] :=
            hin_s2 (3 - ds.val) ⟨ds.val + k.val, by omega⟩ hdgt (by omega) hdk
          have hmem_req : sibBlockFinset l2 ⟨ds.val + k.val, by omega⟩ ∈ reqBlocks l1 l2 ds M1 M2 a1z a2z := by
            unfold reqBlocks; refine List.mem_append_right _ ?_
            have hne : ((List.range (3 - ds.val)).foldl (fun acc j =>
                let i := ds.val + 1 + j
                if ((M2 >>> i) &&& 1) == 1 then
                  if h : i < 4 then acc ++ [sibBlockFinset l2 ⟨i, h⟩] else acc
                else acc) []).isEmpty = false := by
              cases h : (List.range (3 - ds.val)).foldl _ [] with
              | nil => rw [h] at hmem_s2; cases hmem_s2
              | cons _ _ => rfl
            rw [hne]; simpa using hmem_s2
          apply hallB _ hmem_req; intro x hx
          have hxne := (sibBlock_ne_disj_l2 l2 l1 x ds ⟨ds.val + k.val, by omega⟩ ((inSibBlock_symm ds l1 l2).mp hds)
            (fun heq => by have := congrArg Fin.val heq; dsimp at this; omega) (Finset.mem_filter.mp hx).2).2
          rcases hcov x (Finset.mem_filter.mp hx).2 with ⟨_, hbad⟩ | ⟨i, hi⟩
          · exact absurd hbad hxne
          · exact ⟨i, hi⟩

/-! #### 3b. General Trinomial, Binomial Convolution & Möbius-on-`max` Lemmas -/

theorem trinomial_pow (c0 D1 D2 o : Nat) :
    (c0 + D1 + D2) ^ o =
      ∑ k0 ∈ Finset.range (o + 1), o.choose k0 * c0 ^ k0 *
        ∑ k1 ∈ Finset.range (o - k0 + 1), (o - k0).choose k1 * D1 ^ k1 * D2 ^ (o - k0 - k1) := by
  have h1 : c0 + D1 + D2 = (D1 + D2) + c0 := by omega
  rw [h1, add_pow]
  simp only [Nat.cast_id]
  have hswap : ∑ m ∈ Finset.range (o + 1), (D1 + D2) ^ m * c0 ^ (o - m) * o.choose m =
      ∑ k0 ∈ Finset.range (o + 1), o.choose k0 * c0 ^ k0 * (D1 + D2) ^ (o - k0) := by
    refine Finset.sum_bij (fun m _ => o - m) ?_ ?_ ?_ ?_
    · intro m hm; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega)
    · intro a ha b hb h; have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
    · intro k0 hk0; have := Finset.mem_range.mp hk0; exact ⟨o - k0, Finset.mem_range.mpr (by omega), by omega⟩
    · intro m hm
      have hmo : m ≤ o := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [show o - (o - m) = m by omega, Nat.choose_symm hmo]; ring
  rw [hswap]
  refine Finset.sum_congr rfl fun k0 hk0 => ?_
  congr 1
  rw [add_pow]; simp only [Nat.cast_id]
  refine Finset.sum_congr rfl fun k1 _ => by ring

theorem scalePows_len (wt base n : Nat) : (scalePows wt base n).length = n + 1 := by
  induction n generalizing wt with
  | zero => rfl
  | succ n ih => simp [scalePows, ih]

theorem scalePows_getN (wt base n k : Nat) (hk : k ≤ n) :
    PairDPKSplitData.listGetN (scalePows wt base n) k = wt * base ^ k := by
  induction n generalizing wt k with
  | zero =>
    have : k = 0 := by omega
    subst this; simp [scalePows, PairDPKSplitData.listGetN]
  | succ n ih =>
    cases k with
    | zero => simp [scalePows, PairDPKSplitData.listGetN]
    | succ k' =>
      simp only [scalePows, PairDPKSplitData.listGetN]
      rw [ih (wt * base) k' (by omega), pow_succ']; ring

theorem addScalePows_len (wt base : Nat) (acc : List Nat) :
    (addScalePows wt base acc).length = acc.length := by
  induction acc generalizing wt with
  | nil => rfl
  | cons a as ih => simp [addScalePows, ih]

theorem addScalePows_getN (wt base : Nat) (acc : List Nat) {k : Nat} (hk : k < acc.length) :
    PairDPKSplitData.listGetN (addScalePows wt base acc) k =
      PairDPKSplitData.listGetN acc k + wt * base ^ k := by
  induction acc generalizing wt k with
  | nil => simp at hk
  | cons a as ih =>
    cases k with
    | zero => simp [addScalePows, PairDPKSplitData.listGetN]
    | succ k' =>
      simp only [addScalePows, PairDPKSplitData.listGetN]
      rw [ih (wt * base) (Nat.lt_of_succ_lt_succ hk), pow_succ']; ring

theorem addVecN_len (a b : List Nat) (h : a.length = b.length) :
    (addVecN a b).length = a.length := by
  induction a generalizing b with
  | nil => simp [addVecN]
  | cons x xs ih => cases b with | nil => simp at h | cons y ys => simp [addVecN, ih ys (by simp at h; exact h)]

theorem addVecN_getN (a b : List Nat) (h : a.length = b.length) {k : Nat} (hk : k < a.length) :
    PairDPKSplitData.listGetN (addVecN a b) k =
      PairDPKSplitData.listGetN a k + PairDPKSplitData.listGetN b k := by
  induction a generalizing b k with
  | nil => simp at hk
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      cases k with
      | zero => rfl
      | succ k' => exact ih ys (by simp at h; exact h) (Nat.lt_of_succ_lt_succ hk)

theorem subVecN_len (a b : List Nat) (h : a.length = b.length) :
    (subVecN a b).length = a.length := by
  induction a generalizing b with
  | nil => simp [subVecN]
  | cons x xs ih => cases b with | nil => simp at h | cons y ys => simp [subVecN, ih ys (by simp at h; exact h)]

theorem subVecN_getN (a b : List Nat) (h : a.length = b.length) {k : Nat} (hk : k < a.length) :
    PairDPKSplitData.listGetN (subVecN a b) k =
      PairDPKSplitData.listGetN a k - PairDPKSplitData.listGetN b k := by
  induction a generalizing b k with
  | nil => simp at hk
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      cases k with
      | zero => rfl
      | succ k' => exact ih ys (by simp at h; exact h) (Nat.lt_of_succ_lt_succ hk)

theorem scaleVecN_len (c : Nat) (a : List Nat) : (scaleVecN c a).length = a.length := by
  induction a with | nil => rfl | cons _ _ ih => simp [scaleVecN, ih]

theorem scaleVecN_getN (c : Nat) (a : List Nat) (k : Nat) :
    PairDPKSplitData.listGetN (scaleVecN c a) k = c * PairDPKSplitData.listGetN a k := by
  induction a generalizing k with
  | nil => simp [scaleVecN, PairDPKSplitData.listGetN]
  | cons x xs ih => cases k with | zero => rfl | succ k' => exact ih k'

theorem addScaledVecN_len (s : Nat) (a b : List Nat) (h : a.length = b.length) :
    (addScaledVecN s a b).length = a.length := by
  induction a generalizing b with
  | nil => simp [addScaledVecN]
  | cons x xs ih => cases b with | nil => simp at h | cons y ys => simp [addScaledVecN, ih ys (by simp at h; exact h)]

theorem addScaledVecN_getN (s : Nat) (a b : List Nat) (h : a.length = b.length) {k : Nat} (hk : k < a.length) :
    PairDPKSplitData.listGetN (addScaledVecN s a b) k =
      PairDPKSplitData.listGetN a k + s * PairDPKSplitData.listGetN b k := by
  induction a generalizing b k with
  | nil => simp at hk
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      cases k with
      | zero => rfl
      | succ k' => exact ih ys (by simp at h; exact h) (Nat.lt_of_succ_lt_succ hk)

theorem binomConvFast_spec (oMax : Nat) (ho : oMax ≤ 6) (a b : List Nat)
    (ha : a.length = oMax + 1) (hb : b.length = oMax + 1) :
    (binomConvFast oMax a b).length = oMax + 1 ∧
    ∀ r ≤ oMax, PairDPKSplitData.listGetN (binomConvFast oMax a b) r =
      ∑ k ∈ Finset.range (r + 1),
        r.choose k * PairDPKSplitData.listGetN a k * PairDPKSplitData.listGetN b (r - k) := by
  have hch : ∀ n k : Nat, n ≤ 6 → k ≤ n → n.choose k = n.choose k := fun _ _ _ _ => rfl
  clear hch
  have hc32 : Nat.choose 3 2 = 3 := rfl
  have hc42 : Nat.choose 4 2 = 6 := rfl
  have hc43 : Nat.choose 4 3 = 4 := rfl
  have hc52 : Nat.choose 5 2 = 10 := rfl
  have hc53 : Nat.choose 5 3 = 10 := rfl
  have hc54 : Nat.choose 5 4 = 5 := rfl
  have hc62 : Nat.choose 6 2 = 15 := rfl
  have hc63 : Nat.choose 6 3 = 20 := rfl
  have hc64 : Nat.choose 6 4 = 15 := rfl
  have hc65 : Nat.choose 6 5 = 6 := rfl
  interval_cases oMax
  · rcases a with _ | ⟨a0, _ | _⟩ <;> simp at ha
    rcases b with _ | ⟨b0, _ | _⟩ <;> simp at hb
    refine ⟨rfl, fun r hr => ?_⟩
    interval_cases r <;> (simp only [binomConvFast, PairDPKSplitData.listGetN, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceSub, Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right]; ring)
  · rcases a with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at ha
    rcases b with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp at hb
    refine ⟨rfl, fun r hr => ?_⟩
    interval_cases r <;> (simp only [binomConvFast, PairDPKSplitData.listGetN, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceSub, Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right]; ring)
  · rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp at ha
    rcases b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩⟩ <;> simp at hb
    refine ⟨rfl, fun r hr => ?_⟩
    interval_cases r <;> (simp only [binomConvFast, PairDPKSplitData.listGetN, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceSub, Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right]; ring)
  · rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> simp at ha
    rcases b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at hb
    refine ⟨rfl, fun r hr => ?_⟩
    interval_cases r <;> (simp only [binomConvFast, PairDPKSplitData.listGetN, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceSub, Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right, hc32]; ring)
  · rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | _⟩⟩⟩⟩⟩ <;> simp at ha
    rcases b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | _⟩⟩⟩⟩⟩ <;> simp at hb
    refine ⟨rfl, fun r hr => ?_⟩
    interval_cases r <;> (simp only [binomConvFast, PairDPKSplitData.listGetN, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceSub, Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right, hc32, hc42, hc43]; ring)
  · rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at ha
    rcases b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hb
    refine ⟨rfl, fun r hr => ?_⟩
    interval_cases r <;> (simp only [binomConvFast, PairDPKSplitData.listGetN, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceSub, Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right, hc32, hc42, hc43, hc52, hc53, hc54]; ring)
  · rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp at ha
    rcases b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hb
    refine ⟨rfl, fun r hr => ?_⟩
    interval_cases r <;> (simp only [binomConvFast, PairDPKSplitData.listGetN, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceSub, Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right, hc32, hc42, hc43, hc52, hc53, hc54, hc62, hc63, hc64, hc65]; ring)

theorem shiftC0FastN_spec (oMax c0 : Nat) (ho : oMax ≤ 6) (vec : List Nat)
    (hlen : vec.length = oMax + 1) :
    (shiftC0FastN oMax c0 vec).length = oMax + 1 ∧
    ∀ o ≤ oMax, PairDPKSplitData.listGetN (shiftC0FastN oMax c0 vec) o =
      ∑ k ∈ Finset.range (o + 1),
        o.choose k * c0 ^ k * PairDPKSplitData.listGetN vec (o - k) := by
  unfold shiftC0FastN
  by_cases hc : c0 = 0
  · subst hc; simp only [beq_self_eq_true, ↓reduceIte, hlen, true_and]
    intro o ho'
    rw [Finset.sum_range_succ']
    have hz : ∑ x ∈ Finset.range o, o.choose (x + 1) * 0 ^ (x + 1) * PairDPKSplitData.listGetN vec (o - (x + 1)) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp
    rw [hz]; simp
  · have hcf : (c0 == 0) = false := beq_false_of_ne hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    have hc32 : Nat.choose 3 2 = 3 := rfl
    have hc42 : Nat.choose 4 2 = 6 := rfl
    have hc43 : Nat.choose 4 3 = 4 := rfl
    have hc52 : Nat.choose 5 2 = 10 := rfl
    have hc53 : Nat.choose 5 3 = 10 := rfl
    have hc54 : Nat.choose 5 4 = 5 := rfl
    have hc62 : Nat.choose 6 2 = 15 := rfl
    have hc63 : Nat.choose 6 3 = 20 := rfl
    have hc64 : Nat.choose 6 4 = 15 := rfl
    have hc65 : Nat.choose 6 5 = 6 := rfl
    interval_cases oMax
    · rcases vec with _ | ⟨v0, _ | _⟩ <;> simp at hlen
      refine ⟨rfl, fun o ho' => ?_⟩
      interval_cases o <;> (simp only [PairDPKSplitData.listGetN, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceSub, Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right]; ring)
    · rcases vec with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩ <;> simp at hlen
      refine ⟨rfl, fun o ho' => ?_⟩
      interval_cases o <;> (simp only [PairDPKSplitData.listGetN, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceSub, Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right]; ring)
    · rcases vec with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩ <;> simp at hlen
      refine ⟨rfl, fun o ho' => ?_⟩
      interval_cases o <;> (simp only [PairDPKSplitData.listGetN, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceSub, Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right]; ring)
    · rcases vec with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;> simp at hlen
      refine ⟨rfl, fun o ho' => ?_⟩
      interval_cases o <;> (simp only [PairDPKSplitData.listGetN, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceSub, Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right, hc32]; ring)
    · rcases vec with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
      refine ⟨rfl, fun o ho' => ?_⟩
      interval_cases o <;> (simp only [PairDPKSplitData.listGetN, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceSub, Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right, hc32, hc42, hc43]; ring)
    · rcases vec with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
      refine ⟨rfl, fun o ho' => ?_⟩
      interval_cases o <;> (simp only [PairDPKSplitData.listGetN, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceSub, Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right, hc32, hc42, hc43, hc52, hc53, hc54]; ring)
    · rcases vec with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
      refine ⟨rfl, fun o ho' => ?_⟩
      interval_cases o <;> (simp only [PairDPKSplitData.listGetN, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceSub, Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right, hc32, hc42, hc43, hc52, hc53, hc54, hc62, hc63, hc64, hc65]; ring)

theorem sum_max_eq_mobius {A : Type*} [Fintype A] (coord : A → Fin 4 → Nat)
    (e : Fin 4 → Nat) (S : Finset (Fin 4)) :
    ∀ (f g : A → Nat),
      ((∑ w1 : A, ∑ w2 : A, if (∀ d ∈ S, max (coord w1 d) (coord w2 d) = e d) then f w1 * g w2 else 0 : Nat) : Int) =
      ∑ T ∈ S.powerset, (-1 : Int) ^ T.card *
        (((∑ w1 : A, if (∀ d ∈ S, coord w1 d < e d + 1 - (if d ∈ T then 1 else 0)) then f w1 else 0) *
          (∑ w2 : A, if (∀ d ∈ S, coord w2 d < e d + 1 - (if d ∈ T then 1 else 0)) then g w2 else 0) : Nat) : Int) := by
  induction S using Finset.induction_on with
  | empty =>
    intro f g
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte,
      Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul,
      Nat.cast_mul, Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  | insert a S ha ih =>
    intro f g
    have hsplit : ((∑ w1 : A, ∑ w2 : A,
        if (∀ d ∈ insert a S, max (coord w1 d) (coord w2 d) = e d) then f w1 * g w2 else 0 : Nat) : Int) =
        ((∑ w1 : A, ∑ w2 : A,
          if (∀ d ∈ S, max (coord w1 d) (coord w2 d) = e d) then
            (if coord w1 a < e a + 1 then f w1 else 0) * (if coord w2 a < e a + 1 then g w2 else 0)
          else 0 : Nat) : Int) -
        ((∑ w1 : A, ∑ w2 : A,
          if (∀ d ∈ S, max (coord w1 d) (coord w2 d) = e d) then
            (if coord w1 a < e a then f w1 else 0) * (if coord w2 a < e a then g w2 else 0)
          else 0 : Nat) : Int) := by
      simp only [Nat.cast_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => ?_
      by_cases hS : ∀ d ∈ S, max (coord w1 d) (coord w2 d) = e d
      · have hiff : (∀ d ∈ insert a S, max (coord w1 d) (coord w2 d) = e d) ↔
            max (coord w1 a) (coord w2 a) = e a := by
          constructor
          · intro h; exact h a (Finset.mem_insert_self a S)
          · intro h d hd; rcases Finset.mem_insert.mp hd with rfl | hd'
            · exact h
            · exact hS d hd'
        rw [if_pos hS, if_pos hS]
        by_cases hmax : max (coord w1 a) (coord w2 a) = e a
        · rw [if_pos (hiff.mpr hmax)]
          have h1 : coord w1 a < e a + 1 := by omega
          have h2 : coord w2 a < e a + 1 := by omega
          have hnot : ¬ (coord w1 a < e a ∧ coord w2 a < e a) := by omega
          rw [if_pos h1, if_pos h2]
          by_cases h1' : coord w1 a < e a
          · have h2' : ¬ coord w2 a < e a := fun h => hnot ⟨h1', h⟩
            simp [h1', h2']
          · simp [h1']
        · rw [if_neg (mt hiff.mp hmax)]
          by_cases hlt : coord w1 a < e a + 1 ∧ coord w2 a < e a + 1
          · have h1' : coord w1 a < e a := by omega
            have h2' : coord w2 a < e a := by omega
            simp [hlt.1, hlt.2, h1', h2']
          · by_cases h1 : coord w1 a < e a + 1
            · have h2 : ¬ coord w2 a < e a + 1 := fun h => hlt ⟨h1, h⟩
              have h2' : ¬ coord w2 a < e a := by omega
              simp [h1, h2, h2']
            · have h1' : ¬ coord w1 a < e a := by omega
              simp [h1, h1']
      · have hnot : ¬ ∀ d ∈ insert a S, max (coord w1 d) (coord w2 d) = e d := fun h =>
          hS (fun d hd => h d (Finset.mem_insert_of_mem hd))
        rw [if_neg hnot, if_neg hS, if_neg hS]; simp
    rw [hsplit, ih, ih, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (fun T1 h1 T2 h2 heq => by
        have h1' : a ∉ T1 := fun hm => ha (Finset.mem_powerset.mp h1 hm)
        have h2' : a ∉ T2 := fun hm => ha (Finset.mem_powerset.mp h2 hm)
        ext x; by_cases hx : x = a
        · subst hx; simp [h1', h2']
        · have := congrArg (fun U => x ∈ U) heq; simpa [hx] using this)]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun T hT => ?_
        have haT : a ∉ T := fun hm => ha (Finset.mem_powerset.mp hT hm)
        congr 1; congr 1; congr 1
        · refine Finset.sum_congr rfl fun w1 _ => ?_
          by_cases hS : ∀ d ∈ S, coord w1 d < e d + 1 - (if d ∈ T then 1 else 0)
          · by_cases ha1 : coord w1 a < e a + 1
            · rw [if_pos hS, if_pos ha1, if_pos (by
                intro d hd; rcases Finset.mem_insert.mp hd with rfl | hd'
                · simpa [haT] using ha1
                · exact hS d hd')]
            · rw [if_pos hS, if_neg ha1, if_neg (fun h => ha1 (by simpa [haT] using h a (Finset.mem_insert_self a S)))]
          · rw [if_neg hS, if_neg (fun h => hS (fun d hd => h d (Finset.mem_insert_of_mem hd)))]
        · refine Finset.sum_congr rfl fun w2 _ => ?_
          by_cases hS : ∀ d ∈ S, coord w2 d < e d + 1 - (if d ∈ T then 1 else 0)
          · by_cases ha2 : coord w2 a < e a + 1
            · rw [if_pos hS, if_pos ha2, if_pos (by
                intro d hd; rcases Finset.mem_insert.mp hd with rfl | hd'
                · simpa [haT] using ha2
                · exact hS d hd')]
            · rw [if_pos hS, if_neg ha2, if_neg (fun h => ha2 (by simpa [haT] using h a (Finset.mem_insert_self a S)))]
          · rw [if_neg hS, if_neg (fun h => hS (fun d hd => h d (Finset.mem_insert_of_mem hd)))]
      · refine Finset.sum_congr rfl fun T hT => ?_
        have haT : a ∉ T := fun hm => ha (Finset.mem_powerset.mp hT hm)
        rw [Finset.card_insert_of_notMem haT, pow_succ]
        have hprod :
            (∑ w1 : A, if (∀ d ∈ S, coord w1 d < e d + 1 - (if d ∈ T then 1 else 0)) then
              (if coord w1 a < e a then f w1 else 0) else 0) *
            (∑ w2 : A, if (∀ d ∈ S, coord w2 d < e d + 1 - (if d ∈ T then 1 else 0)) then
              (if coord w2 a < e a then g w2 else 0) else 0) =
            (∑ w1 : A, if (∀ d ∈ insert a S, coord w1 d < e d + 1 - (if d ∈ insert a T then 1 else 0)) then f w1 else 0) *
            (∑ w2 : A, if (∀ d ∈ insert a S, coord w2 d < e d + 1 - (if d ∈ insert a T then 1 else 0)) then g w2 else 0) := by
          congr 1
          · refine Finset.sum_congr rfl fun w1 _ => ?_
            have hcond : (∀ d ∈ S, coord w1 d < e d + 1 - (if d ∈ T then 1 else 0)) ∧ coord w1 a < e a ↔
                (∀ d ∈ insert a S, coord w1 d < e d + 1 - (if d ∈ insert a T then 1 else 0)) := by
              constructor
              · rintro ⟨hS, ha1⟩ d hd; rcases Finset.mem_insert.mp hd with rfl | hd'
                · simp [ha1]
                · have hne : d ≠ a := fun h => ha (h ▸ hd')
                  simpa [hne] using hS d hd'
              · intro h; refine ⟨fun d hd => ?_, by simpa using h a (Finset.mem_insert_self a S)⟩
                have hne : d ≠ a := fun h' => ha (h' ▸ hd)
                simpa [hne] using h d (Finset.mem_insert_of_mem hd)
            by_cases hc : (∀ d ∈ S, coord w1 d < e d + 1 - (if d ∈ T then 1 else 0)) ∧ coord w1 a < e a
            · rw [if_pos hc.1, if_pos hc.2, if_pos (hcond.mp hc)]
            · rw [if_neg (mt hcond.mpr hc)]; by_cases h1 : ∀ d ∈ S, coord w1 d < e d + 1 - (if d ∈ T then 1 else 0)
              · rw [if_pos h1, if_neg (fun h2 => hc ⟨h1, h2⟩)]
              · rw [if_neg h1]
          · refine Finset.sum_congr rfl fun w2 _ => ?_
            have hcond : (∀ d ∈ S, coord w2 d < e d + 1 - (if d ∈ T then 1 else 0)) ∧ coord w2 a < e a ↔
                (∀ d ∈ insert a S, coord w2 d < e d + 1 - (if d ∈ insert a T then 1 else 0)) := by
              constructor
              · rintro ⟨hS, ha2⟩ d hd; rcases Finset.mem_insert.mp hd with rfl | hd'
                · simp [ha2]
                · have hne : d ≠ a := fun h => ha (h ▸ hd')
                  simpa [hne] using hS d hd'
              · intro h; refine ⟨fun d hd => ?_, by simpa using h a (Finset.mem_insert_self a S)⟩
                have hne : d ≠ a := fun h' => ha (h' ▸ hd)
                simpa [hne] using h d (Finset.mem_insert_of_mem hd)
            by_cases hc : (∀ d ∈ S, coord w2 d < e d + 1 - (if d ∈ T then 1 else 0)) ∧ coord w2 a < e a
            · rw [if_pos hc.1, if_pos hc.2, if_pos (hcond.mp hc)]
            · rw [if_neg (mt hcond.mpr hc)]; by_cases h1 : ∀ d ∈ S, coord w2 d < e d + 1 - (if d ∈ T then 1 else 0)
              · rw [if_pos h1, if_neg (fun h2 => hc ⟨h1, h2⟩)]
              · rw [if_neg h1]
        rw [hprod]; ring
    · rw [Finset.disjoint_left]; intro T h1 h2
      rcases Finset.mem_image.mp h2 with ⟨T', _, rfl⟩
      exact ha (Finset.mem_powerset.mp h1 (Finset.mem_insert_self a T'))


end ClassicalKSplitCert

end ShrincsGolfCandidate.M167_2832.PairDPKSplitCert

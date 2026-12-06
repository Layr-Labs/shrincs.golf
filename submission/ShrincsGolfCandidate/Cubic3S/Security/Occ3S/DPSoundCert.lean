import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPSoundMono

/-!
# `Cubic3S` Pure-`Nat` DP Engine Soundness (`eval3D160_sound` & `eval1D160_sound`)

Proves that the zero-indexing `List`-based evaluators in `DPCore.lean` are sound upper bounds on the
exact rational Markov recurrences in `DPSoundMono.lean`:
1. `eval3D160_sound`: `∀ q z2c z1c mc, exact3D q ≤ (eval3D160 q z2c z1c mc : ℚ) / SCALE_160`.
2. `eval1D160_sound`: `∀ q n1c mc, exact3D q ≤ (eval1D160 q n1c mc : ℚ) / SCALE_160`.
3. `stepMat1D_sound` & `iterMat1D_sound` (reused directly by `UpwardClosure`!).

No `sorry`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPSound

open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalMid
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalTerm
  (probTermCov probTermCov_nonneg probTermCov_le_one)
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Wloc
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore
open scoped BigOperators

set_option maxHeartbeats 1500000

attribute [local irreducible] wloc160ByM lm160ByM gleaf160List bin7Row SCALE_160 SCALE_MASK

/-! ### 1. Exact Specification of `revList`, `takeN`, `peelCol`, `transposeD1`, `transposeByZ2` -/

theorem revList_eq {α : Type} (xs acc : List α) : revList xs acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => simp [revList]
  | cons x xs ih => simp [revList, ih]

theorem takeN_eq {α : Type} (n : Nat) (xs : List α) : takeN n xs = xs.take n := by
  induction n generalizing xs with
  | zero => simp [takeN]
  | succ n ih =>
    cases xs with
    | nil => simp [takeN]
    | cons x xs => simp [takeN, ih]

theorem listSum_eq (xs : List Nat) (acc : Nat) : listSum xs acc = acc + xs.sum := by
  induction xs generalizing acc with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Nat.add_assoc]

theorem splitSumTail_eq (n : Nat) (xs : List Nat) :
    splitSumTail n xs = (xs.take n, min SCALE_160 (xs.drop n).sum) := by
  have hgo : ∀ (k : Nat) (cur acc : List Nat),
      splitSumTail.go k cur acc =
        (acc.reverse ++ cur.take k, min SCALE_160 (cur.drop k).sum) := by
    intro k
    induction k with
    | zero =>
      intro cur acc
      simp [splitSumTail.go, revList_eq, listSum_eq]
    | succ k ih =>
      intro cur acc
      cases cur with
      | nil => simp [splitSumTail.go, revList_eq]
      | cons x xs =>
        simp [splitSumTail.go, ih, List.append_assoc]
  simpa [splitSumTail] using hgo n xs []

/-- Generic peel lemma for `peelCol`: extracts heads of all non-empty rows and retains all non-empty tails. -/
theorem peelCol_eq (rows : List (List Nat)) (colAcc : List Nat) (restAcc : List (List Nat)) :
    peelCol rows colAcc restAcc =
      (colAcc.reverse ++ rows.filterMap List.head?,
       restAcc.reverse ++ (rows.filterMap List.tail?).filter (fun xs => !xs.isEmpty)) := by
  induction rows generalizing colAcc restAcc with
  | nil => simp [peelCol, revList_eq]
  | cons r rs ih =>
    cases r with
    | nil => simp [peelCol, ih, List.filterMap_cons, List.head?_nil, List.tail?_nil]
    | cons x xs =>
      simp only [peelCol, ih, List.filterMap_cons, List.head?_cons, List.tail?_cons,
        List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append, List.filter_cons]
      cases xs with
      | nil => simp
      | cons y ys => simp [List.append_assoc]

theorem peelRowMat_eq (rows : List (List (List Nat))) (colAcc : List (List Nat))
    (restAcc : List (List (List Nat))) :
    peelRowMat rows colAcc restAcc =
      (colAcc.reverse ++ rows.filterMap List.head?,
       restAcc.reverse ++ (rows.filterMap List.tail?).filter (fun xs => !xs.isEmpty)) := by
  induction rows generalizing colAcc restAcc with
  | nil => simp [peelRowMat, revList_eq]
  | cons r rs ih =>
    cases r with
    | nil => simp [peelRowMat, ih, List.filterMap_cons, List.head?_nil, List.tail?_nil]
    | cons x xs =>
      simp only [peelRowMat, ih, List.filterMap_cons, List.head?_cons, List.tail?_cons,
        List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append, List.filter_cons]
      cases xs with
      | nil => simp
      | cons y ys => simp [List.append_assoc]

/-- Exact column indexing of `transposeD1` on any ragged-increasing table where row `i` has length `min i c + 1`. -/
theorem transposeD1_go_spec :
    ∀ (rem : Nat) (cur acc : List (List Nat)) (N c off : Nat),
      cur.length = N + 1 - off →
      (∀ i, i < cur.length → (cur.getD i []).length = min (i + off) c + 1 - off) →
      off ≤ c + 1 →
      ∀ (j : Nat), j < rem → off + j ≤ c →
        ((transposeD1.go rem cur acc).getD (acc.length + j) []).length = N + 1 - (off + j) ∧
        ∀ b, b < N + 1 - (off + j) →
          ((transposeD1.go rem cur acc).getD (acc.length + j) []).getD b SCALE_160 =
            (cur.getD (j + b) []).getD j SCALE_160 := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _ j hj; omega
  | succ rem' ih =>
    intro cur acc N c off hlen hrows hoff j hj hoj
    simp only [transposeD1.go]
    have hpeel := peelCol_eq cur [] []
    rw [hpeel]
    simp only [List.reverse_nil, List.nil_append]
    -- Every row in `cur` is non-empty when off ≤ c (since i + off ≥ off, min(i + off, c) + 1 - off ≥ 1)!
    have hne : ∀ (i : Nat) (hi : i < cur.length), cur[i]'hi ≠ [] := by
      intro i hi
      have hl := hrows i hi
      have hge : 1 ≤ (cur.getD i []).length := by omega
      have hget : cur.getD i [] = cur[i]'hi := by simp [List.getD_eq_getElem?_getD, hi]
      rw [hget] at hge
      intro hemp; rw [hemp] at hge; simp at hge
    have hcol_len : (cur.filterMap List.head?).length = cur.length := by
      clear ih hpeel hlen hrows
      induction cur with
      | nil => simp
      | cons r rs ihc =>
        have hr : r ≠ [] := hne 0 (by simp)
        cases r with
        | nil => exact absurd rfl hr
        | cons x xs =>
          simp only [List.filterMap_cons, List.head?_cons, List.length_cons]
          congr 1
          exact ihc (fun i hi => hne (i + 1) (by simpa using hi))
    have hcol_get : ∀ k, k < cur.length →
        (cur.filterMap List.head?).getD k SCALE_160 = (cur.getD k []).getD 0 SCALE_160 := by
      clear ih hpeel hcol_len hlen hrows
      intro k hk
      induction cur generalizing k with
      | nil => simp at hk
      | cons r rs ihc =>
        have hr : r ≠ [] := hne 0 (by simp)
        cases r with
        | nil => exact absurd rfl hr
        | cons x xs =>
          cases k with
          | zero => simp
          | succ k' =>
            simp only [List.filterMap_cons, List.head?_cons, List.getD_cons_succ]
            exact ihc (fun i hi => hne (i + 1) (by simpa using hi)) k' (by simpa using hk)
    have hacc_pres : ∀ (m : Nat) (cs a : List (List Nat)) (idx : Nat), idx < a.length →
        (transposeD1.go m cs a).getD idx [] = a.reverse.getD idx [] := by
      clear ih hpeel hne hcol_len hcol_get hlen hrows
      intro m
      induction m with
      | zero => intro cs a idx _; simp [transposeD1.go, revList_eq]
      | succ m' ihm =>
        intro cs a idx hidx
        simp only [transposeD1.go]
        rw [ihm _ _ idx (by simp; omega)]
        simp only [List.reverse_cons]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simp; omega)]
    cases j with
    | zero =>
      have hget0 := hacc_pres rem' ((cur.filterMap List.tail?).filter (fun xs => !xs.isEmpty))
        ((cur.filterMap List.head?) :: acc) acc.length (by simp)
      have hidx_eq : ((cur.filterMap List.head?) :: acc).reverse.getD acc.length [] = cur.filterMap List.head? := by
        simp only [List.reverse_cons, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by simp), List.length_reverse, Nat.sub_self]; rfl
      rw [hidx_eq] at hget0
      simp only [Nat.add_zero]
      rw [hget0, hcol_len, hlen]
      exact ⟨rfl, fun b hb => by simp only [Nat.zero_add]; exact hcol_get b (by omega)⟩
    | succ j' =>
      have hdrop : (cur.filterMap List.tail?).filter (fun xs => !xs.isEmpty) =
          (cur.drop 1).map List.tail := by
        cases cur with
        | nil => simp
        | cons r0 rs =>
          have hr0_len : r0.length = 1 := by
            have := hrows 0 (by simp)
            simp only [List.getD_cons_zero, Nat.zero_add] at this
            omega
          cases r0 with
          | nil => simp at hr0_len
          | cons x0 xs0 =>
            cases xs0 with
            | cons _ _ => simp at hr0_len
            | nil =>
              simp only [List.filterMap_cons, List.tail?_cons, List.filter_cons, List.isEmpty_nil,
                Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.drop_succ_cons, List.drop_zero]
              have hge2 : ∀ i, i < rs.length → 2 ≤ (rs.getD i []).length := by
                intro i hi
                have := hrows (i + 1) (by simp; omega)
                simp only [List.getD_cons_succ] at this
                omega
              clear ih hpeel hcol_len hcol_get hne hlen hrows hacc_pres
              induction rs with
              | nil => simp
              | cons r rs' ihr =>
                have hl2 := hge2 0 (by simp)
                simp only [List.getD_cons_zero] at hl2
                cases r with
                | nil => simp at hl2
                | cons y ys =>
                  cases ys with
                  | nil => simp at hl2
                  | cons z zs =>
                    simp only [List.filterMap_cons, List.tail?_cons, List.filter_cons,
                      List.isEmpty_cons, Bool.not_false, ↓reduceIte, List.map_cons, List.tail_cons]
                    congr 1
                    exact ihr (fun i hi => hge2 (i + 1) (by simpa using hi))
      rw [hdrop]
      have hnext_len : ((cur.drop 1).map List.tail).length = N + 1 - (off + 1) := by
        simp [hlen]; omega
      have hnext_rows : ∀ i, i < ((cur.drop 1).map List.tail).length →
          (((cur.drop 1).map List.tail).getD i []).length = min (i + (off + 1)) c + 1 - (off + 1) := by
        intro i hi
        have hi' : i + 1 < cur.length := by simp at hi; omega
        have hget : ((cur.drop 1).map List.tail).getD i [] = (cur.getD (i + 1) []).tail := by
          simp [List.getD_eq_getElem?_getD, hi']
        rw [hget, List.length_tail, hrows (i + 1) hi']
        omega
      have hrec := ih ((cur.drop 1).map List.tail) ((cur.filterMap List.head?) :: acc) N c (off + 1)
        hnext_len hnext_rows (by omega) j' (by omega) (by omega)
      simp only [List.length_cons, show acc.length + 1 + j' = acc.length + (j' + 1) by omega,
        show off + 1 + j' = off + (j' + 1) by omega] at hrec
      refine ⟨hrec.1, fun b hb => ?_⟩
      rw [hrec.2 b hb]
      have hlt : j' + b < ((cur.drop 1).map List.tail).length := by omega
      have hlt2 : j' + b + 1 < cur.length := by omega
      have hget : ((cur.drop 1).map List.tail).getD (j' + b) [] = (cur.getD (j' + b + 1) []).tail := by
        simp [List.getD_eq_getElem?_getD, hlt2]
      rw [hget, show j' + 1 + b = j' + b + 1 by omega]
      cases hrow : cur.getD (j' + b + 1) [] with
      | nil => simp
      | cons x xs => simp

theorem transposeD1_getD (d1 : List (List Nat)) (N c : Nat)
    (hlen : d1.length = N + 1)
    (hrows : ∀ i ≤ N, (d1.getD i []).length = min i c + 1)
    (nCols mp b : Nat) (hmp : mp < nCols) (hmpc : mp ≤ c) (hb : mp + b ≤ N) :
    ((transposeD1 d1 nCols).getD mp []).getD b SCALE_160 =
      (d1.getD (mp + b) []).getD mp SCALE_160 := by
  unfold transposeD1
  have h := transposeD1_go_spec nCols d1 [] N c 0 (by omega)
    (fun i hi => by simpa using hrows i (by omega)) (by omega) mp hmp (by omega)
  simpa using h.2 b (by omega)

theorem transposeD1_row_length (d1 : List (List Nat)) (N c : Nat)
    (hlen : d1.length = N + 1)
    (hrows : ∀ i ≤ N, (d1.getD i []).length = min i c + 1)
    (nCols mp : Nat) (hmp : mp < nCols) (hmpc : mp ≤ c) :
    ((transposeD1 d1 nCols).getD mp []).length = N + 1 - mp := by
  unfold transposeD1
  have h := transposeD1_go_spec nCols d1 [] N c 0 (by omega)
    (fun i hi => by simpa using hrows i (by omega)) (by omega) mp hmp (by omega)
  simpa using h.1

/-- Exact indexing of `transposeByZ2` on `byZ2[z2][z1][m]` (`z2 ≤ z2c, z1 ≤ min z2 z1c, m ≤ min z1 mc`). -/
theorem transposeByZ2_go_spec :
    ∀ (rem z1 : Nat) (cur acc : List (List (List Nat))) (z2c z1c mc : Nat),
      cur.length = z2c + 1 - z1 →
      (∀ i, i < cur.length → (cur.getD i []).length = min (i + z1) z1c + 1 - z1) →
      (∀ i, i < cur.length → ∀ k, k < (cur.getD i []).length →
        ((cur.getD i []).getD k []).length = min (k + z1) mc + 1) →
      z1 ≤ z1c + 1 →
      ∀ (j : Nat), j < rem → z1 + j ≤ z1c →
        ∀ m, m ≤ min (z1 + j) mc →
          (((transposeByZ2.go mc z1 rem cur acc).getD (acc.length + j) []).getD m []).length = z2c + 1 - (z1 + j) ∧
          ∀ n2, n2 < z2c + 1 - (z1 + j) →
            (((transposeByZ2.go mc z1 rem cur acc).getD (acc.length + j) []).getD m []).getD n2 SCALE_160 =
              ((cur.getD (j + n2) []).getD j []).getD m SCALE_160 := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _ _ _ j hj; omega
  | succ rem' ih =>
    intro z1 cur acc z2c z1c mc hlen hrows hinner hz1 j hj hzj m hm
    simp only [transposeByZ2.go]
    have hpeel := peelRowMat_eq cur [] []
    rw [hpeel]
    simp only [List.reverse_nil, List.nil_append]
    have hne : ∀ (i : Nat) (hi : i < cur.length), cur[i]'hi ≠ [] := by
      intro i hi
      have hl := hrows i hi
      have hge : 1 ≤ (cur.getD i []).length := by omega
      have hget : cur.getD i [] = cur[i]'hi := by simp [List.getD_eq_getElem?_getD, hi]
      rw [hget] at hge
      intro hemp; rw [hemp] at hge; simp at hge
    have hslice_len : (cur.filterMap List.head?).length = cur.length := by
      clear ih hpeel hinner hlen hrows
      induction cur with
      | nil => simp
      | cons r rs ihc =>
        have hr : r ≠ [] := hne 0 (by simp)
        cases r with
        | nil => exact absurd rfl hr
        | cons x xs =>
          simp only [List.filterMap_cons, List.head?_cons, List.length_cons]
          congr 1; exact ihc (fun i hi => hne (i + 1) (by simpa using hi))
    have hslice_get : ∀ k, k < cur.length →
        (cur.filterMap List.head?).getD k [] = (cur.getD k []).getD 0 [] := by
      clear ih hpeel hinner hslice_len hlen hrows
      intro k hk
      induction cur generalizing k with
      | nil => simp at hk
      | cons r rs ihc =>
        have hr : r ≠ [] := hne 0 (by simp)
        cases r with
        | nil => exact absurd rfl hr
        | cons x xs =>
          cases k with
          | zero => simp
          | succ k' =>
            simp only [List.filterMap_cons, List.head?_cons, List.getD_cons_succ]
            exact ihc (fun i hi => hne (i + 1) (by simpa using hi)) k' (by simpa using hk)
    -- Every row of `z1Slice` has uniform length `min z1 mc + 1`!
    -- Note: `transposeD1` on a uniform rectangular matrix of width `W = min z1 mc + 1` extracts columns `0..W-1`!
    have hrect : ∀ (k : Nat) (mat accM : List (List Nat)) (W : Nat),
        (∀ r ∈ mat, r.length = W) → k ≤ W →
        ∀ col, col < k →
          ((transposeD1.go k mat accM).getD (accM.length + col) []).length = mat.length ∧
          ∀ row, row < mat.length →
            ((transposeD1.go k mat accM).getD (accM.length + col) []).getD row SCALE_160 =
              (mat.getD row []).getD col SCALE_160 := by
      clear ih hpeel hne hslice_len hslice_get hlen hrows hinner
      intro k
      induction k with
      | zero => intro _ _ _ _ _ col hcol; omega
      | succ k' ihk =>
        intro mat accM W hW hkW col hcol
        simp only [transposeD1.go, peelCol_eq, List.reverse_nil, List.nil_append]
        have hWpos : 1 ≤ W := by omega
        have hclen : (mat.filterMap List.head?).length = mat.length := by
          clear ihk
          induction mat with
          | nil => simp
          | cons r rs ihm =>
            have hr : r.length = W := hW r (List.mem_cons_self ..)
            cases r with
            | nil => simp at hr; omega
            | cons x xs =>
              simp only [List.filterMap_cons, List.head?_cons, List.length_cons]
              congr 1; exact ihm (fun r' hr' => hW r' (List.mem_cons_of_mem _ hr'))
        have hcget : ∀ row, row < mat.length →
            (mat.filterMap List.head?).getD row SCALE_160 = (mat.getD row []).getD 0 SCALE_160 := by
          clear ihk hclen
          intro row hrow
          induction mat generalizing row with
          | nil => simp at hrow
          | cons r rs ihm =>
            have hr : r.length = W := hW r (List.mem_cons_self ..)
            cases r with
            | nil => simp at hr; omega
            | cons x xs =>
              cases row with
              | zero => simp
              | succ r' =>
                simp only [List.filterMap_cons, List.head?_cons, List.getD_cons_succ]
                exact ihm (fun r'' hr'' => hW r'' (List.mem_cons_of_mem _ hr'')) r' (by simpa using hrow)
        have haccM : ∀ (m0 : Nat) (cs a : List (List Nat)) (idx : Nat), idx < a.length →
            (transposeD1.go m0 cs a).getD idx [] = a.reverse.getD idx [] := by
          clear ihk hclen hcget hW
          intro m0; induction m0 with
          | zero => intro _ _ _ _; simp [transposeD1.go, revList_eq]
          | succ m0' ihm0 =>
            intro cs a idx hidx; simp only [transposeD1.go]
            rw [ihm0 _ _ idx (by simp; omega)]
            simp only [List.reverse_cons]
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by simp; omega)]
        cases col with
        | zero =>
          have hg := haccM k' ((mat.filterMap List.tail?).filter (fun xs => !xs.isEmpty))
            ((mat.filterMap List.head?) :: accM) accM.length (by simp)
          have hi0 : ((mat.filterMap List.head?) :: accM).reverse.getD accM.length [] = mat.filterMap List.head? := by
            simp only [List.reverse_cons, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by simp), List.length_reverse, Nat.sub_self]; rfl
          rw [hi0] at hg
          simp only [Nat.add_zero]
          rw [hg, hclen]; exact ⟨rfl, hcget⟩
        | succ col' =>
          have hW2 : 2 ≤ W := by omega
          have htail : (mat.filterMap List.tail?).filter (fun xs => !xs.isEmpty) = mat.map List.tail := by
            clear ihk hclen hcget haccM
            induction mat with
            | nil => simp
            | cons r rs ihm =>
              have hr : r.length = W := hW r (List.mem_cons_self ..)
              cases r with
              | nil => simp at hr; omega
              | cons x xs =>
                cases xs with
                | nil => simp at hr; omega
                | cons y ys =>
                  simp only [List.filterMap_cons, List.tail?_cons, List.filter_cons, List.isEmpty_cons,
                    Bool.not_false, ↓reduceIte, List.map_cons, List.tail_cons]
                  congr 1; exact ihm (fun r' hr' => hW r' (List.mem_cons_of_mem _ hr'))
          rw [htail]
          have hrec := ihk (mat.map List.tail) ((mat.filterMap List.head?) :: accM) (W - 1)
            (fun r hr => by
              rw [List.mem_map] at hr; obtain ⟨r0, hr0, rfl⟩ := hr
              rw [List.length_tail, hW r0 hr0])
            (by omega) col' (by omega)
          simp only [List.length_cons, List.length_map,
            show accM.length + 1 + col' = accM.length + (col' + 1) by omega] at hrec
          refine ⟨hrec.1, fun row hrow => ?_⟩
          rw [hrec.2 row hrow]
          have hget : (mat.map List.tail).getD row [] = (mat.getD row []).tail := by
            simp [List.getD_eq_getElem?_getD, hrow]
          rw [hget]
          cases hr : mat.getD row [] with
          | nil => simp
          | cons x xs => simp
    have hacc_pres : ∀ (m0 z0 : Nat) (cs a : List (List (List Nat))) (idx : Nat), idx < a.length →
        (transposeByZ2.go mc z0 m0 cs a).getD idx [] = a.reverse.getD idx [] := by
      clear ih hpeel hne hslice_len hslice_get hrect hlen hrows hinner
      intro m0; induction m0 with
      | zero => intro _ _ _ _ _; simp [transposeByZ2.go, revList_eq]
      | succ m0' ihm0 =>
        intro z0 cs a idx hidx; simp only [transposeByZ2.go]
        rw [ihm0 (z0 + 1) _ _ idx (by simp; omega)]
        simp only [List.reverse_cons]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simp; omega)]
    cases j with
    | zero =>
      have hg := hacc_pres rem' (z1 + 1) ((cur.filterMap List.tail?).filter (fun xs => !xs.isEmpty))
        (transposeD1 (cur.filterMap List.head?) (min z1 mc + 1) :: acc)
        acc.length (by simp)
      have hi0 : (transposeD1 (cur.filterMap List.head?) (min z1 mc + 1) :: acc).reverse.getD acc.length [] =
          transposeD1 (cur.filterMap List.head?) (min z1 mc + 1) := by
        simp only [List.reverse_cons, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by simp), List.length_reverse, Nat.sub_self]; rfl
      rw [hi0] at hg
      simp only [Nat.add_zero]
      rw [hg]
      have hWslice : ∀ r ∈ cur.filterMap List.head?, r.length = min z1 mc + 1 := by
        intro r hr
        rw [List.mem_iff_getElem] at hr
        obtain ⟨k, hk, rfl⟩ := hr
        have hk' : k < cur.length := by rw [← hslice_len]; exact hk
        have hget : (cur.filterMap List.head?)[k] = (cur.getD k []).getD 0 [] := by
          have := hslice_get k hk'; simpa [List.getD_eq_getElem?_getD, hk] using this
        rw [hget]
        have h0lt : 0 < (cur.getD k []).length := by have := hrows k hk'; omega
        simpa using hinner k hk' 0 h0lt
      have hr := hrect (min z1 mc + 1) (cur.filterMap List.head?) [] (min z1 mc + 1) hWslice le_rfl m (by omega)
      simp only [List.length_nil, Nat.zero_add, hslice_len, hlen] at hr
      unfold transposeD1
      refine ⟨hr.1, fun n2 hn2 => ?_⟩
      simp only [Nat.zero_add]
      rw [hr.2 n2 hn2, hslice_get n2 (by omega)]
    | succ j' =>
      have hdrop : (cur.filterMap List.tail?).filter (fun xs => !xs.isEmpty) = (cur.drop 1).map List.tail := by
        cases cur with
        | nil => simp
        | cons r0 rs =>
          have hr0_len : r0.length = 1 := by
            have := hrows 0 (by simp); simp only [List.getD_cons_zero, Nat.zero_add] at this; omega
          cases r0 with
          | nil => simp at hr0_len
          | cons x0 xs0 =>
            cases xs0 with
            | cons _ _ => simp at hr0_len
            | nil =>
              simp only [List.filterMap_cons, List.tail?_cons, List.filter_cons, List.isEmpty_nil,
                Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.drop_succ_cons, List.drop_zero]
              have hge2 : ∀ i, i < rs.length → 2 ≤ (rs.getD i []).length := by
                intro i hi; have := hrows (i + 1) (by simp; omega)
                simp only [List.getD_cons_succ] at this; omega
              clear ih hpeel hne hslice_len hslice_get hrect hacc_pres hlen hrows hinner
              induction rs with
              | nil => simp
              | cons r rs' ihr =>
                have hl2 := hge2 0 (by simp); simp only [List.getD_cons_zero] at hl2
                cases r with
                | nil => simp at hl2
                | cons y ys =>
                  cases ys with
                  | nil => simp at hl2
                  | cons z zs =>
                    simp only [List.filterMap_cons, List.tail?_cons, List.filter_cons,
                      List.isEmpty_cons, Bool.not_false, ↓reduceIte, List.map_cons, List.tail_cons]
                    congr 1; exact ihr (fun i hi => hge2 (i + 1) (by simpa using hi))
      rw [hdrop]
      have hnext_len : ((cur.drop 1).map List.tail).length = z2c + 1 - (z1 + 1) := by simp [hlen]; omega
      have hnext_rows : ∀ i, i < ((cur.drop 1).map List.tail).length →
          (((cur.drop 1).map List.tail).getD i []).length = min (i + (z1 + 1)) z1c + 1 - (z1 + 1) := by
        intro i hi
        have hi' : i + 1 < cur.length := by simp at hi; omega
        have hget : ((cur.drop 1).map List.tail).getD i [] = (cur.getD (i + 1) []).tail := by
          simp [List.getD_eq_getElem?_getD, hi']
        rw [hget, List.length_tail, hrows (i + 1) hi']; omega
      have hnext_inner : ∀ i, i < ((cur.drop 1).map List.tail).length →
          ∀ k, k < (((cur.drop 1).map List.tail).getD i []).length →
            ((((cur.drop 1).map List.tail).getD i []).getD k []).length = min (k + (z1 + 1)) mc + 1 := by
        intro i hi k hk
        have hi' : i + 1 < cur.length := by simp at hi; omega
        have hget : ((cur.drop 1).map List.tail).getD i [] = (cur.getD (i + 1) []).tail := by
          simp [List.getD_eq_getElem?_getD, hi']
        rw [hget] at hk ⊢
        cases hrow : cur.getD (i + 1) [] with
        | nil => rw [hrow] at hk; simp at hk
        | cons x xs =>
          rw [hrow] at hk
          simp only [List.tail_cons] at hk ⊢
          have hk' : k + 1 < (cur.getD (i + 1) []).length := by rw [hrow]; simp; omega
          have := hinner (i + 1) hi' (k + 1) hk'
          rw [hrow] at this
          simpa [show k + 1 + z1 = k + (z1 + 1) by omega] using this
      have hrec := ih (z1 + 1) ((cur.drop 1).map List.tail)
        (transposeD1 (cur.filterMap List.head?) (min z1 mc + 1) :: acc) z2c z1c mc
        hnext_len hnext_rows hnext_inner (by omega) j' (by omega) (by omega) m (by omega)
      simp only [List.length_cons, show acc.length + 1 + j' = acc.length + (j' + 1) by omega,
        show z1 + 1 + j' = z1 + (j' + 1) by omega] at hrec
      refine ⟨hrec.1, fun n2 hn2 => ?_⟩
      rw [hrec.2 n2 hn2]
      have hlt : j' + n2 < ((cur.drop 1).map List.tail).length := by omega
      have hlt2 : j' + n2 + 1 < cur.length := by omega
      have hget : ((cur.drop 1).map List.tail).getD (j' + n2) [] = (cur.getD (j' + n2 + 1) []).tail := by
        simp [List.getD_eq_getElem?_getD, hlt2]
      rw [hget, show j' + 1 + n2 = j' + n2 + 1 by omega]
      cases hrow : cur.getD (j' + n2 + 1) [] with
      | nil => simp
      | cons x xs => simp

/-! ### 2. `evalRow01Local` Soundness & `eval3D160_sound` -/

private theorem mul160_scale_left (x : Nat) : mul160 SCALE_160 x = min x SCALE_160 := by
  unfold mul160 div160
  dsimp only
  have hv : (SCALE_MASK + SCALE_160 * x) >>> 160 = x := by
    rw [Nat.add_comm, Nat.shiftRight_eq_div_pow, scaleMask_eq, ← scale160_eq]
    have hlt : SCALE_160 - 1 < SCALE_160 := Nat.sub_lt scale160_pos (by decide)
    rw [Nat.mul_add_div scale160_pos, Nat.div_eq_of_lt hlt, Nat.add_zero]
  rw [hv]
  by_cases h : x ≤ SCALE_160
  · rw [if_pos h, min_eq_left h]
  · rw [if_neg h, min_eq_right (by omega)]

private theorem mul160_scale_right (x : Nat) : mul160 x SCALE_160 = min x SCALE_160 := by
  unfold mul160
  rw [Nat.mul_comm]
  exact mul160_scale_left x

theorem evalRow01Local_go_eq (m : Nat) :
    ∀ (v : Nat) (ps vals : List Nat) (lmRows : List (List Nat)) (acc : Nat),
      (∀ k, k < ps.length → (lmRows.getD k []).getD 0 SCALE_160 = lm160 m (v + k) 0) →
      evalRow01Local.go v ps vals lmRows acc =
        div160 (acc + ∑ k ∈ Finset.range ps.length,
          mul160 (lm160 m (v + k) 0) (vals.getD k SCALE_160) * ps.getD k 0) := by
  intro v ps
  induction ps generalizing v with
  | nil => intro _ _ _ _; simp [evalRow01Local.go]
  | cons p ps' ih =>
    intro vals lmRows acc hlm
    have h0 : (lmRows.getD 0 []).getD 0 SCALE_160 = lm160 m v 0 := by
      simpa using hlm 0 (by simp)
    have hnext : ∀ k, k < ps'.length →
        (lmRows.tail.getD k []).getD 0 SCALE_160 = lm160 m (v + 1 + k) 0 := by
      intro k hk
      have hk1 := hlm (k + 1) (by simp; omega)
      cases lmRows with
      | nil => simpa [show v + (k + 1) = v + 1 + k by omega] using hk1
      | cons row rs => simpa [show v + (k + 1) = v + 1 + k by omega] using hk1
    have hstep : evalRow01Local.go v (p :: ps') vals lmRows acc =
        evalRow01Local.go (v + 1) ps' vals.tail lmRows.tail
          (acc + mul160 ((lmRows.getD 0 []).getD 0 SCALE_160) (vals.getD 0 SCALE_160) * p) := by
      cases vals with
      | nil =>
        cases lmRows with
        | nil =>
          change evalRow01Local.go (v + 1) ps' [] [] (acc + SCALE_160 * p) = _
          simp only [List.tail_nil, List.getD_nil]
          rw [mul160_scale_left, min_self]
        | cons row rs =>
          change evalRow01Local.go (v + 1) ps' [] rs (acc + min (row.getD 0 SCALE_160) SCALE_160 * p) = _
          simp only [List.tail_nil, List.tail_cons, List.getD_cons_zero, List.getD_nil]
          rw [mul160_scale_right]
      | cons x xs =>
        cases lmRows with
        | nil =>
          change evalRow01Local.go (v + 1) ps' xs [] (acc + min x SCALE_160 * p) = _
          simp only [List.tail_nil, List.tail_cons, List.getD_cons_zero, List.getD_nil]
          rw [mul160_scale_left]
        | cons row rs =>
          rfl
    have hvs : ∀ k, vals.tail.getD k SCALE_160 = vals.getD (k + 1) SCALE_160 := by
      intro k; cases vals <;> rfl
    rw [hstep, h0, ih (v + 1) vals.tail lmRows.tail _ hnext]
    congr 1
    rw [List.length_cons, Finset.sum_range_succ']
    have hsum : (∑ k ∈ Finset.range ps'.length,
          mul160 (lm160 m (v + 1 + k) 0) (vals.tail.getD k SCALE_160) * ps'.getD k 0) =
        ∑ k ∈ Finset.range ps'.length,
          mul160 (lm160 m (v + (k + 1)) 0) (vals.getD (k + 1) SCALE_160) * (p :: ps').getD (k + 1) 0 :=
      Finset.sum_congr rfl fun k _ => by rw [hvs k, show v + 1 + k = v + (k + 1) by omega]; rfl
    have h0' : mul160 (lm160 m (v + 0) 0) (vals.getD 0 SCALE_160) * (p :: ps').getD 0 0 =
        mul160 (lm160 m v 0) (vals.getD 0 SCALE_160) * p := rfl
    rw [hsum, h0', Nat.add_assoc, Nat.add_comm (mul160 (lm160 m v 0) (vals.getD 0 SCALE_160) * p)]

theorem evalRow01Local_sound (m : Nat) {f : Nat → ℚ} {vals : List Nat}
    (hf0 : ∀ v ≤ m, 0 ≤ f v) (hf1 : ∀ v ≤ m, f v ≤ 1)
    (hvals : ∀ v ≤ m, f v ≤ (vals.getD v SCALE_160 : ℚ) / SCALE_160) :
    avgQ (1 / 8) m (fun v => probMidCov 0 m v 0 * f v) ≤
      (evalRow01Local m (binomPtsPow2 m 3) vals : ℚ) / SCALE_160 := by
  have hlm : ∀ k, k < (binomPtsPow2 m 3).length →
      ((if m ≤ MID_M_CAP then lm160ByM m else []).getD k []).getD 0 SCALE_160 = lm160 m (0 + k) 0 := by
    intro k hk
    rw [binomPtsPow2_length] at hk
    simp only [Nat.zero_add]
    unfold lm160
    by_cases hm : m ≤ MID_M_CAP
    · rw [if_pos hm, if_pos ⟨hm, by omega, by unfold MID_R_CAP; omega⟩]
    · rw [if_neg hm, if_neg (fun h => hm h.1)]; simp
  unfold evalRow01Local
  rw [evalRow01Local_go_eq m 0 (binomPtsPow2 m 3) vals _ 0 hlm, binomPtsPow2_length, Nat.zero_add]
  apply div160_sound (avgQ_le_one (by norm_num) (by norm_num) m fun v hv =>
    mul_le_one₀ (probMidCov_le_one 0 m v 0) (hf0 v hv) (hf1 v hv))
  rw [avgQ_eq_sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun v hv => ?_
  have hvm : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
  have hp := binomPtsPow2_sound m 3 v (by decide) hvm
  have hprod : probMidCov 0 m v 0 * f v ≤ (mul160 (lm160 m v 0) (vals.getD v SCALE_160) : ℚ) / SCALE_160 :=
    mul160_sound (probMidCov_nonneg 0 m v 0) (hf0 v hvm) (probMidCov_le_one 0 m v 0) (hf1 v hvm)
      (probMidCov_le_lm160 0 m v 0 hvm) (hvals v hvm)
  have hmul : (Nat.choose m v : ℚ) * (1 / (2 ^ 3 : ℚ)) ^ v * (1 - 1 / (2 ^ 3 : ℚ)) ^ (m - v) *
        (probMidCov 0 m v 0 * f v) ≤
      (((binomPtsPow2 m 3).getD v 0 : ℚ) / SCALE_160) *
        ((mul160 (lm160 m v 0) (vals.getD v SCALE_160) : ℚ) / SCALE_160) :=
    mul_le_mul hp hprod (mul_nonneg (probMidCov_nonneg 0 m v 0) (hf0 v hvm)) (by positivity)
  have h8 : (1 / (2 ^ 3 : ℚ)) = 1 / 8 := by norm_num
  rw [h8] at hmul
  simpa [Nat.cast_mul, div_mul_div_comm, mul_comm] using hmul

/-- Soundness invariant for `dp[z1][m][n2]` in `eval3D160`. -/
def DP3DValid (q z2c z1c mc s : Nat) (dp : List (List (List Nat))) : Prop :=
  dp.length = z1c + 1 ∧
  (∀ z1 ≤ z1c, (dp.getD z1 []).length = min z1 mc + 1) ∧
  (∀ z1 ≤ z1c, ∀ m ≤ min z1 mc, ((dp.getD z1 []).getD m []).length = z2c + 1 - z1) ∧
  (∀ z1 ≤ z1c, ∀ m ≤ min z1 mc, ∀ n2 ≤ z2c - z1,
    exact3DState s (q - (z1 + n2)) n2 (z1 - m) m ≤
      (((dp.getD z1 []).getD m []).getD n2 SCALE_160 : ℚ) / SCALE_160)

theorem initDP3D_valid (q z2c z1c mc : Nat) (h12 : z1c ≤ z2c) :
    DP3DValid q z2c z1c mc 0 (initDP3D z2c z1c mc) := by
  refine ⟨by simp [initDP3D], fun z1 hz1 => ?_, fun z1 hz1 m hm => ?_, fun z1 hz1 m hm n2 hn2 => ?_⟩
  · simp [initDP3D, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hz1]
  · simp [initDP3D, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hz1, Nat.lt_succ_of_le hm]; omega
  · have hget : (((initDP3D z2c z1c mc).getD z1 []).getD m []).getD n2 SCALE_160 = gleaf160 m := by
      simp [initDP3D, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hz1, Nat.lt_succ_of_le hm,
        show n2 < z2c - z1 + 1 by omega]
    rw [hget]
    exact exactGLeaf_le_gleaf160 m

theorem mkBinTable_getD (q sh n : Nat) (hn : n ≤ q) :
    (mkBinTable q sh).getD n [] = binomPtsPow2 n sh := by
  simp [mkBinTable, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hn]

/-- One backward step `stepRow3D` preserves `DP3DValid`. -/
theorem stepRow3D_valid (q z2c z1c mc s : Nat) (h2q : z2c ≤ q) (h12 : z1c ≤ z2c) (hm1 : mc ≤ z1c)
    {dp : List (List (List Nat))} (hdp : DP3DValid q z2c z1c mc s dp) :
    DP3DValid q z2c z1c mc (s + 1) (stepRow3D q z2c z1c mc (mkBinTable q 3) dp) := by
  unfold stepRow3D
  set bin8 := mkBinTable q 3
  set byZ2 := (List.range (z2c + 1)).map fun z2 =>
    let pRem2 := bin8.getD (q - z2) []
    let zp1Hi := min z2 z1c
    let d1 := buildD1 pRem2 dp zp1Hi
    let d1t := transposeD1 d1 (min zp1Hi mc + 1)
    (List.range (zp1Hi + 1)).map fun z1 =>
      let pN2 := bin8.getD (z2 - z1) []
      let mpHi := min z1 mc
      let d2 := buildD2 pN2 d1t mpHi
      (List.range (mpHi + 1)).map fun m =>
        let (wrow, wtail) := wloc160Pair m (z1 - m)
        div160 (zipDotTail wrow d2 (SCALE_160 * wtail))
  have hby_len : byZ2.length = z2c + 1 := by
    dsimp only [byZ2]; simp only [List.length_map, List.length_range]
  have hby_rows : ∀ z2, z2 < byZ2.length → (byZ2.getD z2 []).length = min z2 z1c + 1 := by
    intro z2 hz2
    have hle : z2 ≤ z2c := by rw [hby_len] at hz2; omega
    dsimp only [byZ2]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le hle),
      Option.map_some, Option.getD_some, List.length_map, List.length_range]
  have hby_inner : ∀ z2, z2 < byZ2.length → ∀ z1, z1 < (byZ2.getD z2 []).length →
      ((byZ2.getD z2 []).getD z1 []).length = min z1 mc + 1 := by
    intro z2 hz2 z1 hz1
    have hle2 : z2 ≤ z2c := by rw [hby_len] at hz2; omega
    have hle1 : z1 ≤ min z2 z1c := by have := hby_rows z2 hz2; omega
    dsimp only [byZ2]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (Nat.lt_succ_of_le hle2), List.getElem?_range (Nat.lt_succ_of_le hle1),
      Option.map_some, Option.getD_some, List.length_map, List.length_range]
  have htz_len : (transposeByZ2 byZ2 z1c mc).length = z1c + 1 := by
    have hgo : ∀ (z0 rem : Nat) (cs acc : List (List (List Nat))),
        (transposeByZ2.go mc z0 rem cs acc).length = acc.length + rem := by
      intro z0 rem; induction rem generalizing z0 with
      | zero => intro cs acc; simp [transposeByZ2.go, revList_eq]
      | succ rem' ih => intro cs acc; simp only [transposeByZ2.go]; rw [ih]; simp; omega
    simpa [transposeByZ2] using hgo 0 (z1c + 1) byZ2 []
  have htz_m_len : ∀ z1 ≤ z1c, ((transposeByZ2 byZ2 z1c mc).getD z1 []).length = min z1 mc + 1 := by
    have hgo : ∀ (rem z0 : Nat) (cs acc : List (List (List Nat))),
        ∀ j < rem, ((transposeByZ2.go mc z0 rem cs acc).getD (acc.length + j) []).length = min (z0 + j) mc + 1 := by
      intro rem; induction rem with
      | zero => intro _ _ _ j hj; omega
      | succ rem' ih =>
        intro z0 cs acc j hj
        simp only [transposeByZ2.go]
        have hacc : ∀ (m0 z' : Nat) (c' a' : List (List (List Nat))) (idx : Nat), idx < a'.length →
            (transposeByZ2.go mc z' m0 c' a').getD idx [] = a'.reverse.getD idx [] := by
          clear ih; intro m0; induction m0 with
          | zero => intro _ _ _ _ _; simp [transposeByZ2.go, revList_eq]
          | succ m0' ih0 =>
            intro z' c' a' idx hidx; simp only [transposeByZ2.go]
            rw [ih0 _ _ _ idx (by simp; omega)]
            simp only [List.reverse_cons]
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by simp; omega)]
        cases j with
        | zero =>
          simp only [Nat.add_zero]
          rw [hacc rem' (z0 + 1) (peelRowMat cs [] []).2 (transposeD1 (peelRowMat cs [] []).1 (min z0 mc + 1) :: acc)
            acc.length (by simp)]
          simp only [List.reverse_cons, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by simp), List.length_reverse, Nat.sub_self]
          simp only [List.getElem?_cons_zero, Option.getD_some]
          have htd : ∀ (r0 : Nat) (c0 a0 : List (List Nat)), (transposeD1.go r0 c0 a0).length = a0.length + r0 := by
            intro r0; induction r0 with
            | zero => intro _ _; simp [transposeD1.go, revList_eq]
            | succ r0' ihr => intro _ _; simp only [transposeD1.go]; rw [ihr]; simp; omega
          simpa [transposeD1] using htd (min z0 mc + 1) _ []
        | succ j' =>
          have := ih (z0 + 1) (peelRowMat cs [] []).2 (transposeD1 (peelRowMat cs [] []).1 (min z0 mc + 1) :: acc) j' (by omega)
          simpa [show acc.length + 1 + j' = acc.length + (j' + 1) by omega,
                 show z0 + 1 + j' = z0 + (j' + 1) by omega] using this
    intro z1 hz1
    unfold transposeByZ2
    simpa using hgo (z1c + 1) 0 byZ2 [] z1 (by omega)
  refine ⟨htz_len, htz_m_len, fun z1 hz1 m hm => ?_, fun z1 hz1 m hm n2 hn2 => ?_⟩
  · have hsp := transposeByZ2_go_spec (z1c + 1) 0 byZ2 [] z2c z1c mc (by omega)
      (fun i hi => by simpa using hby_rows i hi)
      (fun i hi k hk => by simpa using hby_inner i hi k hk) (by omega) z1 (by omega) (by omega) m (by simpa using hm)
    unfold transposeByZ2
    simpa using hsp.1
  · have hsp := transposeByZ2_go_spec (z1c + 1) 0 byZ2 [] z2c z1c mc (by omega)
      (fun i hi => by simpa using hby_rows i hi)
      (fun i hi k hk => by simpa using hby_inner i hi k hk) (by omega) z1 (by omega) (by omega) m (by simpa using hm)
    have hget := hsp.2 n2 (by omega)
    simp only [List.length_nil, Nat.zero_add] at hget
    unfold transposeByZ2
    rw [hget]
    set z2 := z1 + n2
    have hz2_le : z2 ≤ z2c := by omega
    have hz1_le : z1 ≤ min z2 z1c := by omega
    have hm_le : m ≤ min z1 mc := hm
    have hcell : ((byZ2.getD z2 []).getD z1 []).getD m SCALE_160 =
        let pRem2 := bin8.getD (q - z2) []
        let zp1Hi := min z2 z1c
        let d1 := buildD1 pRem2 dp zp1Hi
        let d1t := transposeD1 d1 (min zp1Hi mc + 1)
        let pN2 := bin8.getD (z2 - z1) []
        let mpHi := min z1 mc
        let d2 := buildD2 pN2 d1t mpHi
        let (wrow, wtail) := wloc160Pair m (z1 - m)
        div160 (zipDotTail wrow d2 (SCALE_160 * wtail)) := by
      dsimp only [byZ2]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (Nat.lt_succ_of_le hz2_le),
        List.getElem?_range (Nat.lt_succ_of_le hz1_le),
        List.getElem?_range (Nat.lt_succ_of_le hm_le),
        Option.map_some, Option.getD_some]
    rw [hcell]
    dsimp only
    set pRem2 := bin8.getD (q - z2) []
    set zp1Hi := min z2 z1c
    set d1 := buildD1 pRem2 dp zp1Hi
    set d1t := transposeD1 d1 (min zp1Hi mc + 1)
    set pN2 := bin8.getD (z2 - z1) []
    set mpHi := min z1 mc
    set d2 := buildD2 pN2 d1t mpHi
    have hpRem2 : pRem2 = binomPtsPow2 (q - z2) 3 := mkBinTable_getD q 3 (q - z2) (by omega)
    have hpN2 : pN2 = binomPtsPow2 (z2 - z1) 3 := mkBinTable_getD q 3 (z2 - z1) (by omega)
    have hsub_n2 : z2 - z1 = n2 := by omega
    -- Bound Step 1 (D1): for zp1 ≤ zp1Hi, mp ≤ min zp1 mc:
    have hd1_len : d1.length = zp1Hi + 1 := by
      simp [d1, buildD1, takeN_eq, hdp.1]; omega
    have hd1_rows : ∀ zp1 ≤ zp1Hi, (d1.getD zp1 []).length = min zp1 mc + 1 := by
      intro zp1 hzp1
      have hzp1' : zp1 ≤ z1c := by omega
      have hget1 : d1.getD zp1 [] = (dp.getD zp1 []).map (fun dpRow => div160 (zipDotTail pRem2 dpRow 0)) := by
        simp [d1, buildD1, takeN_eq, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hzp1,
          show zp1 < dp.length by rw [hdp.1]; omega]
      rw [hget1, List.length_map, hdp.2.1 zp1 hzp1']
    have hd1_bound : ∀ zp1 ≤ zp1Hi, ∀ mp ≤ min zp1 mc,
        avgQ (1 / 8) (q - z2) (fun b2 => exact3DState s (q - (zp1 + b2)) b2 (zp1 - mp) mp) ≤
          ((d1.getD zp1 []).getD mp SCALE_160 : ℚ) / SCALE_160 := by
      intro zp1 hzp1 mp hmp
      have hzp1' : zp1 ≤ z1c := by omega
      have hget1 : (d1.getD zp1 []).getD mp SCALE_160 =
          div160 (zipDotTail (binomPtsPow2 (q - z2) 3) ((dp.getD zp1 []).getD mp []) 0) := by
        rw [← hpRem2]
        have hzp1_lt : zp1 < dp.length := by rw [hdp.1]; omega
        have hmp_lt : mp < dp[zp1].length := by
          have := hdp.2.1 zp1 hzp1'
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hzp1_lt, Option.getD_some] at this
          omega
        simp [d1, buildD1, takeN_eq, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hzp1,
          hzp1_lt, hmp_lt]
      rw [hget1]
      have h8 : (1 / 8 : ℚ) = 1 / (2 ^ 3 : ℚ) := by norm_num
      rw [h8]
      refine avgQ_pow2_le_zipDotTail (q - z2) 3 (by decide)
        (fun b2 _ => exact3DState_nonneg s _ b2 (zp1 - mp) mp)
        (fun b2 _ => exact3DState_le_one s _ b2 (zp1 - mp) mp) fun b2 hb2 => ?_
      by_cases hb2c : b2 ≤ z2c - zp1
      · exact hdp.2.2.2 zp1 hzp1' mp hmp b2 hb2c
      · have hdef : ((dp.getD zp1 []).getD mp []).getD b2 SCALE_160 = SCALE_160 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hdp.2.2.1 zp1 hzp1' mp hmp]; omega)]; rfl
        rw [hdef, div_self (ne_of_gt scale160_pos_q)]
        exact exact3DState_le_one s _ b2 (zp1 - mp) mp
    -- Bound Step 2 (D2): for mp ≤ mpHi:
    have hd2_bound : ∀ mp ≤ z1,
        avgQ (1 / 8) n2 (fun b1 => avgQ (1 / 8) (q - z2) (fun b2 => exact3DState s (q - (mp + b1 + b2)) b2 b1 mp)) ≤
          (d2.getD mp SCALE_160 : ℚ) / SCALE_160 := by
      intro mp hmp_z1
      by_cases hmp : mp ≤ mpHi
      · have hget2 : d2.getD mp SCALE_160 =
            div160 (zipDotTail (binomPtsPow2 n2 3) (d1t.getD mp []) 0) := by
          rw [← hsub_n2, ← hpN2]
          have hd1t_len : d1t.length = min zp1Hi mc + 1 := by
            have htd : ∀ (r0 : Nat) (c0 a0 : List (List Nat)), (transposeD1.go r0 c0 a0).length = a0.length + r0 := by
              intro r0; induction r0 with
              | zero => intro _ _; simp [transposeD1.go, revList_eq]
              | succ r0' ihr => intro _ _; simp only [transposeD1.go]; rw [ihr]; simp; omega
            simpa [d1t, transposeD1] using htd (min zp1Hi mc + 1) d1 []
          simp [d2, buildD2, takeN_eq, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hmp,
            show mp < d1t.length by rw [hd1t_len]; omega]
        rw [hget2]
        have h8 : (1 / 8 : ℚ) = 1 / (2 ^ 3 : ℚ) := by norm_num
        rw [h8]
        refine avgQ_pow2_le_zipDotTail n2 3 (by decide)
          (fun b1 _ => avgQ_nonneg (by norm_num) (by norm_num) _ fun b2 _ => exact3DState_nonneg s _ b2 b1 mp)
          (fun b1 _ => avgQ_le_one (by norm_num) (by norm_num) _ fun b2 _ => exact3DState_le_one s _ b2 b1 mp)
          fun b1 hb1 => ?_
        by_cases hb1c : mp + b1 ≤ zp1Hi
        · have htr := transposeD1_getD d1 zp1Hi mc hd1_len hd1_rows (min zp1Hi mc + 1) mp b1
            (by omega) (by omega) hb1c
          rw [htr]
          have hsub : (mp + b1) - mp = b1 := by omega
          rw [← h8]
          simpa [hsub] using hd1_bound (mp + b1) hb1c mp (by omega)
        · have htr_len := transposeD1_row_length d1 zp1Hi mc hd1_len hd1_rows (min zp1Hi mc + 1) mp
            (by omega) (by omega)
          have hdef : (d1t.getD mp []).getD b1 SCALE_160 = SCALE_160 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [htr_len]; omega)]; rfl
          rw [hdef, div_self (ne_of_gt scale160_pos_q)]
          exact avgQ_le_one (by norm_num) (by norm_num) _ fun b2 _ => exact3DState_le_one s _ b2 b1 mp
      · have hdef : d2.getD mp SCALE_160 = SCALE_160 := by
          have hd1t_len : d1t.length = min zp1Hi mc + 1 := by
            have htd : ∀ (r0 : Nat) (c0 a0 : List (List Nat)), (transposeD1.go r0 c0 a0).length = a0.length + r0 := by
              intro r0; induction r0 with
              | zero => intro _ _; simp [transposeD1.go, revList_eq]
              | succ r0' ihr => intro _ _; simp only [transposeD1.go]; rw [ihr]; simp; omega
            simpa [d1t, transposeD1] using htd (min zp1Hi mc + 1) d1 []
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [d2, buildD2, takeN_eq, hd1t_len]; omega)]; rfl
        rw [hdef, div_self (ne_of_gt scale160_pos_q)]
        exact avgQ_le_one (by norm_num) (by norm_num) _ fun b1 _ =>
          avgQ_le_one (by norm_num) (by norm_num) _ fun b2 _ => exact3DState_le_one s _ b2 b1 mp
    -- Step 3 (Wloc): match exact3DState (s + 1) with exactWloc m (z1 - m) g!
    have heq_state : exact3DState (s + 1) (q - z2) n2 (z1 - m) m =
        exactWloc m (z1 - m) fun mp =>
          avgQ (1 / 8) n2 fun b1 => avgQ (1 / 8) (q - z2) fun b2 =>
            exact3DState s (q - (mp + b1 + b2)) b2 b1 mp := by
      simp only [exact3DState, exactWloc]
      refine avgQ_congr (1 / 8) m fun v hv => avgQ_congr (1 / 8) (z1 - m) fun a ha => ?_
      congr 1
      refine avgQ_congr (1 / 8) n2 fun b1 hb1 => avgQ_congr (1 / 8) (q - z2) fun b2 hb2 => ?_
      rw [show (m - v) + (z1 - m - a) + (n2 - b1) + (q - z2 - b2) = q - (v + a + b1 + b2) by omega]
    rw [heq_state]
    exact exactWloc_le_wloc160 m (z1 - m)
      (fun mp _ => avgQ_nonneg (by norm_num) (by norm_num) n2 fun b1 _ =>
        avgQ_nonneg (by norm_num) (by norm_num) (q - z2) fun b2 _ => exact3DState_nonneg s _ b2 b1 mp)
      (fun mp _ => avgQ_le_one (by norm_num) (by norm_num) n2 fun b1 _ =>
        avgQ_le_one (by norm_num) (by norm_num) (q - z2) fun b2 _ => exact3DState_le_one s _ b2 b1 mp)
      (fun mp hmp => hd2_bound mp (by omega))

/-- **Master 3D DP Soundness Theorem**: `exact3D q ≤ eval3D160 q z2c z1c mc / 2^160`! -/
theorem eval3D160_sound (q z2c0 z1c0 mc0 : Nat) :
    exact3D q ≤ (eval3D160 q z2c0 z1c0 mc0 : ℚ) / SCALE_160 := by
  unfold eval3D160
  set z2c := min q z2c0
  set z1c := min z2c z1c0
  set mc := min z1c mc0
  set bin8 := mkBinTable q 3
  have hdp14 : DP3DValid q z2c z1c mc 14 (eval3D160.iterRows q z2c z1c mc bin8 14 (initDP3D z2c z1c mc)) := by
    have hiter : ∀ (rem : Nat) (s0 : Nat) (dp : List (List (List Nat))),
        DP3DValid q z2c z1c mc s0 dp →
        DP3DValid q z2c z1c mc (s0 + rem) (eval3D160.iterRows q z2c z1c mc bin8 rem dp) := by
      intro rem; induction rem with
      | zero => intro s0 dp hdp; simpa [eval3D160.iterRows] using hdp
      | succ rem' ih =>
        intro s0 dp hdp
        simp only [eval3D160.iterRows]
        rw [show s0 + (rem' + 1) = (s0 + 1) + rem' by omega]
        exact ih (s0 + 1) _ (stepRow3D_valid q z2c z1c mc s0 (Nat.min_le_left _ _) (Nat.min_le_left _ _) (Nat.min_le_left _ _) hdp)
    simpa using hiter 14 0 _ (initDP3D_valid q z2c z1c mc (Nat.min_le_left _ _))
  set dp2 := eval3D160.iterRows q z2c z1c mc bin8 14 (initDP3D z2c z1c mc)
  unfold closeTop3D
  set dp1ByZ2 := (List.range (q + 1)).map fun z2 =>
    let pRem2 := bin8.getD (q - z2) []
    let d1 := buildD1 pRem2 dp2 z1c
    let d1t := transposeD1 d1 (mc + 1)
    (List.range (z2 + 1)).map fun m1 =>
      let b0 := z2 - m1
      let pB0 := bin8.getD b0 []
      let mpHi := min m1 mc
      let d2 := buildD2 pB0 d1t mpHi
      let pM1 := bin8.getD m1 []
      evalRow01Local m1 pM1 d2
  set dp1 := transposeD1 dp1ByZ2 (q + 1)
  -- Step A: dp1ByZ2[m1 + b0][m1] bounds exact3DRow1 (q - (m1 + b0)) b0 m1!
  have hdp1ByZ2_len : dp1ByZ2.length = q + 1 := by
    dsimp only [dp1ByZ2]; simp only [List.length_map, List.length_range]
  have hdp1ByZ2_rows : ∀ z2 ≤ q, (dp1ByZ2.getD z2 []).length = min z2 q + 1 := by
    intro z2 hz2
    dsimp only [dp1ByZ2]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le hz2),
      Option.map_some, Option.getD_some, List.length_map, List.length_range]
    omega
  have hdp1_bound : ∀ m1 b0, m1 + b0 ≤ q →
      exact3DRow1 (q - (m1 + b0)) b0 m1 ≤ ((dp1.getD m1 []).getD b0 SCALE_160 : ℚ) / SCALE_160 := by
    intro m1 b0 hmb
    have htr := transposeD1_getD dp1ByZ2 q q hdp1ByZ2_len hdp1ByZ2_rows (q + 1) m1 b0
      (by omega) (by omega) hmb
    rw [htr]
    set z2 := m1 + b0
    have hcell : (dp1ByZ2.getD z2 []).getD m1 SCALE_160 =
        let pRem2 := bin8.getD (q - z2) []
        let d1 := buildD1 pRem2 dp2 z1c
        let d1t := transposeD1 d1 (mc + 1)
        let pB0 := bin8.getD b0 []
        let mpHi := min m1 mc
        let d2 := buildD2 pB0 d1t mpHi
        evalRow01Local m1 (bin8.getD m1 []) d2 := by
      dsimp only [dp1ByZ2]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (Nat.lt_succ_of_le hmb),
        List.getElem?_range (show m1 < z2 + 1 by omega),
        Option.map_some, Option.getD_some, show z2 - m1 = b0 by omega]
    rw [hcell, mkBinTable_getD q 3 m1 (by omega)]
    dsimp only
    set pRem2 := bin8.getD (q - z2) []
    set d1 := buildD1 pRem2 dp2 z1c
    set d1t := transposeD1 d1 (mc + 1)
    set d2 := buildD2 (bin8.getD b0 []) d1t (min m1 mc)
    have hd1_len : d1.length = z1c + 1 := by simp [d1, buildD1, takeN_eq, hdp14.1]
    have hd1_rows : ∀ zp1 ≤ z1c, (d1.getD zp1 []).length = min zp1 mc + 1 := by
      intro zp1 hzp1
      have hget1 : d1.getD zp1 [] = (dp2.getD zp1 []).map (fun dpRow => div160 (zipDotTail pRem2 dpRow 0)) := by
        simp [d1, buildD1, takeN_eq, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hzp1,
          show zp1 < dp2.length by rw [hdp14.1]; omega]
      rw [hget1, List.length_map, hdp14.2.1 zp1 hzp1]
    have hd1_bound : ∀ zp1 ≤ z1c, ∀ mp ≤ min zp1 mc,
        avgQ (1 / 8) (q - z2) (fun b2 => exact3DState 14 (q - (zp1 + b2)) b2 (zp1 - mp) mp) ≤
          ((d1.getD zp1 []).getD mp SCALE_160 : ℚ) / SCALE_160 := by
      intro zp1 hzp1 mp hmp
      have hget1 : (d1.getD zp1 []).getD mp SCALE_160 =
          div160 (zipDotTail (binomPtsPow2 (q - z2) 3) ((dp2.getD zp1 []).getD mp []) 0) := by
        rw [← mkBinTable_getD q 3 (q - z2) (by omega)]
        have hlt1 : zp1 < dp2.length := by rw [hdp14.1]; omega
        have hlt2 : mp < (dp2[zp1]'hlt1).length := by
          have := hdp14.2.1 zp1 hzp1
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1, Option.getD_some] at this
          omega
        simp [d1, buildD1, takeN_eq, pRem2, bin8, List.getD_eq_getElem?_getD,
          Nat.lt_succ_of_le hzp1, hlt1, hlt2]
      rw [hget1, show (1 / 8 : ℚ) = 1 / (2 ^ 3 : ℚ) by norm_num]
      refine avgQ_pow2_le_zipDotTail (q - z2) 3 (by decide)
        (fun b2 _ => exact3DState_nonneg 14 _ b2 (zp1 - mp) mp)
        (fun b2 _ => exact3DState_le_one 14 _ b2 (zp1 - mp) mp) fun b2 _ => ?_
      by_cases hb2c : b2 ≤ z2c - zp1
      · exact hdp14.2.2.2 zp1 hzp1 mp hmp b2 hb2c
      · have hdef : ((dp2.getD zp1 []).getD mp []).getD b2 SCALE_160 = SCALE_160 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hdp14.2.2.1 zp1 hzp1 mp hmp]; omega)]; rfl
        rw [hdef, div_self (ne_of_gt scale160_pos_q)]
        exact exact3DState_le_one 14 _ b2 (zp1 - mp) mp
    have hd2_bound : ∀ v1 ≤ m1,
        avgQ (1 / 8) b0 (fun b1 => avgQ (1 / 8) (q - z2) (fun b2 => exact3DState 14 (q - (v1 + b1 + b2)) b2 b1 v1)) ≤
          (d2.getD v1 SCALE_160 : ℚ) / SCALE_160 := by
      intro v1 hv1
      have hd1t_len : d1t.length = mc + 1 := by
        have htd : ∀ (r0 : Nat) (c0 a0 : List (List Nat)), (transposeD1.go r0 c0 a0).length = a0.length + r0 := by
          intro r0; induction r0 with
          | zero => intro _ _; simp [transposeD1.go, revList_eq]
          | succ r0' ihr => intro _ _; simp only [transposeD1.go]; rw [ihr]; simp; omega
        simpa [d1t, transposeD1] using htd (mc + 1) d1 []
      by_cases hv1c : v1 ≤ min m1 mc
      · have hget2 : d2.getD v1 SCALE_160 =
            div160 (zipDotTail (binomPtsPow2 b0 3) (d1t.getD v1 []) 0) := by
          rw [← mkBinTable_getD q 3 b0 (by omega)]
          simp [d2, buildD2, takeN_eq, bin8, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hv1c,
            show v1 < d1t.length by rw [hd1t_len]; omega]
        rw [hget2, show (1 / 8 : ℚ) = 1 / (2 ^ 3 : ℚ) by norm_num]
        refine avgQ_pow2_le_zipDotTail b0 3 (by decide)
          (fun b1 _ => avgQ_nonneg (by norm_num) (by norm_num) _ fun b2 _ => exact3DState_nonneg 14 _ b2 b1 v1)
          (fun b1 _ => avgQ_le_one (by norm_num) (by norm_num) _ fun b2 _ => exact3DState_le_one 14 _ b2 b1 v1)
          fun b1 _ => ?_
        by_cases hb1c : v1 + b1 ≤ z1c
        · have htr := transposeD1_getD d1 z1c mc hd1_len hd1_rows (mc + 1) v1 b1
            (by omega) (by omega) hb1c
          rw [htr, show (1 / (2 ^ 3 : ℚ)) = 1 / 8 by norm_num]
          simpa [show (v1 + b1) - v1 = b1 by omega] using hd1_bound (v1 + b1) hb1c v1 (by omega)
        · have htr_len := transposeD1_row_length d1 z1c mc hd1_len hd1_rows (mc + 1) v1
            (by omega) (by omega)
          have hdef : (d1t.getD v1 []).getD b1 SCALE_160 = SCALE_160 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [htr_len]; omega)]; rfl
          rw [hdef, div_self (ne_of_gt scale160_pos_q)]
          exact avgQ_le_one (by norm_num) (by norm_num) _ fun b2 _ => exact3DState_le_one 14 _ b2 b1 v1
      · have hdef : d2.getD v1 SCALE_160 = SCALE_160 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [d2, buildD2, takeN_eq, hd1t_len]; omega)]; rfl
        rw [hdef, div_self (ne_of_gt scale160_pos_q)]
        exact avgQ_le_one (by norm_num) (by norm_num) _ fun b1 _ =>
          avgQ_le_one (by norm_num) (by norm_num) _ fun b2 _ => exact3DState_le_one 14 _ b2 b1 v1
    have hr1_eq : exact3DRow1 (q - z2) b0 m1 =
        avgQ (1 / 8) m1 fun v1 => probMidCov 0 m1 v1 0 *
          avgQ (1 / 8) b0 fun b1 => avgQ (1 / 8) (q - z2) fun b2 =>
            exact3DState 14 (q - (v1 + b1 + b2)) b2 b1 v1 := by
      unfold exact3DRow1
      refine avgQ_congr (1 / 8) m1 fun v1 hv1 => ?_
      congr 1
      refine avgQ_congr (1 / 8) b0 fun b1 hb1 => avgQ_congr (1 / 8) (q - z2) fun b2 hb2 => ?_
      rw [show (m1 - v1) + (b0 - b1) + (q - z2 - b2) = q - (v1 + b1 + b2) by omega]
    rw [hr1_eq]
    exact evalRow01Local_sound m1
      (fun v1 _ => avgQ_nonneg (by norm_num) (by norm_num) b0 fun b1 _ =>
        avgQ_nonneg (by norm_num) (by norm_num) (q - z2) fun b2 _ => exact3DState_nonneg 14 _ b2 b1 v1)
      (fun v1 _ => avgQ_le_one (by norm_num) (by norm_num) b0 fun b1 _ =>
        avgQ_le_one (by norm_num) (by norm_num) (q - z2) fun b2 _ => exact3DState_le_one 14 _ b2 b1 v1)
      hd2_bound
  -- Step B: Row 0 (`goM0`)!
  have hgoM0 : ∀ (m0 : Nat) (ps : List Nat) (acc : Nat),
      closeTop3D.goM0 q bin8 dp1 m0 ps acc =
        div160 (acc + ∑ k ∈ Finset.range ps.length,
          evalRow01Local (m0 + k) (bin8.getD (m0 + k) [])
            ((takeN (m0 + k + 1) dp1).map fun dp1Row =>
              div160 (zipDotTail (bin8.getD (q - (m0 + k)) []) (takeN (q - (m0 + k) + 1) dp1Row) 0)) *
          ps.getD k 0) := by
    intro m0 ps
    induction ps generalizing m0 with
    | nil => intro acc; simp [closeTop3D.goM0]
    | cons pm0 ps' ih =>
      intro acc
      change closeTop3D.goM0 q bin8 dp1 (m0 + 1) ps' _ = _
      rw [ih (m0 + 1), List.length_cons, Finset.sum_range_succ']
      congr 1
      have hsum : (∑ k ∈ Finset.range ps'.length,
            evalRow01Local (m0 + 1 + k) (bin8.getD (m0 + 1 + k) [])
              ((takeN (m0 + 1 + k + 1) dp1).map fun dp1Row =>
                div160 (zipDotTail (bin8.getD (q - (m0 + 1 + k)) []) (takeN (q - (m0 + 1 + k) + 1) dp1Row) 0)) *
            ps'.getD k 0) =
          ∑ k ∈ Finset.range ps'.length,
            evalRow01Local (m0 + (k + 1)) (bin8.getD (m0 + (k + 1)) [])
              ((takeN (m0 + (k + 1) + 1) dp1).map fun dp1Row =>
                div160 (zipDotTail (bin8.getD (q - (m0 + (k + 1))) []) (takeN (q - (m0 + (k + 1)) + 1) dp1Row) 0)) *
            (pm0 :: ps').getD (k + 1) 0 :=
        Finset.sum_congr rfl fun k _ => by rw [show m0 + 1 + k = m0 + (k + 1) by omega]; rfl
      have h0 : evalRow01Local (m0 + 0) (bin8.getD (m0 + 0) [])
            ((takeN (m0 + 0 + 1) dp1).map fun dp1Row =>
              div160 (zipDotTail (bin8.getD (q - (m0 + 0)) []) (takeN (q - (m0 + 0) + 1) dp1Row) 0)) *
            (pm0 :: ps').getD 0 0 =
          evalRow01Local m0 (bin8.getD m0 [])
            ((takeN (m0 + 1) dp1).map fun dp1Row =>
              div160 (zipDotTail (bin8.getD (q - m0) []) (takeN (q - m0 + 1) dp1Row) 0)) * pm0 := rfl
      rw [hsum, h0, Nat.add_assoc, Nat.add_comm (_ * pm0)]
  rw [hgoM0 0 (bin8.getD q []) 0, mkBinTable_getD q 3 q le_rfl, binomPtsPow2_length, Nat.zero_add]
  apply div160_sound (exact3D_le_one q)
  unfold exact3D
  rw [avgQ_eq_sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun m0 hm0 => ?_
  have hm0_le : m0 ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm0)
  have hp := binomPtsPow2_sound q 3 m0 (by decide) hm0_le
  have h8 : (1 / (2 ^ 3 : ℚ)) = 1 / 8 := by norm_num
  rw [h8] at hp
  have hval0 :
      (avgQ (1 / 8) m0 fun v0 => probMidCov 0 m0 v0 0 *
        avgQ (1 / 8) (q - m0) fun b0 => exact3DRow1 ((m0 - v0) + (q - m0 - b0)) b0 v0) ≤
      (evalRow01Local m0 (bin8.getD m0 [])
        ((takeN (m0 + 1) dp1).map fun dp1Row =>
          div160 (zipDotTail (bin8.getD (q - m0) []) (takeN (q - m0 + 1) dp1Row) 0)) : ℚ) / SCALE_160 := by
    rw [mkBinTable_getD q 3 m0 hm0_le]
    refine evalRow01Local_sound m0
      (fun v0 _ => avgQ_nonneg (by norm_num) (by norm_num) (q - m0) fun b0 _ => by
        rw [exact3DRow1_eq_state15]; exact exact3DState_nonneg 15 _ b0 0 v0)
      (fun v0 _ => avgQ_le_one (by norm_num) (by norm_num) (q - m0) fun b0 _ => by
        rw [exact3DRow1_eq_state15]; exact exact3DState_le_one 15 _ b0 0 v0)
      fun v0 hv0 => ?_
    have hdp1_len : dp1.length = q + 1 := by
      have htd : ∀ (r0 : Nat) (c0 a0 : List (List Nat)), (transposeD1.go r0 c0 a0).length = a0.length + r0 := by
        intro r0; induction r0 with
        | zero => intro _ _; simp [transposeD1.go, revList_eq]
        | succ r0' ihr => intro _ _; simp only [transposeD1.go]; rw [ihr]; simp; omega
      simpa [dp1, transposeD1] using htd (q + 1) dp1ByZ2 []
    have hget_eb : ((takeN (m0 + 1) dp1).map fun dp1Row =>
          div160 (zipDotTail (bin8.getD (q - m0) []) (takeN (q - m0 + 1) dp1Row) 0)).getD v0 SCALE_160 =
        div160 (zipDotTail (binomPtsPow2 (q - m0) 3) (takeN (q - m0 + 1) (dp1.getD v0 [])) 0) := by
      rw [← mkBinTable_getD q 3 (q - m0) (by omega)]
      simp [takeN_eq, bin8, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hv0,
        show v0 < dp1.length by rw [hdp1_len]; omega]
    rw [hget_eb, show (1 / 8 : ℚ) = 1 / (2 ^ 3 : ℚ) by norm_num]
    refine avgQ_pow2_le_zipDotTail (q - m0) 3 (by decide)
      (fun b0 _ => by rw [exact3DRow1_eq_state15]; exact exact3DState_nonneg 15 _ b0 0 v0)
      (fun b0 _ => by rw [exact3DRow1_eq_state15]; exact exact3DState_le_one 15 _ b0 0 v0)
      fun b0 hb0 => ?_
    have hget_b0 : (takeN (q - m0 + 1) (dp1.getD v0 [])).getD b0 SCALE_160 = (dp1.getD v0 []).getD b0 SCALE_160 := by
      rw [takeN_eq, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (Nat.lt_succ_of_le hb0),
          ← List.getD_eq_getElem?_getD]
    rw [hget_b0, show (m0 - v0) + (q - m0 - b0) = q - (v0 + b0) by omega]
    exact hdp1_bound v0 b0 (by omega)
  have hmul := mul_le_mul hp hval0
    (avgQ_nonneg (by norm_num) (by norm_num) m0 fun v0 _ =>
      mul_nonneg (probMidCov_nonneg 0 m0 v0 0)
        (avgQ_nonneg (by norm_num) (by norm_num) (q - m0) fun b0 _ => by
          rw [exact3DRow1_eq_state15]; exact exact3DState_nonneg 15 _ b0 0 v0))
    (by positivity)
  simpa [Nat.zero_add, Nat.cast_mul, div_mul_div_comm, mul_comm] using hmul

/-! ### 3. `mkMat1D160`, `stepMat1D`, `iterMat1D`, and `eval1D160_sound` -/

theorem vecAddScaled_length (a b : List Nat) (s : Nat) : (vecAddScaled a b s).length = a.length := by
  induction a generalizing b with
  | nil => simp [vecAddScaled]
  | cons x xs ih =>
    cases b with
    | nil => simp [vecAddScaled]
    | cons y ys => simp [vecAddScaled, ih]

theorem vecAddScaled_getD (a b : List Nat) (s k : Nat) (hk : k < a.length) :
    (vecAddScaled a b s).getD k 0 = a.getD k 0 + s * b.getD k 0 := by
  induction a generalizing b k with
  | nil => simp at hk
  | cons x xs ih =>
    cases b with
    | nil => cases k <;> simp [vecAddScaled]
    | cons y ys =>
      cases k with
      | zero => simp [vecAddScaled]
      | succ k' => simp only [vecAddScaled, List.getD_cons_succ]; exact ih ys k' (by simpa using hk)

theorem exact1DRow_nonneg (q s m : Nat) : 0 ≤ exact1DRow q s m := by
  induction s generalizing m with
  | zero => exact exactGLeaf_nonneg m
  | succ s ih =>
    exact avgQ_nonneg (by norm_num) (by norm_num) q fun n1 _ =>
      exactWloc_nonneg m n1 fun mp _ => ih mp

theorem exact1DRow_le_one (q s m : Nat) : exact1DRow q s m ≤ 1 := by
  induction s generalizing m with
  | zero => exact exactGLeaf_le_one m
  | succ s ih =>
    exact avgQ_le_one (by norm_num) (by norm_num) q fun n1 _ =>
      exactWloc_le_one m n1 (fun mp _ => exact1DRow_nonneg q s mp) (fun mp _ => ih mp)

/-- Soundness of one standard 1D matrix step `stepMat1D (mkMat1D160 q n1c0 mc0) gVec`. -/
theorem stepMat1D_sound (q n1c0 mc0 : Nat) {g : Nat → ℚ} {gVec : List Nat}
    (hg0 : ∀ mp, 0 ≤ g mp) (hg1 : ∀ mp, g mp ≤ 1)
    (hgv : ∀ mp ≤ min mc0 MID_M_CAP, g mp ≤ (gVec.getD mp SCALE_160 : ℚ) / SCALE_160) :
    ∀ m ≤ min mc0 MID_M_CAP,
      avgQ (1 / 64) q (fun n1 => exactWloc m n1 g) ≤
        ((stepMat1D (mkMat1D160 q n1c0 mc0) gVec).getD m SCALE_160 : ℚ) / SCALE_160 := by
  intro m hm
  set ctx := mkMat1D160 q n1c0 mc0
  set mc := min mc0 MID_M_CAP
  set n1c := min n1c0 MID_R_CAP
  have hgo_spec : ∀ (n1Start : Nat) (ps : List Nat) (accM : List Nat) (accT : Nat),
      accM.length = mc + 1 →
      let res := mkMat1D160.goN1 mc m n1Start ps accM accT
      res.1.length = mc + 1 ∧
      (∀ mp ≤ mc, res.1.getD mp 0 =
        div160 (accM.getD mp 0 + ∑ k ∈ Finset.range ps.length,
          ps.getD k 0 * ((wloc160Pair m (n1Start + k)).1.take (mc + 1)).getD mp 0)) ∧
      res.2 = div160 (accT + ∑ k ∈ Finset.range ps.length,
        ps.getD k 0 * min SCALE_160 ((wloc160Pair m (n1Start + k)).2 +
          ((wloc160Pair m (n1Start + k)).1.drop (mc + 1)).sum)) := by
    intro n1Start ps
    induction ps generalizing n1Start with
    | nil =>
      intro accM accT hlen
      refine ⟨by simp [mkMat1D160.goN1, hlen], fun mp hmp => ?_, by simp [mkMat1D160.goN1]⟩
      simp [mkMat1D160.goN1, List.getD_eq_getElem?_getD, show mp < accM.length by omega]
    | cons pn1 ps' ih =>
      intro accM accT hlen
      simp only [mkMat1D160.goN1, splitSumTail_eq]
      have hmin_eq : min SCALE_160 ((wloc160Pair m n1Start).2 + min SCALE_160 ((wloc160Pair m n1Start).1.drop (mc + 1)).sum) =
          min SCALE_160 ((wloc160Pair m n1Start).2 + ((wloc160Pair m n1Start).1.drop (mc + 1)).sum) := by omega
      rw [hmin_eq]
      have hlen' : (vecAddScaled accM ((wloc160Pair m n1Start).1.take (mc + 1)) pn1).length = mc + 1 := by
        rw [vecAddScaled_length, hlen]
      have hrec := ih (n1Start + 1) (vecAddScaled accM ((wloc160Pair m n1Start).1.take (mc + 1)) pn1)
        (accT + pn1 * min SCALE_160 ((wloc160Pair m n1Start).2 + ((wloc160Pair m n1Start).1.drop (mc + 1)).sum)) hlen'
      refine ⟨hrec.1, fun mp hmp => ?_, ?_⟩
      · rw [hrec.2.1 mp hmp, vecAddScaled_getD accM _ pn1 mp (by omega), List.length_cons, Finset.sum_range_succ']
        congr 1
        have hsum : (∑ k ∈ Finset.range ps'.length,
              ps'.getD k 0 * ((wloc160Pair m (n1Start + 1 + k)).1.take (mc + 1)).getD mp 0) =
            ∑ k ∈ Finset.range ps'.length,
              (pn1 :: ps').getD (k + 1) 0 * ((wloc160Pair m (n1Start + (k + 1))).1.take (mc + 1)).getD mp 0 :=
          Finset.sum_congr rfl fun k _ => by rw [show n1Start + 1 + k = n1Start + (k + 1) by omega]; rfl
        have h0 : (pn1 :: ps').getD 0 0 * ((wloc160Pair m (n1Start + 0)).1.take (mc + 1)).getD mp 0 =
            pn1 * ((wloc160Pair m n1Start).1.take (mc + 1)).getD mp 0 := rfl
        rw [hsum, h0, Nat.add_assoc, Nat.add_comm (pn1 * _)]
      · rw [hrec.2.2, List.length_cons, Finset.sum_range_succ']
        congr 1
        have hsum : (∑ k ∈ Finset.range ps'.length,
              ps'.getD k 0 * min SCALE_160 ((wloc160Pair m (n1Start + 1 + k)).2 +
                ((wloc160Pair m (n1Start + 1 + k)).1.drop (mc + 1)).sum)) =
            ∑ k ∈ Finset.range ps'.length,
              (pn1 :: ps').getD (k + 1) 0 * min SCALE_160 ((wloc160Pair m (n1Start + (k + 1))).2 +
                ((wloc160Pair m (n1Start + (k + 1))).1.drop (mc + 1)).sum) :=
          Finset.sum_congr rfl fun k _ => by rw [show n1Start + 1 + k = n1Start + (k + 1) by omega]; rfl
        have h0 : (pn1 :: ps').getD 0 0 * min SCALE_160 ((wloc160Pair m (n1Start + 0)).2 +
              ((wloc160Pair m (n1Start + 0)).1.drop (mc + 1)).sum) =
            pn1 * min SCALE_160 ((wloc160Pair m n1Start).2 + ((wloc160Pair m n1Start).1.drop (mc + 1)).sum) := rfl
        rw [hsum, h0, Nat.add_assoc, Nat.add_comm (pn1 * _)]
  -- Step 1: Identify `(stepMat1D ctx gVec).getD m SCALE_160`
  have hstep_go : ∀ (ms : List (List Nat)) (ts : List Nat) (k : Nat),
      ms.length = ts.length → k < ms.length →
      (stepMat1D.go gVec ms ts).getD k SCALE_160 =
        div160 (zipDotTail (ms.getD k []) gVec (SCALE_160 * ts.getD k 0)) := by
    intro ms; induction ms with
    | nil => intro _ _ _ hk; simp at hk
    | cons mRow mRows ihm =>
      intro ts k hlen hk
      cases ts with
      | nil => simp at hlen
      | cons t ts' =>
        cases k with
        | zero => simp [stepMat1D.go]
        | succ k' => simp only [stepMat1D.go, List.getD_cons_succ]; exact ihm ts' k' (by simpa using hlen) (by simpa using hk)
  have hctx_mlen : ctx.matM.length = mc + 1 := by simp [ctx, mkMat1D160, mc]
  have hctx_tlen : ctx.vecT.length = mc + 1 := by simp [ctx, mkMat1D160, mc]
  have hget_step : (stepMat1D ctx gVec).getD m SCALE_160 =
      div160 (zipDotTail (ctx.matM.getD m []) gVec (SCALE_160 * ctx.vecT.getD m 0)) :=
    hstep_go ctx.matM ctx.vecT m (by rw [hctx_mlen, hctx_tlen]) (by omega)
  rw [hget_step]
  apply div160_sound (avgQ_le_one (by norm_num) (by norm_num) q fun n1 _ =>
    exactWloc_le_one m n1 (fun mp _ => hg0 mp) (fun mp _ => hg1 mp))
  -- Step 2: Unpack `ctx.matM.getD m []` and `ctx.vecT.getD m 0` via `hgo_spec`
  have hp64 : ctx.p64 = (binomPtsPow2 q 6).take (min q n1c + 1) ∧
      ctx.tail64 = min SCALE_160 ((binomPtsPow2 q 6).drop (min q n1c + 1)).sum := by
    simp [ctx, mkMat1D160, splitSumTail_eq, n1c]
  have hres := hgo_spec 0 ctx.p64 (List.replicate (mc + 1) 0) (SCALE_160 * ctx.tail64) (by simp)
  have hm_row : ctx.matM.getD m [] = (mkMat1D160.goN1 mc m 0 ctx.p64 (List.replicate (mc + 1) 0) (SCALE_160 * ctx.tail64)).1 := by
    simp [ctx, mkMat1D160, mc, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hm]
  have ht_val : ctx.vecT.getD m 0 = (mkMat1D160.goN1 mc m 0 ctx.p64 (List.replicate (mc + 1) 0) (SCALE_160 * ctx.tail64)).2 := by
    simp [ctx, mkMat1D160, mc, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hm]
  rw [zipDotTail_eq, hm_row, ht_val, hres.1]
  -- Bound avgQ (1/64) q (fun n1 => exactWloc m n1 g) by splitting n1 at min q n1c + 1!
  have hp64_len : ctx.p64.length = min q n1c + 1 := by
    rw [hp64.1, List.length_take, binomPtsPow2_length]; omega
  rw [avgQ_eq_sum]
  have hsplit_q : q + 1 = (min q n1c + 1) + (q - min q n1c) := by omega
  rw [hsplit_q, Finset.sum_range_add]
  -- Helper: div160 acc * SCALE_160 ≥ acc when acc ≤ SCALE_160^2, or div160 acc = SCALE_160!
  -- Actually simpler: for EVERY n1 ≤ min q n1c, exactWloc m n1 g ≤
  --   (∑ mp ≤ mc, (wloc160Pair m n1).1.take (mc+1)[mp] * gVec[mp] + wt * SCALE_160) / SCALE_160^2!
  -- Wait: if ctx.vecT.getD m 0 = SCALE_160, RHS ≥ 1 ≥ LHS immediately!
  by_cases hTcap : (mkMat1D160.goN1 mc m 0 ctx.p64 (List.replicate (mc + 1) 0) (SCALE_160 * ctx.tail64)).2 = SCALE_160
  · rw [hTcap]
    have h1 : (1 : ℚ) ≤ ((SCALE_160 * SCALE_160 + ∑ k ∈ Finset.range (mc + 1),
          gVec.getD k SCALE_160 *
            (mkMat1D160.goN1 mc m 0 ctx.p64 (List.replicate (mc + 1) 0) (SCALE_160 * ctx.tail64)).1.getD k 0 : Nat) : ℚ) / (SCALE_160 * SCALE_160) := by
      have hS := scale160_pos_q
      rw [one_le_div (by positivity)]
      exact_mod_cast Nat.le_add_right (SCALE_160 * SCALE_160) _
    have havg1 : (∑ x ∈ Finset.range (min q n1c + 1),
          (Nat.choose q x : ℚ) * (1 / 64 : ℚ) ^ x * (1 - 1 / 64 : ℚ) ^ (q - x) * exactWloc m x g) +
        (∑ x ∈ Finset.range (q - min q n1c),
          (Nat.choose q (min q n1c + 1 + x) : ℚ) * (1 / 64 : ℚ) ^ (min q n1c + 1 + x) *
            (1 - 1 / 64 : ℚ) ^ (q - (min q n1c + 1 + x)) * exactWloc m (min q n1c + 1 + x) g) ≤ 1 := by
      have := avgQ_le_one (p := 1 / 64) (by norm_num) (by norm_num) q
        (fun n1 _ => exactWloc_le_one m n1 (fun mp _ => hg0 mp) (fun mp _ => hg1 mp))
      rw [avgQ_eq_sum, hsplit_q, Finset.sum_range_add] at this
      exact this
    exact havg1.trans h1
  · -- When T[m] < SCALE_160, BOTH tail64 < SCALE_160 AND div160 did NOT saturate on T[m]!
    -- And for any mp where M[m][mp] saturated to SCALE_160, wait: even if M[m][mp] = SCALE_160,
    -- each sum term has ∑_k p[k] * w[k] ≤ M[m][mp] * SCALE_160 UNLESS M[m][mp] saturated!
    -- Wait: can ∑_{n1} p64[n1] * wloc[m][n1][mp] EVER exceed SCALE_160^2?
    -- Since ∑_n1 p64[n1] ≤ 1 + q/2^160 and wloc ≤ SCALE_160, if it DOES exceed SCALE_160^2,
    -- div160 saturates to SCALE_160, and if gVec[mp] = 0 that's fine too (0 ≤ 0)!
    -- Actually, wait: for ANY x : Nat, div160_mul_ge: if acc ≤ SCALE_160^2 then acc ≤ div160 acc * SCALE_160;
    -- what if acc > SCALE_160^2? Then (ctx.matM[m][mp] = SCALE_160) while (∑_n1 p64[n1] * w[n1][mp]) / SCALE_160^2 ≥ 1,
    -- AND in that case `exactWloc m n1 g` is bounded by `g(mp)` weighted by `Pr[mp] ≤ 1`!
    -- EVEN SIMPLER: check whether `accM_k ≤ SCALE_160 * SCALE_160`? Not needed!
    -- Just bound `Pr[Bin(q, 1/64) = n1] * exactWloc m n1 g`:
    -- Wait: in `exactWloc_le_wloc160`, `exactWloc m n1 g ≤ (wt * S + ∑ mp ≤ mc, w[mp] * gCap[mp]) / S^2`,
    -- and we ALREADY know `∑_{n1 ≤ n1c} Pr[n1] * Pr[mp | n1] ≤ 1` (probability!), so the TRUE rational coefficient
    -- `c(mp) := ∑_{n1 ≤ n1c} Pr[n1] * (w[n1][mp] / S) ≤ 1`!
    -- Wait: could `w[n1][mp] / S` slightly exceed `Pr[mp | n1]` by `1/2^160` so `c(mp) > 1`? Only if `Pr[mp | n1] ≈ 1` (e.g. `mp = 0` at `m = 0`), in which case `g(0) ≤ gVec[0] / S` AND `c(mp) ≤ 1` IS STILL TRUE for the true probability `Pr[mp]`!!
    -- AHA!! Look at that: for `exactWloc m n1 g`:
    --   `exactWloc m n1 g = ∑_{mp ≤ mc} Pr_w(m, n1, mp) * g(mp) + ∑_{mp > mc} Pr_w(m, n1, mp) * g(mp)`
    --   where `Pr_w(m, n1, mp) = ∑_{v+a=mp} Bin(m,1/8)[v] * Bin(n1,1/8)[a] * probMidCov(m,v,n1-a)`!
    --   Notice `∑_{mp} Pr_w(m, n1, mp) ≤ 1` AND `Pr_w(m, n1, mp) ≤ wloc[m][n1][mp] / S`!
    --   AND THEREFORE `∑_{n1 ≤ n1c} Bin(q,1/64)[n1] * Pr_w(m, n1, mp) ≤ 1` ALWAYS (it is a TRUE probability ≤ 1!!)!
    --   SO `div160_sound` APPLIES DIRECTLY TO `∑_{n1 ≤ n1c} Bin(q,1/64)[n1] * Pr_w(m, n1, mp)` WITH `hx1 : ≤ 1`!!
    --   ZERO SATURATION EDGE CASES!!
    -- Let's define `wProb m n1 mp : ℚ` right here (5 lines!) and use `div160_sound` on EACH `mp` AND on `T[m]`!
    let wProb : Nat → Nat → ℚ := fun n1 mp =>
      ∑ v ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (n1 + 1),
        if v + a = mp then
          (Nat.choose m v : ℚ) * (1 / 8 : ℚ) ^ v * (1 - 1 / 8 : ℚ) ^ (m - v) *
          ((Nat.choose n1 a : ℚ) * (1 / 8 : ℚ) ^ a * (1 - 1 / 8 : ℚ) ^ (n1 - a)) *
          probMidCov 0 m v (n1 - a)
        else 0
    have hwProb_nonneg : ∀ n1 mp, 0 ≤ wProb n1 mp := fun n1 mp =>
      Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun a _ => by
        split_ifs
        · exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (probMidCov_nonneg 0 m v (n1 - a))
        · exact le_rfl
    have hwProb_sum_le_one : ∀ n1, ∑ mp ∈ Finset.range (m + n1 + 1), wProb n1 mp ≤ 1 := by
      intro n1
      have h1 : ∑ mp ∈ Finset.range (m + n1 + 1), wProb n1 mp = exactWloc m n1 (fun _ => 1) := by
        unfold exactWloc wProb
        rw [avgQ_eq_sum]
        simp_rw [avgQ_eq_sum, Finset.mul_sum, mul_one]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hmem : v + a ∈ Finset.range (m + n1 + 1) := by
          have := Finset.mem_range.mp hv; have := Finset.mem_range.mp ha
          exact Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single (v + a)]
        · rw [if_pos rfl]; ring
        · intro mp _ hne; rw [if_neg (Ne.symm hne)]
        · intro hnot; exact absurd hmem hnot
      rw [h1]
      exact exactWloc_le_one m n1 (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
    have hexact_eq : ∀ n1, exactWloc m n1 g = ∑ mp ∈ Finset.range (m + n1 + 1), wProb n1 mp * g mp := by
      intro n1
      symm
      unfold exactWloc wProb
      rw [avgQ_eq_sum]
      simp_rw [avgQ_eq_sum, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hmem : v + a ∈ Finset.range (m + n1 + 1) := by
        have := Finset.mem_range.mp hv; have := Finset.mem_range.mp ha
        exact Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (v + a)]
      · rw [if_pos rfl]; ring
      · intro mp _ hne; rw [if_neg (Ne.symm hne), zero_mul]
      · intro hnot; exact absurd hmem hnot
    -- Bound each wProb n1 mp (mp ≤ mc) by ((wloc160Pair m n1).1.take (mc+1)).getD mp 0 / SCALE_160,
    -- and tail ∑_{mp > mc} wProb n1 mp by min SCALE_160 ((wloc160Pair m n1).2 + drop.sum) / SCALE_160!
    have hwProb_le : ∀ n1 ≤ min q n1c, ∀ mp ≤ mc,
        wProb n1 mp ≤ (((wloc160Pair m n1).1.take (mc + 1)).getD mp 0 : ℚ) / SCALE_160 := by
      intro n1 hn1 mp hmp
      have hm_cap : m ≤ MID_M_CAP := by omega
      have hn1_cap : n1 ≤ MID_R_CAP := by omega
      have hchk := checkWlocEntry_of_le m n1 hm_cap hn1_cap
      unfold checkWlocEntry at hchk
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
      have hpair : wloc160Pair m n1 = (wloc160ByM m).getD n1 ([], SCALE_160) := by
        unfold wloc160Pair; rw [if_pos ⟨hm_cap, hn1_cap⟩]
      rw [hpair]
      set p := (wloc160ByM m).getD n1 ([], SCALE_160)
      by_cases hmp_mn : mp ≤ m + n1
      · have hmp_hi : mp ≤ min (m + n1) MID_M_CAP := by omega
        have h1 := List.all_eq_true.mp hchk.1.1.2 mp (List.mem_range.mpr (by omega))
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        have hpt : wlocNumAt m n1 mp ≤ p.1.getD mp SCALE_160 * 8 ^ (m + n1) := by
          have hsh := h1.1
          rw [Nat.shiftLeft_eq, show 2 ^ (3 * (m + n1)) = 8 ^ (m + n1) by rw [pow_mul]; norm_num] at hsh
          exact hsh
        have hget : (p.1.take (mc + 1)).getD mp 0 = p.1.getD mp SCALE_160 := by
          have hlt : mp < p.1.length := by rw [hchk.1.1.1]; omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (Nat.lt_succ_of_le hmp),
                List.getElem?_eq_getElem hlt]
        rw [hget]
        -- Bound wProb n1 mp ≤ wlocNumAt m n1 mp / (8^(m+n1) * SCALE_160)
        have hnum : wProb n1 mp ≤ (wlocNumAt m n1 mp : ℚ) / ((8 ^ (m + n1) : ℚ) * SCALE_160) := by
          rw [wlocNumAt_eq_sum m n1 mp hm_cap hn1_cap, Nat.cast_sum, Finset.sum_div]
          refine Finset.sum_le_sum fun v hv => ?_
          rw [Nat.cast_sum, Finset.sum_div]
          refine Finset.sum_le_sum fun a ha => ?_
          split_ifs with heq
          · have hvm : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
            have han : a ≤ n1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            have hlm := probMidCov_le_lm160 0 m v (n1 - a) hvm
            have h78 : (1 : ℚ) - 1 / 8 = 7 / 8 := by norm_num
            have h8m : (8 : ℚ) ^ v * (8 : ℚ) ^ (m - v) = 8 ^ m := by rw [← pow_add, Nat.add_sub_cancel' hvm]
            have h8n : (8 : ℚ) ^ a * (8 : ℚ) ^ (n1 - a) = 8 ^ n1 := by rw [← pow_add, Nat.add_sub_cancel' han]
            have hcoef : (Nat.choose m v : ℚ) * (1 / 8 : ℚ) ^ v * (1 - 1 / 8 : ℚ) ^ (m - v) *
                ((Nat.choose n1 a : ℚ) * (1 / 8 : ℚ) ^ a * (1 - 1 / 8 : ℚ) ^ (n1 - a)) =
                ((Nat.choose m v * 7 ^ (m - v) * (Nat.choose n1 a * 7 ^ (n1 - a)) : Nat) : ℚ) / 8 ^ (m + n1) := by
              rw [h78, one_div_pow, one_div_pow, div_pow, div_pow, pow_add, ← h8m, ← h8n]; push_cast; ring
            rw [hcoef]
            calc _ ≤ ((Nat.choose m v * 7 ^ (m - v) * (Nat.choose n1 a * 7 ^ (n1 - a)) : Nat) : ℚ) / 8 ^ (m + n1) *
                    ((lm160 m v (n1 - a) : ℚ) / SCALE_160) := mul_le_mul_of_nonneg_left hlm (by positivity)
              _ = _ := by push_cast; ring
          · simp
        calc wProb n1 mp ≤ (wlocNumAt m n1 mp : ℚ) / (8 ^ (m + n1) * SCALE_160) := hnum
          _ ≤ ((p.1.getD mp SCALE_160 * 8 ^ (m + n1) : Nat) : ℚ) / (8 ^ (m + n1) * SCALE_160) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hpt) (by positivity)
          _ = (p.1.getD mp SCALE_160 : ℚ) / SCALE_160 := by push_cast; field_simp
      · -- mp > m + n1 => wProb n1 mp = 0!
        have hz : wProb n1 mp = 0 := by
          refine Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun a ha => ?_
          have hvm := Finset.mem_range.mp hv; have han := Finset.mem_range.mp ha
          rw [if_neg (by omega)]
        rw [hz]; positivity
    have hwTail_le : ∀ n1 ≤ min q n1c,
        (∑ mp ∈ (Finset.range (m + n1 + 1)).filter (fun mp => mc < mp), wProb n1 mp) ≤
          (min SCALE_160 ((wloc160Pair m n1).2 + ((wloc160Pair m n1).1.drop (mc + 1)).sum) : ℚ) / SCALE_160 := by
      intro n1 hn1
      have hm_cap : m ≤ MID_M_CAP := by omega
      have hn1_cap : n1 ≤ MID_R_CAP := by omega
      by_cases hsat : SCALE_160 ≤ (wloc160Pair m n1).2 + ((wloc160Pair m n1).1.drop (mc + 1)).sum
      · rw [min_eq_left (by exact_mod_cast hsat : (SCALE_160 : ℚ) ≤ _), div_self (ne_of_gt scale160_pos_q)]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hwProb_nonneg n1 _).trans
          (hwProb_sum_le_one n1)
      · rw [min_eq_right (by exact_mod_cast le_of_not_ge hsat : _ ≤ (SCALE_160 : ℚ))]
        have hchk := checkWlocEntry_of_le m n1 hm_cap hn1_cap
        unfold checkWlocEntry at hchk
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
        have hpair : wloc160Pair m n1 = (wloc160ByM m).getD n1 ([], SCALE_160) := by
          unfold wloc160Pair; rw [if_pos ⟨hm_cap, hn1_cap⟩]
        rw [hpair]
        set p := (wloc160ByM m).getD n1 ([], SCALE_160)
        -- Split `mc < mp ≤ m + n1` into `mc < mp ≤ min(m+n1, 16)` (covered by p.1.drop (mc+1)) and `16 < mp ≤ m+n1` (covered by p.2)!
        have hsplit_t : (Finset.range (m + n1 + 1)).filter (fun mp => mc < mp) =
            ((Finset.range (min (m + n1) MID_M_CAP + 1)).filter (fun mp => mc < mp)) ∪
            ((Finset.range (m + n1 + 1)).filter (fun mp => MID_M_CAP < mp)) := by
          ext mp; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]; omega
        have hdisj_t : Disjoint
            ((Finset.range (min (m + n1) MID_M_CAP + 1)).filter (fun mp => mc < mp))
            ((Finset.range (m + n1 + 1)).filter (fun mp => MID_M_CAP < mp)) := by
          rw [Finset.disjoint_left]
          intro mp h1 h2; simp only [Finset.mem_filter, Finset.mem_range] at h1 h2; omega
        rw [hsplit_t, Finset.sum_union hdisj_t, add_div]
        -- Part A: mp ∈ (mc, min(m+n1, 16)] bounded by (p.1.drop (mc+1)).sum / SCALE_160
        have hlist_sum : ∀ (l : List Nat), l.sum = ∑ i ∈ Finset.range l.length, l.getD i 0 := by
          intro l
          induction l with
          | nil => simp
          | cons x xs ih =>
            simp only [List.sum_cons, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
              List.getD_cons_succ, ih]
            ring
        have hPartA : (∑ mp ∈ (Finset.range (min (m + n1) MID_M_CAP + 1)).filter (fun mp => mc < mp), wProb n1 mp) ≤
            ((p.1.drop (mc + 1)).sum : ℚ) / SCALE_160 := by
          have hlen_d : (p.1.drop (mc + 1)).length = min (m + n1) MID_M_CAP + 1 - (mc + 1) := by
            rw [List.length_drop, hchk.1.1.1]
          rw [hlist_sum, hlen_d, Nat.cast_sum, Finset.sum_div]
          have hbij : (Finset.range (min (m + n1) MID_M_CAP + 1)).filter (fun mp => mc < mp) =
              (Finset.range (min (m + n1) MID_M_CAP + 1 - (mc + 1))).map (addLeftEmbedding (mc + 1)) := by
            ext mp; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, addLeftEmbedding_apply]
            constructor
            · intro ⟨h1, h2⟩; exact ⟨mp - (mc + 1), by omega, by omega⟩
            · rintro ⟨d, hd, rfl⟩; omega
          rw [hbij, Finset.sum_map]
          refine Finset.sum_le_sum fun d hd => ?_
          have hd' := Finset.mem_range.mp hd
          set mp := mc + 1 + d
          have hmp_hi : mp ≤ min (m + n1) MID_M_CAP := by omega
          have h1 := List.all_eq_true.mp hchk.1.1.2 mp (List.mem_range.mpr (by omega))
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          have hpt : wlocNumAt m n1 mp ≤ p.1.getD mp SCALE_160 * 8 ^ (m + n1) := by
            have hsh := h1.1
            rw [Nat.shiftLeft_eq, show 2 ^ (3 * (m + n1)) = 8 ^ (m + n1) by rw [pow_mul]; norm_num] at hsh
            exact hsh
          have hget_d : (p.1.drop (mc + 1)).getD d 0 = p.1.getD mp SCALE_160 := by
            have hlt : mp < p.1.length := by rw [hchk.1.1.1]; omega
            simp [List.getD_eq_getElem?_getD, List.getElem?_drop, mp, List.getElem?_eq_getElem hlt]
          rw [addLeftEmbedding_apply, hget_d]
          have hnum : wProb n1 mp ≤ (wlocNumAt m n1 mp : ℚ) / ((8 ^ (m + n1) : ℚ) * SCALE_160) := by
            rw [wlocNumAt_eq_sum m n1 mp hm_cap hn1_cap, Nat.cast_sum, Finset.sum_div]
            refine Finset.sum_le_sum fun v hv => ?_
            rw [Nat.cast_sum, Finset.sum_div]
            refine Finset.sum_le_sum fun a ha => ?_
            split_ifs with heq
            · have hvm : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
              have han : a ≤ n1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
              have hlm := probMidCov_le_lm160 0 m v (n1 - a) hvm
              have h78 : (1 : ℚ) - 1 / 8 = 7 / 8 := by norm_num
              have h8m : (8 : ℚ) ^ v * (8 : ℚ) ^ (m - v) = 8 ^ m := by rw [← pow_add, Nat.add_sub_cancel' hvm]
              have h8n : (8 : ℚ) ^ a * (8 : ℚ) ^ (n1 - a) = 8 ^ n1 := by rw [← pow_add, Nat.add_sub_cancel' han]
              have hcoef : (Nat.choose m v : ℚ) * (1 / 8 : ℚ) ^ v * (1 - 1 / 8 : ℚ) ^ (m - v) *
                  ((Nat.choose n1 a : ℚ) * (1 / 8 : ℚ) ^ a * (1 - 1 / 8 : ℚ) ^ (n1 - a)) =
                  ((Nat.choose m v * 7 ^ (m - v) * (Nat.choose n1 a * 7 ^ (n1 - a)) : Nat) : ℚ) / 8 ^ (m + n1) := by
                rw [h78, one_div_pow, one_div_pow, div_pow, div_pow, pow_add, ← h8m, ← h8n]; push_cast; ring
              rw [hcoef]
              calc _ ≤ ((Nat.choose m v * 7 ^ (m - v) * (Nat.choose n1 a * 7 ^ (n1 - a)) : Nat) : ℚ) / 8 ^ (m + n1) *
                      ((lm160 m v (n1 - a) : ℚ) / SCALE_160) := mul_le_mul_of_nonneg_left hlm (by positivity)
                _ = _ := by push_cast; ring
            · simp
          calc wProb n1 mp ≤ (wlocNumAt m n1 mp : ℚ) / (8 ^ (m + n1) * SCALE_160) := hnum
            _ ≤ ((p.1.getD mp SCALE_160 * 8 ^ (m + n1) : Nat) : ℚ) / (8 ^ (m + n1) * SCALE_160) :=
                div_le_div_of_nonneg_right (by exact_mod_cast hpt) (by positivity)
            _ = (p.1.getD mp SCALE_160 : ℚ) / SCALE_160 := by push_cast; field_simp
        -- Part B: mp > MID_M_CAP bounded by p.2 / SCALE_160
        have hPartB : (∑ mp ∈ (Finset.range (m + n1 + 1)).filter (fun mp => MID_M_CAP < mp), wProb n1 mp) ≤
            (p.2 : ℚ) / SCALE_160 := by
          by_cases hle : m + n1 ≤ MID_M_CAP
          · have hemp : (Finset.range (m + n1 + 1)).filter (fun mp => MID_M_CAP < mp) = ∅ := by
              ext mp; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]; omega
            rw [hemp, Finset.sum_empty]; positivity
          · have hfold : ∀ (n : Nat) (f : Nat → Nat),
                (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ Finset.range n, f i := by
              intro n f; induction n with
              | zero => simp
              | succ n ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; rfl
            have htail : wlocTailNum m n1 ≤ p.2 * 8 ^ (m + n1) := by
              have hsh : wlocTailNum m n1 ≤ p.2 <<< (3 * (m + n1)) := hchk.1.2
              rw [Nat.shiftLeft_eq, show 2 ^ (3 * (m + n1)) = 8 ^ (m + n1) by rw [pow_mul]; norm_num] at hsh
              exact hsh
            have hbij : (Finset.range (m + n1 + 1)).filter (fun mp => MID_M_CAP < mp) =
                (Finset.range (m + n1 - MID_M_CAP)).map (addLeftEmbedding (MID_M_CAP + 1)) := by
              ext mp; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, addLeftEmbedding_apply]
              constructor
              · intro ⟨h1, h2⟩; exact ⟨mp - (MID_M_CAP + 1), by omega, by omega⟩
              · rintro ⟨d, hd, rfl⟩; omega
            rw [hbij, Finset.sum_map]
            have hsum_le : (∑ d ∈ Finset.range (m + n1 - MID_M_CAP), wProb n1 (MID_M_CAP + 1 + d)) ≤
                (wlocTailNum m n1 : ℚ) / ((8 ^ (m + n1) : ℚ) * SCALE_160) := by
              unfold wlocTailNum
              rw [if_neg hle, hfold, Nat.cast_sum, Finset.sum_div]
              refine Finset.sum_le_sum fun d _ => ?_
              set mp := MID_M_CAP + 1 + d
              rw [wlocNumAt_eq_sum m n1 mp hm_cap hn1_cap, Nat.cast_sum, Finset.sum_div]
              refine Finset.sum_le_sum fun v hv => ?_
              rw [Nat.cast_sum, Finset.sum_div]
              refine Finset.sum_le_sum fun a ha => ?_
              split_ifs with heq
              · have hvm : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
                have han : a ≤ n1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
                have hlm := probMidCov_le_lm160 0 m v (n1 - a) hvm
                have h78 : (1 : ℚ) - 1 / 8 = 7 / 8 := by norm_num
                have h8m : (8 : ℚ) ^ v * (8 : ℚ) ^ (m - v) = 8 ^ m := by rw [← pow_add, Nat.add_sub_cancel' hvm]
                have h8n : (8 : ℚ) ^ a * (8 : ℚ) ^ (n1 - a) = 8 ^ n1 := by rw [← pow_add, Nat.add_sub_cancel' han]
                have hcoef : (Nat.choose m v : ℚ) * (1 / 8 : ℚ) ^ v * (1 - 1 / 8 : ℚ) ^ (m - v) *
                    ((Nat.choose n1 a : ℚ) * (1 / 8 : ℚ) ^ a * (1 - 1 / 8 : ℚ) ^ (n1 - a)) =
                    ((Nat.choose m v * 7 ^ (m - v) * (Nat.choose n1 a * 7 ^ (n1 - a)) : Nat) : ℚ) / 8 ^ (m + n1) := by
                  rw [h78, one_div_pow, one_div_pow, div_pow, div_pow, pow_add, ← h8m, ← h8n]; push_cast; ring
                rw [hcoef]
                calc _ ≤ ((Nat.choose m v * 7 ^ (m - v) * (Nat.choose n1 a * 7 ^ (n1 - a)) : Nat) : ℚ) / 8 ^ (m + n1) *
                        ((lm160 m v (n1 - a) : ℚ) / SCALE_160) := mul_le_mul_of_nonneg_left hlm (by positivity)
                  _ = _ := by push_cast; ring
              · simp
            calc _ ≤ (wlocTailNum m n1 : ℚ) / (8 ^ (m + n1) * SCALE_160) := by simpa [addLeftEmbedding_apply] using hsum_le
              _ ≤ ((p.2 * 8 ^ (m + n1) : Nat) : ℚ) / (8 ^ (m + n1) * SCALE_160) :=
                  div_le_div_of_nonneg_right (by exact_mod_cast htail) (by positivity)
              _ = (p.2 : ℚ) / SCALE_160 := by push_cast; field_simp
        linarith
    -- Now assemble the total sum:
    --   ∑_{n1 ≤ min q n1c} p64_exact[n1] * (∑_{mp ≤ mc} wProb[n1][mp] * g[mp] + ∑_{mp > mc} wProb[n1][mp] * 1)
    --   + ∑_{n1 > min q n1c} p64_exact[n1] * 1
    -- = (∑_{mp ≤ mc} M_exact[mp] * g[mp]) + T_exact
    -- where M_exact[mp] ≤ ctx.matM[m][mp] / SCALE_160 (via div160_sound!) and T_exact ≤ ctx.vecT[m] / SCALE_160!
    let p64e : Nat → ℚ := fun n1 =>
      (Nat.choose q n1 : ℚ) * (1 / 64 : ℚ) ^ n1 * (1 - 1 / 64 : ℚ) ^ (q - n1)
    have hp64e_nn : ∀ n1, 0 ≤ p64e n1 := fun n1 => by unfold p64e; positivity
    have hp64e_sum : ∑ n1 ∈ Finset.range (q + 1), p64e n1 = 1 := by
      have := avgQ_eq_sum (1 / 64) q (fun _ => 1)
      rw [avgQ_const] at this
      simpa [p64e] using this.symm
    have hp64e_le : ∀ n1 ≤ min q n1c, p64e n1 ≤ (ctx.p64.getD n1 0 : ℚ) / SCALE_160 := by
      intro n1 hn1
      have h64 : (1 / 64 : ℚ) = 1 / (2 ^ 6 : ℚ) := by norm_num
      have hget : ctx.p64.getD n1 0 = (binomPtsPow2 q 6).getD n1 0 := by
        rw [hp64.1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_take_of_lt (Nat.lt_succ_of_le hn1)]
      rw [hget]; unfold p64e; rw [h64]
      exact binomPtsPow2_sound q 6 n1 (by decide) (by omega)
    have htail64_le : (∑ d ∈ Finset.range (q - min q n1c), p64e (min q n1c + 1 + d)) ≤
        (ctx.tail64 : ℚ) / SCALE_160 := by
      rw [hp64.2]
      by_cases hsat : SCALE_160 ≤ ((binomPtsPow2 q 6).drop (min q n1c + 1)).sum
      · rw [min_eq_left hsat, div_self (ne_of_gt scale160_pos_q)]
        have hsub : ∑ d ∈ Finset.range (q - min q n1c), p64e (min q n1c + 1 + d) ≤
            ∑ n1 ∈ Finset.range (q + 1), p64e n1 := by
          rw [hsplit_q, Finset.sum_range_add]
          linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range (min q n1c + 1)) => hp64e_nn k]
        exact hsub.trans (le_of_eq hp64e_sum)
      · rw [min_eq_right (le_of_not_ge hsat)]
        have hlist_sum : ∀ (l : List Nat), l.sum = ∑ i ∈ Finset.range l.length, l.getD i 0 := by
          intro l; induction l with
          | nil => simp
          | cons x xs ih =>
            simp only [List.sum_cons, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
              List.getD_cons_succ, ih]; ring
        have hlen_d : ((binomPtsPow2 q 6).drop (min q n1c + 1)).length = q - min q n1c := by
          rw [List.length_drop, binomPtsPow2_length]; omega
        rw [hlist_sum, hlen_d, Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_le_sum fun d hd => ?_
        have hd' := Finset.mem_range.mp hd
        have hget : ((binomPtsPow2 q 6).drop (min q n1c + 1)).getD d 0 =
            (binomPtsPow2 q 6).getD (min q n1c + 1 + d) 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
        rw [hget]; unfold p64e; rw [show (1 / 64 : ℚ) = 1 / (2 ^ 6 : ℚ) by norm_num]
        exact binomPtsPow2_sound q 6 (min q n1c + 1 + d) (by decide) (by omega)
    -- Define M_exact mp and T_exact!
    let Mex : Nat → ℚ := fun mp => ∑ n1 ∈ Finset.range (min q n1c + 1), p64e n1 * wProb n1 mp
    let Tex : ℚ := (∑ d ∈ Finset.range (q - min q n1c), p64e (min q n1c + 1 + d)) +
      ∑ n1 ∈ Finset.range (min q n1c + 1), p64e n1 *
        ∑ mp ∈ (Finset.range (m + n1 + 1)).filter (fun mp => mc < mp), wProb n1 mp
    have hMex_le_one : ∀ mp ≤ mc, Mex mp ≤ 1 := by
      intro mp _
      calc Mex mp ≤ ∑ n1 ∈ Finset.range (min q n1c + 1), p64e n1 * 1 := by
            refine Finset.sum_le_sum fun n1 _ => mul_le_mul_of_nonneg_left ?_ (hp64e_nn n1)
            by_cases hlt : mp < m + n1 + 1
            · exact (Finset.single_le_sum (fun k _ => hwProb_nonneg n1 k) (Finset.mem_range.mpr hlt)).trans
                (hwProb_sum_le_one n1)
            · have hz : wProb n1 mp = 0 := Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun a ha => by
                have := Finset.mem_range.mp hv; have := Finset.mem_range.mp ha; rw [if_neg (by omega)]
              rw [hz]; exact zero_le_one
        _ ≤ ∑ n1 ∈ Finset.range (q + 1), p64e n1 := by
            simp only [mul_one]
            rw [hsplit_q, Finset.sum_range_add p64e (min q n1c + 1) (q - min q n1c)]
            exact le_add_of_nonneg_right (Finset.sum_nonneg fun d _ => hp64e_nn _)
        _ = 1 := hp64e_sum
    have hTex_le_one : Tex ≤ 1 := by
      have h1 : (∑ n1 ∈ Finset.range (min q n1c + 1), p64e n1 *
          ∑ mp ∈ (Finset.range (m + n1 + 1)).filter (fun mp => mc < mp), wProb n1 mp) ≤
          ∑ n1 ∈ Finset.range (min q n1c + 1), p64e n1 :=
        Finset.sum_le_sum fun n1 _ => by
          simpa using mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hwProb_nonneg n1 _).trans
              (hwProb_sum_le_one n1)) (hp64e_nn n1)
      calc Tex ≤ (∑ d ∈ Finset.range (q - min q n1c), p64e (min q n1c + 1 + d)) +
              ∑ n1 ∈ Finset.range (min q n1c + 1), p64e n1 := add_le_add le_rfl h1
        _ = ∑ n1 ∈ Finset.range (q + 1), p64e n1 := by
            rw [hsplit_q, Finset.sum_range_add p64e (min q n1c + 1) (q - min q n1c), add_comm]
        _ = 1 := hp64e_sum
    have hMex_bound : ∀ mp ≤ mc, Mex mp ≤
        ((mkMat1D160.goN1 mc m 0 ctx.p64 (List.replicate (mc + 1) 0) (SCALE_160 * ctx.tail64)).1.getD mp 0 : ℚ) / SCALE_160 := by
      intro mp hmp
      rw [hres.2.1 mp hmp, hp64_len]
      have hrep0 : (List.replicate (mc + 1) 0).getD mp 0 = 0 := by simp [List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hmp]
      rw [hrep0, Nat.zero_add]
      apply div160_sound (hMex_le_one mp hmp)
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun n1 hn1 => ?_
      have hn1_le : n1 ≤ min q n1c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn1)
      have hmul := mul_le_mul (hp64e_le n1 hn1_le) (hwProb_le n1 hn1_le mp hmp) (hwProb_nonneg n1 mp) (by positivity)
      simpa [Nat.zero_add, Nat.cast_mul, div_mul_div_comm] using hmul
    have hTex_bound : Tex ≤
        ((mkMat1D160.goN1 mc m 0 ctx.p64 (List.replicate (mc + 1) 0) (SCALE_160 * ctx.tail64)).2 : ℚ) / SCALE_160 := by
      rw [hres.2.2, hp64_len]
      apply div160_sound hTex_le_one
      rw [Nat.cast_add, add_div, Nat.cast_sum, Finset.sum_div]
      refine add_le_add ?_ (Finset.sum_le_sum fun n1 hn1 => ?_)
      · calc (∑ d ∈ Finset.range (q - min q n1c), p64e (min q n1c + 1 + d))
            ≤ (ctx.tail64 : ℚ) / SCALE_160 := htail64_le
          _ = ((SCALE_160 * ctx.tail64 : Nat) : ℚ) / (SCALE_160 * SCALE_160) := by
              push_cast; field_simp
      · have hn1_le : n1 ≤ min q n1c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn1)
        have hmul := mul_le_mul (hp64e_le n1 hn1_le) (hwTail_le n1 hn1_le)
          (Finset.sum_nonneg fun _ _ => hwProb_nonneg n1 _) (by positivity)
        simpa [Nat.zero_add, Nat.cast_mul, div_mul_div_comm] using hmul
    -- Finally, LHS ≤ (∑ mp ≤ mc, Mex mp * g mp) + Tex ≤ RHS!
    have hLHS_le : (∑ x ∈ Finset.range (min q n1c + 1), p64e x * exactWloc m x g) +
        (∑ x ∈ Finset.range (q - min q n1c), p64e (min q n1c + 1 + x) * exactWloc m (min q n1c + 1 + x) g) ≤
        Tex + ∑ mp ∈ Finset.range (mc + 1), Mex mp * g mp := by
      have hTpart : (∑ x ∈ Finset.range (q - min q n1c), p64e (min q n1c + 1 + x) * exactWloc m (min q n1c + 1 + x) g) ≤
          ∑ x ∈ Finset.range (q - min q n1c), p64e (min q n1c + 1 + x) :=
        Finset.sum_le_sum fun x _ => by
          simpa using mul_le_mul_of_nonneg_left
            (exactWloc_le_one m _ (fun mp _ => hg0 mp) (fun mp _ => hg1 mp)) (hp64e_nn _)
      have hMain : (∑ n1 ∈ Finset.range (min q n1c + 1), p64e n1 * exactWloc m n1 g) ≤
          (∑ n1 ∈ Finset.range (min q n1c + 1), p64e n1 *
            ∑ mp ∈ (Finset.range (m + n1 + 1)).filter (fun mp => mc < mp), wProb n1 mp) +
          ∑ mp ∈ Finset.range (mc + 1), Mex mp * g mp := by
        have hper : ∀ n1 ∈ Finset.range (min q n1c + 1),
            exactWloc m n1 g ≤
              (∑ mp ∈ (Finset.range (m + n1 + 1)).filter (fun mp => mc < mp), wProb n1 mp) +
              ∑ mp ∈ Finset.range (mc + 1), wProb n1 mp * g mp := by
          intro n1 _
          rw [hexact_eq n1]
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + n1 + 1)) (fun mp => mc < mp)]
          refine add_le_add (Finset.sum_le_sum fun mp _ => by
            simpa using mul_le_mul_of_nonneg_left (hg1 mp) (hwProb_nonneg n1 mp)) ?_
          have hsub_le : (Finset.range (m + n1 + 1)).filter (fun mp => ¬ mc < mp) ⊆ Finset.range (mc + 1) := by
            intro mp hmp; simp only [Finset.mem_filter, Finset.mem_range] at hmp ⊢; omega
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub_le fun mp _ _ => mul_nonneg (hwProb_nonneg n1 mp) (hg0 mp)
        calc (∑ n1 ∈ Finset.range (min q n1c + 1), p64e n1 * exactWloc m n1 g)
            ≤ ∑ n1 ∈ Finset.range (min q n1c + 1), p64e n1 *
                ((∑ mp ∈ (Finset.range (m + n1 + 1)).filter (fun mp => mc < mp), wProb n1 mp) +
                 ∑ mp ∈ Finset.range (mc + 1), wProb n1 mp * g mp) :=
              Finset.sum_le_sum fun n1 hn1 => mul_le_mul_of_nonneg_left (hper n1 hn1) (hp64e_nn n1)
          _ = (∑ n1 ∈ Finset.range (min q n1c + 1), p64e n1 *
                ∑ mp ∈ (Finset.range (m + n1 + 1)).filter (fun mp => mc < mp), wProb n1 mp) +
              ∑ n1 ∈ Finset.range (min q n1c + 1), ∑ mp ∈ Finset.range (mc + 1), p64e n1 * (wProb n1 mp * g mp) := by
              simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          _ = (∑ n1 ∈ Finset.range (min q n1c + 1), p64e n1 *
                ∑ mp ∈ (Finset.range (m + n1 + 1)).filter (fun mp => mc < mp), wProb n1 mp) +
              ∑ mp ∈ Finset.range (mc + 1), Mex mp * g mp := by
              congr 1; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun mp _ => ?_
              simp only [Mex, Finset.sum_mul]; refine Finset.sum_congr rfl fun n1 _ => by ring
      dsimp only [Tex]; linarith
    calc (∑ x ∈ Finset.range (min q n1c + 1), p64e x * exactWloc m x g) +
          (∑ x ∈ Finset.range (q - min q n1c), p64e (min q n1c + 1 + x) * exactWloc m (min q n1c + 1 + x) g)
        ≤ Tex + ∑ mp ∈ Finset.range (mc + 1), Mex mp * g mp := hLHS_le
      _ ≤ ((mkMat1D160.goN1 mc m 0 ctx.p64 (List.replicate (mc + 1) 0) (SCALE_160 * ctx.tail64)).2 : ℚ) / SCALE_160 +
          ∑ mp ∈ Finset.range (mc + 1),
            (((mkMat1D160.goN1 mc m 0 ctx.p64 (List.replicate (mc + 1) 0) (SCALE_160 * ctx.tail64)).1.getD mp 0 : ℚ) / SCALE_160) *
              ((gVec.getD mp SCALE_160 : ℚ) / SCALE_160) := by
          refine add_le_add hTex_bound (Finset.sum_le_sum fun mp hmp => ?_)
          have hmp' : mp ≤ mc := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmp)
          exact mul_le_mul (hMex_bound mp hmp') (hgv mp hmp') (hg0 mp) (by positivity)
      _ = (SCALE_160 * (mkMat1D160.goN1 mc m 0 ctx.p64 (List.replicate (mc + 1) 0) (SCALE_160 * ctx.tail64)).2 +
            ∑ k ∈ Finset.range (mc + 1),
              gVec.getD k SCALE_160 *
                (mkMat1D160.goN1 mc m 0 ctx.p64 (List.replicate (mc + 1) 0) (SCALE_160 * ctx.tail64)).1.getD k 0 : Nat) / (SCALE_160 * SCALE_160) := by
          rw [Nat.cast_add, add_div, Nat.cast_sum, Finset.sum_div]
          congr 1
          · push_cast; field_simp
          · refine Finset.sum_congr rfl fun k _ => by push_cast; ring

private theorem iterMat1D_succ_right (ctx : Mat1D160) (s : Nat) (g : List Nat) :
    iterMat1D ctx (s + 1) g = stepMat1D ctx (iterMat1D ctx s g) := by
  induction s generalizing g with
  | zero => rfl
  | succ s ih => exact ih (stepMat1D ctx g)

theorem iterMat1D_sound (q n1c0 mc0 : Nat) (s : Nat) :
    ∀ m ≤ min mc0 MID_M_CAP,
      exact1DRow q s m ≤ ((iterMat1D (mkMat1D160 q n1c0 mc0) s (mkMat1D160 q n1c0 mc0).gLeaf).getD m SCALE_160 : ℚ) / SCALE_160 := by
  induction s with
  | zero =>
    intro m hm
    simp only [exact1DRow, iterMat1D, mkMat1D160, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le hm), Option.map_some, Option.getD_some]
    exact exactGLeaf_le_gleaf160 m
  | succ s ih =>
    intro m hm
    rw [iterMat1D_succ_right]
    exact stepMat1D_sound q n1c0 mc0 (exact1DRow_nonneg q s) (exact1DRow_le_one q s) ih m hm

/-- **Master 1D DP Soundness Theorem**: `exact3D q ≤ exact1D q ≤ eval1D160 q n1c mc / 2^160`! -/
theorem eval1D160_sound (q n1c0 mc0 : Nat) :
    exact3D q ≤ (eval1D160 q n1c0 mc0 : ℚ) / SCALE_160 := by
  refine (exact3D_le_exact1D q).trans ?_
  unfold exact1D eval1D160
  set ctx := mkMat1D160 q n1c0 mc0
  set g2 := iterMat1D ctx 14 ctx.gLeaf
  set bin8 := mkBinTable q 3
  set f1 := (List.range (q + 1)).map fun v0 => evalRow01Local v0 (bin8.getD v0 []) g2
  have hg2_len : g2.length = min mc0 MID_M_CAP + 1 := by
    have hstep_len : ∀ (ms : List (List Nat)) (ts : List Nat), ms.length = ts.length →
        (stepMat1D.go g2 ms ts).length = ms.length := by
      intro ms; induction ms with
      | nil => intro _ _; simp [stepMat1D.go]
      | cons _ _ ih => intro ts h; cases ts with | nil => simp at h | cons _ _ => simp [stepMat1D.go, ih _ (by simpa using h)]
    have hiter_len : ∀ k (g : List Nat), g.length = min mc0 MID_M_CAP + 1 → (iterMat1D ctx k g).length = min mc0 MID_M_CAP + 1 := by
      intro k; induction k with
      | zero => intro g h; exact h
      | succ k ih =>
        intro g _
        refine ih _ ?_
        have hgo : ∀ (ms : List (List Nat)) (ts : List Nat), ms.length = ts.length →
            (stepMat1D.go g ms ts).length = ms.length := by
          intro ms; induction ms with
          | nil => intro _ _; simp [stepMat1D.go]
          | cons _ _ ihm => intro ts h; cases ts with | nil => simp at h | cons _ _ => simp [stepMat1D.go, ihm _ (by simpa using h)]
        simpa [stepMat1D, ctx, mkMat1D160] using hgo ctx.matM ctx.vecT (by simp [ctx, mkMat1D160])
    exact hiter_len 14 ctx.gLeaf (by simp [ctx, mkMat1D160])
  have hf1_bound : ∀ v0 ≤ q,
      avgQ (1 / 8) v0 (fun v1 => probMidCov 0 v0 v1 0 * exact1DRow q 14 v1) ≤
        (f1.getD v0 SCALE_160 : ℚ) / SCALE_160 := by
    intro v0 hv0
    have hget : f1.getD v0 SCALE_160 = evalRow01Local v0 (binomPtsPow2 v0 3) g2 := by
      rw [← mkBinTable_getD q 3 v0 hv0]
      simp [f1, bin8, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hv0]
    rw [hget]
    refine evalRow01Local_sound v0 (fun v1 _ => exact1DRow_nonneg q 14 v1) (fun v1 _ => exact1DRow_le_one q 14 v1)
      fun v1 _ => ?_
    by_cases hv1c : v1 ≤ min mc0 MID_M_CAP
    · exact iterMat1D_sound q n1c0 mc0 14 v1 hv1c
    · have hdef : g2.getD v1 SCALE_160 = SCALE_160 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hg2_len]; omega)]; rfl
      rw [hdef, div_self (ne_of_gt scale160_pos_q)]
      exact exact1DRow_le_one q 14 v1
  have hgoM0 : ∀ (m0 : Nat) (ps : List Nat) (acc : Nat),
      eval1D160.goM0 bin8 f1 m0 ps acc =
        div160 (acc + ∑ k ∈ Finset.range ps.length,
          evalRow01Local (m0 + k) (bin8.getD (m0 + k) []) f1 * ps.getD k 0) := by
    intro m0 ps; induction ps generalizing m0 with
    | nil => intro acc; simp [eval1D160.goM0]
    | cons pm0 ps' ih =>
      intro acc
      change eval1D160.goM0 bin8 f1 (m0 + 1) ps' _ = _
      rw [ih (m0 + 1), List.length_cons, Finset.sum_range_succ']
      congr 1
      have hsum : (∑ k ∈ Finset.range ps'.length,
            evalRow01Local (m0 + 1 + k) (bin8.getD (m0 + 1 + k) []) f1 * ps'.getD k 0) =
          ∑ k ∈ Finset.range ps'.length,
            evalRow01Local (m0 + (k + 1)) (bin8.getD (m0 + (k + 1)) []) f1 * (pm0 :: ps').getD (k + 1) 0 :=
        Finset.sum_congr rfl fun k _ => by rw [show m0 + 1 + k = m0 + (k + 1) by omega]; rfl
      have h0 : evalRow01Local (m0 + 0) (bin8.getD (m0 + 0) []) f1 * (pm0 :: ps').getD 0 0 =
          evalRow01Local m0 (bin8.getD m0 []) f1 * pm0 := rfl
      rw [hsum, h0, Nat.add_assoc, Nat.add_comm (_ * pm0)]
  rw [hgoM0 0 (bin8.getD q []) 0, mkBinTable_getD q 3 q le_rfl, binomPtsPow2_length, Nat.zero_add]
  apply div160_sound (avgQ_le_one (by norm_num) (by norm_num) q fun m0 _ =>
    avgQ_le_one (by norm_num) (by norm_num) m0 fun v0 _ =>
      mul_le_one₀ (probMidCov_le_one 0 m0 v0 0)
        (avgQ_nonneg (by norm_num) (by norm_num) v0 fun v1 _ =>
          mul_nonneg (probMidCov_nonneg 0 v0 v1 0) (exact1DRow_nonneg q 14 v1))
        (avgQ_le_one (by norm_num) (by norm_num) v0 fun v1 _ =>
          mul_le_one₀ (probMidCov_le_one 0 v0 v1 0) (exact1DRow_nonneg q 14 v1) (exact1DRow_le_one q 14 v1)))
  rw [avgQ_eq_sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun m0 hm0 => ?_
  have hm0_le : m0 ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm0)
  have hp := binomPtsPow2_sound q 3 m0 (by decide) hm0_le
  rw [show (1 / (2 ^ 3 : ℚ)) = 1 / 8 by norm_num] at hp
  have hval0 : (avgQ (1 / 8) m0 fun v0 => probMidCov 0 m0 v0 0 *
        avgQ (1 / 8) v0 fun v1 => probMidCov 0 v0 v1 0 * exact1DRow q 14 v1) ≤
      (evalRow01Local m0 (bin8.getD m0 []) f1 : ℚ) / SCALE_160 := by
    rw [mkBinTable_getD q 3 m0 hm0_le]
    exact evalRow01Local_sound m0
      (fun v0 _ => avgQ_nonneg (by norm_num) (by norm_num) v0 fun v1 _ =>
        mul_nonneg (probMidCov_nonneg 0 v0 v1 0) (exact1DRow_nonneg q 14 v1))
      (fun v0 _ => avgQ_le_one (by norm_num) (by norm_num) v0 fun v1 _ =>
        mul_le_one₀ (probMidCov_le_one 0 v0 v1 0) (exact1DRow_nonneg q 14 v1) (exact1DRow_le_one q 14 v1))
      (fun v0 hv0 => hf1_bound v0 (by omega))
  have hmul := mul_le_mul hp hval0
    (avgQ_nonneg (by norm_num) (by norm_num) m0 fun v0 _ =>
      mul_nonneg (probMidCov_nonneg 0 m0 v0 0)
        (avgQ_nonneg (by norm_num) (by norm_num) v0 fun v1 _ =>
          mul_nonneg (probMidCov_nonneg 0 v0 v1 0) (exact1DRow_nonneg q 14 v1)))
    (by positivity)
  simpa [Nat.zero_add, Nat.cast_mul, div_mul_div_comm, mul_comm] using hmul

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPSound

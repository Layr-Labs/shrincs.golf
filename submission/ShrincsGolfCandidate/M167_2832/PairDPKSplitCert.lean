import ShrincsGolfCandidate.M167_2832.PairDPLocalCert
import ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids
import ShrincsGolfCandidate.M167_2832.PairDPKSplitGridsSpec3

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

section ClassicalKSplitCert
attribute [local instance] Classical.decEq Classical.propDecidable

/-! ### 5. `W`-Bucket Accumulation, `dotW`, & `checkV1V2Nat` Soundness (`checkV1V2Nat_implies_ineq`) -/

private theorem allZeroN_spec (v : List Nat) (h : allZeroN v = true) (k : Nat) :
    PairDPKSplitData.listGetN v k = 0 := by
  induction v generalizing k with
  | nil => rfl
  | cons a as ih =>
    simp only [allZeroN, Bool.and_eq_true, beq_iff_eq] at h
    cases k with
    | zero => exact h.1
    | succ k' => exact ih h.2 k'

private theorem addAtN_spec (ws : List (List Nat)) (bi w : Nat) (v : List Nat) (len : Nat)
    (hws : ∀ x ∈ ws, x.length = len) (hv : v.length = len) :
    (addAtN ws bi w v).length = ws.length ∧
    (∀ x ∈ addAtN ws bi w v, x.length = len) ∧
    ∀ j < ws.length, ∀ o < len,
      PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] (addAtN ws bi w v) j) o =
        PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] ws j) o +
        if j = bi then w * PairDPKSplitData.listGetN v o else 0 := by
  induction ws generalizing bi with
  | nil => simp [addAtN]
  | cons a as ih =>
    have ha : a.length = len := hws a (List.mem_cons_self ..)
    have has : ∀ x ∈ as, x.length = len := fun x hx => hws x (List.mem_cons_of_mem a hx)
    cases bi with
    | zero =>
      simp only [addAtN, List.length_cons, true_and]
      refine ⟨?_, fun j hj o ho => ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · rw [addScaledVecN_len w a v (ha.trans hv.symm), ha]
        · exact has x hx'
      · cases j with
        | zero =>
          simp only [PairDPLocalGrids.listGet, ↓reduceIte]
          exact addScaledVecN_getN w a v (ha.trans hv.symm) (by omega)
        | succ j' =>
          simp only [PairDPLocalGrids.listGet, Nat.succ_ne_zero, ↓reduceIte, Nat.add_zero]
    | succ bi' =>
      have hih := ih bi' has
      simp only [addAtN, List.length_cons]
      refine ⟨congrArg Nat.succ hih.1, ?_, fun j hj o ho => ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha
        · exact hih.2.1 x hx'
      · cases j with
        | zero =>
          simp only [PairDPLocalGrids.listGet, Nat.zero_ne_add_one, ↓reduceIte, Nat.add_zero]
        | succ j' =>
          simp only [PairDPLocalGrids.listGet, Nat.add_right_cancel_iff]
          exact hih.2.2 j' (Nat.lt_of_succ_lt_succ hj) o ho

private theorem accumDsN_spec (wDs len : Nat) (bis : List Nat) (pars : List Bool) (vecs : List (List Nat))
    (hb : bis.length = vecs.length) (hp : pars.length = vecs.length)
    (hv : ∀ v ∈ vecs, v.length = len)
    (wp wn : List (List Nat)) (hwpL : wp.length = 59) (hwnL : wn.length = 59)
    (hwp : ∀ x ∈ wp, x.length = len) (hwn : ∀ x ∈ wn, x.length = len) :
    let res := accumDsN wDs bis pars vecs (wp, wn)
    res.1.length = 59 ∧ res.2.length = 59 ∧
    (∀ x ∈ res.1, x.length = len) ∧ (∀ x ∈ res.2, x.length = len) ∧
    ∀ j < 59, ∀ o < len,
      (PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] res.1 j) o =
        PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] wp j) o +
        ∑ idx ∈ Finset.range vecs.length,
          if PairDPLocalGrids.listGet 0 bis idx = j ∧ PairDPLocalGrids.listGet false pars idx = true then
            wDs * PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] vecs idx) o
          else 0) ∧
      (PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] res.2 j) o =
        PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] wn j) o +
        ∑ idx ∈ Finset.range vecs.length,
          if PairDPLocalGrids.listGet 0 bis idx = j ∧ PairDPLocalGrids.listGet false pars idx = false then
            wDs * PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] vecs idx) o
          else 0) := by
  unfold accumDsN
  induction vecs generalizing bis pars wp wn with
  | nil =>
    cases bis with
    | nil =>
      cases pars with
      | nil => refine ⟨hwpL, hwnL, hwp, hwn, fun j _ o _ => by simp [accumDsN.go]⟩
      | cons _ _ => simp at hp
    | cons _ _ => simp at hb
  | cons v vr ih =>
    cases bis with | nil => simp at hb | cons bi br =>
    cases pars with | nil => simp at hp | cons isPos pr =>
    have hb' : br.length = vr.length := by simp at hb; exact hb
    have hp' : pr.length = vr.length := by simp at hp; exact hp
    have hv0 : v.length = len := hv v (List.mem_cons_self ..)
    have hvr : ∀ x ∈ vr, x.length = len := fun x hx => hv x (List.mem_cons_of_mem v hx)
    have hsum_shift : ∀ (b : Bool) (j : Nat) (o : Nat),
        (∑ k ∈ Finset.range vr.length,
          if PairDPLocalGrids.listGet 0 (bi :: br) (k + 1) = j ∧
             PairDPLocalGrids.listGet false (isPos :: pr) (k + 1) = b then
            wDs * PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] (v :: vr) (k + 1)) o
          else 0) =
        ∑ idx ∈ Finset.range vr.length,
          if PairDPLocalGrids.listGet 0 br idx = j ∧
             PairDPLocalGrids.listGet false pr idx = b then
            wDs * PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] vr idx) o
          else 0 := fun _ _ _ => Finset.sum_congr rfl fun _ _ => rfl
    dsimp only
    rw [accumDsN.go]
    by_cases hskip : (bi == 59 || allZeroN v) = true
    · rw [if_pos hskip]
      have hih := ih br pr hb' hp' hvr wp wn hwpL hwnL hwp hwn
      refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, fun j hj o ho => ?_⟩
      have h0 : ∀ b : Bool, (if PairDPLocalGrids.listGet 0 (bi :: br) 0 = j ∧
            PairDPLocalGrids.listGet false (isPos :: pr) 0 = b then
          wDs * PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] (v :: vr) 0) o else 0) = 0 := by
        intro b; simp only [PairDPLocalGrids.listGet]
        simp only [Bool.or_eq_true, beq_iff_eq] at hskip
        rcases hskip with rfl | haz
        · exact if_neg (fun h => by omega)
        · rw [allZeroN_spec v haz o, Nat.mul_zero]; exact ite_self 0
      have hs := hih.2.2.2.2 j hj o ho
      constructor
      · rw [hs.1, List.length_cons, Finset.sum_range_succ', hsum_shift true j o, h0 true, Nat.add_zero]
      · rw [hs.2, List.length_cons, Finset.sum_range_succ', hsum_shift false j o, h0 false, Nat.add_zero]
    · rw [if_neg hskip]
      cases isPos
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have ha := addAtN_spec wn bi wDs v len hwn hv0
        have hih := ih br pr hb' hp' hvr wp (addAtN wn bi wDs v) hwpL (ha.1.trans hwnL) hwp ha.2.1
        refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, fun j hj o ho => ?_⟩
        have hs := hih.2.2.2.2 j hj o ho
        constructor
        · rw [hs.1, List.length_cons, Finset.sum_range_succ', hsum_shift true j o]
          have h0t : (if PairDPLocalGrids.listGet 0 (bi :: br) 0 = j ∧
              PairDPLocalGrids.listGet false (false :: pr) 0 = true then
              wDs * PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] (v :: vr) 0) o else 0) = 0 :=
            if_neg (by simp [PairDPLocalGrids.listGet])
          rw [h0t, Nat.add_zero]
        · rw [hs.2, ha.2.2 j (by omega) o ho, List.length_cons, Finset.sum_range_succ', hsum_shift false j o]
          have h0f : (if PairDPLocalGrids.listGet 0 (bi :: br) 0 = j ∧
              PairDPLocalGrids.listGet false (false :: pr) 0 = false then
              wDs * PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] (v :: vr) 0) o else 0) =
              if j = bi then wDs * PairDPKSplitData.listGetN v o else 0 := by
            by_cases hjeq : j = bi
            · rw [if_pos ⟨by simp [PairDPLocalGrids.listGet, hjeq], rfl⟩, if_pos hjeq]; rfl
            · rw [if_neg (by simp [PairDPLocalGrids.listGet, Ne.symm hjeq]), if_neg hjeq]
          rw [h0f]; omega
      · simp only [↓reduceIte]
        have ha := addAtN_spec wp bi wDs v len hwp hv0
        have hih := ih br pr hb' hp' hvr (addAtN wp bi wDs v) wn (ha.1.trans hwpL) hwnL ha.2.1 hwn
        refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, fun j hj o ho => ?_⟩
        have hs := hih.2.2.2.2 j hj o ho
        constructor
        · rw [hs.1, ha.2.2 j (by omega) o ho, List.length_cons, Finset.sum_range_succ', hsum_shift true j o]
          have h0t : (if PairDPLocalGrids.listGet 0 (bi :: br) 0 = j ∧
              PairDPLocalGrids.listGet false (true :: pr) 0 = true then
              wDs * PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] (v :: vr) 0) o else 0) =
              if j = bi then wDs * PairDPKSplitData.listGetN v o else 0 := by
            by_cases hjeq : j = bi
            · rw [if_pos ⟨by simp [PairDPLocalGrids.listGet, hjeq], rfl⟩, if_pos hjeq]; rfl
            · rw [if_neg (by simp [PairDPLocalGrids.listGet, Ne.symm hjeq]), if_neg hjeq]
          rw [h0t]; omega
        · rw [hs.2, List.length_cons, Finset.sum_range_succ', hsum_shift false j o]
          have h0f : (if PairDPLocalGrids.listGet 0 (bi :: br) 0 = j ∧
              PairDPLocalGrids.listGet false (true :: pr) 0 = false then
              wDs * PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] (v :: vr) 0) o else 0) = 0 :=
            if_neg (by simp [PairDPLocalGrids.listGet])
          rw [h0f, Nat.add_zero]

private theorem dotW_spec (ws : List (List Nat)) (hws : ws.length = 59) (o u : Nat) :
    (List.zip ws pUFailTbl).foldl (fun acc ⟨wVec, pRow⟩ =>
      let wv := PairDPKSplitData.listGetN wVec o
      if wv == 0 then acc else acc + wv * PairDPKSplitData.listGetN pRow u) 0 =
    ∑ j ∈ Finset.range 59,
      PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] ws j) o *
      PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] pUFailTbl j) u := by
  have hgen : ∀ (xs ys : List (List Nat)) (hxy : xs.length = ys.length) (acc : Nat),
      (List.zip xs ys).foldl (fun a ⟨wVec, pRow⟩ =>
        let wv := PairDPKSplitData.listGetN wVec o
        if wv == 0 then a else a + wv * PairDPKSplitData.listGetN pRow u) acc =
      acc + ∑ j ∈ Finset.range xs.length,
        PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] xs j) o *
        PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] ys j) u := by
    intro xs; induction xs with
    | nil => intro ys hxy acc; cases ys with | nil => simp | cons _ _ => simp at hxy
    | cons x xs ih =>
      intro ys hxy acc
      cases ys with | nil => simp at hxy | cons y ys =>
      have hxy' : xs.length = ys.length := by simp at hxy; exact hxy
      simp only [List.zip_cons_cons, List.foldl_cons, List.length_cons, Finset.sum_range_succ',
        PairDPLocalGrids.listGet]
      rw [ih ys hxy']
      by_cases hz : PairDPKSplitData.listGetN x o = 0
      · rw [if_pos (beq_iff_eq.mpr hz), hz, Nat.zero_mul, Nat.add_zero]
      · rw [if_neg (by simp [beq_false_of_ne hz])]; omega
  rw [hgen ws pUFailTbl (hws.trans pUFailTbl_len.symm) 0, hws, Nat.zero_add]

private theorem sum_range_mul (a b : Nat) (f : Nat → Int) :
    (∑ idx ∈ Finset.range (a * b), f idx) =
      ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, f (i * b + j) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private theorem list_length_flatMap_const {α β : Type} (xs : List α) (f : α → List β) (m : Nat)
    (hm : ∀ x ∈ xs, (f x).length = m) : (xs.flatMap f).length = xs.length * m := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul,
      hm a (List.mem_cons_self ..), ih (fun x hx => hm x (List.mem_cons_of_mem a hx))]
    omega

private theorem blksIdxFlatLit_spec {aIdx : Nat} {a1z a2z : Bool}
    (ha : (aIdx, a1z, a2z) ∈ [(0, false, false), (1, false, true), (2, true, false), (3, true, true)])
    (ds : Fin 4) :
    let biDs := PairDPKSplitData.listGet [] blksIdxFlatLit aIdx
    let flat := PairDPKSplitData.listGet [] biDs ds.val
    let nMu := 1 <<< ds.val
    let nHi := 1 <<< (4 - ds.val)
    flat.length = nMu * (nHi * nHi) ∧
    ∀ mu < nMu, ∀ m1h < nHi, ∀ m2h < nHi,
      PairDPLocalGrids.listGet 0 flat (mu * (nHi * nHi) + (m1h * nHi + m2h)) =
        blksIdx ds.val (mu ||| (m1h <<< ds.val)) (m2h <<< ds.val) a1z a2z := by
  dsimp only
  have hchk := blksIdxFlatLit_ok
  unfold blksIdxFlatCheck at hchk
  have h1 := List.all_eq_true.mp hchk (aIdx, a1z, a2z) ha
  have h2 := beq_iff_eq.mp (List.all_eq_true.mp h1 ds.val (List.mem_range.mpr ds.isLt))
  rw [h2]
  set nMu := 1 <<< ds.val
  set nHi := 1 <<< (4 - ds.val)
  have hinner : ∀ mu < nMu, ((List.range nHi).flatMap fun m1h =>
      (List.range nHi).map fun m2h =>
        blksIdx ds.val (mu ||| (m1h <<< ds.val)) (m2h <<< ds.val) a1z a2z).length = nHi * nHi := by
    intro mu _
    rw [list_length_flatMap_const _ _ nHi (fun _ _ => by simp), List.length_range]
  refine ⟨by rw [list_length_flatMap_const _ _ (nHi * nHi) (fun m hm => hinner m (List.mem_range.mp hm)), List.length_range],
    fun mu hmu m1h hm1 m2h hm2 => ?_⟩
  rw [listGet_flatMap_range 0 nMu (nHi * nHi) _ hinner hmu (by nlinarith),
      listGet_flatMap_range 0 nHi nHi _ (fun _ _ => by simp) hm1 hm2,
      listGet_map_range 0 nHi _ hm2]

private theorem parityFlat_spec (ds : Fin 4) :
    let nMu := 1 <<< ds.val
    let nHi := 1 <<< (4 - ds.val)
    (parityFlat ds.val).length = nMu * (nHi * nHi) ∧
    ∀ mu < nMu, ∀ m1h < nHi, ∀ m2h < nHi,
      PairDPLocalGrids.listGet false (parityFlat ds.val) (mu * (nHi * nHi) + (m1h * nHi + m2h)) =
        ((pop4 mu + pop4 m1h + pop4 m2h) % 2 == 0) := by
  dsimp only; unfold parityFlat
  set nMu := 1 <<< ds.val
  set nHi := 1 <<< (4 - ds.val)
  have hinner : ∀ mu < nMu, ((List.range nHi).flatMap fun m1h =>
      (List.range nHi).map fun m2h => (pop4 mu + pop4 m1h + pop4 m2h) % 2 == 0).length = nHi * nHi := by
    intro mu _
    rw [list_length_flatMap_const _ _ nHi (fun _ _ => by simp), List.length_range]
  refine ⟨by rw [list_length_flatMap_const _ _ (nHi * nHi) (fun m hm => hinner m (List.mem_range.mp hm)), List.length_range],
    fun mu hmu m1h hm1 m2h hm2 => ?_⟩
  rw [listGet_flatMap_range false nMu (nHi * nHi) _ hinner hmu (by nlinarith),
      listGet_flatMap_range false nHi nHi _ (fun _ _ => by simp) hm1 hm2,
      listGet_map_range false nHi _ hm2]

private noncomputable def exactSplitIE (is0 : Bool) (v1 v2 o : Nat) (a1z a2z : Bool) (u : Nat) : Int :=
  ∑ ds : Fin 4,
    ∑ mu ∈ Finset.range (1 <<< ds.val),
      ∑ m1h ∈ Finset.range (1 <<< (4 - ds.val)),
        ∑ m2h ∈ Finset.range (1 <<< (4 - ds.val)),
          (-1 : Int) ^ (pop4 mu + pop4 m1h + pop4 m2h) *
            ((2 ^ (3 - ds.val) * TMath is0 ds mu m1h m2h v1 v2 o *
              pUFailCnt ds.val (mu ||| (m1h <<< ds.val)) (m2h <<< ds.val) a1z a2z u : Nat) : Int)

private theorem checkV1V2Nat_implies_ineq (is0 : Bool) (v1 v2 o u : Nat) (a1z a2z : Bool)
    (hsum : v1 + v2 + o ≤ 6) (hu : u ≤ Q_PAIR) (hns : ksNeedSwap v1 v2 a1z a2z = false) :
    exactSplitIE is0 v1 v2 o a1z a2z u * (PUNIT : Int) ≤
      (locSplitGL256 is0 v1 v2 o a1z a2z u : Int) *
        ((15 * (NOf is0) ^ (v1 + v2 + o + 2) * 14 ^ (o + u) : Nat) : Int) := by
  have h12 : v1 ≤ v2 := (ksNeedSwap_false_spec ⟨v1, by omega⟩ ⟨v2, by omega⟩ a1z a2z (by dsimp only; omega) hns).1
  have hchk := checkV1V2Nat_all is0 v1 v2 h12 (by omega)
  obtain ⟨aIdx, ha_in, ha_all⟩ := aIdxs_mem_cert ⟨v1, by omega⟩ ⟨v2, by omega⟩ a1z a2z (by dsimp only; omega) hns
  unfold checkV1V2Nat checkFromT at hchk
  set oMax := 6 - v1 - v2
  have hoMax : oMax ≤ 6 := by omega
  have ho_le : o ≤ oMax := by omega
  have ha_in' : (aIdx.val, a1z, a2z) ∈
      (if v1 == v2 then [(0, false, false), (1, false, true), (3, true, true)]
       else [(0, false, false), (1, false, true), (2, true, false), (3, true, true)]) := by
    simpa using ha_in
  have h_a := List.all_eq_true.mp hchk (aIdx.val, a1z, a2z) ha_in'
  dsimp only at h_a
  have h_o := List.all_eq_true.mp h_a o (List.mem_range.mpr (by omega))
  have h_u := of_decide_eq_true (List.all_eq_true.mp h_o u (List.mem_range.mpr (by omega)))
  -- Unpack the 4 `evalDs*Nat_spec` results and `accumDsN_spec`
  set t0 := evalDs0Nat (pfOf is0) (D0Of is0) (D1Of is0) (D2Of is0) (D3Of is0) (NOf is0) (cwsOf is0) v1 v2 oMax
  set t1 := evalDs1Nat (pfOf is0) (D0Of is0) (D1Of is0) (D2Of is0) (D3Of is0) (NOf is0) (cwsByE0Of is0) v1 v2 oMax
  set t2 := evalDs2Nat (pfOf is0) (D0Of is0) (D1Of is0) (D2Of is0) (D3Of is0) (NOf is0) v1 v2 oMax
  set t3 := evalDs3Nat (pfOf is0) (D0Of is0) (D1Of is0) (D2Of is0) (D3Of is0) (NOf is0) v1 v2 oMax
  have ht0 := evalDs0Nat_spec is0 v1 v2 oMax hoMax
  have ht1 := evalDs1Nat_spec is0 v1 v2 oMax hoMax
  have ht2 := evalDs2Nat_spec is0 v1 v2 oMax hoMax
  have ht3 := evalDs3Nat_spec is0 v1 v2 oMax
  have mem_of_idx : ∀ (xs : List (List Nat)) (n : Nat), xs.length = n →
      (∀ idx < n, (PairDPLocalGrids.listGet [] xs idx).length = oMax + 1) →
      ∀ v ∈ xs, v.length = oMax + 1 := by
    intro xs n hlen hall v hv
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
    have hget : ∀ {α : Type} (l : List α) (d : α) (k : Nat) (hk : k < l.length),
        l[k]'hk = PairDPLocalGrids.listGet d l k := by
      intro α l d; induction l with
      | nil => intro k hk; simp at hk
      | cons a as ih => intro k hk; cases k with | zero => rfl | succ k' => exact ih k' (Nat.lt_of_succ_lt_succ hk)
    rw [hget xs [] idx hidx]
    exact hall idx (by omega)
  have ht0_mem : ∀ v ∈ t0, v.length = oMax + 1 :=
    mem_of_idx t0 256 ht0.1 fun idx hidx => by
      have := (ht0.2 (idx / 16) (by omega) (idx % 16) (by omega)).1
      rwa [show idx / 16 * 16 + idx % 16 = idx by omega, splitListGet_eq] at this
  have ht1_mem : ∀ v ∈ t1, v.length = oMax + 1 :=
    mem_of_idx t1 128 ht1.1 fun idx hidx => by
      have := (ht1.2 (idx / 64) (by omega) ((idx % 64) / 8) (by omega) (idx % 8) (by omega)).1
      rwa [show idx / 64 * 64 + (idx % 64) / 8 * 8 + idx % 8 = idx by omega, splitListGet_eq] at this
  have ht2_mem : ∀ v ∈ t2, v.length = oMax + 1 :=
    mem_of_idx t2 64 ht2.1 fun idx hidx => by
      have := (ht2.2 (idx / 16) (by omega) ((idx % 16) / 4) (by omega) (idx % 4) (by omega)).1
      rwa [show idx / 16 * 16 + (idx % 16) / 4 * 4 + idx % 4 = idx by omega, splitListGet_eq] at this
  have ht3_mem : ∀ v ∈ t3, v.length = oMax + 1 :=
    mem_of_idx t3 32 ht3.1 fun idx hidx => by
      have := (ht3.2 (idx / 4) (by omega) ((idx % 4) / 2) (by omega) (idx % 2) (by omega)).1
      rwa [show idx / 4 * 4 + (idx % 4) / 2 * 2 + idx % 2 = idx by omega, splitListGet_eq] at this
  set biDs := PairDPKSplitData.listGet [] blksIdxFlatLit aIdx.val
  have hbi0 := blksIdxFlatLit_spec ha_all f40
  have hbi1 := blksIdxFlatLit_spec ha_all f41
  have hbi2 := blksIdxFlatLit_spec ha_all f42
  have hbi3 := blksIdxFlatLit_spec ha_all f43
  have hp0 := parityFlat_spec f40
  have hp1 := parityFlat_spec f41
  have hp2 := parityFlat_spec f42
  have hp3 := parityFlat_spec f43
  set zO := List.replicate (oMax + 1) 0
  set z59 := List.replicate 59 zO
  have hz59L : z59.length = 59 := List.length_replicate
  have hz59M : ∀ x ∈ z59, x.length = oMax + 1 := fun x hx => by
    rw [List.mem_replicate] at hx; rw [hx.2]; exact List.length_replicate
  have hacc0 := accumDsN_spec 8 (oMax + 1) (PairDPKSplitData.listGet [] biDs 0) (parityFlat 0) t0
    (by rw [hbi0.1, ht0.1]; rfl) (by rw [hp0.1, ht0.1]; rfl) ht0_mem z59 z59 hz59L hz59L hz59M hz59M
  set acc0 := accumDsN 8 (PairDPKSplitData.listGet [] biDs 0) (parityFlat 0) t0 (z59, z59)
  have hacc1 := accumDsN_spec 4 (oMax + 1) (PairDPKSplitData.listGet [] biDs 1) (parityFlat 1) t1
    (by rw [hbi1.1, ht1.1]; rfl) (by rw [hp1.1, ht1.1]; rfl) ht1_mem acc0.1 acc0.2 hacc0.1 hacc0.2.1 hacc0.2.2.1 hacc0.2.2.2.1
  set acc1 := accumDsN 4 (PairDPKSplitData.listGet [] biDs 1) (parityFlat 1) t1 acc0
  have hacc2 := accumDsN_spec 2 (oMax + 1) (PairDPKSplitData.listGet [] biDs 2) (parityFlat 2) t2
    (by rw [hbi2.1, ht2.1]; rfl) (by rw [hp2.1, ht2.1]; rfl) ht2_mem acc1.1 acc1.2 hacc1.1 hacc1.2.1 hacc1.2.2.1 hacc1.2.2.2.1
  set acc2 := accumDsN 2 (PairDPKSplitData.listGet [] biDs 2) (parityFlat 2) t2 acc1
  have hacc3 := accumDsN_spec 1 (oMax + 1) (PairDPKSplitData.listGet [] biDs 3) (parityFlat 3) t3
    (by rw [hbi3.1, ht3.1]; rfl) (by rw [hp3.1, ht3.1]; rfl) ht3_mem acc2.1 acc2.2 hacc2.1 hacc2.2.1 hacc2.2.2.1 hacc2.2.2.2.1
  set acc3 := accumDsN 1 (PairDPKSplitData.listGet [] biDs 3) (parityFlat 3) t3 acc2
  -- Show `(dotW acc3.1 : Int) - (dotW acc3.2 : Int) = exactSplitIE ...`
  have hds_contrib : ∀ (ds : Fin 4) (wDs : Nat) (ts : List (List Nat)),
      wDs = 2 ^ (3 - ds.val) →
      ts.length = (1 <<< ds.val) * ((1 <<< (4 - ds.val)) * (1 <<< (4 - ds.val))) →
      (∀ mu < 1 <<< ds.val, ∀ m1h < 1 <<< (4 - ds.val), ∀ m2h < 1 <<< (4 - ds.val),
        PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] ts (mu * ((1 <<< (4 - ds.val)) * (1 <<< (4 - ds.val))) + (m1h * (1 <<< (4 - ds.val)) + m2h))) o =
          TMath is0 ds mu m1h m2h v1 v2 o) →
      (∑ j ∈ Finset.range 59,
        (((∑ idx ∈ Finset.range ts.length,
            if PairDPLocalGrids.listGet 0 (PairDPKSplitData.listGet [] biDs ds.val) idx = j ∧
               PairDPLocalGrids.listGet false (parityFlat ds.val) idx = true then
              wDs * PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] ts idx) o else 0) : Int) -
         ((∑ idx ∈ Finset.range ts.length,
            if PairDPLocalGrids.listGet 0 (PairDPKSplitData.listGet [] biDs ds.val) idx = j ∧
               PairDPLocalGrids.listGet false (parityFlat ds.val) idx = false then
              wDs * PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] ts idx) o else 0) : Int)) *
        (PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] pUFailTbl j) u : Int)) =
      ∑ mu ∈ Finset.range (1 <<< ds.val),
        ∑ m1h ∈ Finset.range (1 <<< (4 - ds.val)),
          ∑ m2h ∈ Finset.range (1 <<< (4 - ds.val)),
            (-1 : Int) ^ (pop4 mu + pop4 m1h + pop4 m2h) *
              ((2 ^ (3 - ds.val) * TMath is0 ds mu m1h m2h v1 v2 o *
                pUFailCnt ds.val (mu ||| (m1h <<< ds.val)) (m2h <<< ds.val) a1z a2z u : Nat) : Int) := by
    intro ds wDs ts hwDs htsL htsV
    have hbi := blksIdxFlatLit_spec ha_all ds
    have hpa := parityFlat_spec ds
    have hstep1 : (∑ j ∈ Finset.range 59,
        (((∑ idx ∈ Finset.range ts.length,
            if PairDPLocalGrids.listGet 0 (PairDPKSplitData.listGet [] biDs ds.val) idx = j ∧
               PairDPLocalGrids.listGet false (parityFlat ds.val) idx = true then
              wDs * PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] ts idx) o else 0) : Int) -
         ((∑ idx ∈ Finset.range ts.length,
            if PairDPLocalGrids.listGet 0 (PairDPKSplitData.listGet [] biDs ds.val) idx = j ∧
               PairDPLocalGrids.listGet false (parityFlat ds.val) idx = false then
              wDs * PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] ts idx) o else 0) : Int)) *
        (PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] pUFailTbl j) u : Int)) =
        ∑ idx ∈ Finset.range ts.length,
          ∑ j ∈ Finset.range 59,
            if PairDPLocalGrids.listGet 0 (PairDPKSplitData.listGet [] biDs ds.val) idx = j then
              (if PairDPLocalGrids.listGet false (parityFlat ds.val) idx = true then (1 : Int) else -1) *
              ((wDs * PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] ts idx) o *
                PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] pUFailTbl j) u : Nat) : Int)
            else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun idx _ => ?_
      by_cases hbj : PairDPLocalGrids.listGet 0 (PairDPKSplitData.listGet [] biDs ds.val) idx = j
      · cases hpv : PairDPLocalGrids.listGet false (parityFlat ds.val) idx <;>
          simp [hbj]
      · simp [hbj]
    rw [hstep1, htsL, sum_range_mul]
    refine Finset.sum_congr rfl fun mu hmu => ?_
    rw [sum_range_mul]
    refine Finset.sum_congr rfl fun m1h hm1 => Finset.sum_congr rfl fun m2h hm2 => ?_
    have hmu' := Finset.mem_range.mp hmu
    have hm1' := Finset.mem_range.mp hm1
    have hm2' := Finset.mem_range.mp hm2
    set idx := mu * ((1 <<< (4 - ds.val)) * (1 <<< (4 - ds.val))) + (m1h * (1 <<< (4 - ds.val)) + m2h)
    have hbi_eq : PairDPLocalGrids.listGet 0 (PairDPKSplitData.listGet [] biDs ds.val) idx =
        blksIdx ds.val (mu ||| (m1h <<< ds.val)) (m2h <<< ds.val) a1z a2z := hbi.2 mu hmu' m1h hm1' m2h hm2'
    have hpa_eq : PairDPLocalGrids.listGet false (parityFlat ds.val) idx =
        ((pop4 mu + pop4 m1h + pop4 m2h) % 2 == 0) := hpa.2 mu hmu' m1h hm1' m2h hm2'
    have hts_eq : PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] ts idx) o =
        TMath is0 ds mu m1h m2h v1 v2 o := htsV mu hmu' m1h hm1' m2h hm2'
    have hsign : (if ((pop4 mu + pop4 m1h + pop4 m2h) % 2 == 0) = true then (1 : Int) else -1) =
        (-1 : Int) ^ (pop4 mu + pop4 m1h + pop4 m2h) := by
      rcases Nat.even_or_odd (pop4 mu + pop4 m1h + pop4 m2h) with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk, ← two_mul, show (2 * k) % 2 = 0 by omega, beq_self_eq_true, if_pos rfl, pow_mul]; norm_num
      · rw [hk, show (2 * k + 1) % 2 = 1 by omega, if_neg (by decide), pow_succ, pow_mul]; norm_num
    rw [hbi_eq, hpa_eq, hts_eq, hsign, hwDs]
    unfold pUFailCnt
    set bi := blksIdx ds.val (mu ||| (m1h <<< ds.val)) (m2h <<< ds.val) a1z a2z
    by_cases hbi59 : bi < 59
    · rw [if_pos hbi59, Finset.sum_eq_single bi]
      · rw [if_pos rfl, splitListGet_eq]
      · intro j _ hne; exact if_neg (Ne.symm hne)
      · intro hnm; exact absurd (Finset.mem_range.mpr hbi59) hnm
    · rw [if_neg hbi59, Nat.mul_zero, Nat.cast_zero, mul_zero]
      exact Finset.sum_eq_zero fun j hj => if_neg (by have := Finset.mem_range.mp hj; omega)
  let dotWNat (ws : List (List Nat)) : Nat :=
    (List.zip ws pUFailTbl).foldl (fun acc ⟨wVec, pRow⟩ =>
      let wv := PairDPKSplitData.listGetN wVec o
      if wv == 0 then acc else acc + wv * PairDPKSplitData.listGetN pRow u) 0
  have hdot_diff : (dotWNat acc3.1 : Int) - (dotWNat acc3.2 : Int) =
      exactSplitIE is0 v1 v2 o a1z a2z u := by
    dsimp only [dotWNat]
    rw [dotW_spec acc3.1 hacc3.1 o u, dotW_spec acc3.2 hacc3.2.1 o u]
    push_cast
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ j ∈ Finset.range 59,
        (PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] acc3.1 j) o : Int) *
          (PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] pUFailTbl j) u : Int) -
        (PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] acc3.2 j) o : Int) *
          (PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] pUFailTbl j) u : Int) =
        (((∑ idx ∈ Finset.range t0.length, if PairDPLocalGrids.listGet 0 (PairDPKSplitData.listGet [] biDs 0) idx = j ∧ PairDPLocalGrids.listGet false (parityFlat 0) idx = true then 8 * PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] t0 idx) o else 0 : Int) -
          (∑ idx ∈ Finset.range t0.length, if PairDPLocalGrids.listGet 0 (PairDPKSplitData.listGet [] biDs 0) idx = j ∧ PairDPLocalGrids.listGet false (parityFlat 0) idx = false then 8 * PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] t0 idx) o else 0 : Int)) *
         (PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] pUFailTbl j) u : Int)) +
        (((∑ idx ∈ Finset.range t1.length, if PairDPLocalGrids.listGet 0 (PairDPKSplitData.listGet [] biDs 1) idx = j ∧ PairDPLocalGrids.listGet false (parityFlat 1) idx = true then 4 * PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] t1 idx) o else 0 : Int) -
          (∑ idx ∈ Finset.range t1.length, if PairDPLocalGrids.listGet 0 (PairDPKSplitData.listGet [] biDs 1) idx = j ∧ PairDPLocalGrids.listGet false (parityFlat 1) idx = false then 4 * PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] t1 idx) o else 0 : Int)) *
         (PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] pUFailTbl j) u : Int)) +
        (((∑ idx ∈ Finset.range t2.length, if PairDPLocalGrids.listGet 0 (PairDPKSplitData.listGet [] biDs 2) idx = j ∧ PairDPLocalGrids.listGet false (parityFlat 2) idx = true then 2 * PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] t2 idx) o else 0 : Int) -
          (∑ idx ∈ Finset.range t2.length, if PairDPLocalGrids.listGet 0 (PairDPKSplitData.listGet [] biDs 2) idx = j ∧ PairDPLocalGrids.listGet false (parityFlat 2) idx = false then 2 * PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] t2 idx) o else 0 : Int)) *
         (PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] pUFailTbl j) u : Int)) +
        (((∑ idx ∈ Finset.range t3.length, if PairDPLocalGrids.listGet 0 (PairDPKSplitData.listGet [] biDs 3) idx = j ∧ PairDPLocalGrids.listGet false (parityFlat 3) idx = true then 1 * PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] t3 idx) o else 0 : Int) -
          (∑ idx ∈ Finset.range t3.length, if PairDPLocalGrids.listGet 0 (PairDPKSplitData.listGet [] biDs 3) idx = j ∧ PairDPLocalGrids.listGet false (parityFlat 3) idx = false then 1 * PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] t3 idx) o else 0 : Int)) *
         (PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] pUFailTbl j) u : Int)) := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hz0 : PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] z59 j) o = 0 := by
        rw [listGet_replicate [] zO 59 hj', splitListGetN_eq, listGetN_replicate 0 (oMax + 1) (i := o) (by omega)]
      have h3 := hacc3.2.2.2.2 j hj' o (by omega)
      have h2 := hacc2.2.2.2.2 j hj' o (by omega)
      have h1 := hacc1.2.2.2.2 j hj' o (by omega)
      have h0 := hacc0.2.2.2.2 j hj' o (by omega)
      rw [h3.1, h3.2, h2.1, h2.2, h1.1, h1.2, h0.1, h0.2, hz0]
      push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hc0 := hds_contrib f40 8 t0 rfl (by rw [ht0.1]; rfl) (fun mu hmu m1h hm1 m2h hm2 => by
      dsimp only [f40] at hmu
      have hmu0 : mu = 0 := by omega
      subst hmu0; simpa [splitListGet_eq] using (ht0.2 m1h hm1 m2h hm2).2 o ho_le)
    have hc1 := hds_contrib f41 4 t1 rfl (by rw [ht1.1]; rfl) (fun mu hmu m1h hm1 m2h hm2 => by
      have hidx : mu * (8 * 8) + (m1h * 8 + m2h) = mu * 64 + m1h * 8 + m2h := by omega
      simpa [hidx, splitListGet_eq] using (ht1.2 mu hmu m1h hm1 m2h hm2).2 o ho_le)
    have hc2 := hds_contrib f42 2 t2 rfl (by rw [ht2.1]; rfl) (fun mu hmu m1h hm1 m2h hm2 => by
      have hidx : mu * (4 * 4) + (m1h * 4 + m2h) = mu * 16 + m1h * 4 + m2h := by omega
      simpa [hidx, splitListGet_eq] using (ht2.2 mu hmu m1h hm1 m2h hm2).2 o ho_le)
    have hc3 := hds_contrib f43 1 t3 rfl (by rw [ht3.1]; rfl) (fun mu hmu m1h hm1 m2h hm2 => by
      have hidx : mu * (2 * 2) + (m1h * 2 + m2h) = mu * 4 + m1h * 2 + m2h := by omega
      simpa [hidx, splitListGet_eq] using (ht3.2 mu hmu m1h hm1 m2h hm2).2 o ho_le)
    simp only [f40, f41, f42, f43, Nat.cast_ofNat, Nat.cast_one] at hc0 hc1 hc2 hc3
    rw [hc0, hc1, hc2, hc3]
    unfold exactSplitIE; rw [Fin.sum_univ_four]; rfl
  have hden : (15 * (NOf is0) ^ (v1 + v2 + o + 2) * 14 ^ o) * PairDPKSplitData.listGetN (scalePows 1 14 Q_PAIR) u =
      15 * (NOf is0) ^ (v1 + v2 + o + 2) * 14 ^ (o + u) := by
    rw [scalePows_getN 1 14 Q_PAIR u hu, one_mul, pow_add]; ring
  have href : PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] (if is0 then locSplitRows0 else locSplitRowsM) (ksRowIdx v1 v2 o a1z a2z)) u =
      locSplitGL256 is0 v1 v2 o a1z a2z u := by
    unfold locSplitGL256; rw [if_pos (show v1 + v2 + o ≤ 6 ∧ u ≤ Q_PAIR from ⟨hsum, hu⟩)]
  have h_u' : dotWNat acc3.1 * PUNIT ≤
      dotWNat acc3.2 * PUNIT +
      locSplitGL256 is0 v1 v2 o a1z a2z u * (15 * (NOf is0) ^ (v1 + v2 + o + 2) * 14 ^ (o + u)) := by
    rw [← href, ← hden]
    exact h_u
  have h_int : (dotWNat acc3.1 : Int) * (PUNIT : Int) ≤
      (dotWNat acc3.2 : Int) * (PUNIT : Int) +
      (locSplitGL256 is0 v1 v2 o a1z a2z u : Int) * ((15 * (NOf is0) ^ (v1 + v2 + o + 2) * 14 ^ (o + u) : Nat) : Int) := by
    exact_mod_cast h_u'
  rw [← hdot_diff]
  linarith

/-! ### 6. 4-Population Inclusion-Exclusion, Exact Fiber Reduction, Symmetry & `guardlessLocSplitBound256` -/

private noncomputable def jointGames4 {K : Type*} [Fintype K] [DecidableEq K]
    (V1 V2 O U A1 A2 D C : Type*)
    [Fintype V1] [Fintype V2] [Fintype O] [Fintype U]
    [Fintype A1] [Fintype A2] [Fintype D] [Fintype C]
    (p1 : A1 → K → Prop) (p2 : A2 → K → Prop) (pO : D → K → Prop) (pU : (U → C) → K → Prop) :
    Finset (((V1 → A1) × (V2 → A2)) × ((O → D) × (U → C))) :=
  Finset.univ.filter fun q =>
    ∀ i : K, (∃ h, p1 (q.1.1 h) i) ∨ (∃ h, p2 (q.1.2 h) i) ∨ (∃ o', pO (q.2.1 o') i) ∨ pU q.2.2 i

private theorem jointGames4_card {K : Type*} [Fintype K] [DecidableEq K]
    (V1 V2 O U A1 A2 D C : Type*)
    [Fintype V1] [Fintype V2] [Fintype O] [Fintype U]
    [Fintype A1] [Fintype A2] [Fintype D] [Fintype C]
    (p1 : A1 → K → Prop) (p2 : A2 → K → Prop) (pO : D → K → Prop) (pU : (U → C) → K → Prop) :
    ((jointGames4 V1 V2 O U A1 A2 D C p1 p2 pO pU).card : Int) =
      ∑ S ∈ (Finset.univ : Finset K).powerset,
        (-1 : Int) ^ S.card *
          (((allMiss p1 S).card : Int) ^ Fintype.card V1 *
           ((allMiss p2 S).card : Int) ^ Fintype.card V2 *
           ((allMiss pO S).card : Int) ^ Fintype.card O *
           ((Finset.univ.filter fun f : U → C => ∀ i ∈ S, ¬ pU f i).card : Int)) := by
  let bad (i : K) : Finset (((V1 → A1) × (V2 → A2)) × ((O → D) × (U → C))) :=
    Finset.univ.filter fun q =>
      (∀ h, ¬ p1 (q.1.1 h) i) ∧ (∀ h, ¬ p2 (q.1.2 h) i) ∧ (∀ o', ¬ pO (q.2.1 o') i) ∧ ¬ pU q.2.2 i
  have hgame : jointGames4 V1 V2 O U A1 A2 D C p1 p2 pO pU = Finset.univ.inf (fun i => (bad i)ᶜ) := by
    ext q
    simp only [jointGames4, Finset.mem_inf, Finset.mem_compl, bad, Finset.mem_filter, Finset.mem_univ,
      true_and, true_imp_iff]
    constructor <;> intro h i
    · intro hbad
      rcases h i with ⟨h1, hh1⟩ | ⟨h2, hh2⟩ | ⟨o', ho'⟩ | hu
      · exact hbad.1 h1 hh1
      · exact hbad.2.1 h2 hh2
      · exact hbad.2.2.1 o' ho'
      · exact hbad.2.2.2 hu
    · by_cases h1 : ∃ h, p1 (q.1.1 h) i
      · exact Or.inl h1
      · push Not at h1
        by_cases h2 : ∃ h, p2 (q.1.2 h) i
        · exact Or.inr (Or.inl h2)
        · push Not at h2
          by_cases h3 : ∃ o', pO (q.2.1 o') i
          · exact Or.inr (Or.inr (Or.inl h3))
          · push Not at h3
            exact Or.inr (Or.inr (Or.inr (by by_contra hu; exact h i ⟨h1, h2, h3, hu⟩)))
  rw [hgame, Finset.inclusion_exclusion_card_inf_compl]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hgroups : S.inf bad =
      ((Fintype.piFinset (fun _ : V1 => allMiss p1 S)) ×ˢ (Fintype.piFinset (fun _ : V2 => allMiss p2 S))) ×ˢ
      ((Fintype.piFinset (fun _ : O => allMiss pO S)) ×ˢ (Finset.univ.filter fun f : U → C => ∀ i ∈ S, ¬ pU f i)) := by
    ext q
    simp only [Finset.mem_inf, bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      allMiss, Fintype.mem_piFinset]
    constructor
    · intro h
      exact ⟨⟨fun j i hi => (h i hi).1 j, fun j i hi => (h i hi).2.1 j⟩,
             ⟨fun j i hi => (h i hi).2.2.1 j, fun i hi => (h i hi).2.2.2⟩⟩
    · rintro ⟨⟨x1, x2⟩, ⟨xO, xU⟩⟩ i hi
      exact ⟨fun j => x1 j i hi, fun j => x2 j i hi, fun j => xO j i hi, xU i hi⟩
  simp only [hgroups, Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Nat.cast_mul, Nat.cast_pow, mul_assoc]

private def mkMaskSet (ds : Fin 4) (mu m1h m2h : Nat) :
    Finset (Fin ds.val ⊕ (Fin (4 - ds.val) ⊕ Fin (4 - ds.val))) :=
  (finsetOfMask (n := ds.val) mu).image Sum.inl ∪
  ((finsetOfMask (n := 4 - ds.val) m1h).image (Sum.inr ∘ Sum.inl) ∪
   (finsetOfMask (n := 4 - ds.val) m2h).image (Sum.inr ∘ Sum.inr))

private theorem mem_mkMaskSet_inl (ds : Fin 4) (mu m1h m2h : Nat) (d : Fin ds.val) :
    Sum.inl d ∈ mkMaskSet ds mu m1h m2h ↔ d ∈ finsetOfMask (n := ds.val) mu := by
  simp [mkMaskSet]

private theorem mem_mkMaskSet_inr_inl (ds : Fin 4) (mu m1h m2h : Nat) (k : Fin (4 - ds.val)) :
    Sum.inr (Sum.inl k) ∈ mkMaskSet ds mu m1h m2h ↔ k ∈ finsetOfMask (n := 4 - ds.val) m1h := by
  simp [mkMaskSet]

private theorem mem_mkMaskSet_inr_inr (ds : Fin 4) (mu m1h m2h : Nat) (k : Fin (4 - ds.val)) :
    Sum.inr (Sum.inr k) ∈ mkMaskSet ds mu m1h m2h ↔ k ∈ finsetOfMask (n := 4 - ds.val) m2h := by
  simp [mkMaskSet]

private theorem card_mkMaskSet (ds : Fin 4) {mu m1h m2h : Nat}
    (hmu : mu < 1 <<< ds.val) (hm1 : m1h < 1 <<< (4 - ds.val)) (hm2 : m2h < 1 <<< (4 - ds.val)) :
    (mkMaskSet ds mu m1h m2h).card = pop4 mu + pop4 m1h + pop4 m2h := by
  unfold mkMaskSet
  have hd1 : Disjoint ((finsetOfMask (n := ds.val) mu).image Sum.inl)
      ((finsetOfMask (n := 4 - ds.val) m1h).image (Sum.inr ∘ Sum.inl) ∪
       (finsetOfMask (n := 4 - ds.val) m2h).image (Sum.inr ∘ Sum.inr)) := by
    rw [Finset.disjoint_left]; intro x hx hy
    rcases Finset.mem_image.mp hx with ⟨_, _, rfl⟩
    rcases Finset.mem_union.mp hy with h | h <;> rcases Finset.mem_image.mp h with ⟨_, _, hbad⟩ <;> cases hbad
  have hd2 : Disjoint ((finsetOfMask (n := 4 - ds.val) m1h).image (Sum.inr (α := Fin ds.val) ∘ Sum.inl))
      ((finsetOfMask (n := 4 - ds.val) m2h).image (Sum.inr (α := Fin ds.val) ∘ Sum.inr)) := by
    rw [Finset.disjoint_left]; intro x hx hy
    rcases Finset.mem_image.mp hx with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨_, _, hbad⟩; cases hbad
  rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ (Sum.inr_injective.comp Sum.inl_injective),
      Finset.card_image_of_injective _ (Sum.inr_injective.comp Sum.inr_injective),
      finsetOfMask_card_eq_pop4 ⟨ds.val, by omega⟩ ⟨mu, hmu⟩,
      finsetOfMask_card_eq_pop4 ⟨4 - ds.val, by omega⟩ ⟨m1h, hm1⟩,
      finsetOfMask_card_eq_pop4 ⟨4 - ds.val, by omega⟩ ⟨m2h, hm2⟩]
  dsimp only
  omega

private theorem sum_powerset_mkMaskSet (ds : Fin 4)
    (f : Finset (Fin ds.val ⊕ (Fin (4 - ds.val) ⊕ Fin (4 - ds.val))) → Int) :
    (∑ S ∈ (Finset.univ : Finset (Fin ds.val ⊕ (Fin (4 - ds.val) ⊕ Fin (4 - ds.val)))).powerset, f S) =
      ∑ mu ∈ Finset.range (1 <<< ds.val),
        ∑ m1h ∈ Finset.range (1 <<< (4 - ds.val)),
          ∑ m2h ∈ Finset.range (1 <<< (4 - ds.val)),
            f (mkMaskSet ds mu m1h m2h) := by
  have hprod : ∑ mu ∈ Finset.range (1 <<< ds.val),
      ∑ m1h ∈ Finset.range (1 <<< (4 - ds.val)),
        ∑ m2h ∈ Finset.range (1 <<< (4 - ds.val)), f (mkMaskSet ds mu m1h m2h) =
      ∑ t ∈ (Finset.range (1 <<< ds.val)) ×ˢ
            ((Finset.range (1 <<< (4 - ds.val))) ×ˢ (Finset.range (1 <<< (4 - ds.val)))),
        f (mkMaskSet ds t.1 t.2.1 t.2.2) := by
    rw [Finset.sum_product]; refine Finset.sum_congr rfl fun mu _ => by rw [Finset.sum_product]
  rw [hprod]
  symm
  refine Finset.sum_bij (fun t _ => mkMaskSet ds t.1 t.2.1 t.2.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro _ _; exact Finset.mem_powerset.mpr (Finset.subset_univ _)
  · intro t1 ht1 t2 ht2 heq
    simp only [Finset.mem_product, Finset.mem_range] at ht1 ht2
    have h0 : finsetOfMask (n := ds.val) t1.1 = finsetOfMask (n := ds.val) t2.1 := by
      ext d; rw [← mem_mkMaskSet_inl ds t1.1 t1.2.1 t1.2.2, ← mem_mkMaskSet_inl ds t2.1 t2.2.1 t2.2.2, heq]
    have h1 : finsetOfMask (n := 4 - ds.val) t1.2.1 = finsetOfMask (n := 4 - ds.val) t2.2.1 := by
      ext k; rw [← mem_mkMaskSet_inr_inl ds t1.1 t1.2.1 t1.2.2, ← mem_mkMaskSet_inr_inl ds t2.1 t2.2.1 t2.2.2, heq]
    have h2 : finsetOfMask (n := 4 - ds.val) t1.2.2 = finsetOfMask (n := 4 - ds.val) t2.2.2 := by
      ext k; rw [← mem_mkMaskSet_inr_inr ds t1.1 t1.2.1 t1.2.2, ← mem_mkMaskSet_inr_inr ds t2.1 t2.2.1 t2.2.2, heq]
    have e0 := maskOfFinset_finsetOfMask_n ⟨ds.val, by omega⟩ ⟨t1.1, ht1.1⟩
    have e0' := maskOfFinset_finsetOfMask_n ⟨ds.val, by omega⟩ ⟨t2.1, ht2.1⟩
    have e1 := maskOfFinset_finsetOfMask_n ⟨4 - ds.val, by omega⟩ ⟨t1.2.1, ht1.2.1⟩
    have e1' := maskOfFinset_finsetOfMask_n ⟨4 - ds.val, by omega⟩ ⟨t2.2.1, ht2.2.1⟩
    have e2 := maskOfFinset_finsetOfMask_n ⟨4 - ds.val, by omega⟩ ⟨t1.2.2, ht1.2.2⟩
    have e2' := maskOfFinset_finsetOfMask_n ⟨4 - ds.val, by omega⟩ ⟨t2.2.2, ht2.2.2⟩
    dsimp only at e0 e0' e1 e1' e2 e2'
    refine Prod.ext (by rw [← e0, ← e0', h0]) (Prod.ext (by rw [← e1, ← e1', h1]) (by rw [← e2, ← e2', h2]))
  · intro S _
    let s0 : Finset (Fin ds.val) := Finset.univ.filter fun d => Sum.inl d ∈ S
    let s1 : Finset (Fin (4 - ds.val)) := Finset.univ.filter fun k => Sum.inr (Sum.inl k) ∈ S
    let s2 : Finset (Fin (4 - ds.val)) := Finset.univ.filter fun k => Sum.inr (Sum.inr k) ∈ S
    refine ⟨(maskOfFinset s0, maskOfFinset s1, maskOfFinset s2),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (maskOfFinset_lt_n ⟨ds.val, by omega⟩ s0),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (maskOfFinset_lt_n ⟨4 - ds.val, by omega⟩ s1),
          Finset.mem_range.mpr (maskOfFinset_lt_n ⟨4 - ds.val, by omega⟩ s2)⟩⟩, ?_⟩
    ext x
    rcases x with d | (k | k)
    · rw [mem_mkMaskSet_inl, finsetOfMask_maskOfFinset_n ⟨ds.val, by omega⟩ s0]; simp [s0]
    · rw [mem_mkMaskSet_inr_inl, finsetOfMask_maskOfFinset_n ⟨4 - ds.val, by omega⟩ s1]; simp [s1]
    · rw [mem_mkMaskSet_inr_inr, finsetOfMask_maskOfFinset_n ⟨4 - ds.val, by omega⟩ s2]; simp [s2]

private noncomputable def locSplitCellCard (is0 : Bool)
    (V1 V2 O U : Type) [Fintype V1] [Fintype V2] [Fintype O] [Fintype U]
    (a1z a2z : Bool) (lp : NePair16) (wp : RankOf is0 × RankOf is0) : Nat :=
  (Finset.univ.filter (fun q : ((V1 → RankOf is0) × (V2 → RankOf is0)) ×
      ((O → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × RankOf is0) ×
       (U → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2})) =>
    (∀ d : Fin 4,
      (∃ h : V1, hitMeetsGL (shOf_m is0) (rWordOf is0 wp.1) (rWordOf is0 (q.1.1 h)) d) ∨
      (∃ h : V2, priorMeetsGL lp.val.1 (fun i => ((rWordOf is0 wp.1).val ⟨i.val, by rw [shOf_m]; exact i.isLt⟩).val)
        lp.val.2 (fun i => ((rWordOf is0 (q.1.2 h)).val ⟨i.val, by rw [shOf_m]; exact i.isLt⟩).val) d) ∨
      (∃ o' : O, priorMeetsGL lp.val.1 (fun i => ((rWordOf is0 wp.1).val ⟨i.val, by rw [shOf_m]; exact i.isLt⟩).val)
        (q.2.1 o').1.val (fun i => ((rWordOf is0 (q.2.1 o').2).val ⟨i.val, by rw [shOf_m]; exact i.isLt⟩).val) d) ∨
      (∀ x : Fin 16, inSibBlock d lp.val.1 x → (a2z = true ∧ x = lp.val.2) ∨ ∃ i : U, (q.2.2 i).val = x)) ∧
    (∀ d : Fin 4,
      (∃ h : V2, hitMeetsGL (shOf_m is0) (rWordOf is0 wp.2) (rWordOf is0 (q.1.2 h)) d) ∨
      (∃ h : V1, priorMeetsGL lp.val.2 (fun i => ((rWordOf is0 wp.2).val ⟨i.val, by rw [shOf_m]; exact i.isLt⟩).val)
        lp.val.1 (fun i => ((rWordOf is0 (q.1.1 h)).val ⟨i.val, by rw [shOf_m]; exact i.isLt⟩).val) d) ∨
      (∃ o' : O, priorMeetsGL lp.val.2 (fun i => ((rWordOf is0 wp.2).val ⟨i.val, by rw [shOf_m]; exact i.isLt⟩).val)
        (q.2.1 o').1.val (fun i => ((rWordOf is0 (q.2.1 o').2).val ⟨i.val, by rw [shOf_m]; exact i.isLt⟩).val) d) ∨
      (∀ x : Fin 16, inSibBlock d lp.val.2 x → (a1z = true ∧ x = lp.val.1) ∨ ∃ i : U, (q.2.2 i).val = x)))).card

private theorem locSplitCell_eq_ie (is0 : Bool)
    (V1 V2 O U : Type) [Fintype V1] [Fintype V2] [Fintype O] [Fintype U]
    (hu : Fintype.card U ≤ Q_PAIR) (a1z a2z : Bool)
    (lp : NePair16) (ds : Fin 4) (hds : inSibBlock ds lp.val.1 lp.val.2)
    (wp : RankOf is0 × RankOf is0) :
    (locSplitCellCard is0 V1 V2 O U a1z a2z lp wp : Int) =
      ∑ mu ∈ Finset.range (1 <<< ds.val),
        ∑ m1h ∈ Finset.range (1 <<< (4 - ds.val)),
          ∑ m2h ∈ Finset.range (1 <<< (4 - ds.val)),
            (-1 : Int) ^ (pop4 mu + pop4 m1h + pop4 m2h) *
              (let e (d : Fin 4) := max (cwCoordR wp.1 d) (cwCoordR wp.2 d)
               let b1 := (m1h &&& 1) != 0
               let b2 := (m2h &&& 1) != 0
               let cV1 := if b2 then 0 else cVSide is0 ds mu m1h e wp.1
               let cV2 := if b1 then 0 else cVSide is0 ds mu m2h e wp.2
               let cO := c0Shared is0 ds mu e +
                         (if b2 then 0 else dOSide is0 ds mu m1h e wp.1) +
                         (if b1 then 0 else dOSide is0 ds mu m2h e wp.2)
               ((cV1 ^ Fintype.card V1 * cV2 ^ Fintype.card V2 * cO ^ Fintype.card O *
                 pUFailCnt ds.val (mu ||| (m1h <<< ds.val)) (m2h <<< ds.val) a1z a2z (Fintype.card U) : Nat) : Int)) := by
  set l1 := lp.val.1
  set l2 := lp.val.2
  let Other := {x : Fin 16 // x ≠ l1 ∧ x ≠ l2}
  let K := Fin ds.val ⊕ (Fin (4 - ds.val) ⊕ Fin (4 - ds.val))
  let e (d : Fin 4) := max (cwCoordR wp.1 d) (cwCoordR wp.2 d)
  let p1 (a : RankOf is0) : K → Prop
    | Sum.inl d => e ⟨d.val, by omega⟩ ≤ cwCoordR a ⟨d.val, by omega⟩
    | Sum.inr (Sum.inl k) => hitMeetsGL (shOf_m is0) (rWordOf is0 wp.1) (rWordOf is0 a) ⟨ds.val + k.val, by omega⟩
    | Sum.inr (Sum.inr k) => priorMeetsGL l2 (cwCoordR wp.2) l1 (cwCoordR a) ⟨ds.val + k.val, by omega⟩
  let p2 (a : RankOf is0) : K → Prop
    | Sum.inl d => e ⟨d.val, by omega⟩ ≤ cwCoordR a ⟨d.val, by omega⟩
    | Sum.inr (Sum.inl k) => priorMeetsGL l1 (cwCoordR wp.1) l2 (cwCoordR a) ⟨ds.val + k.val, by omega⟩
    | Sum.inr (Sum.inr k) => hitMeetsGL (shOf_m is0) (rWordOf is0 wp.2) (rWordOf is0 a) ⟨ds.val + k.val, by omega⟩
  let pO (ox : Other × RankOf is0) : K → Prop
    | Sum.inl d => inSibBlock ⟨d.val, by omega⟩ l1 ox.1.val ∨
        (inSameSubtree ⟨d.val, by omega⟩ l1 ox.1.val ∧ e ⟨d.val, by omega⟩ ≤ cwCoordR ox.2 ⟨d.val, by omega⟩)
    | Sum.inr (Sum.inl k) => priorMeetsGL l1 (cwCoordR wp.1) ox.1.val (cwCoordR ox.2) ⟨ds.val + k.val, by omega⟩
    | Sum.inr (Sum.inr k) => priorMeetsGL l2 (cwCoordR wp.2) ox.1.val (cwCoordR ox.2) ⟨ds.val + k.val, by omega⟩
  let pU (gu : U → Other) : K → Prop
    | Sum.inl d => ∀ x : Fin 16, inSibBlock ⟨d.val, by omega⟩ l1 x → ∃ i : U, (gu i).val = x
    | Sum.inr (Sum.inl k) => ∀ x : Fin 16, inSibBlock ⟨ds.val + k.val, by omega⟩ l1 x →
        (a2z = true ∧ x = l2) ∨ ∃ i : U, (gu i).val = x
    | Sum.inr (Sum.inr k) => ∀ x : Fin 16, inSibBlock ⟨ds.val + k.val, by omega⟩ l2 x →
        (a1z = true ∧ x = l1) ∨ ∃ i : U, (gu i).val = x
  -- Step 1: Identify filter set with `jointGames4`
  have hset_eq : locSplitCellCard is0 V1 V2 O U a1z a2z lp wp =
      (jointGames4 V1 V2 O U (RankOf is0) (RankOf is0) (Other × RankOf is0) Other p1 p2 pO pU).card := by
    unfold locSplitCellCard jointGames4
    congr 1; ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt_iff (d : Fin ds.val) :
        let df : Fin 4 := ⟨d.val, by omega⟩
        ((∃ h : V1, hitMeetsGL (shOf_m is0) (rWordOf is0 wp.1) (rWordOf is0 (q.1.1 h)) df) ∨
         (∃ h : V2, priorMeetsGL l1 (cwCoordR wp.1) l2 (cwCoordR (q.1.2 h)) df) ∨
         (∃ o' : O, priorMeetsGL l1 (cwCoordR wp.1) (q.2.1 o').1.val (cwCoordR (q.2.1 o').2) df) ∨
         (∀ x : Fin 16, inSibBlock df l1 x → (a2z = true ∧ x = l2) ∨ ∃ i : U, (q.2.2 i).val = x)) ∧
        ((∃ h : V2, hitMeetsGL (shOf_m is0) (rWordOf is0 wp.2) (rWordOf is0 (q.1.2 h)) df) ∨
         (∃ h : V1, priorMeetsGL l2 (cwCoordR wp.2) l1 (cwCoordR (q.1.1 h)) df) ∨
         (∃ o' : O, priorMeetsGL l2 (cwCoordR wp.2) (q.2.1 o').1.val (cwCoordR (q.2.1 o').2) df) ∨
         (∀ x : Fin 16, inSibBlock df l2 x → (a1z = true ∧ x = l1) ∨ ∃ i : U, (q.2.2 i).val = x)) ↔
        ((∃ h : V1, p1 (q.1.1 h) (Sum.inl d)) ∨ (∃ h : V2, p2 (q.1.2 h) (Sum.inl d)) ∨
         (∃ o' : O, pO (q.2.1 o') (Sum.inl d)) ∨ pU q.2.2 (Sum.inl d)) := by
      dsimp only
      set df : Fin 4 := ⟨d.val, by omega⟩
      have hgm := fun x => divDepth_lt_geom l1 l2 x ds df hds d.isLt
      have hgm0 := hgm l1
      let covAt (thr : Nat) : Prop :=
        (∃ h : V1, thr ≤ cwCoordR (q.1.1 h) df) ∨
        (∃ h : V2, thr ≤ cwCoordR (q.1.2 h) df) ∨
        (∃ o' : O, inSibBlock df l1 (q.2.1 o').1.val ∨ (inSameSubtree df l1 (q.2.1 o').1.val ∧ thr ≤ cwCoordR (q.2.1 o').2 df)) ∨
        (∀ x : Fin 16, inSibBlock df l1 x → ∃ i : U, (q.2.2 i).val = x)
      have hanti : ∀ {t1 t2 : Nat}, t1 ≤ t2 → covAt t2 → covAt t1 := by
        intro t1 t2 hle h2
        rcases h2 with ⟨h, hh⟩ | ⟨h, hh⟩ | ⟨o', ho'⟩ | hu
        · exact Or.inl ⟨h, le_trans hle hh⟩
        · exact Or.inr (Or.inl ⟨h, le_trans hle hh⟩)
        · rcases ho' with hs | ⟨hs, hcw⟩
          · exact Or.inr (Or.inr (Or.inl ⟨o', Or.inl hs⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨o', Or.inr ⟨hs, le_trans hle hcw⟩⟩))
        · exact Or.inr (Or.inr (Or.inr hu))
      have h1_eq : ((∃ h : V1, hitMeetsGL (shOf_m is0) (rWordOf is0 wp.1) (rWordOf is0 (q.1.1 h)) df) ∨
          (∃ h : V2, priorMeetsGL l1 (cwCoordR wp.1) l2 (cwCoordR (q.1.2 h)) df) ∨
          (∃ o' : O, priorMeetsGL l1 (cwCoordR wp.1) (q.2.1 o').1.val (cwCoordR (q.2.1 o').2) df) ∨
          (∀ x : Fin 16, inSibBlock df l1 x → (a2z = true ∧ x = l2) ∨ ∃ i : U, (q.2.2 i).val = x)) ↔
          covAt (cwCoordR wp.1 df) := by
        simp only [covAt, hitMeetsGL, priorMeetsGL, hgm0.2.2.1, hgm0.2.2.2.1, false_or, true_and]
        have hu1 : (∀ x : Fin 16, inSibBlock df l1 x → (a2z = true ∧ x = l2) ∨ ∃ i : U, (q.2.2 i).val = x) ↔
            (∀ x : Fin 16, inSibBlock df l1 x → ∃ i : U, (q.2.2 i).val = x) :=
          forall_congr' fun x => imp_congr_right fun hx => by
            have hne := (hgm x).2.2.2.2 hx; exact ⟨fun h => h.elim (fun h' => absurd h'.2 hne.2) id, Or.inr⟩
        rw [hu1]
      have h2_eq : ((∃ h : V2, hitMeetsGL (shOf_m is0) (rWordOf is0 wp.2) (rWordOf is0 (q.1.2 h)) df) ∨
          (∃ h : V1, priorMeetsGL l2 (cwCoordR wp.2) l1 (cwCoordR (q.1.1 h)) df) ∨
          (∃ o' : O, priorMeetsGL l2 (cwCoordR wp.2) (q.2.1 o').1.val (cwCoordR (q.2.1 o').2) df) ∨
          (∀ x : Fin 16, inSibBlock df l2 x → (a1z = true ∧ x = l1) ∨ ∃ i : U, (q.2.2 i).val = x)) ↔
          covAt (cwCoordR wp.2 df) := by
        have hns21 : ¬ inSibBlock df l2 l1 := fun h => hgm0.2.2.2.1 ((inSibBlock_symm df l1 l2).mpr h)
        have hst21 : inSameSubtree df l2 l1 := Eq.symm hgm0.2.2.1
        have hu2 : (∀ x : Fin 16, inSibBlock df l2 x → (a1z = true ∧ x = l1) ∨ ∃ i : U, (q.2.2 i).val = x) ↔
            (∀ x : Fin 16, inSibBlock df l1 x → ∃ i : U, (q.2.2 i).val = x) :=
          forall_congr' fun x => by
            rw [← (hgm x).1]
            exact imp_congr_right fun hx => by
              have hne := (hgm x).2.2.2.2 hx; exact ⟨fun h => h.elim (fun h' => absurd h'.2 hne.1) id, Or.inr⟩
        have ho2 : (∃ o' : O, priorMeetsGL l2 (cwCoordR wp.2) (q.2.1 o').1.val (cwCoordR (q.2.1 o').2) df) ↔
            (∃ o' : O, inSibBlock df l1 (q.2.1 o').1.val ∨ (inSameSubtree df l1 (q.2.1 o').1.val ∧ cwCoordR wp.2 df ≤ cwCoordR (q.2.1 o').2 df)) :=
          exists_congr fun o' => by simp only [priorMeetsGL, (hgm (q.2.1 o').1.val).1, (hgm (q.2.1 o').1.val).2.1]
        rw [ho2, hu2]
        simp only [covAt, hitMeetsGL, priorMeetsGL, hns21, hst21, false_or, true_and, cwCoordR]
        exact or_left_comm
      rw [h1_eq, h2_eq]
      dsimp only [p1, p2, pO, pU, e, covAt]
      have hmax_iff : covAt (cwCoordR wp.1 df) ∧ covAt (cwCoordR wp.2 df) ↔ covAt (max (cwCoordR wp.1 df) (cwCoordR wp.2 df)) := by
        constructor
        · rintro ⟨ha, hb⟩
          rcases le_total (cwCoordR wp.1 df) (cwCoordR wp.2 df) with hle | hle
          · rwa [max_eq_right hle]
          · rwa [max_eq_left hle]
        · intro hm
          exact ⟨hanti (le_max_left _ _) hm, hanti (le_max_right _ _) hm⟩
      exact hmax_iff
    constructor
    · rintro ⟨h1, h2⟩ i
      rcases i with d | (k | k)
      · exact (hlt_iff d).mp ⟨h1 ⟨d.val, by omega⟩, h2 ⟨d.val, by omega⟩⟩
      · exact h1 ⟨ds.val + k.val, by omega⟩
      · have h2k := h2 ⟨ds.val + k.val, by omega⟩
        rcases h2k with hh2 | hh1 | ho' | hu
        · exact Or.inr (Or.inl hh2)
        · exact Or.inl hh1
        · exact Or.inr (Or.inr (Or.inl ho'))
        · exact Or.inr (Or.inr (Or.inr hu))
    · intro hall
      refine ⟨fun d => ?_, fun d => ?_⟩
      · by_cases hlt : d.val < ds.val
        · have hd_eq : (⟨d.val, by omega⟩ : Fin 4) = d := Fin.ext rfl
          have := ((hlt_iff ⟨d.val, hlt⟩).mpr (hall (Sum.inl ⟨d.val, hlt⟩))).1
          rwa [hd_eq] at this
        · have hd_eq : (⟨ds.val + (d.val - ds.val), by omega⟩ : Fin 4) = d := Fin.ext (by dsimp only; omega)
          have h1k := hall (Sum.inr (Sum.inl ⟨d.val - ds.val, by omega⟩))
          dsimp only [p1, p2, pO, pU] at h1k
          simp_rw [hd_eq] at h1k
          exact h1k
      · by_cases hlt : d.val < ds.val
        · have hd_eq : (⟨d.val, by omega⟩ : Fin 4) = d := Fin.ext rfl
          have := ((hlt_iff ⟨d.val, hlt⟩).mpr (hall (Sum.inl ⟨d.val, hlt⟩))).2
          rwa [hd_eq] at this
        · have hd_eq : (⟨ds.val + (d.val - ds.val), by omega⟩ : Fin 4) = d := Fin.ext (by dsimp only; omega)
          have h2k := hall (Sum.inr (Sum.inr ⟨d.val - ds.val, by omega⟩))
          dsimp only [p1, p2, pO, pU] at h2k
          simp_rw [hd_eq] at h2k
          rcases h2k with hh1 | hh2 | ho' | hu
          · exact Or.inr (Or.inl hh1)
          · exact Or.inl hh2
          · exact Or.inr (Or.inr (Or.inl ho'))
          · exact Or.inr (Or.inr (Or.inr hu))
  -- Step 2: Apply `jointGames4_card` and reindex `S` by `(mu, m1h, m2h)`
  rw [hset_eq, jointGames4_card, sum_powerset_mkMaskSet ds]
  refine Finset.sum_congr rfl fun mu hmu => Finset.sum_congr rfl fun m1h hm1 => Finset.sum_congr rfl fun m2h hm2 => ?_
  have hmu' := Finset.mem_range.mp hmu
  have hm1' := Finset.mem_range.mp hm1
  have hm2' := Finset.mem_range.mp hm2
  set S := mkMaskSet ds mu m1h m2h
  rw [card_mkMaskSet ds hmu' hm1' hm2']
  dsimp only
  congr 1
  -- Helper: threshold bounds `≤ capD`
  have hthresh_le (mh : Nat) (w : RankOf is0) (d : Fin 4) :
      threshSide is0 ds mu mh e w d ≤ capD is0 d := by
    unfold threshSide capD
    have hlt1 := cwCoordR_lt is0 wp.1; have hlt2 := cwCoordR_lt is0 wp.2; have hltw := cwCoordR_lt is0 w
    have he_lt (d : Fin 4) : e d < capD is0 d := by
      fin_cases d
      · exact max_lt hlt1.1 hlt2.1
      · exact max_lt hlt1.2.1 hlt2.2.1
      · exact max_lt hlt1.2.2.1 hlt2.2.2.1
      · exact max_lt hlt1.2.2.2 hlt2.2.2.2
    have hw_lt (d : Fin 4) : cwCoordR w d < capD is0 d := by
      fin_cases d; exact hltw.1; exact hltw.2.1; exact hltw.2.2.1; exact hltw.2.2.2
    split_ifs
    · exact Nat.le_of_lt (he_lt d)
    · exact le_rfl
    · exact Nat.le_of_lt (hw_lt d)
    · exact le_rfl
  -- Factor 1: `allMiss p1 S`
  have hV1 : (allMiss p1 S).card = if (m2h &&& 1) != 0 then 0 else cVSide is0 ds mu m1h e wp.1 := by
    by_cases hb2 : ((m2h &&& 1) != 0) = true
    · rw [if_pos hb2, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro a ha
      have hm0 : Sum.inr (Sum.inr ⟨0, by omega⟩) ∈ S := by
        rw [mem_mkMaskSet_inr_inr, mem_finsetOfMask]; simpa using hb2
      have hmiss := (Finset.mem_filter.mp ha).2 _ hm0
      apply hmiss; dsimp only [p1]; left
      have : (⟨ds.val + 0, by omega⟩ : Fin 4) = ds := Fin.ext (by dsimp only; omega)
      rw [this]; exact (inSibBlock_symm ds l1 l2).mp hds
    · rw [if_neg hb2]
      unfold cVSide
      rw [← card_filter_box_eq_pfOf is0 (hthresh_le m1h wp.1 f40) (hthresh_le m1h wp.1 f41)
            (hthresh_le m1h wp.1 f42) (hthresh_le m1h wp.1 f43)]
      congr 1; ext a
      simp only [allMiss, Finset.mem_filter, Finset.mem_univ, true_and]
      have ha_lt := cwCoordR_lt is0 a
      have hbox_iff : (cwCoordR a f40 < threshSide is0 ds mu m1h e wp.1 f40 ∧
          cwCoordR a f41 < threshSide is0 ds mu m1h e wp.1 f41 ∧
          cwCoordR a f42 < threshSide is0 ds mu m1h e wp.1 f42 ∧
          cwCoordR a f43 < threshSide is0 ds mu m1h e wp.1 f43) ↔
          ∀ d : Fin 4, cwCoordR a d < threshSide is0 ds mu m1h e wp.1 d := by
        constructor
        · rintro ⟨h0, h1, h2, h3⟩ d; fin_cases d <;> assumption
        · intro hall; exact ⟨hall f40, hall f41, hall f42, hall f43⟩
      rw [hbox_iff]
      constructor
      · intro hall d
        unfold threshSide
        by_cases hlt : d.val < ds.val
        · rw [if_pos hlt]
          by_cases hbit : ((mu &&& (1 <<< d.val)) != 0) = true
          · rw [if_pos hbit]
            have hm : Sum.inl ⟨d.val, hlt⟩ ∈ S := by rw [mem_mkMaskSet_inl, mem_finsetOfMask]; exact hbit
            have hnp := hall _ hm; dsimp only [p1] at hnp
            have : (⟨d.val, by omega⟩ : Fin 4) = d := Fin.ext rfl
            rw [this] at hnp; omega
          · rw [if_neg hbit]; fin_cases d; exact ha_lt.1; exact ha_lt.2.1; exact ha_lt.2.2.1; exact ha_lt.2.2.2
        · rw [if_neg hlt]
          by_cases hbit : ((m1h &&& (1 <<< (d.val - ds.val))) != 0) = true
          · rw [if_pos hbit]
            have hm : Sum.inr (Sum.inl ⟨d.val - ds.val, by omega⟩) ∈ S := by
              rw [mem_mkMaskSet_inr_inl, mem_finsetOfMask]; exact hbit
            have hnp := hall _ hm; dsimp only [p1, hitMeetsGL] at hnp
            have : (⟨ds.val + (d.val - ds.val), by omega⟩ : Fin 4) = d := Fin.ext (by dsimp only; omega)
            change ¬ cwCoordR wp.1 ⟨ds.val + (d.val - ds.val), by omega⟩ ≤ cwCoordR a ⟨ds.val + (d.val - ds.val), by omega⟩ at hnp
            rw [this] at hnp; omega
          · rw [if_neg hbit]; fin_cases d; exact ha_lt.1; exact ha_lt.2.1; exact ha_lt.2.2.1; exact ha_lt.2.2.2
      · intro hall i hi
        rcases i with d | (k | k)
        · rw [mem_mkMaskSet_inl, mem_finsetOfMask] at hi
          have h := hall ⟨d.val, by omega⟩
          unfold threshSide at h; rw [if_pos d.isLt, if_pos hi] at h
          dsimp only [p1]; omega
        · rw [mem_mkMaskSet_inr_inl, mem_finsetOfMask] at hi
          have h := hall ⟨ds.val + k.val, by omega⟩
          unfold threshSide at h
          rw [if_neg (by dsimp only; omega), show ds.val + k.val - ds.val = k.val by omega, if_pos hi] at h
          dsimp only [p1, hitMeetsGL]
          change ¬ cwCoordR wp.1 ⟨ds.val + k.val, by omega⟩ ≤ cwCoordR a ⟨ds.val + k.val, by omega⟩
          omega
        · rw [mem_mkMaskSet_inr_inr, mem_finsetOfMask] at hi
          have hk0 : k.val ≠ 0 := by intro hk; rw [hk] at hi; simp at hi; exact hb2 (by simp [Nat.and_one_is_mod, hi])
          have hgt := divDepth_gt_geom l2 l1 ds ⟨ds.val + k.val, by omega⟩
            ((inSibBlock_symm ds l1 l2).mp hds) (by dsimp only; omega)
          dsimp only [p1, priorMeetsGL]; intro hp; rcases hp with h1 | ⟨h1, _⟩
          · exact hgt.1 h1
          · exact hgt.2 h1
  -- Factor 2: `allMiss p2 S` (symmetric!)
  have hV2 : (allMiss p2 S).card = if (m1h &&& 1) != 0 then 0 else cVSide is0 ds mu m2h e wp.2 := by
    by_cases hb1 : ((m1h &&& 1) != 0) = true
    · rw [if_pos hb1, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro a ha
      have hm0 : Sum.inr (Sum.inl ⟨0, by omega⟩) ∈ S := by
        rw [mem_mkMaskSet_inr_inl, mem_finsetOfMask]; simpa using hb1
      have hmiss := (Finset.mem_filter.mp ha).2 _ hm0
      apply hmiss; dsimp only [p2]; left
      have : (⟨ds.val + 0, by omega⟩ : Fin 4) = ds := Fin.ext (by dsimp only; omega)
      rw [this]; exact hds
    · rw [if_neg hb1]
      unfold cVSide
      rw [← card_filter_box_eq_pfOf is0 (hthresh_le m2h wp.2 f40) (hthresh_le m2h wp.2 f41)
            (hthresh_le m2h wp.2 f42) (hthresh_le m2h wp.2 f43)]
      congr 1; ext a
      simp only [allMiss, Finset.mem_filter, Finset.mem_univ, true_and]
      have ha_lt := cwCoordR_lt is0 a
      have hbox_iff : (cwCoordR a f40 < threshSide is0 ds mu m2h e wp.2 f40 ∧
          cwCoordR a f41 < threshSide is0 ds mu m2h e wp.2 f41 ∧
          cwCoordR a f42 < threshSide is0 ds mu m2h e wp.2 f42 ∧
          cwCoordR a f43 < threshSide is0 ds mu m2h e wp.2 f43) ↔
          ∀ d : Fin 4, cwCoordR a d < threshSide is0 ds mu m2h e wp.2 d := by
        constructor
        · rintro ⟨h0, h1, h2, h3⟩ d; fin_cases d <;> assumption
        · intro hall; exact ⟨hall f40, hall f41, hall f42, hall f43⟩
      rw [hbox_iff]
      constructor
      · intro hall d
        unfold threshSide
        by_cases hlt : d.val < ds.val
        · rw [if_pos hlt]
          by_cases hbit : ((mu &&& (1 <<< d.val)) != 0) = true
          · rw [if_pos hbit]
            have hm : Sum.inl ⟨d.val, hlt⟩ ∈ S := by rw [mem_mkMaskSet_inl, mem_finsetOfMask]; exact hbit
            have hnp := hall _ hm; dsimp only [p2] at hnp
            have : (⟨d.val, by omega⟩ : Fin 4) = d := Fin.ext rfl
            rw [this] at hnp; omega
          · rw [if_neg hbit]; fin_cases d; exact ha_lt.1; exact ha_lt.2.1; exact ha_lt.2.2.1; exact ha_lt.2.2.2
        · rw [if_neg hlt]
          by_cases hbit : ((m2h &&& (1 <<< (d.val - ds.val))) != 0) = true
          · rw [if_pos hbit]
            have hm : Sum.inr (Sum.inr ⟨d.val - ds.val, by omega⟩) ∈ S := by
              rw [mem_mkMaskSet_inr_inr, mem_finsetOfMask]; exact hbit
            have hnp := hall _ hm; dsimp only [p2, hitMeetsGL] at hnp
            have : (⟨ds.val + (d.val - ds.val), by omega⟩ : Fin 4) = d := Fin.ext (by dsimp only; omega)
            change ¬ cwCoordR wp.2 ⟨ds.val + (d.val - ds.val), by omega⟩ ≤ cwCoordR a ⟨ds.val + (d.val - ds.val), by omega⟩ at hnp
            rw [this] at hnp; omega
          · rw [if_neg hbit]; fin_cases d; exact ha_lt.1; exact ha_lt.2.1; exact ha_lt.2.2.1; exact ha_lt.2.2.2
      · intro hall i hi
        rcases i with d | (k | k)
        · rw [mem_mkMaskSet_inl, mem_finsetOfMask] at hi
          have h := hall ⟨d.val, by omega⟩
          unfold threshSide at h; rw [if_pos d.isLt, if_pos hi] at h
          dsimp only [p2]; omega
        · rw [mem_mkMaskSet_inr_inl, mem_finsetOfMask] at hi
          have hk0 : k.val ≠ 0 := by intro hk; rw [hk] at hi; simp at hi; exact hb1 (by simp [Nat.and_one_is_mod, hi])
          have hgt := divDepth_gt_geom l1 l2 ds ⟨ds.val + k.val, by omega⟩ hds (by dsimp only; omega)
          dsimp only [p2, priorMeetsGL]; intro hp; rcases hp with h1 | ⟨h1, _⟩
          · exact hgt.1 h1
          · exact hgt.2 h1
        · rw [mem_mkMaskSet_inr_inr, mem_finsetOfMask] at hi
          have h := hall ⟨ds.val + k.val, by omega⟩
          unfold threshSide at h
          rw [if_neg (by dsimp only; omega), show ds.val + k.val - ds.val = k.val by omega, if_pos hi] at h
          dsimp only [p2, hitMeetsGL]
          change ¬ cwCoordR wp.2 ⟨ds.val + k.val, by omega⟩ ≤ cwCoordR a ⟨ds.val + k.val, by omega⟩
          omega
  -- Factor 3: `allMiss pO S`
  have hO : (allMiss pO S).card =
      c0Shared is0 ds mu e +
      (if (m2h &&& 1) != 0 then 0 else dOSide is0 ds mu m1h e wp.1) +
      (if (m1h &&& 1) != 0 then 0 else dOSide is0 ds mu m2h e wp.2) := by
    let gO (x : Other) : Nat := (Finset.univ.filter fun w : RankOf is0 => ∀ i ∈ S, ¬ pO (x, w) i).card
    have hsplit_x : (allMiss pO S).card = ∑ x : Other, gO x := by
      unfold allMiss
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => by dsimp only [gO]; rw [Finset.card_filter]
    -- Helper: fiber size of `inSibBlock d l` inside `Other` when `d ≠ ds`
    have hfib_other (l : Fin 16) (d : Fin 4) (hl : l = l1 ∨ l = l2) (hne : d ≠ ds) :
        (Finset.univ.filter fun x : Other => inSibBlock d l x.val).card = 2 ^ (3 - d.val) := by
      rw [← sibBlock_card l d]
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      · intro x1 _ x2 _ h; exact Subtype.ext h
      · intro x hx
        have hsib : inSibBlock d l x := (Finset.mem_filter.mp hx).2
        have hne2 : x ≠ l1 ∧ x ≠ l2 := by
          rcases hl with rfl | rfl
          · exact sibBlock_ne_disj_l2 l1 l2 x ds d hds hne hsib
          · have h := sibBlock_ne_disj_l2 l2 l1 x ds d ((inSibBlock_symm ds l1 l2).mp hds) hne hsib
            exact ⟨h.2, h.1⟩
        exact ⟨⟨x, hne2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsib⟩, rfl⟩
    -- Class A: `d < ds`, `inSibBlock d l1 x.val`
    have hgA (d : Fin 4) (hd : d.val < ds.val) (x : Other) (hx : inSibBlock d l1 x.val) :
        gO x = if (mu &&& (1 <<< d.val)) = 0 then
          let t (j : Fin 4) := if (mu &&& (1 <<< j.val)) != 0 then e j else capD is0 j
          getGrid4 (pfOf is0)
            (if 0 < d.val then t f40 else D0Of is0)
            (if 1 < d.val then t f41 else D1Of is0)
            (if 2 < d.val then t f42 else D2Of is0)
            (if 3 < d.val then t f43 else D3Of is0)
        else 0 := by
      dsimp only [gO]
      have hx2 : inSibBlock d l2 x.val := ((divDepth_lt_geom l1 l2 x.val ds d hds hd).1).mp hx
      by_cases hbit : (mu &&& (1 <<< d.val)) = 0
      · rw [if_pos hbit]
        let t (j : Fin 4) := if (mu &&& (1 <<< j.val)) != 0 then e j else capD is0 j
        have hbd (j : Fin 4) : (if j.val < d.val then t j else capD is0 j) ≤ capD is0 j := by
          split_ifs
          · dsimp only [t]; split_ifs
            · have h1 := cwCoordR_lt is0 wp.1; have h2 := cwCoordR_lt is0 wp.2
              fin_cases j
              · exact Nat.le_of_lt (max_lt h1.1 h2.1)
              · exact Nat.le_of_lt (max_lt h1.2.1 h2.2.1)
              · exact Nat.le_of_lt (max_lt h1.2.2.1 h2.2.2.1)
              · exact Nat.le_of_lt (max_lt h1.2.2.2 h2.2.2.2)
            · exact le_rfl
          · exact le_rfl
        change _ = getGrid4 (pfOf is0) (if f40.val < d.val then t f40 else capD is0 f40)
          (if f41.val < d.val then t f41 else capD is0 f41)
          (if f42.val < d.val then t f42 else capD is0 f42)
          (if f43.val < d.val then t f43 else capD is0 f43)
        rw [← card_filter_box_eq_pfOf is0 (hbd f40) (hbd f41) (hbd f42) (hbd f43)]
        congr 1; ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hw_lt := cwCoordR_lt is0 w
        have hbox : (cwCoordR w f40 < (if f40.val < d.val then t f40 else capD is0 f40) ∧
            cwCoordR w f41 < (if f41.val < d.val then t f41 else capD is0 f41) ∧
            cwCoordR w f42 < (if f42.val < d.val then t f42 else capD is0 f42) ∧
            cwCoordR w f43 < (if f43.val < d.val then t f43 else capD is0 f43)) ↔
            ∀ j : Fin 4, cwCoordR w j < (if j.val < d.val then t j else capD is0 j) := by
          constructor
          · rintro ⟨h0, h1, h2, h3⟩ j; fin_cases j <;> assumption
          · intro hall; exact ⟨hall f40, hall f41, hall f42, hall f43⟩
        rw [hbox]
        constructor
        · intro hall j
          by_cases hjd : j.val < d.val
          · rw [if_pos hjd]; dsimp only [t]
            by_cases hjb : ((mu &&& (1 <<< j.val)) != 0) = true
            · rw [if_pos hjb]
              have hm : Sum.inl ⟨j.val, by omega⟩ ∈ S := by rw [mem_mkMaskSet_inl, mem_finsetOfMask]; exact hjb
              have hnp := hall _ hm; dsimp only [pO] at hnp
              have hst := divDepth_before_gl l1 x.val d j hx hjd
              have hj_eq : (⟨j.val, by omega⟩ : Fin 4) = j := Fin.ext rfl
              rw [hj_eq] at hnp; by_contra hge; exact hnp (Or.inr ⟨hst, by omega⟩)
            · rw [if_neg hjb]; fin_cases j; exact hw_lt.1; exact hw_lt.2.1; exact hw_lt.2.2.1; exact hw_lt.2.2.2
          · rw [if_neg hjd]; fin_cases j; exact hw_lt.1; exact hw_lt.2.1; exact hw_lt.2.2.1; exact hw_lt.2.2.2
        · intro hall i hi
          rcases i with j | (k | k)
          · rw [mem_mkMaskSet_inl, mem_finsetOfMask] at hi
            by_cases hjd : j.val < d.val
            · have h := hall ⟨j.val, by omega⟩
              rw [if_pos hjd] at h; dsimp only [t] at h; rw [if_pos hi] at h
              dsimp only [pO]; rintro (hsib | ⟨_, hle⟩)
              · have := inSibBlock_disjoint ⟨j.val, by omega⟩ d l1 x.val hsib hx
                have := congrArg Fin.val this; dsimp only at this; omega
              · omega
            · by_cases hje : j.val = d.val
              · rw [hje, hbit] at hi; simp at hi
              · have haft := divDepth_after_gl l1 x.val d ⟨j.val, by omega⟩ hx (by dsimp only; omega)
                dsimp only [pO]; rintro (hsib | ⟨hst, _⟩); exact haft.1 hsib; exact haft.2 hst
          · have haft := divDepth_after_gl l1 x.val d ⟨ds.val + k.val, by omega⟩ hx (by dsimp only; omega)
            dsimp only [pO, priorMeetsGL]; rintro (hsib | ⟨hst, _⟩); exact haft.1 hsib; exact haft.2 hst
          · have haft := divDepth_after_gl l2 x.val d ⟨ds.val + k.val, by omega⟩ hx2 (by dsimp only; omega)
            dsimp only [pO, priorMeetsGL]; rintro (hsib | ⟨hst, _⟩); exact haft.1 hsib; exact haft.2 hst
      · rw [if_neg hbit, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have hm : Sum.inl ⟨d.val, hd⟩ ∈ S := by rw [mem_mkMaskSet_inl, mem_finsetOfMask]; simp [bne_iff_ne, hbit]
        have hnp := (Finset.mem_filter.mp hw).2 _ hm; apply hnp; dsimp only [pO]; left; exact hx
    -- Class B: `ds < d`, `inSibBlock d l1 x.val`
    have hgB (d : Fin 4) (hd : ds.val < d.val) (x : Other) (hx : inSibBlock d l1 x.val) :
        gO x = if (m2h &&& 1) != 0 then 0 else
          if (m1h &&& (1 <<< (d.val - ds.val))) = 0 then
            let t := threshSide is0 ds mu m1h e wp.1
            getGrid4 (pfOf is0)
              (if 0 < d.val then t f40 else D0Of is0)
              (if 1 < d.val then t f41 else D1Of is0)
              (if 2 < d.val then t f42 else D2Of is0)
              (if 3 < d.val then t f43 else D3Of is0)
          else 0 := by
      dsimp only [gO]
      have hx2 : inSibBlock ds l2 x.val := inSibBlock_ds_of_gt l1 l2 x.val ds d hds hd hx
      by_cases hb2 : ((m2h &&& 1) != 0) = true
      · rw [if_pos hb2, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have hm0 : Sum.inr (Sum.inr ⟨0, by omega⟩) ∈ S := by rw [mem_mkMaskSet_inr_inr, mem_finsetOfMask]; simpa using hb2
        have hnp := (Finset.mem_filter.mp hw).2 _ hm0; apply hnp; dsimp only [pO, priorMeetsGL]; left
        have : (⟨ds.val + 0, by omega⟩ : Fin 4) = ds := Fin.ext (by dsimp only; omega)
        rw [this]; exact hx2
      · rw [if_neg hb2]
        by_cases hbit : (m1h &&& (1 <<< (d.val - ds.val))) = 0
        · rw [if_pos hbit]
          let t := threshSide is0 ds mu m1h e wp.1
          have hbd (j : Fin 4) : (if j.val < d.val then t j else capD is0 j) ≤ capD is0 j := by
            split_ifs; exact hthresh_le m1h wp.1 j; exact le_rfl
          change _ = getGrid4 (pfOf is0) (if f40.val < d.val then t f40 else capD is0 f40)
            (if f41.val < d.val then t f41 else capD is0 f41)
            (if f42.val < d.val then t f42 else capD is0 f42)
            (if f43.val < d.val then t f43 else capD is0 f43)
          rw [← card_filter_box_eq_pfOf is0 (hbd f40) (hbd f41) (hbd f42) (hbd f43)]
          congr 1; ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hw_lt := cwCoordR_lt is0 w
          have hbox : (cwCoordR w f40 < (if f40.val < d.val then t f40 else capD is0 f40) ∧
              cwCoordR w f41 < (if f41.val < d.val then t f41 else capD is0 f41) ∧
              cwCoordR w f42 < (if f42.val < d.val then t f42 else capD is0 f42) ∧
              cwCoordR w f43 < (if f43.val < d.val then t f43 else capD is0 f43)) ↔
              ∀ j : Fin 4, cwCoordR w j < (if j.val < d.val then t j else capD is0 j) := by
            constructor
            · rintro ⟨h0, h1, h2, h3⟩ j; fin_cases j <;> assumption
            · intro hall; exact ⟨hall f40, hall f41, hall f42, hall f43⟩
          rw [hbox]
          constructor
          · intro hall j
            by_cases hjd : j.val < d.val
            · rw [if_pos hjd]; dsimp only [t]; unfold threshSide
              by_cases hjds : j.val < ds.val
              · rw [if_pos hjds]
                by_cases hjb : ((mu &&& (1 <<< j.val)) != 0) = true
                · rw [if_pos hjb]
                  have hm : Sum.inl ⟨j.val, hjds⟩ ∈ S := by rw [mem_mkMaskSet_inl, mem_finsetOfMask]; exact hjb
                  have hnp := hall _ hm; dsimp only [pO] at hnp
                  have hst := divDepth_before_gl l1 x.val d j hx hjd
                  have hj_eq : (⟨j.val, by omega⟩ : Fin 4) = j := Fin.ext rfl
                  rw [hj_eq] at hnp; by_contra hge; exact hnp (Or.inr ⟨hst, by omega⟩)
                · rw [if_neg hjb]; fin_cases j; exact hw_lt.1; exact hw_lt.2.1; exact hw_lt.2.2.1; exact hw_lt.2.2.2
              · rw [if_neg hjds]
                by_cases hjb : ((m1h &&& (1 <<< (j.val - ds.val))) != 0) = true
                · rw [if_pos hjb]
                  have hm : Sum.inr (Sum.inl ⟨j.val - ds.val, by omega⟩) ∈ S := by
                    rw [mem_mkMaskSet_inr_inl, mem_finsetOfMask]; exact hjb
                  have hnp := hall _ hm; dsimp only [pO, priorMeetsGL] at hnp
                  have hst := divDepth_before_gl l1 x.val d j hx hjd
                  have hj_eq : (⟨ds.val + (j.val - ds.val), by omega⟩ : Fin 4) = j := Fin.ext (by dsimp only; omega)
                  rw [hj_eq] at hnp; by_contra hge; exact hnp (Or.inr ⟨hst, by omega⟩)
                · rw [if_neg hjb]; fin_cases j; exact hw_lt.1; exact hw_lt.2.1; exact hw_lt.2.2.1; exact hw_lt.2.2.2
            · rw [if_neg hjd]; fin_cases j; exact hw_lt.1; exact hw_lt.2.1; exact hw_lt.2.2.1; exact hw_lt.2.2.2
          · intro hall i hi
            rcases i with j | (k | k)
            · rw [mem_mkMaskSet_inl, mem_finsetOfMask] at hi
              have hjd : j.val < d.val := by omega
              have h := hall ⟨j.val, by omega⟩
              rw [if_pos hjd] at h; dsimp only [t] at h; unfold threshSide at h
              rw [if_pos j.isLt, if_pos hi] at h
              dsimp only [pO]; rintro (hsib | ⟨_, hle⟩)
              · have := inSibBlock_disjoint ⟨j.val, by omega⟩ d l1 x.val hsib hx
                have := congrArg Fin.val this; dsimp only at this; omega
              · omega
            · rw [mem_mkMaskSet_inr_inl, mem_finsetOfMask] at hi
              by_cases hkd : ds.val + k.val < d.val
              · have h := hall ⟨ds.val + k.val, by omega⟩
                rw [if_pos hkd] at h; dsimp only [t] at h; unfold threshSide at h
                rw [if_neg (by dsimp only; omega), show ds.val + k.val - ds.val = k.val by omega, if_pos hi] at h
                dsimp only [pO, priorMeetsGL]; rintro (hsib | ⟨_, hle⟩)
                · have := inSibBlock_disjoint ⟨ds.val + k.val, by omega⟩ d l1 x.val hsib hx
                  have := congrArg Fin.val this; dsimp only at this; omega
                · omega
              · by_cases hke : ds.val + k.val = d.val
                · have : k.val = d.val - ds.val := by omega
                  rw [this, hbit] at hi; simp at hi
                · have haft := divDepth_after_gl l1 x.val d ⟨ds.val + k.val, by omega⟩ hx (by dsimp only; omega)
                  dsimp only [pO, priorMeetsGL]; rintro (hsib | ⟨hst, _⟩); exact haft.1 hsib; exact haft.2 hst
            · rw [mem_mkMaskSet_inr_inr, mem_finsetOfMask] at hi
              have hk0 : k.val ≠ 0 := by intro hk; rw [hk] at hi; simp at hi; exact hb2 (by simp [Nat.and_one_is_mod, hi])
              have haft := divDepth_after_gl l2 x.val ds ⟨ds.val + k.val, by omega⟩ hx2 (by dsimp only; omega)
              dsimp only [pO, priorMeetsGL]; rintro (hsib | ⟨hst, _⟩); exact haft.1 hsib; exact haft.2 hst
        · rw [if_neg hbit, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw
          have hm : Sum.inr (Sum.inl ⟨d.val - ds.val, by omega⟩) ∈ S := by
            rw [mem_mkMaskSet_inr_inl, mem_finsetOfMask]; simp [bne_iff_ne, hbit]
          have hnp := (Finset.mem_filter.mp hw).2 _ hm; apply hnp; dsimp only [pO, priorMeetsGL]; left
          have : (⟨ds.val + (d.val - ds.val), by omega⟩ : Fin 4) = d := Fin.ext (by dsimp only; omega)
          rw [this]; exact hx
    -- Class C: `ds < d`, `inSibBlock d l2 x.val` (symmetric to Class B!)
    have hgC (d : Fin 4) (hd : ds.val < d.val) (x : Other) (hx : inSibBlock d l2 x.val) :
        gO x = if (m1h &&& 1) != 0 then 0 else
          if (m2h &&& (1 <<< (d.val - ds.val))) = 0 then
            let t := threshSide is0 ds mu m2h e wp.2
            getGrid4 (pfOf is0)
              (if 0 < d.val then t f40 else D0Of is0)
              (if 1 < d.val then t f41 else D1Of is0)
              (if 2 < d.val then t f42 else D2Of is0)
              (if 3 < d.val then t f43 else D3Of is0)
          else 0 := by
      dsimp only [gO]
      have hx1 : inSibBlock ds l1 x.val := inSibBlock_ds_of_gt l2 l1 x.val ds d ((inSibBlock_symm ds l1 l2).mp hds) hd hx
      by_cases hb1 : ((m1h &&& 1) != 0) = true
      · rw [if_pos hb1, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have hm0 : Sum.inr (Sum.inl ⟨0, by omega⟩) ∈ S := by rw [mem_mkMaskSet_inr_inl, mem_finsetOfMask]; simpa using hb1
        have hnp := (Finset.mem_filter.mp hw).2 _ hm0; apply hnp; dsimp only [pO, priorMeetsGL]; left
        have : (⟨ds.val + 0, by omega⟩ : Fin 4) = ds := Fin.ext (by dsimp only; omega)
        rw [this]; exact hx1
      · rw [if_neg hb1]
        by_cases hbit : (m2h &&& (1 <<< (d.val - ds.val))) = 0
        · rw [if_pos hbit]
          let t := threshSide is0 ds mu m2h e wp.2
          have hbd (j : Fin 4) : (if j.val < d.val then t j else capD is0 j) ≤ capD is0 j := by
            split_ifs; exact hthresh_le m2h wp.2 j; exact le_rfl
          change _ = getGrid4 (pfOf is0) (if f40.val < d.val then t f40 else capD is0 f40)
            (if f41.val < d.val then t f41 else capD is0 f41)
            (if f42.val < d.val then t f42 else capD is0 f42)
            (if f43.val < d.val then t f43 else capD is0 f43)
          rw [← card_filter_box_eq_pfOf is0 (hbd f40) (hbd f41) (hbd f42) (hbd f43)]
          congr 1; ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hw_lt := cwCoordR_lt is0 w
          have hbox : (cwCoordR w f40 < (if f40.val < d.val then t f40 else capD is0 f40) ∧
              cwCoordR w f41 < (if f41.val < d.val then t f41 else capD is0 f41) ∧
              cwCoordR w f42 < (if f42.val < d.val then t f42 else capD is0 f42) ∧
              cwCoordR w f43 < (if f43.val < d.val then t f43 else capD is0 f43)) ↔
              ∀ j : Fin 4, cwCoordR w j < (if j.val < d.val then t j else capD is0 j) := by
            constructor
            · rintro ⟨h0, h1, h2, h3⟩ j; fin_cases j <;> assumption
            · intro hall; exact ⟨hall f40, hall f41, hall f42, hall f43⟩
          rw [hbox]
          constructor
          · intro hall j
            by_cases hjd : j.val < d.val
            · rw [if_pos hjd]; dsimp only [t]; unfold threshSide
              by_cases hjds : j.val < ds.val
              · rw [if_pos hjds]
                by_cases hjb : ((mu &&& (1 <<< j.val)) != 0) = true
                · rw [if_pos hjb]
                  have hm : Sum.inl ⟨j.val, hjds⟩ ∈ S := by rw [mem_mkMaskSet_inl, mem_finsetOfMask]; exact hjb
                  have hnp := hall _ hm; dsimp only [pO] at hnp
                  have hst2 := divDepth_before_gl l2 x.val d j hx hjd
                  have hst1 := ((divDepth_lt_geom l1 l2 x.val ds j hds hjds).2.1).mpr hst2
                  have hj_eq : (⟨j.val, by omega⟩ : Fin 4) = j := Fin.ext rfl
                  rw [hj_eq] at hnp; by_contra hge; exact hnp (Or.inr ⟨hst1, by omega⟩)
                · rw [if_neg hjb]; fin_cases j; exact hw_lt.1; exact hw_lt.2.1; exact hw_lt.2.2.1; exact hw_lt.2.2.2
              · rw [if_neg hjds]
                by_cases hjb : ((m2h &&& (1 <<< (j.val - ds.val))) != 0) = true
                · rw [if_pos hjb]
                  have hm : Sum.inr (Sum.inr ⟨j.val - ds.val, by omega⟩) ∈ S := by
                    rw [mem_mkMaskSet_inr_inr, mem_finsetOfMask]; exact hjb
                  have hnp := hall _ hm; dsimp only [pO, priorMeetsGL] at hnp
                  have hst := divDepth_before_gl l2 x.val d j hx hjd
                  have hj_eq : (⟨ds.val + (j.val - ds.val), by omega⟩ : Fin 4) = j := Fin.ext (by dsimp only; omega)
                  rw [hj_eq] at hnp; by_contra hge; exact hnp (Or.inr ⟨hst, by omega⟩)
                · rw [if_neg hjb]; fin_cases j; exact hw_lt.1; exact hw_lt.2.1; exact hw_lt.2.2.1; exact hw_lt.2.2.2
            · rw [if_neg hjd]; fin_cases j; exact hw_lt.1; exact hw_lt.2.1; exact hw_lt.2.2.1; exact hw_lt.2.2.2
          · intro hall i hi
            rcases i with j | (k | k)
            · rw [mem_mkMaskSet_inl, mem_finsetOfMask] at hi
              have hjd : j.val < d.val := by omega
              have h := hall ⟨j.val, by omega⟩
              rw [if_pos hjd] at h; dsimp only [t] at h; unfold threshSide at h
              rw [if_pos j.isLt, if_pos hi] at h
              dsimp only [pO]; rintro (hsib | ⟨_, hle⟩)
              · have hsib2 := ((divDepth_lt_geom l1 l2 x.val ds ⟨j.val, by omega⟩ hds j.isLt).1).mp hsib
                have := inSibBlock_disjoint ⟨j.val, by omega⟩ d l2 x.val hsib2 hx
                have := congrArg Fin.val this; dsimp only at this; omega
              · omega
            · rw [mem_mkMaskSet_inr_inl, mem_finsetOfMask] at hi
              have hk0 : k.val ≠ 0 := by intro hk; rw [hk] at hi; simp at hi; exact hb1 (by simp [Nat.and_one_is_mod, hi])
              have haft := divDepth_after_gl l1 x.val ds ⟨ds.val + k.val, by omega⟩ hx1 (by dsimp only; omega)
              dsimp only [pO, priorMeetsGL]; rintro (hsib | ⟨hst, _⟩); exact haft.1 hsib; exact haft.2 hst
            · rw [mem_mkMaskSet_inr_inr, mem_finsetOfMask] at hi
              by_cases hkd : ds.val + k.val < d.val
              · have h := hall ⟨ds.val + k.val, by omega⟩
                rw [if_pos hkd] at h; dsimp only [t] at h; unfold threshSide at h
                rw [if_neg (by dsimp only; omega), show ds.val + k.val - ds.val = k.val by omega, if_pos hi] at h
                dsimp only [pO, priorMeetsGL]; rintro (hsib | ⟨_, hle⟩)
                · have := inSibBlock_disjoint ⟨ds.val + k.val, by omega⟩ d l2 x.val hsib hx
                  have := congrArg Fin.val this; dsimp only at this; omega
                · omega
              · by_cases hke : ds.val + k.val = d.val
                · have : k.val = d.val - ds.val := by omega
                  rw [this, hbit] at hi; simp at hi
                · have haft := divDepth_after_gl l2 x.val d ⟨ds.val + k.val, by omega⟩ hx (by dsimp only; omega)
                  dsimp only [pO, priorMeetsGL]; rintro (hsib | ⟨hst, _⟩); exact haft.1 hsib; exact haft.2 hst
        · rw [if_neg hbit, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw
          have hm : Sum.inr (Sum.inr ⟨d.val - ds.val, by omega⟩) ∈ S := by
            rw [mem_mkMaskSet_inr_inr, mem_finsetOfMask]; simp [bne_iff_ne, hbit]
          have hnp := (Finset.mem_filter.mp hw).2 _ hm; apply hnp; dsimp only [pO, priorMeetsGL]; left
          have : (⟨ds.val + (d.val - ds.val), by omega⟩ : Fin 4) = d := Fin.ext (by dsimp only; omega)
          rw [this]; exact hx
    -- Partition `∑ x : Other, gO x` into the 3 disjoint classes!
    have hpart (x : Other) :
        gO x =
          (∑ d : Fin 4, if d.val < ds.val ∧ inSibBlock d l1 x.val then gO x else 0) +
          (∑ d : Fin 4, if ds.val < d.val ∧ inSibBlock d l1 x.val then gO x else 0) +
          (∑ d : Fin 4, if ds.val < d.val ∧ inSibBlock d l2 x.val then gO x else 0) := by
      rcases divDepth_other_cases l1 l2 x.val ds hds x.property.1 x.property.2 with
          ⟨d, hd, hx1, hx2⟩ | ⟨d, hd, hx1, hx2⟩ | ⟨d, hd, hx1, hx2⟩
      · have s1 : (∑ j : Fin 4, if j.val < ds.val ∧ inSibBlock j l1 x.val then gO x else 0) = gO x := by
          rw [Finset.sum_eq_single d]
          · exact if_pos ⟨hd, hx1⟩
          · intro j _ hne; exact if_neg fun h => hne (inSibBlock_disjoint j d l1 x.val h.2 hx1)
          · intro hnm; exact absurd (Finset.mem_univ d) hnm
        have s2 : (∑ j : Fin 4, if ds.val < j.val ∧ inSibBlock j l1 x.val then gO x else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => if_neg fun h => by
            have := inSibBlock_disjoint j d l1 x.val h.2 hx1; rw [this] at h; omega
        have s3 : (∑ j : Fin 4, if ds.val < j.val ∧ inSibBlock j l2 x.val then gO x else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => if_neg fun h => by
            have := inSibBlock_disjoint j d l2 x.val h.2 hx2; rw [this] at h; omega
        rw [s1, s2, s3]; omega
      · have s1 : (∑ j : Fin 4, if j.val < ds.val ∧ inSibBlock j l1 x.val then gO x else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => if_neg fun h => by
            have := inSibBlock_disjoint j d l1 x.val h.2 hx1; rw [this] at h; omega
        have s2 : (∑ j : Fin 4, if ds.val < j.val ∧ inSibBlock j l1 x.val then gO x else 0) = gO x := by
          rw [Finset.sum_eq_single d]
          · exact if_pos ⟨hd, hx1⟩
          · intro j _ hne; exact if_neg fun h => hne (inSibBlock_disjoint j d l1 x.val h.2 hx1)
          · intro hnm; exact absurd (Finset.mem_univ d) hnm
        have s3 : (∑ j : Fin 4, if ds.val < j.val ∧ inSibBlock j l2 x.val then gO x else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => if_neg fun h => by
            have := inSibBlock_disjoint j ds l2 x.val h.2 hx2; rw [this] at h; omega
        rw [s1, s2, s3]; omega
      · have s1 : (∑ j : Fin 4, if j.val < ds.val ∧ inSibBlock j l1 x.val then gO x else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => if_neg fun h => by
            have := inSibBlock_disjoint j ds l1 x.val h.2 hx1; rw [this] at h; omega
        have s2 : (∑ j : Fin 4, if ds.val < j.val ∧ inSibBlock j l1 x.val then gO x else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => if_neg fun h => by
            have := inSibBlock_disjoint j ds l1 x.val h.2 hx1; rw [this] at h; omega
        have s3 : (∑ j : Fin 4, if ds.val < j.val ∧ inSibBlock j l2 x.val then gO x else 0) = gO x := by
          rw [Finset.sum_eq_single d]
          · exact if_pos ⟨hd, hx2⟩
          · intro j _ hne; exact if_neg fun h => hne (inSibBlock_disjoint j d l2 x.val h.2 hx2)
          · intro hnm; exact absurd (Finset.mem_univ d) hnm
        rw [s1, s2, s3]; omega
    rw [hsplit_x, Finset.sum_congr rfl (fun x _ => hpart x), Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsumA : (∑ x : Other, ∑ d : Fin 4, if d.val < ds.val ∧ inSibBlock d l1 x.val then gO x else 0) =
        c0Shared is0 ds mu e := by
      rw [Finset.sum_comm]; unfold c0Shared
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hd : d.val < ds.val
      · have hne : d ≠ ds := fun heq => by rw [heq] at hd; omega
        have hrew : (∑ x : Other, if d.val < ds.val ∧ inSibBlock d l1 x.val then gO x else 0) =
            ∑ x : Other, if inSibBlock d l1 x.val then
              (if (mu &&& (1 <<< d.val)) = 0 then
                let t (j : Fin 4) := if (mu &&& (1 <<< j.val)) != 0 then e j else capD is0 j
                getGrid4 (pfOf is0) (if 0 < d.val then t f40 else D0Of is0) (if 1 < d.val then t f41 else D1Of is0)
                  (if 2 < d.val then t f42 else D2Of is0) (if 3 < d.val then t f43 else D3Of is0) else 0) else 0 :=
          Finset.sum_congr rfl fun x _ => by
            by_cases hx : inSibBlock d l1 x.val
            · rw [if_pos ⟨hd, hx⟩, if_pos hx, hgA d hd x hx]
            · rw [if_neg (fun h => hx h.2), if_neg hx]
        rw [hrew, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hfib_other l1 d (Or.inl rfl) hne]
        by_cases hbit : (mu &&& (1 <<< d.val)) = 0
        · rw [if_pos hbit, if_pos ⟨hd, hbit⟩]
        · rw [if_neg hbit, Nat.mul_zero, if_neg (fun h => hbit h.2)]
      · rw [if_neg (fun h => hd h.1)]
        exact Finset.sum_eq_zero fun x _ => if_neg (fun h => hd h.1)
    have hsumB : (∑ x : Other, ∑ d : Fin 4, if ds.val < d.val ∧ inSibBlock d l1 x.val then gO x else 0) =
        if (m2h &&& 1) != 0 then 0 else dOSide is0 ds mu m1h e wp.1 := by
      rw [Finset.sum_comm]
      by_cases hb2 : ((m2h &&& 1) != 0) = true
      · rw [if_pos hb2]
        refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun x _ => ?_
        by_cases hc : ds.val < d.val ∧ inSibBlock d l1 x.val
        · rw [if_pos hc, hgB d hc.1 x hc.2, if_pos hb2]
        · exact if_neg hc
      · rw [if_neg hb2]; unfold dOSide
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hd : ds.val < d.val
        · have hne : d ≠ ds := fun heq => by rw [heq] at hd; omega
          have hrew : (∑ x : Other, if ds.val < d.val ∧ inSibBlock d l1 x.val then gO x else 0) =
              ∑ x : Other, if inSibBlock d l1 x.val then
                (if (m1h &&& (1 <<< (d.val - ds.val))) = 0 then
                  let t := threshSide is0 ds mu m1h e wp.1
                  getGrid4 (pfOf is0) (if 0 < d.val then t f40 else D0Of is0) (if 1 < d.val then t f41 else D1Of is0)
                    (if 2 < d.val then t f42 else D2Of is0) (if 3 < d.val then t f43 else D3Of is0) else 0) else 0 :=
            Finset.sum_congr rfl fun x _ => by
              by_cases hx : inSibBlock d l1 x.val
              · rw [if_pos ⟨hd, hx⟩, if_pos hx, hgB d hd x hx, if_neg hb2]
              · rw [if_neg (fun h => hx h.2), if_neg hx]
          rw [hrew, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hfib_other l1 d (Or.inl rfl) hne]
          by_cases hbit : (m1h &&& (1 <<< (d.val - ds.val))) = 0
          · rw [if_pos hbit, if_pos ⟨hd, hbit⟩]
          · rw [if_neg hbit, Nat.mul_zero, if_neg (fun h => hbit h.2)]
        · rw [if_neg (fun h => hd h.1)]
          exact Finset.sum_eq_zero fun x _ => if_neg (fun h => hd h.1)
    have hsumC : (∑ x : Other, ∑ d : Fin 4, if ds.val < d.val ∧ inSibBlock d l2 x.val then gO x else 0) =
        if (m1h &&& 1) != 0 then 0 else dOSide is0 ds mu m2h e wp.2 := by
      rw [Finset.sum_comm]
      by_cases hb1 : ((m1h &&& 1) != 0) = true
      · rw [if_pos hb1]
        refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun x _ => ?_
        by_cases hc : ds.val < d.val ∧ inSibBlock d l2 x.val
        · rw [if_pos hc, hgC d hc.1 x hc.2, if_pos hb1]
        · exact if_neg hc
      · rw [if_neg hb1]; unfold dOSide
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hd : ds.val < d.val
        · have hne : d ≠ ds := fun heq => by rw [heq] at hd; omega
          have hrew : (∑ x : Other, if ds.val < d.val ∧ inSibBlock d l2 x.val then gO x else 0) =
              ∑ x : Other, if inSibBlock d l2 x.val then
                (if (m2h &&& (1 <<< (d.val - ds.val))) = 0 then
                  let t := threshSide is0 ds mu m2h e wp.2
                  getGrid4 (pfOf is0) (if 0 < d.val then t f40 else D0Of is0) (if 1 < d.val then t f41 else D1Of is0)
                    (if 2 < d.val then t f42 else D2Of is0) (if 3 < d.val then t f43 else D3Of is0) else 0) else 0 :=
            Finset.sum_congr rfl fun x _ => by
              by_cases hx : inSibBlock d l2 x.val
              · rw [if_pos ⟨hd, hx⟩, if_pos hx, hgC d hd x hx, if_neg hb1]
              · rw [if_neg (fun h => hx h.2), if_neg hx]
          rw [hrew, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hfib_other l2 d (Or.inr rfl) hne]
          by_cases hbit : (m2h &&& (1 <<< (d.val - ds.val))) = 0
          · rw [if_pos hbit, if_pos ⟨hd, hbit⟩]
          · rw [if_neg hbit, Nat.mul_zero, if_neg (fun h => hbit h.2)]
        · rw [if_neg (fun h => hd h.1)]
          exact Finset.sum_eq_zero fun x _ => if_neg (fun h => hd h.1)
    rw [hsumA, hsumB, hsumC]
  -- Factor 4: `U` factor via `card_freshFail_eq_pUFailCnt`
  have hU : (Finset.univ.filter fun f : U → Other => ∀ i ∈ S, ¬ pU f i).card =
      pUFailCnt ds.val (mu ||| (m1h <<< ds.val)) (m2h <<< ds.val) a1z a2z (Fintype.card U) := by
    rw [← card_freshFail_eq_pUFailCnt hu l1 l2 ds hds mu m1h m2h hmu' hm1' hm2' a1z a2z]
    congr 1; ext gu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hall
      exact ⟨fun d hd => hall (Sum.inl d) ((mem_mkMaskSet_inl ds mu m1h m2h d).mpr hd),
             fun k hk => hall (Sum.inr (Sum.inl k)) ((mem_mkMaskSet_inr_inl ds mu m1h m2h k).mpr hk),
             fun k hk => hall (Sum.inr (Sum.inr k)) ((mem_mkMaskSet_inr_inr ds mu m1h m2h k).mpr hk)⟩
    · rintro ⟨h0, h1, h2⟩ i hi
      rcases i with d | (k | k)
      · exact h0 d ((mem_mkMaskSet_inl ds mu m1h m2h d).mp hi)
      · exact h1 k ((mem_mkMaskSet_inr_inl ds mu m1h m2h k).mp hi)
      · exact h2 k ((mem_mkMaskSet_inr_inr ds mu m1h m2h k).mp hi)
  rw [hV1, hV2, hO, hU]
  push_cast; rfl

private theorem locSplitSum_eq_16_exactSplitIE (is0 : Bool)
    (V1 V2 O U : Type) [Fintype V1] [Fintype V2] [Fintype O] [Fintype U]
    (hu : Fintype.card U ≤ Q_PAIR) (a1z a2z : Bool) :
    ((∑ lp : NePair16, ∑ wp : RankOf is0 × RankOf is0,
        locSplitCellCard is0 V1 V2 O U a1z a2z lp wp : Nat) : Int) =
      16 * exactSplitIE is0 (Fintype.card V1) (Fintype.card V2) (Fintype.card O) a1z a2z (Fintype.card U) := by
  have hlp_wp (lp : NePair16) (ds : Fin 4) (hds : inSibBlock ds lp.val.1 lp.val.2) :
      ((∑ wp : RankOf is0 × RankOf is0,
          locSplitCellCard is0 V1 V2 O U a1z a2z lp wp : Nat) : Int) =
        ∑ mu ∈ Finset.range (1 <<< ds.val),
          ∑ m1h ∈ Finset.range (1 <<< (4 - ds.val)),
            ∑ m2h ∈ Finset.range (1 <<< (4 - ds.val)),
              (-1 : Int) ^ (pop4 mu + pop4 m1h + pop4 m2h) *
                ((TMath is0 ds mu m1h m2h (Fintype.card V1) (Fintype.card V2) (Fintype.card O) *
                  pUFailCnt ds.val (mu ||| (m1h <<< ds.val)) (m2h <<< ds.val) a1z a2z (Fintype.card U) : Nat) : Int) := by
    rw [Nat.cast_sum]
    simp_rw [locSplitCell_eq_ie is0 V1 V2 O U hu a1z a2z lp ds hds]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun mu _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m1h _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m2h _ => ?_
    rw [← Finset.mul_sum]; congr 1
    rw [Fintype.sum_prod_type]
    unfold TMath; dsimp only
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w1 _ => by rw [Finset.sum_mul]
  -- Partition `∑ lp : NePair16` by unique divergence depth `ds : Fin 4`
  have hpart_lp :
      ((∑ lp : NePair16, ∑ wp : RankOf is0 × RankOf is0,
          locSplitCellCard is0 V1 V2 O U a1z a2z lp wp : Nat) : Int) =
        ∑ ds : Fin 4, ∑ lp ∈ Finset.univ.filter (fun lp : NePair16 => inSibBlock ds lp.val.1 lp.val.2),
          ((∑ wp : RankOf is0 × RankOf is0,
            locSplitCellCard is0 V1 V2 O U a1z a2z lp wp : Nat) : Int) := by
    rw [Nat.cast_sum]
    trans (∑ lp : NePair16, ∑ ds : Fin 4,
      if inSibBlock ds lp.val.1 lp.val.2 then
        ((∑ wp : RankOf is0 × RankOf is0,
          locSplitCellCard is0 V1 V2 O U a1z a2z lp wp : Nat) : Int)
      else 0)
    · refine Finset.sum_congr rfl fun lp _ => ?_
      obtain ⟨ds0, hds0, huniq⟩ := nePair_exists_unique_ds lp
      rw [Finset.sum_eq_single ds0]
      · exact (if_pos hds0).symm
      · intro d _ hne; exact if_neg (fun h => hne (huniq d h))
      · intro hnm; exact absurd (Finset.mem_univ ds0) hnm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ds _ => by rw [Finset.sum_filter]
  rw [hpart_lp]; unfold exactSplitIE; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ds _ => ?_
  have hconst : ∑ lp ∈ Finset.univ.filter (fun lp : NePair16 => inSibBlock ds lp.val.1 lp.val.2),
      ((∑ wp : RankOf is0 × RankOf is0,
        locSplitCellCard is0 V1 V2 O U a1z a2z lp wp : Nat) : Int) =
      ((16 * 2 ^ (3 - ds.val) : Nat) : Int) *
      ∑ mu ∈ Finset.range (1 <<< ds.val),
        ∑ m1h ∈ Finset.range (1 <<< (4 - ds.val)),
          ∑ m2h ∈ Finset.range (1 <<< (4 - ds.val)),
            (-1 : Int) ^ (pop4 mu + pop4 m1h + pop4 m2h) *
              ((TMath is0 ds mu m1h m2h (Fintype.card V1) (Fintype.card V2) (Fintype.card O) *
                pUFailCnt ds.val (mu ||| (m1h <<< ds.val)) (m2h <<< ds.val) a1z a2z (Fintype.card U) : Nat) : Int) := by
    rw [Finset.sum_congr rfl (fun lp hlp => hlp_wp lp ds (Finset.mem_filter.mp hlp).2),
        Finset.sum_const, nsmul_eq_mul, nePair_fiber_card ds]
  rw [hconst, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun mu _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m1h _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m2h _ => by push_cast; ring

private theorem locSplitSum_swap (is0 : Bool)
    (V1 V2 O U : Type) [Fintype V1] [Fintype V2] [Fintype O] [Fintype U]
    (a1z a2z : Bool) :
    (∑ lp : NePair16, ∑ wp : RankOf is0 × RankOf is0,
      locSplitCellCard is0 V1 V2 O U a1z a2z lp wp) =
    (∑ lp : NePair16, ∑ wp : RankOf is0 × RankOf is0,
      locSplitCellCard is0 V2 V1 O U a2z a1z lp wp) := by
  let eLP : NePair16 ≃ NePair16 :=
    { toFun := fun lp => ⟨(lp.val.2, lp.val.1), lp.property.symm⟩
      invFun := fun lp => ⟨(lp.val.2, lp.val.1), lp.property.symm⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let eWP : (RankOf is0 × RankOf is0) ≃ (RankOf is0 × RankOf is0) :=
    Equiv.prodComm _ _
  refine Fintype.sum_equiv eLP _ _ fun lp => ?_
  refine Fintype.sum_equiv eWP _ _ fun wp => ?_
  unfold locSplitCellCard
  let swapOther (x : {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2}) :
      {x : Fin 16 // x ≠ lp.val.2 ∧ x ≠ lp.val.1} := ⟨x.val, ⟨x.property.2, x.property.1⟩⟩
  let swapQ (q : ((V1 → RankOf is0) × (V2 → RankOf is0)) ×
      ((O → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × RankOf is0) ×
       (U → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2}))) :
      ((V2 → RankOf is0) × (V1 → RankOf is0)) ×
      ((O → {x : Fin 16 // x ≠ lp.val.2 ∧ x ≠ lp.val.1} × RankOf is0) ×
       (U → {x : Fin 16 // x ≠ lp.val.2 ∧ x ≠ lp.val.1})) :=
    ((q.1.2, q.1.1), (fun o' => (swapOther (q.2.1 o').1, (q.2.1 o').2), fun i => swapOther (q.2.2 i)))
  refine Finset.card_bij (fun q _ => swapQ q) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact ⟨hq.2, hq.1⟩
  · intro q1 _ q2 _ heq
    rcases q1 with ⟨⟨g1, g2⟩, ⟨go, gu⟩⟩
    rcases q2 with ⟨⟨g1', g2'⟩, ⟨go', gu'⟩⟩
    simp only [swapQ, Prod.mk.injEq] at heq
    refine Prod.ext (Prod.ext heq.1.2 heq.1.1) (Prod.ext (funext fun o' => ?_) (funext fun i => ?_))
    · have h := congrFun heq.2.1 o'
      simp only [Prod.mk.injEq] at h
      have hv : (swapOther (go o').1).val = (swapOther (go' o').1).val := congrArg Subtype.val h.1
      exact Prod.ext (Subtype.ext hv) h.2
    · have hv : (swapOther (gu i)).val = (swapOther (gu' i)).val := congrArg Subtype.val (congrFun heq.2.2 i)
      exact Subtype.ext hv
  · intro q' hq'
    let invOther (x : {x : Fin 16 // x ≠ lp.val.2 ∧ x ≠ lp.val.1}) :
        {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} := ⟨x.val, ⟨x.property.2, x.property.1⟩⟩
    let q := ((q'.1.2, q'.1.1), (fun o' => (invOther (q'.2.1 o').1, (q'.2.1 o').2), fun i => invOther (q'.2.2 i)))
    refine ⟨q, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq' ⊢
      exact ⟨hq'.2, hq'.1⟩
    · rcases q' with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

private theorem ksNeedSwap_symm_false (v1 v2 : Nat) (a1z a2z : Bool)
    (h : ksNeedSwap v1 v2 a1z a2z = true) : ksNeedSwap v2 v1 a2z a1z = false := by
  unfold ksNeedSwap at h ⊢
  cases a1z <;> cases a2z <;> simp at h ⊢ <;> omega

/-- Generic rank-form numerator of the 2-target split-leaf (`l1 ≠ l2`) Model E guardless local table. -/
noncomputable def locSplitNumR {sh : BgsShape} (hm : sh.m = 4) {R : Type*} [Fintype R]
    (word : R → ValidCW sh) (V1 V2 O U : Type*) [Fintype V1] [Fintype V2] [Fintype O] [Fintype U]
    (a1z a2z : Bool) : Nat :=
  ∑ lp : {p : Fin 16 × Fin 16 // p.1 ≠ p.2},
    ∑ rp : R × R,
      (Finset.univ.filter (fun q : ((V1 → R) × (V2 → R)) ×
          ((O → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × R) ×
           (U → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2})) =>
        (∀ d : Fin 4,
          (∃ h : V1, hitMeetsGL hm (word rp.1) (word (q.1.1 h)) d) ∨
          (∃ h : V2, priorMeetsGL lp.val.1 (fun i => ((word rp.1).val ⟨i.val, by omega⟩).val)
            lp.val.2 (fun i => ((word (q.1.2 h)).val ⟨i.val, by omega⟩).val) d) ∨
          (∃ o' : O, priorMeetsGL lp.val.1 (fun i => ((word rp.1).val ⟨i.val, by omega⟩).val)
            (q.2.1 o').1.val (fun i => ((word (q.2.1 o').2).val ⟨i.val, by omega⟩).val) d) ∨
          (∀ x : Fin 16, inSibBlock d lp.val.1 x → (a2z = true ∧ x = lp.val.2) ∨ ∃ i : U, (q.2.2 i).val = x)) ∧
        (∀ d : Fin 4,
          (∃ h : V2, hitMeetsGL hm (word rp.2) (word (q.1.2 h)) d) ∨
          (∃ h : V1, priorMeetsGL lp.val.2 (fun i => ((word rp.2).val ⟨i.val, by omega⟩).val)
            lp.val.1 (fun i => ((word (q.1.1 h)).val ⟨i.val, by omega⟩).val) d) ∨
          (∃ o' : O, priorMeetsGL lp.val.2 (fun i => ((word rp.2).val ⟨i.val, by omega⟩).val)
            (q.2.1 o').1.val (fun i => ((word (q.2.1 o').2).val ⟨i.val, by omega⟩).val) d) ∨
          (∀ x : Fin 16, inSibBlock d lp.val.2 x → (a1z = true ∧ x = lp.val.1) ∨ ∃ i : U, (q.2.2 i).val = x)))).card

theorem guardlessLocSplitBound256R (is0 : Bool)
    (V1 V2 O U : Type) [Fintype V1] [Fintype V2] [Fintype O] [Fintype U]
    (a1z a2z : Bool) :
    let v1 := Fintype.card V1
    let v2 := Fintype.card V2
    let o := Fintype.card O
    let u := Fintype.card U
    (locSplitNumR (shOf_m is0) (rWordOf is0) V1 V2 O U a1z a2z : ℚ) /
      ((240 : ℚ) * (NOf is0 : ℚ) ^ (v1 + v2 + o + 2) * (14 : ℚ) ^ (o + u)) ≤
      (locSplitGL256 is0 v1 v2 o a1z a2z u : ℚ) / (PUNIT : ℚ) := by
  dsimp only
  set v1 := Fintype.card V1
  set v2 := Fintype.card V2
  set o := Fintype.card O
  set u := Fintype.card U
  have hN_pos : (0 : ℚ) < (NOf is0 : ℚ) := by cases is0 <;> norm_num [NOf]
  have hden_pos : (0 : ℚ) < (240 : ℚ) * (NOf is0 : ℚ) ^ (v1 + v2 + o + 2) * (14 : ℚ) ^ (o + u) := by
    positivity
  change ((∑ lp : NePair16, ∑ wp : RankOf is0 × RankOf is0,
      locSplitCellCard is0 V1 V2 O U a1z a2z lp wp : Nat) : ℚ) /
      ((240 : ℚ) * (NOf is0 : ℚ) ^ (v1 + v2 + o + 2) * (14 : ℚ) ^ (o + u)) ≤
      (locSplitGL256 is0 v1 v2 o a1z a2z u : ℚ) / (PUNIT : ℚ)
  by_cases hrange : v1 + v2 + o ≤ 6 ∧ u ≤ Q_PAIR
  · rcases hrange with ⟨hsum, hu⟩
    have hcanon : ∀ (W1 W2 : Type) [Fintype W1] [Fintype W2] (b1z b2z : Bool),
        Fintype.card W1 + Fintype.card W2 + o ≤ 6 →
        ksNeedSwap (Fintype.card W1) (Fintype.card W2) b1z b2z = false →
        ((∑ lp : NePair16, ∑ wp : RankOf is0 × RankOf is0,
            locSplitCellCard is0 W1 W2 O U b1z b2z lp wp : Nat) : ℚ) /
          ((240 : ℚ) * (NOf is0 : ℚ) ^ (Fintype.card W1 + Fintype.card W2 + o + 2) * (14 : ℚ) ^ (o + u)) ≤
          (locSplitGL256 is0 (Fintype.card W1) (Fintype.card W2) o b1z b2z u : ℚ) / (PUNIT : ℚ) := by
      intro W1 W2 _ _ b1z b2z hsum' hns
      have hden_pos' : (0 : ℚ) < (240 : ℚ) * (NOf is0 : ℚ) ^ (Fintype.card W1 + Fintype.card W2 + o + 2) * (14 : ℚ) ^ (o + u) := by
        positivity
      rw [div_le_div_iff₀ hden_pos' pUnit_pos_q]
      have hsum_eq := locSplitSum_eq_16_exactSplitIE is0 W1 W2 O U hu b1z b2z
      have hineq := checkV1V2Nat_implies_ineq is0 (Fintype.card W1) (Fintype.card W2) o u b1z b2z hsum' hu hns
      have hmul16 : ((∑ lp : NePair16, ∑ wp : RankOf is0 × RankOf is0,
          locSplitCellCard is0 W1 W2 O U b1z b2z lp wp : Nat) : Int) * (PUNIT : Int) ≤
          (locSplitGL256 is0 (Fintype.card W1) (Fintype.card W2) o b1z b2z u : Int) *
            ((240 * (NOf is0) ^ (Fintype.card W1 + Fintype.card W2 + o + 2) * 14 ^ (o + u) : Nat) : Int) := by
        rw [hsum_eq]
        have h16 : (16 : Int) * (exactSplitIE is0 (Fintype.card W1) (Fintype.card W2) o b1z b2z u * (PUNIT : Int)) ≤
            16 * ((locSplitGL256 is0 (Fintype.card W1) (Fintype.card W2) o b1z b2z u : Int) *
              ((15 * (NOf is0) ^ (Fintype.card W1 + Fintype.card W2 + o + 2) * 14 ^ (o + u) : Nat) : Int)) :=
          Int.mul_le_mul_of_nonneg_left hineq (by omega)
        have h240 : ((240 * (NOf is0) ^ (Fintype.card W1 + Fintype.card W2 + o + 2) * 14 ^ (o + u) : Nat) : Int) =
            16 * ((15 * (NOf is0) ^ (Fintype.card W1 + Fintype.card W2 + o + 2) * 14 ^ (o + u) : Nat) : Int) := by
          push_cast; ring
        rw [h240]; linarith
      have hq : ((∑ lp : NePair16, ∑ wp : RankOf is0 × RankOf is0,
          locSplitCellCard is0 W1 W2 O U b1z b2z lp wp : Nat) : ℚ) * (PUNIT : ℚ) ≤
          (locSplitGL256 is0 (Fintype.card W1) (Fintype.card W2) o b1z b2z u : ℚ) *
            ((240 * (NOf is0) ^ (Fintype.card W1 + Fintype.card W2 + o + 2) * 14 ^ (o + u) : Nat) : ℚ) := by
        exact_mod_cast hmul16
      have hden_cast : ((240 * (NOf is0) ^ (Fintype.card W1 + Fintype.card W2 + o + 2) * 14 ^ (o + u) : Nat) : ℚ) =
          (240 : ℚ) * (NOf is0 : ℚ) ^ (Fintype.card W1 + Fintype.card W2 + o + 2) * (14 : ℚ) ^ (o + u) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
      rwa [hden_cast] at hq
    cases hsw : ksNeedSwap v1 v2 a1z a2z
    · exact hcanon V1 V2 a1z a2z hsum hsw
    · rw [locSplitSum_swap is0 V1 V2 O U a1z a2z, ← locSplitGL256_symm is0 v1 v2 o a1z a2z u,
          show v1 + v2 + o + 2 = v2 + v1 + o + 2 by omega]
      exact hcanon V2 V1 a2z a1z (by omega) (ksNeedSwap_symm_false v1 v2 a1z a2z hsw)
  · have hunit : locSplitGL256 is0 v1 v2 o a1z a2z u = PUNIT := by
      unfold locSplitGL256; rw [if_neg hrange]
    rw [hunit, div_self pUnit_pos_q.ne', div_le_one hden_pos]
    have hnat : (∑ lp : NePair16, ∑ wp : RankOf is0 × RankOf is0,
        locSplitCellCard is0 V1 V2 O U a1z a2z lp wp) ≤
        240 * (NOf is0) ^ (v1 + v2 + o + 2) * 14 ^ (o + u) := by
      calc _ ≤ ∑ lp : NePair16, ∑ _wp : RankOf is0 × RankOf is0,
            Fintype.card (((V1 → RankOf is0) × (V2 → RankOf is0)) ×
              ((O → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × RankOf is0) ×
               (U → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2}))) :=
            Finset.sum_le_sum fun lp _ => Finset.sum_le_sum fun wp _ =>
              (Finset.card_le_univ _).trans_eq Finset.card_univ
        _ = 240 * (NOf is0) ^ (v1 + v2 + o + 2) * 14 ^ (o + u) := by
            simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod,
              Fintype.card_fun, rankOf_card, other2_card_cert, nePair_card_cert]
            change 240 * (NOf is0 * NOf is0 * (NOf is0 ^ v1 * NOf is0 ^ v2 * ((14 * NOf is0) ^ o * 14 ^ u))) = _
            rw [mul_pow]; ring
    exact_mod_cast hnat

private theorem exists_equiv_of_same_fibers {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq C] (f : A → C) (g : B → C)
    (hfib : ∀ c : C, (Finset.univ.filter fun a : A => f a = c).card =
                     (Finset.univ.filter fun b : B => g b = c).card) :
    Nonempty {e : A ≃ B // ∀ a, g (e a) = f a} := by
  have he (c : C) : Nonempty ({a : A // f a = c} ≃ {b : B // g b = c}) :=
    ⟨Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; convert hfib c)⟩
  let eSigma : (Σ c : C, {a : A // f a = c}) ≃ (Σ c : C, {b : B // g b = c}) :=
    Equiv.sigmaCongrRight fun c => (he c).some
  let e : A ≃ B := (Equiv.sigmaFiberEquiv f).symm.trans (eSigma.trans (Equiv.sigmaFiberEquiv g))
  refine ⟨⟨e, fun a => ?_⟩⟩
  change g (((he (f a)).some ⟨a, rfl⟩).val) = f a
  exact ((he (f a)).some ⟨a, rfl⟩).property

private theorem locSplitNumR_congr_equiv {sh : BgsShape} (hm : sh.m = 4)
    {R1 R2 : Type*} [Fintype R1] [Fintype R2] (word1 : R1 → ValidCW sh) (word2 : R2 → ValidCW sh)
    (e : R1 ≃ R2) (he : ∀ r, word2 (e r) = word1 r)
    (V1 V2 O U : Type*) [Fintype V1] [Fintype V2] [Fintype O] [Fintype U] (a1z a2z : Bool) :
    locSplitNumR hm word1 V1 V2 O U a1z a2z = locSplitNumR hm word2 V1 V2 O U a1z a2z := by
  unfold locSplitNumR
  refine Finset.sum_congr rfl fun lp _ => ?_
  refine Fintype.sum_equiv (Equiv.prodCongr e e) _ _ fun rp => ?_
  let eQ : (((V1 → R1) × (V2 → R1)) ×
            ((O → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × R1) ×
             (U → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2}))) ≃
           (((V1 → R2) × (V2 → R2)) ×
            ((O → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × R2) ×
             (U → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2}))) :=
    Equiv.prodCongr
      (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl V1) e) (Equiv.arrowCongr (Equiv.refl V2) e))
      (Equiv.prodCongr
        (Equiv.arrowCongr (Equiv.refl O) (Equiv.prodCongr (Equiv.refl _) e))
        (Equiv.refl _))
  refine Finset.card_bij (fun q _ => eQ q) ?_ ?_ ?_
  · rintro ⟨⟨fv1, fv2⟩, ⟨fo, fu⟩⟩ hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    simpa only [eQ, Equiv.prodCongr_apply, Equiv.arrowCongr_apply, Equiv.refl_apply, Equiv.refl_symm,
      Equiv.coe_refl, Function.comp_apply, Prod.map_apply, Prod.map_fst, Prod.map_snd, id_eq, he] using hq
  · intro q1 _ q2 _ h; exact eQ.injective h
  · rintro ⟨⟨fv1, fv2⟩, ⟨fo, fu⟩⟩ hq'
    refine ⟨eQ.symm ⟨⟨fv1, fv2⟩, ⟨fo, fu⟩⟩, ?_, eQ.apply_symm_apply _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq' ⊢
    have hinv : ∀ r, word1 (e.symm r) = word2 r := fun r => by rw [← he, e.apply_symm_apply]
    simpa only [eQ, Equiv.prodCongr_symm, Equiv.arrowCongr_symm, Equiv.refl_symm,
      Equiv.prodCongr_apply, Equiv.arrowCongr_apply, Equiv.refl_apply, Equiv.coe_refl,
      Function.comp_apply, Prod.map_apply, Prod.map_fst, Prod.map_snd, id_eq, he, hinv] using hq'

/-- **Weighted round-0 split-leaf (`Vs sne`) `2^256` local bound** (rank form, generic in rank
    population `R` with fibers matching `OccLocalWCut0.wt0`, `Wt0 = 512`). -/
theorem guardlessLocSplitBound256W0 (W : ValidCW shape0 → ℕ)
    (hW : ∀ w : ValidCW shape0, W w = OccLocalWCut0.wt0.getD (enumCW0.idxOf (digOf hm0 w)) 0)
    {R : Type} [Fintype R] (word : R → ValidCW shape0)
    (hfib : ∀ a, mult word a = W a)
    (V1 V2 O U : Type) [Fintype V1] [Fintype V2] [Fintype O] [Fintype U]
    (a1z a2z : Bool) :
    (locSplitNumR hm0 word V1 V2 O U a1z a2z : ℚ) /
      ((240 : ℚ) * (Fintype.card R : ℚ) ^ (Fintype.card V1 + Fintype.card V2 + Fintype.card O + 2) *
       (14 : ℚ) ^ (Fintype.card O + Fintype.card U)) ≤
      (locSplitGL256 true (Fintype.card V1) (Fintype.card V2) (Fintype.card O) a1z a2z (Fintype.card U) : ℚ) / (PUNIT : ℚ) := by
  have hmatch : ∀ w : ValidCW shape0,
      (Finset.univ.filter fun r : R => word r = w).card =
      (Finset.univ.filter fun r : RankOf true => rWordOf true r = w).card := by
    intro w
    have h1 : (Finset.univ.filter fun r : R => word r = w).card = W w := by
      have hf := hfib w; unfold mult at hf; convert hf
    have h2 : (Finset.univ.filter fun r : RankOf true => rWordOf true r = w).card = W w := by
      have hr := rWordOf_fiber_eq_grid true w
      have hw := wt0_eq_grid_ks w
      have hW' := hW w
      convert hr.trans (hw.symm.trans hW'.symm)
    exact h1.trans h2.symm
  obtain ⟨⟨e, he⟩⟩ := exists_equiv_of_same_fibers word (rWordOf true) hmatch
  have hcard : Fintype.card R = NOf true := (Fintype.card_congr e).trans (rankOf_card true)
  rw [hcard, locSplitNumR_congr_equiv hm0 word (rWordOf true) e he V1 V2 O U a1z a2z]
  exact guardlessLocSplitBound256R true V1 V2 O U a1z a2z

/-- **Weighted middle-round split-leaf (`Vs sne`) `2^256` local bound** (rank form, generic in rank
    population `R` with fibers matching `OccLocalWCutM.wtM`, `WtM = 2048`). -/
theorem guardlessLocSplitBound256WM (W : ValidCW shapeM → ℕ)
    (hW : ∀ w : ValidCW shapeM, W w = OccLocalWCutM.wtM.getD (enumCWM.idxOf (digOf hmM w)) 0)
    {R : Type} [Fintype R] (word : R → ValidCW shapeM)
    (hfib : ∀ a, mult word a = W a)
    (V1 V2 O U : Type) [Fintype V1] [Fintype V2] [Fintype O] [Fintype U]
    (a1z a2z : Bool) :
    (locSplitNumR hmM word V1 V2 O U a1z a2z : ℚ) /
      ((240 : ℚ) * (Fintype.card R : ℚ) ^ (Fintype.card V1 + Fintype.card V2 + Fintype.card O + 2) *
       (14 : ℚ) ^ (Fintype.card O + Fintype.card U)) ≤
      (locSplitGL256 false (Fintype.card V1) (Fintype.card V2) (Fintype.card O) a1z a2z (Fintype.card U) : ℚ) / (PUNIT : ℚ) := by
  have hmatch : ∀ w : ValidCW shapeM,
      (Finset.univ.filter fun r : R => word r = w).card =
      (Finset.univ.filter fun r : RankOf false => rWordOf false r = w).card := by
    intro w
    have h1 : (Finset.univ.filter fun r : R => word r = w).card = W w := by
      have hf := hfib w; unfold mult at hf; convert hf
    have h2 : (Finset.univ.filter fun r : RankOf false => rWordOf false r = w).card = W w := by
      have hr := rWordOf_fiber_eq_grid false w
      have hw := wtM_eq_grid_ks w
      have hW' := hW w
      convert hr.trans (hw.symm.trans hW'.symm)
    exact h1.trans h2.symm
  obtain ⟨⟨e, he⟩⟩ := exists_equiv_of_same_fibers word (rWordOf false) hmatch
  have hcard : Fintype.card R = NOf false := (Fintype.card_congr e).trans (rankOf_card false)
  rw [hcard, locSplitNumR_congr_equiv hmM word (rWordOf false) e he V1 V2 O U a1z a2z]
  exact guardlessLocSplitBound256R false V1 V2 O U a1z a2z

end ClassicalKSplitCert

end ShrincsGolfCandidate.M167_2832.PairDPKSplitCert

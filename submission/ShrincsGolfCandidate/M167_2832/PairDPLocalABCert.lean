import ShrincsGolfCandidate.M167_2832.PairDPLocalCert
import ShrincsGolfCandidate.M167_2832.PairDPLocalABGrids0
import ShrincsGolfCandidate.M167_2832.PairDPLocalABGrids1
import ShrincsGolfCandidate.M167_2832.PairDPLocalABGrids2
import ShrincsGolfCandidate.M167_2832.PairDPLocalABGrids3

/-!
# `M167_2832` (`B_7884_E10`) Exact 14-Leaf Averaged Local Soundness (`PairDPLocalABCert.lean`)

Connects the certified 4D prefix/multiplicity grids (`PairDPLocalGrids`), the 14-leaf cross-owner
non-surjection DP (`pc14Tbl` / `pCross14DP`), the row-hoisted 14-leaf codeword power sums
(`s14_1_*_ok`, `s14_2_*_ok`), and the `2^256` rounding checks (`loc1AB256_cert_*`,
`loc2AB256_cert_*`) to the exact `NePair`-averaged local coverage bounds:
1. `guardlessLocal1ABBound256`: 1-target 14-leaf guardless local coverage `≤ loc1AB256 / PUNIT`.
2. `guardlessLocal2ABBound256`: 2-target same-leaf 14-leaf guardless local coverage `≤ loc2AB256 / PUNIT`.
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPLocalABCert

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.OccLocal
open ShrincsGolfCandidate.M167_2832.OccLocalCert
open ShrincsGolfCandidate.M167_2832.PairDPLocalData
open ShrincsGolfCandidate.M167_2832.PairDPLocalGrids
open ShrincsGolfCandidate.M167_2832.PairDPLocalCert (reg1 reg2 reg3 reg4)
open ShrincsGolfCandidate.M167_2832.PairDPLocalABData
open ShrincsGolfCandidate.M167_2832.PairDPLocalABGrids
open scoped BigOperators

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 10000
set_option linter.constructorNameAsVariable false

/-! ### 1. Computable Helpers & Finite Geometry Certs (Before `Classical`) -/

private theorem pUnit_pos_q : (0 : ℚ) < (PUNIT : ℚ) := by unfold PUNIT PBITS; positivity

private theorem maskOfFinset_finsetOfMask_4_cert :
    ∀ m : Fin 16, maskOfFinset (finsetOfMask (n := 4) m.val) = m.val := by decide

private theorem pop4_eq_foldl :
    ∀ m : Fin 16, pop4 m.val = (List.range 4).foldl (fun c i => c + ((m.val >>> i) &&& 1)) 0 := by
  decide

private theorem divDepth_before_gl : ∀ (l x : Fin 16) (d j : Fin 4),
    inSibBlock d l x → j.val < d.val → inSameSubtree j l x := by decide

private theorem divDepth_after_gl : ∀ (l x : Fin 16) (d j : Fin 4),
    inSibBlock d l x → d.val < j.val → ¬ inSibBlock j l x ∧ ¬ inSameSubtree j l x := by decide

private theorem inSibBlock_3_uniq : ∀ (l x y : Fin 16),
    inSibBlock ⟨3, by decide⟩ l x → inSibBlock ⟨3, by decide⟩ l y → x = y := by decide

private theorem act_bit_cert : ∀ (bd : Fin 4) (mask : Fin 16) (buPos : Fin 2) (d : Fin 4),
    let act := if buPos.val = 0 then mask.val &&& (15 - (1 <<< bd.val)) else mask.val
    ((act &&& (1 <<< d.val)) != 0) =
      (((mask.val &&& (1 <<< d.val)) != 0) && (buPos.val != 0 || bd.val != d.val)) := by
  decide

private theorem card_nePair_filter :
    (Finset.univ.filter fun p : Fin 16 × Fin 16 => p.1 ≠ p.2).card = 240 := by decide

private theorem card_nePair_bd_filter : ∀ bd : Fin 4,
    (Finset.univ.filter fun p : Fin 16 × Fin 16 => inSibBlock bd p.1 p.2).card =
      16 * wtBD bd.val := by
  decide

private theorem reg4_mtGrid0 : reg4 8 10 11 11 mtGrid0Lit = true := by decide
private theorem reg4_mtGridM : reg4 8 9 9 5 mtGridMLit = true := by decide
private theorem reg4_pfGrid0 : reg4 9 11 12 12 pfGrid0Lit = true := by decide
private theorem reg4_pfGridM : reg4 9 10 10 6 pfGridMLit = true := by decide

/-! ### 2. Generic List Indexing, Prefix-Sum Specification & Row/Grid Helpers -/

private theorem listGet_mem {α : Type} (d : α) (xs : List α) {i : Nat} (hi : i < xs.length) :
    listGet d xs i ∈ xs := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => exact List.mem_cons_self ..
    | succ i' => exact List.mem_cons_of_mem a (ih (Nat.lt_of_succ_lt_succ hi))

private theorem listGet_map {α β : Type} (d1 : α) (d2 : β) (f : α → β) (xs : List α)
    {i : Nat} (hi : i < xs.length) :
    listGet d2 (xs.map f) i = f (listGet d1 xs i) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem listGetN_map {α : Type} (d : α) (f : α → Nat) (xs : List α)
    {i : Nat} (hi : i < xs.length) :
    listGetN (xs.map f) i = f (listGet d xs i) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem listGet_range (n i : Nat) (hi : i < n) : listGet 0 (List.range n) i = i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ]
    have happ : ∀ (xs ys : List Nat) (k : Nat), k < xs.length → listGet 0 (xs ++ ys) k = listGet 0 xs k := by
      intro xs ys; induction xs with
      | nil => intro k hk; simp at hk
      | cons a as iha => intro k hk; cases k with | zero => rfl | succ k' => exact iha k' (Nat.lt_of_succ_lt_succ hk)
    have happR : ∀ (xs ys : List Nat) (k : Nat), xs.length ≤ k → listGet 0 (xs ++ ys) k = listGet 0 ys (k - xs.length) := by
      intro xs ys; induction xs with
      | nil => intro k _; simp
      | cons a as iha =>
        intro k hk; cases k with
        | zero => simp at hk
        | succ k' => simpa [List.cons_append, listGet, List.length_cons, Nat.succ_sub_succ] using iha k' (Nat.le_of_succ_le_succ hk)
    by_cases hlt : i < n
    · rw [happ _ _ i (by simp [hlt]), ih i hlt]
    · have heq : i = n := by omega
      subst heq
      rw [happR _ _ i (by simp), List.length_range, Nat.sub_self]; rfl

private theorem listGet_map_range {α : Type} (d : α) (n : Nat) (f : Nat → α) {i : Nat} (hi : i < n) :
    listGet d ((List.range n).map f) i = f i := by
  rw [listGet_map 0 d f (List.range n) (by simp [hi]), listGet_range n i hi]

private theorem listGetN_map_range (n : Nat) (f : Nat → Nat) {i : Nat} (hi : i < n) :
    listGetN ((List.range n).map f) i = f i := by
  rw [listGetN_map 0 f (List.range n) (by simp [hi]), listGet_range n i hi]

private theorem listGet_replicate {α : Type} (d x : α) (n : Nat) {i : Nat} (hi : i < n) :
    listGet d (List.replicate n x) i = x := by
  induction n generalizing i with
  | zero => omega
  | succ n ih => cases i with | zero => rfl | succ i' => exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem listGetN_replicate (x n : Nat) {i : Nat} (hi : i < n) :
    listGetN (List.replicate n x) i = x := by
  induction n generalizing i with
  | zero => omega
  | succ n ih => cases i with | zero => rfl | succ i' => exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem listGetNat_replicate (x n : Nat) {i : Nat} (hi : i < n) :
    listGetNat (List.replicate n x) i = x := by
  induction n generalizing i with
  | zero => omega
  | succ n ih => cases i with | zero => rfl | succ i' => exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem listGetN_eq_listGet (xs : List Nat) (i : Nat) : listGetN xs i = listGet 0 xs i := by
  induction xs generalizing i with
  | nil => rfl
  | cons a as ih => cases i with | zero => rfl | succ i' => exact ih i'

private theorem list_foldl_congr {α β : Type} (l : List α) (init : β) (f g : β → α → β)
    (h : ∀ acc x, x ∈ l → f acc x = g acc x) :
    l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldl_cons]
    rw [h init a (List.mem_cons_self ..)]
    exact ih _ (fun acc x hx => h acc x (List.mem_cons_of_mem a hx))

private theorem foldl_add_range_int (n : Nat) (f : Nat → Int) :
    (List.range n).foldl (fun acc i => acc + f i) (0 : Int) = ∑ i ∈ Finset.range n, f i := by
  have hgen : ∀ (k : Nat) (init : Int),
      (List.range k).foldl (fun acc i => acc + f i) init = init + ∑ i ∈ Finset.range k, f i := by
    intro k; induction k with
    | zero => intro init; simp
    | succ k ih =>
      intro init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
          Finset.sum_range_succ, add_assoc]
  simpa using hgen n 0

private theorem pref1Go_length {α : Type} (add : α → α → α) (acc : α) (xs : List α) :
    (pref1Go add acc xs).length = xs.length := by
  induction xs generalizing acc with
  | nil => rfl
  | cons a as ih => simp [pref1Go, ih]

private theorem pref1_length {α : Type} (zero : α) (add : α → α → α) (xs : List α) :
    (pref1 zero add xs).length = xs.length + 1 := by
  simp [pref1, pref1Go_length]

private theorem pref1Go_all {α : Type} (P : α → Prop) (add : α → α → α)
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

private theorem pref1_all {α : Type} (P : α → Prop) (zero : α) (add : α → α → α)
    (hz : P zero) (hadd : ∀ a b, P a → P b → P (add a b))
    (xs : List α) (hxs : ∀ x ∈ xs, P x) : ∀ y ∈ pref1 zero add xs, P y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hmem
  · exact hz
  · exact pref1Go_all P add hadd zero xs hz hxs y hmem

private theorem pref1Go_proj {α : Type} (P : α → Prop) (zero : α) (add : α → α → α) (proj : α → Nat)
    (hadd : ∀ a b, P a → P b → P (add a b) ∧ proj (add a b) = proj a + proj b) :
    ∀ (acc : α) (xs : List α), P acc → (∀ x ∈ xs, P x) →
      ∀ r < xs.length, proj (listGet zero (pref1Go add acc xs) r) =
        proj acc + ∑ i ∈ Finset.range (r + 1), proj (listGet zero xs i) := by
  intro acc xs; induction xs generalizing acc with
  | nil => intro _ _ r hr; simp at hr
  | cons a as ih =>
    intro hacc hxs r hr
    have ha : P a := hxs a (List.mem_cons_self ..)
    have ⟨hPa, hproj⟩ := hadd acc a hacc ha
    cases r with
    | zero =>
      simp only [pref1Go, listGet, Finset.range_one, Finset.sum_singleton]
      exact hproj
    | succ r' =>
      simp only [pref1Go, listGet]
      rw [ih (add acc a) hPa (fun x hx => hxs x (List.mem_cons_of_mem a hx)) r' (Nat.lt_of_succ_lt_succ hr)]
      rw [hproj, Finset.sum_range_succ' (f := fun i => proj (listGet zero (a :: as) i))]
      simp only [listGet]; omega

private theorem pref1_proj {α : Type} (P : α → Prop) (zero : α) (add : α → α → α) (proj : α → Nat)
    (hzP : P zero) (hz0 : proj zero = 0)
    (hadd : ∀ a b, P a → P b → P (add a b) ∧ proj (add a b) = proj a + proj b)
    (xs : List α) (hxs : ∀ x ∈ xs, P x) :
    ∀ r ≤ xs.length, proj (listGet zero (pref1 zero add xs) r) =
      ∑ i ∈ Finset.range r, proj (listGet zero xs i) := by
  intro r hr
  cases r with
  | zero => simp [pref1, listGet, hz0]
  | succ r' =>
    simp only [pref1, listGet]
    rw [pref1Go_proj P zero add proj hadd zero xs hzP hxs r' (by omega), hz0, Nat.zero_add]

private theorem zipWith2_length {α : Type} (f : α → α → α) (a b : List α) :
    (zipWith2 f a b).length = min a.length b.length := by
  induction a generalizing b with
  | nil => simp [zipWith2]
  | cons x xs ih => cases b with | nil => simp [zipWith2] | cons y ys => simp [zipWith2, ih]

private theorem listGet_zipWith2 {α : Type} (d : α) (f : α → α → α) (a b : List α) {i : Nat}
    (ha : i < a.length) (hb : i < b.length) :
    listGet d (zipWith2 f a b) i = f (listGet d a i) (listGet d b i) := by
  induction a generalizing b i with
  | nil => simp at ha
  | cons x xs ih =>
    cases b with
    | nil => simp at hb
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ i' => exact ih ys (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)

private theorem reg1_iff (d0 : Nat) (g : List Nat) : reg1 d0 g = true ↔ g.length = d0 := by
  simp [reg1]
private theorem reg2_iff (d0 d1 : Nat) (g : List (List Nat)) :
    reg2 d0 d1 g = true ↔ g.length = d0 ∧ ∀ x ∈ g, reg1 d1 x = true := by
  simp [reg2, List.all_eq_true]
private theorem reg3_iff (d0 d1 d2 : Nat) (g : List (List (List Nat))) :
    reg3 d0 d1 d2 g = true ↔ g.length = d0 ∧ ∀ x ∈ g, reg2 d1 d2 x = true := by
  simp [reg3, List.all_eq_true]
private theorem reg4_iff (d0 d1 d2 d3 : Nat) (g : List (List (List (List Nat)))) :
    reg4 d0 d1 d2 d3 g = true ↔ g.length = d0 ∧ ∀ x ∈ g, reg3 d1 d2 d3 x = true := by
  simp [reg4, List.all_eq_true]

private theorem reg1_add1N {d : Nat} {a b : List Nat} (ha : reg1 d a = true) (hb : reg1 d b = true) :
    reg1 d (add1N a b) = true := by
  rw [reg1_iff] at ha hb ⊢; unfold add1N; rw [zipWith2_length, ha, hb, min_self]

private theorem reg2_add2N {d0 d1 : Nat} {a b : List (List Nat)}
    (ha : reg2 d0 d1 a = true) (hb : reg2 d0 d1 b = true) :
    reg2 d0 d1 (add2N a b) = true := by
  rw [reg2_iff] at ha hb ⊢
  refine ⟨by unfold add2N; rw [zipWith2_length, ha.1, hb.1, min_self], fun x hx => ?_⟩
  have hmem : ∀ (l1 l2 : List (List Nat)), (∀ u ∈ l1, reg1 d1 u = true) → (∀ v ∈ l2, reg1 d1 v = true) →
      ∀ z ∈ add2N l1 l2, reg1 d1 z = true := by
    intro l1; induction l1 with
    | nil => intro l2 _ _ z hz; cases hz
    | cons u us ih =>
      intro l2 h1 h2 z hz
      cases l2 with
      | nil => cases hz
      | cons v vs =>
        rcases List.mem_cons.mp hz with rfl | ht
        · exact reg1_add1N (h1 u (List.mem_cons_self ..)) (h2 v (List.mem_cons_self ..))
        · exact ih vs (fun x hx => h1 x (List.mem_cons_of_mem u hx)) (fun x hx => h2 x (List.mem_cons_of_mem v hx)) z ht
  exact hmem a b ha.2 hb.2 x hx

private theorem reg3_add3N {d0 d1 d2 : Nat} {a b : List (List (List Nat))}
    (ha : reg3 d0 d1 d2 a = true) (hb : reg3 d0 d1 d2 b = true) :
    reg3 d0 d1 d2 (add3N a b) = true := by
  rw [reg3_iff] at ha hb ⊢
  refine ⟨by unfold add3N; rw [zipWith2_length, ha.1, hb.1, min_self], fun x hx => ?_⟩
  have hmem : ∀ (l1 l2 : List (List (List Nat))),
      (∀ u ∈ l1, reg2 d1 d2 u = true) → (∀ v ∈ l2, reg2 d1 d2 v = true) →
      ∀ z ∈ add3N l1 l2, reg2 d1 d2 z = true := by
    intro l1; induction l1 with
    | nil => intro l2 _ _ z hz; cases hz
    | cons u us ih =>
      intro l2 h1 h2 z hz
      cases l2 with
      | nil => cases hz
      | cons v vs =>
        rcases List.mem_cons.mp hz with rfl | ht
        · exact reg2_add2N (h1 u (List.mem_cons_self ..)) (h2 v (List.mem_cons_self ..))
        · exact ih vs (fun x hx => h1 x (List.mem_cons_of_mem u hx)) (fun x hx => h2 x (List.mem_cons_of_mem v hx)) z ht
  exact hmem a b ha.2 hb.2 x hx

private theorem reg1_replicate (d : Nat) : reg1 d (List.replicate d 0) = true := by
  rw [reg1_iff, List.length_replicate]

private theorem reg2_replicate (d0 d1 : Nat) :
    reg2 d0 d1 (List.replicate d0 (List.replicate d1 0)) = true := by
  rw [reg2_iff]; refine ⟨List.length_replicate, fun x hx => ?_⟩
  rw [List.mem_replicate] at hx; rw [hx.2]; exact reg1_replicate d1

private theorem reg3_replicate (d0 d1 d2 : Nat) :
    reg3 d0 d1 d2 (List.replicate d0 (List.replicate d1 (List.replicate d2 0))) = true := by
  rw [reg3_iff]; refine ⟨List.length_replicate, fun x hx => ?_⟩
  rw [List.mem_replicate] at hx; rw [hx.2]; exact reg2_replicate d1 d2

private theorem reg1_pref1N {d0 : Nat} {xs : List Nat} (h : reg1 d0 xs = true) :
    reg1 (d0 + 1) (pref1N xs) = true := by
  rw [reg1_iff] at h ⊢; unfold pref1N; rw [pref1_length, h]

private theorem reg2_pref2N {d0 d1 : Nat} {g : List (List Nat)} (h : reg2 d0 d1 g = true) :
    reg2 (d0 + 1) (d1 + 1) (pref2N d1 g) = true := by
  rw [reg2_iff] at h ⊢; unfold pref2N
  refine ⟨by rw [pref1_length, List.length_map, h.1], pref1_all (fun x => reg1 (d1 + 1) x = true) _ add1N
    (reg1_replicate (d1 + 1)) (fun _ _ ha hb => reg1_add1N ha hb) _ (fun y hy => ?_)⟩
  rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
  exact reg1_pref1N (h.2 x hx)

private theorem reg3_pref3N {d0 d1 d2 : Nat} {g : List (List (List Nat))} (h : reg3 d0 d1 d2 g = true) :
    reg3 (d0 + 1) (d1 + 1) (d2 + 1) (pref3N d1 d2 g) = true := by
  rw [reg3_iff] at h ⊢; unfold pref3N
  refine ⟨by rw [pref1_length, List.length_map, h.1], pref1_all (fun x => reg2 (d1 + 1) (d2 + 1) x = true) _ add2N
    (reg2_replicate (d1 + 1) (d2 + 1)) (fun _ _ ha hb => reg2_add2N ha hb) _ (fun y hy => ?_)⟩
  rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
  exact reg2_pref2N (h.2 x hx)

private theorem listGetN_pref1N {xs : List Nat} {r : Nat} (hr : r ≤ xs.length) :
    listGetN (pref1N xs) r = ∑ i ∈ Finset.range r, listGetN xs i := by
  have h := pref1_proj (fun _ => True) 0 (· + ·) id trivial rfl (fun _ _ _ _ => ⟨trivial, rfl⟩)
    xs (fun _ _ => trivial) r hr
  simpa [pref1N, listGetN_eq_listGet] using h

private theorem listGet2_pref2N {d0 d1 : Nat} {g : List (List Nat)} (hg : reg2 d0 d1 g = true)
    {r0 r1 : Nat} (hr0 : r0 ≤ d0) (hr1 : r1 ≤ d1) :
    listGetN (listGet [] (pref2N d1 g) r0) r1 =
      ∑ i0 ∈ Finset.range r0, ∑ i1 ∈ Finset.range r1, listGetN (listGet [] g i0) i1 := by
  rw [reg2_iff] at hg
  have hzero : listGetN (List.replicate (d1 + 1) 0) r1 = 0 := listGetN_replicate 0 (d1 + 1) (by omega)
  have hadd : ∀ a b : List Nat, reg1 (d1 + 1) a = true → reg1 (d1 + 1) b = true →
      reg1 (d1 + 1) (add1N a b) = true ∧ listGetN (add1N a b) r1 = listGetN a r1 + listGetN b r1 := by
    intro a b ha hb
    refine ⟨reg1_add1N ha hb, ?_⟩
    rw [reg1_iff] at ha hb
    simpa only [add1N, listGetN_eq_listGet] using listGet_zipWith2 0 (· + ·) a b (by omega) (by omega)
  have hxs : ∀ y ∈ g.map pref1N, reg1 (d1 + 1) y = true := by
    intro y hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact reg1_pref1N (hg.2 x hx)
  have hp := pref1_proj (fun a => reg1 (d1 + 1) a = true) (List.replicate (d1 + 1) 0) add1N
    (fun a => listGetN a r1) (reg1_replicate (d1 + 1)) hzero hadd (g.map pref1N) hxs r0 (by rw [List.length_map, hg.1]; exact hr0)
  have hdef : listGet [] (pref2N d1 g) r0 = listGet (List.replicate (d1 + 1) 0) (pref2N d1 g) r0 := by
    have hlt : r0 < (pref2N d1 g).length := by unfold pref2N; rw [pref1_length, List.length_map, hg.1]; omega
    have hgen : ∀ {α : Type} (d1 d2 : α) (l : List α) (k : Nat), k < l.length → listGet d1 l k = listGet d2 l k := by
      intro α d1 d2 l; induction l with
      | nil => intro k hk; simp at hk
      | cons a as ih => intro k hk; cases k with | zero => rfl | succ k' => exact ih k' (Nat.lt_of_succ_lt_succ hk)
    exact hgen [] _ _ r0 hlt
  rw [hdef]; unfold pref2N at hp ⊢; rw [hp]
  refine Finset.sum_congr rfl fun i0 hi0 => ?_
  have hi0' : i0 < g.length := by rw [hg.1]; exact lt_of_lt_of_le (Finset.mem_range.mp hi0) hr0
  rw [listGet_map [] (List.replicate (d1 + 1) 0) pref1N g hi0']
  have hlen : (listGet [] g i0).length = d1 := (reg1_iff d1 _).mp (hg.2 _ (listGet_mem [] g hi0'))
  exact listGetN_pref1N (by omega)

private theorem getGrid3_pref3N {d0 d1 d2 : Nat} {g : List (List (List Nat))} (hg : reg3 d0 d1 d2 g = true)
    {r0 r1 r2 : Nat} (hr0 : r0 ≤ d0) (hr1 : r1 ≤ d1) (hr2 : r2 ≤ d2) :
    getGrid3 (pref3N d1 d2 g) r0 r1 r2 =
      ∑ i0 ∈ Finset.range r0, ∑ i1 ∈ Finset.range r1, ∑ i2 ∈ Finset.range r2, getGrid3 g i0 i1 i2 := by
  rw [reg3_iff] at hg
  let zero := List.replicate (d1 + 1) (List.replicate (d2 + 1) 0)
  have hzero : listGetN (listGet [] zero r1) r2 = 0 := by
    rw [listGet_replicate [] _ (d1 + 1) (by omega), listGetN_replicate 0 (d2 + 1) (by omega)]
  have hadd : ∀ a b : List (List Nat), reg2 (d1 + 1) (d2 + 1) a = true → reg2 (d1 + 1) (d2 + 1) b = true →
      reg2 (d1 + 1) (d2 + 1) (add2N a b) = true ∧
      listGetN (listGet [] (add2N a b) r1) r2 = listGetN (listGet [] a r1) r2 + listGetN (listGet [] b r1) r2 := by
    intro a b ha hb
    refine ⟨reg2_add2N ha hb, ?_⟩
    rw [reg2_iff] at ha hb
    rw [show add2N a b = zipWith2 add1N a b from rfl, listGet_zipWith2 [] add1N a b (by omega) (by omega)]
    have ha1 := (reg1_iff _ _).mp (ha.2 _ (listGet_mem [] a (i := r1) (by omega)))
    have hb1 := (reg1_iff _ _).mp (hb.2 _ (listGet_mem [] b (i := r1) (by omega)))
    simpa only [add1N, listGetN_eq_listGet] using listGet_zipWith2 0 (· + ·) _ _ (by omega) (by omega)
  have hxs : ∀ y ∈ g.map (pref2N d2), reg2 (d1 + 1) (d2 + 1) y = true := by
    intro y hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact reg2_pref2N (hg.2 x hx)
  have hp := pref1_proj (fun a => reg2 (d1 + 1) (d2 + 1) a = true) zero add2N
    (fun a => listGetN (listGet [] a r1) r2) (reg2_replicate (d1 + 1) (d2 + 1)) hzero hadd
    (g.map (pref2N d2)) hxs r0 (by rw [List.length_map, hg.1]; exact hr0)
  have hdef : listGet [] (pref3N d1 d2 g) r0 = listGet zero (pref3N d1 d2 g) r0 := by
    have hlt : r0 < (pref3N d1 d2 g).length := by unfold pref3N; rw [pref1_length, List.length_map, hg.1]; omega
    have hgen : ∀ {α : Type} (d1 d2 : α) (l : List α) (k : Nat), k < l.length → listGet d1 l k = listGet d2 l k := by
      intro α d1 d2 l; induction l with
      | nil => intro k hk; simp at hk
      | cons a as ih => intro k hk; cases k with | zero => rfl | succ k' => exact ih k' (Nat.lt_of_succ_lt_succ hk)
    exact hgen [] zero _ r0 hlt
  unfold getGrid3; rw [hdef]; unfold pref3N at hp ⊢; rw [hp]
  refine Finset.sum_congr rfl fun i0 hi0 => ?_
  have hi0' : i0 < g.length := by rw [hg.1]; exact lt_of_lt_of_le (Finset.mem_range.mp hi0) hr0
  rw [listGet_map [] zero (pref2N d2) g hi0']
  exact listGet2_pref2N (hg.2 _ (listGet_mem [] g hi0')) hr1 hr2

private theorem getGrid4_pref4N {d0 d1 d2 d3 : Nat} {g : List (List (List (List Nat)))}
    (hg : reg4 d0 d1 d2 d3 g = true)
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
      reg3 (d1 + 1) (d2 + 1) (d3 + 1) a = true → reg3 (d1 + 1) (d2 + 1) (d3 + 1) b = true →
      reg3 (d1 + 1) (d2 + 1) (d3 + 1) (add3N a b) = true ∧
      getGrid3 (add3N a b) r1 r2 r3 = getGrid3 a r1 r2 r3 + getGrid3 b r1 r2 r3 := by
    intro a b ha hb
    refine ⟨reg3_add3N ha hb, ?_⟩
    rw [reg3_iff] at ha hb
    unfold getGrid3
    rw [show add3N a b = zipWith2 add2N a b from rfl, listGet_zipWith2 [] add2N a b (by omega) (by omega)]
    have ha2 := (reg2_iff _ _ _).mp (ha.2 _ (listGet_mem [] a (i := r1) (by omega)))
    have hb2 := (reg2_iff _ _ _).mp (hb.2 _ (listGet_mem [] b (i := r1) (by omega)))
    rw [show add2N _ _ = zipWith2 add1N _ _ from rfl, listGet_zipWith2 [] add1N _ _ (by omega) (by omega)]
    have ha1 := (reg1_iff _ _).mp (ha2.2 _ (listGet_mem [] _ (i := r2) (by omega)))
    have hb1 := (reg1_iff _ _).mp (hb2.2 _ (listGet_mem [] _ (i := r2) (by omega)))
    simpa only [add1N, listGetN_eq_listGet] using listGet_zipWith2 0 (· + ·) _ _ (by omega) (by omega)
  have hxs : ∀ y ∈ g.map (pref3N d2 d3), reg3 (d1 + 1) (d2 + 1) (d3 + 1) y = true := by
    intro y hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact reg3_pref3N (hg.2 x hx)
  have hp := pref1_proj (fun a => reg3 (d1 + 1) (d2 + 1) (d3 + 1) a = true) zero add3N
    (fun a => getGrid3 a r1 r2 r3) (reg3_replicate (d1 + 1) (d2 + 1) (d3 + 1)) hzero hadd
    (g.map (pref3N d2 d3)) hxs r0 (by rw [List.length_map, hg.1]; exact hr0)
  have hdef : listGet [] (pref4N d1 d2 d3 g) r0 = listGet zero (pref4N d1 d2 d3 g) r0 := by
    have hlt : r0 < (pref4N d1 d2 d3 g).length := by unfold pref4N; rw [pref1_length, List.length_map, hg.1]; omega
    have hgen : ∀ {α : Type} (d1 d2 : α) (l : List α) (k : Nat), k < l.length → listGet d1 l k = listGet d2 l k := by
      intro α d1 d2 l; induction l with
      | nil => intro k hk; simp at hk
      | cons a as ih => intro k hk; cases k with | zero => rfl | succ k' => exact ih k' (Nat.lt_of_succ_lt_succ hk)
    exact hgen [] zero _ r0 hlt
  unfold getGrid4; rw [hdef]; unfold pref4N at hp ⊢; rw [hp]
  refine Finset.sum_congr rfl fun i0 hi0 => ?_
  have hi0' : i0 < g.length := by rw [hg.1]; exact lt_of_lt_of_le (Finset.mem_range.mp hi0) hr0
  rw [listGet_map [] zero (pref3N d2 d3) g hi0']
  exact getGrid3_pref3N (hg.2 _ (listGet_mem [] g hi0')) hr1 hr2 hr3

private theorem eq_of_sum_range_eq {n : Nat} {f g : Nat → Nat}
    (h : ∀ r ≤ n, ∑ i ∈ Finset.range r, f i = ∑ i ∈ Finset.range r, g i) :
    ∀ i < n, f i = g i := by
  intro i hi
  have h1 := h i (by omega)
  have h2 := h (i + 1) (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, h1] at h2
  exact Nat.add_left_cancel h2

private theorem eq_of_sum3_eq {d0 d1 d2 : Nat} {f g : Nat → Nat → Nat → Nat}
    (h : ∀ r0 ≤ d0, ∀ r1 ≤ d1, ∀ r2 ≤ d2,
      (∑ i0 ∈ Finset.range r0, ∑ i1 ∈ Finset.range r1, ∑ i2 ∈ Finset.range r2, f i0 i1 i2) =
      (∑ i0 ∈ Finset.range r0, ∑ i1 ∈ Finset.range r1, ∑ i2 ∈ Finset.range r2, g i0 i1 i2)) :
    ∀ i0 < d0, ∀ i1 < d1, ∀ i2 < d2, f i0 i1 i2 = g i0 i1 i2 := by
  intro i0 hi0 i1 hi1 i2 hi2
  have h0 : ∀ r1 ≤ d1, ∀ r2 ≤ d2,
      (∑ j1 ∈ Finset.range r1, ∑ j2 ∈ Finset.range r2, f i0 j1 j2) =
      (∑ j1 ∈ Finset.range r1, ∑ j2 ∈ Finset.range r2, g i0 j1 j2) :=
    fun r1 hr1 r2 hr2 => eq_of_sum_range_eq (fun r0 hr0 => h r0 hr0 r1 hr1 r2 hr2) i0 hi0
  have h1 : ∀ r2 ≤ d2,
      (∑ j2 ∈ Finset.range r2, f i0 i1 j2) = (∑ j2 ∈ Finset.range r2, g i0 i1 j2) :=
    fun r2 hr2 => eq_of_sum_range_eq (fun r1 hr1 => h0 r1 hr1 r2 hr2) i1 hi1
  exact eq_of_sum_range_eq h1 i2 hi2

private theorem eq_of_sum4_eq {d0 d1 d2 d3 : Nat} {f g : Nat → Nat → Nat → Nat → Nat}
    (h : ∀ r0 ≤ d0, ∀ r1 ≤ d1, ∀ r2 ≤ d2, ∀ r3 ≤ d3,
      (∑ i0 ∈ Finset.range r0, ∑ i1 ∈ Finset.range r1, ∑ i2 ∈ Finset.range r2, ∑ i3 ∈ Finset.range r3, f i0 i1 i2 i3) =
      (∑ i0 ∈ Finset.range r0, ∑ i1 ∈ Finset.range r1, ∑ i2 ∈ Finset.range r2, ∑ i3 ∈ Finset.range r3, g i0 i1 i2 i3)) :
    ∀ i0 < d0, ∀ i1 < d1, ∀ i2 < d2, ∀ i3 < d3, f i0 i1 i2 i3 = g i0 i1 i2 i3 := by
  intro i0 hi0 i1 hi1 i2 hi2 i3 hi3
  have h0 : ∀ r1 ≤ d1, ∀ r2 ≤ d2, ∀ r3 ≤ d3,
      (∑ j1 ∈ Finset.range r1, ∑ j2 ∈ Finset.range r2, ∑ j3 ∈ Finset.range r3, f i0 j1 j2 j3) =
      (∑ j1 ∈ Finset.range r1, ∑ j2 ∈ Finset.range r2, ∑ j3 ∈ Finset.range r3, g i0 j1 j2 j3) :=
    fun r1 hr1 r2 hr2 r3 hr3 => eq_of_sum_range_eq (fun r0 hr0 => h r0 hr0 r1 hr1 r2 hr2 r3 hr3) i0 hi0
  exact eq_of_sum3_eq h0 i1 hi1 i2 hi2 i3 hi3

private theorem reg4_indGrid4 (c0 c1 c2 c3 E : Nat) :
    reg4 (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) (indGrid4 c0 c1 c2 c3 E) = true := by
  unfold indGrid4
  rw [reg4_iff]; refine ⟨by simp, fun x hx => ?_⟩
  rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
  rw [reg3_iff]; refine ⟨by simp, fun y hy => ?_⟩
  rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
  rw [reg2_iff]; refine ⟨by simp, fun z hz => ?_⟩
  rcases List.mem_map.mp hz with ⟨c, _, rfl⟩
  rw [reg1_iff]; simp

private theorem getGrid4_indGrid4 {c0 c1 c2 c3 E i0 i1 i2 i3 : Nat}
    (h0 : i0 ≤ c0) (h1 : i1 ≤ c1) (h2 : i2 ≤ c2) (h3 : i3 ≤ c3) :
    getGrid4 (indGrid4 c0 c1 c2 c3 E) i0 i1 i2 i3 = if i0 + i1 + i2 + i3 = E then 1 else 0 := by
  unfold getGrid4 getGrid3 indGrid4
  rw [listGet_map_range [] (c0 + 1) _ (by omega),
      listGet_map_range [] (c1 + 1) _ (by omega),
      listGet_map_range [] (c2 + 1) _ (by omega),
      listGetN_map_range (c3 + 1) _ (by omega)]

private theorem getGrid4_sqGrid4 {d0 d1 d2 d3 : Nat} {p : List (List (List (List Nat)))}
    (hp : reg4 d0 d1 d2 d3 p = true) {r0 r1 r2 r3 : Nat}
    (h0 : r0 < d0) (h1 : r1 < d1) (h2 : r2 < d2) (h3 : r3 < d3) :
    getGrid4 (sqGrid4 p) r0 r1 r2 r3 = (getGrid4 p r0 r1 r2 r3) * (getGrid4 p r0 r1 r2 r3) := by
  rw [reg4_iff] at hp
  have h3p := (reg3_iff _ _ _ _).mp (hp.2 _ (listGet_mem [] p (i := r0) (by omega)))
  have h2p := (reg2_iff _ _ _).mp (h3p.2 _ (listGet_mem [] _ (i := r1) (by omega)))
  have h1p := (reg1_iff _ _).mp (h2p.2 _ (listGet_mem [] _ (i := r2) (by omega)))
  unfold sqGrid4 getGrid4 getGrid3
  rw [listGet_map [] [] _ p (by omega), listGet_map [] [] _ _ (by omega),
      listGet_map [] [] _ _ (by omega), listGetN_map 0 _ _ (by omega), listGetN_eq_listGet]

/-! ### 3. Row-Hoisted 3D-Tetrahedron `sumGrid4AB` Exactness -/

private theorem listGetN_zipAddN (a b : List Nat) (k : Nat) :
    listGetN (zipAddN a b) k = listGetN a k + listGetN b k := by
  induction a generalizing b k with
  | nil => simp [zipAddN, listGetN]
  | cons x xs ih =>
    cases b with
    | nil => simp [zipAddN, listGetN]
    | cons y ys =>
      cases k with
      | zero => rfl
      | succ k' => exact ih ys k'

private theorem listGet2_zipAdd2 (a b : List (List Nat)) (j k : Nat) :
    listGetN (listGet [] (zipAdd2 a b) j) k =
      listGetN (listGet [] a j) k + listGetN (listGet [] b j) k := by
  induction a generalizing b j with
  | nil => simp [zipAdd2, listGet, listGetN]
  | cons x xs ih =>
    cases b with
    | nil => simp [zipAdd2, listGet, listGetN]
    | cons y ys =>
      cases j with
      | zero => exact listGetN_zipAddN x y k
      | succ j' => exact ih ys j'

private theorem getGrid3_zipAdd3 (a b : List (List (List Nat))) (i j k : Nat) :
    getGrid3 (zipAdd3 a b) i j k = getGrid3 a i j k + getGrid3 b i j k := by
  induction a generalizing b i with
  | nil => simp [zipAdd3, getGrid3, listGet, listGetN]
  | cons x xs ih =>
    cases b with
    | nil => simp [zipAdd3, getGrid3, listGet, listGetN]
    | cons y ys =>
      cases i with
      | zero => exact listGet2_zipAdd2 x y j k
      | succ i' => exact ih ys i'

private theorem foldl_zipAddN_get (xs : List (List Nat)) (init : List Nat) (k : Nat) :
    listGetN (xs.foldl zipAddN init) k =
      listGetN init k + ∑ i ∈ Finset.range xs.length, listGetN (listGet [] xs i) k := by
  induction xs generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.length_cons, Finset.sum_range_succ']
    rw [ih, listGetN_zipAddN]; simp only [listGet]; omega

private theorem foldl_zipAdd2_get (xs : List (List (List Nat))) (init : List (List Nat)) (j k : Nat) :
    listGetN (listGet [] (xs.foldl zipAdd2 init) j) k =
      listGetN (listGet [] init j) k + ∑ i ∈ Finset.range xs.length, listGetN (listGet [] (listGet [] xs i) j) k := by
  induction xs generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.length_cons, Finset.sum_range_succ']
    rw [ih, listGet2_zipAdd2]; simp only [listGet]; omega

private theorem foldl_zipAdd3_get (xs : List (List (List (List Nat)))) (init : List (List (List Nat))) (i j k : Nat) :
    getGrid3 (xs.foldl zipAdd3 init) i j k =
      getGrid3 init i j k + ∑ t ∈ Finset.range xs.length, getGrid4 xs t i j k := by
  induction xs generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.length_cons, Finset.sum_range_succ']
    rw [ih, getGrid3_zipAdd3]; simp only [getGrid4, listGet]; omega

private theorem reg2_zipAdd2_le {d1 d2 : Nat} {a b : List (List Nat)}
    (ha : reg2 d1 d2 a = true) (hb : reg2 d1 d2 b = true) : reg2 d1 d2 (zipAdd2 a b) = true := by
  rw [reg2_iff] at ha hb ⊢
  have haux : ∀ (u v : List (List Nat)), u.length = v.length →
      (∀ x ∈ u, reg1 d2 x = true) → (∀ y ∈ v, reg1 d2 y = true) →
      (zipAdd2 u v).length = u.length ∧ ∀ z ∈ zipAdd2 u v, reg1 d2 z = true := by
    intro u; induction u with
    | nil => intro v hlen _ _; cases v with | nil => simp [zipAdd2] | cons _ _ => simp at hlen
    | cons x xs ih =>
      intro v hlen hu hv; cases v with
      | nil => simp at hlen
      | cons y ys =>
        have hih := ih ys (by simp at hlen; exact hlen) (fun a ha => hu a (List.mem_cons_of_mem x ha))
          (fun b hb => hv b (List.mem_cons_of_mem y hb))
        have hxy : reg1 d2 (zipAddN x y) = true := by
          have hx := (reg1_iff d2 x).mp (hu x (List.mem_cons_self ..))
          have hy := (reg1_iff d2 y).mp (hv y (List.mem_cons_self ..))
          have hzl : ∀ (p q : List Nat), p.length = q.length → (zipAddN p q).length = p.length := by
            intro p; induction p with
            | nil => intro q h; cases q <;> simp_all [zipAddN]
            | cons _ _ ihp => intro q h; cases q with | nil => simp at h | cons _ _ => simp [zipAddN, ihp _ (by simp at h; exact h)]
          rw [reg1_iff, hzl x y (by omega), hx]
        refine ⟨by simp [zipAdd2, hih.1], fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | ht
        · exact hxy
        · exact hih.2 z ht
  have hr := haux a b (by omega) ha.2 hb.2
  exact ⟨hr.1.trans ha.1, hr.2⟩

private theorem reg3_zipAdd3_le {d1 d2 d3 : Nat} {a b : List (List (List Nat))}
    (ha : reg3 d1 d2 d3 a = true) (hb : reg3 d1 d2 d3 b = true) : reg3 d1 d2 d3 (zipAdd3 a b) = true := by
  rw [reg3_iff] at ha hb ⊢
  have haux : ∀ (u v : List (List (List Nat))), u.length = v.length →
      (∀ x ∈ u, reg2 d2 d3 x = true) → (∀ y ∈ v, reg2 d2 d3 y = true) →
      (zipAdd3 u v).length = u.length ∧ ∀ z ∈ zipAdd3 u v, reg2 d2 d3 z = true := by
    intro u; induction u with
    | nil => intro v hlen _ _; cases v with | nil => simp [zipAdd3] | cons _ _ => simp at hlen
    | cons x xs ih =>
      intro v hlen hu hv; cases v with
      | nil => simp at hlen
      | cons y ys =>
        have hih := ih ys (by simp at hlen; exact hlen) (fun a ha => hu a (List.mem_cons_of_mem x ha))
          (fun b hb => hv b (List.mem_cons_of_mem y hb))
        have hxy := reg2_zipAdd2_le (hu x (List.mem_cons_self ..)) (hv y (List.mem_cons_self ..))
        refine ⟨by simp [zipAdd3, hih.1], fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | ht
        · exact hxy
        · exact hih.2 z ht
  have hr := haux a b (by omega) ha.2 hb.2
  exact ⟨hr.1.trans ha.1, hr.2⟩

private theorem list_sum_eq_finset_range (xs : List Nat) :
    xs.sum = ∑ i ∈ Finset.range xs.length, listGetN xs i := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.sum_cons, List.length_cons, Finset.sum_range_succ', ih, listGetN]; omega

private theorem listGetN_pows7 (x : Nat) {o : Nat} (ho : o < 7) : listGetN (pows7 x) o = x ^ o := by
  interval_cases o <;> simp [pows7, listGetN] <;> ring

private theorem addScaled7_spec (w x : Nat) (acc : List Nat) (hlen : acc.length = 7) :
    (addScaled7 w x acc).length = 7 ∧
    ∀ v < 7, listGetN (addScaled7 w x acc) v = listGetN acc v + w * x ^ v := by
  rcases acc with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  refine ⟨rfl, fun v hv => ?_⟩
  interval_cases v <;> simp [addScaled7, listGetN] <;> ring

private theorem sumRowA_spec (ws as acc : List Nat) (hlen : acc.length = 7) (hle : ws.length ≤ as.length) :
    (sumRowA ws as acc).length = 7 ∧
    ∀ v < 7, listGetN (sumRowA ws as acc) v =
      listGetN acc v + ∑ i ∈ Finset.range ws.length, listGetN ws i * (listGetN as i) ^ v := by
  induction ws generalizing as acc with
  | nil => simp [sumRowA, hlen]
  | cons w ws ih =>
    cases as with
    | nil => simp at hle
    | cons a as =>
      simp only [List.length_cons] at hle ⊢
      have hstep : (if w = 0 then acc else addScaled7 w a acc).length = 7 ∧
          ∀ v < 7, listGetN (if w = 0 then acc else addScaled7 w a acc) v = listGetN acc v + w * a ^ v := by
        by_cases hw : w = 0
        · subst hw; simp [hlen]
        · simpa [hw] using addScaled7_spec w a acc hlen
      have hih := ih as (if w = 0 then acc else addScaled7 w a acc) hstep.1 (by omega)
      refine ⟨hih.1, fun v hv => ?_⟩
      simp only [sumRowA]
      rw [hih.2 v hv, hstep.2 v hv, Finset.sum_range_succ']
      simp only [listGetN]; omega

private def isTriK (k : Nat) (m : List (List Nat)) : Prop :=
  m.length = k ∧ ∀ bo < k, (listGet [] m bo).length = k - bo

private def isTet7 (t : List (List (List Nat))) : Prop :=
  t.length = 7 ∧ ∀ v < 7, isTriK (7 - v) (listGet [] t v)

private theorem zeroTet7_spec :
    isTet7 zeroTet7 ∧ ∀ v bo op, v + bo + op ≤ 6 →
      listGetN (listGet [] (listGet [] zeroTet7 v) bo) op = 0 := by
  refine ⟨⟨by simp [zeroTet7], fun v hv => ⟨?_, fun bo hbo => ?_⟩⟩, fun v bo op hsum => ?_⟩
  · unfold zeroTet7; rw [listGet_map_range [] 7 _ hv]; simp
  · unfold zeroTet7
    rw [listGet_map_range [] 7 _ hv, listGet_map_range [] (7 - v) _ hbo, List.length_replicate]
  · unfold zeroTet7
    rw [listGet_map_range [] 7 _ (by omega), listGet_map_range [] (7 - v) _ (by omega),
        listGetN_replicate 0 (7 - v - bo) (by omega)]

private theorem addRowAB_spec (c : Nat) (r ps : List Nat) (hle : r.length ≤ ps.length) :
    (addRowAB c r ps).length = r.length ∧
    ∀ o < r.length, listGetN (addRowAB c r ps) o = listGetN r o + c * listGetN ps o := by
  induction r generalizing ps with
  | nil => cases ps <;> simp [addRowAB]
  | cons a as ih =>
    cases ps with
    | nil => simp at hle
    | cons p ps =>
      simp only [List.length_cons] at hle ⊢
      have hih := ih ps (by omega)
      refine ⟨by simp [addRowAB, hih.1], fun o ho => ?_⟩
      cases o with
      | zero => rfl
      | succ o' => exact hih.2 o' (Nat.lt_of_succ_lt_succ ho)

private theorem addMatZeroPD_spec {k : Nat} (hk : 1 ≤ k) (c : Nat) (m : List (List Nat))
    (hm : isTriK k m) :
    isTriK k (addMatZeroPD c m) ∧
    ∀ bo op, bo + op < k →
      listGetN (listGet [] (addMatZeroPD c m) bo) op =
        listGetN (listGet [] m bo) op + c * 0 ^ bo * 0 ^ op := by
  rcases hm with ⟨hlen, hrows⟩
  cases m with
  | nil => simp at hlen; omega
  | cons r rs =>
    cases r with
    | nil => have := hrows 0 (by omega); simp [listGet] at this; omega
    | cons h t =>
      refine ⟨⟨by simpa [addMatZeroPD] using hlen, fun bo hbo => ?_⟩, fun bo op hsum => ?_⟩
      · cases bo with
        | zero => simpa [addMatZeroPD, listGet] using hrows 0 (by omega)
        | succ bo' => simpa [addMatZeroPD, listGet] using hrows (bo' + 1) hbo
      · cases bo with
        | zero =>
          cases op with
          | zero => simp [addMatZeroPD, listGet, listGetN]
          | succ op' => simp [addMatZeroPD, listGet, listGetN, zero_pow (Nat.succ_ne_zero op')]
        | succ bo' =>
          simp [addMatZeroPD, listGet, zero_pow (Nat.succ_ne_zero bo')]

private theorem addMatZeroP_spec {k : Nat} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (c d14 : Nat)
    (m : List (List Nat)) (hm : isTriK k m) :
    isTriK k (addMatZeroP c (pows7 d14) m) ∧
    ∀ bo op, bo + op < k →
      listGetN (listGet [] (addMatZeroP c (pows7 d14) m) bo) op =
        listGetN (listGet [] m bo) op + c * 0 ^ bo * d14 ^ op := by
  rcases hm with ⟨hlen, hrows⟩
  cases m with
  | nil => simp at hlen; omega
  | cons r rs =>
    have hrlen : r.length = k := by simpa [listGet] using hrows 0 (by omega)
    have hrle : r.length ≤ (pows7 d14).length := by simp [pows7, hrlen]; omega
    have hrsp := addRowAB_spec c r (pows7 d14) hrle
    refine ⟨⟨by simpa [addMatZeroP] using hlen, fun bo hbo => ?_⟩, fun bo op hsum => ?_⟩
    · cases bo with
      | zero => simpa [addMatZeroP, listGet, hrlen] using hrsp.1
      | succ bo' => simpa [addMatZeroP, listGet] using hrows (bo' + 1) hbo
    · cases bo with
      | zero =>
        simp only [addMatZeroP, listGet, pow_zero, mul_one]
        rw [hrsp.2 op (by omega), listGetN_pows7 d14 (by omega)]
      | succ bo' =>
        simp [addMatZeroP, listGet, zero_pow (Nat.succ_ne_zero bo')]

private theorem addMatPZeroD_spec (c : Nat) (pbps : List Nat) (m : List (List Nat))
    (hpb : m.length ≤ pbps.length) (hne : ∀ bo < m.length, 1 ≤ (listGet [] m bo).length) :
    (addMatPZeroD c pbps m).length = m.length ∧
    (∀ bo < m.length, (listGet [] (addMatPZeroD c pbps m) bo).length = (listGet [] m bo).length) ∧
    (∀ bo < m.length, ∀ op < (listGet [] m bo).length,
      listGetN (listGet [] (addMatPZeroD c pbps m) bo) op =
        listGetN (listGet [] m bo) op + c * listGetN pbps bo * 0 ^ op) := by
  induction m generalizing pbps with
  | nil =>
    cases pbps <;> simp [addMatPZeroD]
  | cons r rs ih =>
    cases pbps with
    | nil => simp at hpb
    | cons bp bps =>
      cases r with
      | nil => have := hne 0 (Nat.zero_lt_succ _); simp [listGet] at this
      | cons h t =>
        simp only [List.length_cons] at hpb ⊢
        have hih := ih bps (by omega) (fun bo hbo => hne (bo + 1) (Nat.succ_lt_succ hbo))
        refine ⟨by simp [addMatPZeroD, hih.1], fun bo hbo => ?_, fun bo hbo op hop => ?_⟩
        · cases bo with
          | zero => simp [addMatPZeroD, listGet]
          | succ bo' => exact hih.2.1 bo' (Nat.lt_of_succ_lt_succ hbo)
        · cases bo with
          | zero =>
            cases op with
            | zero => simp [addMatPZeroD, listGet, listGetN]
            | succ op' => simp [addMatPZeroD, listGet, listGetN, zero_pow (Nat.succ_ne_zero op')]
          | succ bo' => exact hih.2.2 bo' (Nat.lt_of_succ_lt_succ hbo) op hop

private theorem addMatP_spec (c : Nat) (d14ps pbps : List Nat) (m : List (List Nat))
    (hpb : m.length ≤ pbps.length) (hd14 : ∀ bo < m.length, (listGet [] m bo).length ≤ d14ps.length) :
    (addMatP c d14ps pbps m).length = m.length ∧
    (∀ bo < m.length, (listGet [] (addMatP c d14ps pbps m) bo).length = (listGet [] m bo).length) ∧
    (∀ bo < m.length, ∀ op < (listGet [] m bo).length,
      listGetN (listGet [] (addMatP c d14ps pbps m) bo) op =
        listGetN (listGet [] m bo) op + c * listGetN pbps bo * listGetN d14ps op) := by
  induction m generalizing pbps with
  | nil =>
    cases pbps <;> simp [addMatP]
  | cons r rs ih =>
    cases pbps with
    | nil => simp at hpb
    | cons bp bps =>
      simp only [List.length_cons] at hpb ⊢
      have hih := ih bps (by omega) (fun bo hbo => hd14 (bo + 1) (Nat.succ_lt_succ hbo))
      have hrsp := addRowAB_spec (c * bp) r d14ps (by simpa [listGet] using hd14 0 (Nat.zero_lt_succ _))
      refine ⟨by simp [addMatP, hih.1], fun bo hbo => ?_, fun bo hbo op hop => ?_⟩
      · cases bo with
        | zero => simpa [addMatP, listGet] using hrsp.1
        | succ bo' => exact hih.2.1 bo' (Nat.lt_of_succ_lt_succ hbo)
      · cases bo with
        | zero =>
          simp only [addMatP, listGet, listGetN]
          exact hrsp.2 op hop
        | succ bo' => exact hih.2.2 bo' (Nat.lt_of_succ_lt_succ hbo) op hop

private theorem addVecToTet_spec (sv : List Nat) (pb d14 : Nat) (acc : List (List (List Nat)))
    (hsv : sv.length = 7) (hacc : isTet7 acc) :
    isTet7 (addVecToTet sv pb d14 acc) ∧
    ∀ v bo op, v + bo + op ≤ 6 →
      listGetN (listGet [] (listGet [] (addVecToTet sv pb d14 acc) v) bo) op =
        listGetN (listGet [] (listGet [] acc v) bo) op + listGetN sv v * pb ^ bo * d14 ^ op := by
  have hloop : ∀ (f : Nat → List (List Nat) → List (List Nat))
      (g : List Nat → List (List (List Nat)) → List (List (List Nat)))
      (hg_nil : ∀ ms, g [] ms = ms)
      (hg_cons : ∀ s ss m ms, g (s :: ss) (m :: ms) = (if s = 0 then m else f s m) :: g ss ms)
      (hf : ∀ k, 1 ≤ k → k ≤ 7 → ∀ s m, isTriK k m →
        isTriK k (f s m) ∧ ∀ bo op, bo + op < k →
          listGetN (listGet [] (f s m) bo) op = listGetN (listGet [] m bo) op + s * pb ^ bo * d14 ^ op),
      ∀ (n : Nat) (s : List Nat) (t : List (List (List Nat))),
        n ≤ 7 → s.length = n → t.length = n → (∀ v < n, isTriK (n - v) (listGet [] t v)) →
        (g s t).length = n ∧
        (∀ v < n, isTriK (n - v) (listGet [] (g s t) v)) ∧
        (∀ v bo op, v + bo + op < n →
          listGetN (listGet [] (listGet [] (g s t) v) bo) op =
            listGetN (listGet [] (listGet [] t v) bo) op + listGetN s v * pb ^ bo * d14 ^ op) := by
    intro f g hg_nil hg_cons hf n
    induction n with
    | zero =>
      intro s t _ hs ht _
      cases s with | cons _ _ => simp at hs | nil =>
      cases t with | cons _ _ => simp at ht | nil =>
      refine ⟨by simp [hg_nil], fun v hv => by omega, fun v bo op hsum => by omega⟩
    | succ n ih =>
      intro s t hn hs ht htri
      cases s with | nil => simp at hs | cons a as =>
      cases t with | nil => simp at ht | cons m ms =>
      simp only [List.length_cons] at hs ht
      have htri' : ∀ v < n, isTriK (n - v) (listGet [] ms v) := fun v hv => by
        have h := htri (v + 1) (Nat.succ_lt_succ hv)
        simpa [listGet, Nat.succ_sub_succ] using h
      have hih := ih as ms (by omega) (by omega) (by omega) htri'
      have hm0 : isTriK (n + 1) m := by simpa [listGet] using htri 0 (Nat.zero_lt_succ n)
      have hhead : isTriK (n + 1) (if a = 0 then m else f a m) ∧
          ∀ bo op, bo + op < n + 1 →
            listGetN (listGet [] (if a = 0 then m else f a m) bo) op =
              listGetN (listGet [] m bo) op + a * pb ^ bo * d14 ^ op := by
        by_cases ha : a = 0
        · subst ha; simp [hm0]
        · rw [if_neg ha]; exact hf (n + 1) (by omega) hn a m hm0
      rw [hg_cons]
      refine ⟨by simp [hih.1], fun v hv => ?_, fun v bo op hsum => ?_⟩
      · cases v with
        | zero => simpa [listGet] using hhead.1
        | succ v' => simpa [listGet, Nat.succ_sub_succ] using hih.2.1 v' (Nat.lt_of_succ_lt_succ hv)
      · cases v with
        | zero => simpa [listGet, listGetN] using hhead.2 bo op (by omega)
        | succ v' => simpa [listGet, listGetN] using hih.2.2 v' bo op (by omega)
  unfold addVecToTet
  by_cases hpb : pb = 0
  · subst hpb; rw [if_pos rfl]
    by_cases hd : d14 = 0
    · subst hd; rw [if_pos rfl]
      have hres := hloop addMatZeroPD addTetZeroPD
        (fun _ => rfl) (fun _ _ _ _ => rfl)
        (fun k hk1 _ s m hm => addMatZeroPD_spec hk1 s m hm)
        7 sv acc le_rfl hsv hacc.1 hacc.2
      exact ⟨⟨hres.1, hres.2.1⟩, fun v bo op hsum => hres.2.2 v bo op (by omega)⟩
    · rw [if_neg hd]
      have hres := hloop (fun s m => addMatZeroP s (pows7 d14) m) (addTetZeroP (pows7 d14))
        (fun _ => rfl) (fun _ _ _ _ => rfl)
        (fun k hk1 hk7 s m hm => addMatZeroP_spec hk1 hk7 s d14 m hm)
        7 sv acc le_rfl hsv hacc.1 hacc.2
      exact ⟨⟨hres.1, hres.2.1⟩, fun v bo op hsum => hres.2.2 v bo op (by omega)⟩
  · rw [if_neg hpb]
    by_cases hd : d14 = 0
    · subst hd; rw [if_pos rfl]
      have hres := hloop (fun s m => addMatPZeroD s (pows7 pb) m) (addTetPZeroD (pows7 pb))
        (fun _ => rfl) (fun _ _ _ _ => rfl)
        (fun k _ hk7 s m hm => by
          have hsp := addMatPZeroD_spec s (pows7 pb) m
            (by rw [hm.1]; simp [pows7]; omega)
            (fun bo hbo => by rw [hm.2 bo (by rw [← hm.1]; exact hbo), ← hm.1]; omega)
          refine ⟨⟨hsp.1.trans hm.1, fun bo hbo => (hsp.2.1 bo (by rw [hm.1]; exact hbo)).trans (hm.2 bo hbo)⟩,
            fun bo op hsum => ?_⟩
          have hbo : bo < m.length := by rw [hm.1]; omega
          have hop : op < (listGet [] m bo).length := by rw [hm.2 bo (by omega)]; omega
          rw [hsp.2.2 bo hbo op hop, listGetN_pows7 pb (by omega)])
        7 sv acc le_rfl hsv hacc.1 hacc.2
      exact ⟨⟨hres.1, hres.2.1⟩, fun v bo op hsum => hres.2.2 v bo op (by omega)⟩
    · rw [if_neg hd]
      have hres := hloop (fun s m => addMatP s (pows7 d14) (pows7 pb) m) (addTetP (pows7 pb) (pows7 d14))
        (fun _ => rfl) (fun _ _ _ _ => rfl)
        (fun k _ hk7 s m hm => by
          have hsp := addMatP_spec s (pows7 d14) (pows7 pb) m
            (by rw [hm.1]; simp [pows7]; omega)
            (fun bo hbo => by rw [hm.2 bo (by rw [← hm.1]; exact hbo)]; simp [pows7]; omega)
          refine ⟨⟨hsp.1.trans hm.1, fun bo hbo => (hsp.2.1 bo (by rw [hm.1]; exact hbo)).trans (hm.2 bo hbo)⟩,
            fun bo op hsum => ?_⟩
          have hbo : bo < m.length := by rw [hm.1]; omega
          have hop : op < (listGet [] m bo).length := by rw [hm.2 bo (by omega)]; omega
          rw [hsp.2.2 bo hbo op hop, listGetN_pows7 pb (by omega), listGetN_pows7 d14 (by omega)])
        7 sv acc le_rfl hsv hacc.1 hacc.2
      exact ⟨⟨hres.1, hres.2.1⟩, fun v bo op hsum => hres.2.2 v bo op (by omega)⟩

private def glVecA (pf : List (List (List (List Nat)))) (D0 D1 D2 D3 mask e0 e1 e2 e3 : Nat) : Nat :=
  let m0 := (mask &&& 1) != 0; let m1 := (mask &&& 2) != 0
  let m2 := (mask &&& 4) != 0; let m3 := (mask &&& 8) != 0
  getGrid4 pf (if m0 then e0 else D0) (if m1 then e1 else D1) (if m2 then e2 else D2) (if m3 then e3 else D3)

private def glVecP (pf : List (List (List (List Nat)))) (D0 D1 D2 D3 bd mask e0 e1 e2 : Nat) : Nat :=
  let m0 := (mask &&& 1) != 0; let m1 := (mask &&& 2) != 0
  let m2 := (mask &&& 4) != 0; let m3 := (mask &&& 8) != 0
  match bd with
  | 0 => if m0 then 0 else getGrid4 pf D0 D1 D2 D3
  | 1 => if m1 then 0 else getGrid4 pf (if m0 then e0 else D0) D1 D2 D3
  | 2 => if m2 then 0 else getGrid4 pf (if m0 then e0 else D0) (if m1 then e1 else D1) D2 D3
  | _ => if m3 then 0 else getGrid4 pf (if m0 then e0 else D0) (if m1 then e1 else D1) (if m2 then e2 else D2) D3

private def glVecD14 (pf : List (List (List (List Nat)))) (D0 D1 D2 D3 bd mask e0 e1 e2 : Nat) : Nat :=
  let m0 := (mask &&& 1) != 0; let m1 := (mask &&& 2) != 0
  let m2 := (mask &&& 4) != 0; let m3 := (mask &&& 8) != 0
  let w0 := if bd = 0 then 7 else 8
  let w1 := if bd = 1 then 3 else 4
  let w2 := if bd = 2 then 1 else 2
  let w3 := if bd = 3 then 0 else 1
  w0 * (if m0 then 0 else getGrid4 pf D0 D1 D2 D3) +
  w1 * (if m1 then 0 else getGrid4 pf (if m0 then e0 else D0) D1 D2 D3) +
  w2 * (if m2 then 0 else getGrid4 pf (if m0 then e0 else D0) (if m1 then e1 else D1) D2 D3) +
  w3 * (if m3 then 0 else getGrid4 pf (if m0 then e0 else D0) (if m1 then e1 else D1) (if m2 then e2 else D2) D3)

private theorem sumGrid4ABGo2_spec (D2 D3 bd : Nat) (m2 m3 : Bool) (w3 p0Val : Nat)
    (p1 : List (List Nat)) (hp1 : ∀ i ≤ D2, D3 ≤ (listGet [] p1 i).length)
    (p1Val p2Val d012 : Nat) :
    ∀ (e2 : Nat) (rs : List (List Nat)) (acc : List (List (List Nat))),
      isTet7 acc → (m2 = false → rs.length ≤ 1) → (∀ r ∈ rs, r.length ≤ D3) →
      (m2 = true → e2 + rs.length ≤ D2) →
      isTet7 (sumGrid4ABGo2 D2 D3 bd m2 m3 w3 p0Val p1 p1Val p2Val d012 e2 rs acc) ∧
      ∀ v bo op, v + bo + op ≤ 6 →
        listGetN (listGet [] (listGet [] (sumGrid4ABGo2 D2 D3 bd m2 m3 w3 p0Val p1 p1Val p2Val d012 e2 rs acc) v) bo) op =
          listGetN (listGet [] (listGet [] acc v) bo) op +
            ∑ i2 ∈ Finset.range rs.length, ∑ i3 ∈ Finset.range D3,
              let p2 := listGet [] p1 (if m2 then e2 + i2 else D2)
              let p3Val := if m3 then 0 else listGetN p2 D3
              let pb := match bd with | 0 => p0Val | 1 => p1Val | 2 => p2Val | _ => p3Val
              listGetN (listGet [] rs i2) i3 *
                (listGetN p2 (if m3 then i3 else D3)) ^ v * pb ^ bo * (d012 + w3 * p3Val) ^ op := by
  intro e2 rs; induction rs generalizing e2 with
  | nil => intro acc hacc _ _ _; simp [sumGrid4ABGo2, hacc]
  | cons r rs ih =>
    intro acc hacc hlenF hrlen hlenT
    have hrD3 : r.length ≤ D3 := hrlen r (List.mem_cons_self ..)
    let p2 := listGet [] p1 (if m2 then e2 else D2)
    let p3Val := if m3 then 0 else listGetN p2 D3
    let d14 := d012 + w3 * p3Val
    let pb := match bd with | 0 => p0Val | 1 => p1Val | 2 => p2Val | _ => p3Val
    have hp2len : D3 ≤ p2.length := by
      dsimp only [p2]; apply hp1; cases m2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact le_rfl
      · have := hlenT rfl; simp only [List.length_cons] at this; omega
    let acc' :=
      if m3 then addVecToTet (sumRowA r p2 [0, 0, 0, 0, 0, 0, 0]) pb d14 acc
      else if r.sum = 0 then acc
      else addVecToTet (addScaled7 r.sum (listGetN p2 D3) [0, 0, 0, 0, 0, 0, 0]) pb d14 acc
    have hacc' : isTet7 acc' ∧ ∀ v bo op, v + bo + op ≤ 6 →
        listGetN (listGet [] (listGet [] acc' v) bo) op =
          listGetN (listGet [] (listGet [] acc v) bo) op +
            ∑ i3 ∈ Finset.range D3, listGetN r i3 * (listGetN p2 (if m3 then i3 else D3)) ^ v * pb ^ bo * d14 ^ op := by
      dsimp only [acc']
      have hpad : ∀ f : Nat → Nat, (∑ i3 ∈ Finset.range r.length, listGetN r i3 * f i3) =
          ∑ i3 ∈ Finset.range D3, listGetN r i3 * f i3 := by
        intro f
        refine (Finset.sum_subset (Finset.range_mono hrD3) fun i3 _ hni => ?_)
        have hge : r.length ≤ i3 := Nat.not_lt.mp (by simpa [Finset.mem_range] using hni)
        have hzero : ∀ (xs : List Nat) (k : Nat), xs.length ≤ k → listGetN xs k = 0 := by
          intro xs; induction xs with
          | nil => intro _ _; rfl
          | cons _ _ ihx => intro k hk; cases k with | zero => simp at hk | succ k' => exact ihx k' (by simp at hk; omega)
        rw [hzero r i3 hge, zero_mul]
      have hpad1 : (∑ i3 ∈ Finset.range D3, listGetN r i3) = r.sum := by
        rw [list_sum_eq_finset_range]; simpa only [mul_one] using (hpad (fun _ => 1)).symm
      cases m3
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hr0 : r.sum = 0
        · rw [if_pos hr0]
          refine ⟨hacc, fun v bo op _ => ?_⟩
          have h0 : ∑ i3 ∈ Finset.range D3, listGetN r i3 * (listGetN p2 D3) ^ v * pb ^ bo * d14 ^ op = 0 := by
            rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, hpad1, hr0, zero_mul, zero_mul, zero_mul]
          rw [h0, Nat.add_zero]
        · rw [if_neg hr0]
          have hsc := addScaled7_spec r.sum (listGetN p2 D3) [0, 0, 0, 0, 0, 0, 0] rfl
          have hadd := addVecToTet_spec _ pb d14 acc hsc.1 hacc
          refine ⟨hadd.1, fun v bo op hsum => ?_⟩
          rw [hadd.2 v bo op hsum, hsc.2 v (by omega)]
          have hz0 : listGetN [0, 0, 0, 0, 0, 0, 0] v = 0 := by
            have hv : v < 7 := by omega
            interval_cases v <;> rfl
          rw [hz0, Nat.zero_add, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, hpad1]
      · simp only [↓reduceIte]
        have hsr := sumRowA_spec r p2 [0, 0, 0, 0, 0, 0, 0] rfl (hrD3.trans hp2len)
        have hadd := addVecToTet_spec _ pb d14 acc hsr.1 hacc
        refine ⟨hadd.1, fun v bo op hsum => ?_⟩
        rw [hadd.2 v bo op hsum, hsr.2 v (by omega)]
        have hz0 : listGetN [0, 0, 0, 0, 0, 0, 0] v = 0 := by
          have hv : v < 7 := by omega
          interval_cases v <;> rfl
        rw [hz0, Nat.zero_add, Finset.sum_mul, Finset.sum_mul]
        congr 1
        simpa only [Nat.mul_assoc] using hpad (fun i3 => (listGetN p2 i3) ^ v * (pb ^ bo * d14 ^ op))
    have hih := ih (e2 + 1) acc' hacc'.1 (fun hm2 => by have := hlenF hm2; simp only [List.length_cons] at this; omega)
      (fun x hx => hrlen x (List.mem_cons_of_mem r hx))
      (fun hm2 => by have := hlenT hm2; simp only [List.length_cons] at this; omega)
    refine ⟨hih.1, fun v bo op hsum => ?_⟩
    change listGetN (listGet [] (listGet [] (sumGrid4ABGo2 D2 D3 bd m2 m3 w3 p0Val p1 p1Val p2Val d012 (e2 + 1) rs acc') v) bo) op = _
    rw [hih.2 v bo op hsum, hacc'.2 v bo op hsum, List.length_cons, Finset.sum_range_succ', Nat.add_assoc]
    congr 1; rw [Nat.add_comm]; congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i3 _ => ?_
    dsimp only; rw [show e2 + 1 + x = e2 + (x + 1) by omega]; rfl

private theorem sumGrid4ABGo1_spec (D1 D2 D3 bd : Nat) (m1 m2 m3 : Bool) (w2 w3 p0Val : Nat)
    (p0 : List (List (List Nat))) (hp0 : reg3 (D1 + 1) (D2 + 1) (D3 + 1) p0 = true)
    (p1Val d01 : Nat) :
    ∀ (e1 : Nat) (ss : List (List (List Nat))) (acc : List (List (List Nat))),
      isTet7 acc → (m1 = false → ss.length ≤ 1) →
      (∀ s ∈ ss, reg2 D2 D3 s = true) →
      (m1 = true → e1 + ss.length ≤ D1) →
      isTet7 (sumGrid4ABGo1 D1 D2 D3 bd m1 m2 m3 w2 w3 p0Val p0 p1Val d01 e1 ss acc) ∧
      ∀ v bo op, v + bo + op ≤ 6 →
        listGetN (listGet [] (listGet [] (sumGrid4ABGo1 D1 D2 D3 bd m1 m2 m3 w2 w3 p0Val p0 p1Val d01 e1 ss acc) v) bo) op =
          listGetN (listGet [] (listGet [] acc v) bo) op +
            ∑ i1 ∈ Finset.range ss.length, ∑ i2 ∈ Finset.range D2, ∑ i3 ∈ Finset.range D3,
              let p2Val := if m2 then 0 else getGrid3 p0 (if m1 then e1 + i1 else D1) D2 D3
              let p3Val := if m3 then 0 else getGrid3 p0 (if m1 then e1 + i1 else D1) (if m2 then i2 else D2) D3
              let pb := match bd with | 0 => p0Val | 1 => p1Val | 2 => p2Val | _ => p3Val
              getGrid3 ss i1 i2 i3 *
                (getGrid3 p0 (if m1 then e1 + i1 else D1) (if m2 then i2 else D2) (if m3 then i3 else D3)) ^ v *
                pb ^ bo * (d01 + w2 * p2Val + w3 * p3Val) ^ op := by
  intro e1 ss; induction ss generalizing e1 with
  | nil => intro acc hacc _ _ _; simp [sumGrid4ABGo1, hacc]
  | cons s ss ih =>
    intro acc hacc hlenF hslen hlenT
    have hsReg := (reg2_iff D2 D3 s).mp (hslen s (List.mem_cons_self ..))
    let p1 := listGet [] p0 (if m1 then e1 else D1)
    let p2Val := if m2 then 0 else listGetN (listGet [] p1 D2) D3
    let d012 := d01 + w2 * p2Val
    have hp1Reg : reg2 (D2 + 1) (D3 + 1) p1 = true := by
      have hp0' := (reg3_iff _ _ _ _).mp hp0
      have hidx : (if m1 then e1 else D1) < p0.length := by
        rw [hp0'.1]; cases m1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · omega
        · have := hlenT rfl; simp only [List.length_cons] at this; omega
      exact hp0'.2 _ (listGet_mem [] p0 hidx)
    have hp1len : ∀ i ≤ D2, D3 ≤ (listGet [] p1 i).length := by
      intro i hi
      have h2 := (reg2_iff _ _ _).mp hp1Reg
      have h1 := (reg1_iff _ _).mp (h2.2 _ (listGet_mem [] p1 (i := i) (by omega)))
      omega
    let s' := if m2 then s else [s.foldl zipAddN []]
    have hs'rlen : ∀ r ∈ s', r.length ≤ D3 := by
      dsimp only [s']; cases m2
      · intro r hr; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hr; subst hr
        have hlenZ : ∀ (ls : List (List Nat)) (init : List Nat), init.length ≤ D3 →
            (∀ x ∈ ls, x.length ≤ D3) → (ls.foldl zipAddN init).length ≤ D3 := by
          intro ls; induction ls with
          | nil => intro init hi _; exact hi
          | cons a as ihl =>
            intro init hi ha
            have hzlen : ∀ (u v : List Nat), (zipAddN u v).length = max u.length v.length := by
              intro u; induction u with
              | nil => intro v; simp [zipAddN]
              | cons _ _ ihu =>
                intro v; cases v with
                | nil => simp [zipAddN]
                | cons _ _ => simp only [zipAddN, List.length_cons, ihu]; omega
            exact ihl _ (by rw [hzlen]; exact max_le hi (ha a (List.mem_cons_self ..)))
              (fun x hx => ha x (List.mem_cons_of_mem a hx))
        exact hlenZ s [] (Nat.zero_le _) (fun x hx => by have := (reg1_iff D3 x).mp (hsReg.2 x hx); omega)
      · intro r hr; simp only [↓reduceIte] at hr; have := (reg1_iff D3 r).mp (hsReg.2 r hr); omega
    have hgo2 := sumGrid4ABGo2_spec D2 D3 bd m2 m3 w3 p0Val p1 hp1len p1Val p2Val d012 0 s' acc hacc
      (fun hm2 => by simp [s', hm2]) hs'rlen (fun hm2 => by simp [s', hm2, hsReg.1])
    have hstep1 : ∀ v bo op, v + bo + op ≤ 6 →
        listGetN (listGet [] (listGet [] (sumGrid4ABGo2 D2 D3 bd m2 m3 w3 p0Val p1 p1Val p2Val d012 0 s' acc) v) bo) op =
          listGetN (listGet [] (listGet [] acc v) bo) op +
            ∑ i2 ∈ Finset.range D2, ∑ i3 ∈ Finset.range D3,
              let p2 := listGet [] p1 (if m2 then i2 else D2)
              let p3Val := if m3 then 0 else listGetN p2 D3
              let pb := match bd with | 0 => p0Val | 1 => p1Val | 2 => p2Val | _ => p3Val
              listGetN (listGet [] s i2) i3 *
                (listGetN p2 (if m3 then i3 else D3)) ^ v * pb ^ bo * (d012 + w3 * p3Val) ^ op := by
      intro v bo op hsum
      rw [hgo2.2 v bo op hsum]; congr 1
      cases m2
      · simp only [s', Bool.false_eq_true, ↓reduceIte, List.length_singleton, Finset.range_one, Finset.sum_singleton, listGet]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i3 _ => ?_
        rw [foldl_zipAddN_get s [] i3, hsReg.1]
        simp only [listGetN, Nat.zero_add, Finset.sum_mul]
        rcases bd with _ | _ | _ | _ <;> rfl
      · simp only [s', ↓reduceIte, hsReg.1, Nat.zero_add]
        rcases bd with _ | _ | _ | _ <;> rfl
    have hih := ih (e1 + 1) (sumGrid4ABGo2 D2 D3 bd m2 m3 w3 p0Val p1 p1Val p2Val d012 0 s' acc) hgo2.1
      (fun hm1 => by have := hlenF hm1; simp only [List.length_cons] at this; omega)
      (fun x hx => hslen x (List.mem_cons_of_mem s hx))
      (fun hm1 => by have := hlenT hm1; simp only [List.length_cons] at this; omega)
    refine ⟨hih.1, fun v bo op hsum => ?_⟩
    change listGetN (listGet [] (listGet [] (sumGrid4ABGo1 D1 D2 D3 bd m1 m2 m3 w2 w3 p0Val p0 p1Val d01 (e1 + 1) ss
        (sumGrid4ABGo2 D2 D3 bd m2 m3 w3 p0Val p1 p1Val p2Val d012 0 s' acc)) v) bo) op = _
    rw [hih.2 v bo op hsum, hstep1 v bo op hsum, List.length_cons, Finset.sum_range_succ', Nat.add_assoc]
    congr 1; rw [Nat.add_comm]; congr 1
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i2 _ => Finset.sum_congr rfl fun i3 _ => ?_
      dsimp only; rw [show e1 + 1 + x = e1 + (x + 1) by omega]; rfl
    · refine Finset.sum_congr rfl fun i2 _ => Finset.sum_congr rfl fun i3 _ => ?_
      dsimp only [getGrid3, listGet, p1, p2Val, d012]; rw [Nat.add_zero]
      rcases bd with _ | _ | _ | _ <;> rfl

private theorem sumGrid4ABGo0_spec (pf : List (List (List (List Nat)))) (D0 D1 D2 D3 bd : Nat)
    (hpf : reg4 (D0 + 1) (D1 + 1) (D2 + 1) (D3 + 1) pf = true) (hD1 : 0 < D1)
    (m0 m1 m2 m3 : Bool) (w1 w2 w3 p0Val d0 : Nat) :
    ∀ (e0 : Nat) (bs : List (List (List (List Nat)))) (acc : List (List (List Nat))),
      isTet7 acc → (m0 = false → bs.length ≤ 1) →
      (∀ b ∈ bs, reg3 D1 D2 D3 b = true) →
      (m0 = true → e0 + bs.length ≤ D0) →
      isTet7 (sumGrid4ABGo0 pf D1 D2 D3 bd m0 m1 m2 m3 w1 w2 w3 p0Val d0 (listGet [] pf D0) e0 bs acc) ∧
      ∀ v bo op, v + bo + op ≤ 6 →
        listGetN (listGet [] (listGet [] (sumGrid4ABGo0 pf D1 D2 D3 bd m0 m1 m2 m3 w1 w2 w3 p0Val d0 (listGet [] pf D0) e0 bs acc) v) bo) op =
          listGetN (listGet [] (listGet [] acc v) bo) op +
            ∑ i0 ∈ Finset.range bs.length, ∑ i1 ∈ Finset.range D1, ∑ i2 ∈ Finset.range D2, ∑ i3 ∈ Finset.range D3,
              let p1Val := if m1 then 0 else getGrid4 pf (if m0 then e0 + i0 else D0) D1 D2 D3
              let p2Val := if m2 then 0 else getGrid4 pf (if m0 then e0 + i0 else D0) (if m1 then i1 else D1) D2 D3
              let p3Val := if m3 then 0 else getGrid4 pf (if m0 then e0 + i0 else D0) (if m1 then i1 else D1) (if m2 then i2 else D2) D3
              let pb := match bd with | 0 => p0Val | 1 => p1Val | 2 => p2Val | _ => p3Val
              getGrid4 bs i0 i1 i2 i3 *
                (getGrid4 pf (if m0 then e0 + i0 else D0) (if m1 then i1 else D1) (if m2 then i2 else D2) (if m3 then i3 else D3)) ^ v *
                pb ^ bo * (d0 + w1 * p1Val + w2 * p2Val + w3 * p3Val) ^ op := by
  intro e0 bs; induction bs generalizing e0 with
  | nil => intro acc hacc _ _ _; simp [sumGrid4ABGo0, hacc]
  | cons b bs ih =>
    intro acc hacc hlenF hblen hlenT
    have hbReg := (reg3_iff D1 D2 D3 b).mp (hblen b (List.mem_cons_self ..))
    let p0 := if m0 then listGet [] pf e0 else listGet [] pf D0
    let p1Val := if m1 then 0 else getGrid3 p0 D1 D2 D3
    let d01 := d0 + w1 * p1Val
    have hp0Reg : reg3 (D1 + 1) (D2 + 1) (D3 + 1) p0 = true := by
      have hpf' := (reg4_iff _ _ _ _ _).mp hpf
      dsimp only [p0]; cases m0
      · exact hpf'.2 _ (listGet_mem [] pf (by rw [hpf'.1]; omega))
      · have := hlenT rfl; simp only [List.length_cons] at this
        exact hpf'.2 _ (listGet_mem [] pf (by rw [hpf'.1]; omega))
    let b' := if m1 then b else [b.foldl zipAdd2 []]
    have hb'reg : ∀ s ∈ b', reg2 D2 D3 s = true := by
      dsimp only [b']; cases m1
      · intro s hs; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hs; subst hs
        have hfold : ∀ (ls : List (List (List Nat))) (init : List (List Nat)),
            (init = [] ∨ reg2 D2 D3 init = true) → (∀ x ∈ ls, reg2 D2 D3 x = true) →
            ls ≠ [] → reg2 D2 D3 (ls.foldl zipAdd2 init) = true := by
          intro ls; induction ls with
          | nil => intro _ _ _ hne; exact absurd rfl hne
          | cons a as ihl =>
            intro init hinit ha _
            have hstep : reg2 D2 D3 (zipAdd2 init a) = true := by
              rcases hinit with rfl | hr
              · simpa [zipAdd2] using ha a (List.mem_cons_self ..)
              · exact reg2_zipAdd2_le hr (ha a (List.mem_cons_self ..))
            cases as with
            | nil => exact hstep
            | cons a2 as2 => exact ihl (zipAdd2 init a) (Or.inr hstep) (fun x hx => ha x (List.mem_cons_of_mem a hx)) (List.cons_ne_nil _ _)
        exact hfold b [] (Or.inl rfl) hbReg.2 (by intro hnil; rw [hnil] at hbReg; simp at hbReg; omega)
      · intro s hs; simp only [↓reduceIte] at hs; exact hbReg.2 s hs
    have hgo1 := sumGrid4ABGo1_spec D1 D2 D3 bd m1 m2 m3 w2 w3 p0Val p0 hp0Reg p1Val d01 0 b' acc hacc
      (fun hm1 => by simp [b', hm1]) hb'reg (fun hm1 => by simp [b', hm1, hbReg.1])
    have hstep0 : ∀ v bo op, v + bo + op ≤ 6 →
        listGetN (listGet [] (listGet [] (sumGrid4ABGo1 D1 D2 D3 bd m1 m2 m3 w2 w3 p0Val p0 p1Val d01 0 b' acc) v) bo) op =
          listGetN (listGet [] (listGet [] acc v) bo) op +
            ∑ i1 ∈ Finset.range D1, ∑ i2 ∈ Finset.range D2, ∑ i3 ∈ Finset.range D3,
              let p2Val := if m2 then 0 else getGrid3 p0 (if m1 then i1 else D1) D2 D3
              let p3Val := if m3 then 0 else getGrid3 p0 (if m1 then i1 else D1) (if m2 then i2 else D2) D3
              let pb := match bd with | 0 => p0Val | 1 => p1Val | 2 => p2Val | _ => p3Val
              getGrid3 b i1 i2 i3 *
                (getGrid3 p0 (if m1 then i1 else D1) (if m2 then i2 else D2) (if m3 then i3 else D3)) ^ v *
                pb ^ bo * (d01 + w2 * p2Val + w3 * p3Val) ^ op := by
      intro v bo op hsum
      rw [hgo1.2 v bo op hsum]; congr 1
      cases m1
      · simp only [b', Bool.false_eq_true, ↓reduceIte, List.length_singleton, Finset.range_one, Finset.sum_singleton]
        conv_rhs => rw [Finset.sum_comm]
        conv_rhs => arg 2; ext i2; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i2 _ => Finset.sum_congr rfl fun i3 _ => ?_
        change listGetN (listGet [] (b.foldl zipAdd2 []) i2) i3 * _ * _ * _ = _
        rw [foldl_zipAdd2_get b [] i2 i3, hbReg.1]
        simp only [listGet, listGetN, Nat.zero_add, Finset.sum_mul, getGrid3]
        rcases bd with _ | _ | _ | _ <;> rfl
      · simp only [b', ↓reduceIte, hbReg.1, Nat.zero_add]
        rcases bd with _ | _ | _ | _ <;> rfl
    have hih := ih (e0 + 1) (sumGrid4ABGo1 D1 D2 D3 bd m1 m2 m3 w2 w3 p0Val p0 p1Val d01 0 b' acc) hgo1.1
      (fun hm0 => by have := hlenF hm0; simp only [List.length_cons] at this; omega)
      (fun x hx => hblen x (List.mem_cons_of_mem b hx))
      (fun hm0 => by have := hlenT hm0; simp only [List.length_cons] at this; omega)
    refine ⟨hih.1, fun v bo op hsum => ?_⟩
    change listGetN (listGet [] (listGet [] (sumGrid4ABGo0 pf D1 D2 D3 bd m0 m1 m2 m3 w1 w2 w3 p0Val d0 (listGet [] pf D0) (e0 + 1) bs
        (sumGrid4ABGo1 D1 D2 D3 bd m1 m2 m3 w2 w3 p0Val p0 p1Val d01 0 b' acc)) v) bo) op = _
    rw [hih.2 v bo op hsum, hstep0 v bo op hsum, List.length_cons, Finset.sum_range_succ']
    have htail : (∑ x ∈ Finset.range bs.length, ∑ i1 ∈ Finset.range D1, ∑ i2 ∈ Finset.range D2, ∑ i3 ∈ Finset.range D3,
        let p1x := if m1 then 0 else getGrid4 pf (if m0 then e0 + 1 + x else D0) D1 D2 D3
        let p2x := if m2 then 0 else getGrid4 pf (if m0 then e0 + 1 + x else D0) (if m1 then i1 else D1) D2 D3
        let p3x := if m3 then 0 else getGrid4 pf (if m0 then e0 + 1 + x else D0) (if m1 then i1 else D1) (if m2 then i2 else D2) D3
        let pbx := match bd with | 0 => p0Val | 1 => p1x | 2 => p2x | _ => p3x
        getGrid4 bs x i1 i2 i3 *
          (getGrid4 pf (if m0 then e0 + 1 + x else D0) (if m1 then i1 else D1) (if m2 then i2 else D2) (if m3 then i3 else D3)) ^ v *
          pbx ^ bo * (d0 + w1 * p1x + w2 * p2x + w3 * p3x) ^ op) =
      ∑ x ∈ Finset.range bs.length, ∑ i1 ∈ Finset.range D1, ∑ i2 ∈ Finset.range D2, ∑ i3 ∈ Finset.range D3,
        let p1x := if m1 then 0 else getGrid4 pf (if m0 then e0 + (x + 1) else D0) D1 D2 D3
        let p2x := if m2 then 0 else getGrid4 pf (if m0 then e0 + (x + 1) else D0) (if m1 then i1 else D1) D2 D3
        let p3x := if m3 then 0 else getGrid4 pf (if m0 then e0 + (x + 1) else D0) (if m1 then i1 else D1) (if m2 then i2 else D2) D3
        let pbx := match bd with | 0 => p0Val | 1 => p1x | 2 => p2x | _ => p3x
        getGrid4 (b :: bs) (x + 1) i1 i2 i3 *
          (getGrid4 pf (if m0 then e0 + (x + 1) else D0) (if m1 then i1 else D1) (if m2 then i2 else D2) (if m3 then i3 else D3)) ^ v *
          pbx ^ bo * (d0 + w1 * p1x + w2 * p2x + w3 * p3x) ^ op := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i1 _ =>
        Finset.sum_congr rfl fun i2 _ => Finset.sum_congr rfl fun i3 _ => ?_
      dsimp only; rw [show e0 + 1 + x = e0 + (x + 1) by omega]; rfl
    rw [htail, Nat.add_assoc]
    congr 1; rw [Nat.add_comm]; congr 1
    have hhead_p0 : listGet [] pf (if m0 then e0 + 0 else D0) = p0 := by
      dsimp only [p0]; cases m0 <;> simp
    refine Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun i2 _ => Finset.sum_congr rfl fun i3 _ => ?_
    simp only [getGrid4, hhead_p0, listGet, p1Val, d01]
    rcases bd with _ | _ | _ | _ <;> rfl

private theorem sumGrid4AB_spec (pf : List (List (List (List Nat)))) (D0 D1 D2 D3 bd mask : Nat)
    (wt : List (List (List (List Nat))))
    (hpf : reg4 (D0 + 1) (D1 + 1) (D2 + 1) (D3 + 1) pf = true)
    (hwt : reg4 D0 D1 D2 D3 wt = true) (hD0 : 0 < D0) (hD1 : 0 < D1)
    {v bo op : Nat} (hsum : v + bo + op ≤ 6) :
    listGetN (listGet [] (listGet [] (sumGrid4AB pf D0 D1 D2 D3 bd mask wt) v) bo) op =
      ∑ i0 ∈ Finset.range D0, ∑ i1 ∈ Finset.range D1, ∑ i2 ∈ Finset.range D2, ∑ i3 ∈ Finset.range D3,
        getGrid4 wt i0 i1 i2 i3 *
          (glVecA pf D0 D1 D2 D3 mask i0 i1 i2 i3) ^ v *
          (glVecP pf D0 D1 D2 D3 bd mask i0 i1 i2) ^ bo *
          (glVecD14 pf D0 D1 D2 D3 bd mask i0 i1 i2) ^ op := by
  have hwt' := (reg4_iff D0 D1 D2 D3 wt).mp hwt
  let m0 := (mask &&& 1) != 0; let m1 := (mask &&& 2) != 0
  let m2 := (mask &&& 4) != 0; let m3 := (mask &&& 8) != 0
  let w0 := if bd = 0 then 7 else 8; let w1 := if bd = 1 then 3 else 4
  let w2 := if bd = 2 then 1 else 2; let w3 := if bd = 3 then 0 else 1
  let p0Val := if m0 then 0 else getGrid4 pf D0 D1 D2 D3
  let d0 := w0 * p0Val
  let wt' := if m0 then wt else [wt.foldl zipAdd3 []]
  have hwt'reg : ∀ b ∈ wt', reg3 D1 D2 D3 b = true := by
    dsimp only [wt']; cases m0
    · intro b hb; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hb; subst hb
      have hfold : ∀ (ls : List (List (List (List Nat)))) (init : List (List (List Nat))),
          (init = [] ∨ reg3 D1 D2 D3 init = true) → (∀ x ∈ ls, reg3 D1 D2 D3 x = true) →
          ls ≠ [] → reg3 D1 D2 D3 (ls.foldl zipAdd3 init) = true := by
        intro ls; induction ls with
        | nil => intro _ _ _ hne; exact absurd rfl hne
        | cons a as ihl =>
          intro init hinit ha _
          have hstep : reg3 D1 D2 D3 (zipAdd3 init a) = true := by
            rcases hinit with rfl | hr
            · simpa [zipAdd3] using ha a (List.mem_cons_self ..)
            · exact reg3_zipAdd3_le hr (ha a (List.mem_cons_self ..))
          cases as with
          | nil => exact hstep
          | cons a2 as2 => exact ihl (zipAdd3 init a) (Or.inr hstep) (fun x hx => ha x (List.mem_cons_of_mem a hx)) (List.cons_ne_nil _ _)
      exact hfold wt [] (Or.inl rfl) hwt'.2 (by intro hnil; rw [hnil] at hwt'; simp at hwt'; omega)
    · intro b hb; simp only [↓reduceIte] at hb; exact hwt'.2 b hb
  have hgo0 := sumGrid4ABGo0_spec pf D0 D1 D2 D3 bd hpf hD1 m0 m1 m2 m3 w1 w2 w3 p0Val d0 0 wt' zeroTet7
    zeroTet7_spec.1 (fun hm0 => by simp [wt', hm0]) hwt'reg (fun hm0 => by simp [wt', hm0, hwt'.1])
  change listGetN (listGet [] (listGet [] (sumGrid4ABGo0 pf D1 D2 D3 bd m0 m1 m2 m3 w1 w2 w3 p0Val d0 (listGet [] pf D0) 0 wt' zeroTet7) v) bo) op = _
  rw [hgo0.2 v bo op hsum, zeroTet7_spec.2 v bo op hsum, Nat.zero_add]
  cases hm0 : m0
  · simp only [wt', hm0, Bool.false_eq_true, ↓reduceIte, List.length_singleton, Finset.range_one, Finset.sum_singleton]
    have hsw : ∑ i0 ∈ Finset.range D0, ∑ i1 ∈ Finset.range D1, ∑ i2 ∈ Finset.range D2, ∑ i3 ∈ Finset.range D3,
        getGrid4 wt i0 i1 i2 i3 *
          (glVecA pf D0 D1 D2 D3 mask i0 i1 i2 i3) ^ v *
          (glVecP pf D0 D1 D2 D3 bd mask i0 i1 i2) ^ bo *
          (glVecD14 pf D0 D1 D2 D3 bd mask i0 i1 i2) ^ op =
      ∑ i1 ∈ Finset.range D1, ∑ i2 ∈ Finset.range D2, ∑ i3 ∈ Finset.range D3,
        (∑ i0 ∈ Finset.range D0, getGrid4 wt i0 i1 i2 i3) *
          (glVecA pf D0 D1 D2 D3 mask 0 i1 i2 i3) ^ v *
          (glVecP pf D0 D1 D2 D3 bd mask 0 i1 i2) ^ bo *
          (glVecD14 pf D0 D1 D2 D3 bd mask 0 i1 i2) ^ op := by
      rw [Finset.sum_comm]; conv_lhs => arg 2; ext i1; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext i1; arg 2; ext i2; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun i2 _ => Finset.sum_congr rfl fun i3 _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i0 _ => ?_
      simp only [glVecA, glVecP, glVecD14, show ((mask &&& 1) != 0) = false from hm0, Bool.false_eq_true, ↓reduceIte]
    rw [hsw]
    refine Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun i2 _ => Finset.sum_congr rfl fun i3 _ => ?_
    change getGrid3 (wt.foldl zipAdd3 []) i1 i2 i3 * _ * _ * _ = _
    rw [foldl_zipAdd3_get wt [] i1 i2 i3, hwt'.1]
    simp only [getGrid3, listGet, listGetN, Nat.zero_add, glVecA, glVecP, glVecD14,
      show ((mask &&& 1) != 0) = false from hm0, Bool.false_eq_true, ↓reduceIte, p0Val, d0, w0, w1, w2, w3, m0, m1, m2, m3]
  · simp only [wt', hm0, ↓reduceIte, hwt'.1, Nat.zero_add]
    refine Finset.sum_congr rfl fun i0 _ => Finset.sum_congr rfl fun i1 _ =>
      Finset.sum_congr rfl fun i2 _ => Finset.sum_congr rfl fun i3 _ => ?_
    simp only [glVecA, glVecP, glVecD14, show ((mask &&& 1) != 0) = true from hm0, ↓reduceIte,
      p0Val, d0, w0, w1, w2, w3, m0, m1, m2, m3]

/-! ### 4. Cross-Multiplied `2^256` Rounding Extraction (`checkLocABRow_sound`) -/

private theorem checkLocABRow_sound (is0 is2 : Bool) {v bo op buPos up : Nat}
    (hsum : v + bo + op ≤ 6) (hb : buPos < 2) (hu : up ≤ Q_PAIR)
    (hok : checkLocABRow is0 is2 v bo op = true) :
    (if is2 then loc2ABNum is0 v bo op buPos up else loc1ABNum is0 v bo op buPos up) * (PUNIT : Int) ≤
      ((if is2 then loc2AB256 is0 v bo op buPos up else loc1AB256 is0 v bo op buPos up : Nat) : Int) *
        ((if is2 then loc2ABDen is0 v bo op up else loc1ABDen is0 v bo op up : Nat) : Int) := by
  unfold checkLocABRow at hok
  dsimp only at hok
  have h1 := List.all_eq_true.mp hok buPos (List.mem_range.mpr hb)
  have h2 := of_decide_eq_true (List.all_eq_true.mp h1 up (List.mem_range.mpr (by omega)))
  have hpow14 : listGetN pow14Tbl18 up = 14 ^ up :=
    of_decide_eq_true (List.all_eq_true.mp pow14Tbl18_ok up (List.mem_range.mpr (by omega)))
  have hden : 15 * (if is0 then 402 else 212) ^ (v + bo + op + (if is2 then 2 else 1)) * 14 ^ op * listGetN pow14Tbl18 up =
      if is2 then loc2ABDen is0 v bo op up else loc1ABDen is0 v bo op up := by
    rw [hpow14]; cases is2 <;> simp only [loc1ABDen, loc2ABDen, Bool.false_eq_true, ↓reduceIte, pow_add, mul_assoc]
  have hloc : listGetABN (listGetAB [] (listGetAB [] (listGetAB [] (listGetAB []
      (if is2 then (if is0 then loc2AB0Tbl else loc2ABMTbl) else (if is0 then loc1AB0Tbl else loc1ABMTbl)) v) bo) op) buPos) up =
      if is2 then loc2AB256 is0 v bo op buPos up else loc1AB256 is0 v bo op buPos up := by
    cases is2
    · simp only [loc1AB256, Bool.false_eq_true, ↓reduceIte, hsum, hb, hu, and_self]
    · simp only [loc2AB256, ↓reduceIte, hsum, hb, hu, and_self]
  have hnum : (List.range 4).foldl (fun accBd bd =>
      let sTbl := if is2 then (if is0 then s14_2_0Tbl else s14_2_MTbl) else (if is0 then s14_1_0Tbl else s14_1_MTbl)
      let sSlice := (List.range 4).map fun bd' =>
        let sBd' := listGet [] sTbl bd'
        (List.range 16).map fun mask' => listGetN (listGet [] (listGet [] (listGet [] sBd' mask') v) bo) op
      let sBd := listGet [] sSlice bd
      let pcBd := listGetAB [] pc14Tbl bd
      let nBd := (List.range 16).foldl (fun accM mask =>
        let pc := listGetABN (listGetAB [] (listGetAB [] pcBd mask) buPos) up
        if pc = 0 then accM
        else
          let sv := listGetN sBd mask
          if sv = 0 then accM
          else accM + sgMask mask * ((pc : Int) * (sv : Int))) 0
      accBd + (wtBD bd : Int) * nBd) 0 =
      if is2 then loc2ABNum is0 v bo op buPos up else loc1ABNum is0 v bo op buPos up := by
    cases is2
    · simp only [Bool.false_eq_true, ↓reduceIte, loc1ABNum]
      refine list_foldl_congr (List.range 4) 0 _ _ fun accBd bd hbd => ?_
      have hbd4 : bd < 4 := List.mem_range.mp hbd
      congr 2
      refine list_foldl_congr (List.range 16) 0 _ _ fun accM mask hmask => ?_
      have hm16 : mask < 16 := List.mem_range.mp hmask
      have hsv : listGetN (listGet [] ((List.range 4).map fun bd' =>
          (List.range 16).map fun mask' =>
            listGetN (listGet [] (listGet [] (listGet [] (listGet [] (if is0 then s14_1_0Tbl else s14_1_MTbl) bd') mask') v) bo) op) bd) mask =
          s14_1Val is0 bd mask v bo op := by
        rw [listGet_map_range [] 4 _ hbd4, listGetN_map_range 16 _ hm16]; rfl
      simp only [pc14Val, hsv]; rfl
    · simp only [↓reduceIte, loc2ABNum]
      refine list_foldl_congr (List.range 4) 0 _ _ fun accBd bd hbd => ?_
      have hbd4 : bd < 4 := List.mem_range.mp hbd
      congr 2
      refine list_foldl_congr (List.range 16) 0 _ _ fun accM mask hmask => ?_
      have hm16 : mask < 16 := List.mem_range.mp hmask
      have hsv : listGetN (listGet [] ((List.range 4).map fun bd' =>
          (List.range 16).map fun mask' =>
            listGetN (listGet [] (listGet [] (listGet [] (listGet [] (if is0 then s14_2_0Tbl else s14_2_MTbl) bd') mask') v) bo) op) bd) mask =
          s14_2Val is0 bd mask v bo op := by
        rw [listGet_map_range [] 4 _ hbd4, listGetN_map_range 16 _ hm16]; rfl
      simp only [pc14Val, hsv]; rfl
  rw [← hnum, ← hloc, ← hden]
  exact h2

private theorem loc1AB_cert_le (is0 : Bool) {v bo op buPos up : Nat}
    (hsum : v + bo + op ≤ 6) (hb : buPos < 2) (hu : up ≤ Q_PAIR) :
    loc1ABNum is0 v bo op buPos up * (PUNIT : Int) ≤
      (loc1AB256 is0 v bo op buPos up : Int) * (loc1ABDen is0 v bo op up : Int) := by
  have hall : checkLocABAll is0 false = true := by
    cases is0
    · exact loc1AB256_cert_M
    · exact loc1AB256_cert_0
  have h1 := List.all_eq_true.mp hall v (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 bo (List.mem_range.mpr (by omega))
  have h3 := List.all_eq_true.mp h2 op (List.mem_range.mpr (by omega))
  simpa using checkLocABRow_sound is0 false hsum hb hu h3

private theorem loc2AB_cert_le (is0 : Bool) {v bo op buPos up : Nat}
    (hsum : v + bo + op ≤ 6) (hb : buPos < 2) (hu : up ≤ Q_PAIR) :
    loc2ABNum is0 v bo op buPos up * (PUNIT : Int) ≤
      (loc2AB256 is0 v bo op buPos up : Int) * (loc2ABDen is0 v bo op up : Int) := by
  have hall : checkLocABAll is0 true = true := by
    cases is0
    · exact loc2AB256_cert_M
    · exact loc2AB256_cert_0
  have h1 := List.all_eq_true.mp hall v (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 bo (List.mem_range.mpr (by omega))
  have h3 := List.all_eq_true.mp h2 op (List.mem_range.mpr (by omega))
  simpa using checkLocABRow_sound is0 true hsum hb hu h3

/-! ### 5. Exact 14-Leaf Combinatorics, 4-Population IE & Soundness Proofs (`Classical`) -/

section Classical14Leaf
attribute [local instance] Classical.decEq Classical.propDecidable

private theorem card_boundedCW_eq_pfGrid4 {sh : BgsShape} (hm : sh.m = 4)
    (c0 c1 c2 c3 : Nat) (pf : List (List (List (List Nat))))
    (hc0 : sh.caps ⟨0, by omega⟩ = c0) (hc1 : sh.caps ⟨1, by omega⟩ = c1)
    (hc2 : sh.caps ⟨2, by omega⟩ = c2) (hc3 : sh.caps ⟨3, by omega⟩ = c3)
    (hpf : pref4N (c1 + 1) (c2 + 1) (c3 + 1) (indGrid4 c0 c1 c2 c3 sh.E) = pf)
    {r0 r1 r2 r3 : Nat} (hr0 : r0 ≤ c0 + 1) (hr1 : r1 ≤ c1 + 1) (hr2 : r2 ≤ c2 + 1) (hr3 : r3 ≤ c3 + 1) :
    (boundedCW sh (fun i =>
      match i.val with | 0 => r0 | 1 => r1 | 2 => r2 | _ => r3)).card =
    getGrid4 pf r0 r1 r2 r3 := by
  rw [← hpf, getGrid4_pref4N (reg4_indGrid4 c0 c1 c2 c3 sh.E) hr0 hr1 hr2 hr3]
  have hsum : ∑ i0 ∈ Finset.range r0, ∑ i1 ∈ Finset.range r1, ∑ i2 ∈ Finset.range r2, ∑ i3 ∈ Finset.range r3,
      getGrid4 (indGrid4 c0 c1 c2 c3 sh.E) i0 i1 i2 i3 =
      ((Finset.range r0 ×ˢ Finset.range r1 ×ˢ Finset.range r2 ×ˢ Finset.range r3).filter
        fun t => t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = sh.E).card := by
    rw [Finset.card_filter]; simp_rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i0 h0 => Finset.sum_congr rfl fun i1 h1 =>
      Finset.sum_congr rfl fun i2 h2 => Finset.sum_congr rfl fun i3 h3 => ?_
    simp only [Finset.mem_range] at h0 h1 h2 h3
    exact getGrid4_indGrid4 (by omega) (by omega) (by omega) (by omega)
  rw [hsum]
  refine Finset.card_bij (fun w _ =>
    ((w.val ⟨0, by omega⟩).val, (w.val ⟨1, by omega⟩).val, (w.val ⟨2, by omega⟩).val, (w.val ⟨3, by omega⟩).val)) ?_ ?_ ?_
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
          interval_cases iv
          · change a0 < sh.E + 1; omega
          · change a1 < sh.E + 1; omega
          · change a2 < sh.E + 1; omega
          · change a3 < sh.E + 1; omega⟩,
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

private def maxCount4 {sh : BgsShape} (hm : sh.m = 4) (e0 e1 e2 e3 : Nat) : Nat :=
  (Finset.univ.filter fun p : ValidCW sh × ValidCW sh =>
    max (p.1.val ⟨0, by omega⟩).val (p.2.val ⟨0, by omega⟩).val = e0 ∧
    max (p.1.val ⟨1, by omega⟩).val (p.2.val ⟨1, by omega⟩).val = e1 ∧
    max (p.1.val ⟨2, by omega⟩).val (p.2.val ⟨2, by omega⟩).val = e2 ∧
    max (p.1.val ⟨3, by omega⟩).val (p.2.val ⟨3, by omega⟩).val = e3).card

private theorem getGrid4_mtGrid_eq {sh : BgsShape} (hm : sh.m = 4)
    (c0 c1 c2 c3 : Nat) (pf mt : List (List (List (List Nat))))
    (hc0 : sh.caps ⟨0, by omega⟩ = c0) (hc1 : sh.caps ⟨1, by omega⟩ = c1)
    (hc2 : sh.caps ⟨2, by omega⟩ = c2) (hc3 : sh.caps ⟨3, by omega⟩ = c3)
    (hpf_eq : pref4N (c1 + 1) (c2 + 1) (c3 + 1) (indGrid4 c0 c1 c2 c3 sh.E) = pf)
    (hpf_reg : reg4 (c0 + 2) (c1 + 2) (c2 + 2) (c3 + 2) pf = true)
    (hmt_reg : reg4 (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) mt = true)
    (hmt_ok : pref4N (c1 + 1) (c2 + 1) (c3 + 1) mt = sqGrid4 pf)
    {e0 e1 e2 e3 : Nat} (h0 : e0 ≤ c0) (h1 : e1 ≤ c1) (h2 : e2 ≤ c2) (h3 : e3 ≤ c3) :
    getGrid4 mt e0 e1 e2 e3 = maxCount4 hm e0 e1 e2 e3 := by
  refine eq_of_sum4_eq (d0 := c0 + 1) (d1 := c1 + 1) (d2 := c2 + 1) (d3 := c3 + 1)
    (fun r0 hr0 r1 hr1 r2 hr2 r3 hr3 => ?_) e0 (by omega) e1 (by omega) e2 (by omega) e3 (by omega)
  rw [← getGrid4_pref4N hmt_reg hr0 hr1 hr2 hr3, hmt_ok,
      getGrid4_sqGrid4 hpf_reg (by omega) (by omega) (by omega) (by omega)]
  rw [← card_boundedCW_eq_pfGrid4 hm c0 c1 c2 c3 pf hc0 hc1 hc2 hc3 hpf_eq hr0 hr1 hr2 hr3]
  let B := boundedCW sh (fun i => match i.val with | 0 => r0 | 1 => r1 | 2 => r2 | _ => r3)
  change B.card * B.card = _
  rw [← Finset.card_product]
  let key (p : ValidCW sh × ValidCW sh) : Nat × Nat × Nat × Nat :=
    (max (p.1.val ⟨0, by omega⟩).val (p.2.val ⟨0, by omega⟩).val,
     max (p.1.val ⟨1, by omega⟩).val (p.2.val ⟨1, by omega⟩).val,
     max (p.1.val ⟨2, by omega⟩).val (p.2.val ⟨2, by omega⟩).val,
     max (p.1.val ⟨3, by omega⟩).val (p.2.val ⟨3, by omega⟩).val)
  let box := Finset.range r0 ×ˢ Finset.range r1 ×ˢ Finset.range r2 ×ˢ Finset.range r3
  have hmaps : ∀ p ∈ B ×ˢ B, key p ∈ box := by
    intro ⟨w1, w2⟩ hp
    rcases Finset.mem_product.mp hp with ⟨h1p, h2p⟩
    have b1 := (Finset.mem_filter.mp h1p).2
    have b2 := (Finset.mem_filter.mp h2p).2
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (max_lt (by simpa using b1 ⟨0, by omega⟩) (by simpa using b2 ⟨0, by omega⟩)),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (max_lt (by simpa using b1 ⟨1, by omega⟩) (by simpa using b2 ⟨1, by omega⟩)),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (max_lt (by simpa using b1 ⟨2, by omega⟩) (by simpa using b2 ⟨2, by omega⟩)),
      Finset.mem_range.mpr (max_lt (by simpa using b1 ⟨3, by omega⟩) (by simpa using b2 ⟨3, by omega⟩))⟩⟩⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]; dsimp only [box]; simp_rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun i0 hi0 => Finset.sum_congr rfl fun i1 hi1 =>
    Finset.sum_congr rfl fun i2 hi2 => Finset.sum_congr rfl fun i3 hi3 => ?_
  simp only [Finset.mem_range] at hi0 hi1 hi2 hi3
  congr 1; ext ⟨w1, w2⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, key, Prod.mk.injEq, B, boundedCW]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, h⟩ <;> (
      rcases i with ⟨iv, hiv⟩; have : iv < 4 := by omega
      interval_cases iv <;> simp only [] <;> omega)

/-! #### 5a. Exact 14-Leaf Non-Surjection Count (`card_nonSurj_L4_14`) -/

private theorem card_split_avoid {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    (P : (ι → α ⊕ β) → Prop) (reqB : Bool)
    (hP_loc : ∀ f g : ι → α ⊕ β,
      (∀ i, (f i).isLeft = (g i).isLeft) →
      (∀ i a, f i = Sum.inl a ↔ g i = Sum.inl a) → (P f ↔ P g))
    (cP : Nat → Nat)
    (hP_card : ∀ (sA : Finset ι),
      (Finset.univ.filter (fun g : sA → α =>
        ∀ f : ι → α ⊕ β, (∀ i : sA, f i.val = Sum.inl (g i)) → (∀ i, i ∉ sA → (f i).isRight) → P f)).card = cP sA.card)
    (hB_nonempty : Nonempty β) :
    (Finset.univ.filter (fun f : ι → α ⊕ β =>
      P f ∧ (if reqB then ¬ ∀ b : β, ∃ i, f i = Sum.inr b else True))).card =
      ∑ r ∈ Finset.range (Fintype.card ι + 1),
        cP (Fintype.card ι - r) * (Fintype.card ι).choose r *
          (if reqB then nonSurjCnt r (Fintype.card β) else (Fintype.card β) ^ r) := by
  let pred (f : ι → α ⊕ β) : Prop :=
    P f ∧ (if reqB then ¬ ∀ b : β, ∃ i, f i = Sum.inr b else True)
  let part (f : ι → α ⊕ β) : Finset ι := Finset.univ.filter fun i => (f i).isRight
  have hfib := Finset.card_eq_sum_card_fiberwise (f := part)
    (s := Finset.univ.filter pred) (t := (Finset.univ : Finset (Finset ι)))
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  rw [hfib]
  obtain ⟨b0⟩ := hB_nonempty
  have hsingle (sB : Finset ι) :
      ((Finset.univ.filter pred).filter (fun f => part f = sB)).card =
        cP (Fintype.card ι - sB.card) *
          (if reqB then nonSurjCnt sB.card (Fintype.card β) else (Fintype.card β) ^ sB.card) := by
    let sA := Finset.univ \ sB
    have hsA_card : sA.card = Fintype.card ι - sB.card := by
      simp [sA, Finset.card_sdiff_of_subset (Finset.subset_univ sB)]
    let setA := Finset.univ.filter (fun g : sA → α =>
      ∀ f : ι → α ⊕ β, (∀ i : sA, f i.val = Sum.inl (g i)) → (∀ i, i ∉ sA → (f i).isRight) → P f)
    let setB := Finset.univ.filter (fun g : sB → β => if reqB then ¬ Function.Surjective g else True)
    have hcardB : setB.card =
        if reqB then nonSurjCnt sB.card (Fintype.card β) else (Fintype.card β) ^ sB.card := by
      have eI : sB ≃ Fin sB.card := Fintype.equivFinOfCardEq (Fintype.card_coe sB)
      have eB : β ≃ Fin (Fintype.card β) := Fintype.equivFin β
      cases reqB
      · simp [setB]
      · simp only [setB, ↓reduceIte, ← card_nonSurj_fin sB.card (Fintype.card β)]
        refine Finset.card_bij (fun g _ => eB ∘ g ∘ eI.symm) ?_ ?_ ?_
        · intro g hg; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hs => ?_⟩
          apply (Finset.mem_filter.mp hg).2; intro y
          obtain ⟨j, hj⟩ := hs (eB y); exact ⟨eI.symm j, eB.injective hj⟩
        · intro g₁ _ g₂ _ heq; funext i
          exact eB.injective (by simpa using congrFun heq (eI i))
        · intro h hh; refine ⟨eB.symm ∘ h ∘ eI, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hs => ?_⟩, ?_⟩
          · apply (Finset.mem_filter.mp hh).2; intro y
            obtain ⟨i, hi⟩ := hs (eB.symm y); exact ⟨eI i, by simpa using congrArg eB hi⟩
          · funext j; simp
    rw [← hsA_card, ← hP_card sA, ← hcardB, ← Finset.card_product]
    let merge (gA : sA → α) (gB : sB → β) : ι → α ⊕ β := fun i =>
      if h : i ∈ sB then Sum.inr (gB ⟨i, h⟩)
      else Sum.inl (gA ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩)
    refine Finset.card_bij (fun p _ => merge p.1 p.2) ?_ ?_ ?_ |>.symm
    · rintro ⟨gA, gB⟩ hmem
      have hgA := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
      have hgB := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).2).2
      have hpart : part (merge gA gB) = sB := by
        ext i; simp only [part, Finset.mem_filter, Finset.mem_univ, true_and, merge]
        by_cases h : i ∈ sB <;> simp [h]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩, hpart⟩
      · exact hgA (merge gA gB)
          (fun i => by have hi : i.val ∉ sB := (Finset.mem_sdiff.mp i.property).2; simp [merge, hi])
          (fun i hi => by
            have hib : i ∈ sB := by by_contra h; exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
            simp [merge, hib])
      · cases reqB
        · trivial
        · simp only [↓reduceIte] at hgB ⊢
          intro hcov; apply hgB; intro b
          obtain ⟨i, hi⟩ := hcov b
          by_cases hib : i ∈ sB
          · simp only [merge, dif_pos hib, Sum.inr.injEq] at hi; exact ⟨⟨i, hib⟩, hi⟩
          · simp only [merge, dif_neg hib] at hi; cases hi
    · rintro ⟨gA1, gB1⟩ _ ⟨gA2, gB2⟩ _ heq
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · have hi : i.val ∉ sB := (Finset.mem_sdiff.mp i.property).2
        have h := congrFun heq i.val
        simp only [merge, dif_neg hi, Sum.inl.injEq] at h; exact h
      · have h := congrFun heq i.val
        simp only [merge, dif_pos i.property, Sum.inr.injEq] at h; exact h
    · intro f hf
      have hpred := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
      have hpart : part f = sB := (Finset.mem_filter.mp hf).2
      have hL (i : sA) : ∃ a, f i.val = Sum.inl a := by
        have hi : i.val ∉ sB := (Finset.mem_sdiff.mp i.property).2
        cases hfi : f i.val with
        | inl a => exact ⟨a, rfl⟩
        | inr b =>
          exfalso; apply hi; rw [← hpart]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hfi]⟩
      have hR (i : sB) : ∃ b, f i.val = Sum.inr b := by
        have hi_mem : i.val ∈ part f := by rw [hpart]; exact i.property
        have hi : (f i.val).isRight = true := (Finset.mem_filter.mp hi_mem).2
        cases hfi : f i.val with
        | inl a => simp [hfi] at hi
        | inr b => exact ⟨b, rfl⟩
      let gA : sA → α := fun i => Classical.choose (hL i)
      let gB : sB → β := fun i => Classical.choose (hR i)
      have hmerge : merge gA gB = f := by
        funext i
        by_cases hib : i ∈ sB
        · simp only [merge, dif_pos hib, gB]; exact (Classical.choose_spec (hR ⟨i, hib⟩)).symm
        · simp only [merge, dif_neg hib, gA]
          exact (Classical.choose_spec (hL ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hib⟩⟩)).symm
      refine ⟨(gA, gB), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, hmerge⟩
      · intro f' hf'L hf'R
        rw [← hP_loc f f']
        · exact hpred.1
        · intro i
          by_cases hib : i ∈ sB
          · have hi_mem : i ∈ part f := by rw [hpart]; exact hib
            have hr1 : (f i).isRight = true := (Finset.mem_filter.mp hi_mem).2
            have hr2 : (f' i).isRight = true := hf'R i (by simp [sA, hib])
            cases h1 : f i <;> cases h2 : f' i <;> simp_all
          · have hiA : i ∈ sA := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hib⟩
            have h1 : f i = Sum.inl (gA ⟨i, hiA⟩) := Classical.choose_spec (hL ⟨i, hiA⟩)
            have h2 : f' i = Sum.inl (gA ⟨i, hiA⟩) := hf'L ⟨i, hiA⟩
            simp [h1, h2]
        · intro i a
          by_cases hib : i ∈ sB
          · have hi_mem : i ∈ part f := by rw [hpart]; exact hib
            have hr1 : (f i).isRight = true := (Finset.mem_filter.mp hi_mem).2
            have hr2 : (f' i).isRight = true := hf'R i (by simp [sA, hib])
            cases h1 : f i <;> cases h2 : f' i <;> simp_all
          · have hiA : i ∈ sA := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hib⟩
            have h1 : f i = Sum.inl (gA ⟨i, hiA⟩) := Classical.choose_spec (hL ⟨i, hiA⟩)
            have h2 : f' i = Sum.inl (gA ⟨i, hiA⟩) := hf'L ⟨i, hiA⟩
            rw [h1, h2]
      · cases reqB
        · trivial
        · simp only [↓reduceIte] at hpred ⊢
          intro hsurj; apply hpred.2; intro b
          obtain ⟨i, hi⟩ := hsurj b
          exact ⟨i.val, by rw [← hmerge]; simp [merge, dif_pos i.property, hi]⟩
  simp_rw [hsingle]
  have hpartU : (Finset.univ : Finset (Finset ι)) =
      (Finset.range (Fintype.card ι + 1)).biUnion (fun r => (Finset.univ : Finset ι).powersetCard r) := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, true_iff]
    exact ⟨s.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s), rfl⟩
  rw [hpartU, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun r _ => ?_
    have hconst : ∀ s ∈ (Finset.univ : Finset ι).powersetCard r,
        cP (Fintype.card ι - s.card) * (if reqB then nonSurjCnt s.card (Fintype.card β) else (Fintype.card β) ^ s.card) =
          cP (Fintype.card ι - r) * (if reqB then nonSurjCnt r (Fintype.card β) else (Fintype.card β) ^ r) := by
      intro s hs; rw [(Finset.mem_powersetCard.mp hs).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, smul_eq_mul]
    ring
  · intro i _ j _ hij
    change Disjoint _ _; rw [Finset.disjoint_left]; intro s hsi hsj
    exact hij ((Finset.mem_powersetCard.mp hsi).2.symm.trans (Finset.mem_powersetCard.mp hsj).2)

private theorem pCrossStep_get (k : Nat) (req : Bool) (uMax : Nat) (dp : List Nat) (n : Nat) (hn : n ≤ uMax) :
    listGetNat (pCrossStep k req uMax dp) n =
      ∑ r ∈ Finset.range (n + 1),
        listGetNat dp (n - r) * n.choose r * (if req then nonSurjCnt r k else k ^ r) := by
  unfold pCrossStep
  rw [listGetNat_map_range (uMax + 1) _ (Nat.lt_succ_of_le hn), list_sum_map_range]

private theorem card_nonSurj_3blocks.{u} {U : Type u} [Fintype U]
    (k0 k1 k2 : Nat) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2)
    (r0 r1 r2 : Bool) (uMax : Nat) (hu : Fintype.card U ≤ uMax) :
    let dp0 := (List.range (uMax + 1)).map fun r => if r = 0 then 1 else 0
    let dp := pCrossStep k2 r2 uMax (pCrossStep k1 r1 uMax (pCrossStep k0 r0 uMax dp0))
    (Finset.univ.filter (fun f : U → ((Empty ⊕ Fin k0) ⊕ Fin k1) ⊕ Fin k2 =>
      (if r0 then ¬ ∀ b : Fin k0, ∃ i, f i = Sum.inl (Sum.inl (Sum.inr b)) else True) ∧
      (if r1 then ¬ ∀ b : Fin k1, ∃ i, f i = Sum.inl (Sum.inr b) else True) ∧
      (if r2 then ¬ ∀ b : Fin k2, ∃ i, f i = Sum.inr b else True))).card =
    listGetNat dp (Fintype.card U) := by
  intro dp0 dp
  let dp1 := pCrossStep k0 r0 uMax dp0
  let dp2 := pCrossStep k1 r1 uMax dp1
  let P1 {ι : Type u} (f : ι → Empty ⊕ Fin k0) : Prop :=
    if r0 then ¬ ∀ b : Fin k0, ∃ i, f i = Sum.inr b else True
  let P2 {ι : Type u} (f : ι → (Empty ⊕ Fin k0) ⊕ Fin k1) : Prop :=
    (if r0 then ¬ ∀ b : Fin k0, ∃ i, f i = Sum.inl (Sum.inr b) else True) ∧
    (if r1 then ¬ ∀ b : Fin k1, ∃ i, f i = Sum.inr b else True)
  let P3 {ι : Type u} (f : ι → ((Empty ⊕ Fin k0) ⊕ Fin k1) ⊕ Fin k2) : Prop :=
    (if r0 then ¬ ∀ b : Fin k0, ∃ i, f i = Sum.inl (Sum.inl (Sum.inr b)) else True) ∧
    (if r1 then ¬ ∀ b : Fin k1, ∃ i, f i = Sum.inl (Sum.inr b) else True) ∧
    (if r2 then ¬ ∀ b : Fin k2, ∃ i, f i = Sum.inr b else True)
  have h1 {ι : Type u} [Fintype ι] (hn : Fintype.card ι ≤ uMax) :
      (Finset.univ.filter (P1 (ι := ι))).card = listGetNat dp1 (Fintype.card ι) := by
    rw [pCrossStep_get k0 r0 uMax dp0 _ hn]
    have h := card_split_avoid (ι := ι) (α := Empty) (β := Fin k0) (fun _ => True) r0
      (fun _ _ _ _ => Iff.rfl) (fun n => listGetNat dp0 n)
      (fun sA => by
        have hs : sA.card ≤ uMax := le_trans (Finset.card_le_univ sA) hn
        rw [show listGetNat dp0 sA.card = if sA.card = 0 then 1 else 0 from
          listGetNat_map_range (uMax + 1) _ (Nat.lt_succ_of_le hs)]
        simp only [imp_true_iff, Finset.filter_true, Finset.card_univ, Fintype.card_fun,
          Fintype.card_empty, Fintype.card_coe]
        cases sA.card <;> simp)
      ⟨⟨0, hk0⟩⟩
    simp only [Fintype.card_fin] at h
    rw [← h]; congr 1; ext f; simp [P1]
  have h2 {ι : Type u} [Fintype ι] (hn : Fintype.card ι ≤ uMax) :
      (Finset.univ.filter (P2 (ι := ι))).card = listGetNat dp2 (Fintype.card ι) := by
    rw [pCrossStep_get k1 r1 uMax dp1 _ hn]
    have h := card_split_avoid (ι := ι) (α := Empty ⊕ Fin k0) (β := Fin k1)
      (fun f => if r0 then ¬ ∀ b : Fin k0, ∃ i, f i = Sum.inl (Sum.inr b) else True) r1
      (fun f g _ hinl => by
        cases hr0 : r0
        · exact Iff.rfl
        · simp only [↓reduceIte]; constructor <;> intro h hcov <;> apply h <;> intro b <;>
            obtain ⟨i, hi⟩ := hcov b <;>
              first | exact ⟨i, (hinl i (Sum.inr b)).mp hi⟩ | exact ⟨i, (hinl i (Sum.inr b)).mpr hi⟩)
      (fun n => listGetNat dp1 n)
      (fun sA => by
        have hs : Fintype.card sA ≤ uMax := by rw [Fintype.card_coe]; exact le_trans (Finset.card_le_univ sA) hn
        rw [← Fintype.card_coe sA, ← h1 hs]; congr 1; ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P1]
        constructor
        · intro hall; cases hr0 : r0
          · trivial
          · simp only [hr0, ↓reduceIte] at hall ⊢; intro hcov
            let f : ι → (Empty ⊕ Fin k0) ⊕ Fin k1 := fun i =>
              if hi : i ∈ sA then Sum.inl (g ⟨i, hi⟩) else Sum.inr ⟨0, hk1⟩
            apply hall f (fun i => by simp [f, i.property]) (fun i hi => by simp [f, hi])
            intro b; obtain ⟨i, hi⟩ := hcov b; exact ⟨i.val, by simp [f, i.property, hi]⟩
        · intro hg f hfL hfR; cases hr0 : r0
          · trivial
          · simp only [hr0, ↓reduceIte] at hg ⊢; intro hcov; apply hg; intro b
            obtain ⟨i, hi⟩ := hcov b
            by_cases hia : i ∈ sA
            · rw [hfL ⟨i, hia⟩] at hi; injection hi with hi'; exact ⟨⟨i, hia⟩, hi'⟩
            · have hr := hfR i hia; rw [hi] at hr; cases hr)
      ⟨⟨0, hk1⟩⟩
    simpa [P2] using h
  rw [pCrossStep_get k2 r2 uMax dp2 _ hu]
  have h := card_split_avoid (ι := U) (α := (Empty ⊕ Fin k0) ⊕ Fin k1) (β := Fin k2)
    (fun f => (if r0 then ¬ ∀ b : Fin k0, ∃ i, f i = Sum.inl (Sum.inl (Sum.inr b)) else True) ∧
              (if r1 then ¬ ∀ b : Fin k1, ∃ i, f i = Sum.inl (Sum.inr b) else True)) r2
    (fun f g _ hinl => by
      refine and_congr ?_ ?_
      · cases hr0 : r0
        · exact Iff.rfl
        · simp only [↓reduceIte]; constructor <;> intro h hcov <;> apply h <;> intro b <;>
            obtain ⟨i, hi⟩ := hcov b <;> first | exact ⟨i, (hinl i _).mp hi⟩ | exact ⟨i, (hinl i _).mpr hi⟩
      · cases hr1 : r1
        · exact Iff.rfl
        · simp only [↓reduceIte]; constructor <;> intro h hcov <;> apply h <;> intro b <;>
            obtain ⟨i, hi⟩ := hcov b <;> first | exact ⟨i, (hinl i _).mp hi⟩ | exact ⟨i, (hinl i _).mpr hi⟩)
    (fun n => listGetNat dp2 n)
    (fun sA => by
      have hs : Fintype.card sA ≤ uMax := by rw [Fintype.card_coe]; exact le_trans (Finset.card_le_univ sA) hu
      rw [← Fintype.card_coe sA, ← h2 hs]; congr 1; ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P2]
      constructor
      · intro hall
        let f : U → ((Empty ⊕ Fin k0) ⊕ Fin k1) ⊕ Fin k2 := fun i =>
          if hi : i ∈ sA then Sum.inl (g ⟨i, hi⟩) else Sum.inr ⟨0, hk2⟩
        have hf := hall f (fun i => by simp [f, i.property]) (fun i hi => by simp [f, hi])
        refine ⟨?_, ?_⟩
        · cases hr0 : r0
          · trivial
          · simp only [hr0, ↓reduceIte] at hf ⊢; intro hcov; apply hf.1; intro b
            obtain ⟨i, hi⟩ := hcov b; exact ⟨i.val, by simp [f, i.property, hi]⟩
        · cases hr1 : r1
          · trivial
          · simp only [hr1, ↓reduceIte] at hf ⊢; intro hcov; apply hf.2; intro b
            obtain ⟨i, hi⟩ := hcov b; exact ⟨i.val, by simp [f, i.property, hi]⟩
      · intro hg f hfL hfR
        refine ⟨?_, ?_⟩
        · cases hr0 : r0
          · trivial
          · simp only [hr0, ↓reduceIte] at hg ⊢; intro hcov; apply hg.1; intro b
            obtain ⟨i, hi⟩ := hcov b
            by_cases hia : i ∈ sA
            · rw [hfL ⟨i, hia⟩] at hi; injection hi with hi'; exact ⟨⟨i, hia⟩, hi'⟩
            · have hr := hfR i hia; rw [hi] at hr; cases hr
        · cases hr1 : r1
          · trivial
          · simp only [hr1, ↓reduceIte] at hg ⊢; intro hcov; apply hg.2; intro b
            obtain ⟨i, hi⟩ := hcov b
            by_cases hia : i ∈ sA
            · rw [hfL ⟨i, hia⟩] at hi; injection hi with hi'; exact ⟨⟨i, hia⟩, hi'⟩
            · have hr := hfR i hia; rw [hi] at hr; cases hr)
    ⟨⟨0, hk2⟩⟩
  simpa [P3, and_assoc] using h

private theorem card_nonSurj_4blocks.{u} {U : Type u} [Fintype U]
    (k0 k1 k2 k3 : Nat) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3)
    (r0 r1 r2 r3 : Bool) (uMax : Nat) (hu : Fintype.card U ≤ uMax) :
    let dp0 := (List.range (uMax + 1)).map fun r => if r = 0 then 1 else 0
    let dp := pCrossStep k3 r3 uMax (pCrossStep k2 r2 uMax (pCrossStep k1 r1 uMax (pCrossStep k0 r0 uMax dp0)))
    (Finset.univ.filter (fun f : U → (((Empty ⊕ Fin k0) ⊕ Fin k1) ⊕ Fin k2) ⊕ Fin k3 =>
      (if r0 then ¬ ∀ b : Fin k0, ∃ i, f i = Sum.inl (Sum.inl (Sum.inl (Sum.inr b))) else True) ∧
      (if r1 then ¬ ∀ b : Fin k1, ∃ i, f i = Sum.inl (Sum.inl (Sum.inr b)) else True) ∧
      (if r2 then ¬ ∀ b : Fin k2, ∃ i, f i = Sum.inl (Sum.inr b) else True) ∧
      (if r3 then ¬ ∀ b : Fin k3, ∃ i, f i = Sum.inr b else True))).card =
    listGetNat dp (Fintype.card U) := by
  intro dp0 dp
  let dp3 := pCrossStep k2 r2 uMax (pCrossStep k1 r1 uMax (pCrossStep k0 r0 uMax dp0))
  rw [pCrossStep_get k3 r3 uMax dp3 _ hu]
  have h := card_split_avoid (ι := U) (α := ((Empty ⊕ Fin k0) ⊕ Fin k1) ⊕ Fin k2) (β := Fin k3)
    (fun f => (if r0 then ¬ ∀ b : Fin k0, ∃ i, f i = Sum.inl (Sum.inl (Sum.inl (Sum.inr b))) else True) ∧
              (if r1 then ¬ ∀ b : Fin k1, ∃ i, f i = Sum.inl (Sum.inl (Sum.inr b)) else True) ∧
              (if r2 then ¬ ∀ b : Fin k2, ∃ i, f i = Sum.inl (Sum.inr b) else True)) r3
    (fun f g _ hinl => by
      refine and_congr ?_ (and_congr ?_ ?_)
      · cases hr0 : r0
        · exact Iff.rfl
        · simp only [↓reduceIte]; constructor <;> intro h hcov <;> apply h <;> intro b <;>
            obtain ⟨i, hi⟩ := hcov b <;> first | exact ⟨i, (hinl i _).mp hi⟩ | exact ⟨i, (hinl i _).mpr hi⟩
      · cases hr1 : r1
        · exact Iff.rfl
        · simp only [↓reduceIte]; constructor <;> intro h hcov <;> apply h <;> intro b <;>
            obtain ⟨i, hi⟩ := hcov b <;> first | exact ⟨i, (hinl i _).mp hi⟩ | exact ⟨i, (hinl i _).mpr hi⟩
      · cases hr2 : r2
        · exact Iff.rfl
        · simp only [↓reduceIte]; constructor <;> intro h hcov <;> apply h <;> intro b <;>
            obtain ⟨i, hi⟩ := hcov b <;> first | exact ⟨i, (hinl i _).mp hi⟩ | exact ⟨i, (hinl i _).mpr hi⟩)
    (fun n => listGetNat dp3 n)
    (fun sA => by
      have hs : Fintype.card sA ≤ uMax := by rw [Fintype.card_coe]; exact le_trans (Finset.card_le_univ sA) hu
      rw [← Fintype.card_coe sA, ← card_nonSurj_3blocks (U := sA) k0 k1 k2 hk0 hk1 hk2 r0 r1 r2 uMax hs]
      congr 1; ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hall
        let f : U → (((Empty ⊕ Fin k0) ⊕ Fin k1) ⊕ Fin k2) ⊕ Fin k3 := fun i =>
          if hi : i ∈ sA then Sum.inl (g ⟨i, hi⟩) else Sum.inr ⟨0, hk3⟩
        have hf := hall f (fun i => by simp [f, i.property]) (fun i hi => by simp [f, hi])
        refine ⟨?_, ?_, ?_⟩
        · cases hr0 : r0
          · trivial
          · simp only [hr0, ↓reduceIte] at hf ⊢; intro hcov; apply hf.1; intro b
            obtain ⟨i, hi⟩ := hcov b; exact ⟨i.val, by simp [f, i.property, hi]⟩
        · cases hr1 : r1
          · trivial
          · simp only [hr1, ↓reduceIte] at hf ⊢; intro hcov; apply hf.2.1; intro b
            obtain ⟨i, hi⟩ := hcov b; exact ⟨i.val, by simp [f, i.property, hi]⟩
        · cases hr2 : r2
          · trivial
          · simp only [hr2, ↓reduceIte] at hf ⊢; intro hcov; apply hf.2.2; intro b
            obtain ⟨i, hi⟩ := hcov b; exact ⟨i.val, by simp [f, i.property, hi]⟩
      · intro hg f hfL hfR
        refine ⟨?_, ?_, ?_⟩
        · cases hr0 : r0
          · trivial
          · simp only [hr0, ↓reduceIte] at hg ⊢; intro hcov; apply hg.1; intro b
            obtain ⟨i, hi⟩ := hcov b
            by_cases hia : i ∈ sA
            · rw [hfL ⟨i, hia⟩] at hi; injection hi with hi'; exact ⟨⟨i, hia⟩, hi'⟩
            · have hr := hfR i hia; rw [hi] at hr; cases hr
        · cases hr1 : r1
          · trivial
          · simp only [hr1, ↓reduceIte] at hg ⊢; intro hcov; apply hg.2.1; intro b
            obtain ⟨i, hi⟩ := hcov b
            by_cases hia : i ∈ sA
            · rw [hfL ⟨i, hia⟩] at hi; injection hi with hi'; exact ⟨⟨i, hia⟩, hi'⟩
            · have hr := hfR i hia; rw [hi] at hr; cases hr
        · cases hr2 : r2
          · trivial
          · simp only [hr2, ↓reduceIte] at hg ⊢; intro hcov; apply hg.2.2; intro b
            obtain ⟨i, hi⟩ := hcov b
            by_cases hia : i ∈ sA
            · rw [hfL ⟨i, hia⟩] at hi; injection hi with hi'; exact ⟨⟨i, hia⟩, hi'⟩
            · have hr := hfR i hia; rw [hi] at hr; cases hr)
    ⟨⟨0, hk3⟩⟩
  simpa [and_assoc] using h

private def sibBlock14 (l₁ l₂ : Fin 16) (d : Fin 4) : Finset (Fin 16) :=
  (sibBlockFinset l₁ d).erase l₂

private theorem sibBlock14_card {l₁ l₂ : Fin 16} {bd : Fin 4} (hbd : inSibBlock bd l₁ l₂) (d : Fin 4) :
    (sibBlock14 l₁ l₂ d).card = if d = bd then 2 ^ (3 - d.val) - 1 else 2 ^ (3 - d.val) := by
  unfold sibBlock14
  by_cases h : d = bd
  · subst h
    have hmem : l₂ ∈ sibBlockFinset l₁ d := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbd⟩
    rw [if_pos rfl, Finset.card_erase_of_mem hmem, sibBlock_card]
  · rw [if_neg h, Finset.erase_eq_of_notMem, sibBlock_card]
    intro hmem
    exact h (inSibBlock_disjoint d bd l₁ l₂ (Finset.mem_filter.mp hmem).2 hbd)

private theorem card_nonSurj_L4_14.{u} {U : Type u} [Fintype U]
    {l₁ l₂ : Fin 16} {bd : Fin 4} (hbd : inSibBlock bd l₁ l₂)
    (S : Finset (Fin 4)) (buPos : Bool) (uMax : Nat) (hu : Fintype.card U ≤ uMax) :
    (Finset.univ.filter (fun f : U → {x : Fin 16 // x ≠ l₁ ∧ x ≠ l₂} =>
      ∀ d ∈ S, ¬ crossCoversBlock14 l₁ l₂ buPos f d)).card =
      listGetNat (pCross14DP bd.val (maskOfFinset S) (if buPos then 1 else 0) uMax) (Fintype.card U) := by
  have hS_lt : maskOfFinset S < 16 := by
    unfold maskOfFinset
    calc ∑ d ∈ S, (1 <<< d.val) ≤ ∑ d : Fin 4, (1 <<< d.val) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ < 16 := by decide
  let buN : Nat := if buPos then 1 else 0
  have hbuN : buN < 2 := by cases buPos <;> decide
  let act := if buN = 0 then maskOfFinset S &&& (15 - (1 <<< bd.val)) else maskOfFinset S
  have hact_bit (d : Fin 4) :
      ((act &&& (1 <<< d.val)) != 0) = true ↔ (d ∈ S ∧ (buPos = true ∨ bd ≠ d)) := by
    have h := act_bit_cert bd ⟨maskOfFinset S, hS_lt⟩ ⟨buN, hbuN⟩ d
    dsimp only at h
    change ((act &&& (1 <<< d.val)) != 0) = true ↔ _
    rw [h, Bool.and_eq_true, Bool.or_eq_true, maskOfFinset4_bit S d, decide_eq_true_eq]
    refine and_congr Iff.rfl ?_
    cases buPos <;> simp [buN, Fin.ext_iff]
  have hcov_iff (f : U → {x : Fin 16 // x ≠ l₁ ∧ x ≠ l₂}) (d : Fin 4)
      (hactive : buPos = true ∨ bd ≠ d) :
      crossCoversBlock14 l₁ l₂ buPos f d ↔
        ∀ x ∈ sibBlock14 l₁ l₂ d, ∃ i : U, (f i).val = x := by
    constructor
    · intro hcov x hx
      rcases Finset.mem_erase.mp hx with ⟨hxne, hxsib⟩
      rcases hcov x (Finset.mem_filter.mp hxsib).2 with ⟨_, rfl⟩ | hex
      · exact absurd rfl hxne
      · exact hex
    · intro hcov x hxsib
      by_cases hxl2 : x = l₂
      · subst hxl2
        rcases hactive with rfl | hne
        · exact Or.inl ⟨rfl, rfl⟩
        · exact absurd (inSibBlock_disjoint bd d l₁ x hbd hxsib) hne
      · exact Or.inr (hcov x (Finset.mem_erase.mpr ⟨hxl2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxsib⟩⟩))
  have hnot_cov_false (f : U → {x : Fin 16 // x ≠ l₁ ∧ x ≠ l₂}) :
      ¬ crossCoversBlock14 l₁ l₂ false f bd := by
    intro hcov
    rcases hcov l₂ hbd with ⟨hF, _⟩ | ⟨i, hi⟩
    · cases hF
    · exact (f i).property.2 hi
  have h4 (k0 k1 k2 k3 : Nat) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3)
      (hc0 : (sibBlock14 l₁ l₂ ⟨0, by decide⟩).card = k0)
      (hc1 : (sibBlock14 l₁ l₂ ⟨1, by decide⟩).card = k1)
      (hc2 : (sibBlock14 l₁ l₂ ⟨2, by decide⟩).card = k2)
      (hc3 : (sibBlock14 l₁ l₂ ⟨3, by decide⟩).card = k3) :
      let r0 := (act &&& 1) != 0; let r1 := (act &&& 2) != 0
      let r2 := (act &&& 4) != 0; let r3 := (act &&& 8) != 0
      let dp0 := (List.range (uMax + 1)).map fun r => if r = 0 then 1 else 0
      (Finset.univ.filter (fun f : U → {x : Fin 16 // x ≠ l₁ ∧ x ≠ l₂} =>
        ∀ d ∈ S, ¬ crossCoversBlock14 l₁ l₂ buPos f d)).card =
        listGetNat (pCrossStep k3 r3 uMax (pCrossStep k2 r2 uMax (pCrossStep k1 r1 uMax (pCrossStep k0 r0 uMax dp0))))
          (Fintype.card U) := by
    intro r0 r1 r2 r3 dp0
    rw [← card_nonSurj_4blocks (U := U) k0 k1 k2 k3 hk0 hk1 hk2 hk3 r0 r1 r2 r3 uMax hu]
    let eq0 : {x : Fin 16 // x ∈ sibBlock14 l₁ l₂ ⟨0, by decide⟩} ≃ Fin k0 :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hc0])
    let eq1 : {x : Fin 16 // x ∈ sibBlock14 l₁ l₂ ⟨1, by decide⟩} ≃ Fin k1 :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hc1])
    let eq2 : {x : Fin 16 // x ∈ sibBlock14 l₁ l₂ ⟨2, by decide⟩} ≃ Fin k2 :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hc2])
    let eq3 : {x : Fin 16 // x ∈ sibBlock14 l₁ l₂ ⟨3, by decide⟩} ≃ Fin k3 :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hc3])
    let T := (((Empty ⊕ Fin k0) ⊕ Fin k1) ⊕ Fin k2) ⊕ Fin k3
    let toT (x : {x : Fin 16 // x ≠ l₁ ∧ x ≠ l₂}) : T :=
      if h0 : inSibBlock ⟨0, by decide⟩ l₁ x.val then
        Sum.inl (Sum.inl (Sum.inl (Sum.inr (eq0 ⟨x.val, Finset.mem_erase.mpr ⟨x.property.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩⟩))))
      else if h1 : inSibBlock ⟨1, by decide⟩ l₁ x.val then
        Sum.inl (Sum.inl (Sum.inr (eq1 ⟨x.val, Finset.mem_erase.mpr ⟨x.property.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩⟩)))
      else if h2 : inSibBlock ⟨2, by decide⟩ l₁ x.val then
        Sum.inl (Sum.inr (eq2 ⟨x.val, Finset.mem_erase.mpr ⟨x.property.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩⟩))
      else
        have h3 : inSibBlock ⟨3, by decide⟩ l₁ x.val := by
          obtain ⟨d, hd⟩ := inSibBlock_exists_of_ne l₁ x.val x.property.1
          fin_cases d
          · exact absurd hd h0
          · exact absurd hd h1
          · exact absurd hd h2
          · exact hd
        Sum.inr (eq3 ⟨x.val, Finset.mem_erase.mpr ⟨x.property.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩⟩⟩)
    let ofT : T → {x : Fin 16 // x ≠ l₁ ∧ x ≠ l₂}
      | Sum.inl (Sum.inl (Sum.inl (Sum.inl e))) => Empty.elim e
      | Sum.inl (Sum.inl (Sum.inl (Sum.inr a))) =>
          ⟨(eq0.symm a).val, ne_of_inSibBlock ⟨0, by decide⟩ l₁ _ (Finset.mem_filter.mp (Finset.mem_erase.mp (eq0.symm a).property).2).2,
            (Finset.mem_erase.mp (eq0.symm a).property).1⟩
      | Sum.inl (Sum.inl (Sum.inr a)) =>
          ⟨(eq1.symm a).val, ne_of_inSibBlock ⟨1, by decide⟩ l₁ _ (Finset.mem_filter.mp (Finset.mem_erase.mp (eq1.symm a).property).2).2,
            (Finset.mem_erase.mp (eq1.symm a).property).1⟩
      | Sum.inl (Sum.inr a) =>
          ⟨(eq2.symm a).val, ne_of_inSibBlock ⟨2, by decide⟩ l₁ _ (Finset.mem_filter.mp (Finset.mem_erase.mp (eq2.symm a).property).2).2,
            (Finset.mem_erase.mp (eq2.symm a).property).1⟩
      | Sum.inr a =>
          ⟨(eq3.symm a).val, ne_of_inSibBlock ⟨3, by decide⟩ l₁ _ (Finset.mem_filter.mp (Finset.mem_erase.mp (eq3.symm a).property).2).2,
            (Finset.mem_erase.mp (eq3.symm a).property).1⟩
    have hT_left : ∀ x : {x : Fin 16 // x ≠ l₁ ∧ x ≠ l₂}, ofT (toT x) = x :=
      fun ⟨x, hx⟩ => by dsimp only [toT]; split_ifs <;> simp [ofT]
    have hT_right : ∀ t : T, toT (ofT t) = t := fun t => by
      rcases t with (((e | a) | a) | a) | a
      · exact Empty.elim e
      · dsimp only [ofT, toT]
        have h0 := (Finset.mem_filter.mp (Finset.mem_erase.mp (eq0.symm a).property).2).2
        rw [dif_pos h0]
        have hsub : (⟨(eq0.symm a).val, _⟩ : {x : Fin 16 // x ∈ sibBlock14 l₁ l₂ ⟨0, by decide⟩}) = eq0.symm a := Subtype.ext rfl
        rw [hsub, Equiv.apply_symm_apply]
      · dsimp only [ofT, toT]
        have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp (eq1.symm a).property).2).2
        have hn0 : ¬ inSibBlock ⟨0, by decide⟩ l₁ (eq1.symm a).val := fun h0 => by
          have := inSibBlock_disjoint ⟨0, by decide⟩ ⟨1, by decide⟩ l₁ _ h0 h1; cases this
        rw [dif_neg hn0, dif_pos h1]
        have hsub : (⟨(eq1.symm a).val, _⟩ : {x : Fin 16 // x ∈ sibBlock14 l₁ l₂ ⟨1, by decide⟩}) = eq1.symm a := Subtype.ext rfl
        rw [hsub, Equiv.apply_symm_apply]
      · dsimp only [ofT, toT]
        have h2 := (Finset.mem_filter.mp (Finset.mem_erase.mp (eq2.symm a).property).2).2
        have hn0 : ¬ inSibBlock ⟨0, by decide⟩ l₁ (eq2.symm a).val := fun h0 => by
          have := inSibBlock_disjoint ⟨0, by decide⟩ ⟨2, by decide⟩ l₁ _ h0 h2; cases this
        have hn1 : ¬ inSibBlock ⟨1, by decide⟩ l₁ (eq2.symm a).val := fun h1 => by
          have := inSibBlock_disjoint ⟨1, by decide⟩ ⟨2, by decide⟩ l₁ _ h1 h2; cases this
        rw [dif_neg hn0, dif_neg hn1, dif_pos h2]
        have hsub : (⟨(eq2.symm a).val, _⟩ : {x : Fin 16 // x ∈ sibBlock14 l₁ l₂ ⟨2, by decide⟩}) = eq2.symm a := Subtype.ext rfl
        rw [hsub, Equiv.apply_symm_apply]
      · dsimp only [ofT, toT]
        have h3 := (Finset.mem_filter.mp (Finset.mem_erase.mp (eq3.symm a).property).2).2
        have hn0 : ¬ inSibBlock ⟨0, by decide⟩ l₁ (eq3.symm a).val := fun h0 => by
          have := inSibBlock_disjoint ⟨0, by decide⟩ ⟨3, by decide⟩ l₁ _ h0 h3; cases this
        have hn1 : ¬ inSibBlock ⟨1, by decide⟩ l₁ (eq3.symm a).val := fun h1 => by
          have := inSibBlock_disjoint ⟨1, by decide⟩ ⟨3, by decide⟩ l₁ _ h1 h3; cases this
        have hn2 : ¬ inSibBlock ⟨2, by decide⟩ l₁ (eq3.symm a).val := fun h2 => by
          have := inSibBlock_disjoint ⟨2, by decide⟩ ⟨3, by decide⟩ l₁ _ h2 h3; cases this
        rw [dif_neg hn0, dif_neg hn1, dif_neg hn2]
        have hsub : (⟨(eq3.symm a).val, _⟩ : {x : Fin 16 // x ∈ sibBlock14 l₁ l₂ ⟨3, by decide⟩}) = eq3.symm a := Subtype.ext rfl
        rw [hsub, Equiv.apply_symm_apply]
    have hcov0 (f : U → {x : Fin 16 // x ≠ l₁ ∧ x ≠ l₂}) :
        (∀ x ∈ sibBlock14 l₁ l₂ ⟨0, by decide⟩, ∃ i, (f i).val = x) ↔
          ∀ b : Fin k0, ∃ i, toT (f i) = Sum.inl (Sum.inl (Sum.inl (Sum.inr b))) := by
      constructor
      · intro hc b; obtain ⟨i, hi⟩ := hc (eq0.symm b).val (eq0.symm b).property
        refine ⟨i, ?_⟩
        have hfi : f i = ofT (Sum.inl (Sum.inl (Sum.inl (Sum.inr b)))) := Subtype.ext hi
        rw [hfi]; exact hT_right (Sum.inl (Sum.inl (Sum.inl (Sum.inr b))))
      · intro hc x hx; obtain ⟨i, hi⟩ := hc (eq0 ⟨x, hx⟩)
        exact ⟨i, by have := congrArg (fun t => (ofT t).val) hi; rw [hT_left] at this; simpa [ofT] using this⟩
    have hcov1 (f : U → {x : Fin 16 // x ≠ l₁ ∧ x ≠ l₂}) :
        (∀ x ∈ sibBlock14 l₁ l₂ ⟨1, by decide⟩, ∃ i, (f i).val = x) ↔
          ∀ b : Fin k1, ∃ i, toT (f i) = Sum.inl (Sum.inl (Sum.inr b)) := by
      constructor
      · intro hc b; obtain ⟨i, hi⟩ := hc (eq1.symm b).val (eq1.symm b).property
        refine ⟨i, ?_⟩
        have hfi : f i = ofT (Sum.inl (Sum.inl (Sum.inr b))) := Subtype.ext hi
        rw [hfi]; exact hT_right (Sum.inl (Sum.inl (Sum.inr b)))
      · intro hc x hx; obtain ⟨i, hi⟩ := hc (eq1 ⟨x, hx⟩)
        exact ⟨i, by have := congrArg (fun t => (ofT t).val) hi; rw [hT_left] at this; simpa [ofT] using this⟩
    have hcov2 (f : U → {x : Fin 16 // x ≠ l₁ ∧ x ≠ l₂}) :
        (∀ x ∈ sibBlock14 l₁ l₂ ⟨2, by decide⟩, ∃ i, (f i).val = x) ↔
          ∀ b : Fin k2, ∃ i, toT (f i) = Sum.inl (Sum.inr b) := by
      constructor
      · intro hc b; obtain ⟨i, hi⟩ := hc (eq2.symm b).val (eq2.symm b).property
        refine ⟨i, ?_⟩
        have hfi : f i = ofT (Sum.inl (Sum.inr b)) := Subtype.ext hi
        rw [hfi]; exact hT_right (Sum.inl (Sum.inr b))
      · intro hc x hx; obtain ⟨i, hi⟩ := hc (eq2 ⟨x, hx⟩)
        exact ⟨i, by have := congrArg (fun t => (ofT t).val) hi; rw [hT_left] at this; simpa [ofT] using this⟩
    have hcov3 (f : U → {x : Fin 16 // x ≠ l₁ ∧ x ≠ l₂}) :
        (∀ x ∈ sibBlock14 l₁ l₂ ⟨3, by decide⟩, ∃ i, (f i).val = x) ↔
          ∀ b : Fin k3, ∃ i, toT (f i) = Sum.inr b := by
      constructor
      · intro hc b; obtain ⟨i, hi⟩ := hc (eq3.symm b).val (eq3.symm b).property
        refine ⟨i, ?_⟩
        have hfi : f i = ofT (Sum.inr b) := Subtype.ext hi
        rw [hfi]; exact hT_right (Sum.inr b)
      · intro hc x hx; obtain ⟨i, hi⟩ := hc (eq3 ⟨x, hx⟩)
        exact ⟨i, by have := congrArg (fun t => (ofT t).val) hi; rw [hT_left] at this; simpa [ofT] using this⟩
    have hiff (f : U → {x : Fin 16 // x ≠ l₁ ∧ x ≠ l₂}) :
        (∀ d ∈ S, ¬ crossCoversBlock14 l₁ l₂ buPos f d) ↔
          ((if r0 then ¬ ∀ b : Fin k0, ∃ i, toT (f i) = Sum.inl (Sum.inl (Sum.inl (Sum.inr b))) else True) ∧
           (if r1 then ¬ ∀ b : Fin k1, ∃ i, toT (f i) = Sum.inl (Sum.inl (Sum.inr b)) else True) ∧
           (if r2 then ¬ ∀ b : Fin k2, ∃ i, toT (f i) = Sum.inl (Sum.inr b) else True) ∧
           (if r3 then ¬ ∀ b : Fin k3, ∃ i, toT (f i) = Sum.inr b else True)) := by
      constructor
      · intro hall
        refine ⟨?_, ?_, ?_, ?_⟩
        · cases hr : r0
          · trivial
          · simp only [↓reduceIte]; have ⟨hS, ha⟩ := (hact_bit ⟨0, by decide⟩).mp hr
            rw [← hcov0, ← hcov_iff f ⟨0, by decide⟩ ha]; exact hall _ hS
        · cases hr : r1
          · trivial
          · simp only [↓reduceIte]; have ⟨hS, ha⟩ := (hact_bit ⟨1, by decide⟩).mp hr
            rw [← hcov1, ← hcov_iff f ⟨1, by decide⟩ ha]; exact hall _ hS
        · cases hr : r2
          · trivial
          · simp only [↓reduceIte]; have ⟨hS, ha⟩ := (hact_bit ⟨2, by decide⟩).mp hr
            rw [← hcov2, ← hcov_iff f ⟨2, by decide⟩ ha]; exact hall _ hS
        · cases hr : r3
          · trivial
          · simp only [↓reduceIte]; have ⟨hS, ha⟩ := (hact_bit ⟨3, by decide⟩).mp hr
            rw [← hcov3, ← hcov_iff f ⟨3, by decide⟩ ha]; exact hall _ hS
      · rintro ⟨h0, h1, h2, h3⟩ d hd
        by_cases ha : buPos = true ∨ bd ≠ d
        · have hbit : ((act &&& (1 <<< d.val)) != 0) = true := (hact_bit d).mpr ⟨hd, ha⟩
          rw [hcov_iff f d ha]
          fin_cases d
          · have hr : r0 = true := hbit; simp only [hr, ↓reduceIte] at h0; exact (hcov0 f).not.mpr h0
          · have hr : r1 = true := hbit; simp only [hr, ↓reduceIte] at h1; exact (hcov1 f).not.mpr h1
          · have hr : r2 = true := hbit; simp only [hr, ↓reduceIte] at h2; exact (hcov2 f).not.mpr h2
          · have hr : r3 = true := hbit; simp only [hr, ↓reduceIte] at h3; exact (hcov3 f).not.mpr h3
        · push Not at ha
          have hbuF : buPos = false := by cases buPos; rfl; exact absurd rfl ha.1
          have hdeq : bd = d := ha.2
          subst hbuF; subst hdeq; exact hnot_cov_false f
    refine Finset.card_bij (fun f _ => toT ∘ f) ?_ ?_ ?_
    · intro f hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff f).mp (Finset.mem_filter.mp hf).2⟩
    · intro f1 _ f2 _ heq; funext i
      have h := congrArg ofT (congrFun heq i)
      simpa only [Function.comp, hT_left] using h
    · intro g hg
      refine ⟨ofT ∘ g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff (ofT ∘ g)).mpr ?_⟩, ?_⟩
      · simpa only [Function.comp, hT_right] using (Finset.mem_filter.mp hg).2
      · funext i; exact hT_right (g i)
  have hbd_cases : bd.val = 0 ∨ bd.val = 1 ∨ bd.val = 2 ∨ bd.val = 3 := by omega
  rcases hbd_cases with hbd0 | hbd1 | hbd2 | hbd3
  · have hbd_eq : bd = ⟨0, by decide⟩ := Fin.ext hbd0
    subst hbd_eq
    exact h4 7 4 2 1 (by decide) (by decide) (by decide) (by decide)
      (by rw [sibBlock14_card hbd]; decide) (by rw [sibBlock14_card hbd]; decide)
      (by rw [sibBlock14_card hbd]; decide) (by rw [sibBlock14_card hbd]; decide)
  · have hbd_eq : bd = ⟨1, by decide⟩ := Fin.ext hbd1
    subst hbd_eq
    exact h4 8 3 2 1 (by decide) (by decide) (by decide) (by decide)
      (by rw [sibBlock14_card hbd]; decide) (by rw [sibBlock14_card hbd]; decide)
      (by rw [sibBlock14_card hbd]; decide) (by rw [sibBlock14_card hbd]; decide)
  · have hbd_eq : bd = ⟨2, by decide⟩ := Fin.ext hbd2
    subst hbd_eq
    exact h4 8 4 1 1 (by decide) (by decide) (by decide) (by decide)
      (by rw [sibBlock14_card hbd]; decide) (by rw [sibBlock14_card hbd]; decide)
      (by rw [sibBlock14_card hbd]; decide) (by rw [sibBlock14_card hbd]; decide)
  · have hbd_eq : bd = ⟨3, by decide⟩ := Fin.ext hbd3
    subst hbd_eq
    by_cases hzero : buPos = true ∧ (⟨3, by decide⟩ : Fin 4) ∈ S
    · rcases hzero with ⟨rfl, h3S⟩
      have hcond : buN ≠ 0 ∧ ((maskOfFinset S &&& 8) != 0) = true := by
        refine ⟨by decide, ?_⟩
        rw [show (8 : Nat) = 1 <<< (⟨3, by decide⟩ : Fin 4).val from rfl,
            maskOfFinset4_bit S ⟨3, by decide⟩, decide_eq_true_eq]
        exact h3S
      have hdp : pCross14DP 3 (maskOfFinset S) 1 uMax = List.replicate (uMax + 1) 0 := by
        change (if 1 ≠ 0 ∧ ((maskOfFinset S &&& 8) != 0) = true then List.replicate (uMax + 1) 0 else _) = _
        exact if_pos hcond
      rw [show (if true then 1 else 0) = 1 from rfl, hdp, listGetNat_replicate 0 (uMax + 1) (by omega)]
      rw [Finset.filter_eq_empty_iff.mpr, Finset.card_empty]
      intro f _ hnot
      apply hnot ⟨3, by decide⟩ h3S
      intro x hx
      exact Or.inl ⟨rfl, inSibBlock_3_uniq l₁ x l₂ hx hbd⟩
    · have hcond : ¬ (buN ≠ 0 ∧ ((maskOfFinset S &&& 8) != 0) = true) := by
        rintro ⟨hb1, hbit⟩
        have hbuT : buPos = true := by cases buPos; exact absurd rfl hb1; rfl
        have h3S : (⟨3, by decide⟩ : Fin 4) ∈ S := by
          rw [show (8 : Nat) = 1 <<< (⟨3, by decide⟩ : Fin 4).val from rfl,
              maskOfFinset4_bit S ⟨3, by decide⟩, decide_eq_true_eq] at hbit
          exact hbit
        exact hzero ⟨hbuT, h3S⟩
      let r0 := (act &&& 1) != 0; let r1 := (act &&& 2) != 0; let r2 := (act &&& 4) != 0
      let dp0 := (List.range (uMax + 1)).map fun r => if r = 0 then 1 else 0
      have hdp : pCross14DP 3 (maskOfFinset S) buN uMax =
          pCrossStep 2 r2 uMax (pCrossStep 4 r1 uMax (pCrossStep 8 r0 uMax dp0)) := by
        change (if buN ≠ 0 ∧ ((maskOfFinset S &&& 8) != 0) = true then _ else
          pCrossStep 2 r2 uMax (pCrossStep 4 r1 uMax (pCrossStep 8 r0 uMax dp0))) = _
        exact if_neg hcond
      change _ = listGetNat (pCross14DP 3 (maskOfFinset S) buN uMax) (Fintype.card U)
      rw [hdp, ← card_nonSurj_3blocks (U := U) 8 4 2 (by decide) (by decide) (by decide) r0 r1 r2 uMax hu]
      let eq0 : {x : Fin 16 // x ∈ sibBlock14 l₁ l₂ ⟨0, by decide⟩} ≃ Fin 8 :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, sibBlock14_card hbd]; decide)
      let eq1 : {x : Fin 16 // x ∈ sibBlock14 l₁ l₂ ⟨1, by decide⟩} ≃ Fin 4 :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, sibBlock14_card hbd]; decide)
      let eq2 : {x : Fin 16 // x ∈ sibBlock14 l₁ l₂ ⟨2, by decide⟩} ≃ Fin 2 :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, sibBlock14_card hbd]; decide)
      let T := ((Empty ⊕ Fin 8) ⊕ Fin 4) ⊕ Fin 2
      let toT (x : {x : Fin 16 // x ≠ l₁ ∧ x ≠ l₂}) : T :=
        if h0 : inSibBlock ⟨0, by decide⟩ l₁ x.val then
          Sum.inl (Sum.inl (Sum.inr (eq0 ⟨x.val, Finset.mem_erase.mpr ⟨x.property.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩⟩)))
        else if h1 : inSibBlock ⟨1, by decide⟩ l₁ x.val then
          Sum.inl (Sum.inr (eq1 ⟨x.val, Finset.mem_erase.mpr ⟨x.property.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩⟩))
        else
          have h2 : inSibBlock ⟨2, by decide⟩ l₁ x.val := by
            obtain ⟨d, hd⟩ := inSibBlock_exists_of_ne l₁ x.val x.property.1
            fin_cases d
            · exact absurd hd h0
            · exact absurd hd h1
            · exact hd
            · exact absurd (inSibBlock_3_uniq l₁ x.val l₂ hd hbd) x.property.2
          Sum.inr (eq2 ⟨x.val, Finset.mem_erase.mpr ⟨x.property.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩⟩)
      let ofT : T → {x : Fin 16 // x ≠ l₁ ∧ x ≠ l₂}
        | Sum.inl (Sum.inl (Sum.inl e)) => Empty.elim e
        | Sum.inl (Sum.inl (Sum.inr a)) =>
            ⟨(eq0.symm a).val, ne_of_inSibBlock ⟨0, by decide⟩ l₁ _ (Finset.mem_filter.mp (Finset.mem_erase.mp (eq0.symm a).property).2).2,
              (Finset.mem_erase.mp (eq0.symm a).property).1⟩
        | Sum.inl (Sum.inr a) =>
            ⟨(eq1.symm a).val, ne_of_inSibBlock ⟨1, by decide⟩ l₁ _ (Finset.mem_filter.mp (Finset.mem_erase.mp (eq1.symm a).property).2).2,
              (Finset.mem_erase.mp (eq1.symm a).property).1⟩
        | Sum.inr a =>
            ⟨(eq2.symm a).val, ne_of_inSibBlock ⟨2, by decide⟩ l₁ _ (Finset.mem_filter.mp (Finset.mem_erase.mp (eq2.symm a).property).2).2,
              (Finset.mem_erase.mp (eq2.symm a).property).1⟩
      have hT_left : ∀ x : {x : Fin 16 // x ≠ l₁ ∧ x ≠ l₂}, ofT (toT x) = x :=
        fun ⟨x, hx⟩ => by dsimp only [toT]; split_ifs <;> simp [ofT]
      have hT_right : ∀ t : T, toT (ofT t) = t := fun t => by
        rcases t with ((e | a) | a) | a
        · exact Empty.elim e
        · dsimp only [ofT, toT]
          have h0 := (Finset.mem_filter.mp (Finset.mem_erase.mp (eq0.symm a).property).2).2
          rw [dif_pos h0]
          have hsub : (⟨(eq0.symm a).val, _⟩ : {x : Fin 16 // x ∈ sibBlock14 l₁ l₂ ⟨0, by decide⟩}) = eq0.symm a := Subtype.ext rfl
          rw [hsub, Equiv.apply_symm_apply]
        · dsimp only [ofT, toT]
          have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp (eq1.symm a).property).2).2
          have hn0 : ¬ inSibBlock ⟨0, by decide⟩ l₁ (eq1.symm a).val := fun h0 => by
            have := inSibBlock_disjoint ⟨0, by decide⟩ ⟨1, by decide⟩ l₁ _ h0 h1; cases this
          rw [dif_neg hn0, dif_pos h1]
          have hsub : (⟨(eq1.symm a).val, _⟩ : {x : Fin 16 // x ∈ sibBlock14 l₁ l₂ ⟨1, by decide⟩}) = eq1.symm a := Subtype.ext rfl
          rw [hsub, Equiv.apply_symm_apply]
        · dsimp only [ofT, toT]
          have h2 := (Finset.mem_filter.mp (Finset.mem_erase.mp (eq2.symm a).property).2).2
          have hn0 : ¬ inSibBlock ⟨0, by decide⟩ l₁ (eq2.symm a).val := fun h0 => by
            have := inSibBlock_disjoint ⟨0, by decide⟩ ⟨2, by decide⟩ l₁ _ h0 h2; cases this
          have hn1 : ¬ inSibBlock ⟨1, by decide⟩ l₁ (eq2.symm a).val := fun h1 => by
            have := inSibBlock_disjoint ⟨1, by decide⟩ ⟨2, by decide⟩ l₁ _ h1 h2; cases this
          rw [dif_neg hn0, dif_neg hn1]
          have hsub : (⟨(eq2.symm a).val, _⟩ : {x : Fin 16 // x ∈ sibBlock14 l₁ l₂ ⟨2, by decide⟩}) = eq2.symm a := Subtype.ext rfl
          rw [hsub, Equiv.apply_symm_apply]
      have hcov0 (f : U → {x : Fin 16 // x ≠ l₁ ∧ x ≠ l₂}) :
          (∀ x ∈ sibBlock14 l₁ l₂ ⟨0, by decide⟩, ∃ i, (f i).val = x) ↔
            ∀ b : Fin 8, ∃ i, toT (f i) = Sum.inl (Sum.inl (Sum.inr b)) := by
        constructor
        · intro hc b; obtain ⟨i, hi⟩ := hc (eq0.symm b).val (eq0.symm b).property
          exact ⟨i, by have hfi : f i = ofT (Sum.inl (Sum.inl (Sum.inr b))) := Subtype.ext hi; rw [hfi]; exact hT_right (Sum.inl (Sum.inl (Sum.inr b)))⟩
        · intro hc x hx; obtain ⟨i, hi⟩ := hc (eq0 ⟨x, hx⟩)
          exact ⟨i, by have := congrArg (fun t => (ofT t).val) hi; rw [hT_left] at this; simpa [ofT] using this⟩
      have hcov1 (f : U → {x : Fin 16 // x ≠ l₁ ∧ x ≠ l₂}) :
          (∀ x ∈ sibBlock14 l₁ l₂ ⟨1, by decide⟩, ∃ i, (f i).val = x) ↔
            ∀ b : Fin 4, ∃ i, toT (f i) = Sum.inl (Sum.inr b) := by
        constructor
        · intro hc b; obtain ⟨i, hi⟩ := hc (eq1.symm b).val (eq1.symm b).property
          exact ⟨i, by have hfi : f i = ofT (Sum.inl (Sum.inr b)) := Subtype.ext hi; rw [hfi]; exact hT_right (Sum.inl (Sum.inr b))⟩
        · intro hc x hx; obtain ⟨i, hi⟩ := hc (eq1 ⟨x, hx⟩)
          exact ⟨i, by have := congrArg (fun t => (ofT t).val) hi; rw [hT_left] at this; simpa [ofT] using this⟩
      have hcov2 (f : U → {x : Fin 16 // x ≠ l₁ ∧ x ≠ l₂}) :
          (∀ x ∈ sibBlock14 l₁ l₂ ⟨2, by decide⟩, ∃ i, (f i).val = x) ↔
            ∀ b : Fin 2, ∃ i, toT (f i) = Sum.inr b := by
        constructor
        · intro hc b; obtain ⟨i, hi⟩ := hc (eq2.symm b).val (eq2.symm b).property
          exact ⟨i, by have hfi : f i = ofT (Sum.inr b) := Subtype.ext hi; rw [hfi]; exact hT_right (Sum.inr b)⟩
        · intro hc x hx; obtain ⟨i, hi⟩ := hc (eq2 ⟨x, hx⟩)
          exact ⟨i, by have := congrArg (fun t => (ofT t).val) hi; rw [hT_left] at this; simpa [ofT] using this⟩
      have hiff (f : U → {x : Fin 16 // x ≠ l₁ ∧ x ≠ l₂}) :
          (∀ d ∈ S, ¬ crossCoversBlock14 l₁ l₂ buPos f d) ↔
            ((if r0 then ¬ ∀ b : Fin 8, ∃ i, toT (f i) = Sum.inl (Sum.inl (Sum.inr b)) else True) ∧
             (if r1 then ¬ ∀ b : Fin 4, ∃ i, toT (f i) = Sum.inl (Sum.inr b) else True) ∧
             (if r2 then ¬ ∀ b : Fin 2, ∃ i, toT (f i) = Sum.inr b else True)) := by
        constructor
        · intro hall; refine ⟨?_, ?_, ?_⟩
          · cases hr : r0
            · trivial
            · simp only [↓reduceIte]; have ⟨hS, ha⟩ := (hact_bit ⟨0, by decide⟩).mp hr
              rw [← hcov0, ← hcov_iff f ⟨0, by decide⟩ ha]; exact hall _ hS
          · cases hr : r1
            · trivial
            · simp only [↓reduceIte]; have ⟨hS, ha⟩ := (hact_bit ⟨1, by decide⟩).mp hr
              rw [← hcov1, ← hcov_iff f ⟨1, by decide⟩ ha]; exact hall _ hS
          · cases hr : r2
            · trivial
            · simp only [↓reduceIte]; have ⟨hS, ha⟩ := (hact_bit ⟨2, by decide⟩).mp hr
              rw [← hcov2, ← hcov_iff f ⟨2, by decide⟩ ha]; exact hall _ hS
        · rintro ⟨h0, h1, h2⟩ d hd
          fin_cases d
          · have ha : buPos = true ∨ (⟨3, by decide⟩ : Fin 4) ≠ ⟨0, by decide⟩ := Or.inr (by decide)
            have hr : r0 = true := (hact_bit ⟨0, by decide⟩).mpr ⟨hd, ha⟩
            rw [hcov_iff f ⟨0, by decide⟩ ha]; simp only [hr, ↓reduceIte] at h0; exact (hcov0 f).not.mpr h0
          · have ha : buPos = true ∨ (⟨3, by decide⟩ : Fin 4) ≠ ⟨1, by decide⟩ := Or.inr (by decide)
            have hr : r1 = true := (hact_bit ⟨1, by decide⟩).mpr ⟨hd, ha⟩
            rw [hcov_iff f ⟨1, by decide⟩ ha]; simp only [hr, ↓reduceIte] at h1; exact (hcov1 f).not.mpr h1
          · have ha : buPos = true ∨ (⟨3, by decide⟩ : Fin 4) ≠ ⟨2, by decide⟩ := Or.inr (by decide)
            have hr : r2 = true := (hact_bit ⟨2, by decide⟩).mpr ⟨hd, ha⟩
            rw [hcov_iff f ⟨2, by decide⟩ ha]; simp only [hr, ↓reduceIte] at h2; exact (hcov2 f).not.mpr h2
          · have hbuF : buPos = false := by cases buPos; rfl; exact absurd ⟨rfl, hd⟩ hzero
            subst hbuF; exact hnot_cov_false f
      refine Finset.card_bij (fun f _ => toT ∘ f) ?_ ?_ ?_
      · intro f hf; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff f).mp (Finset.mem_filter.mp hf).2⟩
      · intro f1 _ f2 _ heq; funext i
        have h := congrArg ofT (congrFun heq i)
        simpa only [Function.comp, hT_left] using h
      · intro g hg
        refine ⟨ofT ∘ g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff (ofT ∘ g)).mpr ?_⟩, ?_⟩
        · simpa only [Function.comp, hT_right] using (Finset.mem_filter.mp hg).2
        · funext i; exact hT_right (g i)

/-! #### 5b. 4-Population Inclusion-Exclusion & Exact `allMiss` Cardinalities -/

private abbrev f40 : Fin 4 := ⟨0, by decide⟩
private abbrev f41 : Fin 4 := ⟨1, by decide⟩
private abbrev f42 : Fin 4 := ⟨2, by decide⟩
private abbrev f43 : Fin 4 := ⟨3, by decide⟩

private noncomputable def jointGames4 {K : Type*} [Fintype K] [DecidableEq K]
    (H Bo Op Up A B D C : Type*)
    [Fintype H] [Fintype Bo] [Fintype Op] [Fintype Up]
    [Fintype A] [Fintype B] [Fintype D] [Fintype C]
    (a : A → K → Prop) (b : B → K → Prop) (d : D → K → Prop) (c : (Up → C) → K → Prop) :
    Finset ((((H → A) × (Bo → B)) × (Op → D)) × (Up → C)) :=
  Finset.univ.filter fun p =>
    ∀ i : K, (∃ h, a (p.1.1.1 h) i) ∨ (∃ bo, b (p.1.1.2 bo) i) ∨ (∃ o, d (p.1.2 o) i) ∨ c p.2 i

private theorem mem_inf_iff' {α β : Type*} [Fintype β] [DecidableEq β]
    {s : Finset α} {f : α → Finset β} {x : β} :
    x ∈ s.inf f ↔ ∀ a ∈ s, x ∈ f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.inf_insert, ih]

private theorem jointGames4_card {K : Type*} [Fintype K] [DecidableEq K]
    (H Bo Op Up A B D C : Type*)
    [Fintype H] [Fintype Bo] [Fintype Op] [Fintype Up]
    [Fintype A] [Fintype B] [Fintype D] [Fintype C]
    (a : A → K → Prop) (b : B → K → Prop) (d : D → K → Prop) (c : (Up → C) → K → Prop) :
    ((jointGames4 H Bo Op Up A B D C a b d c).card : Int) =
      ∑ S ∈ (Finset.univ : Finset K).powerset,
        (-1 : Int) ^ S.card *
          (((allMiss a S).card : Int) ^ Fintype.card H *
           ((allMiss b S).card : Int) ^ Fintype.card Bo *
           ((allMiss d S).card : Int) ^ Fintype.card Op *
           ((Finset.univ.filter (fun f : Up → C => ∀ i ∈ S, ¬ c f i)).card : Int)) := by
  let bad (i : K) : Finset ((((H → A) × (Bo → B)) × (Op → D)) × (Up → C)) :=
    Finset.univ.filter fun x =>
      (∀ h, ¬ a (x.1.1.1 h) i) ∧ (∀ bo, ¬ b (x.1.1.2 bo) i) ∧ (∀ o, ¬ d (x.1.2 o) i) ∧ ¬ c x.2 i
  have hgame : jointGames4 H Bo Op Up A B D C a b d c = Finset.univ.inf (fun i => (bad i)ᶜ) := by
    ext p
    simp only [jointGames4, mem_inf_iff', Finset.mem_compl, bad, Finset.mem_filter, Finset.mem_univ,
      true_and, true_imp_iff]
    constructor <;> intro h i
    · intro hbad; rcases h i with ⟨x, hx⟩ | ⟨y, hy⟩ | ⟨z, hz⟩ | hw
      · exact hbad.1 x hx
      · exact hbad.2.1 y hy
      · exact hbad.2.2.1 z hz
      · exact hbad.2.2.2 hw
    · by_cases hx : ∃ x, a (p.1.1.1 x) i
      · exact Or.inl hx
      · push Not at hx
        by_cases hy : ∃ y, b (p.1.1.2 y) i
        · exact Or.inr (Or.inl hy)
        · push Not at hy
          by_cases hz : ∃ z, d (p.1.2 z) i
          · exact Or.inr (Or.inr (Or.inl hz))
          · push Not at hz
            exact Or.inr (Or.inr (Or.inr (by by_contra hw; exact h i ⟨hx, hy, hz, hw⟩)))
  rw [hgame, Finset.inclusion_exclusion_card_inf_compl]
  apply Finset.sum_congr rfl; intro S _
  have groups : S.inf bad =
      (((Fintype.piFinset (fun _ : H => allMiss a S)) ×ˢ (Fintype.piFinset (fun _ : Bo => allMiss b S))) ×ˢ
       (Fintype.piFinset (fun _ : Op => allMiss d S))) ×ˢ
      (Finset.univ.filter (fun f : Up → C => ∀ i ∈ S, ¬ c f i)) := by
    ext p
    simp only [mem_inf_iff', bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      allMiss, Fintype.mem_piFinset]
    constructor
    · intro h
      exact ⟨⟨⟨fun j i hi => (h i hi).1 j, fun j i hi => (h i hi).2.1 j⟩,
              fun j i hi => (h i hi).2.2.1 j⟩, fun i hi => (h i hi).2.2.2⟩
    · rintro ⟨⟨⟨x, y⟩, z⟩, w⟩ i hi
      exact ⟨fun j => x j i hi, fun j => y j i hi, fun j => z j i hi, w i hi⟩
  simp [groups, Finset.card_product, Fintype.card_piFinset]

private def hitMeetsGLVec {sh : BgsShape} (hm : sh.m = 4) (e : Fin 4 → Nat) (a : ValidCW sh) (d : Fin 4) : Prop :=
  e d ≤ (a.val ⟨d.val, by omega⟩).val

private def otherL2MeetsGLVec {sh : BgsShape} (hm : sh.m = 4) (l₁ l₂ : Fin 16) (e : Fin 4 → Nat)
    (a : ValidCW sh) (d : Fin 4) : Prop :=
  priorMeetsGL l₁ e l₂ (fun i => (a.val ⟨i.val, by omega⟩).val) d

private def other14MeetsGLVec {sh : BgsShape} (hm : sh.m = 4) (l₁ l₂ : Fin 16) (e : Fin 4 → Nat)
    (p : {x : Fin 16 // x ≠ l₁ ∧ x ≠ l₂} × ValidCW sh) (d : Fin 4) : Prop :=
  priorMeetsGL l₁ e p.1.val (fun i => (p.2.val ⟨i.val, by omega⟩).val) d

private theorem priorMeetsGL_anti (l x : Fin 16) (e1 e2 wi : Fin 4 → Nat) (d : Fin 4)
    (hle : e1 d ≤ e2 d) (h : priorMeetsGL l e2 x wi d) : priorMeetsGL l e1 x wi d := by
  rcases h with hsib | ⟨hsame, hw⟩
  · exact Or.inl hsib
  · exact Or.inr ⟨hsame, hle.trans hw⟩

private theorem mem_allMiss {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    {P : α → ι → Prop} {S : Finset ι} {a : α} :
    a ∈ allMiss P S ↔ ∀ j ∈ S, ¬ P a j := by
  unfold allMiss; simp

private theorem card_allMiss_hitMeetsGLVec {sh : BgsShape} (hm : sh.m = 4)
    (c0 c1 c2 c3 : Nat) (pf : List (List (List (List Nat))))
    (hc0 : sh.caps ⟨0, by omega⟩ = c0) (hc1 : sh.caps ⟨1, by omega⟩ = c1)
    (hc2 : sh.caps ⟨2, by omega⟩ = c2) (hc3 : sh.caps ⟨3, by omega⟩ = c3)
    (hpf : pref4N (c1 + 1) (c2 + 1) (c3 + 1) (indGrid4 c0 c1 c2 c3 sh.E) = pf)
    (e : Fin 4 → Nat) (he : ∀ k : Fin 4, e k ≤ sh.caps ⟨k.val, by omega⟩) (mask : Nat) :
    (allMiss (hitMeetsGLVec hm e) (finsetOfMask mask)).card =
      glVecA pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) mask (e f40) (e f41) (e f42) (e f43) := by
  let m0 := (mask &&& 1) != 0; let m1 := (mask &&& 2) != 0
  let m2 := (mask &&& 4) != 0; let m3 := (mask &&& 8) != 0
  let r0 := if m0 then e f40 else c0 + 1
  let r1 := if m1 then e f41 else c1 + 1
  let r2 := if m2 then e f42 else c2 + 1
  let r3 := if m3 then e f43 else c3 + 1
  have hf : allMiss (hitMeetsGLVec hm e) (finsetOfMask mask) =
      boundedCW sh (fun i => match i.val with | 0 => r0 | 1 => r1 | 2 => r2 | _ => r3) := by
    ext a
    simp only [mem_allMiss, boundedCW, Finset.mem_filter, Finset.mem_univ, true_and, hitMeetsGLVec]
    constructor
    · intro h i
      rcases i with ⟨iv, hiv⟩; have hiv4 : iv < 4 := by omega
      have hbit (k : Fin 4) : k ∈ finsetOfMask (n := 4) mask ↔ ((mask &&& (1 <<< k.val)) != 0) = true :=
        mem_finsetOfMask mask k
      interval_cases iv
      · dsimp only [r0, m0]; split_ifs with hb
        · exact lt_of_not_ge (h f40 ((hbit f40).mpr hb))
        · exact Nat.lt_succ_of_le (by simpa [hc0] using a.property.1 ⟨0, hiv⟩)
      · dsimp only [r1, m1]; split_ifs with hb
        · exact lt_of_not_ge (h f41 ((hbit f41).mpr hb))
        · exact Nat.lt_succ_of_le (by simpa [hc1] using a.property.1 ⟨1, hiv⟩)
      · dsimp only [r2, m2]; split_ifs with hb
        · exact lt_of_not_ge (h f42 ((hbit f42).mpr hb))
        · exact Nat.lt_succ_of_le (by simpa [hc2] using a.property.1 ⟨2, hiv⟩)
      · dsimp only [r3, m3]; split_ifs with hb
        · exact lt_of_not_ge (h f43 ((hbit f43).mpr hb))
        · exact Nat.lt_succ_of_le (by simpa [hc3] using a.property.1 ⟨3, hiv⟩)
    · intro h j hj
      have hjm := (mem_finsetOfMask mask j).mp hj
      fin_cases j
      · have hjm' : m0 = true := hjm
        have hlt := h ⟨0, by omega⟩; dsimp only [r0] at hlt; rw [if_pos hjm'] at hlt; exact not_le_of_gt hlt
      · have hjm' : m1 = true := hjm
        have hlt := h ⟨1, by omega⟩; dsimp only [r1] at hlt; rw [if_pos hjm'] at hlt; exact not_le_of_gt hlt
      · have hjm' : m2 = true := hjm
        have hlt := h ⟨2, by omega⟩; dsimp only [r2] at hlt; rw [if_pos hjm'] at hlt; exact not_le_of_gt hlt
      · have hjm' : m3 = true := hjm
        have hlt := h ⟨3, by omega⟩; dsimp only [r3] at hlt; rw [if_pos hjm'] at hlt; exact not_le_of_gt hlt
  rw [hf]
  have he0 : e f40 ≤ c0 := by simpa [hc0] using he f40
  have he1 : e f41 ≤ c1 := by simpa [hc1] using he f41
  have he2 : e f42 ≤ c2 := by simpa [hc2] using he f42
  have he3 : e f43 ≤ c3 := by simpa [hc3] using he f43
  exact card_boundedCW_eq_pfGrid4 hm c0 c1 c2 c3 pf hc0 hc1 hc2 hc3 hpf
    (by dsimp only [r0, m0]; split_ifs <;> omega) (by dsimp only [r1, m1]; split_ifs <;> omega)
    (by dsimp only [r2, m2]; split_ifs <;> omega) (by dsimp only [r3, m3]; split_ifs <;> omega)

private theorem card_allMiss_otherL2MeetsGLVec {sh : BgsShape} (hm : sh.m = 4)
    (c0 c1 c2 c3 : Nat) (pf : List (List (List (List Nat))))
    (hc0 : sh.caps ⟨0, by omega⟩ = c0) (hc1 : sh.caps ⟨1, by omega⟩ = c1)
    (hc2 : sh.caps ⟨2, by omega⟩ = c2) (hc3 : sh.caps ⟨3, by omega⟩ = c3)
    (hpf : pref4N (c1 + 1) (c2 + 1) (c3 + 1) (indGrid4 c0 c1 c2 c3 sh.E) = pf)
    {l₁ l₂ : Fin 16} {bd : Fin 4} (hbd : inSibBlock bd l₁ l₂)
    (e : Fin 4 → Nat) (he : ∀ k : Fin 4, e k ≤ sh.caps ⟨k.val, by omega⟩) (mask : Nat) :
    (allMiss (otherL2MeetsGLVec hm l₁ l₂ e) (finsetOfMask mask)).card =
      glVecP pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) bd.val mask (e f40) (e f41) (e f42) := by
  let S := finsetOfMask (n := 4) mask
  have hbit (k : Fin 4) : k ∈ S ↔ ((mask &&& (1 <<< k.val)) != 0) = true := mem_finsetOfMask mask k
  have he0 : e f40 ≤ c0 := by simpa [hc0] using he f40
  have he1 : e f41 ≤ c1 := by simpa [hc1] using he f41
  have he2 : e f42 ≤ c2 := by simpa [hc2] using he f42
  have hchar : allMiss (otherL2MeetsGLVec hm l₁ l₂ e) S =
      Finset.univ.filter (fun a : ValidCW sh =>
        (bd ∉ S) ∧ ∀ i : Fin sh.m, (a.val i).val <
          (if (⟨i.val, by omega⟩ : Fin 4) ∈ S ∧ i.val < bd.val then e ⟨i.val, by omega⟩ else sh.caps i + 1)) := by
    ext a
    simp only [mem_allMiss, Finset.mem_filter, Finset.mem_univ, true_and, otherL2MeetsGLVec, priorMeetsGL]
    constructor
    · intro h
      refine ⟨fun hdin => h bd hdin (Or.inl hbd), fun i => ?_⟩
      by_cases hi : (⟨i.val, by omega⟩ : Fin 4) ∈ S ∧ i.val < bd.val
      · rw [if_pos hi]
        have hsame := divDepth_before_gl l₁ l₂ bd ⟨i.val, by omega⟩ hbd hi.2
        have : ¬ (e ⟨i.val, by omega⟩ ≤ (a.val i).val) := fun hle => h ⟨i.val, by omega⟩ hi.1 (Or.inr ⟨hsame, hle⟩)
        omega
      · rw [if_neg hi]; exact Nat.lt_succ_of_le (a.property.1 i)
    · rintro ⟨hno, hlt⟩ j hj hmeet
      rcases lt_trichotomy j.val bd.val with hlt_d | heq_d | hgt_d
      · rcases hmeet with hsib | ⟨_, hle⟩
        · exact absurd (inSibBlock_disjoint j bd l₁ l₂ hsib hbd) (by intro h; rw [h] at hlt_d; omega)
        · have hi := hlt ⟨j.val, by omega⟩
          simp only [hj, hlt_d, and_self, ↓reduceIte] at hi
          exact not_le_of_gt hi hle
      · exact hno (Fin.ext heq_d ▸ hj)
      · have hafter := divDepth_after_gl l₁ l₂ bd j hbd hgt_d
        rcases hmeet with hsib | ⟨hsame, _⟩
        · exact hafter.1 hsib
        · exact hafter.2 hsame
  rw [hchar]
  by_cases hdin : bd ∈ S
  · rw [Finset.filter_eq_empty_iff.mpr (fun _ _ h => h.1 hdin), Finset.card_empty]
    have hbd_bit := (hbit bd).mp hdin
    fin_cases bd <;> (simp only [glVecP, Fin.val_zero, Fin.val_one, show (2 : Fin 4).val = 2 from rfl,
      show (3 : Fin 4).val = 3 from rfl, show (1 <<< 0 : Nat) = 1 from rfl, show (1 <<< 1 : Nat) = 2 from rfl,
      show (1 <<< 2 : Nat) = 4 from rfl, show (1 <<< 3 : Nat) = 8 from rfl] at hbd_bit ⊢; rw [if_pos hbd_bit])
  · have hstep : (Finset.univ.filter fun a : ValidCW sh =>
        (bd ∉ S) ∧ ∀ i : Fin sh.m, (a.val i).val <
          (if (⟨i.val, by omega⟩ : Fin 4) ∈ S ∧ i.val < bd.val then e ⟨i.val, by omega⟩ else sh.caps i + 1)).card =
        getGrid4 pf
          (if ((mask &&& 1) != 0) && decide (0 < bd.val) then e f40 else c0 + 1)
          (if ((mask &&& 2) != 0) && decide (1 < bd.val) then e f41 else c1 + 1)
          (if ((mask &&& 4) != 0) && decide (2 < bd.val) then e f42 else c2 + 1)
          (c3 + 1) := by
      rw [← card_boundedCW_eq_pfGrid4 hm c0 c1 c2 c3 pf hc0 hc1 hc2 hc3 hpf
        (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega) le_rfl]
      congr 1; ext a
      simp only [boundedCW, Finset.mem_filter, Finset.mem_univ, true_and, hdin, not_false_eq_true]
      refine forall_congr' fun i => ?_
      rcases i with ⟨iv, hiv⟩; have hiv4 : iv < 4 := by omega
      interval_cases iv
      · have hb : (f40 ∈ S ∧ 0 < bd.val) ↔ (((mask &&& 1) != 0) && decide (0 < bd.val)) = true := by
          rw [Bool.and_eq_true, decide_eq_true_eq, hbit f40]; exact Iff.rfl
        dsimp only; by_cases h : f40 ∈ S ∧ 0 < bd.val
        · rw [if_pos h, if_pos (hb.mp h)]; rfl
        · rw [if_neg h, if_neg (mt hb.mpr h), hc0]; rfl
      · have hb : (f41 ∈ S ∧ 1 < bd.val) ↔ (((mask &&& 2) != 0) && decide (1 < bd.val)) = true := by
          rw [Bool.and_eq_true, decide_eq_true_eq, hbit f41]; exact Iff.rfl
        dsimp only; by_cases h : f41 ∈ S ∧ 1 < bd.val
        · rw [if_pos h, if_pos (hb.mp h)]; rfl
        · rw [if_neg h, if_neg (mt hb.mpr h), hc1]; rfl
      · have hb : (f42 ∈ S ∧ 2 < bd.val) ↔ (((mask &&& 4) != 0) && decide (2 < bd.val)) = true := by
          rw [Bool.and_eq_true, decide_eq_true_eq, hbit f42]; exact Iff.rfl
        dsimp only; by_cases h : f42 ∈ S ∧ 2 < bd.val
        · rw [if_pos h, if_pos (hb.mp h)]; rfl
        · rw [if_neg h, if_neg (mt hb.mpr h), hc2]; rfl
      · have hno : ¬ (f43 ∈ S ∧ 3 < bd.val) := by omega
        dsimp only; rw [if_neg hno, hc3]; rfl
    rw [hstep]
    have hbd_bit : ¬ (((mask &&& (1 <<< bd.val)) != 0) = true) := mt (hbit bd).mpr hdin
    fin_cases bd <;> (
      simp only [glVecP, Fin.val_zero, Fin.val_one, show (2 : Fin 4).val = 2 from rfl, show (3 : Fin 4).val = 3 from rfl,
        show (1 <<< 0 : Nat) = 1 from rfl, show (1 <<< 1 : Nat) = 2 from rfl,
        show (1 <<< 2 : Nat) = 4 from rfl, show (1 <<< 3 : Nat) = 8 from rfl] at hbd_bit ⊢
      rw [if_neg hbd_bit]
      simp only [Nat.lt_irrefl, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        show (0 : Nat) < 1 from by decide, show (0 : Nat) < 2 from by decide, show (0 : Nat) < 3 from by decide,
        show (1 : Nat) < 2 from by decide, show (1 : Nat) < 3 from by decide, show (2 : Nat) < 3 from by decide,
        show ¬ (1 : Nat) < 0 from by decide, show ¬ (2 : Nat) < 0 from by decide, show ¬ (2 : Nat) < 1 from by decide,
        decide_true, Bool.and_true])

private theorem card_allMiss_other14MeetsGLVec {sh : BgsShape} (hm : sh.m = 4)
    (c0 c1 c2 c3 : Nat) (pf : List (List (List (List Nat))))
    (hc0 : sh.caps ⟨0, by omega⟩ = c0) (hc1 : sh.caps ⟨1, by omega⟩ = c1)
    (hc2 : sh.caps ⟨2, by omega⟩ = c2) (hc3 : sh.caps ⟨3, by omega⟩ = c3)
    (hpf : pref4N (c1 + 1) (c2 + 1) (c3 + 1) (indGrid4 c0 c1 c2 c3 sh.E) = pf)
    {l₁ l₂ : Fin 16} {bd : Fin 4} (hbd : inSibBlock bd l₁ l₂)
    (e : Fin 4 → Nat) (he : ∀ k : Fin 4, e k ≤ sh.caps ⟨k.val, by omega⟩) (mask : Nat) :
    (allMiss (other14MeetsGLVec hm l₁ l₂ e) (finsetOfMask mask)).card =
      glVecD14 pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) bd.val mask (e f40) (e f41) (e f42) := by
  let S := finsetOfMask (n := 4) mask
  let divD (x : {y : Fin 16 // y ≠ l₁ ∧ y ≠ l₂}) : Fin 4 :=
    Classical.choose (inSibBlock_exists_of_ne l₁ x.val x.property.1)
  have hdivD (x : {y : Fin 16 // y ≠ l₁ ∧ y ≠ l₂}) : inSibBlock (divD x) l₁ x.val :=
    Classical.choose_spec (inSibBlock_exists_of_ne l₁ x.val x.property.1)
  have hdivD_uniq (x : {y : Fin 16 // y ≠ l₁ ∧ y ≠ l₂}) (d : Fin 4) (hd : inSibBlock d l₁ x.val) : divD x = d :=
    inSibBlock_disjoint (divD x) d l₁ x.val (hdivD x) hd
  have hpart : allMiss (other14MeetsGLVec hm l₁ l₂ e) S =
      (Finset.univ : Finset (Fin 4)).biUnion fun d =>
        (Finset.univ.filter fun x : {y : Fin 16 // y ≠ l₁ ∧ y ≠ l₂} => divD x = d) ×ˢ
        (Finset.univ.filter fun a : ValidCW sh =>
          (d ∉ S) ∧
          ∀ i : Fin sh.m, (a.val i).val <
            (if (⟨i.val, by omega⟩ : Fin 4) ∈ S ∧ i.val < d.val then e ⟨i.val, by omega⟩ else sh.caps i + 1)) := by
    ext ⟨x, a⟩
    simp only [mem_allMiss, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_product,
      other14MeetsGLVec, priorMeetsGL]
    constructor
    · intro h
      refine ⟨divD x, rfl, fun hdin => h (divD x) hdin (Or.inl (hdivD x)), fun i => ?_⟩
      by_cases hi : (⟨i.val, by omega⟩ : Fin 4) ∈ S ∧ i.val < (divD x).val
      · rw [if_pos hi]
        have hsame := divDepth_before_gl l₁ x.val (divD x) ⟨i.val, by omega⟩ (hdivD x) hi.2
        have : ¬ (e ⟨i.val, by omega⟩ ≤ (a.val i).val) := fun hle => h ⟨i.val, by omega⟩ hi.1 (Or.inr ⟨hsame, hle⟩)
        omega
      · rw [if_neg hi]; exact Nat.lt_succ_of_le (a.property.1 i)
    · rintro ⟨d, rfl, hno, hlt⟩ j hj hmeet
      rcases lt_trichotomy j.val (divD x).val with hlt_d | heq_d | hgt_d
      · rcases hmeet with hsib | ⟨_, hle⟩
        · exact absurd (hdivD_uniq x j hsib) (by intro h; rw [h] at hlt_d; omega)
        · have hi := hlt ⟨j.val, by omega⟩
          simp only [hj, hlt_d, and_self, ↓reduceIte] at hi
          exact not_le_of_gt hi hle
      · exact hno (Fin.ext heq_d ▸ hj)
      · have hafter := divDepth_after_gl l₁ x.val (divD x) j (hdivD x) hgt_d
        rcases hmeet with hsib | ⟨hsame, _⟩
        · exact hafter.1 hsib
        · exact hafter.2 hsame
  rw [hpart, Finset.card_biUnion]
  · rw [Fin.sum_univ_four]
    have hcardX (d : Fin 4) :
        (Finset.univ.filter fun x : {y : Fin 16 // y ≠ l₁ ∧ y ≠ l₂} => divD x = d).card =
          (sibBlock14 l₁ l₂ d).card := by
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_erase.mpr ⟨x.property.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2 ▸ hdivD x⟩⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro y hy
        rcases Finset.mem_erase.mp hy with ⟨hyne2, hysib⟩
        have hsy := (Finset.mem_filter.mp hysib).2
        exact ⟨⟨y, ne_of_inSibBlock d l₁ y hsy, hyne2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdivD_uniq _ d hsy⟩, rfl⟩
    have hbit (k : Fin 4) : k ∈ S ↔ ((mask &&& (1 <<< k.val)) != 0) = true := mem_finsetOfMask mask k
    have he0 : e f40 ≤ c0 := by simpa [hc0] using he f40
    have he1 : e f41 ≤ c1 := by simpa [hc1] using he f41
    have he2 : e f42 ≤ c2 := by simpa [hc2] using he f42
    have hterm (d : Fin 4) :
        ((Finset.univ.filter fun x : {y : Fin 16 // y ≠ l₁ ∧ y ≠ l₂} => divD x = d) ×ˢ
         (Finset.univ.filter fun a : ValidCW sh =>
           (d ∉ S) ∧ ∀ i : Fin sh.m, (a.val i).val <
             (if (⟨i.val, by omega⟩ : Fin 4) ∈ S ∧ i.val < d.val then e ⟨i.val, by omega⟩ else sh.caps i + 1))).card =
        (if d = bd then 2 ^ (3 - d.val) - 1 else 2 ^ (3 - d.val)) *
          (if ((mask &&& (1 <<< d.val)) != 0) = true then 0
           else getGrid4 pf
            (if ((mask &&& 1) != 0) && decide (0 < d.val) then e f40 else c0 + 1)
            (if ((mask &&& 2) != 0) && decide (1 < d.val) then e f41 else c1 + 1)
            (if ((mask &&& 4) != 0) && decide (2 < d.val) then e f42 else c2 + 1)
            (c3 + 1)) := by
      rw [Finset.card_product, hcardX d, sibBlock14_card hbd d]
      by_cases hd : d ∈ S
      · rw [if_pos ((hbit d).mp hd), Finset.filter_eq_empty_iff.mpr (fun _ _ h => h.1 hd), Finset.card_empty]
      · rw [if_neg (mt (hbit d).mpr hd)]; congr 1
        rw [← card_boundedCW_eq_pfGrid4 hm c0 c1 c2 c3 pf hc0 hc1 hc2 hc3 hpf
          (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega) le_rfl]
        congr 1; ext a
        simp only [boundedCW, Finset.mem_filter, Finset.mem_univ, true_and, hd, not_false_eq_true]
        refine forall_congr' fun i => ?_
        rcases i with ⟨iv, hiv⟩; have hiv4 : iv < 4 := by omega
        interval_cases iv
        · have hb : (f40 ∈ S ∧ 0 < d.val) ↔ (((mask &&& 1) != 0) && decide (0 < d.val)) = true := by
            rw [Bool.and_eq_true, decide_eq_true_eq, hbit f40]; exact Iff.rfl
          dsimp only; by_cases h : f40 ∈ S ∧ 0 < d.val
          · rw [if_pos h, if_pos (hb.mp h)]; rfl
          · rw [if_neg h, if_neg (mt hb.mpr h), hc0]; rfl
        · have hb : (f41 ∈ S ∧ 1 < d.val) ↔ (((mask &&& 2) != 0) && decide (1 < d.val)) = true := by
            rw [Bool.and_eq_true, decide_eq_true_eq, hbit f41]; exact Iff.rfl
          dsimp only; by_cases h : f41 ∈ S ∧ 1 < d.val
          · rw [if_pos h, if_pos (hb.mp h)]; rfl
          · rw [if_neg h, if_neg (mt hb.mpr h), hc1]; rfl
        · have hb : (f42 ∈ S ∧ 2 < d.val) ↔ (((mask &&& 4) != 0) && decide (2 < d.val)) = true := by
            rw [Bool.and_eq_true, decide_eq_true_eq, hbit f42]; exact Iff.rfl
          dsimp only; by_cases h : f42 ∈ S ∧ 2 < d.val
          · rw [if_pos h, if_pos (hb.mp h)]; rfl
          · rw [if_neg h, if_neg (mt hb.mpr h), hc2]; rfl
        · have hno : ¬ (f43 ∈ S ∧ 3 < d.val) := by omega
          dsimp only; rw [if_neg hno, hc3]; rfl
    rw [hterm 0, hterm 1, hterm 2, hterm 3]
    unfold glVecD14; dsimp only
    fin_cases bd <;> simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one,
      show (2 : Fin 4).val = 2 from rfl, show (3 : Fin 4).val = 3 from rfl,
      show (1 <<< 0 : Nat) = 1 from rfl, show (1 <<< 1 : Nat) = 2 from rfl,
      show (1 <<< 2 : Nat) = 4 from rfl, show (1 <<< 3 : Nat) = 8 from rfl,
      show (2 ^ (3 - 0) : Nat) = 8 from rfl, show (2 ^ (3 - 1) : Nat) = 4 from rfl,
      show (2 ^ (3 - 2) : Nat) = 2 from rfl, show (2 ^ (3 - 3) : Nat) = 1 from rfl,
      show (8 - 1 : Nat) = 7 from rfl, show (4 - 1 : Nat) = 3 from rfl,
      show (2 - 1 : Nat) = 1 from rfl, show (1 - 1 : Nat) = 0 from rfl,
      show ((0 : Nat) = 0) ↔ True from by decide, show ((1 : Nat) = 1) ↔ True from by decide,
      show ((2 : Nat) = 2) ↔ True from by decide, show ((3 : Nat) = 3) ↔ True from by decide,
      show ¬ (0 : Nat) = 1 from by decide, show ¬ (0 : Nat) = 2 from by decide, show ¬ (0 : Nat) = 3 from by decide,
      show ¬ (1 : Nat) = 0 from by decide, show ¬ (1 : Nat) = 2 from by decide, show ¬ (1 : Nat) = 3 from by decide,
      show ¬ (2 : Nat) = 0 from by decide, show ¬ (2 : Nat) = 1 from by decide, show ¬ (2 : Nat) = 3 from by decide,
      show ¬ (3 : Nat) = 0 from by decide, show ¬ (3 : Nat) = 1 from by decide, show ¬ (3 : Nat) = 2 from by decide,
      Nat.lt_irrefl, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      show (0 : Nat) < 1 from by decide, show (0 : Nat) < 2 from by decide, show (0 : Nat) < 3 from by decide,
      show (1 : Nat) < 2 from by decide, show (1 : Nat) < 3 from by decide, show (2 : Nat) < 3 from by decide,
      show ¬ (1 : Nat) < 0 from by decide, show ¬ (2 : Nat) < 0 from by decide, show ¬ (2 : Nat) < 1 from by decide,
      decide_true, Bool.and_true]
  · intro d₁ _ d₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
    exact hne ((Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2.symm.trans
      (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).2)

/-! #### 5c. Exact Codeword Power Sums (`s14_1Val_eq_sum`, `s14_2Val_eq_sum`) -/

private theorem s14_1Val_eq_sum (is0 : Bool) (bd mask : Nat) (hbd : bd < 4) (hmask : mask < 16)
    {v bo op : Nat} (hsum : v + bo + op ≤ 6) :
    let sh := if is0 then shape0 else shapeM
    let hm : sh.m = 4 := by cases is0 <;> rfl
    let c0 := if is0 then 7 else 7
    let c1 := if is0 then 9 else 8
    let c2 := if is0 then 10 else 8
    let c3 := if is0 then 10 else 4
    let pf := if is0 then pfGrid0Lit else pfGridMLit
    (∑ w : ValidCW sh,
      let e0 := (w.val ⟨0, by omega⟩).val
      let e1 := (w.val ⟨1, by omega⟩).val
      let e2 := (w.val ⟨2, by omega⟩).val
      let e3 := (w.val ⟨3, by omega⟩).val
      (glVecA pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) mask e0 e1 e2 e3) ^ v *
      (glVecP pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) bd mask e0 e1 e2) ^ bo *
      (glVecD14 pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) bd mask e0 e1 e2) ^ op) =
      s14_1Val is0 bd mask v bo op := by
  intro sh hm c0 c1 c2 c3 pf
  let key (w : ValidCW sh) : Nat × Nat × Nat × Nat :=
    ((w.val ⟨0, by omega⟩).val, (w.val ⟨1, by omega⟩).val,
     (w.val ⟨2, by omega⟩).val, (w.val ⟨3, by omega⟩).val)
  let box := Finset.range (c0 + 1) ×ˢ Finset.range (c1 + 1) ×ˢ Finset.range (c2 + 1) ×ˢ Finset.range (c3 + 1)
  have hmaps : ∀ w ∈ (Finset.univ : Finset (ValidCW sh)), key w ∈ box := by
    intro w _
    have hbd_c (k : Fin 4) (c : Nat) (hc : sh.caps ⟨k.val, by omega⟩ = c) :
        (w.val ⟨k.val, by omega⟩).val < c + 1 := Nat.lt_succ_of_le (hc ▸ w.property.1 _)
    cases is0 <;> exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hbd_c f40 _ rfl),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hbd_c f41 _ rfl),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hbd_c f42 _ rfl),
      Finset.mem_range.mpr (hbd_c f43 _ rfl)⟩⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]; dsimp only [box]; simp_rw [Finset.sum_product]
  have hrew : ∀ e0 ∈ Finset.range (c0 + 1), ∀ e1 ∈ Finset.range (c1 + 1),
      ∀ e2 ∈ Finset.range (c2 + 1), ∀ e3 ∈ Finset.range (c3 + 1),
      (∑ w ∈ Finset.univ.filter (fun p => key p = (e0, e1, e2, e3)),
        (glVecA pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) mask (key w).1 (key w).2.1 (key w).2.2.1 (key w).2.2.2) ^ v *
        (glVecP pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) bd mask (key w).1 (key w).2.1 (key w).2.2.1) ^ bo *
        (glVecD14 pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) bd mask (key w).1 (key w).2.1 (key w).2.2.1) ^ op) =
      getGrid4 (indGrid4 c0 c1 c2 c3 sh.E) e0 e1 e2 e3 *
        (glVecA pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) mask e0 e1 e2 e3) ^ v *
        (glVecP pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) bd mask e0 e1 e2) ^ bo *
        (glVecD14 pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) bd mask e0 e1 e2) ^ op := by
    intro e0 h0 e1 h1 e2 h2 e3 h3
    simp only [Finset.mem_range] at h0 h1 h2 h3
    have hconst : ∑ w ∈ Finset.univ.filter (fun p => key p = (e0, e1, e2, e3)),
        (glVecA pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) mask (key w).1 (key w).2.1 (key w).2.2.1 (key w).2.2.2) ^ v *
        (glVecP pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) bd mask (key w).1 (key w).2.1 (key w).2.2.1) ^ bo *
        (glVecD14 pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) bd mask (key w).1 (key w).2.1 (key w).2.2.1) ^ op =
        (Finset.univ.filter (fun p => key p = (e0, e1, e2, e3))).card *
          ((glVecA pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) mask e0 e1 e2 e3) ^ v *
           (glVecP pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) bd mask e0 e1 e2) ^ bo *
           (glVecD14 pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) bd mask e0 e1 e2) ^ op) := by
      rw [Finset.sum_congr rfl (fun w hw => by rw [(Finset.mem_filter.mp hw).2]), Finset.sum_const, smul_eq_mul]
    rw [hconst, ← Nat.mul_assoc, ← Nat.mul_assoc]; congr 2
    rw [getGrid4_indGrid4 (by omega) (by omega) (by omega) (by omega)]
    by_cases hE : e0 + e1 + e2 + e3 = sh.E
    · rw [if_pos hE]
      have hcaps : sh.caps ⟨0, by omega⟩ = c0 ∧ sh.caps ⟨1, by omega⟩ = c1 ∧
          sh.caps ⟨2, by omega⟩ = c2 ∧ sh.caps ⟨3, by omega⟩ = c3 := by cases is0 <;> exact ⟨rfl, rfl, rfl, rfl⟩
      let w0 : ValidCW sh :=
        ⟨fun i => ⟨match i.val with | 0 => e0 | 1 => e1 | 2 => e2 | _ => e3,
          by
            rcases i with ⟨iv, hiv⟩; have hiv4 : iv < 4 := by omega
            interval_cases iv
            · change e0 < sh.E + 1; omega
            · change e1 < sh.E + 1; omega
            · change e2 < sh.E + 1; omega
            · change e3 < sh.E + 1; omega⟩,
         ⟨fun i => by
            rcases i with ⟨iv, hiv⟩; have hiv4 : iv < 4 := by omega
            interval_cases iv
            · simpa [hcaps.1] using (show e0 ≤ c0 by omega)
            · simpa [hcaps.2.1] using (show e1 ≤ c1 by omega)
            · simpa [hcaps.2.2.1] using (show e2 ≤ c2 by omega)
            · simpa [hcaps.2.2.2] using (show e3 ≤ c3 by omega),
          by
            have heq : ∑ i : Fin sh.m, (match i.val with | 0 => e0 | 1 => e1 | 2 => e2 | _ => e3) =
                ∑ i : Fin 4, (match i.val with | 0 => e0 | 1 => e1 | 2 => e2 | _ => e3) :=
              Fintype.sum_equiv (finCongr hm) _ _ fun _ => rfl
            change ∑ i : Fin sh.m, _ = sh.E; rw [heq, Fin.sum_univ_four]; exact hE⟩⟩
      have hsing : Finset.univ.filter (fun p : ValidCW sh => key p = (e0, e1, e2, e3)) = {w0} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hk; simp only [key, Prod.mk.injEq] at hk
          apply Subtype.ext; funext i; rcases i with ⟨iv, hiv⟩; have hiv4 : iv < 4 := by omega
          interval_cases iv <;> apply Fin.ext
          · exact hk.1
          · exact hk.2.1
          · exact hk.2.2.1
          · exact hk.2.2.2
        · rintro rfl; rfl
      rw [hsing, Finset.card_singleton]
    · rw [if_neg hE, Finset.filter_eq_empty_iff.mpr, Finset.card_empty]
      intro w _ hk; simp only [key, Prod.mk.injEq] at hk
      have hEs : ∑ i : Fin sh.m, (w.val i).val = sh.E := w.property.2
      have heq : ∑ i : Fin sh.m, (w.val i).val = ∑ i : Fin 4, (w.val ⟨i.val, by omega⟩).val :=
        Fintype.sum_equiv (finCongr hm) _ _ fun _ => rfl
      rw [heq, Fin.sum_univ_four] at hEs
      change (w.val ⟨0, by omega⟩).val + (w.val ⟨1, by omega⟩).val +
          (w.val ⟨2, by omega⟩).val + (w.val ⟨3, by omega⟩).val = sh.E at hEs
      rw [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2] at hEs
      exact hE hEs
  rw [Finset.sum_congr rfl fun e0 h0 => Finset.sum_congr rfl fun e1 h1 =>
        Finset.sum_congr rfl fun e2 h2 => Finset.sum_congr rfl fun e3 h3 => hrew e0 h0 e1 h1 e2 h2 e3 h3]
  cases is0
  · simp only [c0, c1, c2, c3, pf, sh, shapeM, Bool.false_eq_true, ↓reduceIte]
    rw [← sumGrid4AB_spec pfGridMLit 8 9 9 5 bd mask (indGrid4 7 8 8 4 10)
      reg4_pfGridM (reg4_indGrid4 7 8 8 4 10) (by decide) (by decide) hsum]
    have h1 := List.all_eq_true.mp s14_1_M_ok bd (List.mem_range.mpr hbd)
    have hok := of_decide_eq_true (List.all_eq_true.mp h1 mask (List.mem_range.mpr hmask))
    rw [hok]; rfl
  · simp only [c0, c1, c2, c3, pf, sh, shape0, ↓reduceIte]
    rw [← sumGrid4AB_spec pfGrid0Lit 8 10 11 11 bd mask (indGrid4 7 9 10 10 12)
      reg4_pfGrid0 (reg4_indGrid4 7 9 10 10 12) (by decide) (by decide) hsum]
    have h1 := List.all_eq_true.mp s14_1_0_ok bd (List.mem_range.mpr hbd)
    have hok := of_decide_eq_true (List.all_eq_true.mp h1 mask (List.mem_range.mpr hmask))
    rw [hok]; rfl

private theorem s14_2Val_eq_sum (is0 : Bool) (bd mask : Nat) (hbd : bd < 4) (hmask : mask < 16)
    {v bo op : Nat} (hsum : v + bo + op ≤ 6) :
    let sh := if is0 then shape0 else shapeM
    let hm : sh.m = 4 := by cases is0 <;> rfl
    let c0 := if is0 then 7 else 7
    let c1 := if is0 then 9 else 8
    let c2 := if is0 then 10 else 8
    let c3 := if is0 then 10 else 4
    let pf := if is0 then pfGrid0Lit else pfGridMLit
    (∑ wp : ValidCW sh × ValidCW sh,
      let e0 := max (wp.1.val ⟨0, by omega⟩).val (wp.2.val ⟨0, by omega⟩).val
      let e1 := max (wp.1.val ⟨1, by omega⟩).val (wp.2.val ⟨1, by omega⟩).val
      let e2 := max (wp.1.val ⟨2, by omega⟩).val (wp.2.val ⟨2, by omega⟩).val
      let e3 := max (wp.1.val ⟨3, by omega⟩).val (wp.2.val ⟨3, by omega⟩).val
      (glVecA pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) mask e0 e1 e2 e3) ^ v *
      (glVecP pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) bd mask e0 e1 e2) ^ bo *
      (glVecD14 pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) bd mask e0 e1 e2) ^ op) =
      s14_2Val is0 bd mask v bo op := by
  intro sh hm c0 c1 c2 c3 pf
  let mt := if is0 then mtGrid0Lit else mtGridMLit
  let key (wp : ValidCW sh × ValidCW sh) : Nat × Nat × Nat × Nat :=
    (max (wp.1.val ⟨0, by omega⟩).val (wp.2.val ⟨0, by omega⟩).val,
     max (wp.1.val ⟨1, by omega⟩).val (wp.2.val ⟨1, by omega⟩).val,
     max (wp.1.val ⟨2, by omega⟩).val (wp.2.val ⟨2, by omega⟩).val,
     max (wp.1.val ⟨3, by omega⟩).val (wp.2.val ⟨3, by omega⟩).val)
  let box := Finset.range (c0 + 1) ×ˢ Finset.range (c1 + 1) ×ˢ Finset.range (c2 + 1) ×ˢ Finset.range (c3 + 1)
  have hmaps : ∀ wp ∈ (Finset.univ : Finset (ValidCW sh × ValidCW sh)), key wp ∈ box := by
    intro ⟨w1, w2⟩ _
    have hbd_c (k : Fin 4) (c : Nat) (hc : sh.caps ⟨k.val, by omega⟩ = c) :
        max (w1.val ⟨k.val, by omega⟩).val (w2.val ⟨k.val, by omega⟩).val < c + 1 :=
      Nat.lt_succ_of_le (max_le (hc ▸ w1.property.1 _) (hc ▸ w2.property.1 _))
    cases is0 <;> exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hbd_c f40 _ rfl),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hbd_c f41 _ rfl),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hbd_c f42 _ rfl),
      Finset.mem_range.mpr (hbd_c f43 _ rfl)⟩⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]; dsimp only [box]; simp_rw [Finset.sum_product]
  have hrew : ∀ e0 ∈ Finset.range (c0 + 1), ∀ e1 ∈ Finset.range (c1 + 1),
      ∀ e2 ∈ Finset.range (c2 + 1), ∀ e3 ∈ Finset.range (c3 + 1),
      (∑ wp ∈ Finset.univ.filter (fun p => key p = (e0, e1, e2, e3)),
        (glVecA pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) mask (key wp).1 (key wp).2.1 (key wp).2.2.1 (key wp).2.2.2) ^ v *
        (glVecP pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) bd mask (key wp).1 (key wp).2.1 (key wp).2.2.1) ^ bo *
        (glVecD14 pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) bd mask (key wp).1 (key wp).2.1 (key wp).2.2.1) ^ op) =
      getGrid4 mt e0 e1 e2 e3 *
        (glVecA pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) mask e0 e1 e2 e3) ^ v *
        (glVecP pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) bd mask e0 e1 e2) ^ bo *
        (glVecD14 pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) bd mask e0 e1 e2) ^ op := by
    intro e0 h0 e1 h1 e2 h2 e3 h3
    simp only [Finset.mem_range] at h0 h1 h2 h3
    have hconst : ∑ wp ∈ Finset.univ.filter (fun p => key p = (e0, e1, e2, e3)),
        (glVecA pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) mask (key wp).1 (key wp).2.1 (key wp).2.2.1 (key wp).2.2.2) ^ v *
        (glVecP pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) bd mask (key wp).1 (key wp).2.1 (key wp).2.2.1) ^ bo *
        (glVecD14 pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) bd mask (key wp).1 (key wp).2.1 (key wp).2.2.1) ^ op =
        (Finset.univ.filter (fun p => key p = (e0, e1, e2, e3))).card *
          ((glVecA pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) mask e0 e1 e2 e3) ^ v *
           (glVecP pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) bd mask e0 e1 e2) ^ bo *
           (glVecD14 pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) bd mask e0 e1 e2) ^ op) := by
      rw [Finset.sum_congr rfl (fun wp hwp => by rw [(Finset.mem_filter.mp hwp).2]), Finset.sum_const, smul_eq_mul]
    rw [hconst, ← Nat.mul_assoc, ← Nat.mul_assoc]; congr 3
    have hmc : (Finset.univ.filter (fun p => key p = (e0, e1, e2, e3))).card = maxCount4 hm e0 e1 e2 e3 := by
      unfold maxCount4; congr 1; ext wp; simp [key]
    rw [hmc]
    cases is0
    · simp only [c0, c1, c2, c3, mt, Bool.false_eq_true, ↓reduceIte] at h0 h1 h2 h3 ⊢
      exact (getGrid4_mtGrid_eq (sh := shapeM) rfl 7 8 8 4 pfGridMLit mtGridMLit rfl rfl rfl rfl
        pfGridM_ok reg4_pfGridM reg4_mtGridM mtGridM_ok (e0 := e0) (e1 := e1) (e2 := e2) (e3 := e3)
        (by omega) (by omega) (by omega) (by omega)).symm
    · simp only [c0, c1, c2, c3, mt, ↓reduceIte] at h0 h1 h2 h3 ⊢
      exact (getGrid4_mtGrid_eq (sh := shape0) rfl 7 9 10 10 pfGrid0Lit mtGrid0Lit rfl rfl rfl rfl
        pfGrid0_ok reg4_pfGrid0 reg4_mtGrid0 mtGrid0_ok (e0 := e0) (e1 := e1) (e2 := e2) (e3 := e3)
        (by omega) (by omega) (by omega) (by omega)).symm
  rw [Finset.sum_congr rfl fun e0 h0 => Finset.sum_congr rfl fun e1 h1 =>
        Finset.sum_congr rfl fun e2 h2 => Finset.sum_congr rfl fun e3 h3 => hrew e0 h0 e1 h1 e2 h2 e3 h3]
  cases is0
  · simp only [c0, c1, c2, c3, pf, mt, Bool.false_eq_true, ↓reduceIte]
    rw [← sumGrid4AB_spec pfGridMLit 8 9 9 5 bd mask mtGridMLit reg4_pfGridM reg4_mtGridM (by decide) (by decide) hsum]
    have h1 := List.all_eq_true.mp s14_2_M_ok bd (List.mem_range.mpr hbd)
    have hok := of_decide_eq_true (List.all_eq_true.mp h1 mask (List.mem_range.mpr hmask))
    rw [hok]; rfl
  · simp only [c0, c1, c2, c3, pf, mt, ↓reduceIte]
    rw [← sumGrid4AB_spec pfGrid0Lit 8 10 11 11 bd mask mtGrid0Lit reg4_pfGrid0 reg4_mtGrid0 (by decide) (by decide) hsum]
    have h1 := List.all_eq_true.mp s14_2_0_ok bd (List.mem_range.mpr hbd)
    have hok := of_decide_eq_true (List.all_eq_true.mp h1 mask (List.mem_range.mpr hmask))
    rw [hok]; rfl

/-! #### 5d. `NePair` Fiber Partition & Main Theorems (`guardlessLocal1ABBound256`, `guardlessLocal2ABBound256`) -/

private theorem card_ne2_fin16 {l₁ l₂ : Fin 16} (hne : l₁ ≠ l₂) :
    Fintype.card {x : Fin 16 // x ≠ l₁ ∧ x ≠ l₂} = 14 := by
  rw [Fintype.card_subtype]
  have heq : (Finset.univ.filter fun x : Fin 16 => x ≠ l₁ ∧ x ≠ l₂) =
      ((Finset.univ : Finset (Fin 16)).erase l₁).erase l₂ := by
    ext x; simp [Finset.mem_erase, and_comm]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

private theorem card_nePair_fin16 :
    Fintype.card {p : Fin 16 × Fin 16 // p.1 ≠ p.2} = 240 := by
  rw [Fintype.card_subtype]
  have h : ∀ (d1 d2 : DecidablePred (fun p : Fin 16 × Fin 16 => p.1 ≠ p.2)),
      (@Finset.filter _ _ d1 Finset.univ).card = (@Finset.filter _ _ d2 Finset.univ).card :=
    fun _ _ => congrArg Finset.card (by ext p; simp)
  rw [h _ _]; exact card_nePair_filter

private theorem card_nePair_bd (bd : Fin 4) :
    (Finset.univ.filter fun lp : {p : Fin 16 × Fin 16 // p.1 ≠ p.2} =>
      inSibBlock bd lp.val.1 lp.val.2).card = 16 * wtBD bd.val := by
  have h : ∀ (d1 d2 : DecidablePred (fun p : Fin 16 × Fin 16 => inSibBlock bd p.1 p.2)),
      (@Finset.filter _ _ d1 Finset.univ).card = (@Finset.filter _ _ d2 Finset.univ).card :=
    fun _ _ => congrArg Finset.card (by ext p; simp)
  rw [← card_nePair_bd_filter bd, ← h _ _]
  refine Finset.card_bij (fun lp _ => lp.val) ?_ ?_ ?_
  · intro lp hlp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hlp).2⟩
  · intro _ _ _ _ heq; exact Subtype.ext heq
  · intro p hp
    have hs := (Finset.mem_filter.mp hp).2
    exact ⟨⟨p, (ne_of_inSibBlock bd p.1 p.2 hs).symm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩

private theorem sum_nePair_by_bd {M : Type*} [AddCommMonoid M]
    (f : {p : Fin 16 × Fin 16 // p.1 ≠ p.2} → M) (g : Nat → M)
    (hfg : ∀ (lp : {p : Fin 16 × Fin 16 // p.1 ≠ p.2}) (bd : Fin 4),
      inSibBlock bd lp.val.1 lp.val.2 → f lp = g bd.val) :
    (∑ lp : {p : Fin 16 × Fin 16 // p.1 ≠ p.2}, f lp) =
      ∑ bd ∈ Finset.range 4, (16 * wtBD bd) • g bd := by
  let divP (lp : {p : Fin 16 × Fin 16 // p.1 ≠ p.2}) : Fin 4 :=
    Classical.choose (inSibBlock_exists_of_ne lp.val.1 lp.val.2 lp.property.symm)
  have hdivP (lp : {p : Fin 16 × Fin 16 // p.1 ≠ p.2}) : inSibBlock (divP lp) lp.val.1 lp.val.2 :=
    Classical.choose_spec (inSibBlock_exists_of_ne lp.val.1 lp.val.2 lp.property.symm)
  have hdivP_uniq (lp : {p : Fin 16 × Fin 16 // p.1 ≠ p.2}) (bd : Fin 4)
      (hbd : inSibBlock bd lp.val.1 lp.val.2) : divP lp = bd :=
    inSibBlock_disjoint (divP lp) bd lp.val.1 lp.val.2 (hdivP lp) hbd
  rw [← Finset.sum_fiberwise_of_maps_to (g := divP) (t := (Finset.univ : Finset (Fin 4)))
    (fun _ _ => Finset.mem_univ _)]
  have h1 : (∑ j : Fin 4, ∑ lp ∈ Finset.univ.filter (fun p => divP p = j), f lp) =
      ∑ bd ∈ Finset.range 4,
        if h : bd < 4 then ∑ lp ∈ Finset.univ.filter (fun p => divP p = ⟨bd, h⟩), f lp else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dif_pos j.isLt]
  rw [h1]
  refine Finset.sum_congr rfl fun bd hbd => ?_
  have hbd4 : bd < 4 := Finset.mem_range.mp hbd
  rw [dif_pos hbd4]
  have hfilt : (Finset.univ.filter fun lp : {p : Fin 16 × Fin 16 // p.1 ≠ p.2} => divP lp = ⟨bd, hbd4⟩) =
      (Finset.univ.filter fun lp : {p : Fin 16 × Fin 16 // p.1 ≠ p.2} => inSibBlock ⟨bd, hbd4⟩ lp.val.1 lp.val.2) := by
    ext lp; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h ▸ hdivP lp, fun h => hdivP_uniq lp ⟨bd, hbd4⟩ h⟩
  rw [hfilt, Finset.sum_congr rfl (fun lp hlp => hfg lp ⟨bd, hbd4⟩ (Finset.mem_filter.mp hlp).2),
      Finset.sum_const, card_nePair_bd ⟨bd, hbd4⟩]

private theorem neg_one_pow_eq_if (k : Nat) :
    (if k % 2 = 1 then (-1 : Int) else 1) = (-1 : Int) ^ k := by
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · simp [← two_mul, pow_mul]
  · simp [show (2 * t + 1) % 2 = 1 by omega, pow_succ, pow_mul]

private theorem neg_one_pow_pop_eq_sgMask (mask : Nat) (hmask : mask < 16) :
    (-1 : Int) ^ ((finsetOfMask (n := 4) mask).card) = sgMask mask := by
  rw [finsetOfMask_card_eq_pop 4 (Or.inr rfl) mask hmask]
  have hpop := pop4_eq_foldl ⟨mask, hmask⟩
  dsimp only at hpop
  rw [← hpop, ← neg_one_pow_eq_if]; rfl

/-- 1-target 14-leaf `NePair`-averaged Model E guardless local coverage upper bound at `2^256` precision. -/
theorem guardlessLocal1ABBound256 (is0 : Bool) (buPos : Bool)
    (H Bo Op Up : Type*) [Fintype H] [Fintype Bo] [Fintype Op] [Fintype Up] :
    let sh := if is0 then shape0 else shapeM
    let hm : sh.m = 4 := by cases is0 <;> rfl
    let N : Nat := if is0 then 402 else 212
    let v := Fintype.card H
    let bo := Fintype.card Bo
    let op := Fintype.card Op
    let up := Fintype.card Up
    ((∑ lp : {p : Fin 16 × Fin 16 // p.1 ≠ p.2},
        ∑ w : ValidCW sh,
          (Finset.univ.filter (fun q : ((((H → ValidCW sh) × (Bo → ValidCW sh)) ×
              (Op → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × ValidCW sh)) ×
              (Up → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2})) =>
            ∀ d : Fin 4,
              (∃ h, hitMeetsGL hm w (q.1.1.1 h) d) ∨
              (∃ b', otherL2MeetsGL hm lp.val.1 lp.val.2 w (q.1.1.2 b') d) ∨
              (∃ o', other14MeetsGL hm lp.val.1 lp.val.2 w (q.1.2 o') d) ∨
              crossCoversBlock14 lp.val.1 lp.val.2 buPos q.2 d)).card : ℚ) /
      (240 * (N : ℚ) ^ (v + bo + op + 1) * (14 : ℚ) ^ (op + up))) ≤
      (loc1AB256 is0 v bo op (if buPos then 1 else 0) up : ℚ) / (PUNIT : ℚ) := by
  intro sh hm N v bo op up
  have hcard_sh : Fintype.card (ValidCW sh) = N := by
    cases is0; exact card_validCW_shapeM; exact card_validCW_shape0
  have hden_pos : (0 : ℚ) < 240 * (N : ℚ) ^ (v + bo + op + 1) * (14 : ℚ) ^ (op + up) := by
    cases is0 <;> dsimp only [N] <;> positivity
  have hnat_bound : (∑ lp : {p : Fin 16 × Fin 16 // p.1 ≠ p.2},
      ∑ w : ValidCW sh,
        (Finset.univ.filter (fun q : ((((H → ValidCW sh) × (Bo → ValidCW sh)) ×
            (Op → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × ValidCW sh)) ×
            (Up → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2})) =>
          ∀ d : Fin 4,
            (∃ h, hitMeetsGL hm w (q.1.1.1 h) d) ∨
            (∃ b', otherL2MeetsGL hm lp.val.1 lp.val.2 w (q.1.1.2 b') d) ∨
            (∃ o', other14MeetsGL hm lp.val.1 lp.val.2 w (q.1.2 o') d) ∨
            crossCoversBlock14 lp.val.1 lp.val.2 buPos q.2 d)).card) ≤
      240 * N ^ (v + bo + op + 1) * 14 ^ (op + up) := by
    calc _ ≤ ∑ lp : {p : Fin 16 × Fin 16 // p.1 ≠ p.2},
              ∑ _w : ValidCW sh,
                Fintype.card ((((H → ValidCW sh) × (Bo → ValidCW sh)) ×
                  (Op → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × ValidCW sh)) ×
                  (Up → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2})) :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => (Finset.card_le_univ _).trans_eq Finset.card_univ
      _ = ∑ lp : {p : Fin 16 × Fin 16 // p.1 ≠ p.2}, N ^ (v + bo + op + 1) * 14 ^ (op + up) := by
          refine Finset.sum_congr rfl fun lp _ => ?_
          simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_fun,
            hcard_sh, card_ne2_fin16 lp.property, mul_pow, pow_add, pow_one]
          ring
      _ = 240 * N ^ (v + bo + op + 1) * 14 ^ (op + up) := by
          rw [Finset.sum_const, Finset.card_univ, card_nePair_fin16, smul_eq_mul]; ring
  by_cases hrange : v + bo + op ≤ 6 ∧ up ≤ Q_PAIR
  · rcases hrange with ⟨hsum, hu⟩
    let buN : Nat := if buPos then 1 else 0
    have hbuN : buN < 2 := by cases buPos <;> decide
    let c0 := if is0 then 7 else 7
    let c1 := if is0 then 9 else 8
    let c2 := if is0 then 10 else 8
    let c3 := if is0 then 10 else 4
    let pf := if is0 then pfGrid0Lit else pfGridMLit
    have hper_lp (lp : {p : Fin 16 × Fin 16 // p.1 ≠ p.2}) (bd : Fin 4)
        (hbd : inSibBlock bd lp.val.1 lp.val.2) :
        ((∑ w : ValidCW sh,
            (Finset.univ.filter (fun q : ((((H → ValidCW sh) × (Bo → ValidCW sh)) ×
                (Op → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × ValidCW sh)) ×
                (Up → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2})) =>
              ∀ d : Fin 4,
                (∃ h, hitMeetsGL hm w (q.1.1.1 h) d) ∨
                (∃ b', otherL2MeetsGL hm lp.val.1 lp.val.2 w (q.1.1.2 b') d) ∨
                (∃ o', other14MeetsGL hm lp.val.1 lp.val.2 w (q.1.2 o') d) ∨
                crossCoversBlock14 lp.val.1 lp.val.2 buPos q.2 d)).card : Nat) : Int) =
        ∑ mask ∈ Finset.range 16,
          sgMask mask * ((pc14Val bd.val mask buN up : Int) * (s14_1Val is0 bd.val mask v bo op : Int)) := by
      rw [Nat.cast_sum]
      have hw (w : ValidCW sh) :
          ((Finset.univ.filter (fun q : ((((H → ValidCW sh) × (Bo → ValidCW sh)) ×
              (Op → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × ValidCW sh)) ×
              (Up → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2})) =>
            ∀ d : Fin 4,
              (∃ h, hitMeetsGL hm w (q.1.1.1 h) d) ∨
              (∃ b', otherL2MeetsGL hm lp.val.1 lp.val.2 w (q.1.1.2 b') d) ∨
              (∃ o', other14MeetsGL hm lp.val.1 lp.val.2 w (q.1.2 o') d) ∨
              crossCoversBlock14 lp.val.1 lp.val.2 buPos q.2 d)).card : Int) =
          ∑ mask ∈ Finset.range 16,
            sgMask mask * ((pc14Val bd.val mask buN up : Int) *
              (((glVecA pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) mask
                  (w.val ⟨0, by omega⟩).val (w.val ⟨1, by omega⟩).val
                  (w.val ⟨2, by omega⟩).val (w.val ⟨3, by omega⟩).val) ^ v *
                (glVecP pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) bd.val mask
                  (w.val ⟨0, by omega⟩).val (w.val ⟨1, by omega⟩).val
                  (w.val ⟨2, by omega⟩).val) ^ bo *
                (glVecD14 pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) bd.val mask
                  (w.val ⟨0, by omega⟩).val (w.val ⟨1, by omega⟩).val
                  (w.val ⟨2, by omega⟩).val) ^ op : Nat) : Int)) := by
        let eW : Fin 4 → Nat := fun k => (w.val ⟨k.val, by omega⟩).val
        have he_le : ∀ k : Fin 4, eW k ≤ sh.caps ⟨k.val, by omega⟩ := fun k => w.property.1 _
        have hset_eq :
            Finset.univ.filter (fun q : ((((H → ValidCW sh) × (Bo → ValidCW sh)) ×
                (Op → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × ValidCW sh)) ×
                (Up → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2})) =>
              ∀ d : Fin 4,
                (∃ h, hitMeetsGL hm w (q.1.1.1 h) d) ∨
                (∃ b', otherL2MeetsGL hm lp.val.1 lp.val.2 w (q.1.1.2 b') d) ∨
                (∃ o', other14MeetsGL hm lp.val.1 lp.val.2 w (q.1.2 o') d) ∨
                crossCoversBlock14 lp.val.1 lp.val.2 buPos q.2 d) =
            jointGames4 H Bo Op Up (ValidCW sh) (ValidCW sh)
              ({x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × ValidCW sh)
              {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2}
              (hitMeetsGLVec hm eW) (otherL2MeetsGLVec hm lp.val.1 lp.val.2 eW)
              (other14MeetsGLVec hm lp.val.1 lp.val.2 eW) (crossCoversBlock14 lp.val.1 lp.val.2 buPos) := by
          ext q; simp only [jointGames4, Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl
        rw [hset_eq, jointGames4_card, sum_powerset_eq_range_mask 4 (Or.inr rfl)]
        refine Finset.sum_congr rfl fun mask hmask => ?_
        have hmlt : mask < 16 := Finset.mem_range.mp hmask
        rw [neg_one_pow_pop_eq_sgMask mask hmlt]
        have hhit : (allMiss (hitMeetsGLVec hm eW) (finsetOfMask mask)).card =
            glVecA pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) mask (eW f40) (eW f41) (eW f42) (eW f43) := by
          cases is0
          · exact card_allMiss_hitMeetsGLVec (sh := shapeM) rfl 7 8 8 4 pfGridMLit rfl rfl rfl rfl pfGridM_ok eW he_le mask
          · exact card_allMiss_hitMeetsGLVec (sh := shape0) rfl 7 9 10 10 pfGrid0Lit rfl rfl rfl rfl pfGrid0_ok eW he_le mask
        have hL2 : (allMiss (otherL2MeetsGLVec hm lp.val.1 lp.val.2 eW) (finsetOfMask mask)).card =
            glVecP pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) bd.val mask (eW f40) (eW f41) (eW f42) := by
          cases is0
          · exact card_allMiss_otherL2MeetsGLVec (sh := shapeM) rfl 7 8 8 4 pfGridMLit rfl rfl rfl rfl pfGridM_ok hbd eW he_le mask
          · exact card_allMiss_otherL2MeetsGLVec (sh := shape0) rfl 7 9 10 10 pfGrid0Lit rfl rfl rfl rfl pfGrid0_ok hbd eW he_le mask
        have h14 : (allMiss (other14MeetsGLVec hm lp.val.1 lp.val.2 eW) (finsetOfMask mask)).card =
            glVecD14 pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) bd.val mask (eW f40) (eW f41) (eW f42) := by
          cases is0
          · exact card_allMiss_other14MeetsGLVec (sh := shapeM) rfl 7 8 8 4 pfGridMLit rfl rfl rfl rfl pfGridM_ok hbd eW he_le mask
          · exact card_allMiss_other14MeetsGLVec (sh := shape0) rfl 7 9 10 10 pfGrid0Lit rfl rfl rfl rfl pfGrid0_ok hbd eW he_le mask
        have hcard_dec : ∀ (d1 d2 : DecidablePred (fun f : Up → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} =>
            ∀ i ∈ finsetOfMask (n := 4) mask, ¬ crossCoversBlock14 lp.val.1 lp.val.2 buPos f i)),
            (@Finset.filter _ _ d1 Finset.univ).card = (@Finset.filter _ _ d2 Finset.univ).card :=
          fun _ _ => congrArg Finset.card (by ext f; simp)
        rw [hhit, hL2, h14, hcard_dec _ _, card_nonSurj_L4_14 hbd (finsetOfMask mask) buPos Q_PAIR hu]
        rw [maskOfFinset_finsetOfMask_4_cert ⟨mask, hmlt⟩,
            pc14Val_spec (buPos := if buPos then 1 else 0) (up := Fintype.card Up) bd.isLt hmlt hbuN hu]
        dsimp only [eW, v, bo, op, buN, up]; push_cast; ring
      simp_rw [hw]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun mask hmask => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Nat.cast_sum]
      have hs := s14_1Val_eq_sum is0 bd.val mask bd.isLt (Finset.mem_range.mp hmask) hsum
      dsimp only at hs
      congr 2; exact_mod_cast hs
    have hsum_int : ((∑ lp : {p : Fin 16 × Fin 16 // p.1 ≠ p.2},
        ∑ w : ValidCW sh,
          (Finset.univ.filter (fun q : ((((H → ValidCW sh) × (Bo → ValidCW sh)) ×
              (Op → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × ValidCW sh)) ×
              (Up → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2})) =>
            ∀ d : Fin 4,
              (∃ h, hitMeetsGL hm w (q.1.1.1 h) d) ∨
              (∃ b', otherL2MeetsGL hm lp.val.1 lp.val.2 w (q.1.1.2 b') d) ∨
              (∃ o', other14MeetsGL hm lp.val.1 lp.val.2 w (q.1.2 o') d) ∨
              crossCoversBlock14 lp.val.1 lp.val.2 buPos q.2 d)).card : Nat) : Int) =
        16 * loc1ABNum is0 v bo op buN up := by
      rw [Nat.cast_sum]
      rw [sum_nePair_by_bd _ (fun bd => ∑ mask ∈ Finset.range 16,
            sgMask mask * ((pc14Val bd mask buN up : Int) * (s14_1Val is0 bd mask v bo op : Int))) hper_lp]
      unfold loc1ABNum
      have hfold_inner (bd : Nat) :
          (List.range 16).foldl (fun accM mask =>
            let pc := pc14Val bd mask buN up
            if pc = 0 then accM
            else
              let sv := s14_1Val is0 bd mask v bo op
              if sv = 0 then accM
              else accM + sgMask mask * ((pc : Int) * (sv : Int))) (0 : Int) =
          ∑ mask ∈ Finset.range 16,
            sgMask mask * ((pc14Val bd mask buN up : Int) * (s14_1Val is0 bd mask v bo op : Int)) := by
        rw [← foldl_add_range_int]
        refine list_foldl_congr (List.range 16) 0 _ _ fun accM mask _ => ?_
        dsimp only
        by_cases hpc : pc14Val bd mask buN up = 0
        · simp [hpc]
        · rw [if_neg hpc]
          by_cases hsv : s14_1Val is0 bd mask v bo op = 0
          · simp [hsv]
          · rw [if_neg hsv]
      have hfold_outer : (List.range 4).foldl (fun accBd bd =>
          accBd + (wtBD bd : Int) *
            (List.range 16).foldl (fun accM mask =>
              let pc := pc14Val bd mask buN up
              if pc = 0 then accM
              else
                let sv := s14_1Val is0 bd mask v bo op
                if sv = 0 then accM
                else accM + sgMask mask * ((pc : Int) * (sv : Int))) 0) (0 : Int) =
          ∑ bd ∈ Finset.range 4, (wtBD bd : Int) *
            ∑ mask ∈ Finset.range 16,
              sgMask mask * ((pc14Val bd mask buN up : Int) * (s14_1Val is0 bd mask v bo op : Int)) := by
        rw [← foldl_add_range_int]
        refine list_foldl_congr (List.range 4) 0 _ _ fun accBd bd _ => ?_
        rw [hfold_inner bd]
      rw [hfold_outer, Finset.mul_sum]
      refine Finset.sum_congr rfl fun bd _ => ?_
      rw [nsmul_eq_mul]; push_cast; ring
    have hcert := loc1AB_cert_le is0 hsum hbuN hu
    have hnum_q : (∑ lp : {p : Fin 16 × Fin 16 // p.1 ≠ p.2},
        ∑ w : ValidCW sh,
          (Finset.univ.filter (fun q : ((((H → ValidCW sh) × (Bo → ValidCW sh)) ×
              (Op → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × ValidCW sh)) ×
              (Up → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2})) =>
            ∀ d : Fin 4,
              (∃ h, hitMeetsGL hm w (q.1.1.1 h) d) ∨
              (∃ b', otherL2MeetsGL hm lp.val.1 lp.val.2 w (q.1.1.2 b') d) ∨
              (∃ o', other14MeetsGL hm lp.val.1 lp.val.2 w (q.1.2 o') d) ∨
              crossCoversBlock14 lp.val.1 lp.val.2 buPos q.2 d)).card : ℚ) =
        16 * (loc1ABNum is0 v bo op buN up : ℚ) := by
      have hcast_eq : ∀ (n : Nat) (z : Int), (n : Int) = 16 * z → (n : ℚ) = 16 * (z : ℚ) := by
        intro n z h
        have h' : (((n : Nat) : Int) : ℚ) = ((16 * z : Int) : ℚ) := by exact_mod_cast h
        simpa using h'
      have hq := hcast_eq _ _ hsum_int
      rw [← hq, Nat.cast_sum]
      exact Finset.sum_congr rfl fun lp _ => (Nat.cast_sum _ _).symm
    rw [hnum_q, div_le_div_iff₀ hden_pos pUnit_pos_q]
    have hden_eq : 16 * (loc1ABDen is0 v bo op up : ℚ) =
        240 * (N : ℚ) ^ (v + bo + op + 1) * (14 : ℚ) ^ (op + up) := by
      unfold loc1ABDen; cases is0 <;> dsimp only [N] <;> push_cast <;> ring
    rw [← hden_eq]
    have hcert_q : (loc1ABNum is0 v bo op buN up : ℚ) * (PUNIT : ℚ) ≤
        (loc1AB256 is0 v bo op buN up : ℚ) * (loc1ABDen is0 v bo op up : ℚ) := by
      have hle_q : ∀ (a : Int) (b c d : Nat), a * (b : Int) ≤ (c : Int) * (d : Int) →
          (a : ℚ) * (b : ℚ) ≤ (c : ℚ) * (d : ℚ) := by
        intro a b c d h
        have h' : ((a * (b : Int) : Int) : ℚ) ≤ (((c : Int) * (d : Int) : Int) : ℚ) := Int.cast_le.mpr h
        simpa using h'
      exact hle_q _ _ _ _ hcert
    change 16 * (loc1ABNum is0 v bo op buN up : ℚ) * (PUNIT : ℚ) ≤
      (loc1AB256 is0 v bo op buN up : ℚ) * (16 * (loc1ABDen is0 v bo op up : ℚ))
    have hmul : (16 : ℚ) * ((loc1ABNum is0 v bo op buN up : ℚ) * (PUNIT : ℚ)) ≤
        (16 : ℚ) * ((loc1AB256 is0 v bo op buN up : ℚ) * (loc1ABDen is0 v bo op up : ℚ)) :=
      mul_le_mul_of_nonneg_left hcert_q (by norm_num)
    calc 16 * (loc1ABNum is0 v bo op buN up : ℚ) * (PUNIT : ℚ)
        = 16 * ((loc1ABNum is0 v bo op buN up : ℚ) * (PUNIT : ℚ)) := by ring
      _ ≤ 16 * ((loc1AB256 is0 v bo op buN up : ℚ) * (loc1ABDen is0 v bo op up : ℚ)) := hmul
      _ = (loc1AB256 is0 v bo op buN up : ℚ) * (16 * (loc1ABDen is0 v bo op up : ℚ)) := by ring
  · have hunit : loc1AB256 is0 v bo op (if buPos then 1 else 0) up = PUNIT := by
      unfold loc1AB256; rw [if_neg (fun h => hrange ⟨h.1, h.2.2⟩)]
    rw [hunit, div_self pUnit_pos_q.ne', div_le_one hden_pos]
    have hq_le : ((∑ lp : {p : Fin 16 × Fin 16 // p.1 ≠ p.2},
        ∑ w : ValidCW sh,
          (Finset.univ.filter (fun q : ((((H → ValidCW sh) × (Bo → ValidCW sh)) ×
              (Op → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × ValidCW sh)) ×
              (Up → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2})) =>
            ∀ d : Fin 4,
              (∃ h, hitMeetsGL hm w (q.1.1.1 h) d) ∨
              (∃ b', otherL2MeetsGL hm lp.val.1 lp.val.2 w (q.1.1.2 b') d) ∨
              (∃ o', other14MeetsGL hm lp.val.1 lp.val.2 w (q.1.2 o') d) ∨
              crossCoversBlock14 lp.val.1 lp.val.2 buPos q.2 d)).card : Nat) : ℚ) ≤
        ((240 * N ^ (v + bo + op + 1) * 14 ^ (op + up) : Nat) : ℚ) := Nat.cast_le.mpr hnat_bound
    have hsum_cast : (∑ lp : {p : Fin 16 × Fin 16 // p.1 ≠ p.2},
        ∑ w : ValidCW sh,
          (Finset.univ.filter (fun q : ((((H → ValidCW sh) × (Bo → ValidCW sh)) ×
              (Op → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × ValidCW sh)) ×
              (Up → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2})) =>
            ∀ d : Fin 4,
              (∃ h, hitMeetsGL hm w (q.1.1.1 h) d) ∨
              (∃ b', otherL2MeetsGL hm lp.val.1 lp.val.2 w (q.1.1.2 b') d) ∨
              (∃ o', other14MeetsGL hm lp.val.1 lp.val.2 w (q.1.2 o') d) ∨
              crossCoversBlock14 lp.val.1 lp.val.2 buPos q.2 d)).card : ℚ) =
        ((∑ lp : {p : Fin 16 × Fin 16 // p.1 ≠ p.2},
          ∑ w : ValidCW sh,
            (Finset.univ.filter (fun q : ((((H → ValidCW sh) × (Bo → ValidCW sh)) ×
                (Op → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × ValidCW sh)) ×
                (Up → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2})) =>
              ∀ d : Fin 4,
                (∃ h, hitMeetsGL hm w (q.1.1.1 h) d) ∨
                (∃ b', otherL2MeetsGL hm lp.val.1 lp.val.2 w (q.1.1.2 b') d) ∨
                (∃ o', other14MeetsGL hm lp.val.1 lp.val.2 w (q.1.2 o') d) ∨
                crossCoversBlock14 lp.val.1 lp.val.2 buPos q.2 d)).card : Nat) : ℚ) := by
      rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun lp _ => (Nat.cast_sum _ _).symm
    rw [hsum_cast]
    refine hq_le.trans_eq ?_
    push_cast; rfl

/-- 2-target same-leaf 14-leaf `NePair`-averaged Model E guardless local coverage upper bound at `2^256` precision. -/
theorem guardlessLocal2ABBound256 (is0 : Bool) (buPos : Bool)
    (H Bo Op Up : Type*) [Fintype H] [Fintype Bo] [Fintype Op] [Fintype Up] :
    let sh := if is0 then shape0 else shapeM
    let hm : sh.m = 4 := by cases is0 <;> rfl
    let N : Nat := if is0 then 402 else 212
    let v := Fintype.card H
    let bo := Fintype.card Bo
    let op := Fintype.card Op
    let up := Fintype.card Up
    ((∑ lp : {p : Fin 16 × Fin 16 // p.1 ≠ p.2},
        ∑ wp : ValidCW sh × ValidCW sh,
          (Finset.univ.filter (fun q : ((((H → ValidCW sh) × (Bo → ValidCW sh)) ×
              (Op → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × ValidCW sh)) ×
              (Up → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2})) =>
            (∀ d : Fin 4,
              (∃ h, hitMeetsGL hm wp.1 (q.1.1.1 h) d) ∨
              (∃ b', otherL2MeetsGL hm lp.val.1 lp.val.2 wp.1 (q.1.1.2 b') d) ∨
              (∃ o', other14MeetsGL hm lp.val.1 lp.val.2 wp.1 (q.1.2 o') d) ∨
              crossCoversBlock14 lp.val.1 lp.val.2 buPos q.2 d) ∧
            (∀ d : Fin 4,
              (∃ h, hitMeetsGL hm wp.2 (q.1.1.1 h) d) ∨
              (∃ b', otherL2MeetsGL hm lp.val.1 lp.val.2 wp.2 (q.1.1.2 b') d) ∨
              (∃ o', other14MeetsGL hm lp.val.1 lp.val.2 wp.2 (q.1.2 o') d) ∨
              crossCoversBlock14 lp.val.1 lp.val.2 buPos q.2 d))).card : ℚ) /
      (240 * (N : ℚ) ^ (v + bo + op + 2) * (14 : ℚ) ^ (op + up))) ≤
      (loc2AB256 is0 v bo op (if buPos then 1 else 0) up : ℚ) / (PUNIT : ℚ) := by
  intro sh hm N v bo op up
  have hcard_sh : Fintype.card (ValidCW sh) = N := by
    cases is0; exact card_validCW_shapeM; exact card_validCW_shape0
  have hden_pos : (0 : ℚ) < 240 * (N : ℚ) ^ (v + bo + op + 2) * (14 : ℚ) ^ (op + up) := by
    cases is0 <;> dsimp only [N] <;> positivity
  have hnat_bound : (∑ lp : {p : Fin 16 × Fin 16 // p.1 ≠ p.2},
      ∑ wp : ValidCW sh × ValidCW sh,
        (Finset.univ.filter (fun q : ((((H → ValidCW sh) × (Bo → ValidCW sh)) ×
            (Op → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × ValidCW sh)) ×
            (Up → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2})) =>
          (∀ d : Fin 4,
            (∃ h, hitMeetsGL hm wp.1 (q.1.1.1 h) d) ∨
            (∃ b', otherL2MeetsGL hm lp.val.1 lp.val.2 wp.1 (q.1.1.2 b') d) ∨
            (∃ o', other14MeetsGL hm lp.val.1 lp.val.2 wp.1 (q.1.2 o') d) ∨
            crossCoversBlock14 lp.val.1 lp.val.2 buPos q.2 d) ∧
          (∀ d : Fin 4,
            (∃ h, hitMeetsGL hm wp.2 (q.1.1.1 h) d) ∨
            (∃ b', otherL2MeetsGL hm lp.val.1 lp.val.2 wp.2 (q.1.1.2 b') d) ∨
            (∃ o', other14MeetsGL hm lp.val.1 lp.val.2 wp.2 (q.1.2 o') d) ∨
            crossCoversBlock14 lp.val.1 lp.val.2 buPos q.2 d))).card) ≤
      240 * N ^ (v + bo + op + 2) * 14 ^ (op + up) := by
    calc _ ≤ ∑ lp : {p : Fin 16 × Fin 16 // p.1 ≠ p.2},
              ∑ _wp : ValidCW sh × ValidCW sh,
                Fintype.card ((((H → ValidCW sh) × (Bo → ValidCW sh)) ×
                  (Op → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × ValidCW sh)) ×
                  (Up → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2})) :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => (Finset.card_le_univ _).trans_eq Finset.card_univ
      _ = ∑ lp : {p : Fin 16 × Fin 16 // p.1 ≠ p.2}, N ^ (v + bo + op + 2) * 14 ^ (op + up) := by
          refine Finset.sum_congr rfl fun lp _ => ?_
          simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_fun,
            hcard_sh, card_ne2_fin16 lp.property, mul_pow, pow_add, pow_two]
          ring
      _ = 240 * N ^ (v + bo + op + 2) * 14 ^ (op + up) := by
          rw [Finset.sum_const, Finset.card_univ, card_nePair_fin16, smul_eq_mul]; ring
  by_cases hrange : v + bo + op ≤ 6 ∧ up ≤ Q_PAIR
  · rcases hrange with ⟨hsum, hu⟩
    let buN : Nat := if buPos then 1 else 0
    have hbuN : buN < 2 := by cases buPos <;> decide
    let c0 := if is0 then 7 else 7
    let c1 := if is0 then 9 else 8
    let c2 := if is0 then 10 else 8
    let c3 := if is0 then 10 else 4
    let pf := if is0 then pfGrid0Lit else pfGridMLit
    let eMax (wp : ValidCW sh × ValidCW sh) : Fin 4 → Nat :=
      fun k => max (wp.1.val ⟨k.val, by omega⟩).val (wp.2.val ⟨k.val, by omega⟩).val
    have hper_lp (lp : {p : Fin 16 × Fin 16 // p.1 ≠ p.2}) (bd : Fin 4)
        (hbd : inSibBlock bd lp.val.1 lp.val.2) :
        ((∑ wp : ValidCW sh × ValidCW sh,
            (Finset.univ.filter (fun q : ((((H → ValidCW sh) × (Bo → ValidCW sh)) ×
                (Op → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × ValidCW sh)) ×
                (Up → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2})) =>
              (∀ d : Fin 4,
                (∃ h, hitMeetsGL hm wp.1 (q.1.1.1 h) d) ∨
                (∃ b', otherL2MeetsGL hm lp.val.1 lp.val.2 wp.1 (q.1.1.2 b') d) ∨
                (∃ o', other14MeetsGL hm lp.val.1 lp.val.2 wp.1 (q.1.2 o') d) ∨
                crossCoversBlock14 lp.val.1 lp.val.2 buPos q.2 d) ∧
              (∀ d : Fin 4,
                (∃ h, hitMeetsGL hm wp.2 (q.1.1.1 h) d) ∨
                (∃ b', otherL2MeetsGL hm lp.val.1 lp.val.2 wp.2 (q.1.1.2 b') d) ∨
                (∃ o', other14MeetsGL hm lp.val.1 lp.val.2 wp.2 (q.1.2 o') d) ∨
                crossCoversBlock14 lp.val.1 lp.val.2 buPos q.2 d))).card : Nat) : Int) =
        ∑ mask ∈ Finset.range 16,
          sgMask mask * ((pc14Val bd.val mask buN up : Int) * (s14_2Val is0 bd.val mask v bo op : Int)) := by
      have hset_eq (wp : ValidCW sh × ValidCW sh) :
          Finset.univ.filter (fun q : ((((H → ValidCW sh) × (Bo → ValidCW sh)) ×
              (Op → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × ValidCW sh)) ×
              (Up → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2})) =>
            (∀ d : Fin 4,
              (∃ h, hitMeetsGL hm wp.1 (q.1.1.1 h) d) ∨
              (∃ b', otherL2MeetsGL hm lp.val.1 lp.val.2 wp.1 (q.1.1.2 b') d) ∨
              (∃ o', other14MeetsGL hm lp.val.1 lp.val.2 wp.1 (q.1.2 o') d) ∨
              crossCoversBlock14 lp.val.1 lp.val.2 buPos q.2 d) ∧
            (∀ d : Fin 4,
              (∃ h, hitMeetsGL hm wp.2 (q.1.1.1 h) d) ∨
              (∃ b', otherL2MeetsGL hm lp.val.1 lp.val.2 wp.2 (q.1.1.2 b') d) ∨
              (∃ o', other14MeetsGL hm lp.val.1 lp.val.2 wp.2 (q.1.2 o') d) ∨
              crossCoversBlock14 lp.val.1 lp.val.2 buPos q.2 d)) =
          jointGames4 H Bo Op Up (ValidCW sh) (ValidCW sh)
            ({x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × ValidCW sh)
            {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2}
            (hitMeetsGLVec hm (eMax wp)) (otherL2MeetsGLVec hm lp.val.1 lp.val.2 (eMax wp))
            (other14MeetsGLVec hm lp.val.1 lp.val.2 (eMax wp)) (crossCoversBlock14 lp.val.1 lp.val.2 buPos) := by
        ext q; simp only [jointGames4, Finset.mem_filter, Finset.mem_univ, true_and, ← forall_and]
        refine forall_congr' fun d => ?_
        rcases le_total (wp.1.val ⟨d.val, by omega⟩).val (wp.2.val ⟨d.val, by omega⟩).val with h12 | h21
        · have he : eMax wp d = (wp.2.val ⟨d.val, by omega⟩).val := max_eq_right h12
          constructor
          · rintro ⟨_, h2⟩
            rcases h2 with ⟨h, hh⟩ | ⟨b', hb'⟩ | ⟨o', ho⟩ | hc
            · left; exact ⟨h, by unfold hitMeetsGLVec; rw [he]; exact hh⟩
            · right; left; exact ⟨b', by unfold otherL2MeetsGLVec; exact priorMeetsGL_anti lp.val.1 _ _ _ _ d (le_of_eq he) hb'⟩
            · right; right; left; exact ⟨o', by unfold other14MeetsGLVec; exact priorMeetsGL_anti lp.val.1 _ _ _ _ d (le_of_eq he) ho⟩
            · right; right; right; exact hc
          · intro h
            have h2 : (∃ h, hitMeetsGL hm wp.2 (q.1.1.1 h) d) ∨
                (∃ b', otherL2MeetsGL hm lp.val.1 lp.val.2 wp.2 (q.1.1.2 b') d) ∨
                (∃ o', other14MeetsGL hm lp.val.1 lp.val.2 wp.2 (q.1.2 o') d) ∨
                crossCoversBlock14 lp.val.1 lp.val.2 buPos q.2 d := by
              rcases h with ⟨h, hh⟩ | ⟨b', hb'⟩ | ⟨o', ho⟩ | hc
              · left; exact ⟨h, by unfold hitMeetsGLVec at hh; rw [he] at hh; exact hh⟩
              · right; left; exact ⟨b', by unfold otherL2MeetsGL; exact priorMeetsGL_anti lp.val.1 _ _ _ _ d (le_of_eq he.symm) hb'⟩
              · right; right; left; exact ⟨o', by unfold other14MeetsGL; exact priorMeetsGL_anti lp.val.1 _ _ _ _ d (le_of_eq he.symm) ho⟩
              · right; right; right; exact hc
            refine ⟨?_, h2⟩
            rcases h2 with ⟨h, hh⟩ | ⟨b', hb'⟩ | ⟨o', ho⟩ | hc
            · left; exact ⟨h, h12.trans hh⟩
            · right; left; exact ⟨b', priorMeetsGL_anti lp.val.1 _ _ _ _ d h12 hb'⟩
            · right; right; left; exact ⟨o', priorMeetsGL_anti lp.val.1 _ _ _ _ d h12 ho⟩
            · right; right; right; exact hc
        · have he : eMax wp d = (wp.1.val ⟨d.val, by omega⟩).val := max_eq_left h21
          constructor
          · rintro ⟨h1, _⟩
            rcases h1 with ⟨h, hh⟩ | ⟨b', hb'⟩ | ⟨o', ho⟩ | hc
            · left; exact ⟨h, by unfold hitMeetsGLVec; rw [he]; exact hh⟩
            · right; left; exact ⟨b', by unfold otherL2MeetsGLVec; exact priorMeetsGL_anti lp.val.1 _ _ _ _ d (le_of_eq he) hb'⟩
            · right; right; left; exact ⟨o', by unfold other14MeetsGLVec; exact priorMeetsGL_anti lp.val.1 _ _ _ _ d (le_of_eq he) ho⟩
            · right; right; right; exact hc
          · intro h
            have h1 : (∃ h, hitMeetsGL hm wp.1 (q.1.1.1 h) d) ∨
                (∃ b', otherL2MeetsGL hm lp.val.1 lp.val.2 wp.1 (q.1.1.2 b') d) ∨
                (∃ o', other14MeetsGL hm lp.val.1 lp.val.2 wp.1 (q.1.2 o') d) ∨
                crossCoversBlock14 lp.val.1 lp.val.2 buPos q.2 d := by
              rcases h with ⟨h, hh⟩ | ⟨b', hb'⟩ | ⟨o', ho⟩ | hc
              · left; exact ⟨h, by unfold hitMeetsGLVec at hh; rw [he] at hh; exact hh⟩
              · right; left; exact ⟨b', by unfold otherL2MeetsGL; exact priorMeetsGL_anti lp.val.1 _ _ _ _ d (le_of_eq he.symm) hb'⟩
              · right; right; left; exact ⟨o', by unfold other14MeetsGL; exact priorMeetsGL_anti lp.val.1 _ _ _ _ d (le_of_eq he.symm) ho⟩
              · right; right; right; exact hc
            refine ⟨h1, ?_⟩
            rcases h1 with ⟨h, hh⟩ | ⟨b', hb'⟩ | ⟨o', ho⟩ | hc
            · left; exact ⟨h, h21.trans hh⟩
            · right; left; exact ⟨b', priorMeetsGL_anti lp.val.1 _ _ _ _ d h21 hb'⟩
            · right; right; left; exact ⟨o', priorMeetsGL_anti lp.val.1 _ _ _ _ d h21 ho⟩
            · right; right; right; exact hc
      simp_rw [hset_eq, Nat.cast_sum]
      have hterm (wp : ValidCW sh × ValidCW sh) :
          ((jointGames4 H Bo Op Up (ValidCW sh) (ValidCW sh)
            ({x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × ValidCW sh)
            {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2}
            (hitMeetsGLVec hm (eMax wp)) (otherL2MeetsGLVec hm lp.val.1 lp.val.2 (eMax wp))
            (other14MeetsGLVec hm lp.val.1 lp.val.2 (eMax wp)) (crossCoversBlock14 lp.val.1 lp.val.2 buPos)).card : Int) =
          ∑ mask ∈ Finset.range 16,
            sgMask mask * ((pc14Val bd.val mask buN up : Int) *
              (((glVecA pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) mask (eMax wp f40) (eMax wp f41) (eMax wp f42) (eMax wp f43)) ^ v *
                (glVecP pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) bd.val mask (eMax wp f40) (eMax wp f41) (eMax wp f42)) ^ bo *
                (glVecD14 pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) bd.val mask (eMax wp f40) (eMax wp f41) (eMax wp f42)) ^ op : Nat) : Int)) := by
        rw [jointGames4_card, sum_powerset_eq_range_mask 4 (Or.inr rfl)]
        refine Finset.sum_congr rfl fun mask hmask => ?_
        have hmlt : mask < 16 := Finset.mem_range.mp hmask
        rw [neg_one_pow_pop_eq_sgMask mask hmlt]
        have he_le : ∀ k : Fin 4, eMax wp k ≤ sh.caps ⟨k.val, by omega⟩ := fun k =>
          max_le (wp.1.property.1 _) (wp.2.property.1 _)
        have hhit : (allMiss (hitMeetsGLVec hm (eMax wp)) (finsetOfMask mask)).card =
            glVecA pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) mask (eMax wp f40) (eMax wp f41) (eMax wp f42) (eMax wp f43) := by
          cases is0
          · exact card_allMiss_hitMeetsGLVec (sh := shapeM) rfl 7 8 8 4 pfGridMLit rfl rfl rfl rfl pfGridM_ok (eMax wp) he_le mask
          · exact card_allMiss_hitMeetsGLVec (sh := shape0) rfl 7 9 10 10 pfGrid0Lit rfl rfl rfl rfl pfGrid0_ok (eMax wp) he_le mask
        have hL2 : (allMiss (otherL2MeetsGLVec hm lp.val.1 lp.val.2 (eMax wp)) (finsetOfMask mask)).card =
            glVecP pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) bd.val mask (eMax wp f40) (eMax wp f41) (eMax wp f42) := by
          cases is0
          · exact card_allMiss_otherL2MeetsGLVec (sh := shapeM) rfl 7 8 8 4 pfGridMLit rfl rfl rfl rfl pfGridM_ok hbd (eMax wp) he_le mask
          · exact card_allMiss_otherL2MeetsGLVec (sh := shape0) rfl 7 9 10 10 pfGrid0Lit rfl rfl rfl rfl pfGrid0_ok hbd (eMax wp) he_le mask
        have h14 : (allMiss (other14MeetsGLVec hm lp.val.1 lp.val.2 (eMax wp)) (finsetOfMask mask)).card =
            glVecD14 pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) bd.val mask (eMax wp f40) (eMax wp f41) (eMax wp f42) := by
          cases is0
          · exact card_allMiss_other14MeetsGLVec (sh := shapeM) rfl 7 8 8 4 pfGridMLit rfl rfl rfl rfl pfGridM_ok hbd (eMax wp) he_le mask
          · exact card_allMiss_other14MeetsGLVec (sh := shape0) rfl 7 9 10 10 pfGrid0Lit rfl rfl rfl rfl pfGrid0_ok hbd (eMax wp) he_le mask
        have hcard_dec : ∀ (d1 d2 : DecidablePred (fun f : Up → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} =>
            ∀ i ∈ finsetOfMask (n := 4) mask, ¬ crossCoversBlock14 lp.val.1 lp.val.2 buPos f i)),
            (@Finset.filter _ _ d1 Finset.univ).card = (@Finset.filter _ _ d2 Finset.univ).card :=
          fun _ _ => congrArg Finset.card (by ext f; simp)
        rw [hhit, hL2, h14, hcard_dec _ _, card_nonSurj_L4_14 hbd (finsetOfMask mask) buPos Q_PAIR hu]
        rw [maskOfFinset_finsetOfMask_4_cert ⟨mask, hmlt⟩,
            pc14Val_spec (buPos := if buPos then 1 else 0) (up := Fintype.card Up) bd.isLt hmlt hbuN hu]
        dsimp only [v, bo, op, buN, up]; push_cast; ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun mask hmask => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Nat.cast_sum]
      have hs := s14_2Val_eq_sum is0 bd.val mask bd.isLt (Finset.mem_range.mp hmask) hsum
      dsimp only at hs
      congr 2; exact_mod_cast hs
    have hsum_int : ((∑ lp : {p : Fin 16 × Fin 16 // p.1 ≠ p.2},
        ∑ wp : ValidCW sh × ValidCW sh,
          (Finset.univ.filter (fun q : ((((H → ValidCW sh) × (Bo → ValidCW sh)) ×
              (Op → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × ValidCW sh)) ×
              (Up → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2})) =>
            (∀ d : Fin 4,
              (∃ h, hitMeetsGL hm wp.1 (q.1.1.1 h) d) ∨
              (∃ b', otherL2MeetsGL hm lp.val.1 lp.val.2 wp.1 (q.1.1.2 b') d) ∨
              (∃ o', other14MeetsGL hm lp.val.1 lp.val.2 wp.1 (q.1.2 o') d) ∨
              crossCoversBlock14 lp.val.1 lp.val.2 buPos q.2 d) ∧
            (∀ d : Fin 4,
              (∃ h, hitMeetsGL hm wp.2 (q.1.1.1 h) d) ∨
              (∃ b', otherL2MeetsGL hm lp.val.1 lp.val.2 wp.2 (q.1.1.2 b') d) ∨
              (∃ o', other14MeetsGL hm lp.val.1 lp.val.2 wp.2 (q.1.2 o') d) ∨
              crossCoversBlock14 lp.val.1 lp.val.2 buPos q.2 d))).card : Nat) : Int) =
        16 * loc2ABNum is0 v bo op buN up := by
      rw [Nat.cast_sum]
      rw [sum_nePair_by_bd _ (fun bd => ∑ mask ∈ Finset.range 16,
            sgMask mask * ((pc14Val bd mask buN up : Int) * (s14_2Val is0 bd mask v bo op : Int))) hper_lp]
      unfold loc2ABNum
      have hfold_inner (bd : Nat) :
          (List.range 16).foldl (fun accM mask =>
            let pc := pc14Val bd mask buN up
            if pc = 0 then accM
            else
              let sv := s14_2Val is0 bd mask v bo op
              if sv = 0 then accM
              else accM + sgMask mask * ((pc : Int) * (sv : Int))) (0 : Int) =
          ∑ mask ∈ Finset.range 16,
            sgMask mask * ((pc14Val bd mask buN up : Int) * (s14_2Val is0 bd mask v bo op : Int)) := by
        rw [← foldl_add_range_int]
        refine list_foldl_congr (List.range 16) 0 _ _ fun accM mask _ => ?_
        dsimp only
        by_cases hpc : pc14Val bd mask buN up = 0
        · simp [hpc]
        · rw [if_neg hpc]
          by_cases hsv : s14_2Val is0 bd mask v bo op = 0
          · simp [hsv]
          · rw [if_neg hsv]
      have hfold_outer : (List.range 4).foldl (fun accBd bd =>
          accBd + (wtBD bd : Int) *
            (List.range 16).foldl (fun accM mask =>
              let pc := pc14Val bd mask buN up
              if pc = 0 then accM
              else
                let sv := s14_2Val is0 bd mask v bo op
                if sv = 0 then accM
                else accM + sgMask mask * ((pc : Int) * (sv : Int))) 0) (0 : Int) =
          ∑ bd ∈ Finset.range 4, (wtBD bd : Int) *
            ∑ mask ∈ Finset.range 16,
              sgMask mask * ((pc14Val bd mask buN up : Int) * (s14_2Val is0 bd mask v bo op : Int)) := by
        rw [← foldl_add_range_int]
        refine list_foldl_congr (List.range 4) 0 _ _ fun accBd bd _ => ?_
        rw [hfold_inner bd]
      rw [hfold_outer, Finset.mul_sum]
      refine Finset.sum_congr rfl fun bd _ => ?_
      rw [nsmul_eq_mul]; push_cast; ring
    have hcert := loc2AB_cert_le is0 hsum hbuN hu
    have hnum_q : (∑ lp : {p : Fin 16 × Fin 16 // p.1 ≠ p.2},
        ∑ wp : ValidCW sh × ValidCW sh,
          (Finset.univ.filter (fun q : ((((H → ValidCW sh) × (Bo → ValidCW sh)) ×
              (Op → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × ValidCW sh)) ×
              (Up → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2})) =>
            (∀ d : Fin 4,
              (∃ h, hitMeetsGL hm wp.1 (q.1.1.1 h) d) ∨
              (∃ b', otherL2MeetsGL hm lp.val.1 lp.val.2 wp.1 (q.1.1.2 b') d) ∨
              (∃ o', other14MeetsGL hm lp.val.1 lp.val.2 wp.1 (q.1.2 o') d) ∨
              crossCoversBlock14 lp.val.1 lp.val.2 buPos q.2 d) ∧
            (∀ d : Fin 4,
              (∃ h, hitMeetsGL hm wp.2 (q.1.1.1 h) d) ∨
              (∃ b', otherL2MeetsGL hm lp.val.1 lp.val.2 wp.2 (q.1.1.2 b') d) ∨
              (∃ o', other14MeetsGL hm lp.val.1 lp.val.2 wp.2 (q.1.2 o') d) ∨
              crossCoversBlock14 lp.val.1 lp.val.2 buPos q.2 d))).card : ℚ) =
        16 * (loc2ABNum is0 v bo op buN up : ℚ) := by
      have hcast_eq : ∀ (n : Nat) (z : Int), (n : Int) = 16 * z → (n : ℚ) = 16 * (z : ℚ) := by
        intro n z h
        have h' : (((n : Nat) : Int) : ℚ) = ((16 * z : Int) : ℚ) := by exact_mod_cast h
        simpa using h'
      have hq := hcast_eq _ _ hsum_int
      rw [← hq, Nat.cast_sum]
      exact Finset.sum_congr rfl fun lp _ => (Nat.cast_sum _ _).symm
    rw [hnum_q, div_le_div_iff₀ hden_pos pUnit_pos_q]
    have hden_eq : 16 * (loc2ABDen is0 v bo op up : ℚ) =
        240 * (N : ℚ) ^ (v + bo + op + 2) * (14 : ℚ) ^ (op + up) := by
      unfold loc2ABDen; cases is0 <;> dsimp only [N] <;> push_cast <;> ring
    rw [← hden_eq]
    have hcert_q : (loc2ABNum is0 v bo op buN up : ℚ) * (PUNIT : ℚ) ≤
        (loc2AB256 is0 v bo op buN up : ℚ) * (loc2ABDen is0 v bo op up : ℚ) := by
      have hle_q : ∀ (a : Int) (b c d : Nat), a * (b : Int) ≤ (c : Int) * (d : Int) →
          (a : ℚ) * (b : ℚ) ≤ (c : ℚ) * (d : ℚ) := by
        intro a b c d h
        have h' : ((a * (b : Int) : Int) : ℚ) ≤ (((c : Int) * (d : Int) : Int) : ℚ) := Int.cast_le.mpr h
        simpa using h'
      exact hle_q _ _ _ _ hcert
    change 16 * (loc2ABNum is0 v bo op buN up : ℚ) * (PUNIT : ℚ) ≤
      (loc2AB256 is0 v bo op buN up : ℚ) * (16 * (loc2ABDen is0 v bo op up : ℚ))
    have hmul : (16 : ℚ) * ((loc2ABNum is0 v bo op buN up : ℚ) * (PUNIT : ℚ)) ≤
        (16 : ℚ) * ((loc2AB256 is0 v bo op buN up : ℚ) * (loc2ABDen is0 v bo op up : ℚ)) :=
      mul_le_mul_of_nonneg_left hcert_q (by norm_num)
    calc 16 * (loc2ABNum is0 v bo op buN up : ℚ) * (PUNIT : ℚ)
        = 16 * ((loc2ABNum is0 v bo op buN up : ℚ) * (PUNIT : ℚ)) := by ring
      _ ≤ 16 * ((loc2AB256 is0 v bo op buN up : ℚ) * (loc2ABDen is0 v bo op up : ℚ)) := hmul
      _ = (loc2AB256 is0 v bo op buN up : ℚ) * (16 * (loc2ABDen is0 v bo op up : ℚ)) := by ring
  · have hunit : loc2AB256 is0 v bo op (if buPos then 1 else 0) up = PUNIT := by
      unfold loc2AB256; rw [if_neg (fun h => hrange ⟨h.1, h.2.2⟩)]
    rw [hunit, div_self pUnit_pos_q.ne', div_le_one hden_pos]
    have hq_le : ((∑ lp : {p : Fin 16 × Fin 16 // p.1 ≠ p.2},
        ∑ wp : ValidCW sh × ValidCW sh,
          (Finset.univ.filter (fun q : ((((H → ValidCW sh) × (Bo → ValidCW sh)) ×
              (Op → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × ValidCW sh)) ×
              (Up → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2})) =>
            (∀ d : Fin 4,
              (∃ h, hitMeetsGL hm wp.1 (q.1.1.1 h) d) ∨
              (∃ b', otherL2MeetsGL hm lp.val.1 lp.val.2 wp.1 (q.1.1.2 b') d) ∨
              (∃ o', other14MeetsGL hm lp.val.1 lp.val.2 wp.1 (q.1.2 o') d) ∨
              crossCoversBlock14 lp.val.1 lp.val.2 buPos q.2 d) ∧
            (∀ d : Fin 4,
              (∃ h, hitMeetsGL hm wp.2 (q.1.1.1 h) d) ∨
              (∃ b', otherL2MeetsGL hm lp.val.1 lp.val.2 wp.2 (q.1.1.2 b') d) ∨
              (∃ o', other14MeetsGL hm lp.val.1 lp.val.2 wp.2 (q.1.2 o') d) ∨
              crossCoversBlock14 lp.val.1 lp.val.2 buPos q.2 d))).card : Nat) : ℚ) ≤
        ((240 * N ^ (v + bo + op + 2) * 14 ^ (op + up) : Nat) : ℚ) := Nat.cast_le.mpr hnat_bound
    have hsum_cast : (∑ lp : {p : Fin 16 × Fin 16 // p.1 ≠ p.2},
        ∑ wp : ValidCW sh × ValidCW sh,
          (Finset.univ.filter (fun q : ((((H → ValidCW sh) × (Bo → ValidCW sh)) ×
              (Op → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × ValidCW sh)) ×
              (Up → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2})) =>
            (∀ d : Fin 4,
              (∃ h, hitMeetsGL hm wp.1 (q.1.1.1 h) d) ∨
              (∃ b', otherL2MeetsGL hm lp.val.1 lp.val.2 wp.1 (q.1.1.2 b') d) ∨
              (∃ o', other14MeetsGL hm lp.val.1 lp.val.2 wp.1 (q.1.2 o') d) ∨
              crossCoversBlock14 lp.val.1 lp.val.2 buPos q.2 d) ∧
            (∀ d : Fin 4,
              (∃ h, hitMeetsGL hm wp.2 (q.1.1.1 h) d) ∨
              (∃ b', otherL2MeetsGL hm lp.val.1 lp.val.2 wp.2 (q.1.1.2 b') d) ∨
              (∃ o', other14MeetsGL hm lp.val.1 lp.val.2 wp.2 (q.1.2 o') d) ∨
              crossCoversBlock14 lp.val.1 lp.val.2 buPos q.2 d))).card : ℚ) =
        ((∑ lp : {p : Fin 16 × Fin 16 // p.1 ≠ p.2},
          ∑ wp : ValidCW sh × ValidCW sh,
            (Finset.univ.filter (fun q : ((((H → ValidCW sh) × (Bo → ValidCW sh)) ×
                (Op → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × ValidCW sh)) ×
                (Up → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2})) =>
              (∀ d : Fin 4,
                (∃ h, hitMeetsGL hm wp.1 (q.1.1.1 h) d) ∨
                (∃ b', otherL2MeetsGL hm lp.val.1 lp.val.2 wp.1 (q.1.1.2 b') d) ∨
                (∃ o', other14MeetsGL hm lp.val.1 lp.val.2 wp.1 (q.1.2 o') d) ∨
                crossCoversBlock14 lp.val.1 lp.val.2 buPos q.2 d) ∧
              (∀ d : Fin 4,
                (∃ h, hitMeetsGL hm wp.2 (q.1.1.1 h) d) ∨
                (∃ b', otherL2MeetsGL hm lp.val.1 lp.val.2 wp.2 (q.1.1.2 b') d) ∨
                (∃ o', other14MeetsGL hm lp.val.1 lp.val.2 wp.2 (q.1.2 o') d) ∨
                crossCoversBlock14 lp.val.1 lp.val.2 buPos q.2 d))).card : Nat) : ℚ) := by
      rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun lp _ => (Nat.cast_sum _ _).symm
    rw [hsum_cast]
    refine hq_le.trans_eq ?_
    push_cast; rfl

end Classical14Leaf

end ShrincsGolfCandidate.M167_2832.PairDPLocalABCert

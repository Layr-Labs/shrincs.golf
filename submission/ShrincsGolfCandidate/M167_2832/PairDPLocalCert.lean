import ShrincsGolfCandidate.M167_2832.OccLocalCert
import ShrincsGolfCandidate.M167_2832.PairDPLocalGrids

/-!
# `M167_2832` (`B_7884_E10`) Certified 1-Target & 2-Target `2^256` Local Bounds (`PairDPLocalCert.lean`)

**Weighted codeword law.** Round 0 (`shape0`, `(7,9,10,10)/12`), the middle rounds (`shapeM`,
`(7,8,8,4)/10`), and the terminal round (`shapeL`, `(10,16,20)/21`) read target and prior codewords
through rank maps `word : R → ValidCW sh` whose fibers carry the row multiplicities `W` (listed by
`OccLocalWCut0.wt0` / `OccLocalWCutM.wtM` / `OccLocalWCutL.wtL`, with `Wt0 = 512`, `WtM = 2048`,
`WtL = 512`); ranks are uniform, so the denominators are `card R ^ (v+o+1)` / `card R ^ (v+o+2)`
with `card R = Wt`.

Connects the weighted prefix-sum grids (`pfGrid0_ok` / `pfGridM_ok` / `pfGridL_ok`),
the weighted max-multiplicity grids, the row-hoisted `sVo2` vector certs, the weighted 1-target path of
`OccLocalCert` (`sVo_identity`, `wLocNum_eq_locNumOf`, `lgtLocalEqW`, radix `placeBaseGL = 2^104`) and the
weighted Round-11 `tvL2` (`l2 = 0, 1, 2`) certs in `PairDPLocalGrids` + `PairDPLocalData` to:
1. `guardlessLocal1Bound256W0` / `guardlessLocal1Bound256WM`: 1-target Model E guardless local coverage
   (rank form, `OccLocalCert.locNumR`) `≤ loc1GL256 is0 v o u / PUNIT`.
2. `lgtLocal1Bound256W`: 1-target weighted Round-11 Mode 3 `L = 2` guarded + `lgt` local coverage
   (rank form) `≤ tvL1_256 m / PUNIT`.
3. `guardlessLocal2Bound256W0` / `guardlessLocal2Bound256WM`: 2-target same-leaf Model E guardless local
   coverage (rank form, `loc2NumR`) `≤ loc2GL256 is0 v o u / PUNIT`.
4. `lgtLocal2Bound256W`: 2-target weighted Round-11 Mode 3 `L = 2` guarded + `lgt` local coverage
   (rank form) `≤ tvL2_256 m / PUNIT`.

Items 1 and 3 are the guardless fields of `PairDPBridge.PairLocalCertHypR` at any rank map with the row
multiplicities (on the rank tapes: `OccDPBridge.rkWord0` / `rkWordM`, fibers `card_rkWord0_fiber` /
`card_rkWordM_fiber`, weights `bgsW0` / `bgsWM` with `BgsWOrder.bgsW0_hW` / `bgsWM_hW`); items 2 and 4 are
the fields of `PairDPBridge.PairTermCertHypR` (at `OccDPBridge.rkWordL`, `card_rkWordL_fiber`, `bgsWL`).
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPLocalCert

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.OccLocal
open ShrincsGolfCandidate.M167_2832.OccLocalData0 (ZC)
open ShrincsGolfCandidate.M167_2832.OccLocalDataL (pcL4Arr25 pcL4Arr25_spec sVoVal locGLNum locGLDen)
open ShrincsGolfCandidate.M167_2832.OccLocalCert
open ShrincsGolfCandidate.M167_2832.PairDPLocalData
open ShrincsGolfCandidate.M167_2832.PairDPLocalGrids
open scoped BigOperators

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 10000
set_option linter.constructorNameAsVariable false

/-! ### 1. Computable Helpers & Finite Geometry Certs (Before `Classical`) -/

private theorem pUnit_pos_q : (0 : ℚ) < (PUNIT : ℚ) := by unfold PUNIT PBITS; positivity

private theorem maskOfFinset_finsetOfMask_4_cert' :
    ∀ m : Fin 16, maskOfFinset (finsetOfMask (n := 4) m.val) = m.val := by decide
private theorem localFractionLGT_den_pos_range' :
    (List.range 6).all (fun i =>
      (List.range (i + 2)).all fun v =>
        decide (0 < (OccLocalTablesL.localFractionLGT (i + 1) v).2)) = true := by
  decide

private theorem divDepth_before_gl' : ∀ (l x : Fin 16) (d j : Fin 4),
    inSibBlock d l x → j.val < d.val → inSameSubtree j l x := by decide
private theorem divDepth_after_gl' : ∀ (l x : Fin 16) (d j : Fin 4),
    inSibBlock d l x → d.val < j.val → ¬ inSibBlock j l x ∧ ¬ inSameSubtree j l x := by decide

private theorem fin4_xor_invar : ∀ (a l r : Fin 4),
    ((r ^^^ a).val / 2 = ((l ^^^ a).val / 2) ^^^ 1 ↔ r.val / 2 = (l.val / 2) ^^^ 1) ∧
    ((r ^^^ a).val / 2 = (l ^^^ a).val / 2 ↔ r.val / 2 = l.val / 2) ∧
    ((r ^^^ a).val = (l ^^^ a).val ^^^ 1 ↔ r.val = l.val ^^^ 1) ∧
    ((r ^^^ a).val = (l ^^^ a).val ↔ r.val = l.val) := by
  decide

private theorem fin4_xor_cancel : ∀ (a x : Fin 4), (x ^^^ a) ^^^ a = x := by decide
private theorem fin4_xor_self : ∀ (a : Fin 4), a ^^^ a = ⟨0, by decide⟩ := by decide
private theorem fin4_xor2_lo : ∀ r : Fin 4, (r.val = 2 ∨ r.val = 3) →
    ((r ^^^ ⟨2, by decide⟩).val = 0 ∨ (r ^^^ ⟨2, by decide⟩).val = 1) := by decide
private theorem fin4_xor2_hi : ∀ r : Fin 4, (r.val = 0 ∨ r.val = 1) →
    ((r ^^^ ⟨2, by decide⟩).val = 2 ∨ (r ^^^ ⟨2, by decide⟩).val = 3) := by decide

private def swap23Fin4 (x : Fin 4) : Fin 4 :=
  ⟨if x.val = 2 then 3 else if x.val = 3 then 2 else x.val, by split_ifs <;> omega⟩

private theorem swap23Fin4_invol : ∀ x : Fin 4, swap23Fin4 (swap23Fin4 x) = x := by decide

private theorem swap23Fin4_invar : ∀ (l r : Fin 4), (l = ⟨0, by decide⟩ ∨ l = ⟨2, by decide⟩) →
    ((swap23Fin4 r).val / 2 = ((swap23Fin4 l).val / 2) ^^^ 1 ↔ r.val / 2 = (l.val / 2) ^^^ 1) ∧
    ((swap23Fin4 r).val / 2 = (swap23Fin4 l).val / 2 ↔ r.val / 2 = l.val / 2) ∧
    ((swap23Fin4 r).val = (swap23Fin4 l).val ^^^ 1 ↔ r.val = l.val ^^^ 1) ∧
    ((swap23Fin4 r).val = (swap23Fin4 l).val ↔ r.val = l.val) := by
  decide

private theorem fin4_l0_cases : ∀ r : Fin 4,
    (r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3) ∧
    (r.val / 2 = 1 ↔ r.val = 2 ∨ r.val = 3) ∧
    (r.val / 2 = 0 ↔ r.val = 0 ∨ r.val = 1) := by
  decide

/-! #### Regularity Checks for Precomputed Prefix & Multiplicity Grids -/

def reg1 (d0 : Nat) (g : List Nat) : Bool := g.length == d0
def reg2 (d0 d1 : Nat) (g : List (List Nat)) : Bool := g.length == d0 && g.all (reg1 d1)
def reg3 (d0 d1 d2 : Nat) (g : List (List (List Nat))) : Bool := g.length == d0 && g.all (reg2 d1 d2)
def reg4 (d0 d1 d2 d3 : Nat) (g : List (List (List (List Nat)))) : Bool := g.length == d0 && g.all (reg3 d1 d2 d3)

private theorem reg4_mtGrid0 : reg4 7 9 10 10 mtGrid0Lit = true := by decide
private theorem reg4_mtGridM : reg4 7 8 8 5 mtGridMLit = true := by decide
private theorem reg3_mtGridL : reg3 10 15 20 mtGridLLit = true := by decide
private theorem reg4_pfGrid0 : reg4 8 10 11 11 pfGrid0Lit = true := by decide
private theorem reg4_pfGridM : reg4 8 9 9 6 pfGridMLit = true := by decide
private theorem reg3_pfGridL : reg3 11 16 21 pfGridLLit = true := by decide

private theorem enumCWL3_map_eq : enumCWL3.map (fun w => [w.1, w.2.1, w.2.2]) = enumCWL := by decide
private theorem enumCWL3_nodup : enumCWL3.Nodup := by decide
private theorem lgtGroups_flat_nodup : (lgtGroups.flatMap fun g => g.2.2).Nodup := by decide
private theorem lgtGroups_flat_sub : (lgtGroups.flatMap fun g => g.2.2).all (fun w => w ∈ enumCWL3) = true := by decide
private theorem enumCWL3_sub_lgtGroups : enumCWL3.all (fun w => w ∈ lgtGroups.flatMap fun g => g.2.2) = true := by decide
private theorem lgtGroups_tags_ok :
    lgtGroups.all (fun g => g.2.2.all fun w => w.1 == g.1 && ((w.2.2 == 0) == g.2.1)) = true := by decide
private theorem lgtGroups_len_ok : lgtGroups.all (fun g => g.1 ≤ 9) = true := by decide
private theorem enumCWL3_bounds_ok :
    enumCWL3.all (fun w => w.1 ≤ 9 && w.2.1 ≤ 14 && w.2.2 ≤ 19 && w.1 + w.2.1 + w.2.2 == 20) = true := by decide

/-! ### 2. Generic List Indexing, Prefix-Sum Specification & Telescoping Uniqueness -/

private theorem listGet_cons_zero {α : Type} (d a : α) (as : List α) : listGet d (a :: as) 0 = a := rfl
private theorem listGet_cons_succ {α : Type} (d a : α) (as : List α) (n : Nat) :
    listGet d (a :: as) (n + 1) = listGet d as n := rfl

private theorem listGet_mem {α : Type} (d : α) (xs : List α) {i : Nat} (hi : i < xs.length) :
    listGet d xs i ∈ xs := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => exact List.mem_cons_self ..
    | succ i' => exact List.mem_cons_of_mem a (ih (Nat.lt_of_succ_lt_succ hi))

private theorem listGet_map {α β : Type} (d1 : α) (d2 : β) (f : α → β) (xs : List α) {i : Nat} (hi : i < xs.length) :
    listGet d2 (xs.map f) i = f (listGet d1 xs i) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem listGetN_map {α : Type} (d : α) (f : α → Nat) (xs : List α) {i : Nat} (hi : i < xs.length) :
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

private theorem listGetN_eq_listGet (xs : List Nat) (i : Nat) : listGetN xs i = listGet 0 xs i := by
  induction xs generalizing i with
  | nil => rfl
  | cons a as ih => cases i with | zero => rfl | succ i' => exact ih i'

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
  rw [reg2_iff] at h ⊢
  unfold pref2N
  refine ⟨by rw [pref1_length, List.length_map, h.1], pref1_all (fun x => reg1 (d1 + 1) x = true) _ add1N
    (reg1_replicate (d1 + 1)) (fun _ _ ha hb => reg1_add1N ha hb) _ (fun y hy => ?_)⟩
  rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
  exact reg1_pref1N (h.2 x hx)

private theorem reg3_pref3N {d0 d1 d2 : Nat} {g : List (List (List Nat))} (h : reg3 d0 d1 d2 g = true) :
    reg3 (d0 + 1) (d1 + 1) (d2 + 1) (pref3N d1 d2 g) = true := by
  rw [reg3_iff] at h ⊢
  unfold pref3N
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

private theorem reg3_indGrid3 (c0 c1 c2 E : Nat) :
    reg3 (c0 + 1) (c1 + 1) (c2 + 1) (indGrid3 c0 c1 c2 E) = true := by
  unfold indGrid3
  rw [reg3_iff]; refine ⟨by simp, fun y hy => ?_⟩
  rcases List.mem_map.mp hy with ⟨a, _, rfl⟩
  rw [reg2_iff]; refine ⟨by simp, fun z hz => ?_⟩
  rcases List.mem_map.mp hz with ⟨b, _, rfl⟩
  rw [reg1_iff]; simp

private theorem getGrid4_indGrid4 {c0 c1 c2 c3 E i0 i1 i2 i3 : Nat}
    (h0 : i0 ≤ c0) (h1 : i1 ≤ c1) (h2 : i2 ≤ c2) (h3 : i3 ≤ c3) :
    getGrid4 (indGrid4 c0 c1 c2 c3 E) i0 i1 i2 i3 = if i0 + i1 + i2 + i3 = E then 1 else 0 := by
  unfold getGrid4 getGrid3 indGrid4
  rw [listGet_map_range [] (c0 + 1) _ (by omega),
      listGet_map_range [] (c1 + 1) _ (by omega),
      listGet_map_range [] (c2 + 1) _ (by omega),
      listGetN_map_range (c3 + 1) _ (by omega)]

/-- Weighted codeword law: the weight grid `wGrid4 … Wd` (`PairDPLocalGridsBase`, entry `Wd a b c d` on
    the simplex, `0` off it) is regular (the `indGrid4` lemma with digit weights `Wd`). -/
private theorem reg4_wGrid4 (c0 c1 c2 c3 E : Nat) (Wd : Nat → Nat → Nat → Nat → Nat) :
    reg4 (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) (wGrid4 c0 c1 c2 c3 E Wd) = true := by
  unfold wGrid4
  rw [reg4_iff]; refine ⟨by simp, fun x hx => ?_⟩
  rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
  rw [reg3_iff]; refine ⟨by simp, fun y hy => ?_⟩
  rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
  rw [reg2_iff]; refine ⟨by simp, fun z hz => ?_⟩
  rcases List.mem_map.mp hz with ⟨c, _, rfl⟩
  rw [reg1_iff]; simp

private theorem getGrid4_wGrid4 {c0 c1 c2 c3 E i0 i1 i2 i3 : Nat} (Wd : Nat → Nat → Nat → Nat → Nat)
    (h0 : i0 ≤ c0) (h1 : i1 ≤ c1) (h2 : i2 ≤ c2) (h3 : i3 ≤ c3) :
    getGrid4 (wGrid4 c0 c1 c2 c3 E Wd) i0 i1 i2 i3 =
      if i0 + i1 + i2 + i3 = E then Wd i0 i1 i2 i3 else 0 := by
  unfold getGrid4 getGrid3 wGrid4
  rw [listGet_map_range [] (c0 + 1) _ (by omega),
      listGet_map_range [] (c1 + 1) _ (by omega),
      listGet_map_range [] (c2 + 1) _ (by omega),
      listGetN_map_range (c3 + 1) _ (by omega)]

private theorem reg3_wGrid3 (c0 c1 c2 E : Nat) (Wd : Nat → Nat → Nat → Nat) :
    reg3 (c0 + 1) (c1 + 1) (c2 + 1) (wGrid3 c0 c1 c2 E Wd) = true := by
  unfold wGrid3
  rw [reg3_iff]; refine ⟨by simp, fun y hy => ?_⟩
  rcases List.mem_map.mp hy with ⟨a, _, rfl⟩
  rw [reg2_iff]; refine ⟨by simp, fun z hz => ?_⟩
  rcases List.mem_map.mp hz with ⟨b, _, rfl⟩
  rw [reg1_iff]; simp

private theorem getGrid3_wGrid3 {c0 c1 c2 E i0 i1 i2 : Nat} (Wd : Nat → Nat → Nat → Nat)
    (h0 : i0 ≤ c0) (h1 : i1 ≤ c1) (h2 : i2 ≤ c2) :
    getGrid3 (wGrid3 c0 c1 c2 E Wd) i0 i1 i2 = if i0 + i1 + i2 = E then Wd i0 i1 i2 else 0 := by
  unfold getGrid3 wGrid3
  rw [listGet_map_range [] (c0 + 1) _ (by omega),
      listGet_map_range [] (c1 + 1) _ (by omega),
      listGetN_map_range (c2 + 1) _ (by omega)]

private theorem getGrid3_indGrid3 {c0 c1 c2 E i0 i1 i2 : Nat}
    (h0 : i0 ≤ c0) (h1 : i1 ≤ c1) (h2 : i2 ≤ c2) :
    getGrid3 (indGrid3 c0 c1 c2 E) i0 i1 i2 = if i0 + i1 + i2 = E then 1 else 0 := by
  unfold getGrid3 indGrid3
  rw [listGet_map_range [] (c0 + 1) _ (by omega),
      listGet_map_range [] (c1 + 1) _ (by omega),
      listGetN_map_range (c2 + 1) _ (by omega)]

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

private theorem getGrid3_sqGrid3 {d0 d1 d2 : Nat} {p : List (List (List Nat))}
    (hp : reg3 d0 d1 d2 p = true) {r0 r1 r2 : Nat}
    (h0 : r0 < d0) (h1 : r1 < d1) (h2 : r2 < d2) :
    getGrid3 (sqGrid3 p) r0 r1 r2 = (getGrid3 p r0 r1 r2) * (getGrid3 p r0 r1 r2) := by
  rw [reg3_iff] at hp
  have h2p := (reg2_iff _ _ _).mp (hp.2 _ (listGet_mem [] p (i := r0) (by omega)))
  have h1p := (reg1_iff _ _).mp (h2p.2 _ (listGet_mem [] _ (i := r1) (by omega)))
  unfold sqGrid3 getGrid3
  rw [listGet_map [] [] _ p (by omega), listGet_map [] [] _ _ (by omega),
      listGetN_map 0 _ _ (by omega), listGetN_eq_listGet]

/-! ### 3. Row-Hoisted Axis-Collapsed `sumGrid4Vec` Exactness -/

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

private theorem list_sum_eq_finset_range (xs : List Nat) :
    xs.sum = ∑ i ∈ Finset.range xs.length, listGetN xs i := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.sum_cons, List.length_cons, Finset.sum_range_succ', ih, listGetN]; omega

private def isTri7 (m : List (List Nat)) : Prop :=
  m.length = 7 ∧ ∀ v < 7, (listGet [] m v).length = 7 - v

private theorem zeroTri7_spec : isTri7 zeroTri7 ∧ ∀ v o, v + o ≤ 6 → listGetN (listGet [] zeroTri7 v) o = 0 := by
  refine ⟨⟨rfl, fun v hv => by interval_cases v <;> rfl⟩, fun v o hvo => ?_⟩
  have hv : v ≤ 6 := by omega
  have ho : o ≤ 6 := by omega
  interval_cases v <;> interval_cases o <;> first | omega | rfl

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

private theorem addRow_spec (c : Nat) (r ps : List Nat) (hle : r.length ≤ ps.length) :
    (addRow c r ps).length = r.length ∧
    ∀ o < r.length, listGetN (addRow c r ps) o = listGetN r o + c * listGetN ps o := by
  induction r generalizing ps with
  | nil => cases ps <;> simp [addRow]
  | cons a as ih =>
    cases ps with
    | nil => simp at hle
    | cons p ps =>
      simp only [List.length_cons] at hle ⊢
      have hih := ih ps (by omega)
      refine ⟨by simp [addRow, hih.1], fun o ho => ?_⟩
      cases o with
      | zero => rfl
      | succ o' => exact hih.2 o' (Nat.lt_of_succ_lt_succ ho)

private theorem addVecToMat_spec (sv : List Nat) (d : Nat) (acc : List (List Nat))
    (hsv : sv.length = 7) (hacc : isTri7 acc) :
    isTri7 (addVecToMat sv d acc) ∧
    ∀ v o, v + o ≤ 6 →
      listGetN (listGet [] (addVecToMat sv d acc) v) o =
        listGetN (listGet [] acc v) o + listGetN sv v * d ^ o := by
  unfold addVecToMat
  by_cases hd : d = 0
  · subst hd; rw [if_pos rfl]
    have haux : ∀ (k : Nat) (s : List Nat) (m : List (List Nat)),
        s.length = k → m.length = k → (∀ v < k, 1 ≤ (listGet [] m v).length) →
        (addMatFromVecZero s m).length = k ∧
        (∀ v < k, (listGet [] (addMatFromVecZero s m) v).length = (listGet [] m v).length) ∧
        (∀ v < k, ∀ o < (listGet [] m v).length,
          listGetN (listGet [] (addMatFromVecZero s m) v) o =
            listGetN (listGet [] m v) o + listGetN s v * 0 ^ o) := by
      intro k; induction k with
      | zero => intro s m hs hm _; cases s <;> cases m <;> simp_all [addMatFromVecZero]
      | succ k ih =>
        intro s m hs hm hlen
        cases s with | nil => simp at hs | cons a as =>
        cases m with | nil => simp at hm | cons r rs =>
        cases r with
        | nil => have := hlen 0 (Nat.zero_lt_succ _); simp [listGet] at this
        | cons h t =>
          have hih := ih as rs (by simp at hs; exact hs) (by simp at hm; exact hm)
            (fun v hv => hlen (v + 1) (Nat.succ_lt_succ hv))
          refine ⟨by simp [addMatFromVecZero, hih.1], fun v hv => ?_, fun v hv o ho => ?_⟩
          · cases v with
            | zero => simp [addMatFromVecZero, listGet]
            | succ v' => exact hih.2.1 v' (Nat.lt_of_succ_lt_succ hv)
          · cases v with
            | zero =>
              cases o with
              | zero => simp [addMatFromVecZero, listGet, listGetN]
              | succ o' => simp [addMatFromVecZero, listGet, listGetN, zero_pow (Nat.succ_ne_zero o')]
            | succ v' => exact hih.2.2 v' (Nat.lt_of_succ_lt_succ hv) o ho
    have hres := haux 7 sv acc hsv hacc.1 (fun v hv => by rw [hacc.2 v hv]; omega)
    refine ⟨⟨hres.1, fun v hv => (hres.2.1 v hv).trans (hacc.2 v hv)⟩, fun v o hvo => ?_⟩
    exact hres.2.2 v (by omega) o (by rw [hacc.2 v (by omega)]; omega)
  · rw [if_neg hd]
    have haux : ∀ (k : Nat) (s : List Nat) (m : List (List Nat)),
        s.length = k → m.length = k → (∀ v < k, (listGet [] m v).length ≤ 7) →
        (addMatFromVec (pows7 d) s m).length = k ∧
        (∀ v < k, (listGet [] (addMatFromVec (pows7 d) s m) v).length = (listGet [] m v).length) ∧
        (∀ v < k, ∀ o < (listGet [] m v).length,
          listGetN (listGet [] (addMatFromVec (pows7 d) s m) v) o =
            listGetN (listGet [] m v) o + listGetN s v * d ^ o) := by
      intro k; induction k with
      | zero => intro s m hs hm _; cases s <;> cases m <;> simp_all [addMatFromVec]
      | succ k ih =>
        intro s m hs hm hlen
        cases s with | nil => simp at hs | cons a as =>
        cases m with | nil => simp at hm | cons r rs =>
        have hih := ih as rs (by simp at hs; exact hs) (by simp at hm; exact hm)
          (fun v hv => hlen (v + 1) (Nat.succ_lt_succ hv))
        have hrle : r.length ≤ (pows7 d).length := by have := hlen 0 (Nat.zero_lt_succ _); simpa [pows7, listGet] using this
        have hrsp := addRow_spec a r (pows7 d) hrle
        refine ⟨by simp [addMatFromVec, hih.1], fun v hv => ?_, fun v hv o ho => ?_⟩
        · cases v with
          | zero => simpa [addMatFromVec, listGet] using hrsp.1
          | succ v' => exact hih.2.1 v' (Nat.lt_of_succ_lt_succ hv)
        · cases v with
          | zero =>
            simp only [addMatFromVec, listGet, listGetN]
            have ho7 : o < 7 := lt_of_lt_of_le ho (hlen 0 (Nat.zero_lt_succ _))
            rw [hrsp.2 o ho, listGetN_pows7 d ho7]
          | succ v' => exact hih.2.2 v' (Nat.lt_of_succ_lt_succ hv) o ho
    have hres := haux 7 sv acc hsv hacc.1 (fun v hv => by rw [hacc.2 v hv]; omega)
    refine ⟨⟨hres.1, fun v hv => (hres.2.1 v hv).trans (hacc.2 v hv)⟩, fun v o hvo => ?_⟩
    exact hres.2.2 v (by omega) o (by rw [hacc.2 v (by omega)]; omega)

private def glVecA (pf : List (List (List (List Nat)))) (D0 D1 D2 D3 mask e0 e1 e2 e3 : Nat) : Nat :=
  let m0 := (mask &&& 1) != 0; let m1 := (mask &&& 2) != 0
  let m2 := (mask &&& 4) != 0; let m3 := (mask &&& 8) != 0
  getGrid4 pf (if m0 then e0 else D0) (if m1 then e1 else D1) (if m2 then e2 else D2) (if m3 then e3 else D3)

private def glVecD (pf : List (List (List (List Nat)))) (D0 D1 D2 D3 mask e0 e1 e2 : Nat) : Nat :=
  let m0 := (mask &&& 1) != 0; let m1 := (mask &&& 2) != 0
  let m2 := (mask &&& 4) != 0; let m3 := (mask &&& 8) != 0
  (if m0 then 0 else 8 * getGrid4 pf D0 D1 D2 D3) +
  (if m1 then 0 else 4 * getGrid4 pf (if m0 then e0 else D0) D1 D2 D3) +
  (if m2 then 0 else 2 * getGrid4 pf (if m0 then e0 else D0) (if m1 then e1 else D1) D2 D3) +
  (if m3 then 0 else getGrid4 pf (if m0 then e0 else D0) (if m1 then e1 else D1) (if m2 then e2 else D2) D3)

private theorem sumGrid4Vec_go2_spec (D2 D3 : Nat) (m2 m3 : Bool)
    (p1 : List (List Nat)) (hp1 : ∀ i ≤ D2, D3 ≤ (listGet [] p1 i).length) (d012 : Nat) :
    ∀ (e2 : Nat) (rs : List (List Nat)) (acc : List (List Nat)),
      isTri7 acc → (m2 = false → rs.length ≤ 1) → (∀ r ∈ rs, r.length ≤ D3) →
      (m2 = true → e2 + rs.length ≤ D2) →
      isTri7 (sumGrid4Vec.go2 D2 D3 m2 m3 p1 d012 e2 rs acc) ∧
      ∀ v o, v + o ≤ 6 →
        listGetN (listGet [] (sumGrid4Vec.go2 D2 D3 m2 m3 p1 d012 e2 rs acc) v) o =
          listGetN (listGet [] acc v) o +
            ∑ i2 ∈ Finset.range rs.length, ∑ i3 ∈ Finset.range D3,
              listGetN (listGet [] rs i2) i3 *
                (listGetN (listGet [] p1 (if m2 then e2 + i2 else D2)) (if m3 then i3 else D3)) ^ v *
                (d012 + (if m3 then 0 else listGetN (listGet [] p1 (if m2 then e2 + i2 else D2)) D3)) ^ o := by
  intro e2 rs; induction rs generalizing e2 with
  | nil => intro acc hacc _ _ _; simp [sumGrid4Vec.go2, hacc]
  | cons r rs ih =>
    intro acc hacc hlenF hrlen hlenT
    have hrD3 : r.length ≤ D3 := hrlen r (List.mem_cons_self ..)
    let p2 := listGet [] p1 (if m2 then e2 else D2)
    let dVal := d012 + (if m3 then 0 else listGetN p2 D3)
    have hp2len : D3 ≤ p2.length := by
      dsimp only [p2]; apply hp1; cases m2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact le_rfl
      · have := hlenT rfl; simp only [List.length_cons] at this; omega
    let acc' :=
      if m3 then addVecToMat (sumRowA r p2 [0, 0, 0, 0, 0, 0, 0]) dVal acc
      else if r.sum = 0 then acc
      else addVecToMat (addScaled7 r.sum (listGetN p2 D3) [0, 0, 0, 0, 0, 0, 0]) dVal acc
    have hacc' : isTri7 acc' ∧ ∀ v o, v + o ≤ 6 →
        listGetN (listGet [] acc' v) o = listGetN (listGet [] acc v) o +
          ∑ i3 ∈ Finset.range D3, listGetN r i3 * (listGetN p2 (if m3 then i3 else D3)) ^ v * dVal ^ o := by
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
          refine ⟨hacc, fun v o _ => ?_⟩
          have h0 : ∑ i3 ∈ Finset.range D3, listGetN r i3 * (listGetN p2 D3) ^ v * dVal ^ o = 0 := by
            rw [← Finset.sum_mul, ← Finset.sum_mul, hpad1, hr0, zero_mul, zero_mul]
          rw [h0, Nat.add_zero]
        · rw [if_neg hr0]
          have hsc := addScaled7_spec r.sum (listGetN p2 D3) [0, 0, 0, 0, 0, 0, 0] rfl
          have hadd := addVecToMat_spec _ dVal acc hsc.1 hacc
          refine ⟨hadd.1, fun v o hvo => ?_⟩
          rw [hadd.2 v o hvo, hsc.2 v (by omega)]
          have hz0 : listGetN [0, 0, 0, 0, 0, 0, 0] v = 0 := by
            have hv : v < 7 := by omega
            interval_cases v <;> rfl
          rw [hz0, Nat.zero_add, ← Finset.sum_mul, ← Finset.sum_mul, hpad1]
      · simp only [↓reduceIte]
        have hsr := sumRowA_spec r p2 [0, 0, 0, 0, 0, 0, 0] rfl (hrD3.trans hp2len)
        have hadd := addVecToMat_spec _ dVal acc hsr.1 hacc
        refine ⟨hadd.1, fun v o hvo => ?_⟩
        rw [hadd.2 v o hvo, hsr.2 v (by omega)]
        have hz0 : listGetN [0, 0, 0, 0, 0, 0, 0] v = 0 := by
          have hv : v < 7 := by omega
          interval_cases v <;> rfl
        rw [hz0, Nat.zero_add, Finset.sum_mul]
        congr 1
        simpa only [Nat.mul_assoc] using hpad (fun i3 => (listGetN p2 i3) ^ v * dVal ^ o)
    have hih := ih (e2 + 1) acc' hacc'.1 (fun hm2 => by have := hlenF hm2; simp only [List.length_cons] at this; omega)
      (fun x hx => hrlen x (List.mem_cons_of_mem r hx))
      (fun hm2 => by have := hlenT hm2; simp only [List.length_cons] at this; omega)
    refine ⟨hih.1, fun v o hvo => ?_⟩
    change listGetN (listGet [] (sumGrid4Vec.go2 D2 D3 m2 m3 p1 d012 (e2 + 1) rs acc') v) o = _
    rw [hih.2 v o hvo, hacc'.2 v o hvo, List.length_cons, Finset.sum_range_succ']
    have htail : ∑ x ∈ Finset.range rs.length, ∑ i3 ∈ Finset.range D3,
        listGetN (listGet [] rs x) i3 *
          (listGetN (listGet [] p1 (if m2 then e2 + 1 + x else D2)) (if m3 then i3 else D3)) ^ v *
          (d012 + (if m3 then 0 else listGetN (listGet [] p1 (if m2 then e2 + 1 + x else D2)) D3)) ^ o =
      ∑ x ∈ Finset.range rs.length, ∑ i3 ∈ Finset.range D3,
        listGetN (listGet [] (r :: rs) (x + 1)) i3 *
          (listGetN (listGet [] p1 (if m2 then e2 + (x + 1) else D2)) (if m3 then i3 else D3)) ^ v *
          (d012 + (if m3 then 0 else listGetN (listGet [] p1 (if m2 then e2 + (x + 1) else D2)) D3)) ^ o := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i3 _ => ?_
      rw [show e2 + 1 + x = e2 + (x + 1) by omega]; rfl
    rw [htail]; simp only [listGet, Nat.add_zero, p2, dVal]; omega

private theorem sumGrid4Vec_go1_spec (D1 D2 D3 : Nat) (m1 m2 m3 : Bool)
    (p0 : List (List (List Nat))) (hp0 : reg3 (D1 + 1) (D2 + 1) (D3 + 1) p0 = true) (d01 : Nat) :
    ∀ (e1 : Nat) (ss : List (List (List Nat))) (acc : List (List Nat)),
      isTri7 acc → (m1 = false → ss.length ≤ 1) →
      (∀ s ∈ ss, reg2 D2 D3 s = true) →
      (m1 = true → e1 + ss.length ≤ D1) →
      isTri7 (sumGrid4Vec.go1 D1 D2 D3 m1 m2 m3 p0 d01 e1 ss acc) ∧
      ∀ v o, v + o ≤ 6 →
        listGetN (listGet [] (sumGrid4Vec.go1 D1 D2 D3 m1 m2 m3 p0 d01 e1 ss acc) v) o =
          listGetN (listGet [] acc v) o +
            ∑ i1 ∈ Finset.range ss.length, ∑ i2 ∈ Finset.range D2, ∑ i3 ∈ Finset.range D3,
              getGrid3 ss i1 i2 i3 *
                (getGrid3 p0 (if m1 then e1 + i1 else D1) (if m2 then i2 else D2) (if m3 then i3 else D3)) ^ v *
                (d01 + (if m2 then 0 else 2 * getGrid3 p0 (if m1 then e1 + i1 else D1) D2 D3) +
                       (if m3 then 0 else getGrid3 p0 (if m1 then e1 + i1 else D1) (if m2 then i2 else D2) D3)) ^ o := by
  intro e1 ss; induction ss generalizing e1 with
  | nil => intro acc hacc _ _ _; simp [sumGrid4Vec.go1, hacc]
  | cons s ss ih =>
    intro acc hacc hlenF hslen hlenT
    have hsReg := (reg2_iff D2 D3 s).mp (hslen s (List.mem_cons_self ..))
    let p1 := listGet [] p0 (if m1 then e1 else D1)
    let d012 := d01 + (if m2 then 0 else 2 * listGetN (listGet [] p1 D2) D3)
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
    have hgo2 := sumGrid4Vec_go2_spec D2 D3 m2 m3 p1 hp1len d012 0 s' acc hacc
      (fun hm2 => by simp [s', hm2]) hs'rlen (fun hm2 => by simp [s', hm2, hsReg.1])
    have hstep1 : ∀ v o, v + o ≤ 6 →
        listGetN (listGet [] (sumGrid4Vec.go2 D2 D3 m2 m3 p1 d012 0 s' acc) v) o =
          listGetN (listGet [] acc v) o +
            ∑ i2 ∈ Finset.range D2, ∑ i3 ∈ Finset.range D3,
              listGetN (listGet [] s i2) i3 *
                (listGetN (listGet [] p1 (if m2 then i2 else D2)) (if m3 then i3 else D3)) ^ v *
                (d012 + (if m3 then 0 else listGetN (listGet [] p1 (if m2 then i2 else D2)) D3)) ^ o := by
      intro v o hvo
      rw [hgo2.2 v o hvo]
      congr 1
      cases m2
      · simp only [s', Bool.false_eq_true, ↓reduceIte, List.length_singleton, Finset.range_one, Finset.sum_singleton, listGet]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i3 _ => ?_
        rw [foldl_zipAddN_get s [] i3, hsReg.1]
        simp only [listGetN, Nat.zero_add, Finset.sum_mul]
      · simp only [s', ↓reduceIte, hsReg.1, Nat.zero_add]
    have hih := ih (e1 + 1) (sumGrid4Vec.go2 D2 D3 m2 m3 p1 d012 0 s' acc) hgo2.1
      (fun hm1 => by have := hlenF hm1; simp only [List.length_cons] at this; omega)
      (fun x hx => hslen x (List.mem_cons_of_mem s hx))
      (fun hm1 => by have := hlenT hm1; simp only [List.length_cons] at this; omega)
    refine ⟨hih.1, fun v o hvo => ?_⟩
    change listGetN (listGet [] (sumGrid4Vec.go1 D1 D2 D3 m1 m2 m3 p0 d01 (e1 + 1) ss
        (sumGrid4Vec.go2 D2 D3 m2 m3 p1 d012 0 s' acc)) v) o = _
    rw [hih.2 v o hvo, hstep1 v o hvo, List.length_cons, Finset.sum_range_succ']
    have htail : ∑ x ∈ Finset.range ss.length, ∑ i2 ∈ Finset.range D2, ∑ i3 ∈ Finset.range D3,
        getGrid3 ss x i2 i3 *
          (getGrid3 p0 (if m1 then e1 + 1 + x else D1) (if m2 then i2 else D2) (if m3 then i3 else D3)) ^ v *
          (d01 + (if m2 then 0 else 2 * getGrid3 p0 (if m1 then e1 + 1 + x else D1) D2 D3) +
                 (if m3 then 0 else getGrid3 p0 (if m1 then e1 + 1 + x else D1) (if m2 then i2 else D2) D3)) ^ o =
      ∑ x ∈ Finset.range ss.length, ∑ i2 ∈ Finset.range D2, ∑ i3 ∈ Finset.range D3,
        getGrid3 (s :: ss) (x + 1) i2 i3 *
          (getGrid3 p0 (if m1 then e1 + (x + 1) else D1) (if m2 then i2 else D2) (if m3 then i3 else D3)) ^ v *
          (d01 + (if m2 then 0 else 2 * getGrid3 p0 (if m1 then e1 + (x + 1) else D1) D2 D3) +
                 (if m3 then 0 else getGrid3 p0 (if m1 then e1 + (x + 1) else D1) (if m2 then i2 else D2) D3)) ^ o := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i2 _ => Finset.sum_congr rfl fun i3 _ => ?_
      rw [show e1 + 1 + x = e1 + (x + 1) by omega]; rfl
    rw [htail]; simp only [getGrid3, listGet, Nat.add_zero, p1, d012]; omega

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

private theorem sumGrid4Vec_go0_spec (pf : List (List (List (List Nat)))) (D0 D1 D2 D3 : Nat)
    (hpf : reg4 (D0 + 1) (D1 + 1) (D2 + 1) (D3 + 1) pf = true) (hD1 : 0 < D1) (m0 m1 m2 m3 : Bool) (d0 : Nat) :
    ∀ (e0 : Nat) (bs : List (List (List (List Nat)))) (acc : List (List Nat)),
      isTri7 acc → (m0 = false → bs.length ≤ 1) →
      (∀ b ∈ bs, reg3 D1 D2 D3 b = true) →
      (m0 = true → e0 + bs.length ≤ D0) →
      isTri7 (sumGrid4Vec.go0 pf D1 D2 D3 m0 m1 m2 m3 d0 (listGet [] pf D0) e0 bs acc) ∧
      ∀ v o, v + o ≤ 6 →
        listGetN (listGet [] (sumGrid4Vec.go0 pf D1 D2 D3 m0 m1 m2 m3 d0 (listGet [] pf D0) e0 bs acc) v) o =
          listGetN (listGet [] acc v) o +
            ∑ i0 ∈ Finset.range bs.length, ∑ i1 ∈ Finset.range D1, ∑ i2 ∈ Finset.range D2, ∑ i3 ∈ Finset.range D3,
              getGrid4 bs i0 i1 i2 i3 *
                (getGrid4 pf (if m0 then e0 + i0 else D0) (if m1 then i1 else D1) (if m2 then i2 else D2) (if m3 then i3 else D3)) ^ v *
                (d0 + (if m1 then 0 else 4 * getGrid4 pf (if m0 then e0 + i0 else D0) D1 D2 D3) +
                      (if m2 then 0 else 2 * getGrid4 pf (if m0 then e0 + i0 else D0) (if m1 then i1 else D1) D2 D3) +
                      (if m3 then 0 else getGrid4 pf (if m0 then e0 + i0 else D0) (if m1 then i1 else D1) (if m2 then i2 else D2) D3)) ^ o := by
  intro e0 bs; induction bs generalizing e0 with
  | nil => intro acc hacc _ _ _; simp [sumGrid4Vec.go0, hacc]
  | cons b bs ih =>
    intro acc hacc hlenF hblen hlenT
    have hbReg := (reg3_iff D1 D2 D3 b).mp (hblen b (List.mem_cons_self ..))
    let p0 := if m0 then listGet [] pf e0 else listGet [] pf D0
    let d01 := d0 + (if m1 then 0 else 4 * getGrid3 p0 D1 D2 D3)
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
    have hgo1 := sumGrid4Vec_go1_spec D1 D2 D3 m1 m2 m3 p0 hp0Reg d01 0 b' acc hacc
      (fun hm1 => by simp [b', hm1]) hb'reg (fun hm1 => by simp [b', hm1, hbReg.1])
    have hstep0 : ∀ v o, v + o ≤ 6 →
        listGetN (listGet [] (sumGrid4Vec.go1 D1 D2 D3 m1 m2 m3 p0 d01 0 b' acc) v) o =
          listGetN (listGet [] acc v) o +
            ∑ i1 ∈ Finset.range D1, ∑ i2 ∈ Finset.range D2, ∑ i3 ∈ Finset.range D3,
              getGrid3 b i1 i2 i3 *
                (getGrid3 p0 (if m1 then i1 else D1) (if m2 then i2 else D2) (if m3 then i3 else D3)) ^ v *
                (d01 + (if m2 then 0 else 2 * getGrid3 p0 (if m1 then i1 else D1) D2 D3) +
                       (if m3 then 0 else getGrid3 p0 (if m1 then i1 else D1) (if m2 then i2 else D2) D3)) ^ o := by
      intro v o hvo
      rw [hgo1.2 v o hvo]
      congr 1
      cases m1
      · simp only [b', Bool.false_eq_true, ↓reduceIte, List.length_singleton, Finset.range_one, Finset.sum_singleton, getGrid3, listGet]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i2 _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i3 _ => ?_
        rw [foldl_zipAdd2_get b [] i2 i3, hbReg.1]
        simp only [listGet, listGetN, Nat.zero_add, Finset.sum_mul]
      · simp only [b', ↓reduceIte, hbReg.1, Nat.zero_add]
    have hih := ih (e0 + 1) (sumGrid4Vec.go1 D1 D2 D3 m1 m2 m3 p0 d01 0 b' acc) hgo1.1
      (fun hm0 => by have := hlenF hm0; simp only [List.length_cons] at this; omega)
      (fun x hx => hblen x (List.mem_cons_of_mem b hx))
      (fun hm0 => by have := hlenT hm0; simp only [List.length_cons] at this; omega)
    refine ⟨hih.1, fun v o hvo => ?_⟩
    change listGetN (listGet [] (sumGrid4Vec.go0 pf D1 D2 D3 m0 m1 m2 m3 d0 (listGet [] pf D0) (e0 + 1) bs
        (sumGrid4Vec.go1 D1 D2 D3 m1 m2 m3 p0 d01 0 b' acc)) v) o = _
    rw [hih.2 v o hvo, hstep0 v o hvo, List.length_cons, Finset.sum_range_succ']
    have htail : ∑ x ∈ Finset.range bs.length, ∑ i1 ∈ Finset.range D1, ∑ i2 ∈ Finset.range D2, ∑ i3 ∈ Finset.range D3,
        getGrid4 bs x i1 i2 i3 *
          (getGrid4 pf (if m0 then e0 + 1 + x else D0) (if m1 then i1 else D1) (if m2 then i2 else D2) (if m3 then i3 else D3)) ^ v *
          (d0 + (if m1 then 0 else 4 * getGrid4 pf (if m0 then e0 + 1 + x else D0) D1 D2 D3) +
                (if m2 then 0 else 2 * getGrid4 pf (if m0 then e0 + 1 + x else D0) (if m1 then i1 else D1) D2 D3) +
                (if m3 then 0 else getGrid4 pf (if m0 then e0 + 1 + x else D0) (if m1 then i1 else D1) (if m2 then i2 else D2) D3)) ^ o =
      ∑ x ∈ Finset.range bs.length, ∑ i1 ∈ Finset.range D1, ∑ i2 ∈ Finset.range D2, ∑ i3 ∈ Finset.range D3,
        getGrid4 (b :: bs) (x + 1) i1 i2 i3 *
          (getGrid4 pf (if m0 then e0 + (x + 1) else D0) (if m1 then i1 else D1) (if m2 then i2 else D2) (if m3 then i3 else D3)) ^ v *
          (d0 + (if m1 then 0 else 4 * getGrid4 pf (if m0 then e0 + (x + 1) else D0) D1 D2 D3) +
                (if m2 then 0 else 2 * getGrid4 pf (if m0 then e0 + (x + 1) else D0) (if m1 then i1 else D1) D2 D3) +
                (if m3 then 0 else getGrid4 pf (if m0 then e0 + (x + 1) else D0) (if m1 then i1 else D1) (if m2 then i2 else D2) D3)) ^ o := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i1 _ =>
        Finset.sum_congr rfl fun i2 _ => Finset.sum_congr rfl fun i3 _ => ?_
      rw [show e0 + 1 + x = e0 + (x + 1) by omega]; rfl
    rw [htail]; simp only [getGrid4, listGet, Nat.add_zero, p0, d01]
    cases m0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem sumGrid4Vec_spec (pf : List (List (List (List Nat)))) (D0 D1 D2 D3 mask : Nat)
    (wt : List (List (List (List Nat))))
    (hpf : reg4 (D0 + 1) (D1 + 1) (D2 + 1) (D3 + 1) pf = true)
    (hwt : reg4 D0 D1 D2 D3 wt = true) (hD0 : 0 < D0) (hD1 : 0 < D1) {v o : Nat} (hvo : v + o ≤ 6) :
    listGetN (listGet [] (sumGrid4Vec pf D0 D1 D2 D3 mask wt) v) o =
      ∑ e0 ∈ Finset.range D0, ∑ e1 ∈ Finset.range D1, ∑ e2 ∈ Finset.range D2, ∑ e3 ∈ Finset.range D3,
        getGrid4 wt e0 e1 e2 e3 * (glVecA pf D0 D1 D2 D3 mask e0 e1 e2 e3) ^ v *
          (glVecD pf D0 D1 D2 D3 mask e0 e1 e2) ^ o := by
  have hwt' := (reg4_iff D0 D1 D2 D3 wt).mp hwt
  unfold sumGrid4Vec
  dsimp only
  set m0 := (mask &&& 1) != 0
  set m1 := (mask &&& 2) != 0
  set m2 := (mask &&& 4) != 0
  set m3 := (mask &&& 8) != 0
  set d0 := if m0 then 0 else 8 * getGrid4 pf D0 D1 D2 D3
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
  have hgo0 := sumGrid4Vec_go0_spec pf D0 D1 D2 D3 hpf hD1 m0 m1 m2 m3 d0 0 wt' zeroTri7
    zeroTri7_spec.1 (fun hm0 => by simp [wt', hm0]) hwt'reg (fun hm0 => by simp [wt', hm0, hwt'.1])
  rw [hgo0.2 v o hvo, zeroTri7_spec.2 v o hvo, Nat.zero_add]
  unfold glVecA glVecD; dsimp only
  cases hm0 : m0
  · simp only [wt', hm0, Bool.false_eq_true, ↓reduceIte, List.length_singleton, Finset.range_one, Finset.sum_singleton, getGrid4, listGet]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e1 _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e2 _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e3 _ => ?_
    rw [foldl_zipAdd3_get wt [] e1 e2 e3, hwt'.1]
    simp only [getGrid4, getGrid3, listGet, listGetN, Nat.zero_add, Finset.sum_mul, d0, m0, m1, m2, m3, hm0, Bool.false_eq_true, ↓reduceIte]
  · simp only [wt', hm0, ↓reduceIte, hwt'.1, Nat.zero_add, d0, m0, m1, m2, m3]

/-! #### Weight link: row weight listings = digit weight grids (kernel checks, before `Classical`)

The rank multiplicities are listed by `OccLocalWCut0.wt0` / `OccLocalWCutM.wtM` in `enumCW0` / `enumCWM`
order (the form of `OccLocalCert.guardlessLocalBoundW0` / `WM` and `BgsWOrder.bgsW0_hW` / `bgsWM_hW`);
the 2-target grids read them as digit weights `getGrid4 wGrid0WLit` / `getGrid4 wGridMWLit`. -/

/-- Round 0: on every word of `enumCW0`, the listed weight is the weight grid entry at its digits. -/
private theorem wt0_grid_chk :
    (enumCW0.map (fun e => if OccLocalWCut0.wt0.getD (enumCW0.idxOf e) 0 =
      getGrid4 wGrid0WLit (e.getD 0 0) (e.getD 1 0) (e.getD 2 0) (e.getD 3 0) then 0 else 1)).sum = 0 := by
  decide +kernel

/-- Middle rounds: the same check over `enumCWM` against `wGridMWLit`. -/
private theorem wtM_grid_chk :
    (enumCWM.map (fun e => if OccLocalWCutM.wtM.getD (enumCWM.idxOf e) 0 =
      getGrid4 wGridMWLit (e.getD 0 0) (e.getD 1 0) (e.getD 2 0) (e.getD 3 0) then 0 else 1)).sum = 0 := by
  decide +kernel

/-- Round-0 weight link: a codeword's listed weight is the weight grid entry at its digits. -/
private theorem wt0_eq_grid (w : ValidCW shape0) :
    OccLocalWCut0.wt0.getD (enumCW0.idxOf (digOf hm0 w)) 0 =
      getGrid4 wGrid0WLit (w.val ⟨0, by decide⟩).val (w.val ⟨1, by decide⟩).val
        (w.val ⟨2, by decide⟩).val (w.val ⟨3, by decide⟩).val := by
  have h := row0_enum (fun e => if OccLocalWCut0.wt0.getD (enumCW0.idxOf e) 0 =
      getGrid4 wGrid0WLit (e.getD 0 0) (e.getD 1 0) (e.getD 2 0) (e.getD 3 0) then 0 else 1)
  rw [wt0_grid_chk] at h
  have hw := (Finset.sum_eq_zero_iff.mp h) w (Finset.mem_univ w)
  split_ifs at hw with hc
  exact hc

/-- Middle-round weight link. -/
private theorem wtM_eq_grid (w : ValidCW shapeM) :
    OccLocalWCutM.wtM.getD (enumCWM.idxOf (digOf hmM w)) 0 =
      getGrid4 wGridMWLit (w.val ⟨0, by decide⟩).val (w.val ⟨1, by decide⟩).val
        (w.val ⟨2, by decide⟩).val (w.val ⟨3, by decide⟩).val := by
  have h := rowM_enum (fun e => if OccLocalWCutM.wtM.getD (enumCWM.idxOf e) 0 =
      getGrid4 wGridMWLit (e.getD 0 0) (e.getD 1 0) (e.getD 2 0) (e.getD 3 0) then 0 else 1)
  rw [wtM_grid_chk] at h
  have hw := (Finset.sum_eq_zero_iff.mp h) w (Finset.mem_univ w)
  split_ifs at hw with hc
  exact hc

/-- Terminal round (round 11): on every word of `enumCWL`, the listed weight is `wGridLWLit` at its digits. -/
private theorem wtL_grid_chk :
    (enumCWL.map (fun e => if OccLocalWCutL.wtL.getD (enumCWL.idxOf e) 0 =
      getGrid3 wGridLWLit (e.getD 0 0) (e.getD 1 0) (e.getD 2 0) then 0 else 1)).sum = 0 := by
  decide +kernel

/-- Terminal-round weight link. -/
private theorem wtL_eq_grid (w : ValidCW shapeL) :
    OccLocalWCutL.wtL.getD (enumCWL.idxOf (digOfL w)) 0 =
      getGrid3 wGridLWLit (w.val ⟨0, by decide⟩).val (w.val ⟨1, by decide⟩).val
        (w.val ⟨2, by decide⟩).val := by
  have h := sum_validCWL_eq_enum (fun e => if OccLocalWCutL.wtL.getD (enumCWL.idxOf e) 0 =
      getGrid3 wGridLWLit (e.getD 0 0) (e.getD 1 0) (e.getD 2 0) then 0 else 1)
  rw [wtL_grid_chk] at h
  have hw := (Finset.sum_eq_zero_iff.mp h) w (Finset.mem_univ w)
  split_ifs at hw with hc
  exact hc

/-! ### 4. Classical Local Coverage Proofs (`1-Target` & `2-Target`, Guardless & Round-11) -/

section ClassicalPairLocal
attribute [local instance] Classical.decEq Classical.propDecidable

private abbrev f40 : Fin 4 := ⟨0, by decide⟩
private abbrev f41 : Fin 4 := ⟨1, by decide⟩
private abbrev f42 : Fin 4 := ⟨2, by decide⟩
private abbrev f43 : Fin 4 := ⟨3, by decide⟩
private abbrev f30 : Fin 3 := ⟨0, by decide⟩
private abbrev f31 : Fin 3 := ⟨1, by decide⟩
private abbrev f32 : Fin 3 := ⟨2, by decide⟩

private theorem foldl_add_range_int (n : Nat) (f : Nat → Int) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ, ih]

private theorem neg_one_pow_eq_if (k : Nat) :
    (if k % 2 = 1 then (-1 : Int) else 1) = (-1 : Int) ^ k := by
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · simp [← two_mul, pow_mul]
  · simp [show (2 * t + 1) % 2 = 1 by omega, pow_succ, pow_mul]

private theorem list_rat_sum_check (pairs : List (Nat × Nat))
    (hpos : ∀ p ∈ pairs, 0 < p.2) :
    let den : Nat := pairs.foldl (fun acc p => acc * p.2) 1
    let num : Nat := pairs.foldl (fun acc p => acc + p.1 * (den / p.2)) 0
    0 < den ∧ (pairs.map fun p => (p.1 : ℚ) / (p.2 : ℚ)).sum = (num : ℚ) / (den : ℚ) := by
  have hprod_mul : ∀ (l : List (Nat × Nat)) (init : Nat),
      l.foldl (fun acc p => acc * p.2) init = init * (l.map Prod.snd).prod := by
    intro l; induction l with
    | nil => intro init; simp
    | cons x xs ih => intro init; simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih]; ring
  have hden_eq : pairs.foldl (fun acc p => acc * p.2) 1 = (pairs.map Prod.snd).prod := by
    rw [hprod_mul, one_mul]
  have hden_pos : 0 < (pairs.map Prod.snd).prod := by
    have haux : ∀ (l : List (Nat × Nat)), (∀ p ∈ l, 0 < p.2) → 0 < (l.map Prod.snd).prod := by
      intro l; induction l with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hl; simp only [List.map_cons, List.prod_cons]
        exact Nat.mul_pos (hl x (List.mem_cons_self ..)) (ih fun p hp => hl p (List.mem_cons_of_mem x hp))
    exact haux pairs hpos
  have hnum_gen : ∀ (l : List (Nat × Nat)) (D init : Nat),
      (∀ p ∈ l, p.2 ∣ D ∧ 0 < p.2) → 0 < D →
      ((l.foldl (fun acc p => acc + p.1 * (D / p.2)) init : Nat) : ℚ) / (D : ℚ) =
        (init : ℚ) / (D : ℚ) + (l.map fun p => (p.1 : ℚ) / (p.2 : ℚ)).sum := by
    intro l; induction l with
    | nil => intro D init _ _; simp
    | cons x xs ih =>
      intro D init hall hD
      have hx := hall x (List.mem_cons_self ..)
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih D (init + x.1 * (D / x.2)) (fun p hp => hall p (List.mem_cons_of_mem x hp)) hD]
      have hterm : ((x.1 : ℚ) * ((D / x.2 : Nat) : ℚ)) / (D : ℚ) = (x.1 : ℚ) / (x.2 : ℚ) := by
        have hmul : x.2 * (D / x.2) = D := Nat.mul_div_cancel' hx.1
        have hDne : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
        have hxne : (x.2 : ℚ) ≠ 0 := by exact_mod_cast hx.2.ne'
        rw [div_eq_div_iff hDne hxne]
        have hmulq : (x.2 : ℚ) * ((D / x.2 : Nat) : ℚ) = (D : ℚ) := by exact_mod_cast hmul
        calc (x.1 : ℚ) * ((D / x.2 : Nat) : ℚ) * (x.2 : ℚ)
            = (x.1 : ℚ) * ((x.2 : ℚ) * ((D / x.2 : Nat) : ℚ)) := by ring
          _ = (x.1 : ℚ) * (D : ℚ) := by rw [hmulq]
      push_cast; rw [add_div, hterm]; ring
  dsimp only
  refine ⟨by rw [hden_eq]; exact hden_pos, ?_⟩
  rw [hden_eq]
  have hres := hnum_gen pairs (pairs.map Prod.snd).prod 0
    (fun p hp => ⟨List.dvd_prod (List.mem_map.mpr ⟨p, hp, rfl⟩), hpos p hp⟩) hden_pos
  simp only [Nat.cast_zero, zero_div, zero_add] at hres
  exact hres.symm

/-! #### 4a. Exact weighted `pfGrid` and `mtGrid` characterizations

Weighted codeword law: every count over round-0 / middle codewords becomes a `W`-sum (`W` = rank
multiplicity). The prefix grids are taken over the weight grids `wGrid4 … Wd` (`Wd` = weight at a digit
tuple); the list machinery above (`pref4N`, `getGrid4_pref4N`, `eq_of_sum4_eq`, `getGrid4_sqGrid4`,
`sumGrid4Vec_spec`, `glVecA`, `glVecD`) is generic over `Nat` grids and is used unchanged. The terminal
grids stay uniform (`card_boundedCW_eq_pfGrid3L`, `getGrid3_mtGridL_eq`). -/

/-- **Weighted `card_boundedCW_eq_pfGrid4`**: the `W`-sum over a digit box is a prefix sum of the
    weight grid. `hW` ties `W` to the grid's digit function. -/
private theorem wsum_boundedCW_eq_pfGrid4W {sh : BgsShape} (hm : sh.m = 4)
    (c0 c1 c2 c3 : ℕ) (Wd : ℕ → ℕ → ℕ → ℕ → ℕ) (W : ValidCW sh → ℕ)
    (hW : ∀ w : ValidCW sh, W w = Wd (w.val ⟨0, by omega⟩).val (w.val ⟨1, by omega⟩).val
      (w.val ⟨2, by omega⟩).val (w.val ⟨3, by omega⟩).val)
    (pf : List (List (List (List ℕ))))
    (hc0 : sh.caps ⟨0, by omega⟩ = c0) (hc1 : sh.caps ⟨1, by omega⟩ = c1)
    (hc2 : sh.caps ⟨2, by omega⟩ = c2) (hc3 : sh.caps ⟨3, by omega⟩ = c3)
    (hpf : pref4N (c1 + 1) (c2 + 1) (c3 + 1) (wGrid4 c0 c1 c2 c3 sh.E Wd) = pf)
    {r0 r1 r2 r3 : ℕ} (hr0 : r0 ≤ c0 + 1) (hr1 : r1 ≤ c1 + 1) (hr2 : r2 ≤ c2 + 1) (hr3 : r3 ≤ c3 + 1) :
    ∑ a ∈ boundedCW sh (fun i => match i.val with | 0 => r0 | 1 => r1 | 2 => r2 | _ => r3), W a =
      getGrid4 pf r0 r1 r2 r3 := by
  rw [← hpf, getGrid4_pref4N (reg4_wGrid4 c0 c1 c2 c3 sh.E Wd) hr0 hr1 hr2 hr3]
  have hsum : ∑ i0 ∈ Finset.range r0, ∑ i1 ∈ Finset.range r1, ∑ i2 ∈ Finset.range r2,
      ∑ i3 ∈ Finset.range r3, getGrid4 (wGrid4 c0 c1 c2 c3 sh.E Wd) i0 i1 i2 i3 =
      ∑ t ∈ (Finset.range r0 ×ˢ Finset.range r1 ×ˢ Finset.range r2 ×ˢ Finset.range r3).filter
        (fun t => t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = sh.E), Wd t.1 t.2.1 t.2.2.1 t.2.2.2 := by
    rw [Finset.sum_filter]; simp_rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i0 h0 => Finset.sum_congr rfl fun i1 h1 =>
      Finset.sum_congr rfl fun i2 h2 => Finset.sum_congr rfl fun i3 h3 => ?_
    simp only [Finset.mem_range] at h0 h1 h2 h3
    exact getGrid4_wGrid4 Wd (by omega) (by omega) (by omega) (by omega)
  rw [hsum]
  refine Finset.sum_bij (fun w _ =>
    ((w.val ⟨0, by omega⟩).val, (w.val ⟨1, by omega⟩).val, (w.val ⟨2, by omega⟩).val,
      (w.val ⟨3, by omega⟩).val)) ?_ ?_ ?_ ?_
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
      rcases i with ⟨iv, hiv⟩; have hiv4 : iv < 4 := (by omega); interval_cases iv <;> (dsimp only [w]; omega)⟩, rfl⟩
  · intro w _
    exact hW w

private theorem wsum_boundedCW_eq_pfGrid3L (W : ValidCW shapeL → ℕ)
    (hW : ∀ w, W w = OccLocalWCutL.wtL.getD (enumCWL.idxOf (digOfL w)) 0)
    {r0 r1 r2 : Nat} (hr0 : r0 ≤ 10) (hr1 : r1 ≤ 15) (hr2 : r2 ≤ 20) :
    ∑ a ∈ boundedCW shapeL (fun i : Fin 3 => match i.val with | 0 => r0 | 1 => r1 | _ => r2), W a =
    getGrid3 pfGridLLit r0 r1 r2 := by
  rw [← pfGridL_ok, getGrid3_pref3N (reg3_wGrid3 9 14 19 20 (getGrid3 wGridLWLit)) hr0 hr1 hr2]
  have hsum : ∑ i0 ∈ Finset.range r0, ∑ i1 ∈ Finset.range r1, ∑ i2 ∈ Finset.range r2,
      getGrid3 (wGrid3 9 14 19 20 (getGrid3 wGridLWLit)) i0 i1 i2 =
      ∑ t ∈ (Finset.range r0 ×ˢ Finset.range r1 ×ˢ Finset.range r2).filter
        (fun t => t.1 + t.2.1 + t.2.2 = 20), getGrid3 wGridLWLit t.1 t.2.1 t.2.2 := by
    rw [Finset.sum_filter]; simp_rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i0 h0 => Finset.sum_congr rfl fun i1 h1 => Finset.sum_congr rfl fun i2 h2 => ?_
    simp only [Finset.mem_range] at h0 h1 h2
    exact getGrid3_wGrid3 (getGrid3 wGridLWLit) (by omega) (by omega) (by omega)
  rw [hsum]
  refine Finset.sum_bij (fun w _ => ((w.val f30).val, (w.val f31).val, (w.val f32).val)) ?_ ?_ ?_ ?_
  · intro w hw
    have hbd := (Finset.mem_filter.mp hw).2
    have hE : (w.val f30).val + (w.val f31).val + (w.val f32).val = 20 := by
      have h : ∑ j : Fin 3, (w.val j).val = 20 := w.property.2
      rw [Fin.sum_univ_three] at h; exact h
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by simpa using hbd f30),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by simpa using hbd f31), Finset.mem_range.mpr (by simpa using hbd f32)⟩⟩, hE⟩
  · intro w1 _ w2 _ heq
    simp only [Prod.mk.injEq] at heq
    apply Subtype.ext; funext i; rcases i with ⟨iv, hiv⟩; change iv < 3 at hiv
    interval_cases iv <;> apply Fin.ext
    · exact heq.1
    · exact heq.2.1
    · exact heq.2.2
  · intro ⟨a0, a1, a2⟩ ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
    obtain ⟨⟨h0, h1, h2⟩, hE⟩ := ht
    let w : ValidCW shapeL :=
      ⟨![⟨a0, by show a0 < 21; omega⟩, ⟨a1, by show a1 < 21; omega⟩, ⟨a2, by show a2 < 21; omega⟩],
       ⟨fun i => by rcases i with ⟨iv, hiv⟩; change iv < 3 at hiv; interval_cases iv <;> (simp [shapeL, capL]; omega),
        by show ∑ i : Fin 3, _ = 20; rw [Fin.sum_univ_three]; exact hE⟩⟩
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
      fin_cases i
      · exact h0
      · exact h1
      · exact h2⟩, rfl⟩
  · intro w _
    exact (hW w).trans (wtL_eq_grid w)

/-- `W`-weighted count of target pairs with componentwise max `e` (two independent targets; the
    uniform `maxCount4` at `W ≡ 1`). -/
private noncomputable def wMaxCount4 {sh : BgsShape} (hm : sh.m = 4) (W : ValidCW sh → ℕ)
    (e0 e1 e2 e3 : ℕ) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p : ValidCW sh × ValidCW sh =>
    max (p.1.val ⟨0, by omega⟩).val (p.2.val ⟨0, by omega⟩).val = e0 ∧
    max (p.1.val ⟨1, by omega⟩).val (p.2.val ⟨1, by omega⟩).val = e1 ∧
    max (p.1.val ⟨2, by omega⟩).val (p.2.val ⟨2, by omega⟩).val = e2 ∧
    max (p.1.val ⟨3, by omega⟩).val (p.2.val ⟨3, by omega⟩).val = e3), W p.1 * W p.2

private noncomputable def wMaxCount3L (W : ValidCW shapeL → ℕ) (e0 e1 e2 : Nat) : Nat :=
  ∑ p ∈ Finset.univ.filter (fun p : ValidCW shapeL × ValidCW shapeL =>
    max (p.1.val f30).val (p.2.val f30).val = e0 ∧
    max (p.1.val f31).val (p.2.val f31).val = e1 ∧
    max (p.1.val f32).val (p.2.val f32).val = e2), W p.1 * W p.2

/-- **Weighted `getGrid4_mtGrid_eq`**: the literal identity `pref4N mt = sqGrid4 pf` on the weighted
    prefix grid pins the weighted pair multiplicity grid (two independent targets). -/
private theorem getGrid4_mtGrid_eqW {sh : BgsShape} (hm : sh.m = 4)
    (c0 c1 c2 c3 : ℕ) (Wd : ℕ → ℕ → ℕ → ℕ → ℕ) (W : ValidCW sh → ℕ)
    (hW : ∀ w : ValidCW sh, W w = Wd (w.val ⟨0, by omega⟩).val (w.val ⟨1, by omega⟩).val
      (w.val ⟨2, by omega⟩).val (w.val ⟨3, by omega⟩).val)
    (pf mt : List (List (List (List ℕ))))
    (hc0 : sh.caps ⟨0, by omega⟩ = c0) (hc1 : sh.caps ⟨1, by omega⟩ = c1)
    (hc2 : sh.caps ⟨2, by omega⟩ = c2) (hc3 : sh.caps ⟨3, by omega⟩ = c3)
    (hpf_eq : pref4N (c1 + 1) (c2 + 1) (c3 + 1) (wGrid4 c0 c1 c2 c3 sh.E Wd) = pf)
    (hpf_reg : reg4 (c0 + 2) (c1 + 2) (c2 + 2) (c3 + 2) pf = true)
    (hmt_reg : reg4 (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) mt = true)
    (hmt_ok : pref4N (c1 + 1) (c2 + 1) (c3 + 1) mt = sqGrid4 pf)
    {e0 e1 e2 e3 : ℕ} (h0 : e0 ≤ c0) (h1 : e1 ≤ c1) (h2 : e2 ≤ c2) (h3 : e3 ≤ c3) :
    getGrid4 mt e0 e1 e2 e3 = wMaxCount4 hm W e0 e1 e2 e3 := by
  refine eq_of_sum4_eq (d0 := c0 + 1) (d1 := c1 + 1) (d2 := c2 + 1) (d3 := c3 + 1)
    (fun r0 hr0 r1 hr1 r2 hr2 r3 hr3 => ?_) e0 (by omega) e1 (by omega) e2 (by omega) e3 (by omega)
  rw [← getGrid4_pref4N hmt_reg hr0 hr1 hr2 hr3, hmt_ok,
      getGrid4_sqGrid4 hpf_reg (by omega) (by omega) (by omega) (by omega)]
  rw [← wsum_boundedCW_eq_pfGrid4W hm c0 c1 c2 c3 Wd W hW pf hc0 hc1 hc2 hc3 hpf_eq hr0 hr1 hr2 hr3]
  let B := boundedCW sh (fun i => match i.val with | 0 => r0 | 1 => r1 | 2 => r2 | _ => r3)
  change (∑ a ∈ B, W a) * (∑ a ∈ B, W a) = _
  have hsq : (∑ a ∈ B, W a) * (∑ a ∈ B, W a) = ∑ p ∈ B ×ˢ B, W p.1 * W p.2 := by
    rw [Finset.sum_product, Finset.sum_mul_sum]
  rw [hsq]
  let key (p : ValidCW sh × ValidCW sh) : ℕ × ℕ × ℕ × ℕ :=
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
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]; dsimp only [box]; simp_rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun i0 hi0 => Finset.sum_congr rfl fun i1 hi1 =>
    Finset.sum_congr rfl fun i2 hi2 => Finset.sum_congr rfl fun i3 hi3 => ?_
  simp only [Finset.mem_range] at hi0 hi1 hi2 hi3
  unfold wMaxCount4
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext ⟨w1, w2⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, key, Prod.mk.injEq, B, boundedCW]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, h⟩ <;> (
      rcases i with ⟨iv, hiv⟩; have : iv < 4 := by omega
      interval_cases iv <;> simp only [] <;> omega)

private theorem getGrid3_mtGridL_eqW (W : ValidCW shapeL → ℕ)
    (hW : ∀ w, W w = OccLocalWCutL.wtL.getD (enumCWL.idxOf (digOfL w)) 0)
    {e0 e1 e2 : Nat} (h0 : e0 ≤ 9) (h1 : e1 ≤ 14) (h2 : e2 ≤ 19) :
    getGrid3 mtGridLLit e0 e1 e2 = wMaxCount3L W e0 e1 e2 := by
  refine eq_of_sum3_eq (d0 := 10) (d1 := 15) (d2 := 20)
    (fun r0 hr0 r1 hr1 r2 hr2 => ?_) e0 (by omega) e1 (by omega) e2 (by omega)
  rw [← getGrid3_pref3N reg3_mtGridL hr0 hr1 hr2, mtGridL_ok,
      getGrid3_sqGrid3 reg3_pfGridL (by omega) (by omega) (by omega)]
  rw [← wsum_boundedCW_eq_pfGrid3L W hW hr0 hr1 hr2]
  let B := boundedCW shapeL (fun i : Fin 3 => match i.val with | 0 => r0 | 1 => r1 | _ => r2)
  change (∑ a ∈ B, W a) * (∑ a ∈ B, W a) = _
  have hsq : (∑ a ∈ B, W a) * (∑ a ∈ B, W a) = ∑ p ∈ B ×ˢ B, W p.1 * W p.2 := by
    rw [Finset.sum_product, Finset.sum_mul_sum]
  rw [hsq]
  let key (p : ValidCW shapeL × ValidCW shapeL) : Nat × Nat × Nat :=
    (max (p.1.val f30).val (p.2.val f30).val,
     max (p.1.val f31).val (p.2.val f31).val,
     max (p.1.val f32).val (p.2.val f32).val)
  let box := Finset.range r0 ×ˢ Finset.range r1 ×ˢ Finset.range r2
  have hmaps : ∀ p ∈ B ×ˢ B, key p ∈ box := by
    intro ⟨w1, w2⟩ hp
    rcases Finset.mem_product.mp hp with ⟨h1p, h2p⟩
    have b1 := (Finset.mem_filter.mp h1p).2
    have b2 := (Finset.mem_filter.mp h2p).2
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (max_lt (by simpa using b1 f30) (by simpa using b2 f30)),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (max_lt (by simpa using b1 f31) (by simpa using b2 f31)),
      Finset.mem_range.mpr (max_lt (by simpa using b1 f32) (by simpa using b2 f32))⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]; dsimp only [box]; simp_rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun i0 hi0 => Finset.sum_congr rfl fun i1 hi1 => Finset.sum_congr rfl fun i2 hi2 => ?_
  simp only [Finset.mem_range] at hi0 hi1 hi2
  unfold wMaxCount3L
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext ⟨w1, w2⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, key, Prod.mk.injEq, B, boundedCW]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h
    rcases h with ⟨h0, h1, h2⟩
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, ⟨h0, h1, h2⟩⟩
    · fin_cases i
      · exact lt_of_le_of_lt (le_max_left (w1.val f30).val (w2.val f30).val) (show max (w1.val f30).val (w2.val f30).val < r0 by rw [h0]; exact hi0)
      · exact lt_of_le_of_lt (le_max_left (w1.val f31).val (w2.val f31).val) (show max (w1.val f31).val (w2.val f31).val < r1 by rw [h1]; exact hi1)
      · exact lt_of_le_of_lt (le_max_left (w1.val f32).val (w2.val f32).val) (show max (w1.val f32).val (w2.val f32).val < r2 by rw [h2]; exact hi2)
    · fin_cases i
      · exact lt_of_le_of_lt (le_max_right (w1.val f30).val (w2.val f30).val) (show max (w1.val f30).val (w2.val f30).val < r0 by rw [h0]; exact hi0)
      · exact lt_of_le_of_lt (le_max_right (w1.val f31).val (w2.val f31).val) (show max (w1.val f31).val (w2.val f31).val < r1 by rw [h1]; exact hi1)
      · exact lt_of_le_of_lt (le_max_right (w1.val f32).val (w2.val f32).val) (show max (w1.val f32).val (w2.val f32).val < r2 by rw [h2]; exact hi2)

/-! #### 4b. 1-Target `2^256` Bounds (weighted `guardlessLocal1Bound256W0` / `WM` & uniform terminal `lgtLocal1Bound256`)

Weighted codeword law (round 0 and middle rounds): the numerator is the occupancy local table
`OccLocalCert.locNumR` over a rank map `word`, pulled back by `OccLocalCert.locNumR_expand` to the
weighted inclusion-exclusion numerator `wLocNum`; A's path in `OccLocalCert` (`sVo_identity` from the
packed Horner equalities `row0_chk` / `rowM_chk` at radix `placeBaseGL = 2^104 > Wt^7 15^6`, then
`wLocNum_eq_locNumOf`) turns it into `locGLNum`, and the `2^256` certificates `loc1GL256_cert_0` /
`loc1GL256_cert_M` (denominator `Wt^(v+o+1) 15^(o+u)`, `Wt = 512 / 2000`) close each cell. -/

private theorem punit_pos : 0 < PUNIT := by unfold PUNIT PBITS; positivity

/-- `OccLocalCert.guardlessLocalBoundR` with the precision unit `PU` a parameter (`PUNIT = 2^256` here). -/
private theorem guardlessLocalBoundR_at {sh : BgsShape} (hm : sh.m = 4) (l : Fin 16) {R : Type*}
    [Fintype R] [Nonempty R] (word : R → ValidCW sh) (H O U : Type*) [Fintype H] [Fintype O]
    [Fintype U] (PU T : ℕ) (hPU : 0 < PU)
    (hcert : wLocNum hm l (mult word) (Fintype.card H) (Fintype.card O) U * (PU : ℤ) ≤
      (T : ℤ) * ((Fintype.card R ^ (Fintype.card H + Fintype.card O + 1) *
        15 ^ (Fintype.card O + Fintype.card U) : ℕ) : ℤ)) :
    (locNumR hm l word H O U : ℚ) /
        ((Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 1) *
          (15 : ℚ) ^ (Fintype.card O + Fintype.card U)) ≤
      (T : ℚ) / (PU : ℚ) := by
  have hR : (0 : ℚ) < (Fintype.card R : ℚ) := by exact_mod_cast Fintype.card_pos
  have hden : (0 : ℚ) < (Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 1) *
      (15 : ℚ) ^ (Fintype.card O + Fintype.card U) := by positivity
  have hU : (0 : ℚ) < (PU : ℚ) := by exact_mod_cast hPU
  rw [div_le_div_iff₀ hden hU]
  have hq : ((wLocNum hm l (mult word) (Fintype.card H) (Fintype.card O) U : ℤ) : ℚ) * (PU : ℚ) ≤
      (T : ℚ) * (((Fintype.card R ^ (Fintype.card H + Fintype.card O + 1) *
        15 ^ (Fintype.card O + Fintype.card U) : ℕ) : ℤ) : ℚ) := by
    exact_mod_cast hcert
  rw [← locNumR_expand hm l word H O U] at hq
  push_cast at hq
  exact hq

/-- **Weighted 1-target guardless local bound at `2^256`, row-generic** (`OccLocalCert.guardlessLocalBoundW_gen`
    at the precision unit `PUNIT`). All hypotheses are row data checked by `decide +kernel` (caps,
    enumeration, weight list, radix, the packed `sVo` equality `hchk`, the cell bounds `hsvB`) and the
    cross-multiplied `2^256` table check `hcert` (denominator `Wt^(v+o+1) 15^(o+u)`, `Wt = V.sum`);
    `hW` / `hword` link the weights to the rank map. -/
private theorem guardlessLocal1Bound256W_gen {sh : BgsShape} (hm : sh.m = 4) (l : Fin 16)
    (c0 c1 c2 c3 : ℕ)
    (hc0 : sh.caps ⟨0, by omega⟩ = c0) (hc1 : sh.caps ⟨1, by omega⟩ = c1)
    (hc2 : sh.caps ⟨2, by omega⟩ = c2) (hc3 : sh.caps ⟨3, by omega⟩ = c3)
    (L : List (List ℕ)) (hL : L.Nodup) (V : List ℕ) (hlen : L.length = V.length)
    (henum : ∀ f : List ℕ → ℕ, ∑ w : ValidCW sh, f (digOf hm w) = (L.map f).sum)
    (W : ValidCW sh → ℕ) (hW : ∀ w, W w = V.getD (L.idxOf (digOf hm w)) 0)
    (hsmall : V.sum * ((c0 + 1) * (c1 + 1) * ((c2 + 1) * (c3 + 1))) < Coeff.base)
    (B : ℕ) (hB : V.sum ^ 7 * 15 ^ 6 < B) (sv : ℕ → ℕ → ℕ → ℕ)
    (hchk : ((L.zip V).map (fun p => p.2 *
        allMasksB B (fun m j => cutK c0 c1 c2 c3 (PGL c0 c1 c2 c3 (L.zip V)) m j p.1))).sum =
      (List.range 16).foldr (fun m acc => placeB B schedGL (fun c => sv m c.1 c.2) + B ^ 28 * acc) 0)
    (hsvB : ∀ x ∈ schedAll, sv x.1 x.2.1 x.2.2 < B)
    (T : ℕ → ℕ → ℕ → ℕ) (hT : ∀ v o u, ¬ (v + o ≤ 6 ∧ u ≤ Q_PAIR) → T v o u = PUNIT)
    (hcert : ∀ v o u, v + o ≤ 6 → u ≤ Q_PAIR →
      locNumOf sv v o u * (PUNIT : ℤ) ≤ (T v o u : ℤ) * ((V.sum ^ (v + o + 1) * 15 ^ (o + u) : ℕ) : ℤ))
    {R : Type*} [Fintype R] [Nonempty R] (word : R → ValidCW sh) (hword : ∀ a, mult word a = W a)
    (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    (locNumR hm l word H O U : ℚ) /
        ((Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 1) *
          (15 : ℚ) ^ (Fintype.card O + Fintype.card U)) ≤
      (T (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (PUNIT : ℚ) := by
  have hmult : mult word = W := funext hword
  have hR : Fintype.card R = V.sum := by
    rw [card_eq_sum_mult word, hmult, wsum_total hm L hL V hlen henum W hW]
  by_cases hrange : Fintype.card H + Fintype.card O ≤ 6 ∧ Fintype.card U ≤ Q_PAIR
  · obtain ⟨hvo, hu⟩ := hrange
    have huZC : Fintype.card U ≤ ZC := by unfold Q_PAIR at hu; unfold ZC; omega
    refine guardlessLocalBoundR_at hm l word H O U PUNIT _ punit_pos ?_
    rw [hmult, hR, wLocNum_eq_locNumOf hm l W sv _ _ ?_ U huZC]
    · exact hcert _ _ _ hvo hu
    · intro mask hmask
      exact sVo_identity hm l c0 c1 c2 c3 hc0 hc1 hc2 hc3 L hL V hlen henum W hW hsmall B hB sv hchk hsvB
        mask hmask _ _ hvo
  · rw [hT _ _ _ hrange]
    have hR0 : (0 : ℚ) < (Fintype.card R : ℚ) := by exact_mod_cast Fintype.card_pos
    have hden : (0 : ℚ) < (Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 1) *
        (15 : ℚ) ^ (Fintype.card O + Fintype.card U) := by positivity
    rw [div_self pUnit_pos_q.ne', div_le_one hden]
    exact_mod_cast locNumR_le_total hm l word H O U

private theorem loc1GL256_T (is0 : Bool) :
    ∀ v o u, ¬ (v + o ≤ 6 ∧ u ≤ Q_PAIR) → loc1GL256 is0 v o u = PUNIT := by
  intro v o u h; unfold loc1GL256; rw [if_neg h]

/-- Round-0 cells of `loc1GL256_cert_0` in the form of the row-generic bound (`Wt0 = wt0.sum = 512`). -/
private theorem loc1GL256_row0 : ∀ v o u, v + o ≤ 6 → u ≤ Q_PAIR →
    locNumOf (sVoVal true) v o u * (PUNIT : ℤ) ≤
      (loc1GL256 true v o u : ℤ) * ((OccLocalWCut0.wt0.sum ^ (v + o + 1) * 15 ^ (o + u) : ℕ) : ℤ) := by
  intro v o u hvo hu
  have h1 := List.all_eq_true.mp loc1GL256_cert_0 v (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 o (List.mem_range.mpr (by omega))
  have h3 := of_decide_eq_true (List.all_eq_true.mp h2 u (List.mem_range.mpr (by omega)))
  rw [← locGLNum_eq_locNumOf, row0_sum]
  have hden : (locGLDen true v o u : ℤ) = ((512 ^ (v + o + 1) * 15 ^ (o + u) : ℕ) : ℤ) := by
    unfold locGLDen; simp
  rw [hden] at h3
  exact h3

/-- Middle-round cells of `loc1GL256_cert_M` (`WtM = wtM.sum = 2048`). -/
private theorem loc1GL256_rowM : ∀ v o u, v + o ≤ 6 → u ≤ Q_PAIR →
    locNumOf (sVoVal false) v o u * (PUNIT : ℤ) ≤
      (loc1GL256 false v o u : ℤ) * ((OccLocalWCutM.wtM.sum ^ (v + o + 1) * 15 ^ (o + u) : ℕ) : ℤ) := by
  intro v o u hvo hu
  have h1 := List.all_eq_true.mp loc1GL256_cert_M v (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 o (List.mem_range.mpr (by omega))
  have h3 := of_decide_eq_true (List.all_eq_true.mp h2 u (List.mem_range.mpr (by omega)))
  rw [← locGLNum_eq_locNumOf, rowM_sum]
  have hden : (locGLDen false v o u : ℤ) = ((2048 ^ (v + o + 1) * 15 ^ (o + u) : ℕ) : ℤ) := by
    unfold locGLDen; simp
  rw [hden] at h3
  exact h3

/-- **Round 0: weighted 1-target guardless local bound at `2^256`** (the `loc1_0` field of
    `PairDPBridge.PairLocalCertHypR`): for any rank map `word` whose fibers carry the round-0
    multiplicities `W` (listed by `OccLocalWCut0.wt0` in `enumCW0` order, `Wt0 = 512`), the Model E
    guardless local coverage fraction over the rank population is `≤ loc1GL256 true v o u / PUNIT`. -/
theorem guardlessLocal1Bound256W0 (W : ValidCW shape0 → ℕ)
    (hW : ∀ w, W w = OccLocalWCut0.wt0.getD (enumCW0.idxOf (digOf hm0 w)) 0)
    (l : Fin 16) {R : Type*} [Fintype R] [Nonempty R] (word : R → ValidCW shape0)
    (hword : ∀ a, mult word a = W a) (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    (locNumR hm0 l word H O U : ℚ) /
        ((Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 1) *
          (15 : ℚ) ^ (Fintype.card O + Fintype.card U)) ≤
      (loc1GL256 true (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (PUNIT : ℚ) :=
  guardlessLocal1Bound256W_gen hm0 l 6 8 9 9 rfl rfl rfl rfl enumCW0 enumCW0_nodup OccLocalWCut0.wt0
    row0_len row0_enum W hW row0_small placeBaseGL row0_radix (sVoVal true) row0_chk row0_svo_lt
    (loc1GL256 true) (loc1GL256_T true) loc1GL256_row0 word hword H O U

/-- **Middle rounds: weighted 1-target guardless local bound at `2^256`** (the `loc1_M` field of
    `PairDPBridge.PairLocalCertHypR`; multiplicities listed by `OccLocalWCutM.wtM`, `WtM = 2048`). -/
theorem guardlessLocal1Bound256WM (W : ValidCW shapeM → ℕ)
    (hW : ∀ w, W w = OccLocalWCutM.wtM.getD (enumCWM.idxOf (digOf hmM w)) 0)
    (l : Fin 16) {R : Type*} [Fintype R] [Nonempty R] (word : R → ValidCW shapeM)
    (hword : ∀ a, mult word a = W a) (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    (locNumR hmM l word H O U : ℚ) /
        ((Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 1) *
          (15 : ℚ) ^ (Fintype.card O + Fintype.card U)) ≤
      (loc1GL256 false (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (PUNIT : ℚ) :=
  guardlessLocal1Bound256W_gen hmM l 6 7 7 4 rfl rfl rfl rfl enumCWM enumCWM_nodup OccLocalWCutM.wtM
    rowM_len rowM_enum W hW rowM_small placeBaseGL rowM_radix (sVoVal false) rowM_chk rowM_svo_lt
    (loc1GL256 false) (loc1GL256_T false) loc1GL256_rowM word hword H O U

/-- 1-target weighted Round-11 Mode 3 `L = 2` guarded + `lgt` local coverage upper bound at `2^256` precision
    (rank form, `WtL = 512`). -/
theorem lgtLocal1Bound256W (W : ValidCW shapeL → ℕ)
    (hW : ∀ w, W w = OccLocalWCutL.wtL.getD (enumCWL.idxOf (digOfL w)) 0)
    (l : Fin 4) {R : Type*} [Fintype R] [Nonempty R] (word : R → ValidCW shapeL)
    (hword : ∀ a, mult word a = W a) (I : Type*) [Fintype I] :
    ((∑ r : R,
        (Finset.univ.filter (fun p : I → Fin 4 × R =>
          ∀ j : Fin 3, ∃ i : I,
            priorMeetsLGT l (fun k => ((word r).val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j)).card : ℚ) /
      ((4 * Fintype.card R : ℚ) ^ Fintype.card I * (Fintype.card R : ℚ))) ≤
      (tvL1_256 (Fintype.card I) : ℚ) / (PUNIT : ℚ) := by
  let m := Fintype.card I
  have hR_pos : (0 : ℚ) < (Fintype.card R : ℚ) := by exact_mod_cast Fintype.card_pos
  have hden_pos : (0 : ℚ) < (4 * Fintype.card R : ℚ) ^ m * (Fintype.card R : ℚ) := by positivity
  by_cases hm0 : m = 0
  · have hEmpty : IsEmpty I := Fintype.card_eq_zero_iff.mp hm0
    have hzero : ∀ r : R,
        (Finset.univ.filter (fun p : I → Fin 4 × R =>
          ∀ j : Fin 3, ∃ i : I,
            priorMeetsLGT l (fun k => ((word r).val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j)).card = 0 := by
      intro r; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp; obtain ⟨i, _⟩ := (Finset.mem_filter.mp hp).2 f30; exact hEmpty.elim i
    simp only [hzero, Finset.sum_const_zero, Nat.cast_zero, zero_div]
    exact div_nonneg (Nat.cast_nonneg _) pUnit_pos_q.le
  · by_cases hm6 : m ≤ 6
    · have hsc : l.val / 2 ≠ (l.val / 2) ^^^ 1 ∧ l.val ≠ l.val ^^^ 1 := by
        fin_cases l <;> decide
      let covSet (r : R) :=
        Finset.univ.filter (fun p : I → Fin 4 × R =>
          ∀ j : Fin 3, ∃ i : I,
            priorMeetsLGT l (fun k => ((word r).val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j)
      let hitOf (p : I → Fin 4 × R) : Finset I := Finset.univ.filter fun i => (p i).1 = l
      have hfib_r (r : R) :
          (covSet r).card = ∑ S : Finset I,
            (jointGames {i : I // i ∈ S} {i : I // i ∉ S}
              R ({x : Fin 4 // x ≠ l} × R)
              (fun a j => hitMeetsLGT (word r) (word a) j)
              (fun p j => otherMeetsLGT l (word r) (p.1, word p.2) j)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := hitOf) (t := Finset.univ)
          (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
        refine Finset.sum_congr rfl fun S _ => ?_
        let ofPair (q : ({i : I // i ∈ S} → R) ×
            ({i : I // i ∉ S} → {x : Fin 4 // x ≠ l} × R)) : I → Fin 4 × R :=
          fun i => if hi : i ∈ S then (l, q.1 ⟨i, hi⟩) else ((q.2 ⟨i, hi⟩).1.val, (q.2 ⟨i, hi⟩).2)
        refine Finset.card_bij (fun q _ => ofPair q) ?_ ?_ ?_ |>.symm
        · intro q hq
          have hcov : ∀ j : Fin 3,
              (∃ h, hitMeetsLGT (word r) (word (q.1 h)) j) ∨
              (∃ o, otherMeetsLGT l (word r) ((q.2 o).1, word (q.2 o).2) j) := by
            simpa [jointGames] using hq
          have hhit : hitOf (ofPair q) = S := by
            ext i; simp only [hitOf, ofPair, Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs with hi
            · simp [hi]
            · simp [hi, (q.2 ⟨i, hi⟩).1.property]
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩, hhit⟩
          rcases hcov j with ⟨i, hi⟩ | ⟨i, hi⟩
          · refine ⟨i.val, ?_⟩
            simp only [ofPair, dif_pos i.property, priorMeetsLGT]
            fin_cases j
            · simp only [↓reduceIte]; exact Or.inr ⟨trivial, hi⟩
            · simp only [↓reduceIte]; exact Or.inr ⟨trivial, hi⟩
            · exact Or.inl ⟨trivial, hi⟩
          · refine ⟨i.val, ?_⟩; simp only [ofPair, dif_neg i.property]; exact hi
        · intro q₁ _ q₂ _ heq
          refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
          · have h := congrFun heq i.val; simp only [ofPair, dif_pos i.property, Prod.mk.injEq] at h; exact h.2
          · have h := congrFun heq i.val; simp only [ofPair, dif_neg i.property, Prod.mk.injEq] at h
            exact Prod.ext (Subtype.ext h.1) h.2
        · intro p hp
          have hcov := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have hhit : hitOf p = S := (Finset.mem_filter.mp hp).2
          let toPair : ({i : I // i ∈ S} → R) × ({i : I // i ∉ S} → {x : Fin 4 // x ≠ l} × R) :=
            (fun i => (p i.val).2,
             fun i => (⟨(p i.val).1, fun heq => by
               have hmem : i.val ∈ hitOf p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
               rw [hhit] at hmem; exact i.property hmem⟩, (p i.val).2))
          refine ⟨toPair, by
            simp only [jointGames, Finset.mem_filter, Finset.mem_univ, true_and]
            intro j; obtain ⟨i, hi⟩ := hcov j
            by_cases his : i ∈ S
            · have hpi : (p i).1 = l := (Finset.mem_filter.mp (show i ∈ hitOf p from hhit.symm ▸ his)).2
              left; refine ⟨⟨i, his⟩, ?_⟩
              simp only [toPair, hitMeetsLGT]; rw [hpi] at hi; unfold priorMeetsLGT at hi
              fin_cases j
              · simp only [↓reduceIte] at hi; rcases hi with hbad | ⟨_, hle⟩; exact absurd hbad hsc.1; exact hle
              · simp only [↓reduceIte] at hi; rcases hi with hbad | ⟨_, hle⟩; exact absurd hbad hsc.2; exact hle
              · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one] at hi
                rcases hi with ⟨_, hle⟩ | ⟨_, hbad, _⟩; exact hle; exact absurd hbad hsc.2
            · right; exact ⟨⟨i, his⟩, hi⟩, ?_⟩
          funext i; by_cases his : i ∈ S
          · have hpi : (p i).1 = l := (Finset.mem_filter.mp (show i ∈ hitOf p from hhit.symm ▸ his)).2
            simp [ofPair, toPair, dif_pos his, ← hpi]
          · simp [ofPair, toPair, dif_neg his]
      have hsum_split : (∑ r : R, (covSet r).card : ℚ) / ((4 * Fintype.card R : ℚ) ^ m * (Fintype.card R : ℚ)) =
          ∑ v ∈ Finset.range (m + 1),
            ((m.choose v * 3 ^ (m - v) * (OccLocalTablesL.localFractionLGT m v).1 : Nat) : ℚ) /
            ((4 ^ m * (OccLocalTablesL.localFractionLGT m v).2 : Nat) : ℚ) := by
        simp_rw [hfib_r]; rw [← Nat.cast_sum, Finset.sum_comm]
        have hpartI : (Finset.univ : Finset (Finset I)) =
            (Finset.range (m + 1)).biUnion (fun v => (Finset.univ : Finset I).powersetCard v) := by
          ext S; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, true_and, true_iff]
          exact ⟨S.card, Nat.lt_succ_of_le (by simpa [m] using Finset.card_le_univ S), rfl⟩
        rw [hpartI, Finset.sum_biUnion, Nat.cast_sum, Finset.sum_div]
        · refine Finset.sum_congr rfl fun v hv => ?_
          have hvm : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
          have hconst : ∀ S ∈ (Finset.univ : Finset I).powersetCard v,
              ((lgtNumR l word {i : I // i ∈ S} {i : I // i ∉ S} : ℚ) /
                ((4 * Fintype.card R : ℚ) ^ m * (Fintype.card R : ℚ))) =
              ((3 ^ (m - v) * (OccLocalTablesL.localFractionLGT m v).1 : Nat) : ℚ) /
              ((4 ^ m * (OccLocalTablesL.localFractionLGT m v).2 : Nat) : ℚ) := by
            intro S hS
            have hSc : S.card = v := (Finset.mem_powersetCard.mp hS).2
            have hcH : Fintype.card {i : I // i ∈ S} = v := by rw [Fintype.card_coe, hSc]
            have hcO : Fintype.card {i : I // i ∉ S} = m - v := by rw [Fintype.card_subtype_compl, Fintype.card_coe, hSc]
            have hHO : Fintype.card {i : I // i ∈ S} + Fintype.card {i : I // i ∉ S} = m := by rw [hcH, hcO]; omega
            have hloc := lgtLocalEqW W hW l word hword {i : I // i ∈ S} {i : I // i ∉ S}
              (by rw [hHO]; omega) (by rw [hHO]; exact hm6)
            dsimp only at hloc; rw [hHO, hcH, hcO] at hloc
            have hnum_eq : (lgtNumR l word {i : I // i ∈ S} {i : I // i ∉ S} : ℚ) =
                ((OccLocalTablesL.localFractionLGT m v).1 : ℚ) / ((OccLocalTablesL.localFractionLGT m v).2 : ℚ) *
                ((Fintype.card R : ℚ) ^ (m + 1) * (3 : ℚ) ^ (m - v)) :=
              (div_eq_iff (by positivity)).mp hloc
            rw [hnum_eq, show ((4 * Fintype.card R : ℚ) ^ m * (Fintype.card R : ℚ)) =
                (4 : ℚ) ^ m * (Fintype.card R : ℚ) ^ (m + 1) by rw [mul_pow, pow_succ]; ring]
            have hbpos : (Fintype.card R : ℚ) ^ (m + 1) ≠ 0 := by positivity
            have h4pos : (4 : ℚ) ^ m ≠ 0 := by positivity
            have hdpos : ((OccLocalTablesL.localFractionLGT m v).2 : ℚ) ≠ 0 := by
              have h1 := List.all_eq_true.mp localFractionLGT_den_pos_range' (m - 1) (List.mem_range.mpr (by omega))
              have h2 := of_decide_eq_true (List.all_eq_true.mp h1 v (List.mem_range.mpr (by omega)))
              rw [show m - 1 + 1 = m by omega] at h2; exact_mod_cast h2.ne'
            push_cast; field_simp [hbpos, h4pos, hdpos]
          rw [Nat.cast_sum, Finset.sum_div]
          have hsum_c : (∑ S ∈ (Finset.univ : Finset I).powersetCard v,
              ((∑ r : R, (jointGames {i : I // i ∈ S} {i : I // i ∉ S}
                  R ({x : Fin 4 // x ≠ l} × R)
                  (fun a j => hitMeetsLGT (word r) (word a) j)
                  (fun p j => otherMeetsLGT l (word r) (p.1, word p.2) j)).card : Nat) : ℚ) /
                ((4 * Fintype.card R : ℚ) ^ m * (Fintype.card R : ℚ))) =
              ∑ _S ∈ (Finset.univ : Finset I).powersetCard v,
                ((3 ^ (m - v) * (OccLocalTablesL.localFractionLGT m v).1 : Nat) : ℚ) /
                ((4 ^ m * (OccLocalTablesL.localFractionLGT m v).2 : Nat) : ℚ) :=
            Finset.sum_congr rfl fun S hS => hconst S hS
          rw [hsum_c, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
          change (m.choose v : ℚ) * _ = _; push_cast; ring
        · intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]; intro S hSi hSj
          exact hij ((Finset.mem_powersetCard.mp hSi).2.symm.trans (Finset.mem_powersetCard.mp hSj).2)
      change (∑ r : R, (covSet r).card : ℚ) / _ ≤ _
      rw [hsum_split]
      let pairs := (List.range (m + 1)).map fun v =>
        let f := OccLocalTablesL.localFractionLGT m v
        (m.choose v * 3 ^ (m - v) * f.1, 4 ^ m * f.2)
      have hpos_p : ∀ p ∈ pairs, 0 < p.2 := by
        intro p hp; rcases List.mem_map.mp hp with ⟨v, hv, rfl⟩
        have hvl : v < m + 1 := List.mem_range.mp hv
        have h1 := List.all_eq_true.mp localFractionLGT_den_pos_range' (m - 1) (List.mem_range.mpr (by omega))
        have h2 := of_decide_eq_true (List.all_eq_true.mp h1 v (List.mem_range.mpr (by omega)))
        rw [show m - 1 + 1 = m by omega] at h2; exact Nat.mul_pos (by positivity) h2
      have hlist_eq : (∑ v ∈ Finset.range (m + 1),
          ((m.choose v * 3 ^ (m - v) * (OccLocalTablesL.localFractionLGT m v).1 : Nat) : ℚ) /
          ((4 ^ m * (OccLocalTablesL.localFractionLGT m v).2 : Nat) : ℚ)) =
          (pairs.map fun p => (p.1 : ℚ) / (p.2 : ℚ)).sum := by
        have hgen (k : Nat) (g : Nat → ℚ) : ∑ v ∈ Finset.range k, g v = ((List.range k).map g).sum := by
          induction k with
          | zero => rfl
          | succ k ih => rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, ih]
        rw [hgen, List.map_map]; rfl
      rw [hlist_eq]
      obtain ⟨hden_p, hsum_p⟩ := list_rat_sum_check pairs hpos_p
      rw [hsum_p]
      have hchk : tvL1_256Check m = true := by
        have h1 := List.all_eq_true.mp tvL1_256_cert_all (m - 1) (List.mem_range.mpr (by omega))
        rwa [show m - 1 + 1 = m by omega] at h1
      have hineq := of_decide_eq_true hchk
      have hdpq : (0 : ℚ) < ((pairs.foldl (fun acc p => acc * p.2) 1 : Nat) : ℚ) := by exact_mod_cast hden_p
      rw [div_le_div_iff₀ hdpq pUnit_pos_q]; exact_mod_cast hineq
    · have htv : tvL1_256 m = PUNIT := by unfold tvL1_256; rw [if_neg (by omega)]
      rw [htv, div_self pUnit_pos_q.ne', div_le_one hden_pos]
      have hle : (∑ r : R,
          (Finset.univ.filter (fun p : I → Fin 4 × R =>
            ∀ j : Fin 3, ∃ i : I,
              priorMeetsLGT l (fun k => ((word r).val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j)).card) ≤
          (4 * Fintype.card R) ^ m * Fintype.card R := by
        calc _ ≤ ∑ _r : R, Fintype.card (I → Fin 4 × R) :=
              Finset.sum_le_sum fun r _ => (Finset.card_le_univ _).trans_eq Finset.card_univ
          _ = (4 * Fintype.card R) ^ m * Fintype.card R := by
              simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun,
                Fintype.card_prod, Fintype.card_fin]; ring
      exact_mod_cast hle

/-! #### 4c. 2-Target Guardless Bound (`guardlessLocal2Bound256`) -/

private def hitMeetsGLVec {sh : BgsShape} (hm : sh.m = 4) (e : Fin 4 → Nat) (a : ValidCW sh) (d : Fin 4) : Prop :=
  e d ≤ (a.val ⟨d.val, by omega⟩).val

private def otherMeetsGLVec {sh : BgsShape} (hm : sh.m = 4) (l : Fin 16) (e : Fin 4 → Nat)
    (p : {x : Fin 16 // x ≠ l} × ValidCW sh) (d : Fin 4) : Prop :=
  priorMeetsGL l e p.1.val (fun i => (p.2.val ⟨i.val, by omega⟩).val) d

private theorem priorMeetsGL_anti (l x : Fin 16) (e1 e2 wi : Fin 4 → Nat) (d : Fin 4)
    (hle : e1 d ≤ e2 d) (h : priorMeetsGL l e2 x wi d) : priorMeetsGL l e1 x wi d := by
  rcases h with hsib | ⟨hsame, hw⟩
  · exact Or.inl hsib
  · exact Or.inr ⟨hsame, hle.trans hw⟩

private theorem mem_allMiss {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] {P : α → ι → Prop} {S : Finset ι} {a : α} :
    a ∈ allMiss P S ↔ ∀ j ∈ S, ¬ P a j := by
  unfold allMiss; simp

/-! Weighted codeword law (round 0 and middle rounds): the 2-target numerator `loc2NumR` over target
rank PAIRS is pulled back (`loc2NumR_expand`) to the product-weighted inclusion-exclusion numerator
`wLoc2Num`; its hit / other-leaf miss sums are `glVecA` / `glVecD` of the weighted prefix grid and the
pair multiplicity is the weighted `mtGrid` (`wLoc2Num_eq_grid`), so the row-hoisted vector checks
`sVo2_0_vec_ok` / `sVo2_M_vec_ok` and the certificates `loc2GL256_cert_0` / `loc2GL256_cert_M`
(denominator `Wt^(v+o+2) 15^(o+u)`) close each cell. -/

/-- Componentwise max of two target words (the 2-target max reduction). -/
private def eMax {sh : BgsShape} (hm : sh.m = 4) (w1 w2 : ValidCW sh) : Fin 4 → ℕ :=
  fun k => max (w1.val ⟨k.val, by omega⟩).val (w2.val ⟨k.val, by omega⟩).val

/-- Rank-form numerator of the 2-target same-leaf guardless local table: target rank PAIR, `H` prior
    ranks, `O` other-leaf (leaf, rank) pairs, `U` cross leaves; codewords read through `word`. Body
    verbatim from the WPAIR gate (`PairDPBridge.loc2NumR` has the same body). -/
noncomputable def loc2NumR {sh : BgsShape} (hm : sh.m = 4) (l : Fin 16) {R : Type*} [Fintype R]
    (word : R → ValidCW sh) (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] : ℕ :=
  ∑ rp : R × R,
    (Finset.univ.filter (fun q : ((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) ×
        (U → {x : Fin 16 // x ≠ l}) =>
      (∀ d : Fin 4, (∃ h, hitMeetsGL hm (word rp.1) (word (q.1.1 h)) d) ∨
        (∃ o', otherMeetsGL hm l (word rp.1) ((q.1.2 o').1, word (q.1.2 o').2) d) ∨
        crossCoversBlock l q.2 d) ∧
      (∀ d : Fin 4, (∃ h, hitMeetsGL hm (word rp.2) (word (q.1.1 h)) d) ∨
        (∃ o', otherMeetsGL hm l (word rp.2) ((q.1.2 o').1, word (q.1.2 o').2) d) ∨
        crossCoversBlock l q.2 d))).card

/-- **Max reduction** (generic in the prior families): two targets in one leaf are both covered iff
    the componentwise max `eMax` is covered. Pointwise logic, law-independent. -/
private theorem cover2_iff_eMax {sh : BgsShape} (hm : sh.m = 4) (l : Fin 16) {H O : Type*}
    (w1 w2 : ValidCW sh) (a : H → ValidCW sh) (p : O → {x : Fin 16 // x ≠ l} × ValidCW sh)
    (C : Fin 4 → Prop) :
    ((∀ d : Fin 4, (∃ h, hitMeetsGL hm w1 (a h) d) ∨ (∃ o', otherMeetsGL hm l w1 (p o') d) ∨ C d) ∧
     (∀ d : Fin 4, (∃ h, hitMeetsGL hm w2 (a h) d) ∨ (∃ o', otherMeetsGL hm l w2 (p o') d) ∨ C d)) ↔
    ∀ d : Fin 4, (∃ h, hitMeetsGLVec hm (eMax hm w1 w2) (a h) d) ∨
      (∃ o', otherMeetsGLVec hm l (eMax hm w1 w2) (p o') d) ∨ C d := by
  rw [← forall_and]
  refine forall_congr' fun d => ?_
  rcases le_total (w1.val ⟨d.val, by omega⟩).val (w2.val ⟨d.val, by omega⟩).val with h12 | h21
  · have he : eMax hm w1 w2 d = (w2.val ⟨d.val, by omega⟩).val := max_eq_right h12
    constructor
    · rintro ⟨_, h2⟩
      rcases h2 with ⟨h, hh⟩ | ⟨o', ho⟩ | hc
      · left; exact ⟨h, by unfold hitMeetsGLVec; rw [he]; exact hh⟩
      · right; left
        exact ⟨o', by unfold otherMeetsGLVec; exact priorMeetsGL_anti l _ _ _ _ d (le_of_eq he) ho⟩
      · right; right; exact hc
    · intro h
      have h2 : (∃ h, hitMeetsGL hm w2 (a h) d) ∨ (∃ o', otherMeetsGL hm l w2 (p o') d) ∨ C d := by
        rcases h with ⟨h, hh⟩ | ⟨o', ho⟩ | hc
        · left; exact ⟨h, by unfold hitMeetsGLVec at hh; rw [he] at hh; exact hh⟩
        · right; left
          exact ⟨o', by unfold otherMeetsGL; exact priorMeetsGL_anti l _ _ _ _ d (le_of_eq he.symm) ho⟩
        · right; right; exact hc
      refine ⟨?_, h2⟩
      rcases h2 with ⟨h, hh⟩ | ⟨o', ho⟩ | hc
      · left; exact ⟨h, h12.trans hh⟩
      · right; left; exact ⟨o', priorMeetsGL_anti l _ _ _ _ d h12 ho⟩
      · right; right; exact hc
  · have he : eMax hm w1 w2 d = (w1.val ⟨d.val, by omega⟩).val := max_eq_left h21
    constructor
    · rintro ⟨h1, _⟩
      rcases h1 with ⟨h, hh⟩ | ⟨o', ho⟩ | hc
      · left; exact ⟨h, by unfold hitMeetsGLVec; rw [he]; exact hh⟩
      · right; left
        exact ⟨o', by unfold otherMeetsGLVec; exact priorMeetsGL_anti l _ _ _ _ d (le_of_eq he) ho⟩
      · right; right; exact hc
    · intro h
      have h1 : (∃ h, hitMeetsGL hm w1 (a h) d) ∨ (∃ o', otherMeetsGL hm l w1 (p o') d) ∨ C d := by
        rcases h with ⟨h, hh⟩ | ⟨o', ho⟩ | hc
        · left; exact ⟨h, by unfold hitMeetsGLVec at hh; rw [he] at hh; exact hh⟩
        · right; left
          exact ⟨o', by unfold otherMeetsGL; exact priorMeetsGL_anti l _ _ _ _ d (le_of_eq he.symm) ho⟩
        · right; right; exact hc
      refine ⟨h1, ?_⟩
      rcases h1 with ⟨h, hh⟩ | ⟨o', ho⟩ | hc
      · left; exact ⟨h, h21.trans hh⟩
      · right; left; exact ⟨o', priorMeetsGL_anti l _ _ _ _ d h21 ho⟩
      · right; right; exact hc

/-- Weighted hit-miss sum at threshold vector `e` (the uniform `card_allMiss_hitMeetsGLVec` at `M ≡ 1`). -/
private noncomputable def wHitV {sh : BgsShape} (hm : sh.m = 4) (M : ValidCW sh → ℕ) (e : Fin 4 → ℕ)
    (S : Finset (Fin 4)) : ℕ :=
  ∑ a ∈ allMiss (hitMeetsGLVec hm e) S, M a

/-- Weighted other-leaf miss sum at threshold vector `e` (leaf uniform over 15, codeword weighted). -/
private noncomputable def wOtherV {sh : BgsShape} (hm : sh.m = 4) (l : Fin 16) (M : ValidCW sh → ℕ)
    (e : Fin 4 → ℕ) (S : Finset (Fin 4)) : ℕ :=
  ∑ p ∈ allMiss (otherMeetsGLVec hm l e) S, M p.2

/-- Weighted 2-target inclusion-exclusion numerator (weighted `loc2GLNum` before table packing). -/
private noncomputable def wLoc2Num {sh : BgsShape} (hm : sh.m = 4) (l : Fin 16) (M : ValidCW sh → ℕ)
    (v o : ℕ) (U : Type*) [Fintype U] : ℤ :=
  ∑ S ∈ (Finset.univ : Finset (Fin 4)).powerset, (-1 : ℤ) ^ S.card *
    ((∑ wp : ValidCW sh × ValidCW sh, (M wp.1 : ℤ) * (M wp.2 : ℤ) *
        (wHitV hm M (eMax hm wp.1 wp.2) S : ℤ) ^ v * (wOtherV hm l M (eMax hm wp.1 wp.2) S : ℤ) ^ o) *
      (crossCnt l U S : ℤ))

/-- Sum over rank pairs through `word` = product-multiplicity-weighted sum over word pairs. -/
private theorem sum_pair_comp_mult {sh : BgsShape} {R M : Type*} [Fintype R] [AddCommMonoid M]
    (word : R → ValidCW sh) (g : ValidCW sh → ValidCW sh → M) :
    ∑ rp : R × R, g (word rp.1) (word rp.2) =
      ∑ wp : ValidCW sh × ValidCW sh, (mult word wp.1 * mult word wp.2) • g wp.1 wp.2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [sum_comp_mult word (fun w1 => ∑ r2, g w1 (word r2))]
  refine Finset.sum_congr rfl fun w1 _ => ?_
  rw [sum_comp_mult word (fun w2 => g w1 w2), Finset.smul_sum]
  refine Finset.sum_congr rfl fun w2 _ => ?_
  rw [mul_smul]

/-- **Weighted 2-target inclusion-exclusion expansion** (pull-back along the rank map). -/
private theorem loc2NumR_expand {sh : BgsShape} (hm : sh.m = 4) (l : Fin 16) {R : Type*} [Fintype R]
    (word : R → ValidCW sh) (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    (loc2NumR hm l word H O U : ℤ) =
      wLoc2Num hm l (mult word) (Fintype.card H) (Fintype.card O) U := by
  have hset : ∀ rp : R × R,
      (Finset.univ.filter (fun q : ((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) ×
          (U → {x : Fin 16 // x ≠ l}) =>
        (∀ d : Fin 4, (∃ h, hitMeetsGL hm (word rp.1) (word (q.1.1 h)) d) ∨
          (∃ o', otherMeetsGL hm l (word rp.1) ((q.1.2 o').1, word (q.1.2 o').2) d) ∨
          crossCoversBlock l q.2 d) ∧
        (∀ d : Fin 4, (∃ h, hitMeetsGL hm (word rp.2) (word (q.1.1 h)) d) ∨
          (∃ o', otherMeetsGL hm l (word rp.2) ((q.1.2 o').1, word (q.1.2 o').2) d) ∨
          crossCoversBlock l q.2 d))) =
      jointGames3 H O U R ({x : Fin 16 // x ≠ l} × R) {x : Fin 16 // x ≠ l}
        (fun a d => hitMeetsGLVec hm (eMax hm (word rp.1) (word rp.2)) (word a) d)
        (fun p d => otherMeetsGLVec hm l (eMax hm (word rp.1) (word rp.2)) (p.1, word p.2) d)
        (crossCoversBlock l) := by
    intro rp
    ext q
    simp only [jointGames3, Finset.mem_filter, Finset.mem_univ, true_and]
    exact cover2_iff_eMax hm l (word rp.1) (word rp.2) (fun h => word (q.1.1 h))
      (fun o' => ((q.1.2 o').1, word (q.1.2 o').2)) (fun d => crossCoversBlock l q.2 d)
  have hh : ∀ (e : Fin 4 → ℕ) (S : Finset (Fin 4)),
      (allMiss (fun a d => hitMeetsGLVec hm e (word a) d) S).card = wHitV hm (mult word) e S := by
    intro e S
    unfold wHitV mult
    convert card_allMiss_comp word (hitMeetsGLVec hm e) S using 3
    all_goals (ext r'; simp)
  have ho : ∀ (e : Fin 4 → ℕ) (S : Finset (Fin 4)),
      (allMiss (fun (p : {x : Fin 16 // x ≠ l} × R) d => otherMeetsGLVec hm l e (p.1, word p.2) d)
        S).card = wOtherV hm l (mult word) e S := by
    intro e S
    unfold wOtherV
    rw [card_allMiss_comp (fun q : {x : Fin 16 // x ≠ l} × R => (q.1, word q.2))
      (otherMeetsGLVec hm l e) S]
    refine Finset.sum_congr rfl fun p _ => ?_
    convert card_fiber_prodMap word p using 3
  unfold loc2NumR wLoc2Num
  rw [Nat.cast_sum]
  simp_rw [hset, jointGames3_card, hh, ho]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  congr 2
  · rw [sum_pair_comp_mult word (fun w1 w2 =>
      ((wHitV hm (mult word) (eMax hm w1 w2) S : ℕ) : ℤ) ^ Fintype.card H *
        ((wOtherV hm l (mult word) (eMax hm w1 w2) S : ℕ) : ℤ) ^ Fintype.card O)]
    refine Finset.sum_congr rfl fun wp _ => ?_
    rw [nsmul_eq_mul]
    push_cast
    ring
  · unfold crossCnt
    congr 2; ext f; simp

/-- **Weighted 2-target local-table lemma** (rank form), given the cell certificate `hcert`
    (denominator `card R ^ (v+o+2) * 15^(o+u)`). -/
private theorem guardlessLocal2BoundR {sh : BgsShape} (hm : sh.m = 4) (l : Fin 16) {R : Type*}
    [Fintype R] [Nonempty R] (word : R → ValidCW sh) (H O U : Type*) [Fintype H] [Fintype O]
    [Fintype U] (PU T : ℕ) (hPU : 0 < PU)
    (hcert : wLoc2Num hm l (mult word) (Fintype.card H) (Fintype.card O) U * (PU : ℤ) ≤
      (T : ℤ) * ((Fintype.card R ^ (Fintype.card H + Fintype.card O + 2) *
        15 ^ (Fintype.card O + Fintype.card U) : ℕ) : ℤ)) :
    (loc2NumR hm l word H O U : ℚ) /
        ((Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 2) *
          (15 : ℚ) ^ (Fintype.card O + Fintype.card U)) ≤
      (T : ℚ) / (PU : ℚ) := by
  have hR : (0 : ℚ) < (Fintype.card R : ℚ) := by exact_mod_cast Fintype.card_pos
  have hden : (0 : ℚ) < (Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 2) *
      (15 : ℚ) ^ (Fintype.card O + Fintype.card U) := by positivity
  have hU : (0 : ℚ) < (PU : ℚ) := by exact_mod_cast hPU
  rw [div_le_div_iff₀ hden hU]
  have hq : ((wLoc2Num hm l (mult word) (Fintype.card H) (Fintype.card O) U : ℤ) : ℚ) * (PU : ℚ) ≤
      (T : ℚ) * (((Fintype.card R ^ (Fintype.card H + Fintype.card O + 2) *
        15 ^ (Fintype.card O + Fintype.card U) : ℕ) : ℤ) : ℚ) := by
    exact_mod_cast hcert
  rw [← loc2NumR_expand hm l word H O U] at hq
  push_cast at hq
  exact hq

/-- Trivial numerator bound: the rank-form 2-target numerator never exceeds the denominator. -/
private theorem loc2NumR_le_total {sh : BgsShape} (hm : sh.m = 4) (l : Fin 16) {R : Type*} [Fintype R]
    (word : R → ValidCW sh) (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    loc2NumR hm l word H O U ≤
      Fintype.card R ^ (Fintype.card H + Fintype.card O + 2) * 15 ^ (Fintype.card O + Fintype.card U) := by
  have hcard_other : Fintype.card {x : Fin 16 // x ≠ l} = 15 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  unfold loc2NumR
  calc _ ≤ ∑ _rp : R × R, Fintype.card (((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) ×
            (U → {x : Fin 16 // x ≠ l})) := by
        apply Finset.sum_le_sum; intro rp _; exact Finset.card_le_univ _
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod,
          Fintype.card_fun, hcard_other]
        rw [mul_pow]; ring

/-- Out-of-range cells: the weighted 2-target bound with `T = PU` holds unconditionally. -/
private theorem guardlessLocal2BoundR_unit {sh : BgsShape} (hm : sh.m = 4) (l : Fin 16) {R : Type*}
    [Fintype R] [Nonempty R] (word : R → ValidCW sh) (H O U : Type*) [Fintype H] [Fintype O]
    [Fintype U] (PU : ℕ) (hPU : 0 < PU) :
    (loc2NumR hm l word H O U : ℚ) /
        ((Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 2) *
          (15 : ℚ) ^ (Fintype.card O + Fintype.card U)) ≤
      (PU : ℚ) / (PU : ℚ) := by
  have hR : (0 : ℚ) < (Fintype.card R : ℚ) := by exact_mod_cast Fintype.card_pos
  have hden : (0 : ℚ) < (Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 2) *
      (15 : ℚ) ^ (Fintype.card O + Fintype.card U) := by positivity
  have hU : (0 : ℚ) < (PU : ℚ) := by exact_mod_cast hPU
  rw [div_self (ne_of_gt hU), div_le_one hden]
  exact_mod_cast loc2NumR_le_total hm l word H O U

/-- **Weighted `card_allMiss_hitMeetsGLVec`**: the weighted hit-miss sum is `glVecA` of the
    weighted prefix grid. -/
private theorem wsum_allMiss_hitMeetsGLVec {sh : BgsShape} (hm : sh.m = 4)
    (c0 c1 c2 c3 : ℕ) (Wd : ℕ → ℕ → ℕ → ℕ → ℕ) (W : ValidCW sh → ℕ)
    (hW : ∀ w : ValidCW sh, W w = Wd (w.val ⟨0, by omega⟩).val (w.val ⟨1, by omega⟩).val
      (w.val ⟨2, by omega⟩).val (w.val ⟨3, by omega⟩).val)
    (pf : List (List (List (List ℕ))))
    (hc0 : sh.caps ⟨0, by omega⟩ = c0) (hc1 : sh.caps ⟨1, by omega⟩ = c1)
    (hc2 : sh.caps ⟨2, by omega⟩ = c2) (hc3 : sh.caps ⟨3, by omega⟩ = c3)
    (hpf : pref4N (c1 + 1) (c2 + 1) (c3 + 1) (wGrid4 c0 c1 c2 c3 sh.E Wd) = pf)
    (e : Fin 4 → ℕ) (he : ∀ k : Fin 4, e k ≤ sh.caps ⟨k.val, by omega⟩) (mask : ℕ) :
    wHitV hm W e (finsetOfMask mask) =
      glVecA pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) mask
        (e ⟨0, by decide⟩) (e ⟨1, by decide⟩) (e ⟨2, by decide⟩) (e ⟨3, by decide⟩) := by
  let m0 := (mask &&& 1) != 0; let m1 := (mask &&& 2) != 0
  let m2 := (mask &&& 4) != 0; let m3 := (mask &&& 8) != 0
  let r0 := if m0 then e ⟨0, by decide⟩ else c0 + 1
  let r1 := if m1 then e ⟨1, by decide⟩ else c1 + 1
  let r2 := if m2 then e ⟨2, by decide⟩ else c2 + 1
  let r3 := if m3 then e ⟨3, by decide⟩ else c3 + 1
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
        · exact lt_of_not_ge (h ⟨0, by decide⟩ ((hbit ⟨0, by decide⟩).mpr hb))
        · exact Nat.lt_succ_of_le (by simpa [hc0] using a.property.1 ⟨0, hiv⟩)
      · dsimp only [r1, m1]; split_ifs with hb
        · exact lt_of_not_ge (h ⟨1, by decide⟩ ((hbit ⟨1, by decide⟩).mpr hb))
        · exact Nat.lt_succ_of_le (by simpa [hc1] using a.property.1 ⟨1, hiv⟩)
      · dsimp only [r2, m2]; split_ifs with hb
        · exact lt_of_not_ge (h ⟨2, by decide⟩ ((hbit ⟨2, by decide⟩).mpr hb))
        · exact Nat.lt_succ_of_le (by simpa [hc2] using a.property.1 ⟨2, hiv⟩)
      · dsimp only [r3, m3]; split_ifs with hb
        · exact lt_of_not_ge (h ⟨3, by decide⟩ ((hbit ⟨3, by decide⟩).mpr hb))
        · exact Nat.lt_succ_of_le (by simpa [hc3] using a.property.1 ⟨3, hiv⟩)
    · intro h j hj
      have hjm := (mem_finsetOfMask mask j).mp hj
      fin_cases j
      · have hjm' : m0 = true := hjm
        have hlt := h ⟨0, by omega⟩; dsimp only [r0] at hlt; rw [if_pos hjm'] at hlt
        exact not_le_of_gt hlt
      · have hjm' : m1 = true := hjm
        have hlt := h ⟨1, by omega⟩; dsimp only [r1] at hlt; rw [if_pos hjm'] at hlt
        exact not_le_of_gt hlt
      · have hjm' : m2 = true := hjm
        have hlt := h ⟨2, by omega⟩; dsimp only [r2] at hlt; rw [if_pos hjm'] at hlt
        exact not_le_of_gt hlt
      · have hjm' : m3 = true := hjm
        have hlt := h ⟨3, by omega⟩; dsimp only [r3] at hlt; rw [if_pos hjm'] at hlt
        exact not_le_of_gt hlt
  unfold wHitV
  rw [hf]
  have he0 : e ⟨0, by decide⟩ ≤ c0 := by simpa [hc0] using he ⟨0, by decide⟩
  have he1 : e ⟨1, by decide⟩ ≤ c1 := by simpa [hc1] using he ⟨1, by decide⟩
  have he2 : e ⟨2, by decide⟩ ≤ c2 := by simpa [hc2] using he ⟨2, by decide⟩
  have he3 : e ⟨3, by decide⟩ ≤ c3 := by simpa [hc3] using he ⟨3, by decide⟩
  exact wsum_boundedCW_eq_pfGrid4W hm c0 c1 c2 c3 Wd W hW pf hc0 hc1 hc2 hc3 hpf
    (by dsimp only [r0, m0]; split_ifs <;> omega) (by dsimp only [r1, m1]; split_ifs <;> omega)
    (by dsimp only [r2, m2]; split_ifs <;> omega) (by dsimp only [r3, m3]; split_ifs <;> omega)

/-- **Weighted `card_allMiss_otherMeetsGLVec`**: the weighted other-leaf miss sum is `glVecD` of the
    weighted prefix grid (same sibling-block partition; each block contributes `2^(3-d)` leaves times a
    box `W`-sum). -/
private theorem wsum_allMiss_otherMeetsGLVec {sh : BgsShape} (hm : sh.m = 4)
    (c0 c1 c2 c3 : ℕ) (Wd : ℕ → ℕ → ℕ → ℕ → ℕ) (W : ValidCW sh → ℕ)
    (hW : ∀ w : ValidCW sh, W w = Wd (w.val ⟨0, by omega⟩).val (w.val ⟨1, by omega⟩).val
      (w.val ⟨2, by omega⟩).val (w.val ⟨3, by omega⟩).val)
    (pf : List (List (List (List ℕ))))
    (hc0 : sh.caps ⟨0, by omega⟩ = c0) (hc1 : sh.caps ⟨1, by omega⟩ = c1)
    (hc2 : sh.caps ⟨2, by omega⟩ = c2) (hc3 : sh.caps ⟨3, by omega⟩ = c3)
    (hpf : pref4N (c1 + 1) (c2 + 1) (c3 + 1) (wGrid4 c0 c1 c2 c3 sh.E Wd) = pf)
    (l : Fin 16) (e : Fin 4 → ℕ) (he : ∀ k : Fin 4, e k ≤ sh.caps ⟨k.val, by omega⟩) (mask : ℕ) :
    wOtherV hm l W e (finsetOfMask mask) =
      glVecD pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) mask
        (e ⟨0, by decide⟩) (e ⟨1, by decide⟩) (e ⟨2, by decide⟩) := by
  unfold wOtherV
  let S := finsetOfMask (n := 4) mask
  let divD (x : {y : Fin 16 // y ≠ l}) : Fin 4 :=
    Classical.choose (inSibBlock_exists_of_ne l x.val x.property)
  have hdivD (x : {y : Fin 16 // y ≠ l}) : inSibBlock (divD x) l x.val :=
    Classical.choose_spec (inSibBlock_exists_of_ne l x.val x.property)
  have hdivD_uniq (x : {y : Fin 16 // y ≠ l}) (d : Fin 4) (hd : inSibBlock d l x.val) : divD x = d :=
    inSibBlock_disjoint (divD x) d l x.val (hdivD x) hd
  have hpart : allMiss (otherMeetsGLVec hm l e) S =
      (Finset.univ : Finset (Fin 4)).biUnion fun d =>
        (Finset.univ.filter fun x : {y : Fin 16 // y ≠ l} => divD x = d) ×ˢ
        (Finset.univ.filter fun a : ValidCW sh =>
          (d ∉ S) ∧
          ∀ i : Fin sh.m, (a.val i).val <
            (if (⟨i.val, by omega⟩ : Fin 4) ∈ S ∧ i.val < d.val then e ⟨i.val, by omega⟩ else sh.caps i + 1)) := by
    ext ⟨x, a⟩
    simp only [mem_allMiss, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_product,
      otherMeetsGLVec, priorMeetsGL]
    constructor
    · intro h
      refine ⟨divD x, rfl, fun hdin => h (divD x) hdin (Or.inl (hdivD x)), fun i => ?_⟩
      by_cases hi : (⟨i.val, by omega⟩ : Fin 4) ∈ S ∧ i.val < (divD x).val
      · rw [if_pos hi]
        have hsame := divDepth_before_gl' l x.val (divD x) ⟨i.val, by omega⟩ (hdivD x) hi.2
        have := h ⟨i.val, by omega⟩ hi.1
        have : ¬ (e ⟨i.val, by omega⟩ ≤ (a.val i).val) := fun hle => this (Or.inr ⟨hsame, hle⟩)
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
      · have hafter := divDepth_after_gl' l x.val (divD x) j (hdivD x) hgt_d
        rcases hmeet with hsib | ⟨hsame, _⟩
        · exact hafter.1 hsib
        · exact hafter.2 hsame
  rw [hpart, Finset.sum_biUnion]
  · rw [Fin.sum_univ_four]
    have hcardX (d : Fin 4) :
        (Finset.univ.filter fun x : {y : Fin 16 // y ≠ l} => divD x = d).card = 2 ^ (3 - d.val) := by
      rw [← sibBlock_card l d]
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2 ▸ hdivD x⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro y hy
        have hsy := (Finset.mem_filter.mp hy).2
        exact ⟨⟨y, ne_of_inSibBlock d l y hsy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdivD_uniq _ d hsy⟩, rfl⟩
    have hbit (k : Fin 4) : k ∈ S ↔ ((mask &&& (1 <<< k.val)) != 0) = true := mem_finsetOfMask mask k
    have he0 : e ⟨0, by decide⟩ ≤ c0 := by simpa [hc0] using he ⟨0, by decide⟩
    have he1 : e ⟨1, by decide⟩ ≤ c1 := by simpa [hc1] using he ⟨1, by decide⟩
    have he2 : e ⟨2, by decide⟩ ≤ c2 := by simpa [hc2] using he ⟨2, by decide⟩
    have hterm (d : Fin 4) :
        ∑ p ∈ (Finset.univ.filter fun x : {y : Fin 16 // y ≠ l} => divD x = d) ×ˢ
          (Finset.univ.filter fun a : ValidCW sh =>
            (d ∉ S) ∧ ∀ i : Fin sh.m, (a.val i).val <
              (if (⟨i.val, by omega⟩ : Fin 4) ∈ S ∧ i.val < d.val then e ⟨i.val, by omega⟩
                else sh.caps i + 1)), W p.2 =
        if ((mask &&& (1 <<< d.val)) != 0) = true then 0
        else 2 ^ (3 - d.val) *
          getGrid4 pf
            (if ((mask &&& 1) != 0) && 0 < d.val then e ⟨0, by decide⟩ else c0 + 1)
            (if ((mask &&& 2) != 0) && 1 < d.val then e ⟨1, by decide⟩ else c1 + 1)
            (if ((mask &&& 4) != 0) && 2 < d.val then e ⟨2, by decide⟩ else c2 + 1)
            (c3 + 1) := by
      rw [Finset.sum_product]
      simp only [Finset.sum_const, smul_eq_mul]
      rw [hcardX d]
      by_cases hd : d ∈ S
      · rw [if_pos ((hbit d).mp hd)]
        rw [Finset.filter_eq_empty_iff.mpr (fun _ _ h => h.1 hd), Finset.sum_empty, mul_zero]
      · rw [if_neg (mt (hbit d).mpr hd)]; congr 1
        rw [← wsum_boundedCW_eq_pfGrid4W hm c0 c1 c2 c3 Wd W hW pf hc0 hc1 hc2 hc3 hpf
          (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega) le_rfl]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext a
        simp only [boundedCW, Finset.mem_filter, Finset.mem_univ, true_and, hd, not_false_eq_true]
        refine forall_congr' fun i => ?_
        rcases i with ⟨iv, hiv⟩; have hiv4 : iv < 4 := by omega
        have hbit0 : (⟨0, by decide⟩ : Fin 4) ∈ S ↔ ((mask &&& 1) != 0) = true := hbit ⟨0, by decide⟩
        have hbit1 : (⟨1, by decide⟩ : Fin 4) ∈ S ↔ ((mask &&& 2) != 0) = true := hbit ⟨1, by decide⟩
        have hbit2 : (⟨2, by decide⟩ : Fin 4) ∈ S ↔ ((mask &&& 4) != 0) = true := hbit ⟨2, by decide⟩
        interval_cases iv
        · have hb : ((⟨0, by decide⟩ : Fin 4) ∈ S ∧ 0 < d.val) ↔
              (((mask &&& 1) != 0) && decide (0 < d.val)) = true := by
            rw [Bool.and_eq_true, ← hbit0]; simp only [decide_eq_true_eq]
          dsimp only; by_cases h : (⟨0, by decide⟩ : Fin 4) ∈ S ∧ 0 < d.val
          · rw [if_pos h, if_pos (hb.mp h)]; rfl
          · rw [if_neg h, if_neg (mt hb.mpr h), hc0]; rfl
        · have hb : ((⟨1, by decide⟩ : Fin 4) ∈ S ∧ 1 < d.val) ↔
              (((mask &&& 2) != 0) && decide (1 < d.val)) = true := by
            rw [Bool.and_eq_true, ← hbit1]; simp only [decide_eq_true_eq]
          dsimp only; by_cases h : (⟨1, by decide⟩ : Fin 4) ∈ S ∧ 1 < d.val
          · rw [if_pos h, if_pos (hb.mp h)]; rfl
          · rw [if_neg h, if_neg (mt hb.mpr h), hc1]; rfl
        · have hb : ((⟨2, by decide⟩ : Fin 4) ∈ S ∧ 2 < d.val) ↔
              (((mask &&& 4) != 0) && decide (2 < d.val)) = true := by
            rw [Bool.and_eq_true, ← hbit2]; simp only [decide_eq_true_eq]
          dsimp only; by_cases h : (⟨2, by decide⟩ : Fin 4) ∈ S ∧ 2 < d.val
          · rw [if_pos h, if_pos (hb.mp h)]; rfl
          · rw [if_neg h, if_neg (mt hb.mpr h), hc2]; rfl
        · have hno : ¬ ((⟨3, by decide⟩ : Fin 4) ∈ S ∧ 3 < d.val) := by omega
          dsimp only; rw [if_neg hno, hc3]; rfl
    rw [hterm 0, hterm 1, hterm 2, hterm 3]
    delta glVecD; dsimp only
    simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 4).val = 2 from rfl, show (3 : Fin 4).val = 3 from rfl,
      show (1 <<< 0 : Nat) = 1 from rfl, show (1 <<< 1 : Nat) = 2 from rfl,
      show (1 <<< 2 : Nat) = 4 from rfl, show (1 <<< 3 : Nat) = 8 from rfl,
      show (2 ^ (3 - 0) : Nat) = 8 from rfl, show (2 ^ (3 - 1) : Nat) = 4 from rfl,
      show (2 ^ (3 - 2) : Nat) = 2 from rfl, show (2 ^ (3 - 3) : Nat) = 1 from rfl,
      Nat.lt_irrefl, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      show (0 : Nat) < 1 from by decide, show (0 : Nat) < 2 from by decide, show (0 : Nat) < 3 from by decide,
      show (1 : Nat) < 2 from by decide, show (1 : Nat) < 3 from by decide, show (2 : Nat) < 3 from by decide,
      show ¬ (1 : Nat) < 0 from by decide, show ¬ (2 : Nat) < 0 from by decide, show ¬ (2 : Nat) < 1 from by decide,
      decide_true, Bool.and_true, one_mul]
  · intro d₁ _ d₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
    exact hne ((Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2.symm.trans
      (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).2)

/-- **Weighted 2-target vector identity**: the product-weighted pair sum of `glVecA^v * glVecD^o` at the
    max vector equals the `(v, o)` slot of the row-hoisted `sumGrid4Vec` on the WEIGHTED grids.
    At the row this slot is pinned by the kernel checks `sVo2_0_vec_ok` / `sVo2_M_vec_ok`. -/
private theorem sVo2W_eq_sum {sh : BgsShape} (hm : sh.m = 4)
    (c0 c1 c2 c3 : ℕ) (Wd : ℕ → ℕ → ℕ → ℕ → ℕ) (W : ValidCW sh → ℕ)
    (hW : ∀ w : ValidCW sh, W w = Wd (w.val ⟨0, by omega⟩).val (w.val ⟨1, by omega⟩).val
      (w.val ⟨2, by omega⟩).val (w.val ⟨3, by omega⟩).val)
    (pf mt : List (List (List (List ℕ))))
    (hc0 : sh.caps ⟨0, by omega⟩ = c0) (hc1 : sh.caps ⟨1, by omega⟩ = c1)
    (hc2 : sh.caps ⟨2, by omega⟩ = c2) (hc3 : sh.caps ⟨3, by omega⟩ = c3)
    (hpf_eq : pref4N (c1 + 1) (c2 + 1) (c3 + 1) (wGrid4 c0 c1 c2 c3 sh.E Wd) = pf)
    (hpf_reg : reg4 (c0 + 2) (c1 + 2) (c2 + 2) (c3 + 2) pf = true)
    (hmt_reg : reg4 (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) mt = true)
    (hmt_ok : pref4N (c1 + 1) (c2 + 1) (c3 + 1) mt = sqGrid4 pf)
    (mask : ℕ) {v o : ℕ} (hvo : v + o ≤ 6) :
    (∑ wp : ValidCW sh × ValidCW sh, W wp.1 * W wp.2 *
      (glVecA pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) mask (eMax hm wp.1 wp.2 ⟨0, by decide⟩)
        (eMax hm wp.1 wp.2 ⟨1, by decide⟩) (eMax hm wp.1 wp.2 ⟨2, by decide⟩)
        (eMax hm wp.1 wp.2 ⟨3, by decide⟩)) ^ v *
      (glVecD pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) mask (eMax hm wp.1 wp.2 ⟨0, by decide⟩)
        (eMax hm wp.1 wp.2 ⟨1, by decide⟩) (eMax hm wp.1 wp.2 ⟨2, by decide⟩)) ^ o) =
      listGetN (listGet [] (sumGrid4Vec pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) mask mt) v) o := by
  rw [sumGrid4Vec_spec pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) mask mt hpf_reg hmt_reg
    (by omega) (by omega) hvo]
  let key (wp : ValidCW sh × ValidCW sh) : ℕ × ℕ × ℕ × ℕ :=
    (eMax hm wp.1 wp.2 ⟨0, by decide⟩, eMax hm wp.1 wp.2 ⟨1, by decide⟩,
     eMax hm wp.1 wp.2 ⟨2, by decide⟩, eMax hm wp.1 wp.2 ⟨3, by decide⟩)
  let box := Finset.range (c0 + 1) ×ˢ Finset.range (c1 + 1) ×ˢ Finset.range (c2 + 1) ×ˢ
    Finset.range (c3 + 1)
  have hmaps : ∀ wp ∈ (Finset.univ : Finset (ValidCW sh × ValidCW sh)), key wp ∈ box := by
    intro ⟨w1, w2⟩ _
    have hbd (k : Fin 4) (c : ℕ) (hc : sh.caps ⟨k.val, by omega⟩ = c) :
        eMax hm w1 w2 k < c + 1 :=
      Nat.lt_succ_of_le (max_le (hc ▸ w1.property.1 _) (hc ▸ w2.property.1 _))
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hbd ⟨0, by decide⟩ _ hc0),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hbd ⟨1, by decide⟩ _ hc1),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hbd ⟨2, by decide⟩ _ hc2),
      Finset.mem_range.mpr (hbd ⟨3, by decide⟩ _ hc3)⟩⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]; dsimp only [box]; simp_rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun e0 h0 => Finset.sum_congr rfl fun e1 h1 =>
    Finset.sum_congr rfl fun e2 h2 => Finset.sum_congr rfl fun e3 h3 => ?_
  simp only [Finset.mem_range] at h0 h1 h2 h3
  have hconst : ∀ wp ∈ Finset.univ.filter (fun p => key p = (e0, e1, e2, e3)),
      W wp.1 * W wp.2 *
        (glVecA pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) mask (eMax hm wp.1 wp.2 ⟨0, by decide⟩)
          (eMax hm wp.1 wp.2 ⟨1, by decide⟩) (eMax hm wp.1 wp.2 ⟨2, by decide⟩)
          (eMax hm wp.1 wp.2 ⟨3, by decide⟩)) ^ v *
        (glVecD pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) mask (eMax hm wp.1 wp.2 ⟨0, by decide⟩)
          (eMax hm wp.1 wp.2 ⟨1, by decide⟩) (eMax hm wp.1 wp.2 ⟨2, by decide⟩)) ^ o =
      W wp.1 * W wp.2 * ((glVecA pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) mask e0 e1 e2 e3) ^ v *
        (glVecD pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) mask e0 e1 e2) ^ o) := by
    intro wp hwp
    have hk := (Finset.mem_filter.mp hwp).2
    simp only [key, Prod.mk.injEq] at hk
    rw [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]; ring
  rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
  have hmc : (∑ wp ∈ Finset.univ.filter (fun p => key p = (e0, e1, e2, e3)), W wp.1 * W wp.2) =
      wMaxCount4 hm W e0 e1 e2 e3 := by
    unfold wMaxCount4
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext wp; simp [key, eMax]
  rw [hmc, ← getGrid4_mtGrid_eqW hm c0 c1 c2 c3 Wd W hW pf mt hc0 hc1 hc2 hc3 hpf_eq hpf_reg hmt_reg
    hmt_ok (by omega) (by omega) (by omega) (by omega)]
  ring

/-- **Glue (weighted `hsum_int`)**: the weighted 2-target numerator equals the `loc2GLNum` fold over
    the `(v, o)` slots of `sumGrid4Vec` on the weighted grids. At the row, the slots are the
    weighted `sVo2Arr0` / `sVo2ArrM` literals by the vector kernel checks, so the cell certificate is
    `loc2GL256_cert_0` / `loc2GL256_cert_M` with denominator `Wt^(v+o+2) 15^(o+u)`. -/
private theorem wLoc2Num_eq_grid {sh : BgsShape} (hm : sh.m = 4) (l : Fin 16)
    (c0 c1 c2 c3 : ℕ) (Wd : ℕ → ℕ → ℕ → ℕ → ℕ) (W : ValidCW sh → ℕ)
    (hW : ∀ w : ValidCW sh, W w = Wd (w.val ⟨0, by omega⟩).val (w.val ⟨1, by omega⟩).val
      (w.val ⟨2, by omega⟩).val (w.val ⟨3, by omega⟩).val)
    (pf mt : List (List (List (List ℕ))))
    (hc0 : sh.caps ⟨0, by omega⟩ = c0) (hc1 : sh.caps ⟨1, by omega⟩ = c1)
    (hc2 : sh.caps ⟨2, by omega⟩ = c2) (hc3 : sh.caps ⟨3, by omega⟩ = c3)
    (hpf_eq : pref4N (c1 + 1) (c2 + 1) (c3 + 1) (wGrid4 c0 c1 c2 c3 sh.E Wd) = pf)
    (hpf_reg : reg4 (c0 + 2) (c1 + 2) (c2 + 2) (c3 + 2) pf = true)
    (hmt_reg : reg4 (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) mt = true)
    (hmt_ok : pref4N (c1 + 1) (c2 + 1) (c3 + 1) mt = sqGrid4 pf)
    {v o : ℕ} (hvo : v + o ≤ 6) (U : Type*) [Fintype U] (huZC : Fintype.card U ≤ ZC) :
    wLoc2Num hm l W v o U =
      (List.range 16).foldl (fun acc mask =>
        let pop := (List.range 4).foldl (fun c i => c + ((mask >>> i) &&& 1)) 0
        let sg : ℤ := if pop % 2 = 1 then -1 else 1
        acc + sg * ((pcL4Arr25.getD (mask * (ZC + 1) + Fintype.card U) 0 : ℤ) *
          (listGetN (listGet [] (sumGrid4Vec pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) mask mt) v) o : ℤ))) 0 := by
  rw [foldl_add_range_int]
  unfold wLoc2Num
  rw [sum_powerset_eq_range_mask 4 (Or.inr rfl)]
  refine Finset.sum_congr rfl fun mask hmask => ?_
  have hmlt : mask < 16 := Finset.mem_range.mp hmask
  rw [finsetOfMask_card_eq_pop 4 (Or.inr rfl) mask hmlt, ← neg_one_pow_eq_if]
  have hwp : (∑ wp : ValidCW sh × ValidCW sh, (W wp.1 : ℤ) * (W wp.2 : ℤ) *
        (wHitV hm W (eMax hm wp.1 wp.2) (finsetOfMask mask) : ℤ) ^ v *
        (wOtherV hm l W (eMax hm wp.1 wp.2) (finsetOfMask mask) : ℤ) ^ o) =
      (listGetN (listGet [] (sumGrid4Vec pf (c0 + 1) (c1 + 1) (c2 + 1) (c3 + 1) mask mt) v) o : ℤ) := by
    rw [← sVo2W_eq_sum hm c0 c1 c2 c3 Wd W hW pf mt hc0 hc1 hc2 hc3 hpf_eq hpf_reg hmt_reg hmt_ok mask hvo]
    push_cast
    refine Finset.sum_congr rfl fun wp _ => ?_
    have he_le : ∀ k : Fin 4, eMax hm wp.1 wp.2 k ≤ sh.caps ⟨k.val, by omega⟩ := fun k =>
      max_le (wp.1.property.1 _) (wp.2.property.1 _)
    rw [wsum_allMiss_hitMeetsGLVec hm c0 c1 c2 c3 Wd W hW pf hc0 hc1 hc2 hc3 hpf_eq
        (eMax hm wp.1 wp.2) he_le mask,
      wsum_allMiss_otherMeetsGLVec hm c0 c1 c2 c3 Wd W hW pf hc0 hc1 hc2 hc3 hpf_eq l
        (eMax hm wp.1 wp.2) he_le mask]
    rfl
  have hcross : (crossCnt l U (finsetOfMask mask) : ℤ) =
      (pcL4Arr25.getD (mask * (ZC + 1) + Fintype.card U) 0 : ℤ) := by
    unfold crossCnt
    have hcard_dec : ∀ (d1 d2 : DecidablePred (fun f : U → {x : Fin 16 // x ≠ l} =>
        ∀ i ∈ finsetOfMask (n := 4) mask, ¬ crossCoversBlock l f i)),
        (@Finset.filter _ _ d1 Finset.univ).card = (@Finset.filter _ _ d2 Finset.univ).card :=
      fun _ _ => congrArg Finset.card (by ext f; simp)
    rw [hcard_dec _ _, card_nonSurj_L4 l (finsetOfMask mask) ZC huZC,
      maskOfFinset_finsetOfMask_4_cert' ⟨mask, hmlt⟩, pcL4Arr25_spec mask (Fintype.card U) hmlt huZC]
  rw [hwp, hcross]
  ring

/-- Round-0 slots of the row-hoisted vector on the weighted grids are the weighted `sVo2Val true`
    cells (`sVo2_0_vec_ok`). -/
private theorem sVo2_slot_0 (mask : ℕ) (hmask : mask < 16) {v o : ℕ} (hvo : v + o ≤ 6) :
    listGetN (listGet [] (sumGrid4Vec pfGrid0Lit (6 + 1) (8 + 1) (9 + 1) (9 + 1) mask mtGrid0Lit) v) o =
      sVo2Val true mask v o := by
  have hok := of_decide_eq_true (List.all_eq_true.mp sVo2_0_vec_ok mask (List.mem_range.mpr hmask))
  rw [show sumGrid4Vec pfGrid0Lit (6 + 1) (8 + 1) (9 + 1) (9 + 1) mask mtGrid0Lit =
    sVo2Tri true mask from hok]
  unfold sVo2Tri
  rw [listGet_map_range [] 7 _ (by omega), listGetN_map_range (7 - v) _ (by omega)]

/-- Middle-round slots (`sVo2_M_vec_ok`). -/
private theorem sVo2_slot_M (mask : ℕ) (hmask : mask < 16) {v o : ℕ} (hvo : v + o ≤ 6) :
    listGetN (listGet [] (sumGrid4Vec pfGridMLit (6 + 1) (7 + 1) (7 + 1) (4 + 1) mask mtGridMLit) v) o =
      sVo2Val false mask v o := by
  have hok := of_decide_eq_true (List.all_eq_true.mp sVo2_M_vec_ok mask (List.mem_range.mpr hmask))
  rw [show sumGrid4Vec pfGridMLit (6 + 1) (7 + 1) (7 + 1) (4 + 1) mask mtGridMLit =
    sVo2Tri false mask from hok]
  unfold sVo2Tri
  rw [listGet_map_range [] 7 _ (by omega), listGetN_map_range (7 - v) _ (by omega)]

/-- The grid fold of `wLoc2Num_eq_grid` at the round-0 literals is `loc2GLNum true`. -/
private theorem loc2GLNum_eq_fold0 (v o : ℕ) (hvo : v + o ≤ 6) (u : ℕ) :
    (List.range 16).foldl (fun acc mask =>
        let pop := (List.range 4).foldl (fun c i => c + ((mask >>> i) &&& 1)) 0
        let sg : ℤ := if pop % 2 = 1 then -1 else 1
        acc + sg * ((pcL4Arr25.getD (mask * (ZC + 1) + u) 0 : ℤ) *
          (listGetN (listGet [] (sumGrid4Vec pfGrid0Lit (6 + 1) (8 + 1) (9 + 1) (9 + 1) mask
            mtGrid0Lit) v) o : ℤ))) 0 =
      loc2GLNum true v o u := by
  unfold loc2GLNum
  rw [foldl_add_range_int, foldl_add_range_int]
  refine Finset.sum_congr rfl fun mask hmask => ?_
  rw [sVo2_slot_0 mask (Finset.mem_range.mp hmask) hvo]

/-- The grid fold of `wLoc2Num_eq_grid` at the middle-round literals is `loc2GLNum false`. -/
private theorem loc2GLNum_eq_foldM (v o : ℕ) (hvo : v + o ≤ 6) (u : ℕ) :
    (List.range 16).foldl (fun acc mask =>
        let pop := (List.range 4).foldl (fun c i => c + ((mask >>> i) &&& 1)) 0
        let sg : ℤ := if pop % 2 = 1 then -1 else 1
        acc + sg * ((pcL4Arr25.getD (mask * (ZC + 1) + u) 0 : ℤ) *
          (listGetN (listGet [] (sumGrid4Vec pfGridMLit (6 + 1) (7 + 1) (7 + 1) (4 + 1) mask
            mtGridMLit) v) o : ℤ))) 0 =
      loc2GLNum false v o u := by
  unfold loc2GLNum
  rw [foldl_add_range_int, foldl_add_range_int]
  refine Finset.sum_congr rfl fun mask hmask => ?_
  rw [sVo2_slot_M mask (Finset.mem_range.mp hmask) hvo]

private theorem loc2GL256_T (is0 : Bool) :
    ∀ v o u, ¬ (v + o ≤ 6 ∧ u ≤ Q_PAIR) → loc2GL256 is0 v o u = PUNIT := by
  intro v o u h; unfold loc2GL256; rw [if_neg h]

/-- Round-0 cells of `loc2GL256_cert_0` (`loc2GLDen true = 512^(v+o+2) 15^(o+u)`). -/
private theorem loc2GL256_row0 : ∀ v o u, v + o ≤ 6 → u ≤ Q_PAIR →
    loc2GLNum true v o u * (PUNIT : ℤ) ≤
      (loc2GL256 true v o u : ℤ) * ((512 ^ (v + o + 2) * 15 ^ (o + u) : ℕ) : ℤ) := by
  intro v o u hvo hu
  have h1 := List.all_eq_true.mp loc2GL256_cert_0 v (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 o (List.mem_range.mpr (by omega))
  have h3 := of_decide_eq_true (List.all_eq_true.mp h2 u (List.mem_range.mpr (by omega)))
  have hden : (loc2GLDen true v o u : ℤ) = ((512 ^ (v + o + 2) * 15 ^ (o + u) : ℕ) : ℤ) := by
    unfold loc2GLDen; simp
  rw [hden] at h3
  exact h3

/-- Middle-round cells of `loc2GL256_cert_M` (`loc2GLDen false = 2048^(v+o+2) 15^(o+u)`). -/
private theorem loc2GL256_rowM : ∀ v o u, v + o ≤ 6 → u ≤ Q_PAIR →
    loc2GLNum false v o u * (PUNIT : ℤ) ≤
      (loc2GL256 false v o u : ℤ) * ((2048 ^ (v + o + 2) * 15 ^ (o + u) : ℕ) : ℤ) := by
  intro v o u hvo hu
  have h1 := List.all_eq_true.mp loc2GL256_cert_M v (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 o (List.mem_range.mpr (by omega))
  have h3 := of_decide_eq_true (List.all_eq_true.mp h2 u (List.mem_range.mpr (by omega)))
  have hden : (loc2GLDen false v o u : ℤ) = ((2048 ^ (v + o + 2) * 15 ^ (o + u) : ℕ) : ℤ) := by
    unfold loc2GLDen; simp
  rw [hden] at h3
  exact h3

/-- **Round 0: weighted 2-target same-leaf guardless local bound at `2^256`** (the `loc2_0` field of
    `PairDPBridge.PairLocalCertHypR`): for any rank map `word` whose fibers carry the round-0
    multiplicities `W` (listed by `OccLocalWCut0.wt0` in `enumCW0` order, `Wt0 = 512`), the 2-target
    coverage fraction over target rank pairs is `≤ loc2GL256 true v o u / PUNIT`. -/
theorem guardlessLocal2Bound256W0 (W : ValidCW shape0 → ℕ)
    (hW : ∀ w, W w = OccLocalWCut0.wt0.getD (enumCW0.idxOf (digOf hm0 w)) 0)
    (l : Fin 16) {R : Type*} [Fintype R] [Nonempty R] (word : R → ValidCW shape0)
    (hword : ∀ a, mult word a = W a) (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    (loc2NumR hm0 l word H O U : ℚ) /
        ((Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 2) *
          (15 : ℚ) ^ (Fintype.card O + Fintype.card U)) ≤
      (loc2GL256 true (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (PUNIT : ℚ) := by
  have hmult : mult word = W := funext hword
  have hR : Fintype.card R = 512 := by
    rw [card_eq_sum_mult word, hmult,
      wsum_total hm0 enumCW0 enumCW0_nodup OccLocalWCut0.wt0 row0_len row0_enum W hW, row0_sum]
  have hWd : ∀ w : ValidCW shape0, W w = getGrid4 wGrid0WLit (w.val ⟨0, by decide⟩).val
      (w.val ⟨1, by decide⟩).val (w.val ⟨2, by decide⟩).val (w.val ⟨3, by decide⟩).val :=
    fun w => (hW w).trans (wt0_eq_grid w)
  by_cases hrange : Fintype.card H + Fintype.card O ≤ 6 ∧ Fintype.card U ≤ Q_PAIR
  · obtain ⟨hvo, hu⟩ := hrange
    have huZC : Fintype.card U ≤ ZC := by unfold Q_PAIR at hu; unfold ZC; omega
    refine guardlessLocal2BoundR hm0 l word H O U PUNIT _ punit_pos ?_
    rw [hmult, hR, wLoc2Num_eq_grid hm0 l 6 8 9 9 (getGrid4 wGrid0WLit) W hWd pfGrid0Lit mtGrid0Lit
      rfl rfl rfl rfl pfGrid0_ok reg4_pfGrid0 reg4_mtGrid0 mtGrid0_ok hvo U huZC,
      loc2GLNum_eq_fold0 _ _ hvo]
    exact loc2GL256_row0 _ _ _ hvo hu
  · rw [loc2GL256_T true _ _ _ hrange]
    exact guardlessLocal2BoundR_unit hm0 l word H O U PUNIT punit_pos

/-- **Middle rounds: weighted 2-target same-leaf guardless local bound at `2^256`** (the `loc2_M`
    field of `PairDPBridge.PairLocalCertHypR`; multiplicities listed by `OccLocalWCutM.wtM`,
    `WtM = 2048`). -/
theorem guardlessLocal2Bound256WM (W : ValidCW shapeM → ℕ)
    (hW : ∀ w, W w = OccLocalWCutM.wtM.getD (enumCWM.idxOf (digOf hmM w)) 0)
    (l : Fin 16) {R : Type*} [Fintype R] [Nonempty R] (word : R → ValidCW shapeM)
    (hword : ∀ a, mult word a = W a) (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    (loc2NumR hmM l word H O U : ℚ) /
        ((Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 2) *
          (15 : ℚ) ^ (Fintype.card O + Fintype.card U)) ≤
      (loc2GL256 false (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (PUNIT : ℚ) := by
  have hmult : mult word = W := funext hword
  have hR : Fintype.card R = 2048 := by
    rw [card_eq_sum_mult word, hmult,
      wsum_total hmM enumCWM enumCWM_nodup OccLocalWCutM.wtM rowM_len rowM_enum W hW, rowM_sum]
  have hWd : ∀ w : ValidCW shapeM, W w = getGrid4 wGridMWLit (w.val ⟨0, by decide⟩).val
      (w.val ⟨1, by decide⟩).val (w.val ⟨2, by decide⟩).val (w.val ⟨3, by decide⟩).val :=
    fun w => (hW w).trans (wtM_eq_grid w)
  by_cases hrange : Fintype.card H + Fintype.card O ≤ 6 ∧ Fintype.card U ≤ Q_PAIR
  · obtain ⟨hvo, hu⟩ := hrange
    have huZC : Fintype.card U ≤ ZC := by unfold Q_PAIR at hu; unfold ZC; omega
    refine guardlessLocal2BoundR hmM l word H O U PUNIT _ punit_pos ?_
    rw [hmult, hR, wLoc2Num_eq_grid hmM l 6 7 7 4 (getGrid4 wGridMWLit) W hWd pfGridMLit mtGridMLit
      rfl rfl rfl rfl pfGridM_ok reg4_pfGridM reg4_mtGridM mtGridM_ok hvo U huZC,
      loc2GLNum_eq_foldM _ _ hvo]
    exact loc2GL256_rowM _ _ _ hvo hu
  · rw [loc2GL256_T false _ _ _ hrange]
    exact guardlessLocal2BoundR_unit hmM l word H O U PUNIT punit_pos

/-! #### 4d. 2-Target Round-11 Exact Bound (`lgtLocal2Bound256`) -/

private theorem priorMeetsLGT_anti (l r : Fin 4) (e1 e2 wi : Fin 3 → Nat) (j : Fin 3)
    (hle : e1 j ≤ e2 j) (h : priorMeetsLGT l e2 r wi j) : priorMeetsLGT l e1 r wi j := by
  unfold priorMeetsLGT at h ⊢
  fin_cases j
  · simp only [↓reduceIte] at h ⊢
    rcases h with h1 | ⟨h1, h2⟩; exact Or.inl h1; exact Or.inr ⟨h1, hle.trans h2⟩
  · simp only [↓reduceIte] at h ⊢
    rcases h with h1 | ⟨h1, h2⟩; exact Or.inl h1; exact Or.inr ⟨h1, hle.trans h2⟩
  · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact Or.inl ⟨h1, hle.trans h2⟩
    · exact Or.inr ⟨by have : e1 2 ≤ e2 2 := hle; omega, h1, h2⟩

private theorem priorMeetsLGT_xor (a l r : Fin 4) (w wi : Fin 3 → Nat) (j : Fin 3) :
    priorMeetsLGT (l ^^^ a) w (r ^^^ a) wi j ↔ priorMeetsLGT l w r wi j := by
  have hi := fin4_xor_invar a l r
  unfold priorMeetsLGT
  fin_cases j <;> simp only [↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]

private theorem priorMeetsLGT_swap23 (l r : Fin 4) (hl : l = ⟨0, by decide⟩ ∨ l = ⟨2, by decide⟩)
    (w wi : Fin 3 → Nat) (j : Fin 3) :
    priorMeetsLGT (swap23Fin4 l) w (swap23Fin4 r) wi j ↔ priorMeetsLGT l w r wi j := by
  have hi := swap23Fin4_invar l r hl
  unfold priorMeetsLGT
  fin_cases j <;> simp only [↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]

private theorem mem_inf_iff' {α β : Type*} [Fintype β] [DecidableEq β]
    {s : Finset α} {f : α → Finset β} {x : β} :
    x ∈ s.inf f ↔ ∀ a ∈ s, x ∈ f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.inf_insert, ih]

/-- Generic inclusion-exclusion for `m`-tuple coverage of a finite set of events `K`. -/
private theorem card_allEvents_eq_ie {K I A : Type*} [Fintype K] [DecidableEq K] [Fintype I] [Fintype A]
    (meets : A → K → Prop) :
    ((Finset.univ.filter fun p : I → A => ∀ k : K, ∃ i : I, meets (p i) k).card : Int) =
      ∑ S ∈ (Finset.univ : Finset K).powerset,
        (-1 : Int) ^ S.card * (((allMiss meets S).card ^ Fintype.card I : Nat) : Int) := by
  let bad (k : K) : Finset (I → A) := Finset.univ.filter fun p => ∀ i : I, ¬ meets (p i) k
  have hcov : (Finset.univ.filter fun p : I → A => ∀ k : K, ∃ i : I, meets (p i) k) =
      Finset.univ.inf fun k => (bad k)ᶜ := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_inf_iff', Finset.mem_compl, bad, true_imp_iff]
    simp only [not_forall, not_not]
  rw [hcov, Finset.inclusion_exclusion_card_inf_compl]
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 1; congr 1
  have hinf : S.inf bad = Fintype.piFinset fun _ : I => allMiss meets S := by
    ext p; simp only [mem_inf_iff', Fintype.mem_piFinset, bad, mem_allMiss, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h i k hk => h k hk i, fun h k hk i => h i k hk⟩
  rw [hinf, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ]

private theorem sum_validCWL_eq_enumCWL3 {M : Type*} [AddCommMonoid M] (f : Nat × Nat × Nat → M) :
    (∑ w : ValidCW shapeL, f ((w.val f30).val, (w.val f31).val, (w.val f32).val)) =
      (enumCWL3.map f).sum := by
  let g : List Nat → M
    | [a, b, c] => f (a, b, c)
    | _ => 0
  have h1 := sum_validCWL_eq_enum g
  have h2 : (enumCWL.map g) = enumCWL3.map f := by
    rw [← enumCWL3_map_eq, List.map_map]; rfl
  rw [h2] at h1; exact h1

private theorem sum_enumCWL3_eq_groups {M : Type*} [AddCommMonoid M] (f : Nat × Nat × Nat → M) :
    (enumCWL3.map f).sum = (lgtGroups.map fun g => (g.2.2.map f).sum).sum := by
  have hflat : (lgtGroups.map fun g => (g.2.2.map f).sum).sum = ((lgtGroups.flatMap fun g => g.2.2).map f).sum := by
    induction lgtGroups with
    | nil => simp
    | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
  have hsum_toFinset : ∀ (l : List (Nat × Nat × Nat)), l.Nodup → (l.map f).sum = ∑ a ∈ l.toFinset, f a := by
    intro l; induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hl; rw [List.nodup_cons] at hl
      rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert (by simp [hl.1]), ih hl.2]
  rw [hflat, hsum_toFinset _ enumCWL3_nodup, hsum_toFinset _ lgtGroups_flat_nodup]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext w
  simp only [List.mem_toFinset]
  constructor
  · intro hw; exact of_decide_eq_true (List.all_eq_true.mp enumCWL3_sub_lgtGroups w hw)
  · intro hw; exact of_decide_eq_true (List.all_eq_true.mp lgtGroups_flat_sub w hw)

private theorem listGet_zipWithIN (f : Int → Nat → Int) (a : List Int) (b : List Nat) {i : Nat}
    (ha : i < a.length) (hb : i < b.length) :
    listGet (0 : Int) (zipWithIN f a b) i = f (listGet 0 a i) (listGetN b i) := by
  induction a generalizing b i with
  | nil => simp at ha
  | cons x xs ih =>
    cases b with
    | nil => simp at hb
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ i' => exact ih ys (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)

private theorem zipWithIN_length (f : Int → Nat → Int) (a : List Int) (b : List Nat) :
    (zipWithIN f a b).length = min a.length b.length := by
  induction a generalizing b with
  | nil => simp [zipWithIN]
  | cons _ _ ih => cases b with | nil => simp [zipWithIN] | cons _ _ => simp [zipWithIN, ih]

private theorem listGetN_pows1to6 (c : Nat) {idx : Nat} (h : idx < 6) :
    listGetN (pows1to6 c) idx = c ^ (idx + 1) := by
  interval_cases idx <;> simp [pows1to6, listGetN] <;> ring

private theorem listGetN_pows0to6 (c : Nat) {k : Nat} (h : k < 7) :
    listGetN (pows0to6 c) k = c ^ k := by
  interval_cases k <;> simp [pows0to6, listGetN] <;> ring

private theorem card_filter_rank {R : Type*} [Fintype R] (word : R → ValidCW shapeL)
    (W : ValidCW shapeL → ℕ) (hword : ∀ a, mult word a = W a)
    (P : ValidCW shapeL → Prop)
    [DecidablePred fun a : R => P (word a)]
    [DecidablePred P] :
    (Finset.univ.filter fun a : R => P (word a)).card =
    ∑ a ∈ Finset.univ.filter P, W a := by
  rw [Finset.card_filter, Finset.sum_filter]
  have hite : (∑ r : R, if P (word r) then 1 else 0) =
      ∑ r : R, @ite ℕ (P (word r)) (Classical.propDecidable _) 1 0 :=
    Finset.sum_congr rfl fun r _ => by split_ifs <;> rfl
  rw [hite, sum_comp_mult word (fun a => @ite ℕ (P a) (Classical.propDecidable _) 1 0)]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : P a <;> simp [h, hword]

private theorem card_filter_prod_rank {R : Type*} [Fintype R] (word : R → ValidCW shapeL)
    (W : ValidCW shapeL → ℕ) (hword : ∀ a, mult word a = W a)
    {α : Type*} [Fintype α] (P : α → ValidCW shapeL → Prop)
    [DecidablePred fun p : α × R => P p.1 (word p.2)]
    [∀ x, DecidablePred fun a : ValidCW shapeL => P x a] :
    (Finset.univ.filter fun p : α × R => P p.1 (word p.2)).card =
    ∑ x : α, ∑ a ∈ Finset.univ.filter (fun a : ValidCW shapeL => P x a), W a := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_filter]
  have hite : (∑ r : R, if P x (word r) then 1 else 0) =
      ∑ r : R, @ite ℕ (P x (word r)) (Classical.propDecidable _) 1 0 :=
    Finset.sum_congr rfl fun r _ => by split_ifs <;> rfl
  rw [hite, sum_comp_mult word (fun a => @ite ℕ (P x a) (Classical.propDecidable _) 1 0)]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : P x a <;> simp [h, hword]

private theorem card_allMiss_lgt0VecR (W : ValidCW shapeL → ℕ)
    (hW : ∀ w, W w = OccLocalWCutL.wtL.getD (enumCWL.idxOf (digOfL w)) 0)
    {R : Type*} [Fintype R] (word : R → ValidCW shapeL) (hword : ∀ a, mult word a = W a)
    (e : Fin 3 → Nat) (he0 : e f30 ≤ 9) (he1 : e f31 ≤ 14) (he2 : e f32 ≤ 19)
    (mask : Nat) :
    (allMiss (fun (p : Fin 4 × R) (j : Fin 3) =>
        priorMeetsLGT ⟨0, by decide⟩ e p.1 (fun k => ((word p.2).val k).val) j)
      (finsetOfMask mask)).card =
    cntLGT1 pfGridLLit mask (e f30) (e f31) (e f32) := by
  let S := finsetOfMask (n := 3) mask
  let m0 := (mask &&& 1) != 0; let m1 := (mask &&& 2) != 0; let m2 := (mask &&& 4) != 0
  have hb0 : f30 ∈ S ↔ m0 = true := mem_finsetOfMask mask f30
  have hb1 : f31 ∈ S ↔ m1 = true := mem_finsetOfMask mask f31
  have hb2 : f32 ∈ S ↔ m2 = true := mem_finsetOfMask mask f32
  let P (r : Fin 4) (a : ValidCW shapeL) : Prop :=
    ∀ j ∈ S, ¬ priorMeetsLGT ⟨0, by decide⟩ e r (fun k => (a.val k).val) j
  have hall_eq : (allMiss (fun (p : Fin 4 × R) (j : Fin 3) =>
      priorMeetsLGT ⟨0, by decide⟩ e p.1 (fun k => ((word p.2).val k).val) j) (finsetOfMask mask)).card =
      (Finset.univ.filter fun p : Fin 4 × R => P p.1 (word p.2)).card :=
    congrArg Finset.card (by ext p; simp [mem_allMiss, P, S])
  rw [hall_eq, card_filter_prod_rank word W hword P, Fin.sum_univ_four]
  have h0 : (∑ a ∈ Finset.univ.filter (fun a : ValidCW shapeL => P 0 a), W a) =
      getGrid3 pfGridLLit (if m0 then e f30 else 10) (if m1 then e f31 else 15) (if m2 then e f32 else 20) := by
    rw [← wsum_boundedCW_eq_pfGrid3L W hW (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)]
    refine Finset.sum_congr ?_ (fun _ _ => rfl); ext a
    simp only [boundedCW, Finset.mem_filter, Finset.mem_univ, true_and, P, priorMeetsLGT]
    constructor
    · intro h j; fin_cases j
      · change (a.val f30).val < (if m0 then e f30 else 10); split_ifs with hm
        · have := h f30 (hb0.mpr hm); simp only [↓reduceIte] at this
          have : ¬ (e f30 ≤ (a.val f30).val) := fun hle => this (Or.inr ⟨rfl, hle⟩); omega
        · exact Nat.lt_succ_of_le (a.property.1 f30)
      · change (a.val f31).val < (if m1 then e f31 else 15); split_ifs with hm
        · have := h f31 (hb1.mpr hm); simp only [↓reduceIte] at this
          have : ¬ (e f31 ≤ (a.val f31).val) := fun hle => this (Or.inr ⟨rfl, hle⟩); omega
        · exact Nat.lt_succ_of_le (a.property.1 f31)
      · change (a.val f32).val < (if m2 then e f32 else 20); split_ifs with hm
        · have := h f32 (hb2.mpr hm); simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one] at this
          have : ¬ (e f32 ≤ (a.val f32).val) := fun hle => this (Or.inl ⟨rfl, hle⟩); omega
        · exact Nat.lt_succ_of_le (a.property.1 f32)
    · intro h j hj; fin_cases j
      · have hlt := h f30; change (a.val f30).val < (if m0 then e f30 else 10) at hlt; rw [if_pos (hb0.mp hj)] at hlt
        simp only [↓reduceIte]; rintro (hbad | ⟨_, hle⟩); exact absurd hbad (by decide); exact not_le_of_gt hlt hle
      · have hlt := h f31; change (a.val f31).val < (if m1 then e f31 else 15) at hlt; rw [if_pos (hb1.mp hj)] at hlt
        simp only [↓reduceIte]; rintro (hbad | ⟨_, hle⟩); exact absurd hbad (by decide); exact not_le_of_gt hlt hle
      · have hlt := h f32; change (a.val f32).val < (if m2 then e f32 else 20) at hlt; rw [if_pos (hb2.mp hj)] at hlt
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
        rintro (⟨_, hle⟩ | ⟨_, hbad, _⟩); exact not_le_of_gt hlt hle; exact absurd hbad (by decide)
  have h1 : (∑ a ∈ Finset.univ.filter (fun a : ValidCW shapeL => P 1 a), W a) =
      if m1 then 0 else getGrid3 pfGridLLit (if m0 then e f30 else 10) (if m2 && (e f32 == 0) then 14 else 15) 20 := by
    by_cases hm1 : m1 = true
    · rw [if_pos hm1]
      have hemp : Finset.univ.filter (fun a : ValidCW shapeL => P 1 a) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha; exact (Finset.mem_filter.mp ha).2 f31 (hb1.mpr hm1) (Or.inl (show (1 : Fin 4).val = (⟨0, by decide⟩ : Fin 4).val ^^^ 1 by decide))
      rw [hemp, Finset.sum_empty]
    · rw [if_neg hm1, ← wsum_boundedCW_eq_pfGrid3L W hW (by split_ifs <;> omega) (by split_ifs <;> omega) le_rfl]
      refine Finset.sum_congr ?_ (fun _ _ => rfl); ext a
      simp only [boundedCW, Finset.mem_filter, Finset.mem_univ, true_and, P, priorMeetsLGT]
      constructor
      · intro h j; fin_cases j
        · change (a.val f30).val < (if m0 then e f30 else 10); split_ifs with hm
          · have := h f30 (hb0.mpr hm); simp only [↓reduceIte] at this
            have : ¬ (e f30 ≤ (a.val f30).val) := fun hle => this (Or.inr ⟨rfl, hle⟩); omega
          · exact Nat.lt_succ_of_le (a.property.1 f30)
        · change (a.val f31).val < (if m2 && (e f32 == 0) then 14 else 15); split_ifs with hm
          · simp only [Bool.and_eq_true, beq_iff_eq] at hm
            have := h f32 (hb2.mpr hm.1); simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one] at this
            have hne : (a.val f31).val ≠ 14 := fun heq => this (Or.inr ⟨hm.2, show (1 : Fin 4).val = (⟨0, by decide⟩ : Fin 4).val ^^^ 1 by decide, heq⟩)
            have hle := a.property.1 f31; change (a.val f31).val ≤ 14 at hle; omega
          · exact Nat.lt_succ_of_le (a.property.1 f31)
        · exact Nat.lt_succ_of_le (a.property.1 f32)
      · intro h j hj; fin_cases j
        · have hlt := h f30; change (a.val f30).val < (if m0 then e f30 else 10) at hlt; rw [if_pos (hb0.mp hj)] at hlt
          simp only [↓reduceIte]; rintro (hbad | ⟨_, hle⟩); exact absurd hbad (by decide); exact not_le_of_gt hlt hle
        · exact absurd (hb1.mp hj) hm1
        · have hlt := h f31; change (a.val f31).val < (if m2 && (e f32 == 0) then 14 else 15) at hlt
          simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
          rintro (⟨hbad, _⟩ | ⟨he0, _, ha16⟩)
          · exact absurd hbad (by decide)
          · have he0' : e f32 = 0 := he0
            rw [if_pos (by simp [hb2.mp hj, he0'])] at hlt
            have ha16' : (a.val f31).val = 14 := ha16
            omega
  have hWtot : ∑ a : ValidCW shapeL, W a = BGS_NL := by
    rw [wsumL_total OccLocalWCutL.wtL rowL_len W hW, rowL_sum]
  have h23 (r : Fin 4) (hr : r.val = 2 ∨ r.val = 3) :
      (∑ a ∈ Finset.univ.filter (fun a : ValidCW shapeL => P r a), W a) = if m0 then 0 else BGS_NL := by
    have hr_opp : r.val / 2 = 1 := by omega
    have hr_ne0 : r.val ≠ 0 := by omega
    have hr_ne1 : r.val ≠ 1 := by omega
    by_cases hm0 : m0 = true
    · rw [if_pos hm0]
      have hemp : Finset.univ.filter (fun a : ValidCW shapeL => P r a) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha; exact (Finset.mem_filter.mp ha).2 f30 (hb0.mpr hm0) (Or.inl hr_opp)
      rw [hemp, Finset.sum_empty]
    · rw [if_neg hm0]
      have hall : Finset.univ.filter (fun a : ValidCW shapeL => P r a) = Finset.univ := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, P, priorMeetsLGT]
        intro j hj; fin_cases j
        · exact absurd (hb0.mp hj) hm0
        · simp only [↓reduceIte]; rintro (h1 | ⟨h2, _⟩); exact hr_ne1 h1; exact hr_ne0 h2
        · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
          rintro (⟨h1, _⟩ | ⟨_, h2, _⟩); exact hr_ne0 h1; exact hr_ne1 h2
      rw [hall, hWtot]
  rw [h0, h1, h23 2 (Or.inl rfl), h23 3 (Or.inr rfl)]
  unfold cntLGT1 getGrid3; dsimp only [m0, m1, m2]
  by_cases hm0 : ((mask &&& 1) != 0) = true <;> simp only [hm0, ↓reduceIte, Bool.false_eq_true] <;> try ring

private theorem card_allMiss_lgt0HalfR (W : ValidCW shapeL → ℕ)
    (hW : ∀ w, W w = OccLocalWCutL.wtL.getD (enumCWL.idxOf (digOfL w)) 0)
    {R : Type*} [Fintype R] (word : R → ValidCW shapeL) (hword : ∀ a, mult word a = W a)
    (w : ValidCW shapeL) (mask : Nat) :
    (Finset.univ.filter fun p : {r : Fin 4 // r.val = 0 ∨ r.val = 1} × R =>
      ∀ j ∈ finsetOfMask (n := 3) mask,
        ¬ priorMeetsLGT ⟨0, by decide⟩ (fun k => (w.val k).val) p.1.val (fun k => ((word p.2).val k).val) j).card =
    cntLGT1_half pfGridLLit mask (w.val f30).val (w.val f31).val (w.val f32).val := by
  let P (r : Fin 4) (a : ValidCW shapeL) : Prop :=
    ∀ j ∈ finsetOfMask (n := 3) mask,
      ¬ priorMeetsLGT ⟨0, by decide⟩ (fun k => (w.val k).val) r (fun k => (a.val k).val) j
  have htot := card_allMiss_lgt0VecR W hW word hword (fun k => (w.val k).val) (w.property.1 f30) (w.property.1 f31) (w.property.1 f32) mask
  have hall_eq : (allMiss (fun (p : Fin 4 × R) (j : Fin 3) =>
      priorMeetsLGT ⟨0, by decide⟩ (fun k => (w.val k).val) p.1 (fun k => ((word p.2).val k).val) j) (finsetOfMask mask)).card =
      (Finset.univ.filter fun p : Fin 4 × R => P p.1 (word p.2)).card :=
    congrArg Finset.card (by ext p; simp [mem_allMiss, P])
  rw [hall_eq] at htot
  have hpart : (Finset.univ.filter fun p : Fin 4 × R => P p.1 (word p.2)).card =
      (Finset.univ.filter fun p : {r : Fin 4 // r.val = 0 ∨ r.val = 1} × R => P p.1.val (word p.2)).card +
      (Finset.univ.filter fun p : {r : Fin 4 // r.val = 2 ∨ r.val = 3} × R => P p.1.val (word p.2)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_four]
    have hlo : (Finset.univ.filter fun p : {r : Fin 4 // r.val = 0 ∨ r.val = 1} × R => P p.1.val (word p.2)).card =
        (∑ a : R, if P 0 (word a) then 1 else 0) + (∑ a : R, if P 1 (word a) then 1 else 0) := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      let e : Fin 2 ≃ {r : Fin 4 // r.val = 0 ∨ r.val = 1} :=
        { toFun := fun i => if i.val = 0 then ⟨0, Or.inl rfl⟩ else ⟨1, Or.inr rfl⟩
          invFun := fun r => ⟨r.val.val, by rcases r.property with h | h <;> omega⟩
          left_inv := fun i => by fin_cases i <;> rfl
          right_inv := fun ⟨r, hr⟩ => by rcases hr with h | h <;> apply Subtype.ext <;> apply Fin.ext <;> simp [h] }
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fin.sum_univ_two]; rfl
    have hhi : (Finset.univ.filter fun p : {r : Fin 4 // r.val = 2 ∨ r.val = 3} × R => P p.1.val (word p.2)).card =
        (∑ a : R, if P 2 (word a) then 1 else 0) + (∑ a : R, if P 3 (word a) then 1 else 0) := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      let e : Fin 2 ≃ {r : Fin 4 // r.val = 2 ∨ r.val = 3} :=
        { toFun := fun i => if i.val = 0 then ⟨2, Or.inl rfl⟩ else ⟨3, Or.inr rfl⟩
          invFun := fun r => ⟨r.val.val - 2, by rcases r.property with h | h <;> omega⟩
          left_inv := fun i => by fin_cases i <;> rfl
          right_inv := fun ⟨r, hr⟩ => by rcases hr with h | h <;> apply Subtype.ext <;> apply Fin.ext <;> simp [h] }
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fin.sum_univ_two]; rfl
    rw [hlo, hhi]; ring
  have hRcard : Fintype.card R = BGS_NL := by
    rw [card_eq_sum_mult word, funext hword, wsumL_total OccLocalWCutL.wtL rowL_len W hW, rowL_sum]
  have hhi_val : (Finset.univ.filter fun p : {r : Fin 4 // r.val = 2 ∨ r.val = 3} × R => P p.1.val (word p.2)).card =
      if ((mask &&& 1) != 0) then 0 else 2 * BGS_NL := by
    have hcardR2 : Fintype.card {r : Fin 4 // r.val = 2 ∨ r.val = 3} = 2 := by decide
    by_cases hm0 : ((mask &&& 1) != 0) = true
    · rw [if_pos hm0, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro ⟨⟨r, hr⟩, a⟩ ha
      exact (Finset.mem_filter.mp ha).2 f30 ((mem_finsetOfMask mask f30).mpr hm0) (Or.inl (show r.val / 2 = 1 by omega))
    · rw [if_neg hm0]
      have hall : (Finset.univ.filter fun p : {r : Fin 4 // r.val = 2 ∨ r.val = 3} × R => P p.1.val (word p.2)) = Finset.univ := by
        ext ⟨⟨r, hr⟩, a⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, P, priorMeetsLGT]
        intro j hj; fin_cases j
        · exact absurd ((mem_finsetOfMask mask f30).mp hj) hm0
        · simp only [↓reduceIte]; rintro (h1 | ⟨h2, _⟩)
          · change r.val = 1 at h1; omega
          · omega
        · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
          rintro (⟨h1, _⟩ | ⟨_, h2, _⟩)
          · omega
          · change r.val = 1 at h2; omega
      rw [hall, Finset.card_univ, Fintype.card_prod, hcardR2, hRcard]
  have hrel : cntLGT1 pfGridLLit mask (w.val f30).val (w.val f31).val (w.val f32).val =
      cntLGT1_half pfGridLLit mask (w.val f30).val (w.val f31).val (w.val f32).val +
      (if ((mask &&& 1) != 0) then 0 else 2 * BGS_NL) := by
    unfold cntLGT1 cntLGT1_half; rfl
  rw [hpart, hhi_val, hrel] at htot
  exact Nat.add_right_cancel htot

private theorem sumGrid3LGT_spec (pfL : List (List (List Nat))) (wt : List (List (List Nat)))
    (D0 D1 D2 : Nat) (hwt : reg3 D0 D1 D2 wt = true) {idx : Nat} (hidx : idx < 6) :
    listGet (0 : Int) (sumGrid3LGT pfL wt) idx =
      ∑ e0 ∈ Finset.range D0, ∑ e1 ∈ Finset.range D1, ∑ e2 ∈ Finset.range D2,
        ∑ mk ∈ Finset.range 8,
          (if (((mk &&& 1) + ((mk >>> 1) &&& 1) + ((mk >>> 2) &&& 1)) % 2 = 1) then (-1 : Int) else 1) *
          (((getGrid3 wt e0 e1 e2 * (cntLGT1 pfL mk e0 e1 e2) ^ (idx + 1) : Nat) : Int)) := by
  have hgo2 : ∀ (e0 e1 e2 : Nat) (ws : List Nat) (acc : List Int), acc.length = 6 →
      (sumGrid3LGT.go2 pfL e0 e1 e2 ws acc).length = 6 ∧
      listGet (0 : Int) (sumGrid3LGT.go2 pfL e0 e1 e2 ws acc) idx =
        listGet 0 acc idx +
          ∑ i2 ∈ Finset.range ws.length, ∑ mk ∈ Finset.range 8,
            (if (((mk &&& 1) + ((mk >>> 1) &&& 1) + ((mk >>> 2) &&& 1)) % 2 = 1) then (-1 : Int) else 1) *
            (((listGetN ws i2 * (cntLGT1 pfL mk e0 e1 (e2 + i2)) ^ (idx + 1) : Nat) : Int)) := by
    intro e0 e1 e2 ws; induction ws generalizing e2 with
    | nil => intro acc hacc; simp [sumGrid3LGT.go2, hacc]
    | cons w ws ih =>
      intro acc hacc
      let step (a : List Int) (mk : Nat) : List Int :=
        let pop := (mk &&& 1) + ((mk >>> 1) &&& 1) + ((mk >>> 2) &&& 1)
        let sg : Int := if pop % 2 = 1 then -1 else 1
        zipWithIN (fun x p => x + sg * ((w * p : Nat) : Int)) a (pows1to6 (cntLGT1 pfL mk e0 e1 e2))
      have hfold : ∀ (n : Nat) (a0 : List Int), a0.length = 6 →
          ((List.range n).foldl step a0).length = 6 ∧
          listGet (0 : Int) ((List.range n).foldl step a0) idx =
            listGet 0 a0 idx + ∑ mk ∈ Finset.range n,
              (if (((mk &&& 1) + ((mk >>> 1) &&& 1) + ((mk >>> 2) &&& 1)) % 2 = 1) then (-1 : Int) else 1) *
              (((w * (cntLGT1 pfL mk e0 e1 e2) ^ (idx + 1) : Nat) : Int)) := by
        intro n; induction n with
        | zero => intro a0 ha0; simp [ha0]
        | succ n ihn =>
          intro a0 ha0
          have h1 := ihn a0 ha0
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          dsimp only [step]
          refine ⟨by rw [zipWithIN_length, h1.1]; rfl, ?_⟩
          rw [listGet_zipWithIN _ _ _ (by rw [h1.1]; exact hidx) (by simp [pows1to6]; exact hidx), h1.2, listGetN_pows1to6 _ hidx, Finset.sum_range_succ]
          ring
      let acc' := if w = 0 then acc else (List.range 8).foldl step acc
      have hacc' : acc'.length = 6 ∧ listGet (0 : Int) acc' idx =
          listGet 0 acc idx + ∑ mk ∈ Finset.range 8,
            (if (((mk &&& 1) + ((mk >>> 1) &&& 1) + ((mk >>> 2) &&& 1)) % 2 = 1) then (-1 : Int) else 1) *
            (((w * (cntLGT1 pfL mk e0 e1 e2) ^ (idx + 1) : Nat) : Int)) := by
        dsimp only [acc']; by_cases hw : w = 0
        · subst hw; simp [hacc]
        · rw [if_neg hw]; exact hfold 8 acc hacc
      have hih := ih (e2 + 1) acc' hacc'.1
      refine ⟨hih.1, ?_⟩
      change listGet 0 (sumGrid3LGT.go2 pfL e0 e1 (e2 + 1) ws acc') idx = _
      rw [hih.2, hacc'.2, List.length_cons, Finset.sum_range_succ' (n := ws.length)]
      have htail : ∑ x ∈ Finset.range ws.length, ∑ mk ∈ Finset.range 8,
          (if (((mk &&& 1) + ((mk >>> 1) &&& 1) + ((mk >>> 2) &&& 1)) % 2 = 1) then (-1 : Int) else 1) *
          (((listGetN ws x * (cntLGT1 pfL mk e0 e1 (e2 + 1 + x)) ^ (idx + 1) : Nat) : Int)) =
        ∑ x ∈ Finset.range ws.length, ∑ mk ∈ Finset.range 8,
          (if (((mk &&& 1) + ((mk >>> 1) &&& 1) + ((mk >>> 2) &&& 1)) % 2 = 1) then (-1 : Int) else 1) *
          (((listGetN (w :: ws) (x + 1) * (cntLGT1 pfL mk e0 e1 (e2 + (x + 1))) ^ (idx + 1) : Nat) : Int)) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun mk _ => ?_
        rw [show e2 + 1 + x = e2 + (x + 1) by omega]; rfl
      rw [htail]; simp only [listGetN, Nat.add_zero]; ring
  have hgo1 : ∀ (e0 e1 : Nat) (rs : List (List Nat)) (acc : List Int), acc.length = 6 →
      (∀ r ∈ rs, r.length = D2) →
      (sumGrid3LGT.go1 pfL e0 e1 rs acc).length = 6 ∧
      listGet (0 : Int) (sumGrid3LGT.go1 pfL e0 e1 rs acc) idx =
        listGet 0 acc idx +
          ∑ i1 ∈ Finset.range rs.length, ∑ e2 ∈ Finset.range D2, ∑ mk ∈ Finset.range 8,
            (if (((mk &&& 1) + ((mk >>> 1) &&& 1) + ((mk >>> 2) &&& 1)) % 2 = 1) then (-1 : Int) else 1) *
            (((listGetN (listGet [] rs i1) e2 * (cntLGT1 pfL mk e0 (e1 + i1) e2) ^ (idx + 1) : Nat) : Int)) := by
    intro e0 e1 rs; induction rs generalizing e1 with
    | nil => intro acc hacc _; simp [sumGrid3LGT.go1, hacc]
    | cons r rs ih =>
      intro acc hacc hrlen
      have hrD2 : r.length = D2 := hrlen r (List.mem_cons_self ..)
      have h2 := hgo2 e0 e1 0 r acc hacc
      have hih := ih (e1 + 1) (sumGrid3LGT.go2 pfL e0 e1 0 r acc) h2.1 (fun x hx => hrlen x (List.mem_cons_of_mem r hx))
      refine ⟨hih.1, ?_⟩
      change listGet 0 (sumGrid3LGT.go1 pfL e0 (e1 + 1) rs (sumGrid3LGT.go2 pfL e0 e1 0 r acc)) idx = _
      rw [hih.2, h2.2, hrD2, List.length_cons, Finset.sum_range_succ' (n := rs.length)]
      have htail : ∑ x ∈ Finset.range rs.length, ∑ e2 ∈ Finset.range D2, ∑ mk ∈ Finset.range 8,
          (if (((mk &&& 1) + ((mk >>> 1) &&& 1) + ((mk >>> 2) &&& 1)) % 2 = 1) then (-1 : Int) else 1) *
          (((listGetN (listGet [] rs x) e2 * (cntLGT1 pfL mk e0 (e1 + 1 + x) e2) ^ (idx + 1) : Nat) : Int)) =
        ∑ x ∈ Finset.range rs.length, ∑ e2 ∈ Finset.range D2, ∑ mk ∈ Finset.range 8,
          (if (((mk &&& 1) + ((mk >>> 1) &&& 1) + ((mk >>> 2) &&& 1)) % 2 = 1) then (-1 : Int) else 1) *
          (((listGetN (listGet [] (r :: rs) (x + 1)) e2 * (cntLGT1 pfL mk e0 (e1 + (x + 1)) e2) ^ (idx + 1) : Nat) : Int)) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e2 _ => Finset.sum_congr rfl fun mk _ => ?_
        rw [show e1 + 1 + x = e1 + (x + 1) by omega]; rfl
      rw [htail]; simp only [listGet, Nat.zero_add, Nat.add_zero]; ring
  have hgo0 : ∀ (e0 : Nat) (ss : List (List (List Nat))) (acc : List Int), acc.length = 6 →
      (∀ s ∈ ss, reg2 D1 D2 s = true) →
      (sumGrid3LGT.go0 pfL e0 ss acc).length = 6 ∧
      listGet (0 : Int) (sumGrid3LGT.go0 pfL e0 ss acc) idx =
        listGet 0 acc idx +
          ∑ i0 ∈ Finset.range ss.length, ∑ e1 ∈ Finset.range D1, ∑ e2 ∈ Finset.range D2, ∑ mk ∈ Finset.range 8,
            (if (((mk &&& 1) + ((mk >>> 1) &&& 1) + ((mk >>> 2) &&& 1)) % 2 = 1) then (-1 : Int) else 1) *
            (((getGrid3 ss i0 e1 e2 * (cntLGT1 pfL mk (e0 + i0) e1 e2) ^ (idx + 1) : Nat) : Int)) := by
    intro e0 ss; induction ss generalizing e0 with
    | nil => intro acc hacc _; simp [sumGrid3LGT.go0, hacc]
    | cons s ss ih =>
      intro acc hacc hslen
      have hsReg := (reg2_iff D1 D2 s).mp (hslen s (List.mem_cons_self ..))
      have h1 := hgo1 e0 0 s acc hacc (fun r hr => (reg1_iff D2 r).mp (hsReg.2 r hr))
      have hih := ih (e0 + 1) (sumGrid3LGT.go1 pfL e0 0 s acc) h1.1 (fun x hx => hslen x (List.mem_cons_of_mem s hx))
      refine ⟨hih.1, ?_⟩
      change listGet 0 (sumGrid3LGT.go0 pfL (e0 + 1) ss (sumGrid3LGT.go1 pfL e0 0 s acc)) idx = _
      rw [hih.2, h1.2, hsReg.1, List.length_cons, Finset.sum_range_succ' (n := ss.length)]
      have htail : ∑ x ∈ Finset.range ss.length, ∑ e1 ∈ Finset.range D1, ∑ e2 ∈ Finset.range D2, ∑ mk ∈ Finset.range 8,
          (if (((mk &&& 1) + ((mk >>> 1) &&& 1) + ((mk >>> 2) &&& 1)) % 2 = 1) then (-1 : Int) else 1) *
          (((getGrid3 ss x e1 e2 * (cntLGT1 pfL mk (e0 + 1 + x) e1 e2) ^ (idx + 1) : Nat) : Int)) =
        ∑ x ∈ Finset.range ss.length, ∑ e1 ∈ Finset.range D1, ∑ e2 ∈ Finset.range D2, ∑ mk ∈ Finset.range 8,
          (if (((mk &&& 1) + ((mk >>> 1) &&& 1) + ((mk >>> 2) &&& 1)) % 2 = 1) then (-1 : Int) else 1) *
          (((getGrid3 (s :: ss) (x + 1) e1 e2 * (cntLGT1 pfL mk (e0 + (x + 1)) e1 e2) ^ (idx + 1) : Nat) : Int)) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e1 _ =>
          Finset.sum_congr rfl fun e2 _ => Finset.sum_congr rfl fun mk _ => ?_
        rw [show e0 + 1 + x = e0 + (x + 1) by omega]; rfl
      rw [htail]; simp only [getGrid3, listGet, Nat.zero_add, Nat.add_zero]; ring
  have hwt' := (reg3_iff D0 D1 D2 wt).mp hwt
  have hres := (hgo0 0 wt [0, 0, 0, 0, 0, 0] rfl hwt'.2).2
  have hz0 : listGet (0 : Int) [0, 0, 0, 0, 0, 0] idx = 0 := by interval_cases idx <;> rfl
  unfold sumGrid3LGT
  rw [hres, hz0, zero_add, hwt'.1]
  simp only [Nat.zero_add]

private theorem pop3_eq_foldl (mk : Nat) :
    (mk &&& 1) + ((mk >>> 1) &&& 1) + ((mk >>> 2) &&& 1) =
    (List.range 3).foldl (fun c i => c + ((mk >>> i) &&& 1)) 0 := by
  simp [List.range_succ]

private theorem sum_powerset_sum3 {M : Type*} [AddCommMonoid M] (f : Finset (Fin 3) → Finset (Fin 3) → M) :
    ∑ S ∈ (Finset.univ : Finset (Fin 3 ⊕ Fin 3)).powerset,
      f (Finset.univ.filter fun j => Sum.inl j ∈ S) (Finset.univ.filter fun j => Sum.inr j ∈ S) =
    ∑ mk1 ∈ Finset.range 8, ∑ mk2 ∈ Finset.range 8, f (finsetOfMask mk1) (finsetOfMask mk2) := by
  change _ = ∑ mk1 ∈ Finset.range (1 <<< 3), ∑ mk2 ∈ Finset.range (1 <<< 3), f (finsetOfMask mk1) (finsetOfMask mk2)
  rw [← sum_powerset_eq_range_mask 3 (Or.inl rfl) (fun S1 => ∑ mk2 ∈ Finset.range (1 <<< 3), f S1 (finsetOfMask mk2))]
  have h2 : ∀ S1 : Finset (Fin 3),
      ∑ mk2 ∈ Finset.range (1 <<< 3), f S1 (finsetOfMask mk2) =
      ∑ S2 ∈ (Finset.univ : Finset (Fin 3)).powerset, f S1 S2 := fun S1 =>
    (sum_powerset_eq_range_mask 3 (Or.inl rfl) (f S1)).symm
  simp_rw [h2]
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun S _ =>
    (Finset.univ.filter fun j => Sum.inl j ∈ S, Finset.univ.filter fun j => Sum.inr j ∈ S)) ?_ ?_ ?_ ?_
  · intro _ _; simp
  · intro S₁ _ S₂ _ h
    simp only [Prod.mk.injEq] at h
    ext x; cases x with
    | inl j =>
      have := congrArg (fun T => j ∈ T) h.1; simpa using this
    | inr j =>
      have := congrArg (fun T => j ∈ T) h.2; simpa using this
  · intro ⟨S1, S2⟩ _
    refine ⟨S1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ S2.map ⟨Sum.inr, Sum.inr_injective⟩, by simp, ?_⟩
    apply Prod.ext <;> (ext j; simp)
  · intro _ _; rfl

private theorem card_split_sum3 (S : Finset (Fin 3 ⊕ Fin 3)) :
    S.card = (Finset.univ.filter fun j : Fin 3 => Sum.inl j ∈ S).card +
             (Finset.univ.filter fun j : Fin 3 => Sum.inr j ∈ S).card := by
  let L := S.filter fun x => match x with | Sum.inl _ => true | Sum.inr _ => false
  let R := S.filter fun x => match x with | Sum.inl _ => false | Sum.inr _ => true
  have hpart : S = L ∪ R := by
    ext x; cases x <;> simp [L, R]
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]; intro x h1 h2; cases x <;> simp [L, R] at h1 h2
  have hL : L.card = (Finset.univ.filter fun j : Fin 3 => Sum.inl j ∈ S).card :=
    Finset.card_bij (fun j _ => Sum.inl j) (fun j hj => by simp [L, (Finset.mem_filter.mp hj).2])
      (fun _ _ _ _ h => Sum.inl.inj h) (fun x hx => by
        cases x with
        | inl j => exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).1⟩, rfl⟩
        | inr j => simp [L] at hx) |>.symm
  have hR : R.card = (Finset.univ.filter fun j : Fin 3 => Sum.inr j ∈ S).card :=
    Finset.card_bij (fun j _ => Sum.inr j) (fun j hj => by simp [R, (Finset.mem_filter.mp hj).2])
      (fun _ _ _ _ h => Sum.inr.inj h) (fun x hx => by
        cases x with
        | inl j => simp [R] at hx
        | inr j => exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).1⟩, rfl⟩) |>.symm
  conv_lhs => rw [hpart]
  rw [Finset.card_union_of_disjoint hdisj, hL, hR]

/-- Rank-form weighted pair coverage numerator for fixed `(l1, l2)` at `m = Fintype.card I`. -/
private noncomputable def lgtPairNumR (I : Type*) [Fintype I] {R : Type*} [Fintype R]
    (word : R → ValidCW shapeL) (l1 l2 : Fin 4) : Nat :=
  ∑ rp : R × R,
    (Finset.univ.filter fun p : I → Fin 4 × R =>
      (∀ j : Fin 3, ∃ i : I, priorMeetsLGT l1 (fun k => ((word rp.1).val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j) ∧
      (∀ j : Fin 3, ∃ i : I, priorMeetsLGT l2 (fun k => ((word rp.2).val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j)).card

private theorem lgtPairNumR_xor (I : Type*) [Fintype I] {R : Type*} [Fintype R]
    (word : R → ValidCW shapeL) (a l1 l2 : Fin 4) :
    lgtPairNumR I word (l1 ^^^ a) (l2 ^^^ a) = lgtPairNumR I word l1 l2 := by
  unfold lgtPairNumR
  refine Finset.sum_congr rfl fun rp _ => ?_
  refine Finset.card_bij (fun p _ i => ((p i).1 ^^^ a, (p i).2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨fun j => ?_, fun j => ?_⟩
    · obtain ⟨i, hi⟩ := hp.1 j; exact ⟨i, (priorMeetsLGT_xor a l1 ((p i).1 ^^^ a) _ _ j).mp (by simpa [fin4_xor_cancel] using hi)⟩
    · obtain ⟨i, hi⟩ := hp.2 j; exact ⟨i, (priorMeetsLGT_xor a l2 ((p i).1 ^^^ a) _ _ j).mp (by simpa [fin4_xor_cancel] using hi)⟩
  · intro p1 _ p2 _ h
    funext i; have hi := congrFun h i; simp only [Prod.mk.injEq] at hi
    refine Prod.ext ?_ hi.2
    rw [← fin4_xor_cancel a (p1 i).1, ← fin4_xor_cancel a (p2 i).1, hi.1]
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨fun i => ((q i).1 ^^^ a, (q i).2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · intro j; obtain ⟨i, hi⟩ := hq.1 j; exact ⟨i, (priorMeetsLGT_xor a l1 (q i).1 _ _ j).mpr hi⟩
    · intro j; obtain ⟨i, hi⟩ := hq.2 j; exact ⟨i, (priorMeetsLGT_xor a l2 (q i).1 _ _ j).mpr hi⟩
    · funext i; exact Prod.ext (fin4_xor_cancel a _) rfl

private theorem lgtPairNumR_03_eq_02 (I : Type*) [Fintype I] {R : Type*} [Fintype R]
    (word : R → ValidCW shapeL) :
    lgtPairNumR I word ⟨0, by decide⟩ ⟨3, by decide⟩ = lgtPairNumR I word ⟨0, by decide⟩ ⟨2, by decide⟩ := by
  unfold lgtPairNumR
  refine Finset.sum_congr rfl fun rp _ => ?_
  refine Finset.card_bij (fun p _ i => (swap23Fin4 (p i).1, (p i).2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨fun j => ?_, fun j => ?_⟩
    · obtain ⟨i, hi⟩ := hp.1 j
      exact ⟨i, (priorMeetsLGT_swap23 ⟨0, by decide⟩ (p i).1 (Or.inl rfl) _ _ j).mpr hi⟩
    · obtain ⟨i, hi⟩ := hp.2 j
      have hs : swap23Fin4 ⟨2, by decide⟩ = ⟨3, by decide⟩ := rfl
      rw [← hs] at hi
      exact ⟨i, (priorMeetsLGT_swap23 ⟨2, by decide⟩ (swap23Fin4 (p i).1) (Or.inr rfl) _ _ j).mp
        (by simpa [swap23Fin4_invol] using hi)⟩
  · intro p1 _ p2 _ h
    funext i; have hi := congrFun h i; simp only [Prod.mk.injEq] at hi
    exact Prod.ext (by rw [← swap23Fin4_invol (p1 i).1, ← swap23Fin4_invol (p2 i).1, hi.1]) hi.2
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨fun i => (swap23Fin4 (q i).1, (q i).2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · intro j; obtain ⟨i, hi⟩ := hq.1 j
      exact ⟨i, (priorMeetsLGT_swap23 ⟨0, by decide⟩ (q i).1 (Or.inl rfl) _ _ j).mpr hi⟩
    · intro j; obtain ⟨i, hi⟩ := hq.2 j
      exact ⟨i, (priorMeetsLGT_swap23 ⟨2, by decide⟩ (q i).1 (Or.inr rfl) _ _ j).mpr hi⟩
    · funext i; exact Prod.ext (swap23Fin4_invol _) rfl

private theorem lgtPairNumR_00_eq (W : ValidCW shapeL → ℕ)
    (hW : ∀ w, W w = OccLocalWCutL.wtL.getD (enumCWL.idxOf (digOfL w)) 0)
    {R : Type*} [Fintype R] (word : R → ValidCW shapeL) (hword : ∀ a, mult word a = W a)
    {I : Type*} [Fintype I] (h1 : 1 ≤ Fintype.card I) (h6 : Fintype.card I ≤ 6) :
    lgtPairNumR I word ⟨0, by decide⟩ ⟨0, by decide⟩ = tvL2NumL0.getD (Fintype.card I) 0 := by
  let m := Fintype.card I
  let eMax (wp : ValidCW shapeL × ValidCW shapeL) : Fin 3 → Nat :=
    fun k => max (wp.1.val k).val (wp.2.val k).val
  have hcast : (lgtPairNumR I word ⟨0, by decide⟩ ⟨0, by decide⟩ : Int) = (tvL2NumL0.getD m 0 : Int) := by
    unfold lgtPairNumR; rw [Nat.cast_sum]
    rw [sum_pair_comp_mult word (fun w1 w2 =>
      ((Finset.univ.filter fun p : I → Fin 4 × R =>
        (∀ j : Fin 3, ∃ i : I, priorMeetsLGT ⟨0, by decide⟩ (fun k => (w1.val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j) ∧
        (∀ j : Fin 3, ∃ i : I, priorMeetsLGT ⟨0, by decide⟩ (fun k => (w2.val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j)).card : Int))]
    have hterm (wp : ValidCW shapeL × ValidCW shapeL) :
        ((Finset.univ.filter fun p : I → Fin 4 × R =>
          (∀ j : Fin 3, ∃ i : I, priorMeetsLGT ⟨0, by decide⟩ (fun k => (wp.1.val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j) ∧
          (∀ j : Fin 3, ∃ i : I, priorMeetsLGT ⟨0, by decide⟩ (fun k => (wp.2.val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j)).card : Int) =
        ∑ mk ∈ Finset.range 8,
          (if (((mk &&& 1) + ((mk >>> 1) &&& 1) + ((mk >>> 2) &&& 1)) % 2 = 1) then (-1 : Int) else 1) *
          (((cntLGT1 pfGridLLit mk (eMax wp f30) (eMax wp f31) (eMax wp f32) ^ m : Nat) : Int)) := by
      have hset : (Finset.univ.filter fun p : I → Fin 4 × R =>
          (∀ j : Fin 3, ∃ i : I, priorMeetsLGT ⟨0, by decide⟩ (fun k => (wp.1.val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j) ∧
          (∀ j : Fin 3, ∃ i : I, priorMeetsLGT ⟨0, by decide⟩ (fun k => (wp.2.val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j)) =
        Finset.univ.filter fun p : I → Fin 4 × R =>
          ∀ j : Fin 3, ∃ i : I, priorMeetsLGT ⟨0, by decide⟩ (eMax wp) (p i).1 (fun k => ((word (p i).2).val k).val) j := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← forall_and]
        refine forall_congr' fun j => ?_
        rcases le_total (wp.1.val j).val (wp.2.val j).val with h12 | h21
        · have he : eMax wp j = (wp.2.val j).val := max_eq_right h12
          constructor
          · rintro ⟨_, i, hi⟩; exact ⟨i, priorMeetsLGT_anti _ _ _ _ _ j (le_of_eq he) hi⟩
          · rintro ⟨i, hi⟩
            have h2 := priorMeetsLGT_anti _ _ (fun k => (wp.2.val k).val) (eMax wp) _ j (le_of_eq he.symm) hi
            exact ⟨⟨i, priorMeetsLGT_anti _ _ _ _ _ j h12 h2⟩, ⟨i, h2⟩⟩
        · have he : eMax wp j = (wp.1.val j).val := max_eq_left h21
          constructor
          · rintro ⟨⟨i, hi⟩, _⟩; exact ⟨i, priorMeetsLGT_anti _ _ _ _ _ j (le_of_eq he) hi⟩
          · rintro ⟨i, hi⟩
            have h1' := priorMeetsLGT_anti _ _ (fun k => (wp.1.val k).val) (eMax wp) _ j (le_of_eq he.symm) hi
            exact ⟨⟨i, h1'⟩, ⟨i, priorMeetsLGT_anti _ _ _ _ _ j h21 h1'⟩⟩
      rw [hset]
      have hie : ((Finset.univ.filter fun p : I → Fin 4 × R =>
          ∀ j : Fin 3, ∃ i : I, priorMeetsLGT ⟨0, by decide⟩ (eMax wp) (p i).1 (fun k => ((word (p i).2).val k).val) j).card : Int) =
          ∑ S ∈ (Finset.univ : Finset (Fin 3)).powerset,
            (-1 : Int) ^ S.card * (((allMiss (fun (q : Fin 4 × R) (j : Fin 3) =>
              priorMeetsLGT ⟨0, by decide⟩ (eMax wp) q.1 (fun k => ((word q.2).val k).val) j) S).card ^ m : Nat) : Int) := by
        convert card_allEvents_eq_ie (I := I) (meets := fun (q : Fin 4 × R) (j : Fin 3) =>
          priorMeetsLGT ⟨0, by decide⟩ (eMax wp) q.1 (fun k => ((word q.2).val k).val) j) using 2
        congr 1; ext p; simp
      rw [hie, sum_powerset_eq_range_mask 3 (Or.inl rfl)]
      refine Finset.sum_congr rfl fun mk hmk => ?_
      have hmlt : mk < 8 := Finset.mem_range.mp hmk
      rw [finsetOfMask_card_eq_pop 3 (Or.inl rfl) mk hmlt, ← pop3_eq_foldl, ← neg_one_pow_eq_if]
      rw [card_allMiss_lgt0VecR W hW word hword (eMax wp)
        (max_le (wp.1.property.1 f30) (wp.2.property.1 f30))
        (max_le (wp.1.property.1 f31) (wp.2.property.1 f31))
        (max_le (wp.1.property.1 f32) (wp.2.property.1 f32)) mk]
    simp_rw [hword, nsmul_eq_mul, hterm]
    let key (wp : ValidCW shapeL × ValidCW shapeL) : Nat × Nat × Nat := (eMax wp f30, eMax wp f31, eMax wp f32)
    let box := Finset.range 10 ×ˢ Finset.range 15 ×ˢ Finset.range 20
    have hmaps : ∀ wp ∈ (Finset.univ : Finset (ValidCW shapeL × ValidCW shapeL)), key wp ∈ box := fun wp _ =>
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (max_le (wp.1.property.1 f30) (wp.2.property.1 f30))),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (max_le (wp.1.property.1 f31) (wp.2.property.1 f31))),
        Finset.mem_range.mpr (Nat.lt_succ_of_le (max_le (wp.1.property.1 f32) (wp.2.property.1 f32)))⟩⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]; dsimp only [box]; simp_rw [Finset.sum_product]
    have hfib : ∀ e0 ∈ Finset.range 10, ∀ e1 ∈ Finset.range 15, ∀ e2 ∈ Finset.range 20,
        (∑ wp ∈ Finset.univ.filter (fun p => key p = (e0, e1, e2)),
          ((W wp.1 * W wp.2 : Nat) : Int) *
            ∑ mk ∈ Finset.range 8,
              (if (((mk &&& 1) + ((mk >>> 1) &&& 1) + ((mk >>> 2) &&& 1)) % 2 = 1) then (-1 : Int) else 1) *
              (((cntLGT1 pfGridLLit mk (key wp).1 (key wp).2.1 (key wp).2.2 ^ m : Nat) : Int))) =
        ∑ mk ∈ Finset.range 8,
          (if (((mk &&& 1) + ((mk >>> 1) &&& 1) + ((mk >>> 2) &&& 1)) % 2 = 1) then (-1 : Int) else 1) *
          (((getGrid3 mtGridLLit e0 e1 e2 * (cntLGT1 pfGridLLit mk e0 e1 e2) ^ m : Nat) : Int)) := by
      intro e0 h0 e1 h1 e2 h2
      simp only [Finset.mem_range] at h0 h1 h2
      rw [Finset.sum_congr rfl (fun wp hwp => by rw [(Finset.mem_filter.mp hwp).2]),
          ← Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun mk _ => ?_
      have hmc : (∑ wp ∈ Finset.univ.filter (fun p => key p = (e0, e1, e2)), W wp.1 * W wp.2) =
          getGrid3 mtGridLLit e0 e1 e2 := by
        rw [getGrid3_mtGridL_eqW W hW (by omega) (by omega) (by omega)]
        unfold wMaxCount3L; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext wp; simp [key, eMax]
      rw [← Nat.cast_sum, hmc]; push_cast; ring
    rw [Finset.sum_congr rfl fun e0 h0 => Finset.sum_congr rfl fun e1 h1 => Finset.sum_congr rfl fun e2 h2 => hfib e0 h0 e1 h1 e2 h2]
    have hspec := sumGrid3LGT_spec pfGridLLit mtGridLLit 10 15 20 reg3_mtGridL (idx := m - 1) (by omega)
    rw [show m - 1 + 1 = m by omega] at hspec
    rw [← hspec, tvL2_l0_ok, listGet_map_range (0 : Int) 6 _ (by omega), show m - 1 + 1 = m by omega]
  exact_mod_cast hcast

private theorem lgtPairNumR_02_eq (W : ValidCW shapeL → ℕ)
    (hW : ∀ w, W w = OccLocalWCutL.wtL.getD (enumCWL.idxOf (digOfL w)) 0)
    {R : Type*} [Fintype R] (word : R → ValidCW shapeL) (hword : ∀ a, mult word a = W a)
    {I : Type*} [Fintype I] (h1 : 1 ≤ Fintype.card I) (h6 : Fintype.card I ≤ 6) :
    lgtPairNumR I word ⟨0, by decide⟩ ⟨2, by decide⟩ = tvL2NumL2.getD (Fintype.card I) 0 := by
  let m := Fintype.card I
  have hWtot : ∑ w : ValidCW shapeL, W w = BGS_NL := by
    rw [wsumL_total OccLocalWCutL.wtL rowL_len W hW, rowL_sum]
  have hWgrid : ∀ w : ValidCW shapeL,
      W w = getGrid3 wGridLWLit (w.val f30).val (w.val f31).val (w.val f32).val :=
    fun w => (hW w).trans (wtL_eq_grid w)
  have hcast : (lgtPairNumR I word ⟨0, by decide⟩ ⟨2, by decide⟩ : Int) = (tvL2NumL2.getD m 0 : Int) := by
    unfold lgtPairNumR; rw [Nat.cast_sum]
    rw [sum_pair_comp_mult word (fun w1 w2 =>
      ((Finset.univ.filter fun p : I → Fin 4 × R =>
        (∀ j : Fin 3, ∃ i : I, priorMeetsLGT ⟨0, by decide⟩ (fun k => (w1.val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j) ∧
        (∀ j : Fin 3, ∃ i : I, priorMeetsLGT ⟨2, by decide⟩ (fun k => (w2.val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j)).card : Int))]
    have hterm (wp : ValidCW shapeL × ValidCW shapeL) :
        ((Finset.univ.filter fun p : I → Fin 4 × R =>
          (∀ j : Fin 3, ∃ i : I, priorMeetsLGT ⟨0, by decide⟩ (fun k => (wp.1.val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j) ∧
          (∀ j : Fin 3, ∃ i : I, priorMeetsLGT ⟨2, by decide⟩ (fun k => (wp.2.val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j)).card : Int) =
        ∑ mk1 ∈ Finset.range 8, ∑ mk2 ∈ Finset.range 8,
          (if ((((mk1 &&& 1) + ((mk1 >>> 1) &&& 1) + ((mk1 >>> 2) &&& 1)) +
                ((mk2 &&& 1) + ((mk2 >>> 1) &&& 1) + ((mk2 >>> 2) &&& 1))) % 2 = 1) then (-1 : Int) else 1) *
          ((((if ((mk2 &&& 1) != 0) then 0 else cntLGT1_half pfGridLLit mk1 (wp.1.val f30).val (wp.1.val f31).val (wp.1.val f32).val) +
             (if ((mk1 &&& 1) != 0) then 0 else cntLGT1_half pfGridLLit mk2 (wp.2.val f30).val (wp.2.val f31).val (wp.2.val f32).val)) ^ m : Nat) : Int) := by
      let meets6 (q : Fin 4 × R) : Fin 3 ⊕ Fin 3 → Prop
        | Sum.inl j => priorMeetsLGT ⟨0, by decide⟩ (fun k => (wp.1.val k).val) q.1 (fun k => ((word q.2).val k).val) j
        | Sum.inr j => priorMeetsLGT ⟨2, by decide⟩ (fun k => (wp.2.val k).val) q.1 (fun k => ((word q.2).val k).val) j
      have hset : (Finset.univ.filter fun p : I → Fin 4 × R =>
          (∀ j : Fin 3, ∃ i : I, priorMeetsLGT ⟨0, by decide⟩ (fun k => (wp.1.val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j) ∧
          (∀ j : Fin 3, ∃ i : I, priorMeetsLGT ⟨2, by decide⟩ (fun k => (wp.2.val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j)) =
        Finset.univ.filter fun p : I → Fin 4 × R => ∀ k : Fin 3 ⊕ Fin 3, ∃ i : I, meets6 (p i) k := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sum.forall, meets6]
      rw [hset, card_allEvents_eq_ie]
      have hrew : ∀ S ∈ (Finset.univ : Finset (Fin 3 ⊕ Fin 3)).powerset,
          (-1 : Int) ^ S.card * (((allMiss meets6 S).card ^ m : Nat) : Int) =
          (-1 : Int) ^ ((Finset.univ.filter fun j => Sum.inl j ∈ S).card + (Finset.univ.filter fun j => Sum.inr j ∈ S).card) *
          (((Finset.univ.filter fun q : Fin 4 × R =>
              (∀ j ∈ (Finset.univ.filter fun j => Sum.inl j ∈ S), ¬ priorMeetsLGT ⟨0, by decide⟩ (fun k => (wp.1.val k).val) q.1 (fun k => ((word q.2).val k).val) j) ∧
              (∀ j ∈ (Finset.univ.filter fun j => Sum.inr j ∈ S), ¬ priorMeetsLGT ⟨2, by decide⟩ (fun k => (wp.2.val k).val) q.1 (fun k => ((word q.2).val k).val) j)).card ^ m : Nat) : Int) := by
        intro S _; rw [← card_split_sum3 S]
        refine congrArg (fun n => (-1 : Int) ^ _ * ((n ^ m : Nat) : Int)) (congrArg Finset.card ?_)
        ext q
        simp only [mem_allMiss, Finset.mem_filter, Finset.mem_univ, true_and, Sum.forall, meets6]
      rw [Finset.sum_congr rfl hrew,
        sum_powerset_sum3 (f := fun S1 S2 =>
          (-1 : Int) ^ (S1.card + S2.card) *
            (((Finset.univ.filter fun q : Fin 4 × R =>
              (∀ j ∈ S1, ¬ priorMeetsLGT ⟨0, by decide⟩ (fun k => (wp.1.val k).val) q.1 (fun k => ((word q.2).val k).val) j) ∧
              (∀ j ∈ S2, ¬ priorMeetsLGT ⟨2, by decide⟩ (fun k => (wp.2.val k).val) q.1 (fun k => ((word q.2).val k).val) j)).card ^ m : Nat) : Int))]
      refine Finset.sum_congr rfl fun mk1 hmk1 => Finset.sum_congr rfl fun mk2 hmk2 => ?_
      have h1lt : mk1 < 8 := Finset.mem_range.mp hmk1
      have h2lt : mk2 < 8 := Finset.mem_range.mp hmk2
      rw [finsetOfMask_card_eq_pop 3 (Or.inl rfl) mk1 h1lt, finsetOfMask_card_eq_pop 3 (Or.inl rfl) mk2 h2lt,
          ← pop3_eq_foldl, ← pop3_eq_foldl, ← neg_one_pow_eq_if]
      refine congrArg (fun n => _ * ((n ^ m : Nat) : Int)) ?_
      let P (q : Fin 4 × R) : Prop :=
        (∀ j ∈ finsetOfMask (n := 3) mk1, ¬ priorMeetsLGT ⟨0, by decide⟩ (fun k => (wp.1.val k).val) q.1 (fun k => ((word q.2).val k).val) j) ∧
        (∀ j ∈ finsetOfMask (n := 3) mk2, ¬ priorMeetsLGT ⟨2, by decide⟩ (fun k => (wp.2.val k).val) q.1 (fun k => ((word q.2).val k).val) j)
      have hsplit : (Finset.univ.filter P).card =
          (Finset.univ.filter fun q : {r : Fin 4 // r.val = 0 ∨ r.val = 1} × R => P (q.1.val, q.2)).card +
          (Finset.univ.filter fun q : {r : Fin 4 // r.val = 2 ∨ r.val = 3} × R => P (q.1.val, q.2)).card := by
        have hpart : (Finset.univ.filter P) =
            (Finset.univ.filter fun q : Fin 4 × R => P q ∧ (q.1.val = 0 ∨ q.1.val = 1)) ∪
            (Finset.univ.filter fun q : Fin 4 × R => P q ∧ (q.1.val = 2 ∨ q.1.val = 3)) := by
          ext ⟨r, a⟩; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun hp => ?_, fun h => h.elim And.left And.left⟩
          rcases (fin4_l0_cases r).1 with h | h | h | h
          · exact Or.inl ⟨hp, Or.inl h⟩
          · exact Or.inl ⟨hp, Or.inr h⟩
          · exact Or.inr ⟨hp, Or.inl h⟩
          · exact Or.inr ⟨hp, Or.inr h⟩
        have hdisj : Disjoint
            (Finset.univ.filter fun q : Fin 4 × R => P q ∧ (q.1.val = 0 ∨ q.1.val = 1))
            (Finset.univ.filter fun q : Fin 4 × R => P q ∧ (q.1.val = 2 ∨ q.1.val = 3)) := by
          rw [Finset.disjoint_left]; intro ⟨r, a⟩ h1 h2
          simp only [Finset.mem_filter] at h1 h2; omega
        rw [hpart, Finset.card_union_of_disjoint hdisj]
        refine congrArg₂ (· + ·) ?_ ?_
        · exact Finset.card_bij (fun q _ => (q.1.val, q.2))
            (fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2, q.1.property⟩)
            (fun q1 _ q2 _ h => by cases q1; cases q2; simp only [Prod.mk.injEq] at h; exact Prod.ext (Subtype.ext h.1) h.2)
            (fun q hq => ⟨(⟨q.1, (Finset.mem_filter.mp hq).2.2⟩, q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2.1⟩, rfl⟩) |>.symm
        · exact Finset.card_bij (fun q _ => (q.1.val, q.2))
            (fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2, q.1.property⟩)
            (fun q1 _ q2 _ h => by cases q1; cases q2; simp only [Prod.mk.injEq] at h; exact Prod.ext (Subtype.ext h.1) h.2)
            (fun q hq => ⟨(⟨q.1, (Finset.mem_filter.mp hq).2.2⟩, q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2.1⟩, rfl⟩) |>.symm
      rw [hsplit]
      have hlo : (Finset.univ.filter fun q : {r : Fin 4 // r.val = 0 ∨ r.val = 1} × R => P (q.1.val, q.2)).card =
          if ((mk2 &&& 1) != 0) then 0 else cntLGT1_half pfGridLLit mk1 (wp.1.val f30).val (wp.1.val f31).val (wp.1.val f32).val := by
        by_cases hy0 : ((mk2 &&& 1) != 0) = true
        · rw [if_pos hy0, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro ⟨⟨r, hr⟩, a⟩ hq
          exact (Finset.mem_filter.mp hq).2.2 f30 ((mem_finsetOfMask mk2 f30).mpr hy0) (Or.inl (show r.val / 2 = 0 by omega))
        · rw [if_neg hy0, ← card_allMiss_lgt0HalfR W hW word hword wp.1 mk1]
          refine congrArg Finset.card ?_; ext ⟨⟨r, hr⟩, a⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
          constructor
          · exact And.left
          · intro h1; refine ⟨h1, fun j hj => ?_⟩
            fin_cases j
            · exact absurd ((mem_finsetOfMask mk2 f30).mp hj) hy0
            · unfold priorMeetsLGT; simp only [↓reduceIte]; rintro (h1' | ⟨h2, _⟩)
              · change r.val = 3 at h1'; omega
              · omega
            · unfold priorMeetsLGT; simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
              rintro (⟨h1', _⟩ | ⟨_, h2, _⟩)
              · omega
              · change r.val = 3 at h2; omega
      have hhi : (Finset.univ.filter fun q : {r : Fin 4 // r.val = 2 ∨ r.val = 3} × R => P (q.1.val, q.2)).card =
          if ((mk1 &&& 1) != 0) then 0 else cntLGT1_half pfGridLLit mk2 (wp.2.val f30).val (wp.2.val f31).val (wp.2.val f32).val := by
        by_cases hx0 : ((mk1 &&& 1) != 0) = true
        · rw [if_pos hx0, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro ⟨⟨r, hr⟩, a⟩ hq
          exact (Finset.mem_filter.mp hq).2.1 f30 ((mem_finsetOfMask mk1 f30).mpr hx0) (Or.inl (show r.val / 2 = 1 by omega))
        · rw [if_neg hx0, ← card_allMiss_lgt0HalfR W hW word hword wp.2 mk2]
          refine Finset.card_bij (fun q _ => (⟨q.1.val ^^^ ⟨2, by decide⟩, fin4_xor2_lo q.1.val q.1.property⟩, q.2)) ?_ ?_ ?_
          · intro ⟨⟨r, hr⟩, a⟩ hq
            have hp := (Finset.mem_filter.mp hq).2.2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj hmeet => hp j hj ?_⟩
            have := (priorMeetsLGT_xor ⟨2, by decide⟩ ⟨2, by decide⟩ r (fun k => (wp.2.val k).val) (fun k => ((word a).val k).val) j).mp
            exact this hmeet
          · intro ⟨⟨r1, _⟩, a1⟩ _ ⟨⟨r2, _⟩, a2⟩ _ h
            simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
            have hr : r1 = r2 := by rw [← fin4_xor_cancel ⟨2, by decide⟩ r1, ← fin4_xor_cancel ⟨2, by decide⟩ r2, h.1]
            exact Prod.ext (Subtype.ext hr) h.2
          · intro ⟨⟨r, hr⟩, a⟩ hq
            have hp := (Finset.mem_filter.mp hq).2
            have hr2 := fin4_xor2_hi r hr
            refine ⟨(⟨r ^^^ ⟨2, by decide⟩, hr2⟩, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
              Prod.ext (Subtype.ext (fin4_xor_cancel ⟨2, by decide⟩ r)) rfl⟩
            · intro j hj; fin_cases j
              · exact absurd ((mem_finsetOfMask mk1 f30).mp hj) hx0
              · unfold priorMeetsLGT; simp only [↓reduceIte]; rintro (h1 | ⟨h2, _⟩)
                · change (r ^^^ ⟨2, by decide⟩).val = 1 at h1; omega
                · omega
              · unfold priorMeetsLGT; simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
                rintro (⟨h1, _⟩ | ⟨_, h2, _⟩)
                · omega
                · change (r ^^^ ⟨2, by decide⟩).val = 1 at h2; omega
            · intro j hj hmeet; refine hp j hj ?_
              have := (priorMeetsLGT_xor ⟨2, by decide⟩ ⟨2, by decide⟩ (r ^^^ ⟨2, by decide⟩) (fun k => (wp.2.val k).val) (fun k => ((word a).val k).val) j).mpr hmeet
              simpa [fin4_xor_cancel] using this
      rw [hlo, hhi]
    have hpush : (∑ wp : ValidCW shapeL × ValidCW shapeL,
        (mult word wp.1 * mult word wp.2) •
          ((Finset.univ.filter fun p : I → Fin 4 × R =>
            (∀ j : Fin 3, ∃ i : I, priorMeetsLGT ⟨0, by decide⟩ (fun k => (wp.1.val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j) ∧
            (∀ j : Fin 3, ∃ i : I, priorMeetsLGT ⟨2, by decide⟩ (fun k => (wp.2.val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j)).card : Int)) =
        ∑ mk1 ∈ Finset.range 8, ∑ mk2 ∈ Finset.range 8, ∑ wp : ValidCW shapeL × ValidCW shapeL,
          ((W wp.1 * W wp.2 : Nat) : Int) *
          ((if ((((mk1 &&& 1) + ((mk1 >>> 1) &&& 1) + ((mk1 >>> 2) &&& 1)) +
                ((mk2 &&& 1) + ((mk2 >>> 1) &&& 1) + ((mk2 >>> 2) &&& 1))) % 2 = 1) then (-1 : Int) else 1) *
          ((((if ((mk2 &&& 1) != 0) then 0 else cntLGT1_half pfGridLLit mk1 (wp.1.val f30).val (wp.1.val f31).val (wp.1.val f32).val) +
             (if ((mk1 &&& 1) != 0) then 0 else cntLGT1_half pfGridLLit mk2 (wp.2.val f30).val (wp.2.val f31).val (wp.2.val f32).val)) ^ m : Nat) : Int)) := by
      calc _ = ∑ wp : ValidCW shapeL × ValidCW shapeL,
            ∑ mk1 ∈ Finset.range 8, ∑ mk2 ∈ Finset.range 8,
              ((W wp.1 * W wp.2 : Nat) : Int) *
              ((if ((((mk1 &&& 1) + ((mk1 >>> 1) &&& 1) + ((mk1 >>> 2) &&& 1)) +
                    ((mk2 &&& 1) + ((mk2 >>> 1) &&& 1) + ((mk2 >>> 2) &&& 1))) % 2 = 1) then (-1 : Int) else 1) *
              ((((if ((mk2 &&& 1) != 0) then 0 else cntLGT1_half pfGridLLit mk1 (wp.1.val f30).val (wp.1.val f31).val (wp.1.val f32).val) +
                 (if ((mk1 &&& 1) != 0) then 0 else cntLGT1_half pfGridLLit mk2 (wp.2.val f30).val (wp.2.val f31).val (wp.2.val f32).val)) ^ m : Nat) : Int)) := by
            refine Finset.sum_congr rfl fun wp _ => ?_
            rw [hword, hword, nsmul_eq_mul, hterm wp, Finset.mul_sum]
            exact Finset.sum_congr rfl fun mk1 _ => Finset.mul_sum _ _ _
        _ = ∑ mk1 ∈ Finset.range 8, ∑ wp : ValidCW shapeL × ValidCW shapeL, ∑ mk2 ∈ Finset.range 8, _ := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun mk1 _ => Finset.sum_comm
    rw [hpush]
    -- Match `tvL2L2Fast pfGridLLit wGridLWLit` at index `m - 1`
    let sA : List (List Nat) := (List.range 8).map fun mk =>
      enumCWL3.foldl (fun acc w =>
        let wt := getGrid3 wGridLWLit w.1 w.2.1 w.2.2
        if wt = 0 then acc
        else addScaled7 wt (cntLGT1_half pfGridLLit mk w.1 w.2.1 w.2.2) acc) [0, 0, 0, 0, 0, 0, 0]
    have hsA_spec (mk : Nat) (hmk : mk < 8) (k : Nat) (hk : k < 7) :
        listGetN (listGet [] sA mk) k =
          ∑ w : ValidCW shapeL, W w * (cntLGT1_half pfGridLLit mk (w.val f30).val (w.val f31).val (w.val f32).val) ^ k := by
      have hrewW : (∑ w : ValidCW shapeL, W w * (cntLGT1_half pfGridLLit mk (w.val f30).val (w.val f31).val (w.val f32).val) ^ k) =
          ∑ w : ValidCW shapeL, getGrid3 wGridLWLit (w.val f30).val (w.val f31).val (w.val f32).val *
            (cntLGT1_half pfGridLLit mk (w.val f30).val (w.val f31).val (w.val f32).val) ^ k :=
        Finset.sum_congr rfl fun w _ => by rw [hWgrid w]
      rw [hrewW, sum_validCWL_eq_enumCWL3 (fun w => getGrid3 wGridLWLit w.1 w.2.1 w.2.2 * (cntLGT1_half pfGridLLit mk w.1 w.2.1 w.2.2) ^ k)]
      dsimp only [sA]; rw [listGet_map_range [] 8 _ hmk]
      have hfold : ∀ (ws : List (Nat × Nat × Nat)) (acc : List Nat), acc.length = 7 →
          (ws.foldl (fun a w =>
            let wt := getGrid3 wGridLWLit w.1 w.2.1 w.2.2
            if wt = 0 then a else addScaled7 wt (cntLGT1_half pfGridLLit mk w.1 w.2.1 w.2.2) a) acc).length = 7 ∧
          listGetN (ws.foldl (fun a w =>
            let wt := getGrid3 wGridLWLit w.1 w.2.1 w.2.2
            if wt = 0 then a else addScaled7 wt (cntLGT1_half pfGridLLit mk w.1 w.2.1 w.2.2) a) acc) k =
            listGetN acc k + (ws.map fun w => getGrid3 wGridLWLit w.1 w.2.1 w.2.2 * (cntLGT1_half pfGridLLit mk w.1 w.2.1 w.2.2) ^ k).sum := by
        intro ws; induction ws with
        | nil => intro acc hacc; simp [hacc]
        | cons w ws ih =>
          intro acc hacc
          set wt := getGrid3 wGridLWLit w.1 w.2.1 w.2.2
          have hstep : (if wt = 0 then acc else addScaled7 wt (cntLGT1_half pfGridLLit mk w.1 w.2.1 w.2.2) acc).length = 7 ∧
              listGetN (if wt = 0 then acc else addScaled7 wt (cntLGT1_half pfGridLLit mk w.1 w.2.1 w.2.2) acc) k =
                listGetN acc k + wt * (cntLGT1_half pfGridLLit mk w.1 w.2.1 w.2.2) ^ k := by
            by_cases hwt : wt = 0
            · simp [hwt, hacc]
            · rw [if_neg hwt]
              have hsc := addScaled7_spec wt (cntLGT1_half pfGridLLit mk w.1 w.2.1 w.2.2) acc hacc
              exact ⟨hsc.1, hsc.2 k hk⟩
          have hih := ih (if wt = 0 then acc else addScaled7 wt (cntLGT1_half pfGridLLit mk w.1 w.2.1 w.2.2) acc) hstep.1
          refine ⟨hih.1, ?_⟩
          rw [List.foldl_cons, List.map_cons, List.sum_cons]
          have h1 := hih.2
          have h2 := hstep.2
          dsimp only at h1 ⊢
          rw [h1, h2]; dsimp only [wt]; omega
      have hr := (hfold enumCWL3 [0, 0, 0, 0, 0, 0, 0] rfl).2
      have hz0 : listGetN [0, 0, 0, 0, 0, 0, 0] k = 0 := by interval_cases k <;> rfl
      rw [hr, hz0, Nat.zero_add]
    have hfast : listGet (0 : Int) (tvL2L2Fast pfGridLLit wGridLWLit) (m - 1) =
        ∑ mk1 ∈ Finset.range 8, ∑ mk2 ∈ Finset.range 8,
          (if ((((mk1 &&& 1) + ((mk1 >>> 1) &&& 1) + ((mk1 >>> 2) &&& 1)) +
                ((mk2 &&& 1) + ((mk2 >>> 1) &&& 1) + ((mk2 >>> 2) &&& 1))) % 2 = 1) then (-1 : Int) else 1) *
          ((∑ wp : ValidCW shapeL × ValidCW shapeL,
            W wp.1 * W wp.2 *
            ((if ((mk2 &&& 1) != 0) then 0 else cntLGT1_half pfGridLLit mk1 (wp.1.val f30).val (wp.1.val f31).val (wp.1.val f32).val) +
             (if ((mk1 &&& 1) != 0) then 0 else cntLGT1_half pfGridLLit mk2 (wp.2.val f30).val (wp.2.val f31).val (wp.2.val f32).val)) ^ m : Nat) : Int) := by
      let cellVal (tbl : List (List Nat)) (mk1 mk2 idx : Nat) : Nat :=
        let x0 := (mk1 &&& 1) != 0; let y0 := (mk2 &&& 1) != 0
        let r1 := listGet [] tbl mk1; let r2 := listGet [] tbl mk2
        let m' := idx + 1
        if x0 && y0 then 0
        else if y0 then BGS_NL * listGetN r2 m'
        else if x0 then listGetN r1 m' * BGS_NL
        else ((List.range (m' + 1)).map fun k => chooseSmall m' k * listGetN r1 k * listGetN r2 (m' - k)).sum
      let step2 (tbl : List (List Nat)) (mk1 : Nat) (acc2 : List Int) (mk2 : Nat) : List Int :=
        let p1 := (mk1 &&& 1) + ((mk1 >>> 1) &&& 1) + ((mk1 >>> 2) &&& 1)
        let p2 := (mk2 &&& 1) + ((mk2 >>> 1) &&& 1) + ((mk2 >>> 2) &&& 1)
        let sg : Int := if (p1 + p2) % 2 = 1 then -1 else 1
        zipWithIN (fun x v => x + sg * (v : Int)) acc2 ((List.range 6).map (cellVal tbl mk1 mk2))
      have hfold2 : ∀ (tbl : List (List Nat)) (mk1 n : Nat) (acc : List Int), acc.length = 6 →
          ((List.range n).foldl (step2 tbl mk1) acc).length = 6 ∧
          listGet (0 : Int) ((List.range n).foldl (step2 tbl mk1) acc) (m - 1) =
            listGet 0 acc (m - 1) + ∑ mk2 ∈ Finset.range n,
              (if ((((mk1 &&& 1) + ((mk1 >>> 1) &&& 1) + ((mk1 >>> 2) &&& 1)) +
                    ((mk2 &&& 1) + ((mk2 >>> 1) &&& 1) + ((mk2 >>> 2) &&& 1))) % 2 = 1) then (-1 : Int) else 1) *
              (cellVal tbl mk1 mk2 (m - 1) : Int) := by
        intro tbl mk1 n; induction n with
        | zero => intro acc hacc; simp [hacc]
        | succ n ih =>
          intro acc hacc
          have h1 := ih acc hacc
          rw [List.range_succ (n := n), List.foldl_append, List.foldl_cons, List.foldl_nil]
          refine ⟨by dsimp only [step2]; rw [zipWithIN_length, h1.1, List.length_map, List.length_range]; rfl, ?_⟩
          dsimp only [step2]
          rw [listGet_zipWithIN _ _ _ (by rw [h1.1]; omega) (by rw [List.length_map, List.length_range]; omega),
              listGetN_map_range 6 _ (by omega), h1.2, Finset.sum_range_succ (n := n)]; ring
      have hfold1 : ∀ (tbl : List (List Nat)) (n : Nat) (acc : List Int), acc.length = 6 →
          ((List.range n).foldl (fun a1 mk1 => (List.range 8).foldl (step2 tbl mk1) a1) acc).length = 6 ∧
          listGet (0 : Int) ((List.range n).foldl (fun a1 mk1 => (List.range 8).foldl (step2 tbl mk1) a1) acc) (m - 1) =
            listGet 0 acc (m - 1) + ∑ mk1 ∈ Finset.range n, ∑ mk2 ∈ Finset.range 8,
              (if ((((mk1 &&& 1) + ((mk1 >>> 1) &&& 1) + ((mk1 >>> 2) &&& 1)) +
                    ((mk2 &&& 1) + ((mk2 >>> 1) &&& 1) + ((mk2 >>> 2) &&& 1))) % 2 = 1) then (-1 : Int) else 1) *
              (cellVal tbl mk1 mk2 (m - 1) : Int) := by
        intro tbl n; induction n with
        | zero => intro acc hacc; simp [hacc]
        | succ n ih =>
          intro acc hacc
          have h1 := ih acc hacc
          rw [List.range_succ (n := n), List.foldl_append, List.foldl_cons, List.foldl_nil]
          have h2 := hfold2 tbl n 8 _ h1.1
          refine ⟨h2.1, ?_⟩
          rw [h2.2, h1.2, Finset.sum_range_succ (n := n)]; ring
      have hres := (hfold1 sA 8 [0, 0, 0, 0, 0, 0] rfl).2
      have hz0 : listGet (0 : Int) [0, 0, 0, 0, 0, 0] (m - 1) = 0 := by
        obtain ⟨k, hk⟩ : ∃ k, m - 1 = k := ⟨m - 1, rfl⟩
        rw [hk]
        have hk6 : k < 6 := by omega
        interval_cases k <;> rfl
      have htv_eq_gen : ∀ (pfL wGL : List (List (List Nat))),
          tvL2L2Fast pfL wGL =
            (List.range 8).foldl (fun a1 mk1 => (List.range 8).foldl (step2
              ((List.range 8).map fun mk => enumCWL3.foldl (fun acc w =>
                let wt := getGrid3 wGL w.1 w.2.1 w.2.2
                if wt = 0 then acc else addScaled7 wt (cntLGT1_half pfL mk w.1 w.2.1 w.2.2) acc) [0, 0, 0, 0, 0, 0, 0]) mk1) a1)
              [0, 0, 0, 0, 0, 0] := fun _ _ => rfl
      rw [htv_eq_gen pfGridLLit wGridLWLit]
      change listGet (0 : Int) ((List.range 8).foldl (fun a1 mk1 => (List.range 8).foldl (step2 sA mk1) a1) [0, 0, 0, 0, 0, 0]) (m - 1) = _
      rw [hres, hz0, zero_add]
      refine Finset.sum_congr rfl fun mk1 hmk1 => Finset.sum_congr rfl fun mk2 hmk2 => ?_
      refine congrArg (fun x : Nat =>
        (if ((((mk1 &&& 1) + ((mk1 >>> 1) &&& 1) + ((mk1 >>> 2) &&& 1)) +
              ((mk2 &&& 1) + ((mk2 >>> 1) &&& 1) + ((mk2 >>> 2) &&& 1))) % 2 = 1) then (-1 : Int) else 1) * (x : Int)) ?_
      have h1lt : mk1 < 8 := Finset.mem_range.mp hmk1
      have h2lt : mk2 < 8 := Finset.mem_range.mp hmk2
      dsimp only [cellVal]
      rw [show m - 1 + 1 = m by omega, Fintype.sum_prod_type]
      by_cases hx0 : ((mk1 &&& 1) != 0) = true <;> by_cases hy0 : ((mk2 &&& 1) != 0) = true
      · simp only [hx0, hy0, Bool.and_self, ↓reduceIte, Nat.add_zero, zero_pow (by omega : m ≠ 0), mul_zero, Finset.sum_const_zero]
      · simp only [hx0, hy0, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [hsA_spec mk1 h1lt m (by omega), ← hWtot, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w1 _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w2 _ => by ring
      · simp only [hx0, hy0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        rw [hsA_spec mk2 h2lt m (by omega), ← hWtot, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w1 _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w2 _ => by ring
      · simp only [hx0, hy0, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
        have hlist : ((List.range (m + 1)).map fun k => chooseSmall m k * listGetN (listGet [] sA mk1) k * listGetN (listGet [] sA mk2) (m - k)).sum =
            ∑ k ∈ Finset.range (m + 1), m.choose k * listGetN (listGet [] sA mk1) k * listGetN (listGet [] sA mk2) (m - k) := by
          have hgen : ∀ n (f : Nat → Nat), ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
            intro n f; induction n with | zero => rfl | succ n ih => rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, Finset.sum_range_succ, ih]
          rw [hgen]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [chooseSmall_eq m k h6 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
        rw [hlist]
        have hterm_pow : ∀ (w1 w2 : ValidCW shapeL),
            W w1 * W w2 *
            (cntLGT1_half pfGridLLit mk1 (w1.val f30).val (w1.val f31).val (w1.val f32).val +
             cntLGT1_half pfGridLLit mk2 (w2.val f30).val (w2.val f31).val (w2.val f32).val) ^ m =
            ∑ k ∈ Finset.range (m + 1),
              m.choose k * (W w1 * (cntLGT1_half pfGridLLit mk1 (w1.val f30).val (w1.val f31).val (w1.val f32).val) ^ k) *
                (W w2 * (cntLGT1_half pfGridLLit mk2 (w2.val f30).val (w2.val f31).val (w2.val f32).val) ^ (m - k)) := by
          intro w1 w2; rw [add_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by simp only [Nat.cast_id]; ring
        have hrhs : (∑ w1 : ValidCW shapeL, ∑ w2 : ValidCW shapeL,
            W w1 * W w2 *
            (cntLGT1_half pfGridLLit mk1 (w1.val f30).val (w1.val f31).val (w1.val f32).val +
             cntLGT1_half pfGridLLit mk2 (w2.val f30).val (w2.val f31).val (w2.val f32).val) ^ m) =
            ∑ k ∈ Finset.range (m + 1), ∑ w1 : ValidCW shapeL, ∑ w2 : ValidCW shapeL,
              m.choose k * (W w1 * (cntLGT1_half pfGridLLit mk1 (w1.val f30).val (w1.val f31).val (w1.val f32).val) ^ k) *
                (W w2 * (cntLGT1_half pfGridLLit mk2 (w2.val f30).val (w2.val f31).val (w2.val f32).val) ^ (m - k)) := by
          calc _ = ∑ w1 : ValidCW shapeL, ∑ w2 : ValidCW shapeL, ∑ k ∈ Finset.range (m + 1),
                m.choose k * (W w1 * (cntLGT1_half pfGridLLit mk1 (w1.val f30).val (w1.val f31).val (w1.val f32).val) ^ k) *
                  (W w2 * (cntLGT1_half pfGridLLit mk2 (w2.val f30).val (w2.val f31).val (w2.val f32).val) ^ (m - k)) :=
                Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => hterm_pow w1 w2
            _ = ∑ w1 : ValidCW shapeL, ∑ k ∈ Finset.range (m + 1), ∑ w2 : ValidCW shapeL,
                m.choose k * (W w1 * (cntLGT1_half pfGridLLit mk1 (w1.val f30).val (w1.val f31).val (w1.val f32).val) ^ k) *
                  (W w2 * (cntLGT1_half pfGridLLit mk2 (w2.val f30).val (w2.val f31).val (w2.val f32).val) ^ (m - k)) :=
                Finset.sum_congr rfl fun w1 _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
        rw [hrhs]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [hsA_spec mk1 h1lt k (by omega), hsA_spec mk2 h2lt (m - k) (by omega)]
        rw [Finset.mul_sum (a := m.choose k), Finset.sum_mul]
        refine Finset.sum_congr rfl fun w1 _ => ?_
        rw [Finset.mul_sum]
    have hsum_comm_eq :
        ∑ mk1 ∈ Finset.range 8, ∑ mk2 ∈ Finset.range 8,
          (if ((((mk1 &&& 1) + ((mk1 >>> 1) &&& 1) + ((mk1 >>> 2) &&& 1)) +
                ((mk2 &&& 1) + ((mk2 >>> 1) &&& 1) + ((mk2 >>> 2) &&& 1))) % 2 = 1) then (-1 : Int) else 1) *
          ((∑ wp : ValidCW shapeL × ValidCW shapeL,
            W wp.1 * W wp.2 *
            ((if ((mk2 &&& 1) != 0) then 0 else cntLGT1_half pfGridLLit mk1 (wp.1.val f30).val (wp.1.val f31).val (wp.1.val f32).val) +
             (if ((mk1 &&& 1) != 0) then 0 else cntLGT1_half pfGridLLit mk2 (wp.2.val f30).val (wp.2.val f31).val (wp.2.val f32).val)) ^ m : Nat) : Int) =
        ∑ mk1 ∈ Finset.range 8, ∑ mk2 ∈ Finset.range 8, ∑ wp : ValidCW shapeL × ValidCW shapeL,
          ((W wp.1 * W wp.2 : Nat) : Int) *
          ((if ((((mk1 &&& 1) + ((mk1 >>> 1) &&& 1) + ((mk1 >>> 2) &&& 1)) +
                ((mk2 &&& 1) + ((mk2 >>> 1) &&& 1) + ((mk2 >>> 2) &&& 1))) % 2 = 1) then (-1 : Int) else 1) *
          ((((if ((mk2 &&& 1) != 0) then 0 else cntLGT1_half pfGridLLit mk1 (wp.1.val f30).val (wp.1.val f31).val (wp.1.val f32).val) +
             (if ((mk1 &&& 1) != 0) then 0 else cntLGT1_half pfGridLLit mk2 (wp.2.val f30).val (wp.2.val f31).val (wp.2.val f32).val)) ^ m : Nat) : Int)) := by
      refine Finset.sum_congr rfl fun mk1 _ => Finset.sum_congr rfl fun mk2 _ => ?_
      rw [Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun wp _ => by push_cast; ring
    rw [← hsum_comm_eq, ← hfast, tvL2_l2_ok, listGet_map_range (0 : Int) 6 _ (by omega), show m - 1 + 1 = m by omega]
  exact_mod_cast hcast

private theorem lgtPairNumR_01_eq (W : ValidCW shapeL → ℕ)
    (hW : ∀ w, W w = OccLocalWCutL.wtL.getD (enumCWL.idxOf (digOfL w)) 0)
    {R : Type*} [Fintype R] (word : R → ValidCW shapeL) (hword : ∀ a, mult word a = W a)
    {I : Type*} [Fintype I] (h1 : 1 ≤ Fintype.card I) (h6 : Fintype.card I ≤ 6) :
    lgtPairNumR I word ⟨0, by decide⟩ ⟨1, by decide⟩ = tvL2NumL1.getD (Fintype.card I) 0 := by
  let m := Fintype.card I
  have hWtot : ∑ w : ValidCW shapeL, W w = BGS_NL := by
    rw [wsumL_total OccLocalWCutL.wtL rowL_len W hW, rowL_sum]
  have hRcard : Fintype.card R = BGS_NL := by
    rw [card_eq_sum_mult word, funext hword, hWtot]
  have hWgrid : ∀ w : ValidCW shapeL,
      W w = getGrid3 wGridLWLit (w.val f30).val (w.val f31).val (w.val f32).val :=
    fun w => (hW w).trans (wtL_eq_grid w)
  have hcast : (lgtPairNumR I word ⟨0, by decide⟩ ⟨1, by decide⟩ : Int) = (tvL2NumL1.getD m 0 : Int) := by
    unfold lgtPairNumR; rw [Nat.cast_sum]
    rw [sum_pair_comp_mult word (fun w1 w2 =>
      ((Finset.univ.filter fun p : I → Fin 4 × R =>
        (∀ j : Fin 3, ∃ i : I, priorMeetsLGT ⟨0, by decide⟩ (fun k => (w1.val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j) ∧
        (∀ j : Fin 3, ∃ i : I, priorMeetsLGT ⟨1, by decide⟩ (fun k => (w2.val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j)).card : Int))]
    let cSingle (mkA mkB : Nat) (wA wB : ValidCW shapeL) : Nat :=
      let x0 := (mkA &&& 1) != 0; let x1 := (mkA &&& 2) != 0; let x2 := (mkA &&& 4) != 0
      let y0 := (mkB &&& 1) != 0; let y1 := (mkB &&& 2) != 0; let y2 := (mkB &&& 4) != 0
      if y1 then 0
      else
        let r0 := min (if x0 then (wA.val f30).val else 10) (if y0 then (wB.val f30).val else 10)
        let r1 := min (if x1 then (wA.val f31).val else 15) (if y2 && ((wB.val f32).val == 0) then 14 else 15)
        let r2 := if x2 then (wA.val f32).val else 20
        getGrid3 pfGridLLit r0 r1 r2
    have hcard_r0 (mk1 mk2 : Nat) (w1 w2 : ValidCW shapeL) :
        (Finset.univ.filter fun a : R =>
          (∀ j ∈ finsetOfMask (n := 3) mk1, ¬ priorMeetsLGT ⟨0, by decide⟩ (fun k => (w1.val k).val) ⟨0, by decide⟩ (fun k => ((word a).val k).val) j) ∧
          (∀ j ∈ finsetOfMask (n := 3) mk2, ¬ priorMeetsLGT ⟨1, by decide⟩ (fun k => (w2.val k).val) ⟨0, by decide⟩ (fun k => ((word a).val k).val) j)).card =
        cSingle mk1 mk2 w1 w2 := by
      have hpull : (Finset.univ.filter fun a : R =>
            (∀ j ∈ finsetOfMask (n := 3) mk1, ¬ priorMeetsLGT ⟨0, by decide⟩ (fun k => (w1.val k).val) ⟨0, by decide⟩ (fun k => ((word a).val k).val) j) ∧
            (∀ j ∈ finsetOfMask (n := 3) mk2, ¬ priorMeetsLGT ⟨1, by decide⟩ (fun k => (w2.val k).val) ⟨0, by decide⟩ (fun k => ((word a).val k).val) j)).card =
          ∑ a ∈ Finset.univ.filter (fun a : ValidCW shapeL =>
            (∀ j ∈ finsetOfMask (n := 3) mk1, ¬ priorMeetsLGT ⟨0, by decide⟩ (fun k => (w1.val k).val) ⟨0, by decide⟩ (fun k => (a.val k).val) j) ∧
            (∀ j ∈ finsetOfMask (n := 3) mk2, ¬ priorMeetsLGT ⟨1, by decide⟩ (fun k => (w2.val k).val) ⟨0, by decide⟩ (fun k => (a.val k).val) j)), W a :=
        card_filter_rank word W hword (fun a =>
          (∀ j ∈ finsetOfMask (n := 3) mk1, ¬ priorMeetsLGT ⟨0, by decide⟩ (fun k => (w1.val k).val) ⟨0, by decide⟩ (fun k => (a.val k).val) j) ∧
          (∀ j ∈ finsetOfMask (n := 3) mk2, ¬ priorMeetsLGT ⟨1, by decide⟩ (fun k => (w2.val k).val) ⟨0, by decide⟩ (fun k => (a.val k).val) j))
      rw [hpull]
      dsimp only [cSingle]
      set x0 := (mk1 &&& 1) != 0; set x1 := (mk1 &&& 2) != 0; set x2 := (mk1 &&& 4) != 0
      set y0 := (mk2 &&& 1) != 0; set y1 := (mk2 &&& 2) != 0; set y2 := (mk2 &&& 4) != 0
      have hx0 : f30 ∈ finsetOfMask (n := 3) mk1 ↔ x0 = true := mem_finsetOfMask mk1 f30
      have hx1 : f31 ∈ finsetOfMask (n := 3) mk1 ↔ x1 = true := mem_finsetOfMask mk1 f31
      have hx2 : f32 ∈ finsetOfMask (n := 3) mk1 ↔ x2 = true := mem_finsetOfMask mk1 f32
      have hy0 : f30 ∈ finsetOfMask (n := 3) mk2 ↔ y0 = true := mem_finsetOfMask mk2 f30
      have hy1 : f31 ∈ finsetOfMask (n := 3) mk2 ↔ y1 = true := mem_finsetOfMask mk2 f31
      have hy2 : f32 ∈ finsetOfMask (n := 3) mk2 ↔ y2 = true := mem_finsetOfMask mk2 f32
      by_cases h_y1 : y1 = true
      · rw [if_pos h_y1]
        have hemp : Finset.univ.filter (fun a : ValidCW shapeL =>
            (∀ j ∈ finsetOfMask (n := 3) mk1, ¬ priorMeetsLGT ⟨0, by decide⟩ (fun k => (w1.val k).val) ⟨0, by decide⟩ (fun k => (a.val k).val) j) ∧
            (∀ j ∈ finsetOfMask (n := 3) mk2, ¬ priorMeetsLGT ⟨1, by decide⟩ (fun k => (w2.val k).val) ⟨0, by decide⟩ (fun k => (a.val k).val) j)) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro a ha; exact (Finset.mem_filter.mp ha).2.2 f31 (hy1.mpr h_y1) (Or.inl (by decide))
        rw [hemp, Finset.sum_empty]
      · rw [if_neg h_y1]
        have hw10 := w1.property.1 f30; have hw11 := w1.property.1 f31; have hw12 := w1.property.1 f32
        rw [← wsum_boundedCW_eq_pfGrid3L W hW
          (by apply le_trans (min_le_left _ _); split_ifs <;> change _ ≤ 10 <;> first | exact le_rfl | exact Nat.le_succ_of_le hw10)
          (by apply le_trans (min_le_left _ _); split_ifs <;> change _ ≤ 15 <;> first | exact le_rfl | exact Nat.le_succ_of_le hw11)
          (by split_ifs <;> change _ ≤ 20 <;> first | exact le_rfl | exact Nat.le_succ_of_le hw12)]
        refine Finset.sum_congr ?_ (fun _ _ => rfl); ext a
        simp only [boundedCW, Finset.mem_filter, Finset.mem_univ, true_and, priorMeetsLGT]
        constructor
        · rintro ⟨h1a, h2a⟩ j; fin_cases j
          · change (a.val f30).val < min _ _; rw [lt_min_iff]; constructor
            · split_ifs with hb
              · have := h1a f30 (hx0.mpr hb); simp only [↓reduceIte] at this
                have : ¬ ((w1.val f30).val ≤ (a.val f30).val) := fun hle => this (Or.inr hle); omega
              · exact Nat.lt_succ_of_le (a.property.1 f30)
            · split_ifs with hb
              · have := h2a f30 (hy0.mpr hb); simp only [↓reduceIte] at this
                have : ¬ ((w2.val f30).val ≤ (a.val f30).val) := fun hle => this (Or.inr hle); omega
              · exact Nat.lt_succ_of_le (a.property.1 f30)
          · change (a.val f31).val < min _ _; rw [lt_min_iff]; constructor
            · split_ifs with hb
              · have := h1a f31 (hx1.mpr hb); simp only [↓reduceIte] at this
                have : ¬ ((w1.val f31).val ≤ (a.val f31).val) := fun hle => this (Or.inr hle); omega
              · exact Nat.lt_succ_of_le (a.property.1 f31)
            · split_ifs with hb
              · simp only [Bool.and_eq_true, beq_iff_eq] at hb
                have := h2a f32 (hy2.mpr hb.1); simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one] at this
                have hne : (a.val f31).val ≠ 14 := fun heq => this (Or.inr ⟨hb.2, show (0 : Fin 4).val = (⟨1, by decide⟩ : Fin 4).val ^^^ 1 by decide, heq⟩)
                have hle := a.property.1 f31; change (a.val f31).val ≤ 14 at hle; omega
              · exact Nat.lt_succ_of_le (a.property.1 f31)
          · change (a.val f32).val < (if x2 then (w1.val f32).val else 20); split_ifs with hb
            · have := h1a f32 (hx2.mpr hb); simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one] at this
              have : ¬ ((w1.val f32).val ≤ (a.val f32).val) := fun hle => this (Or.inl hle); omega
            · exact Nat.lt_succ_of_le (a.property.1 f32)
        · intro hbd; refine ⟨fun j hj => ?_, fun j hj => ?_⟩
          · fin_cases j
            · have h0 := hbd f30; change (a.val f30).val < min _ _ at h0; rw [lt_min_iff, if_pos (hx0.mp hj)] at h0
              simp only [↓reduceIte]; rintro (hbad | hle); exact absurd hbad (by decide); exact not_le_of_gt h0.1 hle
            · have h1' := hbd f31; change (a.val f31).val < min _ _ at h1'; rw [lt_min_iff, if_pos (hx1.mp hj)] at h1'
              simp only [↓reduceIte]; rintro (hbad | hle); exact absurd hbad (by decide); exact not_le_of_gt h1'.1 hle
            · have h2' := hbd f32; change (a.val f32).val < (if x2 then (w1.val f32).val else 20) at h2'; rw [if_pos (hx2.mp hj)] at h2'
              simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
              rintro (hle | ⟨_, hbad, _⟩); exact not_le_of_gt h2' hle; exact absurd hbad (by decide)
          · fin_cases j
            · have h0 := hbd f30; change (a.val f30).val < min _ _ at h0; rw [lt_min_iff, if_pos (hy0.mp hj)] at h0
              simp only [↓reduceIte]; rintro (hbad | hle); exact absurd hbad (by decide); exact not_le_of_gt h0.2 hle
            · exact absurd (hy1.mp hj) h_y1
            · have h1' := hbd f31; change (a.val f31).val < min _ _ at h1'; rw [lt_min_iff] at h1'
              simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
              rintro (⟨hbad, _⟩ | ⟨hw0, _, ha16⟩)
              · exact absurd hbad (by decide)
              · have hw0' : (w2.val f32).val = 0 := hw0
                have hlt16 := h1'.2; rw [if_pos (by simp [hy2.mp hj, hw0'])] at hlt16
                have ha16' : (a.val f31).val = 14 := ha16
                omega
    have hcard_r1 (mk1 mk2 : Nat) (w1 w2 : ValidCW shapeL) :
        (Finset.univ.filter fun a : R =>
          (∀ j ∈ finsetOfMask (n := 3) mk1, ¬ priorMeetsLGT ⟨0, by decide⟩ (fun k => (w1.val k).val) ⟨1, by decide⟩ (fun k => ((word a).val k).val) j) ∧
          (∀ j ∈ finsetOfMask (n := 3) mk2, ¬ priorMeetsLGT ⟨1, by decide⟩ (fun k => (w2.val k).val) ⟨1, by decide⟩ (fun k => ((word a).val k).val) j)).card =
        cSingle mk2 mk1 w2 w1 := by
      rw [← hcard_r0 mk2 mk1 w2 w1]
      refine congrArg Finset.card ?_; ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hxor0 (j : Fin 3) :
          priorMeetsLGT ⟨0, by decide⟩ (fun k => (w1.val k).val) ⟨1, by decide⟩ (fun k => ((word a).val k).val) j ↔
          priorMeetsLGT ⟨1, by decide⟩ (fun k => (w1.val k).val) ⟨0, by decide⟩ (fun k => ((word a).val k).val) j :=
        (priorMeetsLGT_xor ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ _ _ j).symm
      have hxor1 (j : Fin 3) :
          priorMeetsLGT ⟨1, by decide⟩ (fun k => (w2.val k).val) ⟨1, by decide⟩ (fun k => ((word a).val k).val) j ↔
          priorMeetsLGT ⟨0, by decide⟩ (fun k => (w2.val k).val) ⟨0, by decide⟩ (fun k => ((word a).val k).val) j :=
        (priorMeetsLGT_xor ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ _ _ j).symm
      simp_rw [hxor0, hxor1]; exact and_comm
    have hterm (wp : ValidCW shapeL × ValidCW shapeL) :
        ((Finset.univ.filter fun p : I → Fin 4 × R =>
          (∀ j : Fin 3, ∃ i : I, priorMeetsLGT ⟨0, by decide⟩ (fun k => (wp.1.val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j) ∧
          (∀ j : Fin 3, ∃ i : I, priorMeetsLGT ⟨1, by decide⟩ (fun k => (wp.2.val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j)).card : Int) =
        ∑ mk1 ∈ Finset.range 8, ∑ mk2 ∈ Finset.range 8,
          (if ((((mk1 &&& 1) + ((mk1 >>> 1) &&& 1) + ((mk1 >>> 2) &&& 1)) +
                ((mk2 &&& 1) + ((mk2 >>> 1) &&& 1) + ((mk2 >>> 2) &&& 1))) % 2 = 1) then (-1 : Int) else 1) *
          ((((cSingle mk1 mk2 wp.1 wp.2 + (if !((mk1 &&& 1) != 0) && !((mk2 &&& 1) != 0) then 2 * BGS_NL else 0)) +
             cSingle mk2 mk1 wp.2 wp.1) ^ m : Nat) : Int) := by
      let meets6 (q : Fin 4 × R) : Fin 3 ⊕ Fin 3 → Prop
        | Sum.inl j => priorMeetsLGT ⟨0, by decide⟩ (fun k => (wp.1.val k).val) q.1 (fun k => ((word q.2).val k).val) j
        | Sum.inr j => priorMeetsLGT ⟨1, by decide⟩ (fun k => (wp.2.val k).val) q.1 (fun k => ((word q.2).val k).val) j
      have hset : (Finset.univ.filter fun p : I → Fin 4 × R =>
          (∀ j : Fin 3, ∃ i : I, priorMeetsLGT ⟨0, by decide⟩ (fun k => (wp.1.val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j) ∧
          (∀ j : Fin 3, ∃ i : I, priorMeetsLGT ⟨1, by decide⟩ (fun k => (wp.2.val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j)) =
        Finset.univ.filter fun p : I → Fin 4 × R => ∀ k : Fin 3 ⊕ Fin 3, ∃ i : I, meets6 (p i) k := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sum.forall, meets6]
      rw [hset, card_allEvents_eq_ie]
      have hrew : ∀ S ∈ (Finset.univ : Finset (Fin 3 ⊕ Fin 3)).powerset,
          (-1 : Int) ^ S.card * (((allMiss meets6 S).card ^ m : Nat) : Int) =
          (-1 : Int) ^ ((Finset.univ.filter fun j => Sum.inl j ∈ S).card + (Finset.univ.filter fun j => Sum.inr j ∈ S).card) *
          (((Finset.univ.filter fun q : Fin 4 × R =>
              (∀ j ∈ (Finset.univ.filter fun j => Sum.inl j ∈ S), ¬ priorMeetsLGT ⟨0, by decide⟩ (fun k => (wp.1.val k).val) q.1 (fun k => ((word q.2).val k).val) j) ∧
              (∀ j ∈ (Finset.univ.filter fun j => Sum.inr j ∈ S), ¬ priorMeetsLGT ⟨1, by decide⟩ (fun k => (wp.2.val k).val) q.1 (fun k => ((word q.2).val k).val) j)).card ^ m : Nat) : Int) := by
        intro S _; rw [← card_split_sum3 S]
        refine congrArg (fun n => (-1 : Int) ^ _ * ((n ^ m : Nat) : Int)) (congrArg Finset.card ?_)
        ext q
        simp only [mem_allMiss, Finset.mem_filter, Finset.mem_univ, true_and, Sum.forall, meets6]
      rw [Finset.sum_congr rfl hrew,
        sum_powerset_sum3 (f := fun S1 S2 =>
          (-1 : Int) ^ (S1.card + S2.card) *
            (((Finset.univ.filter fun q : Fin 4 × R =>
              (∀ j ∈ S1, ¬ priorMeetsLGT ⟨0, by decide⟩ (fun k => (wp.1.val k).val) q.1 (fun k => ((word q.2).val k).val) j) ∧
              (∀ j ∈ S2, ¬ priorMeetsLGT ⟨1, by decide⟩ (fun k => (wp.2.val k).val) q.1 (fun k => ((word q.2).val k).val) j)).card ^ m : Nat) : Int))]
      refine Finset.sum_congr rfl fun mk1 hmk1 => Finset.sum_congr rfl fun mk2 hmk2 => ?_
      have h1lt : mk1 < 8 := Finset.mem_range.mp hmk1
      have h2lt : mk2 < 8 := Finset.mem_range.mp hmk2
      rw [finsetOfMask_card_eq_pop 3 (Or.inl rfl) mk1 h1lt, finsetOfMask_card_eq_pop 3 (Or.inl rfl) mk2 h2lt,
          ← pop3_eq_foldl, ← pop3_eq_foldl, ← neg_one_pow_eq_if]
      refine congrArg (fun n => _ * ((n ^ m : Nat) : Int)) ?_
      let P (q : Fin 4 × R) : Prop :=
        (∀ j ∈ finsetOfMask (n := 3) mk1, ¬ priorMeetsLGT ⟨0, by decide⟩ (fun k => (wp.1.val k).val) q.1 (fun k => ((word q.2).val k).val) j) ∧
        (∀ j ∈ finsetOfMask (n := 3) mk2, ¬ priorMeetsLGT ⟨1, by decide⟩ (fun k => (wp.2.val k).val) q.1 (fun k => ((word q.2).val k).val) j)
      have hpart4 : (Finset.univ.filter P).card =
          ∑ r : Fin 4, (Finset.univ.filter fun a : R => P (r, a)).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun r _ => (Finset.card_filter _ _).symm
      rw [hpart4, Fin.sum_univ_four]
      have h0e : (Finset.univ.filter fun a : R => P (0, a)).card = cSingle mk1 mk2 wp.1 wp.2 :=
        hcard_r0 mk1 mk2 wp.1 wp.2
      have h1e : (Finset.univ.filter fun a : R => P (1, a)).card = cSingle mk2 mk1 wp.2 wp.1 :=
        hcard_r1 mk1 mk2 wp.1 wp.2
      rw [h0e, h1e]
      have h23 (r : Fin 4) (hr : r.val = 2 ∨ r.val = 3) :
          (Finset.univ.filter fun a : R => P (r, a)).card =
          if !((mk1 &&& 1) != 0) && !((mk2 &&& 1) != 0) then BGS_NL else 0 := by
        by_cases hx0 : ((mk1 &&& 1) != 0) = true
        · simp only [hx0, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro a ha; exact (Finset.mem_filter.mp ha).2.1 f30 ((mem_finsetOfMask mk1 f30).mpr hx0) (Or.inl (show r.val / 2 = 1 by omega))
        · by_cases hy0 : ((mk2 &&& 1) != 0) = true
          · simp only [hy0, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro a ha; exact (Finset.mem_filter.mp ha).2.2 f30 ((mem_finsetOfMask mk2 f30).mpr hy0) (Or.inl (show r.val / 2 = 1 by omega))
          · have hcond : (!((mk1 &&& 1) != 0) && !((mk2 &&& 1) != 0)) = true := by
              cases h1b : ((mk1 &&& 1) != 0) <;> cases h2b : ((mk2 &&& 1) != 0) <;> simp_all
            rw [if_pos hcond]
            have hall : (Finset.univ.filter fun a : R => P (r, a)) = Finset.univ := by
              ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, P]
              refine ⟨fun j hj => ?_, fun j hj => ?_⟩
              · fin_cases j
                · exact absurd ((mem_finsetOfMask mk1 f30).mp hj) hx0
                · unfold priorMeetsLGT; simp only [↓reduceIte]; rintro (h1 | ⟨h2, _⟩)
                  · change r.val = 1 at h1; omega
                  · omega
                · unfold priorMeetsLGT; simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
                  rintro (⟨h1, _⟩ | ⟨_, h2, _⟩)
                  · omega
                  · change r.val = 1 at h2; omega
              · fin_cases j
                · exact absurd ((mem_finsetOfMask mk2 f30).mp hj) hy0
                · unfold priorMeetsLGT; simp only [↓reduceIte]; rintro (h1 | ⟨h2, _⟩)
                  · change r.val = 0 at h1; omega
                  · omega
                · unfold priorMeetsLGT; simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
                  rintro (⟨h1, _⟩ | ⟨_, h2, _⟩)
                  · omega
                  · change r.val = 0 at h2; omega
            rw [hall, Finset.card_univ, hRcard]
      rw [h23 2 (Or.inl rfl), h23 3 (Or.inr rfl)]
      split_ifs <;> ring
    have hpush : (∑ wp : ValidCW shapeL × ValidCW shapeL,
        (mult word wp.1 * mult word wp.2) •
          ((Finset.univ.filter fun p : I → Fin 4 × R =>
            (∀ j : Fin 3, ∃ i : I, priorMeetsLGT ⟨0, by decide⟩ (fun k => (wp.1.val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j) ∧
            (∀ j : Fin 3, ∃ i : I, priorMeetsLGT ⟨1, by decide⟩ (fun k => (wp.2.val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j)).card : Int)) =
        ∑ mk1 ∈ Finset.range 8, ∑ mk2 ∈ Finset.range 8, ∑ wp : ValidCW shapeL × ValidCW shapeL,
          ((W wp.1 * W wp.2 : Nat) : Int) *
          ((if ((((mk1 &&& 1) + ((mk1 >>> 1) &&& 1) + ((mk1 >>> 2) &&& 1)) +
                ((mk2 &&& 1) + ((mk2 >>> 1) &&& 1) + ((mk2 >>> 2) &&& 1))) % 2 = 1) then (-1 : Int) else 1) *
          ((((cSingle mk1 mk2 wp.1 wp.2 + (if !((mk1 &&& 1) != 0) && !((mk2 &&& 1) != 0) then 2 * BGS_NL else 0)) +
             cSingle mk2 mk1 wp.2 wp.1) ^ m : Nat) : Int)) := by
      calc _ = ∑ wp : ValidCW shapeL × ValidCW shapeL,
            ∑ mk1 ∈ Finset.range 8, ∑ mk2 ∈ Finset.range 8,
              ((W wp.1 * W wp.2 : Nat) : Int) *
              ((if ((((mk1 &&& 1) + ((mk1 >>> 1) &&& 1) + ((mk1 >>> 2) &&& 1)) +
                    ((mk2 &&& 1) + ((mk2 >>> 1) &&& 1) + ((mk2 >>> 2) &&& 1))) % 2 = 1) then (-1 : Int) else 1) *
              ((((cSingle mk1 mk2 wp.1 wp.2 + (if !((mk1 &&& 1) != 0) && !((mk2 &&& 1) != 0) then 2 * BGS_NL else 0)) +
                 cSingle mk2 mk1 wp.2 wp.1) ^ m : Nat) : Int)) := by
            refine Finset.sum_congr rfl fun wp _ => ?_
            rw [hword, hword, nsmul_eq_mul, hterm wp, Finset.mul_sum]
            exact Finset.sum_congr rfl fun mk1 _ => Finset.mul_sum _ _ _
        _ = ∑ mk1 ∈ Finset.range 8, ∑ wp : ValidCW shapeL × ValidCW shapeL, ∑ mk2 ∈ Finset.range 8, _ := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun mk1 _ => Finset.sum_comm
    rw [hpush]
    -- Match `tvL2L1Fast p1TblL` at index `m - 1`
    have hgroupPowSum_spec (x0 x1 x2 : Bool) (v0 : Nat) (v1r : Bool) (ws : List (Nat × Nat × Nat)) :
        (groupPowSum pfGridLLit wGridLWLit x0 x1 x2 v0 v1r ws).length = 7 ∧
        ∀ k < 7, listGetN (groupPowSum pfGridLLit wGridLWLit x0 x1 x2 v0 v1r ws) k =
          (ws.map fun w => getGrid3 wGridLWLit w.1 w.2.1 w.2.2 *
            (getGrid3 pfGridLLit (min (if x0 then w.1 else 10) v0)
              (min (if x1 then w.2.1 else 15) (if v1r then 14 else 15)) (if x2 then w.2.2 else 20)) ^ k).sum := by
      have hfold : ∀ (l : List (Nat × Nat × Nat)) (acc : List Nat), acc.length = 7 →
          (l.foldl (fun a w =>
            let wt := getGrid3 wGridLWLit w.1 w.2.1 w.2.2
            if wt = 0 then a
            else
              let r0 := min (if x0 then w.1 else 10) v0
              let r1 := min (if x1 then w.2.1 else 15) (if v1r then 14 else 15)
              let r2 := if x2 then w.2.2 else 20
              addScaled7 wt (getGrid3 pfGridLLit r0 r1 r2) a) acc).length = 7 ∧
          ∀ k < 7, listGetN (l.foldl (fun a w =>
            let wt := getGrid3 wGridLWLit w.1 w.2.1 w.2.2
            if wt = 0 then a
            else
              let r0 := min (if x0 then w.1 else 10) v0
              let r1 := min (if x1 then w.2.1 else 15) (if v1r then 14 else 15)
              let r2 := if x2 then w.2.2 else 20
              addScaled7 wt (getGrid3 pfGridLLit r0 r1 r2) a) acc) k =
            listGetN acc k + (l.map fun w => getGrid3 wGridLWLit w.1 w.2.1 w.2.2 *
              (getGrid3 pfGridLLit (min (if x0 then w.1 else 10) v0)
                (min (if x1 then w.2.1 else 15) (if v1r then 14 else 15)) (if x2 then w.2.2 else 20)) ^ k).sum := by
        intro l; induction l with
        | nil => intro acc hacc; simp [hacc]
        | cons w ws ih =>
          intro acc hacc
          set wt := getGrid3 wGridLWLit w.1 w.2.1 w.2.2
          set c := getGrid3 pfGridLLit (min (if x0 then w.1 else 10) v0)
            (min (if x1 then w.2.1 else 15) (if v1r then 14 else 15)) (if x2 then w.2.2 else 20)
          have hstep : (if wt = 0 then acc else addScaled7 wt c acc).length = 7 ∧
              ∀ k < 7, listGetN (if wt = 0 then acc else addScaled7 wt c acc) k =
                listGetN acc k + wt * c ^ k := by
            by_cases hwt : wt = 0
            · simp [hwt, hacc]
            · rw [if_neg hwt]; exact addScaled7_spec wt c acc hacc
          have hih := ih (if wt = 0 then acc else addScaled7 wt c acc) hstep.1
          refine ⟨hih.1, fun k hk => ?_⟩
          rw [List.foldl_cons, List.map_cons, List.sum_cons]
          have h1 := hih.2 k hk
          have h2 := hstep.2 k hk
          dsimp only at h1 ⊢
          rw [h1, h2]; dsimp only [wt, c]; omega
      have hr := hfold ws [0, 0, 0, 0, 0, 0, 0] rfl
      refine ⟨hr.1, fun k hk => ?_⟩
      unfold groupPowSum; dsimp only; rw [hr.2 k hk]
      have hz0 : listGetN [0, 0, 0, 0, 0, 0, 0] k = 0 := by interval_cases k <;> rfl
      rw [hz0, Nat.zero_add]
    have hgetP1L (gi mk v0 : Nat) (v1r : Bool) (hgi : gi < lgtGroups.length) (hmk : mk < 8) (hv0 : v0 < 11) :
        getP1L p1TblL gi mk v0 v1r =
          groupPowSum pfGridLLit wGridLWLit ((mk &&& 1) != 0) ((mk &&& 2) != 0) ((mk &&& 4) != 0) v0 v1r
            (listGet (0, false, []) lgtGroups gi).2.2 := by
      unfold getP1L p1TblL
      rw [listGet_map (0, false, []) [] _ lgtGroups hgi,
          listGet_map_range [] 8 _ hmk, listGet_map_range [] 11 _ hv0]
      cases v1r <;> rfl
    have hshift_spec (c23 : Nat) (sA : List Nat) (hsA : sA.length = 7) :
        (shiftPowVec c23 sA).length = 7 ∧
        ∀ k < 7, listGetN (shiftPowVec c23 sA) k =
          ∑ j ∈ Finset.range (k + 1), k.choose j * listGetN sA j * c23 ^ (k - j) := by
      unfold shiftPowVec
      by_cases hc : c23 = 0
      · subst hc; simp only [beq_self_eq_true, ↓reduceIte, hsA, true_and]
        intro k hk
        rw [Finset.sum_range_succ, Nat.choose_self, one_mul, Nat.sub_self, pow_zero, mul_one]
        have h0 : ∑ j ∈ Finset.range k, k.choose j * listGetN sA j * 0 ^ (k - j) = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [zero_pow (by have := Finset.mem_range.mp hj; omega), mul_zero]
        rw [h0, Nat.zero_add]
      · have hcf : (c23 == 0) = false := beq_false_of_ne hc
        rw [hcf]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_map, List.length_range, true_and]
        intro k hk
        rw [listGetN_map_range 7 _ hk]
        have hgen : ∀ n (f : Nat → Nat), ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
          intro n f; induction n with | zero => rfl | succ n ih => rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, Finset.sum_range_succ, ih]
        rw [hgen]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [chooseSmall_eq k j (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    have hconv_spec (a b : List Nat) (ha : a.length = 7) (hb : b.length = 7) :
        (conv1to6 a b).length = 6 ∧
        ∀ idx < 6, listGetN (conv1to6 a b) idx =
          ∑ k ∈ Finset.range (idx + 2), (idx + 1).choose k * listGetN a k * listGetN b (idx + 1 - k) := by
      rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp at ha
      rcases b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hb
      refine ⟨rfl, fun idx hidx => ?_⟩
      interval_cases idx <;> simp [conv1to6, listGetN, Finset.sum_range_succ, Nat.choose] <;> ring
    have hfast : listGet (0 : Int) (tvL2L1Fast p1TblL) (m - 1) =
        ∑ mk1 ∈ Finset.range 8, ∑ mk2 ∈ Finset.range 8,
          (if ((((mk1 &&& 1) + ((mk1 >>> 1) &&& 1) + ((mk1 >>> 2) &&& 1)) +
                ((mk2 &&& 1) + ((mk2 >>> 1) &&& 1) + ((mk2 >>> 2) &&& 1))) % 2 = 1) then (-1 : Int) else 1) *
          ((∑ wp : ValidCW shapeL × ValidCW shapeL,
            W wp.1 * W wp.2 *
            ((cSingle mk1 mk2 wp.1 wp.2 + (if !((mk1 &&& 1) != 0) && !((mk2 &&& 1) != 0) then 2 * BGS_NL else 0)) +
             cSingle mk2 mk1 wp.2 wp.1) ^ m : Nat) : Int) := by
      let gIdx := List.zip (List.range lgtGroups.length) lgtGroups
      have hgIdx_len : gIdx.length = lgtGroups.length := by simp [gIdx]
      have hgIdx_get : ∀ i < lgtGroups.length, listGet (0, (0, false, [])) gIdx i = (i, listGet (0, false, []) lgtGroups i) := by
        intro i hi
        have hzip : ∀ {α β : Type} (da : α) (db : β) (as : List α) (bs : List β) (k : Nat),
            k < as.length → k < bs.length → listGet (da, db) (List.zip as bs) k = (listGet da as k, listGet db bs k) := by
          intro α β da db as; induction as with
          | nil => intro _ _ hk; simp at hk
          | cons a as ih =>
            intro bs k hka hkb; cases bs with
            | nil => simp at hkb
            | cons b bs => cases k with | zero => rfl | succ k' => exact ih bs k' (Nat.lt_of_succ_lt_succ hka) (Nat.lt_of_succ_lt_succ hkb)
        rw [hzip 0 (0, false, []) _ _ i (by simp [hi]) hi, listGet_range _ i hi]
      let innerSum (mk1 mk2 : Nat) : List Nat :=
        let x0 := (mk1 &&& 1) != 0; let x1 := (mk1 &&& 2) != 0; let x2 := (mk1 &&& 4) != 0
        let y0 := (mk2 &&& 1) != 0; let y1 := (mk2 &&& 2) != 0; let y2 := (mk2 &&& 4) != 0
        let c23 : Nat := if !x0 && !y0 then 2 * BGS_NL else 0
        gIdx.foldl (fun sg1 ⟨g1i, (a0g, a2zg, ws1)⟩ =>
          let u0 := if x0 then a0g else 10
          let u1r := x2 && a2zg
          let n1 := groupWtSum wGridLWLit ws1
          gIdx.foldl (fun sg2 ⟨g2i, (b0g, b2zg, ws2)⟩ =>
            let v0 := if y0 then b0g else 10
            let v1r := y2 && b2zg
            let n2 := groupWtSum wGridLWLit ws2
            let sA := if y1 then [n1, 0, 0, 0, 0, 0, 0] else getP1L p1TblL g1i mk1 v0 v1r
            let sB := if x1 then [n2, 0, 0, 0, 0, 0, 0] else getP1L p1TblL g2i mk2 u0 u1r
            let sAc := shiftPowVec c23 sA
            zipWith2 (· + ·) sg2 (conv1to6 sAc sB)) sg1) [0, 0, 0, 0, 0, 0]
      have hinnerSum_spec (mk1 mk2 : Nat) (h1lt : mk1 < 8) (h2lt : mk2 < 8) :
          (innerSum mk1 mk2).length = 6 ∧
          listGetN (innerSum mk1 mk2) (m - 1) =
            ∑ wp : ValidCW shapeL × ValidCW shapeL,
              W wp.1 * W wp.2 *
              ((cSingle mk1 mk2 wp.1 wp.2 + (if !((mk1 &&& 1) != 0) && !((mk2 &&& 1) != 0) then 2 * BGS_NL else 0)) +
               cSingle mk2 mk1 wp.2 wp.1) ^ m := by
        let x0 := (mk1 &&& 1) != 0; let x1 := (mk1 &&& 2) != 0; let x2 := (mk1 &&& 4) != 0
        let y0 := (mk2 &&& 1) != 0; let y1 := (mk2 &&& 2) != 0; let y2 := (mk2 &&& 4) != 0
        let c23 : Nat := if !x0 && !y0 then 2 * BGS_NL else 0
        let pairTerm (g1 g2 : Nat × (Nat × Bool × List (Nat × Nat × Nat))) : List Nat :=
          let u0 := if x0 then g1.2.1 else 10; let u1r := x2 && g1.2.2.1; let n1 := groupWtSum wGridLWLit g1.2.2.2
          let v0 := if y0 then g2.2.1 else 10; let v1r := y2 && g2.2.2.1; let n2 := groupWtSum wGridLWLit g2.2.2.2
          let sA := if y1 then [n1, 0, 0, 0, 0, 0, 0] else getP1L p1TblL g1.1 mk1 v0 v1r
          let sB := if x1 then [n2, 0, 0, 0, 0, 0, 0] else getP1L p1TblL g2.1 mk2 u0 u1r
          conv1to6 (shiftPowVec c23 sA) sB
        have hpairLen : ∀ g1 ∈ gIdx, ∀ g2 ∈ gIdx, (pairTerm g1 g2).length = 6 := by
          intro g1 hg1 g2 hg2
          have hg1' : g1.1 < lgtGroups.length ∧ g1.2 = listGet (0, false, []) lgtGroups g1.1 := by
            have := List.mem_iff_getElem.mp hg1; obtain ⟨i, hi, rfl⟩ := this
            have hi' : i < lgtGroups.length := by simpa [hgIdx_len] using hi
            have hge := hgIdx_get i hi'
            have heq : gIdx[i]'hi = listGet (0, (0, false, [])) gIdx i := by
              have haux : ∀ {α : Type} (d : α) (l : List α) (k : Nat) (hk : k < l.length), l[k]'hk = listGet d l k := by
                intro α d l; induction l with | nil => intro _ hk; simp at hk | cons _ _ ih => intro k hk; cases k with | zero => rfl | succ k' => exact ih k' _
              exact haux _ gIdx i hi
            rw [heq, hge]; exact ⟨hi', rfl⟩
          have hg2' : g2.1 < lgtGroups.length ∧ g2.2 = listGet (0, false, []) lgtGroups g2.1 := by
            have := List.mem_iff_getElem.mp hg2; obtain ⟨i, hi, rfl⟩ := this
            have hi' : i < lgtGroups.length := by simpa [hgIdx_len] using hi
            have hge := hgIdx_get i hi'
            have heq : gIdx[i]'hi = listGet (0, (0, false, [])) gIdx i := by
              have haux : ∀ {α : Type} (d : α) (l : List α) (k : Nat) (hk : k < l.length), l[k]'hk = listGet d l k := by
                intro α d l; induction l with | nil => intro _ hk; simp at hk | cons _ _ ih => intro k hk; cases k with | zero => rfl | succ k' => exact ih k' _
              exact haux _ gIdx i hi
            rw [heq, hge]; exact ⟨hi', rfl⟩
          have hg1le : g1.2.1 ≤ 9 := of_decide_eq_true (List.all_eq_true.mp lgtGroups_len_ok _ (hg1'.2 ▸ listGet_mem _ lgtGroups hg1'.1))
          have hg2le : g2.2.1 ≤ 9 := of_decide_eq_true (List.all_eq_true.mp lgtGroups_len_ok _ (hg2'.2 ▸ listGet_mem _ lgtGroups hg2'.1))
          have hsA : (if y1 then [groupWtSum wGridLWLit g1.2.2.2, 0, 0, 0, 0, 0, 0] else getP1L p1TblL g1.1 mk1 (if y0 then g2.2.1 else 10) (y2 && g2.2.2.1)).length = 7 := by
            by_cases hy1 : y1 = true
            · rw [if_pos hy1]; rfl
            · rw [if_neg hy1, hgetP1L _ _ _ _ hg1'.1 h1lt (by split_ifs <;> omega)]; exact (hgroupPowSum_spec _ _ _ _ _ _).1
          have hsB : (if x1 then [groupWtSum wGridLWLit g2.2.2.2, 0, 0, 0, 0, 0, 0] else getP1L p1TblL g2.1 mk2 (if x0 then g1.2.1 else 10) (x2 && g1.2.2.1)).length = 7 := by
            by_cases hx1 : x1 = true
            · rw [if_pos hx1]; rfl
            · rw [if_neg hx1, hgetP1L _ _ _ _ hg2'.1 h2lt (by split_ifs <;> omega)]; exact (hgroupPowSum_spec _ _ _ _ _ _).1
          exact (hconv_spec _ _ (hshift_spec c23 _ hsA).1 hsB).1
        have hfold_add : ∀ (l : List (Nat × (Nat × Bool × List (Nat × Nat × Nat)))) (f : _ → List Nat) (acc : List Nat),
            acc.length = 6 → (∀ x ∈ l, (f x).length = 6) →
            (l.foldl (fun a x => zipWith2 (· + ·) a (f x)) acc).length = 6 ∧
            listGetN (l.foldl (fun a x => zipWith2 (· + ·) a (f x)) acc) (m - 1) =
              listGetN acc (m - 1) + (l.map fun x => listGetN (f x) (m - 1)).sum := by
          intro l f; induction l with
          | nil => intro acc hacc _; simp [hacc]
          | cons x xs ih =>
            intro acc hacc hf
            have hx := hf x (List.mem_cons_self ..)
            have hstepL : (zipWith2 (· + ·) acc (f x)).length = 6 := by rw [zipWith2_length, hacc, hx]; rfl
            have hih := ih _ hstepL (fun y hy => hf y (List.mem_cons_of_mem x hy))
            refine ⟨hih.1, ?_⟩
            simp only [List.foldl_cons, List.map_cons, List.sum_cons, hih.2]
            rw [listGetN_eq_listGet, listGet_zipWith2 0 (· + ·) _ _ (by rw [hacc]; omega) (by rw [hx]; omega),
                ← listGetN_eq_listGet, ← listGetN_eq_listGet]; omega
        have houter : ∀ (l : List (Nat × (Nat × Bool × List (Nat × Nat × Nat)))) (acc : List Nat),
            acc.length = 6 → (∀ g1 ∈ l, g1 ∈ gIdx) →
            (l.foldl (fun sg1 g1 => gIdx.foldl (fun sg2 g2 => zipWith2 (· + ·) sg2 (pairTerm g1 g2)) sg1) acc).length = 6 ∧
            listGetN (l.foldl (fun sg1 g1 => gIdx.foldl (fun sg2 g2 => zipWith2 (· + ·) sg2 (pairTerm g1 g2)) sg1) acc) (m - 1) =
              listGetN acc (m - 1) + (l.map fun g1 => (gIdx.map fun g2 => listGetN (pairTerm g1 g2) (m - 1)).sum).sum := by
          intro l; induction l with
          | nil => intro acc hacc _; simp [hacc]
          | cons g1 gs ih =>
            intro acc hacc hsub
            have h1 := hfold_add gIdx (pairTerm g1) acc hacc (hpairLen g1 (hsub g1 (List.mem_cons_self ..)))
            have hih := ih _ h1.1 (fun x hx => hsub x (List.mem_cons_of_mem g1 hx))
            refine ⟨hih.1, ?_⟩
            simp only [List.foldl_cons, List.map_cons, List.sum_cons, hih.2, h1.2]; omega
        have hr := houter gIdx [0, 0, 0, 0, 0, 0] rfl (fun _ h => h)
        have hz0 : listGetN [0, 0, 0, 0, 0, 0] (m - 1) = 0 := by
          obtain ⟨k, hk⟩ : ∃ k, m - 1 = k := ⟨m - 1, rfl⟩
          rw [hk]
          have hk6 : k < 6 := by omega
          interval_cases k <;> rfl
        refine ⟨hr.1, ?_⟩
        change listGetN (gIdx.foldl (fun sg1 g1 => gIdx.foldl (fun sg2 g2 => zipWith2 (· + ·) sg2 (pairTerm g1 g2)) sg1) [0, 0, 0, 0, 0, 0]) (m - 1) = _
        rw [hr.2, hz0, Nat.zero_add]
        -- Rewrite RHS as double sum over `lgtGroups`
        let cS3 (mkA mkB : Nat) (wA wB : Nat × Nat × Nat) : Nat :=
          let a0 := (mkA &&& 1) != 0; let a1 := (mkA &&& 2) != 0; let a2 := (mkA &&& 4) != 0
          let b0 := (mkB &&& 1) != 0; let b1 := (mkB &&& 2) != 0; let b2 := (mkB &&& 4) != 0
          if b1 then 0
          else getGrid3 pfGridLLit (min (if a0 then wA.1 else 10) (if b0 then wB.1 else 10))
                 (min (if a1 then wA.2.1 else 15) (if b2 && (wB.2.2 == 0) then 14 else 15)) (if a2 then wA.2.2 else 20)
        let wt3 (w : Nat × Nat × Nat) : Nat := getGrid3 wGridLWLit w.1 w.2.1 w.2.2
        rw [Fintype.sum_prod_type]
        have hsum_enum : (∑ w1 : ValidCW shapeL, ∑ w2 : ValidCW shapeL,
            W w1 * W w2 * ((cSingle mk1 mk2 w1 w2 + c23) + cSingle mk2 mk1 w2 w1) ^ m) =
            (lgtGroups.map fun g1 => (lgtGroups.map fun g2 =>
              (g1.2.2.map fun w1 => (g2.2.2.map fun w2 =>
                wt3 w1 * wt3 w2 * ((cS3 mk1 mk2 w1 w2 + c23) + cS3 mk2 mk1 w2 w1) ^ m).sum).sum).sum).sum := by
          have hc_eq (mkA mkB : Nat) (wA wB : ValidCW shapeL) :
              cSingle mkA mkB wA wB = cS3 mkA mkB ((wA.val f30).val, (wA.val f31).val, (wA.val f32).val)
                ((wB.val f30).val, (wB.val f31).val, (wB.val f32).val) := rfl
          have hstep1 : (∑ w1 : ValidCW shapeL, ∑ w2 : ValidCW shapeL,
              W w1 * W w2 * ((cSingle mk1 mk2 w1 w2 + c23) + cSingle mk2 mk1 w2 w1) ^ m) =
              ∑ w1 : ValidCW shapeL, (enumCWL3.map fun w2 =>
                wt3 ((w1.val f30).val, (w1.val f31).val, (w1.val f32).val) * wt3 w2 *
                ((cS3 mk1 mk2 ((w1.val f30).val, (w1.val f31).val, (w1.val f32).val) w2 + c23) +
                 cS3 mk2 mk1 w2 ((w1.val f30).val, (w1.val f31).val, (w1.val f32).val)) ^ m).sum :=
            Finset.sum_congr rfl fun w1 _ => by
              refine (Finset.sum_congr rfl fun w2 _ => by rw [hc_eq, hc_eq, hWgrid w1, hWgrid w2]).trans ?_
              exact sum_validCWL_eq_enumCWL3 (fun w2 =>
                wt3 ((w1.val f30).val, (w1.val f31).val, (w1.val f32).val) * wt3 w2 *
                ((cS3 mk1 mk2 ((w1.val f30).val, (w1.val f31).val, (w1.val f32).val) w2 + c23) +
                 cS3 mk2 mk1 w2 ((w1.val f30).val, (w1.val f31).val, (w1.val f32).val)) ^ m)
          rw [hstep1]
          rw [sum_validCWL_eq_enumCWL3 (fun w1 => (enumCWL3.map fun w2 =>
            wt3 w1 * wt3 w2 * ((cS3 mk1 mk2 w1 w2 + c23) + cS3 mk2 mk1 w2 w1) ^ m).sum)]
          rw [sum_enumCWL3_eq_groups]
          refine congrArg List.sum (List.map_congr_left fun g1 _ => ?_)
          have hswap : ∀ (l : List (Nat × Nat × Nat)),
              (l.map fun w1 => (lgtGroups.map fun g2 => (g2.2.2.map fun w2 =>
                wt3 w1 * wt3 w2 * ((cS3 mk1 mk2 w1 w2 + c23) + cS3 mk2 mk1 w2 w1) ^ m).sum).sum).sum =
              (lgtGroups.map fun g2 => (l.map fun w1 => (g2.2.2.map fun w2 =>
                wt3 w1 * wt3 w2 * ((cS3 mk1 mk2 w1 w2 + c23) + cS3 mk2 mk1 w2 w1) ^ m).sum).sum).sum := by
            intro l; induction l with
            | nil => simp
            | cons w1 ws ih =>
              simp only [List.map_cons, List.sum_cons, ih]
              have hadd_map : ∀ {α : Type} (ls : List α) (f1 f2 : α → Nat),
                  (ls.map f1).sum + (ls.map f2).sum = (ls.map fun a => f1 a + f2 a).sum := by
                intro α ls f1 f2; induction ls with | nil => simp | cons _ _ ihl => simp only [List.map_cons, List.sum_cons]; omega
              exact hadd_map lgtGroups _ _
          have hinner_g (w1 : Nat × Nat × Nat) :
              (enumCWL3.map fun w2 => wt3 w1 * wt3 w2 * ((cS3 mk1 mk2 w1 w2 + c23) + cS3 mk2 mk1 w2 w1) ^ m).sum =
              (lgtGroups.map fun g2 => (g2.2.2.map fun w2 => wt3 w1 * wt3 w2 * ((cS3 mk1 mk2 w1 w2 + c23) + cS3 mk2 mk1 w2 w1) ^ m).sum).sum :=
            sum_enumCWL3_eq_groups _
          rw [List.map_congr_left (fun w1 _ => hinner_g w1), hswap]
        rw [hsum_enum]
        -- Compare list sums index-by-index over `0..lgtGroups.length - 1`
        have hlist_eq_range : ∀ {α : Type} (d : α) (l : List α) (f : α → Nat),
            (l.map f).sum = ∑ i ∈ Finset.range l.length, f (listGet d l i) := by
          intro α d l f; induction l with
          | nil => simp
          | cons a as ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', ih, listGet]; omega
        rw [hlist_eq_range (0, (0, false, [])) gIdx, hlist_eq_range (0, false, []) lgtGroups, hgIdx_len]
        refine Finset.sum_congr rfl fun i1 hi1 => ?_
        have hi1' : i1 < lgtGroups.length := Finset.mem_range.mp hi1
        rw [hgIdx_get i1 hi1', hlist_eq_range (0, (0, false, [])) gIdx, hlist_eq_range (0, false, []) lgtGroups, hgIdx_len]
        refine Finset.sum_congr rfl fun i2 hi2 => ?_
        have hi2' : i2 < lgtGroups.length := Finset.mem_range.mp hi2
        rw [hgIdx_get i2 hi2']
        set g1 := listGet (0, false, []) lgtGroups i1
        set g2 := listGet (0, false, []) lgtGroups i2
        have hg1le : g1.1 ≤ 9 := of_decide_eq_true (List.all_eq_true.mp lgtGroups_len_ok g1 (listGet_mem _ lgtGroups hi1'))
        have hg2le : g2.1 ≤ 9 := of_decide_eq_true (List.all_eq_true.mp lgtGroups_len_ok g2 (listGet_mem _ lgtGroups hi2'))
        have hg1tags : ∀ w1 ∈ g1.2.2, w1.1 = g1.1 ∧ (w1.2.2 == 0) = g1.2.1 := fun w1 hw1 => by
          have h := List.all_eq_true.mp (List.all_eq_true.mp lgtGroups_tags_ok g1 (listGet_mem _ lgtGroups hi1')) w1 hw1
          simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h
        have hg2tags : ∀ w2 ∈ g2.2.2, w2.1 = g2.1 ∧ (w2.2.2 == 0) = g2.2.1 := fun w2 hw2 => by
          have h := List.all_eq_true.mp (List.all_eq_true.mp lgtGroups_tags_ok g2 (listGet_mem _ lgtGroups hi2')) w2 hw2
          simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h
        -- Compute `sA` and `sB` values for `k < 7`
        let sA := if y1 then [groupWtSum wGridLWLit g1.2.2, 0, 0, 0, 0, 0, 0] else getP1L p1TblL i1 mk1 (if y0 then g2.1 else 10) (y2 && g2.2.1)
        let sB := if x1 then [groupWtSum wGridLWLit g2.2.2, 0, 0, 0, 0, 0, 0] else getP1L p1TblL i2 mk2 (if x0 then g1.1 else 10) (x2 && g1.2.1)
        let cA (w1 : Nat × Nat × Nat) : Nat :=
          if y1 then 0 else getGrid3 pfGridLLit (min (if x0 then w1.1 else 10) (if y0 then g2.1 else 10))
            (min (if x1 then w1.2.1 else 15) (if y2 && g2.2.1 then 14 else 15)) (if x2 then w1.2.2 else 20)
        let cB (w2 : Nat × Nat × Nat) : Nat :=
          if x1 then 0 else getGrid3 pfGridLLit (min (if y0 then w2.1 else 10) (if x0 then g1.1 else 10))
            (min (if y1 then w2.2.1 else 15) (if x2 && g1.2.1 then 14 else 15)) (if y2 then w2.2.2 else 20)
        have hsA_val : sA.length = 7 ∧ ∀ k < 7, listGetN sA k = (g1.2.2.map fun w1 => wt3 w1 * (cA w1) ^ k).sum := by
          dsimp only [sA, cA, wt3]; cases hy1 : y1
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hgetP1L i1 mk1 _ _ hi1' h1lt (by split_ifs <;> omega)]
            exact hgroupPowSum_spec _ _ _ _ _ _
          · simp only [↓reduceIte, List.length_cons, List.length_nil, true_and]
            intro k hk; cases k with
            | zero => simp [listGetN, groupWtSum]
            | succ k' =>
              have h0 : listGetN [groupWtSum wGridLWLit g1.2.2, 0, 0, 0, 0, 0, 0] (k' + 1) = 0 := by
                have hk' : k' < 6 := by omega
                interval_cases k' <;> rfl
              rw [h0, zero_pow (Nat.succ_ne_zero k')]; simp
        have hsB_val : sB.length = 7 ∧ ∀ k < 7, listGetN sB k = (g2.2.2.map fun w2 => wt3 w2 * (cB w2) ^ k).sum := by
          dsimp only [sB, cB, wt3]; cases hx1 : x1
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hgetP1L i2 mk2 _ _ hi2' h2lt (by split_ifs <;> omega)]
            exact hgroupPowSum_spec _ _ _ _ _ _
          · simp only [↓reduceIte, List.length_cons, List.length_nil, true_and]
            intro k hk; cases k with
            | zero => simp [listGetN, groupWtSum]
            | succ k' =>
              have h0 : listGetN [groupWtSum wGridLWLit g2.2.2, 0, 0, 0, 0, 0, 0] (k' + 1) = 0 := by
                have hk' : k' < 6 := by omega
                interval_cases k' <;> rfl
              rw [h0, zero_pow (Nat.succ_ne_zero k')]; simp
        have hsAc_val := hshift_spec c23 sA hsA_val.1
        have hconv := (hconv_spec (shiftPowVec c23 sA) sB hsAc_val.1 hsB_val.1).2 (m - 1) (by omega)
        change listGetN (conv1to6 (shiftPowVec c23 sA) sB) (m - 1) = _
        rw [hconv, show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega]
        have hcongr_rhs : (g1.2.2.map fun w1 => (g2.2.2.map fun w2 =>
            wt3 w1 * wt3 w2 * ((cS3 mk1 mk2 w1 w2 + c23) + cS3 mk2 mk1 w2 w1) ^ m).sum).sum =
            (g1.2.2.map fun w1 => (g2.2.2.map fun w2 =>
              wt3 w1 * wt3 w2 * ((cA w1 + c23) + cB w2) ^ m).sum).sum := by
          refine congrArg List.sum (List.map_congr_left fun w1 hw1 => congrArg List.sum (List.map_congr_left fun w2 hw2 => ?_))
          obtain ⟨hw10, hw12⟩ := hg1tags w1 hw1
          obtain ⟨hw20, hw22⟩ := hg2tags w2 hw2
          have h1e : cS3 mk1 mk2 w1 w2 = cA w1 := by dsimp only [cS3, cA, x0, x1, x2, y0, y1, y2]; rw [hw20, hw22]
          have h2e : cS3 mk2 mk1 w2 w1 = cB w2 := by dsimp only [cS3, cB, x0, x1, x2, y0, y1, y2]; rw [hw10, hw12]
          rw [h1e, h2e]
        rw [hcongr_rhs]
        have hlist_sum_add : ∀ {α : Type} (ls : List α) (n : Nat) (f : α → Nat → Nat),
            (ls.map fun a => ∑ k ∈ Finset.range n, f a k).sum = ∑ k ∈ Finset.range n, (ls.map fun a => f a k).sum := by
          intro α ls n f; induction ls with
          | nil => simp
          | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib]
        have hexp (w1 w2 : Nat × Nat × Nat) :
            wt3 w1 * wt3 w2 * ((cA w1 + c23) + cB w2) ^ m =
            ∑ k ∈ Finset.range (m + 1), m.choose k * (wt3 w1 * (cA w1 + c23) ^ k) * (wt3 w2 * (cB w2) ^ (m - k)) := by
          rw [add_pow, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by simp only [Nat.cast_id]; ring
        simp_rw [hexp, hlist_sum_add]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [hsAc_val.2 k (by omega), hsB_val.2 (m - k) (by omega)]
        have hmul_list : ∀ {α : Type} (c : Nat) (ls : List α) (f : α → Nat),
            c * (ls.map f).sum = (ls.map fun a => c * f a).sum := by
          intro α c ls f; induction ls with | nil => simp | cons _ _ ih => simp [Nat.mul_add, ih]
        have hpow_cA : ∑ j ∈ Finset.range (k + 1), k.choose j * listGetN sA j * c23 ^ (k - j) =
            (g1.2.2.map fun w1 => wt3 w1 * (cA w1 + c23) ^ k).sum := by
          have h1 : ∀ j ∈ Finset.range (k + 1),
              k.choose j * listGetN sA j * c23 ^ (k - j) =
              (g1.2.2.map fun w1 => k.choose j * (wt3 w1 * (cA w1) ^ j) * c23 ^ (k - j)).sum := by
            intro j hj
            rw [hsA_val.2 j (by have := Finset.mem_range.mp hj; omega)]
            rw [Nat.mul_right_comm, hmul_list]
            refine congrArg List.sum (List.map_congr_left fun w1 _ => by ring)
          rw [Finset.sum_congr rfl h1, ← hlist_sum_add]
          refine congrArg List.sum (List.map_congr_left fun w1 _ => ?_)
          rw [add_pow, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp only [Nat.cast_id]; ring
        rw [hpow_cA]
        have hmulR : ∀ {α : Type} (ls : List α) (f : α → Nat) (c : Nat),
            (ls.map f).sum * c = (ls.map fun a => f a * c).sum := by
          intro α ls f c; induction ls with | nil => simp | cons _ _ ih => simp [Nat.add_mul, ih]
        rw [hmul_list (m.choose k), hmulR]
        refine congrArg List.sum (List.map_congr_left fun w1 _ => ?_)
        rw [hmul_list]
      let step2 (f : Nat → Nat → List Nat) (mk1 : Nat) (acc2 : List Int) (mk2 : Nat) : List Int :=
        let p1 := (mk1 &&& 1) + ((mk1 >>> 1) &&& 1) + ((mk1 >>> 2) &&& 1)
        let p2 := (mk2 &&& 1) + ((mk2 >>> 1) &&& 1) + ((mk2 >>> 2) &&& 1)
        let sg : Int := if (p1 + p2) % 2 = 1 then -1 else 1
        zipWithIN (fun x v => x + sg * (v : Int)) acc2 (f mk1 mk2)
      have hfold2 : ∀ (f : Nat → Nat → List Nat) (hf : ∀ a < 8, ∀ b < 8, (f a b).length = 6)
          (mk1 : Nat) (h1lt : mk1 < 8) (n : Nat) (hn : n ≤ 8) (acc : List Int), acc.length = 6 →
          ((List.range n).foldl (step2 f mk1) acc).length = 6 ∧
          listGet (0 : Int) ((List.range n).foldl (step2 f mk1) acc) (m - 1) =
            listGet 0 acc (m - 1) + ∑ mk2 ∈ Finset.range n,
              (if ((((mk1 &&& 1) + ((mk1 >>> 1) &&& 1) + ((mk1 >>> 2) &&& 1)) +
                    ((mk2 &&& 1) + ((mk2 >>> 1) &&& 1) + ((mk2 >>> 2) &&& 1))) % 2 = 1) then (-1 : Int) else 1) *
              (listGetN (f mk1 mk2) (m - 1) : Int) := by
        intro f hf mk1 h1lt n; induction n with
        | zero => intro _ acc hacc; simp [hacc]
        | succ n ih =>
          intro hn acc hacc
          have h1 := ih (by omega) acc hacc
          have hin := hf mk1 h1lt n (by omega)
          rw [List.range_succ (n := n), List.foldl_append, List.foldl_cons, List.foldl_nil]
          dsimp only [step2]
          refine ⟨by rw [zipWithIN_length, h1.1, hin]; rfl, ?_⟩
          rw [listGet_zipWithIN _ _ _ (by rw [h1.1]; omega) (by rw [hin]; omega), h1.2, Finset.sum_range_succ (n := n)]; ring
      have hfold1 : ∀ (f : Nat → Nat → List Nat) (hf : ∀ a < 8, ∀ b < 8, (f a b).length = 6)
          (n : Nat) (hn : n ≤ 8) (acc : List Int), acc.length = 6 →
          ((List.range n).foldl (fun a1 mk1 => (List.range 8).foldl (step2 f mk1) a1) acc).length = 6 ∧
          listGet (0 : Int) ((List.range n).foldl (fun a1 mk1 => (List.range 8).foldl (step2 f mk1) a1) acc) (m - 1) =
            listGet 0 acc (m - 1) + ∑ mk1 ∈ Finset.range n, ∑ mk2 ∈ Finset.range 8,
              (if ((((mk1 &&& 1) + ((mk1 >>> 1) &&& 1) + ((mk1 >>> 2) &&& 1)) +
                    ((mk2 &&& 1) + ((mk2 >>> 1) &&& 1) + ((mk2 >>> 2) &&& 1))) % 2 = 1) then (-1 : Int) else 1) *
              (listGetN (f mk1 mk2) (m - 1) : Int) := by
        intro f hf n; induction n with
        | zero => intro _ acc hacc; simp [hacc]
        | succ n ih =>
          intro hn acc hacc
          have h1 := ih (by omega) acc hacc
          have h2 := hfold2 f hf n (by omega) 8 le_rfl _ h1.1
          rw [List.range_succ (n := n), List.foldl_append, List.foldl_cons, List.foldl_nil]
          refine ⟨h2.1, ?_⟩
          rw [h2.2, h1.2, Finset.sum_range_succ (n := n)]; ring
      have hres := (hfold1 innerSum (fun a ha b hb => (hinnerSum_spec a b ha hb).1) 8 le_rfl [0, 0, 0, 0, 0, 0] rfl).2
      have hz0 : listGet (0 : Int) [0, 0, 0, 0, 0, 0] (m - 1) = 0 := by
        obtain ⟨k, hk⟩ : ∃ k, m - 1 = k := ⟨m - 1, rfl⟩
        rw [hk]
        have hk6 : k < 6 := by omega
        interval_cases k <;> rfl
      have htv_eq_gen : ∀ tbl : List (List (List (List (List Nat)))),
          tvL2L1Fast tbl =
            (List.range 8).foldl (fun a1 mk1 => (List.range 8).foldl (step2 (fun mk1 mk2 =>
              let x0 := (mk1 &&& 1) != 0; let x1 := (mk1 &&& 2) != 0; let x2 := (mk1 &&& 4) != 0
              let y0 := (mk2 &&& 1) != 0; let y1 := (mk2 &&& 2) != 0; let y2 := (mk2 &&& 4) != 0
              let c23 : Nat := if !x0 && !y0 then 2 * BGS_NL else 0
              gIdx.foldl (fun sg1 ⟨g1i, (a0g, a2zg, ws1)⟩ =>
                let u0 := if x0 then a0g else 10
                let u1r := x2 && a2zg
                let n1 := groupWtSum wGridLWLit ws1
                gIdx.foldl (fun sg2 ⟨g2i, (b0g, b2zg, ws2)⟩ =>
                  let v0 := if y0 then b0g else 10
                  let v1r := y2 && b2zg
                  let n2 := groupWtSum wGridLWLit ws2
                  let sA := if y1 then [n1, 0, 0, 0, 0, 0, 0] else getP1L tbl g1i mk1 v0 v1r
                  let sB := if x1 then [n2, 0, 0, 0, 0, 0, 0] else getP1L tbl g2i mk2 u0 u1r
                  let sAc := shiftPowVec c23 sA
                  zipWith2 (· + ·) sg2 (conv1to6 sAc sB)) sg1) [0, 0, 0, 0, 0, 0]) mk1) a1)
              [0, 0, 0, 0, 0, 0] := fun _ => rfl
      rw [htv_eq_gen p1TblL]
      change listGet (0 : Int) ((List.range 8).foldl (fun a1 mk1 => (List.range 8).foldl (step2 innerSum mk1) a1) [0, 0, 0, 0, 0, 0]) (m - 1) = _
      rw [hres, hz0, zero_add]
      refine Finset.sum_congr rfl fun mk1 hmk1 => Finset.sum_congr rfl fun mk2 hmk2 => ?_
      rw [(hinnerSum_spec mk1 mk2 (Finset.mem_range.mp hmk1) (Finset.mem_range.mp hmk2)).2]
    have hsum_comm_eq :
        ∑ mk1 ∈ Finset.range 8, ∑ mk2 ∈ Finset.range 8,
          (if ((((mk1 &&& 1) + ((mk1 >>> 1) &&& 1) + ((mk1 >>> 2) &&& 1)) +
                ((mk2 &&& 1) + ((mk2 >>> 1) &&& 1) + ((mk2 >>> 2) &&& 1))) % 2 = 1) then (-1 : Int) else 1) *
          ((∑ wp : ValidCW shapeL × ValidCW shapeL,
            W wp.1 * W wp.2 *
            ((cSingle mk1 mk2 wp.1 wp.2 + (if !((mk1 &&& 1) != 0) && !((mk2 &&& 1) != 0) then 2 * BGS_NL else 0)) +
             cSingle mk2 mk1 wp.2 wp.1) ^ m : Nat) : Int) =
        ∑ mk1 ∈ Finset.range 8, ∑ mk2 ∈ Finset.range 8, ∑ wp : ValidCW shapeL × ValidCW shapeL,
          ((W wp.1 * W wp.2 : Nat) : Int) *
          ((if ((((mk1 &&& 1) + ((mk1 >>> 1) &&& 1) + ((mk1 >>> 2) &&& 1)) +
                ((mk2 &&& 1) + ((mk2 >>> 1) &&& 1) + ((mk2 >>> 2) &&& 1))) % 2 = 1) then (-1 : Int) else 1) *
          ((((cSingle mk1 mk2 wp.1 wp.2 + (if !((mk1 &&& 1) != 0) && !((mk2 &&& 1) != 0) then 2 * BGS_NL else 0)) +
             cSingle mk2 mk1 wp.2 wp.1) ^ m : Nat) : Int)) := by
      refine Finset.sum_congr rfl fun mk1 _ => Finset.sum_congr rfl fun mk2 _ => ?_
      rw [Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun wp _ => by push_cast; ring
    rw [← hsum_comm_eq, ← hfast, tvL2_l1_ok, listGet_map_range (0 : Int) 6 _ (by omega), show m - 1 + 1 = m by omega]
  exact_mod_cast hcast

/-- Exact 2-target weighted Round-11 Mode 3 `L = 2` guarded + `lgt` local coverage upper bound
    at `2^256` precision (rank form, `WtL = 512`), valid for ALL `m = Fintype.card I`. -/
theorem lgtLocal2Bound256W (W : ValidCW shapeL → ℕ)
    (hW : ∀ w, W w = OccLocalWCutL.wtL.getD (enumCWL.idxOf (digOfL w)) 0)
    {R : Type*} [Fintype R] [Nonempty R] (word : R → ValidCW shapeL)
    (hword : ∀ a, mult word a = W a) (I : Type*) [Fintype I] :
    ((∑ x : (Fin 4 × R) × (Fin 4 × R),
        (Finset.univ.filter (fun p : I → Fin 4 × R =>
          (∀ j : Fin 3, ∃ i : I,
            priorMeetsLGT x.1.1 (fun k => ((word x.1.2).val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j) ∧
          (∀ j : Fin 3, ∃ i : I,
            priorMeetsLGT x.2.1 (fun k => ((word x.2.2).val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j))).card : ℚ) /
      ((4 * Fintype.card R : ℚ) ^ (Fintype.card I + 2))) ≤
      (tvL2_256 (Fintype.card I) : ℚ) / (PUNIT : ℚ) := by
  let m := Fintype.card I
  have hRcard : Fintype.card R = BGS_NL := by
    rw [card_eq_sum_mult word, funext hword, wsumL_total OccLocalWCutL.wtL rowL_len W hW, rowL_sum]
  have hR_pos : (0 : ℚ) < (Fintype.card R : ℚ) := by exact_mod_cast Fintype.card_pos
  have hden_pos : (0 : ℚ) < (4 * Fintype.card R : ℚ) ^ (m + 2) := by positivity
  by_cases hm0 : m = 0
  · have hEmpty : IsEmpty I := Fintype.card_eq_zero_iff.mp hm0
    have hzero : ∀ x : (Fin 4 × R) × (Fin 4 × R),
        (Finset.univ.filter (fun p : I → Fin 4 × R =>
          (∀ j : Fin 3, ∃ i : I, priorMeetsLGT x.1.1 (fun k => ((word x.1.2).val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j) ∧
          (∀ j : Fin 3, ∃ i : I, priorMeetsLGT x.2.1 (fun k => ((word x.2.2).val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j))).card = 0 := by
      intro x; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp; obtain ⟨i, _⟩ := (Finset.mem_filter.mp hp).2.1 f30; exact hEmpty.elim i
    simp only [hzero, Finset.sum_const_zero, Nat.cast_zero, zero_div]
    exact div_nonneg (Nat.cast_nonneg _) pUnit_pos_q.le
  · by_cases hm6 : m ≤ 6
    · have hreidx : (∑ x : (Fin 4 × R) × (Fin 4 × R),
          (Finset.univ.filter (fun p : I → Fin 4 × R =>
            (∀ j : Fin 3, ∃ i : I, priorMeetsLGT x.1.1 (fun k => ((word x.1.2).val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j) ∧
            (∀ j : Fin 3, ∃ i : I, priorMeetsLGT x.2.1 (fun k => ((word x.2.2).val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j))).card) =
          ∑ l1 : Fin 4, ∑ l2 : Fin 4, lgtPairNumR I word l1 l2 := by
        let e : ((Fin 4 × R) × (Fin 4 × R)) ≃ (Fin 4 × Fin 4) × (R × R) :=
          { toFun := fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2))
            invFun := fun y => ((y.1.1, y.2.1), (y.1.2, y.2.2))
            left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
        refine (Fintype.sum_equiv e _ (fun y => (Finset.univ.filter (fun p : I → Fin 4 × R =>
          (∀ j : Fin 3, ∃ i : I, priorMeetsLGT y.1.1 (fun k => ((word y.2.1).val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j) ∧
          (∀ j : Fin 3, ∃ i : I, priorMeetsLGT y.1.2 (fun k => ((word y.2.2).val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j))).card) (fun _ => rfl)).trans ?_
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; rfl
      have hsym : ∑ l1 : Fin 4, ∑ l2 : Fin 4, lgtPairNumR I word l1 l2 =
          4 * (tvL2NumL0.getD m 0 + tvL2NumL1.getD m 0 + 2 * tvL2NumL2.getD m 0) := by
        have hper (l1 : Fin 4) : ∑ l2 : Fin 4, lgtPairNumR I word l1 l2 =
            tvL2NumL0.getD m 0 + tvL2NumL1.getD m 0 + 2 * tvL2NumL2.getD m 0 := by
          let ex : Fin 4 ≃ Fin 4 :=
            { toFun := fun x => x ^^^ l1, invFun := fun x => x ^^^ l1,
              left_inv := fin4_xor_cancel l1, right_inv := fin4_xor_cancel l1 }
          rw [Fintype.sum_equiv ex _ (fun l2 => lgtPairNumR I word ⟨0, by decide⟩ l2) (fun l2 => by
            have h := lgtPairNumR_xor I word l1 l1 l2
            rw [fin4_xor_self l1] at h; exact h.symm)]
          rw [Fin.sum_univ_four]
          change lgtPairNumR I word ⟨0, by decide⟩ ⟨0, by decide⟩ + lgtPairNumR I word ⟨0, by decide⟩ ⟨1, by decide⟩ +
            lgtPairNumR I word ⟨0, by decide⟩ ⟨2, by decide⟩ + lgtPairNumR I word ⟨0, by decide⟩ ⟨3, by decide⟩ = _
          rw [lgtPairNumR_03_eq_02,
              lgtPairNumR_00_eq W hW word hword (by omega) hm6,
              lgtPairNumR_01_eq W hW word hword (by omega) hm6,
              lgtPairNumR_02_eq W hW word hword (by omega) hm6]
          ring
        simp_rw [hper, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [← Nat.cast_sum, hreidx, hsym]
      have hcert := of_decide_eq_true (List.all_eq_true.mp tvL2_256_cert (m - 1) (List.mem_range.mpr (by omega)))
      rw [show m - 1 + 1 = m by omega] at hcert
      rw [div_le_div_iff₀ hden_pos pUnit_pos_q]
      have hden_eq : (4 * Fintype.card R : ℚ) ^ (m + 2) = 4 * ((4 ^ (m + 1) * BGS_NL ^ (m + 2) : Nat) : ℚ) := by
        rw [hRcard]; push_cast; rw [mul_pow, show (4 : ℚ) ^ (m + 2) = 4 * (4 : ℚ) ^ (m + 1) by rw [pow_succ]; ring]; ring
      rw [hden_eq]
      have hcert_q : ((tvL2NumL0.getD m 0 + tvL2NumL1.getD m 0 + 2 * tvL2NumL2.getD m 0 : Nat) : ℚ) * (PUNIT : ℚ) ≤
          (tvL2_256 m : ℚ) * ((4 ^ (m + 1) * BGS_NL ^ (m + 2) : Nat) : ℚ) := by exact_mod_cast hcert
      change ((4 * (tvL2NumL0.getD m 0 + tvL2NumL1.getD m 0 + 2 * tvL2NumL2.getD m 0) : Nat) : ℚ) * (PUNIT : ℚ) ≤
          (tvL2_256 m : ℚ) * (4 * ((4 ^ (m + 1) * BGS_NL ^ (m + 2) : Nat) : ℚ))
      push_cast at hcert_q ⊢; linarith
    · have htv : tvL2_256 m = PUNIT := by unfold tvL2_256; rw [if_neg (by omega)]
      rw [htv, div_self pUnit_pos_q.ne', div_le_one hden_pos]
      have hle : (∑ x : (Fin 4 × R) × (Fin 4 × R),
          (Finset.univ.filter (fun p : I → Fin 4 × R =>
            (∀ j : Fin 3, ∃ i : I, priorMeetsLGT x.1.1 (fun k => ((word x.1.2).val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j) ∧
            (∀ j : Fin 3, ∃ i : I, priorMeetsLGT x.2.1 (fun k => ((word x.2.2).val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j))).card) ≤
          (4 * Fintype.card R) ^ (m + 2) := by
        calc _ ≤ ∑ _x : (Fin 4 × R) × (Fin 4 × R), Fintype.card (I → Fin 4 × R) :=
              Finset.sum_le_sum fun _ _ => (Finset.card_le_univ _).trans_eq Finset.card_univ
          _ = (4 * Fintype.card R) ^ (m + 2) := by
              simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod,
                Fintype.card_fun, Fintype.card_fin]; ring
      exact_mod_cast hle

end ClassicalPairLocal

end ShrincsGolfCandidate.M167_2832.PairDPLocalCert

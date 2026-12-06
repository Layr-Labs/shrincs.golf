import ShrincsGolfCandidate.Cubic3S.Security.Sim.PRTail
import ShrincsGolfCandidate.Cubic3S.Security.Sim.BlindSimSign
import ShrincsGolfCandidate.Cubic3S.Security.Sim.Trim

/-!
# Cubic3S Track S3: Global Reduction from `REJ_CAP = 11` Capped `signIdeal` to `signPlain` (`Sim/CapReduce.lean`)

Because `Cubic3S` memoizes **all 4 layers** `L0..L3` in `BadList` (`REJ_CAP = 11`, i.e., `12` distinct
failed blocks before aborting), every cap-hit event yields a `Nodup` length-`12` block list `β`.
Combining `PRTail`'s `GoodKey` concentration (`k_fail = [51, 16, 9, 6]`, tail `≤ 4 · 2^-172`,
`good ≥ MIN_SURVIVORS = 127,502,639,566`) with the product sum over all length-`12` block sequences
(`(4 · HT_INST / MIN_SURVIVORS)^12 · 2^256 · 2^(-36·12) ≤ 2^-136`), we prove:
```lean
Pr[= true | (simulateQ shared (gameTrimmed idealProgram Q adv)).run' ∅] ≤
  Pr[= true | (simulateQ shared (gameTrimmed (progWith signPlain) Q adv)).run' ∅] +
    ENNReal.ofReal ((1 / 2 : ℝ) ^ 135)
```
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Sim

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Wire
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Scheme
open ShrincsGolfCandidate.Lib.FiniteTable
open ShrincsGolfCandidate.Lib.BudgetsInfra (card_bitVec_any evalWithAnswerFn_hQuery)
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 65536
set_option linter.constructorNameAsVariable false

attribute [local irreducible] footprint tableDraw extend
attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal M_FTS

/-! ### 1. Event-Sequence Counting Bound (`EB`, `card_EB_le`) & Dependent Product Counting -/

/-- Event-sequence predicate: before any coordinate satisfies `G`, the predicates in `As` occur in order. -/
def EB (G : BitVec 256 → Prop) : List (BitVec 256 → Prop) → List (BitVec 256) → Prop
  | [], _ => True
  | _ :: _, [] => False
  | A :: As, u :: us => (A u ∧ EB G As us) ∨ (¬ G u ∧ EB G (A :: As) us)

open Classical in
theorem card_EB_le {α : Type} [Fintype α] [DecidableEq α]
    (G : BitVec 256 → Prop) (hG : Fintype.card {u : BitVec 256 // G u} ≠ 0) :
    ∀ (qs : List α), qs.Nodup →
      ∀ (As : List (BitVec 256 → Prop)),
        (Fintype.card {gm : α → BitVec 256 // EB G As (qs.map gm)} : ENNReal) ≤
          (As.map fun A => (Fintype.card {u : BitVec 256 // A u} : ENNReal) /
            (Fintype.card {u : BitVec 256 // G u} : ENNReal)).prod *
            (Fintype.card (α → BitVec 256) : ENNReal) := by
  intro qs
  induction qs with
  | nil =>
    intro _ As
    cases As with
    | nil =>
      simp only [List.map_nil, List.prod_nil, one_mul, Fintype.card_subtype]
      exact Nat.cast_le.mpr (Finset.card_le_univ _)
    | cons A As' =>
      have hempty : Fintype.card {gm : α → BitVec 256 // EB G (A :: As') ([].map gm)} = 0 := by
        rw [Fintype.card_eq_zero_iff]
        exact ⟨fun ⟨_, h⟩ => h⟩
      rw [hempty, Nat.cast_zero]; exact zero_le
  | cons q rest ih =>
    intro hnodup As
    obtain ⟨hqnot, hrest⟩ := List.nodup_cons.mp hnodup
    cases As with
    | nil =>
      simp only [List.map_nil, List.prod_nil, one_mul, Fintype.card_subtype]
      exact Nat.cast_le.mpr (Finset.card_le_univ _)
    | cons A As' =>
      let eSplit : (α → BitVec 256) ≃ BitVec 256 × ({x : α // x ≠ q} → BitVec 256) :=
        { toFun := fun gm => (gm q, fun x => gm x.1)
          invFun := fun p x => if hx : x = q then p.1 else p.2 ⟨x, hx⟩
          left_inv := fun gm => by funext x; by_cases hx : x = q <;> simp [hx]
          right_inv := fun p => Prod.ext (by simp) (by funext ⟨x, hx⟩; simp [hx]) }
      let rest' : List {x : α // x ≠ q} :=
        rest.pmap (fun x (hx : x ≠ q) => ⟨x, hx⟩) (fun x hx hxq => hqnot (hxq ▸ hx))
      have hmap_aux : ∀ (l : List α) (hl : ∀ x ∈ l, x ≠ q) (gm : α → BitVec 256),
          l.map gm = (l.pmap (fun x (hx : x ≠ q) => (⟨x, hx⟩ : {x : α // x ≠ q})) hl).map (fun x => gm x.1) := by
        intro l
        induction l with
        | nil => intro _ _; rfl
        | cons y ys ihy =>
          intro hl gm
          simp only [List.map_cons, List.pmap]
          congr 1
          exact ihy _ gm
      have hmap_eq : ∀ gm : α → BitVec 256,
          rest.map gm = rest'.map (fun x : {x : α // x ≠ q} => gm x.1) :=
        fun gm => hmap_aux rest (fun x hx hxq => hqnot (hxq ▸ hx)) gm
      have hmap_inv : ∀ (u : BitVec 256) (gm' : {x : α // x ≠ q} → BitVec 256),
          rest.map (eSplit.symm (u, gm')) = rest'.map gm' := by
        intro u gm'
        rw [hmap_eq]
        refine List.map_congr_left fun x _ => ?_
        simp [eSplit, x.2]
      have hcard_all : (Fintype.card (α → BitVec 256) : ENNReal) =
          (Fintype.card (BitVec 256) : ENNReal) * (Fintype.card ({x : α // x ≠ q} → BitVec 256) : ENNReal) := by
        rw [Fintype.card_congr eSplit, Fintype.card_prod, Nat.cast_mul]
      have hcard_sub : Fintype.card {gm : α → BitVec 256 // EB G (A :: As') ((q :: rest).map gm)} ≤
          Fintype.card {u : BitVec 256 // A u} * Fintype.card {gm' : {x : α // x ≠ q} → BitVec 256 // EB G As' (rest'.map gm')} +
          Fintype.card {u : BitVec 256 // ¬ G u} * Fintype.card {gm' : {x : α // x ≠ q} → BitVec 256 // EB G (A :: As') (rest'.map gm')} := by
        have heq1 : Fintype.card {gm : α → BitVec 256 // EB G (A :: As') ((q :: rest).map gm)} =
            (Finset.univ.filter fun p : BitVec 256 × ({x : α // x ≠ q} → BitVec 256) =>
              (A p.1 ∧ EB G As' (rest'.map p.2)) ∨ (¬ G p.1 ∧ EB G (A :: As') (rest'.map p.2))).card := by
          rw [← Fintype.card_subtype]
          refine Fintype.card_congr (eSplit.subtypeEquiv fun gm => ?_)
          simp only [List.map_cons, EB, eSplit, Equiv.coe_fn_mk, hmap_eq gm]
        rw [heq1]
        have hsub : (Finset.univ.filter fun p : BitVec 256 × ({x : α // x ≠ q} → BitVec 256) =>
              (A p.1 ∧ EB G As' (rest'.map p.2)) ∨ (¬ G p.1 ∧ EB G (A :: As') (rest'.map p.2))) ⊆
            ((Finset.univ.filter A) ×ˢ (Finset.univ.filter fun gm' => EB G As' (rest'.map gm'))) ∪
            ((Finset.univ.filter fun u => ¬ G u) ×ˢ (Finset.univ.filter fun gm' => EB G (A :: As') (rest'.map gm'))) := by
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_product] at hp ⊢
          exact hp
        calc _ ≤ _ := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          _ = _ := by
              rw [Finset.card_product, Finset.card_product,
                  ← Fintype.card_subtype, ← Fintype.card_subtype,
                  ← Fintype.card_subtype, ← Fintype.card_subtype]
      have h_ih_tail := @ih hrest As'
      -- Apply IH directly to `rest'` via lifting `{x // x ≠ q} → BitVec 256` to `α → BitVec 256`!
      have hlift : ∀ (Bs : List (BitVec 256 → Prop)),
          (Fintype.card {gm' : {x : α // x ≠ q} → BitVec 256 // EB G Bs (rest'.map gm')} : ENNReal) ≤
            (Bs.map fun B => (Fintype.card {u : BitVec 256 // B u} : ENNReal) /
              (Fintype.card {u : BitVec 256 // G u} : ENNReal)).prod *
              (Fintype.card ({x : α // x ≠ q} → BitVec 256) : ENNReal) := by
        intro Bs
        have hmul_eq : Fintype.card {gm : α → BitVec 256 // EB G Bs (rest.map gm)} =
            Fintype.card (BitVec 256) * Fintype.card {gm' : {x : α // x ≠ q} → BitVec 256 // EB G Bs (rest'.map gm')} := by
          rw [← Fintype.card_prod]
          refine Fintype.card_congr
            { toFun := fun ⟨gm, hgm⟩ => (gm q, ⟨fun x => gm x.1, by rwa [← hmap_eq gm]⟩)
              invFun := fun ⟨u, ⟨gm', hgm'⟩⟩ => ⟨eSplit.symm (u, gm'), by rwa [hmap_inv u gm']⟩
              left_inv := fun ⟨gm, _⟩ => Subtype.ext (eSplit.left_inv gm)
              right_inv := fun ⟨u, ⟨gm', _⟩⟩ => Prod.ext (by simp [eSplit]) (Subtype.ext (by funext ⟨x, hx⟩; simp [eSplit, hx])) }
        have hihB := ih hrest Bs
        rw [hmul_eq, Nat.cast_mul, hcard_all] at hihB
        have hbv0 : (Fintype.card (BitVec 256) : ENNReal) ≠ 0 := by
          rw [card_bitVec_any]; positivity
        have hbvT : (Fintype.card (BitVec 256) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
        have hcancel : (Fintype.card (BitVec 256) : ENNReal)⁻¹ * (Fintype.card (BitVec 256) : ENNReal) = 1 :=
          ENNReal.inv_mul_cancel hbv0 hbvT
        have hinv := mul_le_mul' (le_refl (Fintype.card (BitVec 256) : ENNReal)⁻¹) hihB
        calc (Fintype.card {gm' : {x : α // x ≠ q} → BitVec 256 // EB G Bs (rest'.map gm')} : ENNReal)
            = 1 * _ := (one_mul _).symm
          _ = ((Fintype.card (BitVec 256) : ENNReal)⁻¹ * (Fintype.card (BitVec 256) : ENNReal)) * _ := by rw [hcancel]
          _ = (Fintype.card (BitVec 256) : ENNReal)⁻¹ * ((Fintype.card (BitVec 256) : ENNReal) * _) := by rw [mul_assoc]
          _ ≤ _ := hinv
          _ = ((Fintype.card (BitVec 256) : ENNReal)⁻¹ * (Fintype.card (BitVec 256) : ENNReal)) *
                ((Bs.map fun B => (Fintype.card {u : BitVec 256 // B u} : ENNReal) /
                  (Fintype.card {u : BitVec 256 // G u} : ENNReal)).prod *
                  (Fintype.card ({x : α // x ≠ q} → BitVec 256) : ENNReal)) := by ring
          _ = _ := by rw [hcancel, one_mul]
      have h1 := hlift As'
      have h2 := hlift (A :: As')
      set cA : ENNReal := (Fintype.card {u : BitVec 256 // A u} : ENNReal)
      set cG : ENNReal := (Fintype.card {u : BitVec 256 // G u} : ENNReal)
      set cNG : ENNReal := (Fintype.card {u : BitVec 256 // ¬ G u} : ENNReal)
      set cN : ENNReal := (Fintype.card ({x : α // x ≠ q} → BitVec 256) : ENNReal)
      set Pr : ENNReal := (As'.map fun B => (Fintype.card {u : BitVec 256 // B u} : ENNReal) / cG).prod
      have hcG0 : cG ≠ 0 := Nat.cast_ne_zero.mpr hG
      have hcGT : cG ≠ ⊤ := ENNReal.natCast_ne_top _
      have hsumG : cG + cNG = Fintype.card (BitVec 256) := by
        have hcompl := Fintype.card_subtype_compl G
        have hle := Fintype.card_subtype_le G
        have hnat : Fintype.card {u : BitVec 256 // G u} + Fintype.card {u : BitVec 256 // ¬ G u} =
            Fintype.card (BitVec 256) := by omega
        have hcast := congrArg (Nat.cast (R := ENNReal)) hnat
        rw [Nat.cast_add] at hcast
        exact hcast
      have hcA_eq : cA = cG * (cA / cG) := by
        rw [div_eq_mul_inv, mul_left_comm, ENNReal.mul_inv_cancel hcG0 hcGT, mul_one]
      calc (Fintype.card {gm : α → BitVec 256 // EB G (A :: As') ((q :: rest).map gm)} : ENNReal)
          ≤ cA * (Fintype.card {gm' : {x : α // x ≠ q} → BitVec 256 // EB G As' (rest'.map gm')} : ENNReal) +
            cNG * (Fintype.card {gm' : {x : α // x ≠ q} → BitVec 256 // EB G (A :: As') (rest'.map gm')} : ENNReal) := by
              have h := Nat.cast_le (α := ENNReal).mpr hcard_sub
              simp only [Nat.cast_add, Nat.cast_mul] at h
              exact h
        _ ≤ cA * (Pr * cN) + cNG * (((cA / cG) * Pr) * cN) := by
              refine add_le_add (mul_le_mul' le_rfl h1) (mul_le_mul' le_rfl ?_)
              rw [List.map_cons, List.prod_cons] at h2
              exact h2
        _ = (cG * (cA / cG) + cNG * (cA / cG)) * (Pr * cN) := by
              calc cA * (Pr * cN) + cNG * (((cA / cG) * Pr) * cN)
                  = (cG * (cA / cG)) * (Pr * cN) + cNG * (((cA / cG) * Pr) * cN) := by rw [← hcA_eq]
                _ = (cG * (cA / cG) + cNG * (cA / cG)) * (Pr * cN) := by ring
        _ = (cG + cNG) * ((cA / cG) * Pr) * cN := by ring
        _ = ((cA / cG) * Pr) * ((Fintype.card (BitVec 256) : ENNReal) * cN) := by rw [hsumG]; ring
        _ = _ := by rw [hcard_all, List.map_cons, List.prod_cons]

open Classical in
theorem card_fun_forall_dep {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (Bad : α → BitVec 256 → Prop) :
    (Fintype.card {g : α → BitVec 256 // ∀ q ∈ S, Bad q (g q)} : ENNReal) =
      (∏ q ∈ S, (Fintype.card {u : BitVec 256 // Bad q u} : ENNReal) / (2 : ENNReal) ^ 256) *
        (Fintype.card (α → BitVec 256) : ENNReal) := by
  let e : {g : α → BitVec 256 // ∀ q ∈ S, Bad q (g q)} ≃
      ((q : {x : α // x ∈ S}) → {u : BitVec 256 // Bad q.1 u}) × ({x : α // x ∉ S} → BitVec 256) :=
    { toFun := fun ⟨g, hg⟩ => (fun q => ⟨g q.1, hg q.1 q.2⟩, fun q => g q.1)
      invFun := fun ⟨f1, f2⟩ =>
        ⟨fun x => if hx : x ∈ S then (f1 ⟨x, hx⟩).1 else f2 ⟨x, hx⟩,
         fun x hx => by simp only [hx, ↓reduceDIte]; exact (f1 ⟨x, hx⟩).2⟩
      left_inv := fun ⟨g, _⟩ => by apply Subtype.ext; funext x; by_cases hx : x ∈ S <;> simp [hx]
      right_inv := fun ⟨f1, f2⟩ => Prod.ext
        (funext fun ⟨x, hx⟩ => Subtype.ext (by simp [hx]))
        (funext fun ⟨x, hx⟩ => by simp [hx]) }
  have hpi : Fintype.card ((q : {x : α // x ∈ S}) → {u : BitVec 256 // Bad q.1 u}) =
      ∏ q ∈ S, Fintype.card {u : BitVec 256 // Bad q u} := by
    rw [Fintype.card_pi, ← Finset.prod_coe_sort S]
  have hrest : Fintype.card ({x : α // x ∉ S} → BitVec 256) = (2 ^ 256) ^ (Fintype.card α - S.card) := by
    rw [Fintype.card_fun, card_bitVec_any, Fintype.card_subtype_compl, Fintype.card_coe]
  have hall : (Fintype.card (α → BitVec 256) : ENNReal) =
      ((2 : ENNReal) ^ 256) ^ S.card * ((2 : ENNReal) ^ 256) ^ (Fintype.card α - S.card) := by
    have hle : S.card ≤ Fintype.card α := Finset.card_le_univ S
    rw [Fintype.card_fun, card_bitVec_any, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
        ← pow_add, Nat.add_sub_of_le hle]
  rw [Fintype.card_congr e, Fintype.card_prod, hpi, hrest, Nat.cast_mul, Nat.cast_prod,
      Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, hall]
  have hprod_div : (∏ q ∈ S, (Fintype.card {u : BitVec 256 // Bad q u} : ENNReal) / (2 : ENNReal) ^ 256) *
      ((2 : ENNReal) ^ 256) ^ S.card = ∏ q ∈ S, (Fintype.card {u : BitVec 256 // Bad q u} : ENNReal) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    exact ENNReal.div_mul_cancel (by positivity) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  rw [← mul_assoc, hprod_div]

private theorem card_fun_ne_zero (α : Type) [Fintype α] [DecidableEq α] :
    (Fintype.card (α → BitVec 256) : ENNReal) ≠ 0 := by
  exact Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')

private theorem card_filter_prod {α β : Type} [Fintype α] [Fintype β] (P : α × β → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = ∑ b : β, (Finset.univ.filter fun a : α => P (a, b)).card := by
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.card_filter]

private theorem prod_ite_le {α : Type} (P : α → Prop) [DecidablePred P] (w : α → ENNReal)
    (f : α → ENNReal) (c : ENNReal) :
    ∀ (β : List α) (k : ℕ), β.length = k →
      (∀ b ∈ β, f b ≤ (if P b then w b else 0) * c) →
      (β.map f).prod ≤ (if ∀ b ∈ β, P b then (β.map w).prod else 0) * c ^ k := by
  intro β
  induction β with
  | nil =>
    intro k hk _; subst hk; simp
  | cons b β ih =>
    intro k hk hf
    cases k with
    | zero => simp at hk
    | succ k' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hk
      have hb := hf b (List.mem_cons_self ..)
      have htl := ih k' hk (fun x hx => hf x (List.mem_cons_of_mem b hx))
      simp only [List.map_cons, List.prod_cons, pow_succ']
      by_cases hP : P b
      · rw [if_pos hP] at hb
        by_cases hall : ∀ x ∈ β, P x
        · rw [if_pos hall] at htl
          rw [if_pos (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact hP; exact hall x hx)]
          calc f b * (β.map f).prod
              ≤ (w b * c) * ((β.map w).prod * c ^ k') := mul_le_mul' hb htl
            _ = w b * (β.map w).prod * (c * c ^ k') := by ring
        · rw [if_neg hall, zero_mul] at htl
          rw [if_neg (fun H => hall fun x hx => H x (List.mem_cons_of_mem b hx)), zero_mul]
          have h0 : (β.map f).prod = 0 := le_antisymm htl zero_le
          rw [h0, mul_zero]
      · rw [if_neg hP, zero_mul] at hb
        rw [if_neg (fun H => hP (H b (List.mem_cons_self ..))), zero_mul]
        have h0 : f b = 0 := le_antisymm hb zero_le
        rw [h0, zero_mul]

/-! ### 2. All-Layer Blocks (`L0..L3`), `NodupSeqs 12`, & Tight Cap Certificate (`≤ 2^-135`) -/

/-- A layer-leaf block `(l, x)` with `l : Fin D_LAYERS` and `x < prLeaves l`. -/
abbrev Block := Fin D_LAYERS × ℕ

/-- The finite set of all active `(l, x)` blocks across all 4 HT layers. -/
noncomputable def Blocks : Finset Block := by
  classical
  exact Finset.univ.biUnion fun l : Fin D_LAYERS => (Finset.range (prLeaves l)).image fun x => (l, x)

theorem mem_Blocks {b : Block} : b ∈ Blocks ↔ b.2 < prLeaves b.1 := by
  classical
  unfold Blocks
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨l, x, hx, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact hx
  · intro hx; exact ⟨b.1, b.2, hx, rfl⟩

/-- Number of global positions covered by block `b = (l, x)`. -/
def bw (b : Block) : ℕ := 2 ^ htBitOffset b.1.val

theorem sum_Blocks_bw : ∑ b ∈ Blocks, (bw b : ENNReal) = ((4 * HT_INST : ℕ) : ENNReal) := by
  classical
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin D_LAYERS))
      (fun l => (Finset.range (prLeaves l)).image fun x => (l, x)) := by
    intro l1 _ l2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro b h1 h2
    obtain ⟨x1, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨x2, _, h2'⟩ := Finset.mem_image.mp h2
    exact hne (Prod.mk.inj h2').1.symm
  unfold Blocks
  rw [Finset.sum_biUnion hdisj]
  have hlayer : ∀ l : Fin D_LAYERS,
      ∑ b ∈ (Finset.range (prLeaves l)).image (fun x => (l, x)), (bw b : ENNReal) = (HT_INST : ENNReal) := by
    intro l
    rw [Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).2)]
    simp only [bw, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Nat.cast_mul]
    congr 1
    fin_cases l <;> decide
  rw [Finset.sum_congr rfl fun l _ => hlayer l, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Nat.cast_mul]
  rfl

/-- All length-`k` sequences of blocks from `Blocks`. -/
noncomputable def AllSeqs : ℕ → Finset (List Block)
  | 0 => {[]}
  | k + 1 => by
      classical
      exact Blocks.biUnion fun b => (AllSeqs k).image (b :: ·)

theorem mem_AllSeqs : ∀ (k : ℕ) (β : List Block),
    β ∈ AllSeqs k ↔ β.length = k ∧ ∀ b ∈ β, b ∈ Blocks := by
  intro k
  induction k with
  | zero =>
    intro β
    simp only [AllSeqs, Finset.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hl, _⟩; exact List.eq_nil_of_length_eq_zero hl
  | succ k ih =>
    intro β
    classical
    simp only [AllSeqs, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨b, hb, β', hβ', rfl⟩
      obtain ⟨hlen, hall⟩ := (ih β').mp hβ'
      refine ⟨by simp [hlen], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hb
      · exact hall x hx
    · rintro ⟨hlen, hall⟩
      cases β with
      | nil => simp at hlen
      | cons b β' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        exact ⟨b, hall b (List.mem_cons_self ..), β',
          (ih β').mpr ⟨hlen, fun x hx => hall x (List.mem_cons_of_mem b hx)⟩, rfl⟩

/-- All `Nodup` length-`k` block sequences from `Blocks`. -/
noncomputable def NodupSeqs (k : ℕ) : Finset (List Block) := by
  classical
  exact (AllSeqs k).filter List.Nodup

theorem mem_NodupSeqs (k : ℕ) (β : List Block) :
    β ∈ NodupSeqs k ↔ β.length = k ∧ β.Nodup ∧ ∀ b ∈ β, b ∈ Blocks := by
  classical
  unfold NodupSeqs
  rw [Finset.mem_filter, mem_AllSeqs]
  tauto

theorem nodupSeqs_subset_allSeqs (k : ℕ) : NodupSeqs k ⊆ AllSeqs k := by
  classical
  unfold NodupSeqs
  exact Finset.filter_subset _ _

theorem sum_AllSeqs_prod_bw : ∀ k : ℕ,
    ∑ β ∈ AllSeqs k, (β.map fun b => (bw b : ENNReal)).prod = (((4 * HT_INST : ℕ) : ENNReal)) ^ k := by
  intro k
  induction k with
  | zero => simp [AllSeqs]
  | succ k ih =>
    classical
    simp only [AllSeqs]
    have hdisj : Set.PairwiseDisjoint (Blocks : Set Block) (fun b => (AllSeqs k).image (b :: ·)) := by
      intro b1 _ b2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro β h1 h2
      obtain ⟨β1, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨β2, _, h2'⟩ := Finset.mem_image.mp h2
      exact hne (List.cons.inj h2').1.symm
    rw [Finset.sum_biUnion hdisj]
    have hterm : ∀ b ∈ Blocks,
        ∑ β ∈ (AllSeqs k).image (b :: ·), (β.map fun x => (bw x : ENNReal)).prod =
          (bw b : ENNReal) * (((4 * HT_INST : ℕ) : ENNReal)) ^ k := by
      intro b _
      rw [Finset.sum_image (fun β1 _ β2 _ h => (List.cons.inj h).2)]
      simp only [List.map_cons, List.prod_cons, ← Finset.mul_sum, ih]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_Blocks_bw, pow_succ']

attribute [irreducible] Blocks AllSeqs NodupSeqs

set_option exponentiation.threshold 2000 in
/-- Exact integer certificate: `2^256 · (4·HT_INST)^12 · 2^136 ≤ MIN_SURVIVORS^12 · 2^(36·12)`. -/
theorem cap_nat_cert :
    (4 * HT_INST) ^ (REJ_CAP + 1) * 2 ^ 392 ≤ MIN_SURVIVORS ^ (REJ_CAP + 1) * 2 ^ (PR_BITS * (REJ_CAP + 1)) := by
  have h1 : 4 * HT_INST ≤ 5 * MIN_SURVIVORS := by unfold HT_INST MIN_SURVIVORS; decide
  have h2 : 5 ^ (REJ_CAP + 1) ≤ 2 ^ 40 := by unfold REJ_CAP; decide
  calc (4 * HT_INST) ^ (REJ_CAP + 1) * 2 ^ 392
      ≤ (5 * MIN_SURVIVORS) ^ (REJ_CAP + 1) * 2 ^ 392 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 _)
    _ = MIN_SURVIVORS ^ (REJ_CAP + 1) * (5 ^ (REJ_CAP + 1) * 2 ^ 392) := by
        rw [mul_pow, mul_comm (5 ^ (REJ_CAP + 1)), mul_assoc]
    _ ≤ MIN_SURVIVORS ^ (REJ_CAP + 1) * (2 ^ 40 * 2 ^ 392) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
    _ = MIN_SURVIVORS ^ (REJ_CAP + 1) * 2 ^ (PR_BITS * (REJ_CAP + 1)) := by
        rw [← pow_add]; unfold PR_BITS REJ_CAP; rfl

theorem cap_tail_le :
    (2 : ENNReal) ^ 256 *
      (((MIN_SURVIVORS : ENNReal)⁻¹) ^ (REJ_CAP + 1) *
        ((((4 * HT_INST : ℕ) : ENNReal) ^ (REJ_CAP + 1)) *
          (((2 : ENNReal) ^ PR_BITS)⁻¹) ^ (REJ_CAP + 1))) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ 136) := by
  have hN := cap_nat_cert
  have hR : ENNReal.ofReal ((1 / 2 : ℝ) ^ 136) = ((2 : ENNReal) ^ 136)⁻¹ := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
    simp [ENNReal.inv_pow]
  have hNe : (((4 * HT_INST) ^ (REJ_CAP + 1) * 2 ^ 392 : ℕ) : ENNReal) ≤
      ((MIN_SURVIVORS ^ (REJ_CAP + 1) * 2 ^ (PR_BITS * (REJ_CAP + 1)) : ℕ) : ENNReal) := by
    exact_mod_cast hN
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hNe
  rw [hR, ENNReal.le_inv_iff_mul_le, ← ENNReal.inv_pow, ← ENNReal.inv_pow]
  have h2pow : ((2 : ENNReal) ^ PR_BITS) ^ (REJ_CAP + 1) = (2 : ENNReal) ^ (PR_BITS * (REJ_CAP + 1)) := by
    rw [← pow_mul]
  rw [h2pow]
  have hgpos : (MIN_SURVIVORS : ENNReal) ^ (REJ_CAP + 1) ≠ 0 := by unfold MIN_SURVIVORS; positivity
  have hgtop : (MIN_SURVIVORS : ENNReal) ^ (REJ_CAP + 1) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  have h2pos : (2 : ENNReal) ^ (PR_BITS * (REJ_CAP + 1)) ≠ 0 := by positivity
  have h2top : (2 : ENNReal) ^ (PR_BITS * (REJ_CAP + 1)) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  calc (2 : ENNReal) ^ 256 *
          (((MIN_SURVIVORS : ENNReal) ^ (REJ_CAP + 1))⁻¹ *
            ((((4 * HT_INST : ℕ) : ENNReal) ^ (REJ_CAP + 1)) *
              ((2 : ENNReal) ^ (PR_BITS * (REJ_CAP + 1)))⁻¹)) * (2 : ENNReal) ^ 136
      = (((4 * HT_INST : ℕ) : ENNReal) ^ (REJ_CAP + 1) * ((2 : ENNReal) ^ 256 * (2 : ENNReal) ^ 136)) *
          (((MIN_SURVIVORS : ENNReal) ^ (REJ_CAP + 1))⁻¹ * ((2 : ENNReal) ^ (PR_BITS * (REJ_CAP + 1)))⁻¹) := by
        ac_rfl
    _ = (((4 * HT_INST : ℕ) : ENNReal) ^ (REJ_CAP + 1) * (2 : ENNReal) ^ 392) *
          ((MIN_SURVIVORS : ENNReal) ^ (REJ_CAP + 1) * (2 : ENNReal) ^ (PR_BITS * (REJ_CAP + 1)))⁻¹ := by
          rw [← pow_add, ENNReal.mul_inv (Or.inl hgpos) (Or.inl hgtop)]
    _ ≤ 1 := by
          rw [← div_eq_mul_inv]
          exact ENNReal.div_le_of_le_mul (by rw [one_mul]; simpa [Nat.cast_mul, Nat.cast_ofNat] using hNe)

theorem total_cap_tail :
    ENNReal.ofReal (4 * ((2 : ℝ) ^ 172)⁻¹) + ENNReal.ofReal ((1 / 2 : ℝ) ^ 136) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ 135) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (4 : ℝ) * ((2 : ℝ) ^ 172)⁻¹ ≤ (1 / 2 : ℝ) ^ 136 := by
    have hpow : (2 : ℝ) ^ 138 ≤ (2 : ℝ) ^ 172 :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 138 ≤ 172)
    have hinv : ((2 : ℝ) ^ 172)⁻¹ ≤ ((2 : ℝ) ^ 138)⁻¹ :=
      inv_anti₀ (by positivity) hpow
    calc (4 : ℝ) * ((2 : ℝ) ^ 172)⁻¹
        ≤ (4 : ℝ) * ((2 : ℝ) ^ 138)⁻¹ := mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ = (1 / 2 : ℝ) ^ 136 := by
          rw [show (138 : ℕ) = 2 + 136 by rfl, pow_add, mul_inv, ← mul_assoc, one_div, inv_pow]
          have h4 : (4 : ℝ) * ((2 : ℝ) ^ 2)⁻¹ = 1 := by norm_num
          rw [h4, one_mul]
  calc (4 : ℝ) * ((2 : ℝ) ^ 172)⁻¹ + (1 / 2 : ℝ) ^ 136
      ≤ (1 / 2 : ℝ) ^ 136 + (1 / 2 : ℝ) ^ 136 := add_le_add h1 le_rfl
    _ = (1 / 2 : ℝ) ^ 135 := by
        rw [show (136 : ℕ) = 135 + 1 by rfl, pow_succ, ← mul_add,
            show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, mul_one]

/-! ### 3. `signIdealPlain` Returns `none` When Every Trial Fails -/

private theorem signTryLoopPlain_none_of_all_bad (h : Hash) (skSeed : BitVec 128) (r0 : RVal) (msg : Message) :
    ∀ fuel i,
      (∀ c, i ≤ c → c < i + fuel → ∀ gd, decodeHMsg (h (wireHMsg (rAt r0 c) msg)) = some gd →
        ∃ l, l < D_LAYERS ∧ layerFails h skSeed l gd.pos.val) →
      evalWithAnswerFn h (signTryLoopPlain skSeed r0 msg fuel i) = none := by
  intro fuel
  induction fuel with
  | zero => intro i _; rfl
  | succ fuel ih =>
    intro i hall
    unfold signTryLoopPlain
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    cases hd : decodeHMsg (h (wireHMsg (rAt r0 i) msg)) with
    | none => exact ih (i + 1) (fun c h1 h2 => hall c (by omega) (by omega))
    | some gd =>
      dsimp only
      simp only [evalWithAnswerFn_bind]
      obtain ⟨l, hl, hf⟩ := hall i le_rfl (by omega) gd hd
      have hfts := evalWithAnswerFn_ftsSignM_canon h skSeed gd
      have hcan := signHtLoopE_canon h skSeed gd.pos.val D_LAYERS [] [] [] [] le_rfl
      simp only [Nat.sub_self, htBitOffset, pow_zero, Nat.div_one, canonLayerInput, ↓reduceIte] at hcan
      rw [← hfts] at hcan
      cases he : evalWithAnswerFn h (signHtLoopE skSeed D_LAYERS gd.pos.val
          (evalWithAnswerFn h (ftsSignM skSeed gd)).1 [] [] [] []) with
      | inl _ => exact ih (i + 1) (fun c h1 h2 => hall c (by omega) (by omega))
      | inr _ =>
        rw [he] at hcan
        exact absurd hf (hcan l (Nat.zero_le _) hl)

theorem signIdealPlain_none_of_all_bad (h : Hash) (sk : SecretKey) (msg : Message)
    (hall : ∀ c, c < M_FTS → ∀ gd,
      decodeHMsg (h (wireHMsg (rAt (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) c) msg)) = some gd →
      ∃ l, l < D_LAYERS ∧ layerFails h (skSeedOf sk) l gd.pos.val) :
    evalWithAnswerFn h (signIdealPlain (sk, msg)) = none := by
  unfold signIdealPlain
  dsimp only
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  rw [signTryLoopPlain_none_of_all_bad h (skSeedOf sk) _ msg M_FTS 0 (fun c _ hc => hall c (by omega))]
  rfl

private theorem signIdeal_loop_none (h : Hash) (sk : SecretKey) (msg : Message)
    (hnone : evalWithAnswerFn h (signIdeal (sk, msg)) = none) :
    evalWithAnswerFn h (signTryLoopMemo (skSeedOf sk)
      (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) msg M_FTS 0 [] 0) = none := by
  unfold signIdeal at hnone
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure,
    Option.map_eq_none_iff] at hnone
  exact hnone

/-! ### 4. Pointwise Agreement of `gameTrimmedWithSk` -/

private theorem interactTrimmed_query' {α : Type} (programs : Programs cubicSizes) (sk : SecretKey)
    (q : (World + SigningSpec cubicSizes).Domain)
    (k : (World + SigningSpec cubicSizes).Range q → OracleComp (World + SigningSpec cubicSizes) α)
    (rem srem : Nat) (log : SigningLog cubicSizes) :
    interactTrimmed programs sk
        ((liftM ((World + SigningSpec cubicSizes).query q) :
            OracleComp (World + SigningSpec cubicSizes) ((World + SigningSpec cubicSizes).Range q)) >>= k)
        rem srem log =
      match q with
      | .inl (.inl coin) =>
          (liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x =>
            interactTrimmed programs sk (k x) rem srem log
      | .inl (.inr hq) =>
          if rem = 0 then pure none
          else (liftM (World.query (.inr hq)) : OracleComp World _) >>= fun ans =>
            interactTrimmed programs sk (k ans) (rem - 1) srem log
      | .inr msg =>
          if rem = 0 ∨ srem = 0 then pure none
          else liftM (programs .sign (sk, msg)) >>= fun ans =>
            interactTrimmed programs sk (k ans) (rem - 1) (srem - 1) (log ++ [⟨msg, ans⟩]) := by
  cases q with
  | inl wq => cases wq <;> rfl
  | inr msg => rfl

private theorem simulateQ_fixed_lift_hash {β : Type} (h : Hash) (p : OracleComp HashSpec β) :
    simulateQ (fixed h) (liftM p : OracleComp World β) = pure (evalWithAnswerFn h p) := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    simp only [liftM_bind, simulateQ_bind, evalWithAnswerFn_bind]
    change (pure (h q) >>= fun x => simulateQ (fixed h) (liftM (k x) : OracleComp World β)) =
      pure (evalWithAnswerFn h (k (h q)))
    rw [pure_bind]
    exact ih (h q)

theorem interactTrimmed_eq_of_sign_agree {α : Type} (p1 p2 : Programs cubicSizes) (h : Hash) (sk : SecretKey)
    (hagree : ∀ msg, evalWithAnswerFn h (p1 .sign (sk, msg)) = evalWithAnswerFn h (p2 .sign (sk, msg)))
    (p : OracleComp (World + SigningSpec cubicSizes) α) :
    ∀ rem srem log,
      simulateQ (fixed h) (interactTrimmed p1 sk p rem srem log) =
        simulateQ (fixed h) (interactTrimmed p2 sk p rem srem log) := by
  induction p using OracleComp.inductionOn with
  | pure a => intro rem srem log; rfl
  | query_bind q k ih =>
    intro rem srem log
    rw [interactTrimmed_query', interactTrimmed_query']
    rcases q with (coin | hq) | msg <;> dsimp only
    · simp only [simulateQ_bind, simulateQ_spec_query]
      congr 1; funext x; exact ih x rem srem log
    · split_ifs with h0
      · rfl
      · simp only [simulateQ_bind, simulateQ_spec_query]; exact ih _ (rem - 1) srem log
    · split_ifs with h0
      · rfl
      · simp only [simulateQ_bind, simulateQ_fixed_lift_hash, pure_bind]
        rw [hagree msg]
        exact ih _ (rem - 1) (srem - 1) _

theorem gameTrimmedWithSk_eq_of_sign_agree (p1 p2 : Programs cubicSizes) (h : Hash) (Q : Nat)
    (adv : Adversary cubicSizes) (sk : SecretKey)
    (hkg : p1 .keygen sk = p2 .keygen sk)
    (hvf : p1 .verify = p2 .verify)
    (hagree : ∀ msg, evalWithAnswerFn h (p1 .sign (sk, msg)) = evalWithAnswerFn h (p2 .sign (sk, msg))) :
    simulateQ (fixed h) (gameTrimmedWithSk p1 Q adv sk) =
      simulateQ (fixed h) (gameTrimmedWithSk p2 Q adv sk) := by
  unfold gameTrimmedWithSk
  rw [hkg]
  simp only [simulateQ_bind]
  congr 1; funext x
  rcases x with _ | pk
  · rfl
  · simp only [simulateQ_bind]
    rw [interactTrimmed_eq_of_sign_agree p1 p2 h sk hagree]
    congr 1; funext res
    rcases res with _ | ⟨_ | forgery, log, remAfter⟩
    · rfl
    · rfl
    · dsimp only; unfold verifyTrimmed; rw [hvf]

/-! ### 5. Domain Split (`Dlo'`, `Dm'`, `Dw'`) & Fiber Bound (`≤ 2^-135`) -/

/-- All `H_msg` queries `wireHMsg r m`. -/
noncomputable def capHmsgDom : Finset Query :=
  (Set.toFinite (Set.range fun p : RVal × Message => wireHMsg p.1 p.2)).toFinset

theorem mem_capHmsgDom (r : RVal) (m : Message) : wireHMsg r m ∈ capHmsgDom := by
  unfold capHmsgDom
  rw [Set.Finite.mem_toFinset]
  exact ⟨(r, m), rfl⟩

attribute [irreducible] capHmsgDom

section CapDomain
variable (sk : SecretKey) (D : Finset Query)

noncomputable def Dlo' : Finset Query := D.filter (fun q => queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS)
noncomputable def Dhi' : Finset Query := D.filter (fun q => ¬ (queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS))
noncomputable def Dm' : Finset Query := (Dhi' D).filter (fun q => queryTag q = TAG_H_MSG)
noncomputable def Dw' : Finset Query := (Dhi' D).filter (fun q => ¬ queryTag q = TAG_H_MSG)

noncomputable def splitD' : (D → BitVec 256) ≃ (Dlo' D → BitVec 256) × (Dhi' D → BitVec 256) where
  toFun g := (fun q => g ⟨q.1, (Finset.mem_filter.mp q.2).1⟩, fun q => g ⟨q.1, (Finset.mem_filter.mp q.2).1⟩)
  invFun p q :=
    if h : queryTag q.1 ≠ TAG_H_MSG ∧ queryTag q.1 ≠ TAG_H_WOTS then p.1 ⟨q.1, Finset.mem_filter.mpr ⟨q.2, h⟩⟩
    else p.2 ⟨q.1, Finset.mem_filter.mpr ⟨q.2, h⟩⟩
  left_inv g := by funext ⟨q, hq⟩; dsimp only; split_ifs <;> rfl
  right_inv p := by
    rcases p with ⟨glo, ghi⟩
    apply Prod.ext
    · funext ⟨q, hq⟩; dsimp only; rw [dif_pos (Finset.mem_filter.mp hq).2]
    · funext ⟨q, hq⟩; dsimp only; rw [dif_neg (Finset.mem_filter.mp hq).2]

noncomputable def splitH' : (Dhi' D → BitVec 256) ≃ (Dm' D → BitVec 256) × (Dw' D → BitVec 256) where
  toFun g := (fun q => g ⟨q.1, (Finset.mem_filter.mp q.2).1⟩, fun q => g ⟨q.1, (Finset.mem_filter.mp q.2).1⟩)
  invFun p q :=
    if h : queryTag q.1 = TAG_H_MSG then p.1 ⟨q.1, Finset.mem_filter.mpr ⟨q.2, h⟩⟩
    else p.2 ⟨q.1, Finset.mem_filter.mpr ⟨q.2, h⟩⟩
  left_inv g := by funext ⟨q, hq⟩; dsimp only; split_ifs <;> rfl
  right_inv p := by
    rcases p with ⟨gm, gw⟩
    apply Prod.ext
    · funext ⟨q, hq⟩; dsimp only; rw [dif_pos (Finset.mem_filter.mp hq).2]
    · funext ⟨q, hq⟩; dsimp only; rw [dif_neg (Finset.mem_filter.mp hq).2]

noncomputable def hOf' (glo : Dlo' D → BitVec 256) (gm : Dm' D → BitVec 256) (gw : Dw' D → BitVec 256) : Hash :=
  extend D ∅ ((splitD' D).symm (glo, (splitH' D).symm (gm, gw)))

theorem hOf'_lo (glo gm gw) (q : Query) (hq : q ∈ Dlo' D) : hOf' D glo gm gw q = glo ⟨q, hq⟩ := by
  have hD : q ∈ D := (Finset.mem_filter.mp hq).1
  have ht : queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS := (Finset.mem_filter.mp hq).2
  unfold hOf' extend
  rw [show (∅ : QueryCache HashSpec) q = none from rfl, Option.getD_none, dif_pos hD]
  dsimp only [splitD', Equiv.coe_fn_symm_mk]
  rw [dif_pos ht]

theorem hOf'_m (glo gm gw) (q : Query) (hq : q ∈ Dm' D) : hOf' D glo gm gw q = gm ⟨q, hq⟩ := by
  have hH : q ∈ Dhi' D := (Finset.mem_filter.mp hq).1
  have hD : q ∈ D := (Finset.mem_filter.mp hH).1
  have ht : ¬ (queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS) := (Finset.mem_filter.mp hH).2
  have hm : queryTag q = TAG_H_MSG := (Finset.mem_filter.mp hq).2
  unfold hOf' extend
  rw [show (∅ : QueryCache HashSpec) q = none from rfl, Option.getD_none, dif_pos hD]
  dsimp only [splitD', splitH', Equiv.coe_fn_symm_mk]
  rw [dif_neg ht, dif_pos hm]

theorem hOf'_w (glo gm gw) (q : Query) (hq : q ∈ Dw' D) : hOf' D glo gm gw q = gw ⟨q, hq⟩ := by
  have hH : q ∈ Dhi' D := (Finset.mem_filter.mp hq).1
  have hD : q ∈ D := (Finset.mem_filter.mp hH).1
  have ht : ¬ (queryTag q ≠ TAG_H_MSG ∧ queryTag q ≠ TAG_H_WOTS) := (Finset.mem_filter.mp hH).2
  have hm : ¬ queryTag q = TAG_H_MSG := (Finset.mem_filter.mp hq).2
  unfold hOf' extend
  rw [show (∅ : QueryCache HashSpec) q = none from rfl, Option.getD_none, dif_pos hD]
  dsimp only [splitD', splitH', Equiv.coe_fn_symm_mk]
  rw [dif_neg ht, dif_neg hm]

theorem hOf'_out (glo gm gw) (q : Query) (hq : q ∉ D) : hOf' D glo gm gw q = 0 := by
  unfold hOf' extend
  rw [show (∅ : QueryCache HashSpec) q = none from rfl, Option.getD_none, dif_neg hq]

noncomputable def hLo' (glo : Dlo' D → BitVec 256) : Hash :=
  fun q => if h : q ∈ Dlo' D then glo ⟨q, h⟩ else 0

theorem hOf'_lo_eq (glo gm gw) (q : Query) (h1 : queryTag q ≠ TAG_H_MSG) (h2 : queryTag q ≠ TAG_H_WOTS) :
    hOf' D glo gm gw q = hLo' D glo q := by
  by_cases hD : q ∈ D
  · have hlo : q ∈ Dlo' D := Finset.mem_filter.mpr ⟨hD, h1, h2⟩
    rw [hOf'_lo D glo gm gw q hlo]; simp [hLo', hlo]
  · have hlo : q ∉ Dlo' D := fun h => hD (Finset.mem_filter.mp h).1
    rw [hOf'_out D glo gm gw q hD]; simp [hLo', hlo]

theorem layerFails_hOf'_m (glo gm gm' gw) (l pos : Nat) :
    layerFails (hOf' D glo gm gw) (skSeedOf sk) l pos ↔ layerFails (hOf' D glo gm' gw) (skSeedOf sk) l pos := by
  refine layerFails_congr_hash (fun q hq => ?_) _ l pos
  by_cases hD : q ∈ D
  · by_cases hw : queryTag q = TAG_H_WOTS
    · have hH : q ∈ Dhi' D := Finset.mem_filter.mpr ⟨hD, fun h => h.2 hw⟩
      have hW : q ∈ Dw' D := Finset.mem_filter.mpr ⟨hH, hq⟩
      rw [hOf'_w D glo gm gw q hW, hOf'_w D glo gm' gw q hW]
    · have hlo : q ∈ Dlo' D := Finset.mem_filter.mpr ⟨hD, hq, hw⟩
      rw [hOf'_lo D glo gm gw q hlo, hOf'_lo D glo gm' gw q hlo]
  · rw [hOf'_out D glo gm gw q hD, hOf'_out D glo gm' gw q hD]

theorem wQ_hOf' (glo gm gw) (l x c : Nat) :
    wQ (hOf' D glo gm gw) (skSeedOf sk) l x c = wQ (hLo' D glo) (skSeedOf sk) l x c :=
  wQ_congr (fun q hq => hOf'_lo_eq D glo gm gw q (t01_ne_hmsg hq) (t01_ne_wots hq)) _ l x c

theorem memDw'_wQ (hW : CoversWots D) (glo : Dlo' D → BitVec 256)
    (l : Fin D_LAYERS) {x c : Nat} (hx : x < prLeaves l) (hc : c < htRadix l.val) :
    wQ (hLo' D glo) (skSeedOf sk) l.val x c ∈ Dw' D := by
  have hD : wQ (hLo' D glo) (skSeedOf sk) l.val x c ∈ D := wQ_mem hW _ _ l hx hc
  have ht := queryTag_wQ (hLo' D glo) (skSeedOf sk) l.val x c
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hD, fun h => h.2 ht⟩, ?_⟩
  rw [ht]; decide

noncomputable def QB' (hW : CoversWots D) (glo : Dlo' D → BitVec 256) (b : Block) : Finset (Dw' D) :=
  if h : b.2 < prLeaves b.1 then
    (Finset.range (htRadix b.1.val)).attach.image fun c =>
      ⟨wQ (hLo' D glo) (skSeedOf sk) b.1.val b.2 c.1,
        memDw'_wQ sk D hW glo b.1 h (Finset.mem_range.mp c.2)⟩
  else ∅

theorem mem_QB' (hW : CoversWots D) {glo : Dlo' D → BitVec 256} {b : Block} (hb : b ∈ Blocks) (q : Dw' D) :
    q ∈ QB' sk D hW glo b ↔ ∃ c, c < htRadix b.1.val ∧ q.1 = wQ (hLo' D glo) (skSeedOf sk) b.1.val b.2 c := by
  have hlt : b.2 < prLeaves b.1 := mem_Blocks.mp hb
  unfold QB'
  rw [dif_pos hlt, Finset.mem_image]
  constructor
  · rintro ⟨⟨c, hc⟩, _, rfl⟩; exact ⟨c, Finset.mem_range.mp hc, rfl⟩
  · rintro ⟨c, hc, hq⟩; exact ⟨⟨c, Finset.mem_range.mpr hc⟩, Finset.mem_attach _ _, Subtype.ext hq.symm⟩

theorem QB'_card (hW : CoversWots D) (glo : Dlo' D → BitVec 256) {b : Block} (hb : b ∈ Blocks) :
    (QB' sk D hW glo b).card = htRadix b.1.val := by
  have hlt : b.2 < prLeaves b.1 := mem_Blocks.mp hb
  unfold QB'
  rw [dif_pos hlt, Finset.card_image_of_injective]
  · simp
  · rintro ⟨c1, hc1⟩ ⟨c2, hc2⟩ heq
    have hq := congrArg Subtype.val heq; dsimp only at hq
    exact Subtype.ext (wQ_inj b.1.isLt (lt_trans hlt (prLeaves_lt b.1)) (lt_trans hlt (prLeaves_lt b.1))
      (lt_trans (Finset.mem_range.mp hc1) (htRadix_lt b.1))
      (lt_trans (Finset.mem_range.mp hc2) (htRadix_lt b.1)) hq).2

theorem QB'_disj_all (hW : CoversWots D) (glo : Dlo' D → BitVec 256) {b1 b2 : Block}
    (hb1 : b1 ∈ Blocks) (hb2 : b2 ∈ Blocks) (hne : b1 ≠ b2) :
    Disjoint (QB' sk D hW glo b1) (QB' sk D hW glo b2) := by
  rw [Finset.disjoint_left]; intro q h1 h2
  obtain ⟨c1, hc1, e1⟩ := (mem_QB' sk D hW hb1 q).mp h1
  obtain ⟨c2, hc2, e2⟩ := (mem_QB' sk D hW hb2 q).mp h2
  rw [e1] at e2
  have hl1 : b1.1.val < 2 ^ 4 := lt_trans b1.1.isLt (by decide)
  have hl2 : b2.1.val < 2 ^ 4 := lt_trans b2.1.isLt (by decide)
  have hh : ∀ l : Fin D_LAYERS, 2 ^ htHeight l.val ≤ 2 ^ 12 := fun l => by fin_cases l <;> decide
  have hx1 := lt_trans (mem_Blocks.mp hb1) (prLeaves_lt b1.1)
  have hx2 := lt_trans (mem_Blocks.mp hb2) (prLeaves_lt b2.1)
  have htr1 : b1.2 / 2 ^ htHeight b1.1.val < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hx1 (by decide))
  have htr2 : b2.2 / 2 ^ htHeight b2.1.val < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hx2 (by decide))
  have hlf1 : b1.2 % 2 ^ htHeight b1.1.val < 2 ^ 12 := lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (hh b1.1)
  have hlf2 : b2.2 % 2 ^ htHeight b2.1.val < 2 ^ 12 := lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (hh b2.1)
  obtain ⟨hll, htt, hlf, -⟩ := wireHWots_inj hl1 hl2 htr1 htr2 hlf1 hlf2
    (lt_trans hc1 (htRadix_lt b1.1)) (lt_trans hc2 (htRadix_lt b2.1)) e2
  have hfl : b1.1 = b2.1 := Fin.ext hll
  apply hne
  apply Prod.ext hfl
  rw [hfl] at htt hlf
  rw [← Nat.div_add_mod b1.2 (2 ^ htHeight b2.1.val), ← Nat.div_add_mod b2.2 (2 ^ htHeight b2.1.val), htt, hlf]

attribute [irreducible] QB'

def blockBad' (hW : CoversWots D) (glo : Dlo' D → BitVec 256) (gw : Dw' D → BitVec 256) (b : Block) : Prop :=
  ∀ q ∈ QB' sk D hW glo b, decodeHWots b.1.val (gw q) = none

theorem leafFail_iff_blockBad' (hW : CoversWots D) (glo gm gw) {b : Block} (hb : b ∈ Blocks) :
    leafFail (hOf' D glo gm gw) (skSeedOf sk) b.1.val b.2 ↔ blockBad' sk D hW glo gw b := by
  unfold leafFail blockBad'
  constructor
  · intro hall q hq
    obtain ⟨c, hc, hqc⟩ := (mem_QB' sk D hW hb q).mp hq
    have hqeq : wQ (hOf' D glo gm gw) (skSeedOf sk) b.1.val b.2 c = q.1 := by
      rw [wQ_hOf' sk D glo gm gw, hqc]
    have hval := hOf'_w D glo gm gw q.1 q.2
    rw [← hval, ← hqeq]; exact hall c hc
  · intro hall c hc
    have hmem := memDw'_wQ sk D hW glo b.1 (mem_Blocks.mp hb) hc
    rw [wQ_hOf' sk D glo gm gw, hOf'_w D glo gm gw _ hmem]
    exact hall ⟨_, hmem⟩ ((mem_QB' sk D hW hb _).mpr ⟨c, hc, rfl⟩)

/-- Per-leaf failure indicator determined solely by `(glo, gw)`. -/
noncomputable def Fgw (glo : Dlo' D → BitVec 256) (gw : Dw' D → BitVec 256) : Fin D_LAYERS → ℕ → Bool :=
  FX (hOf' D glo (fun _ => 0) gw) (skSeedOf sk)

theorem Fgw_eq_true_iff (hW : CoversWots D) (glo gw) {l : Fin D_LAYERS} {x : ℕ} (hx : x < prLeaves l) :
    Fgw sk D glo gw l x = true ↔ blockBad' sk D hW glo gw (l, x) := by
  unfold Fgw
  rw [FX_eq_true]
  exact leafFail_iff_blockBad' sk D hW glo (fun _ => 0) gw (b := (l, x)) (mem_Blocks.mpr hx)

/-- Position predicate `P : Fin HT_INST → Prop` lifted to `BitVec 256` via `decodeHMsg`. -/
def DecPos (P : Fin HT_INST → Prop) (u : BitVec 256) : Prop :=
  ∃ gd : HMsgOut, decodeHMsg u = some gd ∧ P gd.pos

open Classical in
theorem card_decPos (P : Fin HT_INST → Prop) :
    Fintype.card {u : BitVec 256 // DecPos P u} =
      hmsgMult * hmsgBodyCard * (Finset.univ.filter P).card := by
  rw [Fintype.card_subtype]
  have h1 := card_decodeHMsg_filter (fun gd : HMsgOut => P gd.pos)
  have heq : (Finset.univ.filter fun u : BitVec 256 => DecPos P u) =
      Finset.univ.filter fun u : BitVec 256 => ∃ gd, decodeHMsg u = some gd ∧ P gd.pos := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, DecPos]
  rw [heq, h1]
  have h2 : (Finset.univ.filter fun gd : HMsgOut => P gd.pos).card =
      hmsgBodyCard * (Finset.univ.filter P).card := by
    rw [← Fintype.card_subtype]
    have hc := Fintype.card_congr (hmsgSplitEquiv.subtypeEquiv (p := fun gd : HMsgOut => P gd.pos)
      (q := fun p : Fin HT_INST × FtsBody => P p.1) (fun _ => Iff.rfl))
    rw [hc, Fintype.card_subtype]
    have hprod : (Finset.univ.filter fun p : Fin HT_INST × FtsBody => P p.1) =
        (Finset.univ.filter P) ×ˢ (Finset.univ : Finset FtsBody) := by ext p; simp
    rw [hprod, Finset.card_product, Finset.card_univ, card_ftsBody, mul_comm]
  rw [h2, mul_assoc]

def goodPos' (glo : Dlo' D → BitVec 256) (gw : Dw' D → BitVec 256) (pos : Fin HT_INST) : Prop :=
  pos ∈ survivors (Fgw sk D glo gw)

def hitPos' (glo : Dlo' D → BitVec 256) (gw : Dw' D → BitVec 256) (b : Block) (pos : Fin HT_INST) : Prop :=
  pos.val / 2 ^ htBitOffset b.1.val = b.2 ∧ layerFails (hOf' D glo (fun _ => 0) gw) (skSeedOf sk) b.1.val pos.val

open Classical in
theorem card_goodPos'_ge (glo gw) (hG : GoodKey (Fgw sk D glo gw)) :
    MIN_SURVIVORS ≤ (Finset.univ.filter (goodPos' sk D glo gw)).card := by
  have heq : (Finset.univ.filter (goodPos' sk D glo gw)) = survivors (Fgw sk D glo gw) := by
    ext pos; simp [goodPos']
  rw [heq]
  exact card_survivors_of_goodKey hG

open Classical in
theorem card_decPos_good'_ne_zero (glo gw) (hG : GoodKey (Fgw sk D glo gw)) :
    Fintype.card {u : BitVec 256 // DecPos (goodPos' sk D glo gw) u} ≠ 0 := by
  rw [card_decPos]
  have h1 : 0 < hmsgMult := by unfold hmsgMult T_GATE Q2_HMSG Q3_HMSG; decide
  have h2 : 0 < hmsgBodyCard := by unfold hmsgBodyCard PATH_BITS N_MID R_MID N_TERM; positivity
  have h3 : 0 < MIN_SURVIVORS := by unfold MIN_SURVIVORS; decide
  exact (Nat.mul_pos (Nat.mul_pos h1 h2) (lt_of_lt_of_le h3 (card_goodPos'_ge sk D glo gw hG))).ne'

open Classical in
theorem rr'_le (hW : CoversWots D) (glo gw) (hG : GoodKey (Fgw sk D glo gw))
    (b : Block) (hb : b ∈ Blocks) :
    (Fintype.card {u : BitVec 256 // DecPos (hitPos' sk D glo gw b) u} : ENNReal) /
        (Fintype.card {u : BitVec 256 // DecPos (goodPos' sk D glo gw) u} : ENNReal) ≤
      (if blockBad' sk D hW glo gw b then (bw b : ENNReal) else 0) * ((MIN_SURVIVORS : ENNReal))⁻¹ := by
  rw [card_decPos, card_decPos, Nat.cast_mul (hmsgMult * hmsgBodyCard), Nat.cast_mul (hmsgMult * hmsgBodyCard)]
  have hC0 : ((hmsgMult * hmsgBodyCard : ℕ) : ENNReal) ≠ 0 := by
    have h1 : 0 < hmsgMult := by unfold hmsgMult T_GATE Q2_HMSG Q3_HMSG; decide
    have h2 : 0 < hmsgBodyCard := by unfold hmsgBodyCard PATH_BITS N_MID R_MID N_TERM; positivity
    exact Nat.cast_ne_zero.mpr (Nat.mul_pos h1 h2).ne'
  have hCt : ((hmsgMult * hmsgBodyCard : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.mul_div_mul_left _ _ hC0 hCt, div_eq_mul_inv]
  apply mul_le_mul'
  · split_ifs with hbad
    · have hsub : (Finset.univ.filter (hitPos' sk D glo gw b)) ⊆
          (Finset.univ.filter fun pos : Fin HT_INST => pos.val / 2 ^ htBitOffset b.1.val = b.2) := by
        intro pos hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.1
      have hc := (Finset.card_le_card hsub).trans (card_prefix_class_fin b.1 b.2)
      unfold bw; exact_mod_cast hc
    · have hempty : (Finset.univ.filter (hitPos' sk D glo gw b)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro pos _ hhit; apply hbad
        unfold hitPos' at hhit
        rw [layerFails_iff_leafFail, hhit.1] at hhit
        exact (leafFail_iff_blockBad' sk D hW glo (fun _ => 0) gw hb).mp hhit.2
      rw [hempty, Finset.card_empty, Nat.cast_zero]
  · apply ENNReal.inv_le_inv.mpr; exact_mod_cast card_goodPos'_ge sk D glo gw hG

private theorem card_subtype_decodeHWots_none (l : ℕ) (hl : l < D_LAYERS)
    [d : DecidablePred (fun u : BitVec 256 => decodeHWots l u = none)] :
    @Fintype.card {u : BitVec 256 // decodeHWots l u = none} (@Subtype.fintype _ _ d _) = rejCount l := by
  let _ : DecidablePred (fun u : BitVec 256 => decodeHWots l u = none) := d
  rw [Fintype.card_subtype]
  convert card_decodeHWots_none l hl

private theorem rej_ratio_ennreal_le (l : Fin D_LAYERS) :
    ((rejCount l.val : ENNReal) / (2 : ENNReal) ^ 256) ^ htRadix l.val ≤
      ((2 : ENNReal) ^ PR_BITS)⁻¹ := by
  have hr := rej_ratio_pow_le l.val l.isLt
  have hof := ENNReal.ofReal_le_ofReal hr
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by norm_num),
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat] at hof
  exact hof

open Classical in
/-- Per-block `Dw'` failure bound for any `Nodup` block sequence `β`. -/
theorem card_gw'_allBad (hW : CoversWots D) (glo : Dlo' D → BitVec 256)
    (β : List Block) (hnodup : β.Nodup) (hβ : ∀ b ∈ β, b ∈ Blocks) :
    (Fintype.card {gw : Dw' D → BitVec 256 // ∀ b ∈ β, blockBad' sk D hW glo gw b} : ENNReal) ≤
      (((2 : ENNReal) ^ PR_BITS)⁻¹) ^ β.length * Fintype.card (Dw' D → BitVec 256) := by
  induction β with
  | nil =>
    simp only [List.length_nil, pow_zero, one_mul]
    exact Nat.cast_le.mpr (Fintype.card_subtype_le _)
  | cons b bs ih =>
    obtain ⟨hb_notin, hbs_nd⟩ := List.nodup_cons.mp hnodup
    have hbB : b ∈ Blocks := hβ b (List.mem_cons_self ..)
    have hbsB : ∀ b' ∈ bs, b' ∈ Blocks := fun b' hb' => hβ b' (List.mem_cons_of_mem _ hb')
    let Qb : Finset (Dw' D) := QB' sk D hW glo b
    have hdisj_bs : ∀ b' ∈ bs, Disjoint Qb (QB' sk D hW glo b') := fun b' hb' =>
      QB'_disj_all sk D hW glo hbB (hbsB b' hb') (fun h => hb_notin (h ▸ hb'))
    let eSp : (Dw' D → BitVec 256) ≃
        ({q : Dw' D // q ∈ Qb} → BitVec 256) × ({q : Dw' D // q ∉ Qb} → BitVec 256) :=
      { toFun := fun gw => (fun ⟨q, _⟩ => gw q, fun ⟨q, _⟩ => gw q)
        invFun := fun ⟨g1, g2⟩ q => if h : q ∈ Qb then g1 ⟨q, h⟩ else g2 ⟨q, h⟩
        left_inv := fun gw => by funext q; dsimp only; split_ifs <;> rfl
        right_inv := fun ⟨g1, g2⟩ =>
          Prod.ext (funext fun ⟨q, h⟩ => by simp [h]) (funext fun ⟨q, h⟩ => by simp [h]) }
    let P1 (g1 : {q : Dw' D // q ∈ Qb} → BitVec 256) : Prop :=
      ∀ q, decodeHWots b.1.val (g1 q) = none
    let P2 (g2 : {q : Dw' D // q ∉ Qb} → BitVec 256) : Prop :=
      ∀ (b' : Block) (hb' : b' ∈ bs) (q : Dw' D) (hq : q ∈ QB' sk D hW glo b'),
        decodeHWots b'.1.val (g2 ⟨q, Finset.disjoint_right.mp (hdisj_bs b' hb') hq⟩) = none
    have hcard_split :
        Fintype.card {gw : Dw' D → BitVec 256 // ∀ b' ∈ b :: bs, blockBad' sk D hW glo gw b'} =
        Fintype.card {g1 : {q : Dw' D // q ∈ Qb} → BitVec 256 // P1 g1} *
        Fintype.card {g2 : {q : Dw' D // q ∉ Qb} → BitVec 256 // P2 g2} := by
      rw [← Fintype.card_prod]
      let e1 : {gw : Dw' D → BitVec 256 // ∀ b' ∈ b :: bs, blockBad' sk D hW glo gw b'} ≃
          {g1 : {q : Dw' D // q ∈ Qb} → BitVec 256 // P1 g1} × {g2 : {q : Dw' D // q ∉ Qb} → BitVec 256 // P2 g2} :=
        { toFun := fun ⟨gw, hgw⟩ =>
            (⟨(eSp gw).1, fun ⟨q, hq⟩ => hgw b (List.mem_cons_self ..) q hq⟩,
             ⟨(eSp gw).2, fun b' hb' q hq => hgw b' (List.mem_cons_of_mem _ hb') q hq⟩)
          invFun := fun ⟨⟨g1, hg1⟩, ⟨g2, hg2⟩⟩ => ⟨eSp.symm (g1, g2), fun b' hb' q hq => by
            rcases List.mem_cons.mp hb' with rfl | hb'
            · have hq' : q ∈ Qb := hq; simpa [eSp, hq'] using hg1 ⟨q, hq'⟩
            · have hnot : q ∉ Qb := Finset.disjoint_right.mp (hdisj_bs b' hb') hq
              simpa [eSp, hnot] using hg2 b' hb' q hq⟩
          left_inv := fun ⟨gw, _⟩ => Subtype.ext (eSp.left_inv gw)
          right_inv := fun ⟨⟨g1, _⟩, ⟨g2, _⟩⟩ => by
            have h := eSp.right_inv (g1, g2)
            rw [Prod.mk.injEq]
            exact ⟨Subtype.ext (congrArg Prod.fst h), Subtype.ext (congrArg Prod.snd h)⟩ }
      exact Fintype.card_congr e1
    have hcard_bs :
        Fintype.card {gw : Dw' D → BitVec 256 // ∀ b' ∈ bs, blockBad' sk D hW glo gw b'} =
        Fintype.card ({q : Dw' D // q ∈ Qb} → BitVec 256) *
        Fintype.card {g2 : {q : Dw' D // q ∉ Qb} → BitVec 256 // P2 g2} := by
      rw [← Fintype.card_prod]
      let e2 : {gw : Dw' D → BitVec 256 // ∀ b' ∈ bs, blockBad' sk D hW glo gw b'} ≃
          ({q : Dw' D // q ∈ Qb} → BitVec 256) × {g2 : {q : Dw' D // q ∉ Qb} → BitVec 256 // P2 g2} :=
        { toFun := fun ⟨gw, hgw⟩ => ((eSp gw).1, ⟨(eSp gw).2, fun b' hb' q hq => hgw b' hb' q hq⟩)
          invFun := fun ⟨g1, ⟨g2, hg2⟩⟩ => ⟨eSp.symm (g1, g2), fun b' hb' q hq => by
            have hnot : q ∉ Qb := Finset.disjoint_right.mp (hdisj_bs b' hb') hq
            simpa [eSp, hnot] using hg2 b' hb' q hq⟩
          left_inv := fun ⟨gw, _⟩ => Subtype.ext (eSp.left_inv gw)
          right_inv := fun ⟨g1, ⟨g2, _⟩⟩ => by
            have h := eSp.right_inv (g1, g2)
            rw [Prod.mk.injEq]; exact ⟨congrArg Prod.fst h, Subtype.ext (congrArg Prod.snd h)⟩ }
      exact Fintype.card_congr e2
    have hcard_P1 : Fintype.card {g1 : {q : Dw' D // q ∈ Qb} → BitVec 256 // P1 g1} =
        (rejCount b.1.val) ^ htRadix b.1.val := by
      let ef : {g1 : {q : Dw' D // q ∈ Qb} → BitVec 256 // P1 g1} ≃
          ({q : Dw' D // q ∈ Qb} → {u : BitVec 256 // decodeHWots b.1.val u = none}) :=
        { toFun := fun ⟨g1, hg1⟩ q => ⟨g1 q, hg1 q⟩
          invFun := fun f => ⟨fun q => (f q).1, fun q => (f q).2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr ef, Fintype.card_fun, Fintype.card_coe, QB'_card sk D hW glo hbB,
        card_subtype_decodeHWots_none b.1.val b.1.isLt]
    have hcard_dom : Fintype.card ({q : Dw' D // q ∈ Qb} → BitVec 256) =
        (2 ^ 256) ^ htRadix b.1.val := by
      rw [Fintype.card_fun, Fintype.card_coe, QB'_card sk D hW glo hbB]
      simp
    have hdom0 : ((Fintype.card ({q : Dw' D // q ∈ Qb} → BitVec 256) : ℕ) : ENNReal) ≠ 0 := by
      rw [hcard_dom]; positivity
    have hdomt : ((Fintype.card ({q : Dw' D // q ∈ Qb} → BitVec 256) : ℕ) : ENNReal) ≠ ⊤ :=
      ENNReal.natCast_ne_top _
    have hratio_eq :
        (Fintype.card {g1 : {q : Dw' D // q ∈ Qb} → BitVec 256 // P1 g1} : ENNReal) /
          (Fintype.card ({q : Dw' D // q ∈ Qb} → BitVec 256) : ENNReal) =
        ((rejCount b.1.val : ENNReal) / (2 : ENNReal) ^ 256) ^ htRadix b.1.val := by
      rw [hcard_P1, hcard_dom, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
        div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
    have hstep :
        (Fintype.card {gw : Dw' D → BitVec 256 // ∀ b' ∈ b :: bs, blockBad' sk D hW glo gw b'} : ENNReal) =
        ((rejCount b.1.val : ENNReal) / (2 : ENNReal) ^ 256) ^ htRadix b.1.val *
          (Fintype.card {gw : Dw' D → BitVec 256 // ∀ b' ∈ bs, blockBad' sk D hW glo gw b'} : ENNReal) := by
      rw [hcard_split, hcard_bs, Nat.cast_mul, Nat.cast_mul, ← hratio_eq,
        ← mul_assoc, ENNReal.div_mul_cancel hdom0 hdomt]
    rw [hstep, List.length_cons, pow_succ' _ bs.length, mul_assoc]
    exact mul_le_mul' (rej_ratio_ennreal_le b.1) (ih hbs_nd hbsB)

open Classical in
/-- Concentration bound on `gw : Dw' D → BitVec 256` for fixed `glo`:
    `#{gw | ¬ GoodKey (Fgw glo gw)} ≤ 4 · 2^-172 · Bw`. -/
theorem card_gw'_not_goodKey (hW : CoversWots D) (glo : Dlo' D → BitVec 256) :
    ((Finset.univ.filter fun gw : Dw' D → BitVec 256 => ¬ GoodKey (Fgw sk D glo gw)).card : ENNReal) ≤
      ENNReal.ofReal (4 * ((2 : ℝ) ^ 172)⁻¹) * Fintype.card (Dw' D → BitVec 256) := by
  have hlayer : ∀ l : Fin D_LAYERS,
      ((Finset.univ.filter fun gw : Dw' D → BitVec 256 => kFail l ≤ failCount (Fgw sk D glo gw) l).card : ENNReal) ≤
        ENNReal.ofReal (((2 : ℝ) ^ 172)⁻¹) * Fintype.card (Dw' D → BitVec 256) := by
    intro l
    have hsub : (Finset.univ.filter fun gw : Dw' D → BitVec 256 => kFail l ≤ failCount (Fgw sk D glo gw) l) ⊆
        ((Finset.range (prLeaves l)).powersetCard (kFail l)).biUnion fun S =>
          Finset.univ.filter fun gw : Dw' D → BitVec 256 => ∀ x ∈ S, blockBad' sk D hW glo gw (l, x) := by
      intro gw hgw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hgw
      unfold failCount at hgw
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hgw
      rw [Finset.mem_biUnion]
      refine ⟨S, Finset.mem_powersetCard.mpr ⟨hSsub.trans (Finset.filter_subset _ _), hScard⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro x hx
      have hfx := Finset.mem_filter.mp (hSsub hx)
      exact (Fgw_eq_true_iff sk D hW glo gw (Finset.mem_range.mp hfx.1)).mp hfx.2
    have hSbound : ∀ S ∈ (Finset.range (prLeaves l)).powersetCard (kFail l),
        ((Finset.univ.filter fun gw : Dw' D → BitVec 256 => ∀ x ∈ S, blockBad' sk D hW glo gw (l, x)).card : ENNReal) ≤
          (((2 : ENNReal) ^ PR_BITS)⁻¹) ^ (kFail l) * Fintype.card (Dw' D → BitVec 256) := by
      intro S hSm
      obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hSm
      let β : List Block := S.toList.map (l, ·)
      have hnodup : β.Nodup := (Finset.nodup_toList S).map (fun _ _ h => (Prod.mk.inj h).2)
      have hlen : β.length = kFail l := by simp [β, hScard]
      have hβB : ∀ b ∈ β, b ∈ Blocks := by
        intro b hb
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
        exact mem_Blocks.mpr (Finset.mem_range.mp (hSsub (Finset.mem_toList.mp hx)))
      have heq : (Finset.univ.filter fun gw : Dw' D → BitVec 256 => ∀ x ∈ S, blockBad' sk D hW glo gw (l, x)).card =
          Fintype.card {gw : Dw' D → BitVec 256 // ∀ b ∈ β, blockBad' sk D hW glo gw b} := by
        rw [Fintype.card_subtype]
        congr 1; ext gw; simp only [Finset.mem_filter, Finset.mem_univ, true_and, β, List.mem_map, Finset.mem_toList]
        constructor
        · rintro H b ⟨x, hx, rfl⟩; exact H x hx
        · intro H x hx; exact H (l, x) ⟨x, hx, rfl⟩
      rw [heq, ← hlen]
      exact card_gw'_allBad sk D hW glo β hnodup hβB
    calc _ ≤ (((((Finset.range (prLeaves l)).powersetCard (kFail l)).biUnion _).card : ℕ) : ENNReal) := by
              exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ S ∈ (Finset.range (prLeaves l)).powersetCard (kFail l),
            ((Finset.univ.filter fun gw : Dw' D → BitVec 256 => ∀ x ∈ S, blockBad' sk D hW glo gw (l, x)).card : ENNReal) := by
              exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ (Finset.range (prLeaves l)).powersetCard (kFail l),
            (((2 : ENNReal) ^ PR_BITS)⁻¹) ^ (kFail l) * Fintype.card (Dw' D → BitVec 256) :=
          Finset.sum_le_sum hSbound
      _ = (((prLeaves l).choose (kFail l) : ℕ) : ENNReal) * (((2 : ENNReal) ^ PR_BITS)⁻¹) ^ (kFail l) *
            Fintype.card (Dw' D → BitVec 256) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul, mul_assoc]
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ 172)⁻¹) * Fintype.card (Dw' D → BitVec 256) := by
          gcongr
          have hof := ENNReal.ofReal_le_ofReal (conc_layer_bound l)
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
              ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
              ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat] at hof
          exact hof
  have hU : (Finset.univ.filter fun gw : Dw' D → BitVec 256 => ¬ GoodKey (Fgw sk D glo gw)) ⊆
      Finset.univ.biUnion fun l : Fin D_LAYERS =>
        Finset.univ.filter fun gw : Dw' D → BitVec 256 => kFail l ≤ failCount (Fgw sk D glo gw) l := by
    intro gw hgw
    have hng := (Finset.mem_filter.mp hgw).2
    unfold GoodKey at hng; push Not at hng
    obtain ⟨l, hl⟩ := hng
    exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩⟩
  calc _ ≤ ((Finset.univ.biUnion fun l : Fin D_LAYERS =>
          Finset.univ.filter fun gw : Dw' D → BitVec 256 => kFail l ≤ failCount (Fgw sk D glo gw) l).card : ENNReal) := by
        exact_mod_cast Finset.card_le_card hU
    _ ≤ ∑ l : Fin D_LAYERS, ((Finset.univ.filter fun gw : Dw' D → BitVec 256 =>
          kFail l ≤ failCount (Fgw sk D glo gw) l).card : ENNReal) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _l : Fin D_LAYERS, ENNReal.ofReal (((2 : ℝ) ^ 172)⁻¹) * Fintype.card (Dw' D → BitVec 256) :=
        Finset.sum_le_sum fun l _ => hlayer l
    _ = ENNReal.ofReal (4 * ((2 : ℝ) ^ 172)⁻¹) * Fintype.card (Dw' D → BitVec 256) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            ENNReal.ofReal_mul (by norm_num)]
        simp [D_LAYERS]

noncomputable def rFix' (glo : Dlo' D → BitVec 256) (msg : Message) : RVal :=
  rOfAns (hLo' D glo (wirePrfMsg (skPrfOf sk) msg))

theorem memDm' (hM : capHmsgDom ⊆ D) (glo : Dlo' D → BitVec 256) (msg : Message) (c : Nat) :
    wireHMsg (rAt (rFix' sk D glo msg) c) msg ∈ Dm' D := by
  have hD : wireHMsg (rAt (rFix' sk D glo msg) c) msg ∈ D := hM (mem_capHmsgDom _ msg)
  have ht := queryTag_wireHMsg (rAt (rFix' sk D glo msg) c) msg
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hD, fun h => h.1 ht⟩, ht⟩

noncomputable def qsm' (hM : capHmsgDom ⊆ D) (glo : Dlo' D → BitVec 256) (msg : Message) : List (Dm' D) :=
  (List.range' 0 M_FTS).map fun c => ⟨wireHMsg (rAt (rFix' sk D glo msg) c) msg, memDm' sk D hM glo msg c⟩

theorem qsm'_nodup (hM : capHmsgDom ⊆ D) (glo : Dlo' D → BitVec 256) (msg : Message) :
    (qsm' sk D hM glo msg).Nodup := by
  unfold qsm'
  refine List.Nodup.map_on ?_ List.nodup_range'
  intro a ha b hb heq
  have ha' : a < 2 ^ 97 := lt_trans (by have := List.mem_range'.mp ha; omega : a < M_FTS) (by unfold M_FTS FTS_CTR_BITS; norm_num)
  have hb' : b < 2 ^ 97 := lt_trans (by have := List.mem_range'.mp hb; omega : b < M_FTS) (by unfold M_FTS FTS_CTR_BITS; norm_num)
  have hq := congrArg Subtype.val heq; dsimp only at hq
  exact rAt_inj_of_lt ha' hb' (wireHMsg_inj hq).1

theorem qsm'_map (hM : capHmsgDom ⊆ D) (glo gm gw) (msg : Message) :
    (qsm' sk D hM glo msg).map gm =
      (List.range' 0 M_FTS).map (fun c => hOf' D glo gm gw (wireHMsg (rAt (rFix' sk D glo msg) c) msg)) := by
  unfold qsm'
  rw [List.map_map]
  refine List.map_congr_left fun c _ => ?_
  exact (hOf'_m D glo gm gw _ (memDm' sk D hM glo msg c)).symm

attribute [irreducible] qsm'

def CapEv' (hM : capHmsgDom ⊆ D) (glo : Dlo' D → BitVec 256) (msg : Message)
    (gm : Dm' D → BitVec 256) (gw : Dw' D → BitVec 256) : Prop :=
  ∃ β ∈ NodupSeqs (REJ_CAP + 1), EB (DecPos (goodPos' sk D glo gw))
    (β.map (fun b => DecPos (hitPos' sk D glo gw b))) ((qsm' sk D hM glo msg).map gm)

/-- Core inductive link: if `signTryLoopMemo` returns `none`, either every trial fails or
    it encounters `REJ_CAP + 1 - rejCnt` pairwise-distinct failed blocks not in `bl`. -/
theorem cap_link' (glo gm gw) (msg : Message) :
    ∀ fuel i bl rejCnt, BadSound (hOf' D glo gm gw) (skSeedOf sk) bl → rejCnt ≤ REJ_CAP →
      evalWithAnswerFn (hOf' D glo gm gw) (signTryLoopMemo (skSeedOf sk) (rFix' sk D glo msg) msg fuel i bl rejCnt) = none →
      (∀ c, i ≤ c → c < i + fuel →
        ¬ DecPos (goodPos' sk D glo gw) (hOf' D glo gm gw (wireHMsg (rAt (rFix' sk D glo msg) c) msg))) ∨
      ∃ β ∈ NodupSeqs (REJ_CAP + 1 - rejCnt),
        (∀ b ∈ β, (b.1.val, b.2) ∉ bl) ∧
        EB (DecPos (goodPos' sk D glo gw))
          (β.map (fun b => DecPos (hitPos' sk D glo gw b)))
          ((List.range' i fuel).map (fun c => hOf' D glo gm gw (wireHMsg (rAt (rFix' sk D glo msg) c) msg))) := by
  intro fuel
  induction fuel with
  | zero => intro i _ _ _ _ _; left; intro c h1 h2; omega
  | succ fuel ih =>
    intro i bl rejCnt hb hrej hnone
    have notGood : ∀ gd : HMsgOut, decodeHMsg (hOf' D glo gm gw (wireHMsg (rAt (rFix' sk D glo msg) i) msg)) = some gd →
        (∃ l, l < D_LAYERS ∧ layerFails (hOf' D glo gm gw) (skSeedOf sk) l gd.pos.val) →
        ¬ DecPos (goodPos' sk D glo gw) (hOf' D glo gm gw (wireHMsg (rAt (rFix' sk D glo msg) i) msg)) := by
      rintro gd hd ⟨l, hl, hf⟩ ⟨gd', hd', hgood⟩
      rw [hd] at hd'; cases hd'
      have hf0 := (layerFails_hOf'_m sk D glo gm (fun _ => 0) gw l gd.pos.val).mp hf
      rw [layerFails_iff_leafFail] at hf0
      unfold goodPos' survivors at hgood
      have hfalse := (Finset.mem_filter.mp hgood).2 ⟨l, hl⟩
      have htrue : Fgw sk D glo gw ⟨l, hl⟩ (gd.pos.val / 2 ^ htBitOffset l) = true :=
        (FX_eq_true _ _ _ _).mpr hf0
      rw [htrue] at hfalse; cases hfalse
    have extL : ¬ DecPos (goodPos' sk D glo gw) (hOf' D glo gm gw (wireHMsg (rAt (rFix' sk D glo msg) i) msg)) →
        (∀ c, i + 1 ≤ c → c < i + 1 + fuel →
          ¬ DecPos (goodPos' sk D glo gw) (hOf' D glo gm gw (wireHMsg (rAt (rFix' sk D glo msg) c) msg))) →
        (∀ c, i ≤ c → c < i + (fuel + 1) →
          ¬ DecPos (goodPos' sk D glo gw) (hOf' D glo gm gw (wireHMsg (rAt (rFix' sk D glo msg) c) msg))) := by
      intro hnu hall c hc1 hc2
      by_cases hci : c = i
      · subst hci; exact hnu
      · exact hall c (by omega) (by omega)
    have extR : ∀ β : List Block, ¬ DecPos (goodPos' sk D glo gw) (hOf' D glo gm gw (wireHMsg (rAt (rFix' sk D glo msg) i) msg)) →
        EB (DecPos (goodPos' sk D glo gw)) (β.map (fun b => DecPos (hitPos' sk D glo gw b)))
          ((List.range' (i + 1) fuel).map (fun c => hOf' D glo gm gw (wireHMsg (rAt (rFix' sk D glo msg) c) msg))) →
        EB (DecPos (goodPos' sk D glo gw)) (β.map (fun b => DecPos (hitPos' sk D glo gw b)))
          (hOf' D glo gm gw (wireHMsg (rAt (rFix' sk D glo msg) i) msg) ::
            (List.range' (i + 1) fuel).map (fun c => hOf' D glo gm gw (wireHMsg (rAt (rFix' sk D glo msg) c) msg))) := by
      intro β hnu hE; cases β with | nil => trivial | cons b β => exact Or.inr ⟨hnu, hE⟩
    rw [List.range'_succ, List.map_cons]
    unfold signTryLoopMemo at hnone
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hnone
    cases hd : decodeHMsg (hOf' D glo gm gw (wireHMsg (rAt (rFix' sk D glo msg) i) msg)) with
    | none =>
      rw [hd] at hnone
      have hnu : ¬ DecPos (goodPos' sk D glo gw) (hOf' D glo gm gw (wireHMsg (rAt (rFix' sk D glo msg) i) msg)) := by
        rintro ⟨gd, hgd, _⟩; rw [hd] at hgd; cases hgd
      rcases ih (i + 1) bl rejCnt hb hrej hnone with hall | ⟨β, hβ, hnotbl, hE⟩
      · exact Or.inl (extL hnu hall)
      · exact Or.inr ⟨β, hβ, hnotbl, extR β hnu hE⟩
    | some gd =>
      rw [hd] at hnone; dsimp only at hnone
      by_cases hsk : badSkip bl gd.pos.val = true
      · rw [if_pos hsk] at hnone
        simp only [badSkip, List.any_eq_true, beq_iff_eq] at hsk
        obtain ⟨p, hp, hpeq⟩ := hsk
        obtain ⟨hpl, hpf⟩ := hb p hp
        have hnu := notGood gd hd ⟨p.1, hpl, hpf gd.pos.val hpeq⟩
        rcases ih (i + 1) bl rejCnt hb hrej hnone with hall | ⟨β, hβ, hnotbl, hE⟩
        · exact Or.inl (extL hnu hall)
        · exact Or.inr ⟨β, hβ, hnotbl, extR β hnu hE⟩
      · rw [if_neg hsk] at hnone
        simp only [evalWithAnswerFn_bind] at hnone
        have hfts := evalWithAnswerFn_ftsSignM_canon (hOf' D glo gm gw) (skSeedOf sk) gd
        have hcan := signHtLoopE_canon (hOf' D glo gm gw) (skSeedOf sk) gd.pos.val D_LAYERS [] [] [] [] le_rfl
        simp only [Nat.sub_self, htBitOffset, pow_zero, Nat.div_one, canonLayerInput, ↓reduceIte] at hcan
        rw [← hfts] at hcan
        cases he : evalWithAnswerFn (hOf' D glo gm gw) (signHtLoopE (skSeedOf sk) D_LAYERS gd.pos.val
            (evalWithAnswerFn (hOf' D glo gm gw) (ftsSignM (skSeedOf sk) gd)).1 [] [] [] []) with
        | inr res => rw [he] at hnone; simp at hnone
        | inl fl =>
          rw [he] at hnone hcan; dsimp only at hnone
          obtain ⟨_, hfl, hf⟩ := hcan
          have hnu := notGood gd hd ⟨fl, hfl, hf⟩
          let b0 : Block := (⟨fl, hfl⟩, gd.pos.val / 2 ^ htBitOffset fl)
          have hb0B : b0 ∈ Blocks := mem_Blocks.mpr (div_htBitOffset_lt_prLeaves ⟨fl, hfl⟩ gd.pos.isLt)
          have hb0_notbl : (b0.1.val, b0.2) ∉ bl := by
            intro hmem
            apply hsk
            simp only [badSkip, List.any_eq_true, beq_iff_eq]
            exact ⟨(fl, gd.pos.val / 2 ^ htBitOffset fl), hmem, rfl⟩
          have hhit : DecPos (hitPos' sk D glo gw b0)
              (hOf' D glo gm gw (wireHMsg (rAt (rFix' sk D glo msg) i) msg)) :=
            ⟨gd, hd, rfl, (layerFails_hOf'_m sk D glo gm (fun _ => 0) gw fl gd.pos.val).mp hf⟩
          by_cases hcap : rejCnt + 1 > REJ_CAP
          · rw [if_pos hcap] at hnone; right
            refine ⟨[b0], (mem_NodupSeqs _ _).mpr ⟨by simp; omega, List.nodup_singleton b0,
              fun b hb => by rcases List.mem_singleton.mp hb with rfl; exact hb0B⟩,
              fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact hb0_notbl,
              Or.inl ⟨hhit, by simp only [List.map_nil, EB]⟩⟩
          · rw [if_neg hcap] at hnone
            rcases ih (i + 1) (bl ++ [(fl, gd.pos.val / 2 ^ htBitOffset fl)]) (rejCnt + 1)
                (badSound_append hb hfl hf) (by omega) hnone with hall | ⟨β, hβ, hnotbl', hE'⟩
            · exact Or.inl (extL hnu hall)
            · right
              obtain ⟨hlen, hnd, hallB⟩ := (mem_NodupSeqs _ _).mp hβ
              have hb0_not_β : b0 ∉ β := fun hmem =>
                hnotbl' b0 hmem (List.mem_append_right bl (List.mem_singleton_self _))
              refine ⟨b0 :: β, (mem_NodupSeqs _ _).mpr ⟨by simp [hlen]; omega,
                List.nodup_cons.mpr ⟨hb0_not_β, hnd⟩,
                fun b hb => by rcases List.mem_cons.mp hb with rfl | hb; exact hb0B; exact hallB b hb⟩,
                fun b hb => by
                  rcases List.mem_cons.mp hb with rfl | hb
                  · exact hb0_notbl
                  · exact fun hmem => hnotbl' b hb (List.mem_append_left _ hmem),
                Or.inl ⟨hhit, hE'⟩⟩

theorem sign_ne_implies_CapEv' (hM : capHmsgDom ⊆ D) (glo gm gw) (msg : Message)
    (hne : evalWithAnswerFn (hOf' D glo gm gw) (signIdeal (sk, msg)) ≠
      evalWithAnswerFn (hOf' D glo gm gw) (signIdealPlain (sk, msg))) :
    CapEv' sk D hM glo msg gm gw := by
  have hnone : evalWithAnswerFn (hOf' D glo gm gw) (signIdeal (sk, msg)) = none := by
    rcases evalWithAnswerFn_signIdeal_eq_plain (hOf' D glo gm gw) (sk, msg) with h1 | h2
    · exact h1
    · exact absurd h2 hne
  have hloop := signIdeal_loop_none (hOf' D glo gm gw) sk msg hnone
  have hr : rOfAns (hOf' D glo gm gw (wirePrfMsg (skPrfOf sk) msg)) = rFix' sk D glo msg := by
    rw [hOf'_lo_eq D glo gm gw _ (by rw [queryTag_wirePrfMsg]; decide) (by rw [queryTag_wirePrfMsg]; decide)]
    rfl
  rw [hr] at hloop
  rcases cap_link' sk D glo gm gw msg M_FTS 0 [] 0 (badSound_nil _ _) (Nat.zero_le _) hloop with
    hall | ⟨β, hβ, _, hE⟩
  · exfalso
    apply hne
    rw [hnone]; symm
    refine signIdealPlain_none_of_all_bad (hOf' D glo gm gw) sk msg fun c hc gd hd => ?_
    rw [hr] at hd
    have hnot := hall c (Nat.zero_le _) (by omega)
    by_contra hgood
    apply hnot
    refine ⟨gd, hd, ?_⟩
    unfold goodPos' survivors
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun l => ?_⟩
    unfold Fgw
    rw [FX_eq_false]
    intro hlf
    apply hgood
    refine ⟨l.val, l.isLt, (layerFails_hOf'_m sk D glo gm (fun _ => 0) gw l.val gd.pos.val).mpr ?_⟩
    rwa [layerFails_iff_leafFail]
  · exact ⟨β, hβ, by rw [qsm'_map sk D hM glo gm gw msg]; exact hE⟩

open Classical in
theorem fiber_bound_cap (hM : capHmsgDom ⊆ D) (hW : CoversWots D) (glo : Dlo' D → BitVec 256) :
    (Fintype.card {p : (Dm' D → BitVec 256) × (Dw' D → BitVec 256) //
        ∃ msg : Message, evalWithAnswerFn (hOf' D glo p.1 p.2) (signIdeal (sk, msg)) ≠
          evalWithAnswerFn (hOf' D glo p.1 p.2) (signIdealPlain (sk, msg))} : ENNReal) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ 135) *
        ((Fintype.card (Dm' D → BitVec 256) : ENNReal) * (Fintype.card (Dw' D → BitVec 256) : ENNReal)) := by
  set A := Fintype.card (Dm' D → BitVec 256) with hA
  set Bw := Fintype.card (Dw' D → BitVec 256) with hBw
  set G0inv : ENNReal := (MIN_SURVIVORS : ENNReal)⁻¹
  let CP : Message → Finset ((Dm' D → BitVec 256) × (Dw' D → BitVec 256)) := fun msg =>
    Finset.univ.filter fun p => GoodKey (Fgw sk D glo p.2) ∧ CapEv' sk D hM glo msg p.1 p.2
  have hsub : (Finset.univ.filter fun p : (Dm' D → BitVec 256) × (Dw' D → BitVec 256) =>
      ∃ msg : Message, evalWithAnswerFn (hOf' D glo p.1 p.2) (signIdeal (sk, msg)) ≠
        evalWithAnswerFn (hOf' D glo p.1 p.2) (signIdealPlain (sk, msg))) ⊆
      (Finset.univ.filter fun p : (Dm' D → BitVec 256) × (Dw' D → BitVec 256) => ¬ GoodKey (Fgw sk D glo p.2)) ∪
      (Finset.univ : Finset Message).biUnion CP := by
    intro p hp; rw [Finset.mem_filter] at hp
    by_cases hc : GoodKey (Fgw sk D glo p.2)
    · obtain ⟨msg, hne⟩ := hp.2
      apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      exact ⟨msg, Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hc, sign_ne_implies_CapEv' sk D hM glo p.1 p.2 msg hne⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
  have hconc : ((Finset.univ.filter fun p : (Dm' D → BitVec 256) × (Dw' D → BitVec 256) =>
      ¬ GoodKey (Fgw sk D glo p.2)).card : ENNReal) ≤
      ENNReal.ofReal (4 * ((2 : ℝ) ^ 172)⁻¹) * ((A : ENNReal) * (Bw : ENNReal)) := by
    rw [card_filter_prod]
    have hterm : ∀ gw : Dw' D → BitVec 256,
        (Finset.univ.filter fun gm : Dm' D → BitVec 256 => ¬ GoodKey (Fgw sk D glo (gm, gw).2)).card =
          if ¬ GoodKey (Fgw sk D glo gw) then A else 0 := by
      intro gw; by_cases h : ¬ GoodKey (Fgw sk D glo gw) <;> simp [h, hA]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, Nat.cast_mul]
    calc ((Finset.univ.filter fun gw : Dw' D → BitVec 256 => ¬ GoodKey (Fgw sk D glo gw)).card : ENNReal) * (A : ENNReal)
        ≤ (ENNReal.ofReal (4 * ((2 : ℝ) ^ 172)⁻¹) * (Bw : ENNReal)) * (A : ENNReal) :=
          mul_le_mul' (card_gw'_not_goodKey sk D hW glo) le_rfl
      _ = ENNReal.ofReal (4 * ((2 : ℝ) ^ 172)⁻¹) * ((A : ENNReal) * (Bw : ENNReal)) := by ring
  have hcapPart : ∀ msg : Message, ((CP msg).card : ENNReal) ≤
      G0inv ^ (REJ_CAP + 1) * ((((4 * HT_INST : ℕ) : ENNReal) ^ (REJ_CAP + 1)) *
        (((2 : ENNReal) ^ PR_BITS)⁻¹) ^ (REJ_CAP + 1)) * ((A : ENNReal) * (Bw : ENNReal)) := by
    intro msg
    show ((Finset.univ.filter fun p : (Dm' D → BitVec 256) × (Dw' D → BitVec 256) =>
      GoodKey (Fgw sk D glo p.2) ∧ CapEv' sk D hM glo msg p.1 p.2).card : ENNReal) ≤ _
    rw [card_filter_prod, Nat.cast_sum]
    have hper : ∀ gw : Dw' D → BitVec 256, ((Finset.univ.filter fun gm : Dm' D → BitVec 256 =>
        GoodKey (Fgw sk D glo (gm, gw).2) ∧ CapEv' sk D hM glo msg (gm, gw).1 (gm, gw).2).card : ENNReal) ≤
        ∑ β ∈ NodupSeqs (REJ_CAP + 1),
          (if ∀ b ∈ β, blockBad' sk D hW glo gw b then (β.map fun b => (bw b : ENNReal)).prod else 0) *
            (G0inv ^ (REJ_CAP + 1) * (A : ENNReal)) := by
      intro gw
      by_cases hG : GoodKey (Fgw sk D glo gw)
      · have hsubβ : (Finset.univ.filter fun gm : Dm' D → BitVec 256 =>
            GoodKey (Fgw sk D glo (gm, gw).2) ∧ CapEv' sk D hM glo msg (gm, gw).1 (gm, gw).2) ⊆
            (NodupSeqs (REJ_CAP + 1)).biUnion (fun β => Finset.univ.filter fun gm : Dm' D → BitVec 256 =>
              EB (DecPos (goodPos' sk D glo gw)) (β.map fun b => DecPos (hitPos' sk D glo gw b))
                ((qsm' sk D hM glo msg).map gm)) := by
          intro gm hgm; obtain ⟨β, hβ, hE⟩ := (Finset.mem_filter.mp hgm).2.2
          exact Finset.mem_biUnion.mpr ⟨β, hβ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩⟩
        refine le_trans (Nat.cast_le.mpr ((Finset.card_le_card hsubβ).trans Finset.card_biUnion_le)) ?_
        rw [Nat.cast_sum]; refine Finset.sum_le_sum fun β hβ => ?_
        obtain ⟨hlen, _, hβB⟩ := (mem_NodupSeqs _ _).mp hβ; rw [← Fintype.card_subtype]
        have hEB := card_EB_le (α := Dm' D) (DecPos (goodPos' sk D glo gw))
          (card_decPos_good'_ne_zero sk D glo gw hG)
          (qsm' sk D hM glo msg) (qsm'_nodup sk D hM glo msg)
          (β.map fun b => DecPos (hitPos' sk D glo gw b))
        rw [List.map_map] at hEB; refine hEB.trans ?_
        have hprod := prod_ite_le (blockBad' sk D hW glo gw) (fun b => (bw b : ENNReal))
          ((fun A' => (Fintype.card {u : BitVec 256 // A' u} : ENNReal) /
            (Fintype.card {u : BitVec 256 // DecPos (goodPos' sk D glo gw) u} : ENNReal)) ∘
              (fun b => DecPos (hitPos' sk D glo gw b))) G0inv β (REJ_CAP + 1) hlen
          (fun b hb => rr'_le sk D hW glo gw hG b (hβB b hb))
        calc _ ≤ ((if ∀ b ∈ β, blockBad' sk D hW glo gw b then (β.map fun b => (bw b : ENNReal)).prod else 0) *
              G0inv ^ (REJ_CAP + 1)) * (A : ENNReal) := mul_le_mul' hprod le_rfl
          _ = _ := by ring
      · have : (Finset.univ.filter fun gm : Dm' D → BitVec 256 =>
            GoodKey (Fgw sk D glo (gm, gw).2) ∧ CapEv' sk D hM glo msg (gm, gw).1 (gm, gw).2) = ∅ := by
          ext gm; simp [hG]
        rw [this, Finset.card_empty, Nat.cast_zero]; exact zero_le
    calc _ ≤ ∑ gw : Dw' D → BitVec 256, ∑ β ∈ NodupSeqs (REJ_CAP + 1),
          (if ∀ b ∈ β, blockBad' sk D hW glo gw b then (β.map fun b => (bw b : ENNReal)).prod else 0) *
            (G0inv ^ (REJ_CAP + 1) * (A : ENNReal)) := Finset.sum_le_sum fun gw _ => hper gw
      _ = ∑ β ∈ NodupSeqs (REJ_CAP + 1), (β.map fun b => (bw b : ENNReal)).prod *
            (G0inv ^ (REJ_CAP + 1) * (A : ENNReal)) *
              (Fintype.card {gw : Dw' D → BitVec 256 // ∀ b ∈ β, blockBad' sk D hW glo gw b} : ENNReal) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ => ?_
          simp_rw [ite_mul, zero_mul]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, Fintype.card_subtype]; ring
      _ ≤ ∑ β ∈ NodupSeqs (REJ_CAP + 1), (β.map fun b => (bw b : ENNReal)).prod *
            (G0inv ^ (REJ_CAP + 1) * (A : ENNReal)) *
              ((((2 : ENNReal) ^ PR_BITS)⁻¹) ^ (REJ_CAP + 1) * (Bw : ENNReal)) :=
          Finset.sum_le_sum fun β hβ => by
            obtain ⟨hlen, hnd, hβB⟩ := (mem_NodupSeqs _ _).mp hβ
            refine mul_le_mul' le_rfl ?_
            rw [← hlen]
            exact card_gw'_allBad sk D hW glo β hnd hβB
      _ = G0inv ^ (REJ_CAP + 1) * ((((2 : ENNReal) ^ PR_BITS)⁻¹) ^ (REJ_CAP + 1) *
            (∑ β ∈ NodupSeqs (REJ_CAP + 1), (β.map fun b => (bw b : ENNReal)).prod)) *
            ((A : ENNReal) * (Bw : ENNReal)) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
      _ ≤ G0inv ^ (REJ_CAP + 1) * ((((2 : ENNReal) ^ PR_BITS)⁻¹) ^ (REJ_CAP + 1) *
            (∑ β ∈ AllSeqs (REJ_CAP + 1), (β.map fun b => (bw b : ENNReal)).prod)) *
            ((A : ENNReal) * (Bw : ENNReal)) := by
          gcongr
          exact nodupSeqs_subset_allSeqs _
      _ = _ := by rw [sum_AllSeqs_prod_bw]; ring
  have hcardMsg : ((Finset.univ : Finset Message).card : ENNReal) = 2 ^ 256 := by
    rw [Finset.card_univ, card_bitVec_any, Nat.cast_pow, Nat.cast_ofNat]
  rw [Fintype.card_subtype]
  calc _ ≤ ((Finset.univ.filter fun p : (Dm' D → BitVec 256) × (Dw' D → BitVec 256) =>
          ¬ GoodKey (Fgw sk D glo p.2)).card : ENNReal) + ∑ msg : Message, ((CP msg).card : ENNReal) := by
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h2 := Finset.card_biUnion_le (s := (Finset.univ : Finset Message)) (t := CP)
        calc _ ≤ (((Finset.univ.filter fun p : (Dm' D → BitVec 256) × (Dw' D → BitVec 256) =>
              ¬ GoodKey (Fgw sk D glo p.2)).card + ∑ msg : Message, (CP msg).card : ℕ) : ENNReal) := by
              exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
          _ = _ := by simp only [Nat.cast_add, Nat.cast_sum]
    _ ≤ ENNReal.ofReal (4 * ((2 : ℝ) ^ 172)⁻¹) * ((A : ENNReal) * (Bw : ENNReal)) +
        ∑ _msg : Message, G0inv ^ (REJ_CAP + 1) * ((((4 * HT_INST : ℕ) : ENNReal) ^ (REJ_CAP + 1)) *
          (((2 : ENNReal) ^ PR_BITS)⁻¹) ^ (REJ_CAP + 1)) * ((A : ENNReal) * (Bw : ENNReal)) :=
        add_le_add hconc (Finset.sum_le_sum fun msg _ => hcapPart msg)
    _ = (ENNReal.ofReal (4 * ((2 : ℝ) ^ 172)⁻¹) +
          (2 : ENNReal) ^ 256 * (G0inv ^ (REJ_CAP + 1) * ((((4 * HT_INST : ℕ) : ENNReal) ^ (REJ_CAP + 1)) *
            (((2 : ENNReal) ^ PR_BITS)⁻¹) ^ (REJ_CAP + 1)))) * ((A : ENNReal) * (Bw : ENNReal)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcardMsg]; ring
    _ ≤ (ENNReal.ofReal (4 * ((2 : ℝ) ^ 172)⁻¹) + ENNReal.ofReal ((1 / 2 : ℝ) ^ 136)) *
          ((A : ENNReal) * (Bw : ENNReal)) := by gcongr; exact cap_tail_le
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ 135) * ((A : ENNReal) * (Bw : ENNReal)) := by gcongr; exact total_cap_tail

open Classical in
theorem prob_exists_signIdeal_ne_plain (hM : capHmsgDom ⊆ D) (hW : CoversWots D) :
    Pr[fun g : D → BitVec 256 =>
        ∃ msg : Message, evalWithAnswerFn (extend D ∅ g) (signIdeal (sk, msg)) ≠
          evalWithAnswerFn (extend D ∅ g) (signIdealPlain (sk, msg)) |
        tableDraw D] ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ 135) := by
  have hunif : tableDraw D = ($ᵗ (D → BitVec 256) : ProbComp (D → BitVec 256)) := by
    unfold tableDraw; rfl
  rw [hunif, probEvent_uniformSample]
  have hfiber : ∀ glo : Dlo' D → BitVec 256,
      (Fintype.card {ghi : Dhi' D → BitVec 256 //
          ∃ msg : Message, evalWithAnswerFn (extend D ∅ ((splitD' D).symm (glo, ghi))) (signIdeal (sk, msg)) ≠
            evalWithAnswerFn (extend D ∅ ((splitD' D).symm (glo, ghi))) (signIdealPlain (sk, msg))} : ENNReal) /
        (Fintype.card (Dhi' D → BitVec 256) : ENNReal) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ 135) := by
    intro glo
    let eH : {ghi : Dhi' D → BitVec 256 //
        ∃ msg : Message, evalWithAnswerFn (extend D ∅ ((splitD' D).symm (glo, ghi))) (signIdeal (sk, msg)) ≠
          evalWithAnswerFn (extend D ∅ ((splitD' D).symm (glo, ghi))) (signIdealPlain (sk, msg))} ≃
      {p : (Dm' D → BitVec 256) × (Dw' D → BitVec 256) //
        ∃ msg : Message, evalWithAnswerFn (hOf' D glo p.1 p.2) (signIdeal (sk, msg)) ≠
          evalWithAnswerFn (hOf' D glo p.1 p.2) (signIdealPlain (sk, msg))} :=
      { toFun := fun ⟨ghi, h⟩ => ⟨splitH' D ghi, by unfold hOf'; simpa [(splitH' D).symm_apply_apply] using h⟩
        invFun := fun ⟨p, h⟩ => ⟨(splitH' D).symm p, h⟩
        left_inv := fun ⟨ghi, _⟩ => Subtype.ext ((splitH' D).symm_apply_apply ghi)
        right_inv := fun ⟨p, _⟩ => Subtype.ext ((splitH' D).apply_symm_apply p) }
    have hc : Fintype.card _ = Fintype.card _ := Fintype.card_congr eH
    have hden : Fintype.card (Dhi' D → BitVec 256) =
        Fintype.card (Dm' D → BitVec 256) * Fintype.card (Dw' D → BitVec 256) := by
      rw [Fintype.card_congr (splitH' D), Fintype.card_prod]
    rw [hc, hden, Nat.cast_mul]
    exact ENNReal.div_le_of_le_mul (fiber_bound_cap sk D hM hW glo)
  let eAll : {g : D → BitVec 256 //
      ∃ msg : Message, evalWithAnswerFn (extend D ∅ g) (signIdeal (sk, msg)) ≠
        evalWithAnswerFn (extend D ∅ g) (signIdealPlain (sk, msg))} ≃
      (glo : Dlo' D → BitVec 256) × {ghi : Dhi' D → BitVec 256 //
        ∃ msg : Message, evalWithAnswerFn (extend D ∅ ((splitD' D).symm (glo, ghi))) (signIdeal (sk, msg)) ≠
          evalWithAnswerFn (extend D ∅ ((splitD' D).symm (glo, ghi))) (signIdealPlain (sk, msg))} :=
    { toFun := fun ⟨g, hg⟩ =>
        ⟨(splitD' D g).1, ⟨(splitD' D g).2, by simpa [(splitD' D).symm_apply_apply] using hg⟩⟩
      invFun := fun ⟨glo, ⟨ghi, hgh⟩⟩ => ⟨(splitD' D).symm (glo, ghi), hgh⟩
      left_inv := fun ⟨g, _⟩ => Subtype.ext ((splitD' D).symm_apply_apply g)
      right_inv := fun ⟨glo, ⟨ghi, _⟩⟩ => by
        have h1 : (splitD' D ((splitD' D).symm (glo, ghi))).1 = glo := congrArg Prod.fst ((splitD' D).apply_symm_apply (glo, ghi))
        have h2 : (splitD' D ((splitD' D).symm (glo, ghi))).2 = ghi := congrArg Prod.snd ((splitD' D).apply_symm_apply (glo, ghi))
        exact Sigma.ext h1 ((Subtype.heq_iff_coe_eq (fun _ => by dsimp only; rw [h1])).mpr h2) }
  have hcardAll : (Fintype.card {g : D → BitVec 256 //
      ∃ msg : Message, evalWithAnswerFn (extend D ∅ g) (signIdeal (sk, msg)) ≠
        evalWithAnswerFn (extend D ∅ g) (signIdealPlain (sk, msg))} : ENNReal) =
      ∑ glo : Dlo' D → BitVec 256,
        (Fintype.card {ghi : Dhi' D → BitVec 256 //
          ∃ msg : Message, evalWithAnswerFn (extend D ∅ ((splitD' D).symm (glo, ghi))) (signIdeal (sk, msg)) ≠
            evalWithAnswerFn (extend D ∅ ((splitD' D).symm (glo, ghi))) (signIdealPlain (sk, msg))} : ENNReal) := by
    rw [Fintype.card_congr eAll, Fintype.card_sigma, Nat.cast_sum]
  have hcardDenom : (Fintype.card (D → BitVec 256) : ENNReal) =
      (Fintype.card (Dlo' D → BitVec 256) : ENNReal) * (Fintype.card (Dhi' D → BitVec 256) : ENNReal) := by
    rw [Fintype.card_congr (splitD' D), Fintype.card_prod, Nat.cast_mul]
  have hloPos : (Fintype.card (Dlo' D → BitVec 256) : ENNReal) ≠ 0 := card_fun_ne_zero _
  have hloTop : (Fintype.card (Dlo' D → BitVec 256) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← Fintype.card_subtype, hcardAll, hcardDenom, ENNReal.div_eq_inv_mul, Finset.mul_sum]
  simp_rw [← ENNReal.div_eq_inv_mul]
  calc ∑ glo : Dlo' D → BitVec 256, _ / ((Fintype.card (Dlo' D → BitVec 256) : ENNReal) *
        (Fintype.card (Dhi' D → BitVec 256) : ENNReal))
      = ∑ glo : Dlo' D → BitVec 256,
        (_ / (Fintype.card (Dhi' D → BitVec 256) : ENNReal)) / (Fintype.card (Dlo' D → BitVec 256) : ENNReal) := by
          apply Finset.sum_congr rfl; intro glo _
          rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hloPos) (Or.inl hloTop), div_eq_mul_inv, div_eq_mul_inv]; ring
    _ ≤ ∑ _glo : Dlo' D → BitVec 256, ENNReal.ofReal ((1 / 2 : ℝ) ^ 135) / (Fintype.card (Dlo' D → BitVec 256) : ENNReal) :=
        Finset.sum_le_sum fun glo _ => ENNReal.div_le_div_right (hfiber glo) _
    _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ 135) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ENNReal.div_eq_inv_mul,
          ← mul_assoc, ENNReal.mul_inv_cancel hloPos hloTop, one_mul]

end CapDomain

/-! ### 6. Final `trimmed_ideal_le_plain` Theorem -/

theorem shared_event_add_le {α : Type} (p1 p2 : OracleComp World α) (E : α → Prop)
    (D : Finset Query) (h1 : footprint p1 ⊆ D) (h2 : footprint p2 ⊆ D)
    (Bad : (D → BitVec 256) → Prop)
    (hagree : ∀ g, ¬ Bad g →
      simulateQ (fixed (extend D ∅ g)) p1 = simulateQ (fixed (extend D ∅ g)) p2) :
    Pr[E | (simulateQ shared p1).run' ∅] ≤
      Pr[E | (simulateQ shared p2).run' ∅] + Pr[Bad | tableDraw D] := by
  classical
  have hprob : ∀ {β : Type} {c1 c2 : ProbComp β} {P : β → Prop}, 𝒮[c1] = 𝒮[c2] → Pr[P | c1] = Pr[P | c2] := by
    intro β c1 c2 P heq
    simp only [probEvent_eq_tsum_ite, probOutput_def, heq]
  rw [hprob (shared_eager p1 D h1 ∅), hprob (shared_eager p2 D h2 ∅)]
  rw [probEvent_bind_eq_tsum, probEvent_bind_eq_tsum, probEvent_eq_tsum_ite, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun g => ?_
  by_cases hb : Bad g
  · rw [if_pos hb]
    calc Pr[= g | tableDraw D] * Pr[E | simulateQ (fixed (extend D ∅ g)) p1]
        ≤ Pr[= g | tableDraw D] * 1 := mul_le_mul' le_rfl probEvent_le_one
      _ = Pr[= g | tableDraw D] := mul_one _
      _ ≤ _ := le_add_self
  · rw [if_neg hb, add_zero, hagree g hb]

/-- **Main Cap-Reduction Theorem (`REJ_CAP = 11`, all-layer `BAD_LIST`)**:
    Replacing the RV64IM memoized+capped signer `idealProgram` with the uncapped plain signer `progWith signPlain`
    incurs at most `2^-135` additive forging advantage. -/
theorem trimmed_ideal_le_plain (adv : Adversary cubicSizes) (Q : Nat) :
    Pr[= true | (simulateQ shared (gameTrimmed idealProgram Q adv)).run' ∅] ≤
      Pr[= true | (simulateQ shared (gameTrimmed (progWith signPlain) Q adv)).run' ∅] +
        ENNReal.ofReal ((1 / 2 : ℝ) ^ 135) := by
  have hsplit : ∀ (progs : Programs cubicSizes),
      Pr[= true | (simulateQ shared (gameTrimmed progs Q adv)).run' ∅] =
        ∑' sk : SecretKey, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)] *
          Pr[fun b => b = true | (simulateQ shared (gameTrimmedWithSk progs Q adv sk)).run' ∅] := by
    intro progs
    rw [← probEvent_eq_eq_probOutput]
    unfold gameTrimmed
    rw [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
    have hsk : (simulateQ shared (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey)).run ∅ =
        (fun sk => (sk, ∅)) <$> ($ᵗ SecretKey : ProbComp SecretKey) := rfl
    rw [hsk, map_eq_pure_bind, bind_assoc]
    simp only [pure_bind, probEvent_bind_eq_tsum]
    rfl
  rw [hsplit idealProgram, hsplit (progWith signPlain)]
  have hper : ∀ sk : SecretKey,
      Pr[fun b => b = true | (simulateQ shared (gameTrimmedWithSk idealProgram Q adv sk)).run' ∅] ≤
        Pr[fun b => b = true | (simulateQ shared (gameTrimmedWithSk (progWith signPlain) Q adv sk)).run' ∅] +
          ENNReal.ofReal ((1 / 2 : ℝ) ^ 135) := by
    intro sk
    let D := footprint (gameTrimmedWithSk idealProgram Q adv sk) ∪
             footprint (gameTrimmedWithSk (progWith signPlain) Q adv sk) ∪
             capHmsgDom ∪ wotsDom
    have h1 : footprint (gameTrimmedWithSk idealProgram Q adv sk) ⊆ D := by
      intro q hq; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hq))
    have h2 : footprint (gameTrimmedWithSk (progWith signPlain) Q adv sk) ⊆ D := by
      intro q hq; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hq))
    have hM : capHmsgDom ⊆ D := fun q hq => Finset.mem_union_left _ (Finset.mem_union_right _ hq)
    have hW : CoversWots D := coversWots_union _
    refine (shared_event_add_le _ _ (fun b => b = true) D h1 h2
      (fun g => ∃ msg, evalWithAnswerFn (extend D ∅ g) (signIdeal (sk, msg)) ≠
        evalWithAnswerFn (extend D ∅ g) (signIdealPlain (sk, msg)))
      (fun g hnot => by
        apply gameTrimmedWithSk_eq_of_sign_agree idealProgram (progWith signPlain)
        · unfold idealProgram progWith; rfl
        · unfold idealProgram progWith; rfl
        · intro msg; by_contra hne; exact hnot ⟨msg, hne⟩)).trans ?_
    exact add_le_add le_rfl (prob_exists_signIdeal_ne_plain sk D hM hW)
  calc ∑' sk : SecretKey, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)] *
          Pr[fun b => b = true | (simulateQ shared (gameTrimmedWithSk idealProgram Q adv sk)).run' ∅]
      ≤ ∑' sk : SecretKey, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)] *
          (Pr[fun b => b = true | (simulateQ shared (gameTrimmedWithSk (progWith signPlain) Q adv sk)).run' ∅] +
            ENNReal.ofReal ((1 / 2 : ℝ) ^ 135)) :=
        ENNReal.tsum_le_tsum fun sk => mul_le_mul' le_rfl (hper sk)
    _ = (∑' sk : SecretKey, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)] *
          Pr[fun b => b = true | (simulateQ shared (gameTrimmedWithSk (progWith signPlain) Q adv sk)).run' ∅]) +
        (∑' sk : SecretKey, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)]) * ENNReal.ofReal ((1 / 2 : ℝ) ^ 135) := by
        simp_rw [mul_add]; rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
    _ ≤ _ := by
        gcongr
        exact mul_le_of_le_one_left (by simp) tsum_probOutput_le_one

end ShrincsGolfCandidate.Cubic3S.Security.Sim

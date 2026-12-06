import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcGridSeg

/-!
# `Cubic3S` Multi-Segment Grid Factorization (`UcGridMulti.lean`)

Exports the unified multi-segment bound `avg_body_bars_segs_le` used by `UcSR3`, `UcSR2`, and `UcNoSR2`:
1. `avg_bars_entry_le_exactSeg1D`: automatic 4-set `(F0, F1, F1h, F2)` classification from any
   pairwise-disjoint witness bar family `(r, i, blk, lf)`, yielding `≤ exactSeg1D q kMid hasLeaf (B0+B1+B2) (B0+B1) B0`!
2. `avg_bars_entry_iso_le`: isolated single-block `(s0 - 1, blk)` specialization yielding
   `exactSeg1D q kMid hasLeaf 1 0 0` / `0 1 0` / `0 0 1` according to `(td[s0-2], td[s0-1])`,
   averaging over `(td[s0-2], td[s0-1])` to `exactSegIso q kMid hasLeaf`!
3. `GridSeg` & `avg_body_bars_segs_le`: single inductive multi-segment theorem factoring
   `Hit(bars) ∧ topSliceOk nt ∧ ∀ seg ∈ segs, segSliceGridOk seg` over pairwise-disjoint segments
   straight into `((512 : ℚ) ^ m)⁻¹ * exactTop1D q nt * (segs.map (GridSeg.bound q)).prod`!

No `sorry`, no `admit`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcBridge

open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Security.CoverGT
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalMid
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalTerm
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPSound
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UpwardSound
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DirectBridge
open ShrincsGolfCandidate.Lib.VarDecomp
open OracleComp
open scoped ENNReal BigOperators

set_option maxRecDepth 65536
set_option linter.constructorNameAsVariable false

noncomputable instance instDecidableSliceDirectOk {q : Nat} (hasLeaf : Bool) (k : Nat)
    (td : Fin k → Fin 8) (tx : Fin 4) (tmr : Fin k → Fin 40) (ttr : Fin 60)
    (M N1 N2 R : Finset (Fin q)) (pd : Fin k → Fin q → Fin 8) (px : Fin q → Fin 4)
    (pmr : Fin k → Fin q → Fin 40) (ptr : Fin q → Fin 60) :
    Decidable (sliceDirectOk hasLeaf k td tx tmr ttr M N1 N2 R pd px pmr ptr) :=
  Classical.propDecidable _

noncomputable instance instDecidableSegSliceGridOk {q : Nat} (s0 kMid : Nat) (hasLeaf : Bool)
    (hs2 : 2 ≤ s0) (hsk : s0 + kMid ≤ 16)
    (td : Fin 17 → Fin 8) (tx : Unit → Fin 4) (tmr : Fin 16 → Fin 40) (ttr : Unit → Fin 60)
    (g : Fin 17 × Fin q → Fin 8) (px : Fin q → Fin 4) (pmr : Fin 16 → Fin q → Fin 40) (ptr : Fin q → Fin 60) :
    Decidable (segSliceGridOk s0 kMid hasLeaf hs2 hsk td tx tmr ttr g px pmr ptr) :=
  instDecidableSliceDirectOk _ _ _ _ _ _ _ _ _ _ _ _ _ _

noncomputable instance instDecidableTopSliceOk {q : Nat} (nt : Nat) (hnt : nt ≤ 15)
    (td : Fin (nt + 1) → Fin 8) (tmr : Fin nt → Fin 40)
    (pd : Fin (nt + 1) → Fin q → Fin 8) (pmr : Fin nt → Fin q → Fin 40) :
    Decidable (topSliceOk nt hnt td tmr pd pmr) :=
  Classical.propDecidable _

private theorem ind_and_mul (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P ∧ Q then (1 : ℚ) else 0) = (if P then 1 else 0) * (if Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private theorem mem_ranks_foldr {α : Type*} {f : α → Finset (Fin 16)} {l : List α} {a : α} {s : Fin 16}
    (ha : a ∈ l) (hs : s ∈ f a) : s ∈ l.foldr (fun x acc => f x ∪ acc) ∅ := by
  induction l with
  | nil => simp at ha
  | cons hd tl ih =>
      simp only [List.mem_cons] at ha
      simp only [List.foldr_cons, Finset.mem_union]
      rcases ha with rfl | htl
      · exact Or.inl hs
      · exact Or.inr (ih htl)

private theorem sliceDirectOk_congr_sets {q : Nat} (hasLeaf : Bool) (k : Nat)
    (td : Fin k → Fin 8) (tx : Fin 4) (tmr : Fin k → Fin 40) (ttr : Fin 60)
    {M M' N1 N1' N2 N2' R R' : Finset (Fin q)}
    (hM : M = M') (hN1 : N1 = N1') (hN2 : N2 = N2') (hR : R = R')
    (pd : Fin k → Fin q → Fin 8) (px : Fin q → Fin 4)
    (pmr : Fin k → Fin q → Fin 40) (ptr : Fin q → Fin 60) :
    sliceDirectOk hasLeaf k td tx tmr ttr M N1 N2 R pd px pmr ptr ↔
    sliceDirectOk hasLeaf k td tx tmr ttr M' N1' N2' R' pd px pmr ptr := by
  subst hM hN1 hN2 hR; rfl
set_option maxHeartbeats 2000000

/-! ### 1. Automatic Bar-to-Boost Classification at Entry `s0` -/

/-- Helper: count distinct blocks among witness bars at a specific row `rTarget` (`1 ≤ rTarget ≤ 15`). -/
def barBlocksAt {m : Nat} (r : Fin m → Fin R_MID) (blk : Fin m → Fin 64) (rTarget : Nat) : Finset (Fin 64) :=
  (Finset.univ.filter fun a : Fin m => (r a).val = rTarget).image blk

/-- Given `m` pairwise-disjoint witness bars `(r, i, blk, lf)` where bars at the same `(row, blk)` have
    distinct leaves `lf`, and every bar touching `{s0-2, s0-1, s0}` has `r a ∈ {s0-3, s0-2, s0-1}`:
    averaging `exact3DStateB hasLeaf kMid` over free entry cells `SE \ P_W` is
    `≤ exactSeg1D q kMid hasLeaf mB n1B n2B` whenever `B0 + B1 + B2 ≤ mB`, `B0 + B1 ≤ n1B`, `B0 ≤ n2B`! -/
theorem avg_bars_entry_le_exactSeg1D {q m : Nat}
    (r : Fin m → Fin R_MID) (hr : ∀ a, 1 ≤ (r a).val)
    (wi : Fin m → Fin q) (blk : Fin m → Fin 64) (lf : Fin m → Fin 8)
    (hdisj : ∀ a b : Fin m, a ≠ b → Disjoint (hit3Bar (r a) (hr a) (wi a)) (hit3Bar (r b) (hr b) (wi b)))
    (hleaf_inj : ∀ a b : Fin m, r a = r b → blk a = blk b → lf a = lf b → a = b)
    (s0 kMid : Nat) (hasLeaf : Bool) (hs2 : 2 ≤ s0) (hs16 : s0 ≤ 16)
    (hbar_row : ∀ a : Fin m, (r a).val ≤ s0 - 1 ∨ s0 + 2 ≤ (r a).val)
    (gW0 : ↥(Finset.univ.biUnion fun a : Fin m => hit3Bar (r a) (hr a) (wi a)) → Fin 8)
    (hgW0 : ∀ a : Fin m,
      gW0 ⟨(⟨(r a).val - 1, by have := (r a).isLt; unfold R_MID at *; omega⟩, wi a),
        Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩⟩ = ⟨(blk a).val / 8, by omega⟩ ∧
      gW0 ⟨(⟨(r a).val, by have := (r a).isLt; unfold R_MID at *; omega⟩, wi a),
        Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩⟩ = ⟨(blk a).val % 8, Nat.mod_lt _ (by decide)⟩ ∧
      gW0 ⟨(⟨(r a).val + 1, by have := (r a).isLt; unfold R_MID at *; omega⟩, wi a),
        Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩⟩ = lf a)
    (td : Fin 17 → Fin 8)
    (mB n1B n2B : Nat)
    (hmB : (barBlocksAt r blk (s0 - 1)).card + (barBlocksAt r blk (s0 - 2)).card + (barBlocksAt r blk (s0 - 3)).card ≤ mB)
    (hn1B : (barBlocksAt r blk (s0 - 1)).card + (barBlocksAt r blk (s0 - 2)).card ≤ n1B)
    (hn2B : (barBlocksAt r blk (s0 - 1)).card ≤ n2B) :
    let P_W : Finset (Fin 17 × Fin q) := Finset.univ.biUnion fun a => hit3Bar (r a) (hr a) (wi a)
    let SE := Finset.univ.filter fun ki : Fin 17 × Fin q => s0 - 2 ≤ ki.1.val ∧ ki.1.val ≤ s0
    let SE_free := SE \ P_W
    (avgPi SE_free (Fin 8) fun gU =>
      let g : Fin 17 × Fin q → Fin 8 := fun ki =>
        if h : ki ∈ P_W then gW0 ⟨ki, h⟩ else if h2 : ki ∈ SE_free then gU ⟨ki, h2⟩ else 0
      exact3DStateB hasLeaf kMid
        (Finset.univ.filter fun i : Fin q => g (⟨s0, Nat.lt_succ_of_le hs16⟩, i) ≠ td ⟨s0, Nat.lt_succ_of_le hs16⟩).card
        (Finset.univ.filter fun i : Fin q => g (⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩, i) ≠ td ⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩ ∧ g (⟨s0, Nat.lt_succ_of_le hs16⟩, i) = td ⟨s0, Nat.lt_succ_of_le hs16⟩).card
        (Finset.univ.filter fun i : Fin q => g (⟨s0 - 2, Nat.lt_of_le_of_lt (Nat.sub_le s0 2) (Nat.lt_succ_of_le hs16)⟩, i) ≠ td ⟨s0 - 2, Nat.lt_of_le_of_lt (Nat.sub_le s0 2) (Nat.lt_succ_of_le hs16)⟩ ∧ g (⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩, i) = td ⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩ ∧ g (⟨s0, Nat.lt_succ_of_le hs16⟩, i) = td ⟨s0, Nat.lt_succ_of_le hs16⟩).card
        (Finset.univ.filter fun i : Fin q => g (⟨s0 - 2, Nat.lt_of_le_of_lt (Nat.sub_le s0 2) (Nat.lt_succ_of_le hs16)⟩, i) = td ⟨s0 - 2, Nat.lt_of_le_of_lt (Nat.sub_le s0 2) (Nat.lt_succ_of_le hs16)⟩ ∧ g (⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩, i) = td ⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩ ∧ g (⟨s0, Nat.lt_succ_of_le hs16⟩, i) = td ⟨s0, Nat.lt_succ_of_le hs16⟩).card) ≤
    exactSeg1D q kMid hasLeaf mB n1B n2B := by
  classical
  intro P_W SE SE_free
  set k0 : Fin 17 := ⟨s0 - 2, Nat.lt_of_le_of_lt (Nat.sub_le s0 2) (Nat.lt_succ_of_le hs16)⟩
  set k1 : Fin 17 := ⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩
  set k2 : Fin 17 := ⟨s0, Nat.lt_succ_of_le hs16⟩
  -- Key geometric fact: two bars on the SAME prior `i` are separated by `|r a - r b| ≥ 3`!
  have hsep_same : ∀ {a b : Fin m}, a ≠ b → wi a = wi b → (r a).val + 3 ≤ (r b).val ∨ (r b).val + 3 ≤ (r a).val := by
    intro a b hab hwi
    by_contra h
    push Not at h
    have hd := hdisj a b hab
    rw [Finset.disjoint_left] at hd
    -- If `|(r a).val - (r b).val| ≤ 2`, their 3-cell vertical bars on `wi a = wi b` overlap!
    have ha := hr a; have hb := hr b; have halt := (r a).isLt; have hblt := (r b).isLt
    unfold R_MID at halt hblt
    have hcase : (r a).val = (r b).val ∨ (r a).val + 1 = (r b).val ∨ (r a).val + 2 = (r b).val ∨
        (r b).val + 1 = (r a).val ∨ (r b).val + 2 = (r a).val := by omega
    rcases hcase with e | e | e | e | e
    · exact hd (by simp [hit3Bar] : (⟨(r a).val, by omega⟩, wi a) ∈ hit3Bar (r a) (hr a) (wi a))
        (by simp only [hit3Bar, hwi, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]; right; left; exact ⟨e, trivial⟩)
    · exact hd (by simp [hit3Bar] : (⟨(r a).val + 1, by omega⟩, wi a) ∈ hit3Bar (r a) (hr a) (wi a))
        (by simp only [hit3Bar, hwi, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]; right; left; exact ⟨e, trivial⟩)
    · exact hd (by simp [hit3Bar] : (⟨(r a).val + 1, by omega⟩, wi a) ∈ hit3Bar (r a) (hr a) (wi a))
        (by simp only [hit3Bar, hwi, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]; left; exact ⟨by omega, trivial⟩)
    · exact hd (by simp [hit3Bar] : (⟨(r a).val, by omega⟩, wi a) ∈ hit3Bar (r a) (hr a) (wi a))
        (by simp only [hit3Bar, hwi, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]; right; right; exact ⟨e.symm, trivial⟩)
    · exact hd (by simp [hit3Bar] : (⟨(r a).val - 1, by omega⟩, wi a) ∈ hit3Bar (r a) (hr a) (wi a))
        (by simp only [hit3Bar, hwi, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]; right; right; exact ⟨by omega, trivial⟩)
  -- Membership of `(k, i)` in `P_W` for `k ∈ {k0, k1, k2}` forces a bar `a` with `wi a = i` and `(r a).val ∈ {s0-3, s0-2, s0-1}`!
  have hmem_P_row : ∀ {k : Fin 17} {i : Fin q}, s0 - 2 ≤ k.val → k.val ≤ s0 → (k, i) ∈ P_W →
      ∃ a : Fin m, wi a = i ∧ (r a).val ≤ s0 - 1 ∧
        ((k.val = (r a).val - 1 ∨ k.val = (r a).val ∨ k.val = (r a).val + 1) ∧ s0 - 3 ≤ (r a).val) := by
    intro k i hk1 hk2 hmem
    obtain ⟨a, _, hbar⟩ := Finset.mem_biUnion.mp hmem
    simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hbar
    rcases hbar with ⟨hk, hi⟩ | ⟨hk, hi⟩ | ⟨hk, hi⟩
    · have hv := congrArg Fin.val hk; dsimp at hv
      have hbr := hbar_row a
      exact ⟨a, hi.symm, by omega, Or.inl hv, by omega⟩
    · have hv := congrArg Fin.val hk; dsimp at hv
      have hbr := hbar_row a
      exact ⟨a, hi.symm, by omega, Or.inr (Or.inl hv), by omega⟩
    · have hv := congrArg Fin.val hk; dsimp at hv
      have hbr := hbar_row a
      exact ⟨a, hi.symm, by omega, Or.inr (Or.inr hv), by omega⟩
  -- For any `i : Fin q`, at most ONE bar `a` has `wi a = i ∧ s0 - 3 ≤ (r a).val ∧ (r a).val ≤ s0 - 1`!
  have hbar_uniq_i : ∀ {a b : Fin m}, wi a = wi b →
      s0 - 3 ≤ (r a).val → (r a).val ≤ s0 - 1 → s0 - 3 ≤ (r b).val → (r b).val ≤ s0 - 1 → a = b := by
    intro a b hwi ha1 ha2 hb1 hb2
    by_contra hne
    rcases hsep_same hne hwi with h | h <;> omega
  -- Define the 4 disjoint prior sets `(F0, F1, F1h, F2)` cleanly!
  let F0 : Finset (Fin q) := Finset.univ.filter fun i =>
    ¬ ∃ a : Fin m, wi a = i ∧ s0 - 3 ≤ (r a).val ∧ (r a).val ≤ s0 - 1
  let F1 : Finset (Fin q) := Finset.univ.filter fun i =>
    ∃ a : Fin m, wi a = i ∧ (r a).val + 3 = s0 ∧ lf a ≠ td k0
  let F1h : Finset (Fin q) := Finset.univ.filter fun i =>
    ∃ a : Fin m, wi a = i ∧ (r a).val + 3 = s0 ∧ lf a = td k0
  let F2 : Finset (Fin q) := Finset.univ.filter fun i =>
    ∃ a : Fin m, wi a = i ∧ (r a).val + 2 = s0 ∧ lf a ≠ td k1
  have hd01 : Disjoint F0 F1 := Finset.disjoint_filter.mpr fun _ _ h0 ⟨a, hi, hr3, _⟩ => h0 ⟨a, hi, by omega, by omega⟩
  have hd0h : Disjoint F0 F1h := Finset.disjoint_filter.mpr fun _ _ h0 ⟨a, hi, hr3, _⟩ => h0 ⟨a, hi, by omega, by omega⟩
  have hd02 : Disjoint F0 F2 := Finset.disjoint_filter.mpr fun _ _ h0 ⟨a, hi, hr2, _⟩ => h0 ⟨a, hi, by omega, by omega⟩
  have hd1h : Disjoint F1 F1h := Finset.disjoint_filter.mpr fun _ _ ⟨a, hia, hra, hna⟩ ⟨b, hib, hrb, heb⟩ => by
    have hab : a = b := hbar_uniq_i (hia.trans hib.symm) (by omega) (by omega) (by omega) (by omega)
    subst hab; exact hna heb
  have hd12 : Disjoint F1 F2 := Finset.disjoint_filter.mpr fun _ _ ⟨a, hia, hra, _⟩ ⟨b, hib, hrb, _⟩ => by
    have hab : a = b := hbar_uniq_i (hia.trans hib.symm) (by omega) (by omega) (by omega) (by omega)
    subst hab; omega
  have hdh2 : Disjoint F1h F2 := Finset.disjoint_filter.mpr fun _ _ ⟨a, hia, hra, _⟩ ⟨b, hib, hrb, _⟩ => by
    have hab : a = b := hbar_uniq_i (hia.trans hib.symm) (by omega) (by omega) (by omega) (by omega)
    subst hab; omega
  -- Helper: cardinality of priors matched by bars at row `rT` with fixed leaf `ℓ` is `≤ (barBlocksAt r blk rT).card`!
  have hcard_row_leaf : ∀ (rT : Nat) (ℓ : Fin 8) (S : Finset (Fin q)),
      (∀ i ∈ S, ∃ a : Fin m, wi a = i ∧ (r a).val = rT ∧ lf a = ℓ) →
      S.card ≤ (barBlocksAt r blk rT).card := by
    intro rT ℓ S hS
    have hmap : ∀ i : S, ∃ a : Fin m, wi a = i.1 ∧ (r a).val = rT ∧ lf a = ℓ := fun i => hS i.1 i.2
    let f : Fin q → Fin 64 := fun i => if h : i ∈ S then blk (hmap ⟨i, h⟩).choose else 0
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro i hi
      have hi' : i ∈ S := hi
      dsimp only [f]; rw [dif_pos hi']
      exact Finset.mem_image.mpr ⟨(hmap ⟨i, hi'⟩).choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmap ⟨i, hi'⟩).choose_spec.2.1⟩, rfl⟩
    · intro i1 hi1 i2 hi2 heq
      have hi1' : i1 ∈ S := hi1
      have hi2' : i2 ∈ S := hi2
      dsimp only [f] at heq; rw [dif_pos hi1', dif_pos hi2'] at heq
      set a1 := (hmap ⟨i1, hi1⟩).choose
      set a2 := (hmap ⟨i2, hi2⟩).choose
      have ha1 := (hmap ⟨i1, hi1⟩).choose_spec
      have ha2 := (hmap ⟨i2, hi2⟩).choose_spec
      have heq_a : a1 = a2 := hleaf_inj a1 a2 (Fin.ext (ha1.2.1.trans ha2.2.1.symm)) heq (ha1.2.2.trans ha2.2.2.symm)
      exact ha1.1.symm.trans ((congrArg wi heq_a).trans ha2.1)
  -- Check `hF0`, `hF1`, `hF1h`, `hF2` hypotheses!
  have hF0 : ∀ i ∈ F0, (k0, i) ∉ P_W ∧ (k1, i) ∉ P_W ∧ (k2, i) ∉ P_W := by
    intro i hi; have h0 := (Finset.mem_filter.mp hi).2
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · obtain ⟨a, ha1, ha2, _, ha3⟩ := hmem_P_row (k := k0) (by dsimp [k0]; omega) (by dsimp [k0]; omega) h
      exact h0 ⟨a, ha1, ha3, ha2⟩
    · obtain ⟨a, ha1, ha2, _, ha3⟩ := hmem_P_row (k := k1) (by dsimp [k1]; omega) (by dsimp [k1]; omega) h
      exact h0 ⟨a, ha1, ha3, ha2⟩
    · obtain ⟨a, ha1, ha2, _, ha3⟩ := hmem_P_row (k := k2) (by dsimp [k2]; omega) (by dsimp [k2]; omega) h
      exact h0 ⟨a, ha1, ha3, ha2⟩
  have hF1 : ∀ i ∈ F1, ∃ h0 : (k0, i) ∈ P_W, gW0 ⟨_, h0⟩ ≠ td k0 ∧ (k1, i) ∉ P_W ∧ (k2, i) ∉ P_W := by
    intro i hi; obtain ⟨a, hia, hra, hlf⟩ := (Finset.mem_filter.mp hi).2
    have hk0_eq : (⟨(r a).val + 1, by have := (r a).isLt; unfold R_MID at *; omega⟩ : Fin 17) = k0 := Fin.ext (by dsimp [k0]; omega)
    have hmem0 : (k0, i) ∈ P_W := by
      rw [← hk0_eq, ← hia]; exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩
    refine ⟨hmem0, ?_, fun hm => ?_, fun hm => ?_⟩
    · have hg := (hgW0 a).2.2
      have hsub : (⟨(k0, i), hmem0⟩ : P_W) = ⟨(⟨(r a).val + 1, by have := (r a).isLt; unfold R_MID at *; omega⟩, wi a),
          Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩⟩ := Subtype.ext (Prod.ext hk0_eq.symm hia.symm)
      rw [hsub, hg]; exact hlf
    · obtain ⟨b, hib, hrb2, hkb, hrb1⟩ := hmem_P_row (k := k1) (by dsimp [k1]; omega) (by dsimp [k1]; omega) hm
      have hab := hbar_uniq_i (hia.trans hib.symm) (by omega) (by omega) hrb1 hrb2
      subst hab; dsimp [k1] at hkb; omega
    · obtain ⟨b, hib, hrb2, hkb, hrb1⟩ := hmem_P_row (k := k2) (by dsimp [k2]; omega) (by dsimp [k2]; omega) hm
      have hab := hbar_uniq_i (hia.trans hib.symm) (by omega) (by omega) hrb1 hrb2
      subst hab; dsimp [k2] at hkb; omega
  have hF1h : ∀ i ∈ F1h, ∃ h0 : (k0, i) ∈ P_W, gW0 ⟨_, h0⟩ = td k0 ∧ (k1, i) ∉ P_W ∧ (k2, i) ∉ P_W := by
    intro i hi; obtain ⟨a, hia, hra, hlf⟩ := (Finset.mem_filter.mp hi).2
    have hk0_eq : (⟨(r a).val + 1, by have := (r a).isLt; unfold R_MID at *; omega⟩ : Fin 17) = k0 := Fin.ext (by dsimp [k0]; omega)
    have hmem0 : (k0, i) ∈ P_W := by
      rw [← hk0_eq, ← hia]; exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩
    refine ⟨hmem0, ?_, fun hm => ?_, fun hm => ?_⟩
    · have hg := (hgW0 a).2.2
      have hsub : (⟨(k0, i), hmem0⟩ : P_W) = ⟨(⟨(r a).val + 1, by have := (r a).isLt; unfold R_MID at *; omega⟩, wi a),
          Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩⟩ := Subtype.ext (Prod.ext hk0_eq.symm hia.symm)
      rw [hsub, hg]; exact hlf
    · obtain ⟨b, hib, hrb2, hkb, hrb1⟩ := hmem_P_row (k := k1) (by dsimp [k1]; omega) (by dsimp [k1]; omega) hm
      have hab := hbar_uniq_i (hia.trans hib.symm) (by omega) (by omega) hrb1 hrb2
      subst hab; dsimp [k1] at hkb; omega
    · obtain ⟨b, hib, hrb2, hkb, hrb1⟩ := hmem_P_row (k := k2) (by dsimp [k2]; omega) (by dsimp [k2]; omega) hm
      have hab := hbar_uniq_i (hia.trans hib.symm) (by omega) (by omega) hrb1 hrb2
      subst hab; dsimp [k2] at hkb; omega
  have hF2 : ∀ i ∈ F2, ∃ h1 : (k1, i) ∈ P_W, gW0 ⟨_, h1⟩ ≠ td k1 ∧ (k2, i) ∉ P_W := by
    intro i hi; obtain ⟨a, hia, hra, hlf⟩ := (Finset.mem_filter.mp hi).2
    have hk1_eq : (⟨(r a).val + 1, by have := (r a).isLt; unfold R_MID at *; omega⟩ : Fin 17) = k1 := Fin.ext (by dsimp [k1]; omega)
    have hmem1 : (k1, i) ∈ P_W := by
      rw [← hk1_eq, ← hia]; exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩
    refine ⟨hmem1, ?_, fun hm => ?_⟩
    · have hg := (hgW0 a).2.2
      have hsub : (⟨(k1, i), hmem1⟩ : P_W) = ⟨(⟨(r a).val + 1, by have := (r a).isLt; unfold R_MID at *; omega⟩, wi a),
          Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩⟩ := Subtype.ext (Prod.ext hk1_eq.symm hia.symm)
      rw [hsub, hg]; exact hlf
    · obtain ⟨b, hib, hrb2, hkb, hrb1⟩ := hmem_P_row (k := k2) (by dsimp [k2]; omega) (by dsimp [k2]; omega) hm
      have hab := hbar_uniq_i (hia.trans hib.symm) (by omega) (by omega) hrb1 hrb2
      subst hab; dsimp [k2] at hkb; omega
  -- Bound `F1h.card ≤ B2`!
  have hF1h_le : F1h.card ≤ (barBlocksAt r blk (s0 - 3)).card :=
    hcard_row_leaf (s0 - 3) (td k0) F1h fun i hi => by
      obtain ⟨a, hia, hra, hlf⟩ := (Finset.mem_filter.mp hi).2
      exact ⟨a, hia, by omega, hlf⟩
  -- Every `i ∈ Rem := univ \ (F0 ∪ F1 ∪ F1h ∪ F2)` has EITHER `(r a).val = s0 - 2 ∧ lf a = td k1`, OR `(r a).val = s0 - 1`!
  have hrem_cls : ∀ i ∈ Finset.univ \ (F0 ∪ F1 ∪ F1h ∪ F2),
      (∃ a : Fin m, wi a = i ∧ (r a).val = s0 - 2 ∧ lf a = td k1) ∨
      (∃ a : Fin m, wi a = i ∧ (r a).val = s0 - 1) := by
    intro i hi
    have hnot := (Finset.mem_sdiff.mp hi).2
    have hnot0 : i ∉ F0 := fun h => hnot (by simp [h])
    have hnot1 : i ∉ F1 := fun h => hnot (by simp [h])
    have hnoth : i ∉ F1h := fun h => hnot (by simp [h])
    have hnot2 : i ∉ F2 := fun h => hnot (by simp [h])
    simp only [F0, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot0
    obtain ⟨a, hia, ha1, ha2⟩ := hnot0
    have hrc : (r a).val = s0 - 1 ∨ (r a).val = s0 - 2 ∨ (r a).val + 3 = s0 := by have := hr a; omega
    rcases hrc with e | e | e
    · exact Or.inr ⟨a, hia, e⟩
    · left; refine ⟨a, hia, e, ?_⟩
      by_contra hne
      exact hnot2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hia, by have := hr a; omega, hne⟩)
    · exfalso
      by_cases hlf : lf a = td k0
      · exact hnoth (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hia, e, hlf⟩)
      · exact hnot1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hia, e, hlf⟩)
  -- Helper: if `i` has bar `a` at row `s0 - 1`, then `g (k2, i) = lf a`!
  have hg_row1 : ∀ (gU : SE_free → Fin 8) (a : Fin m), (r a).val = s0 - 1 →
      (if h : (k2, wi a) ∈ P_W then gW0 ⟨_, h⟩ else if h2 : (k2, wi a) ∈ SE_free then gU ⟨_, h2⟩ else 0) = lf a := by
    intro gU a hra
    have hk2_eq : (⟨(r a).val + 1, by have := (r a).isLt; unfold R_MID at *; omega⟩ : Fin 17) = k2 := Fin.ext (by dsimp [k2]; omega)
    have hm : (k2, wi a) ∈ P_W := by rw [← hk2_eq]; exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩
    rw [dif_pos hm]
    have hsub : (⟨(k2, wi a), hm⟩ : P_W) = ⟨(⟨(r a).val + 1, by have := (r a).isLt; unfold R_MID at *; omega⟩, wi a),
        Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩⟩ := Subtype.ext (Prod.ext hk2_eq.symm rfl)
    rw [hsub]; exact (hgW0 a).2.2
  -- Helper: if `i` has bar `a` at row `s0 - 2`, then `g (k1, i) = lf a`!
  have hg_row2 : ∀ (gU : SE_free → Fin 8) (a : Fin m), (r a).val = s0 - 2 →
      (if h : (k1, wi a) ∈ P_W then gW0 ⟨_, h⟩ else if h2 : (k1, wi a) ∈ SE_free then gU ⟨_, h2⟩ else 0) = lf a := by
    intro gU a hra
    have hk1_eq : (⟨(r a).val + 1, by have := (r a).isLt; unfold R_MID at *; omega⟩ : Fin 17) = k1 := Fin.ext (by dsimp [k1]; omega)
    have hm : (k1, wi a) ∈ P_W := by rw [← hk1_eq]; exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩
    rw [dif_pos hm]
    have hsub : (⟨(k1, wi a), hm⟩ : P_W) = ⟨(⟨(r a).val + 1, by have := (r a).isLt; unfold R_MID at *; omega⟩, wi a),
        Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩⟩ := Subtype.ext (Prod.ext hk1_eq.symm rfl)
    rw [hsub]; exact (hgW0 a).2.2
  -- Apply `avg_grid_entry_le_exactSeg1D` with `mB0 = B0 + B1`!
  refine avg_grid_entry_le_exactSeg1D s0 kMid hasLeaf hs2 hs16 P_W gW0 td F0 F1 F1h F2
    hd01 hd0h hd02 hd1h hd12 hdh2 hF0 hF1 hF1h hF2
    ((barBlocksAt r blk (s0 - 1)).card + (barBlocksAt r blk (s0 - 2)).card) mB n1B n2B (by omega) ?_ ?_ ?_
  · -- `hrem_M`: every `i ∈ Rem` with `g(k2, i) = td k2` is either at `s0 - 2` with `lf = td k1` (`≤ B1`) or at `s0 - 1` with `lf = td k2` (`≤ B0`)!
    intro gU
    set S := (Finset.univ \ (F0 ∪ F1 ∪ F1h ∪ F2)).filter fun i : Fin q =>
      (if h : (k0, i) ∈ P_W then gW0 ⟨_, h⟩ else if h2 : (k0, i) ∈ SE_free then gU ⟨_, h2⟩ else 0) = td k0 ∧
      (if h : (k1, i) ∈ P_W then gW0 ⟨_, h⟩ else if h2 : (k1, i) ∈ SE_free then gU ⟨_, h2⟩ else 0) = td k1 ∧
      (if h : (k2, i) ∈ P_W then gW0 ⟨_, h⟩ else if h2 : (k2, i) ∈ SE_free then gU ⟨_, h2⟩ else 0) = td k2
    set S0 := S.filter fun i => ∃ a : Fin m, wi a = i ∧ (r a).val = s0 - 1 ∧ lf a = td k2
    set S1 := S.filter fun i => ∃ a : Fin m, wi a = i ∧ (r a).val = s0 - 2 ∧ lf a = td k1
    have hsub : S ⊆ S0 ∪ S1 := by
      intro i hi; have hfi := Finset.mem_filter.mp hi
      rcases hrem_cls i hfi.1 with ⟨a, hia, hra, hlf⟩ | ⟨a, hia, hra⟩
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, a, hia, hra, hlf⟩)
      · have hlf : lf a = td k2 := by
          have h := hg_row1 gU a hra; rw [hia] at h; rw [← h]; exact hfi.2.2.2
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, a, hia, hra, hlf⟩)
    have h0 := hcard_row_leaf (s0 - 1) (td k2) S0 fun i hi => (Finset.mem_filter.mp hi).2
    have h1 := hcard_row_leaf (s0 - 2) (td k1) S1 fun i hi => (Finset.mem_filter.mp hi).2
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le S0 S1).trans (by omega))
  · -- `hrem_N1`: exact same bound `≤ B0 + B1 ≤ n1B`!
    intro gU
    set S := (Finset.univ \ (F0 ∪ F1 ∪ F1h ∪ F2)).filter fun i : Fin q =>
      (if h : (k0, i) ∈ P_W then gW0 ⟨_, h⟩ else if h2 : (k0, i) ∈ SE_free then gU ⟨_, h2⟩ else 0) ≠ td k0 ∧
      (if h : (k1, i) ∈ P_W then gW0 ⟨_, h⟩ else if h2 : (k1, i) ∈ SE_free then gU ⟨_, h2⟩ else 0) = td k1 ∧
      (if h : (k2, i) ∈ P_W then gW0 ⟨_, h⟩ else if h2 : (k2, i) ∈ SE_free then gU ⟨_, h2⟩ else 0) = td k2
    set S0 := S.filter fun i => ∃ a : Fin m, wi a = i ∧ (r a).val = s0 - 1 ∧ lf a = td k2
    set S1 := S.filter fun i => ∃ a : Fin m, wi a = i ∧ (r a).val = s0 - 2 ∧ lf a = td k1
    have hsub : S ⊆ S0 ∪ S1 := by
      intro i hi; have hfi := Finset.mem_filter.mp hi
      rcases hrem_cls i hfi.1 with ⟨a, hia, hra, hlf⟩ | ⟨a, hia, hra⟩
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, a, hia, hra, hlf⟩)
      · have hlf : lf a = td k2 := by
          have h := hg_row1 gU a hra; rw [hia] at h; rw [← h]; exact hfi.2.2.2
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, a, hia, hra, hlf⟩)
    have h0 := hcard_row_leaf (s0 - 1) (td k2) S0 fun i hi => (Finset.mem_filter.mp hi).2
    have h1 := hcard_row_leaf (s0 - 2) (td k1) S1 fun i hi => (Finset.mem_filter.mp hi).2
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le S0 S1).trans (by omega))
  · -- `hrem_N2`: row `s0 - 2` has `lf = td k1` (`g(k1,i) = td k1`), so ONLY row `s0 - 1` (`≤ B0 ≤ n2B`) can be in `N2`!
    intro gU
    set S := (Finset.univ \ (F0 ∪ F1 ∪ F1h ∪ F2)).filter fun i : Fin q =>
      (if h : (k1, i) ∈ P_W then gW0 ⟨_, h⟩ else if h2 : (k1, i) ∈ SE_free then gU ⟨_, h2⟩ else 0) ≠ td k1 ∧
      (if h : (k2, i) ∈ P_W then gW0 ⟨_, h⟩ else if h2 : (k2, i) ∈ SE_free then gU ⟨_, h2⟩ else 0) = td k2
    refine (hcard_row_leaf (s0 - 1) (td k2) S fun i hi => ?_).trans hn2B
    have hfi := Finset.mem_filter.mp hi
    rcases hrem_cls i hfi.1 with ⟨a, hia, hra, hlf⟩ | ⟨a, hia, hra⟩
    · exfalso; have h := hg_row2 gU a hra; rw [hia] at h; rw [h, hlf] at hfi; exact hfi.2.1 rfl
    · have hlf : lf a = td k2 := by
        have h := hg_row1 gU a hra; rw [hia] at h; rw [← h]; exact hfi.2.2
      exact ⟨a, hia, hra, hlf⟩

/-- **Isolated 1-Block Specialization**: when `B1 = 0, B2 = 0` and every bar at row `s0 - 1` has the
    SAME block `blk0`, the entry bound sharpens to `(1,0,0)` / `(0,1,0)` / `(0,0,1)` according to `(td[s0-2], td[s0-1])`! -/
theorem avg_bars_entry_iso_pointwise {q m : Nat}
    (r : Fin m → Fin R_MID) (hr : ∀ a, 1 ≤ (r a).val)
    (wi : Fin m → Fin q) (blk : Fin m → Fin 64) (lf : Fin m → Fin 8)
    (hdisj : ∀ a b : Fin m, a ≠ b → Disjoint (hit3Bar (r a) (hr a) (wi a)) (hit3Bar (r b) (hr b) (wi b)))
    (hleaf_inj : ∀ a b : Fin m, r a = r b → blk a = blk b → lf a = lf b → a = b)
    (s0 kMid : Nat) (hasLeaf : Bool) (hs2 : 2 ≤ s0) (hs16 : s0 ≤ 16)
    (blk0 : Fin 64)
    (hiso : ∀ a : Fin m, ((r a).val = s0 - 1 ∧ blk a = blk0) ∨ (r a).val + 4 ≤ s0 ∨ s0 + 2 ≤ (r a).val)
    (gW0 : ↥(Finset.univ.biUnion fun a : Fin m => hit3Bar (r a) (hr a) (wi a)) → Fin 8)
    (hgW0 : ∀ a : Fin m,
      gW0 ⟨(⟨(r a).val - 1, by have := (r a).isLt; unfold R_MID at *; omega⟩, wi a),
        Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩⟩ = ⟨(blk a).val / 8, by omega⟩ ∧
      gW0 ⟨(⟨(r a).val, by have := (r a).isLt; unfold R_MID at *; omega⟩, wi a),
        Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩⟩ = ⟨(blk a).val % 8, Nat.mod_lt _ (by decide)⟩ ∧
      gW0 ⟨(⟨(r a).val + 1, by have := (r a).isLt; unfold R_MID at *; omega⟩, wi a),
        Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩⟩ = lf a)
    (td : Fin 17 → Fin 8) :
    let P_W : Finset (Fin 17 × Fin q) := Finset.univ.biUnion fun a => hit3Bar (r a) (hr a) (wi a)
    let SE := Finset.univ.filter fun ki : Fin 17 × Fin q => s0 - 2 ≤ ki.1.val ∧ ki.1.val ≤ s0
    let SE_free := SE \ P_W
    (avgPi SE_free (Fin 8) fun gU =>
      let g : Fin 17 × Fin q → Fin 8 := fun ki =>
        if h : ki ∈ P_W then gW0 ⟨ki, h⟩ else if h2 : ki ∈ SE_free then gU ⟨ki, h2⟩ else 0
      exact3DStateB hasLeaf kMid
        (Finset.univ.filter fun i : Fin q => g (⟨s0, Nat.lt_succ_of_le hs16⟩, i) ≠ td ⟨s0, Nat.lt_succ_of_le hs16⟩).card
        (Finset.univ.filter fun i : Fin q => g (⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩, i) ≠ td ⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩ ∧ g (⟨s0, Nat.lt_succ_of_le hs16⟩, i) = td ⟨s0, Nat.lt_succ_of_le hs16⟩).card
        (Finset.univ.filter fun i : Fin q => g (⟨s0 - 2, Nat.lt_of_le_of_lt (Nat.sub_le s0 2) (Nat.lt_succ_of_le hs16)⟩, i) ≠ td ⟨s0 - 2, Nat.lt_of_le_of_lt (Nat.sub_le s0 2) (Nat.lt_succ_of_le hs16)⟩ ∧ g (⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩, i) = td ⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩ ∧ g (⟨s0, Nat.lt_succ_of_le hs16⟩, i) = td ⟨s0, Nat.lt_succ_of_le hs16⟩).card
        (Finset.univ.filter fun i : Fin q => g (⟨s0 - 2, Nat.lt_of_le_of_lt (Nat.sub_le s0 2) (Nat.lt_succ_of_le hs16)⟩, i) = td ⟨s0 - 2, Nat.lt_of_le_of_lt (Nat.sub_le s0 2) (Nat.lt_succ_of_le hs16)⟩ ∧ g (⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩, i) = td ⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩ ∧ g (⟨s0, Nat.lt_succ_of_le hs16⟩, i) = td ⟨s0, Nat.lt_succ_of_le hs16⟩).card) ≤
    if td ⟨s0 - 2, Nat.lt_of_le_of_lt (Nat.sub_le s0 2) (Nat.lt_succ_of_le hs16)⟩ = ⟨blk0.val / 8, by omega⟩ ∧ td ⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩ = ⟨blk0.val % 8, Nat.mod_lt _ (by decide)⟩
    then exactSeg1D q kMid hasLeaf 1 0 0
    else if td ⟨s0 - 2, Nat.lt_of_le_of_lt (Nat.sub_le s0 2) (Nat.lt_succ_of_le hs16)⟩ ≠ ⟨blk0.val / 8, by omega⟩ ∧ td ⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩ = ⟨blk0.val % 8, Nat.mod_lt _ (by decide)⟩
    then exactSeg1D q kMid hasLeaf 0 1 0
    else exactSeg1D q kMid hasLeaf 0 0 1 := by
  classical
  intro P_W SE SE_free
  set k0 : Fin 17 := ⟨s0 - 2, Nat.lt_of_le_of_lt (Nat.sub_le s0 2) (Nat.lt_succ_of_le hs16)⟩
  set k1 : Fin 17 := ⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩
  set k2 : Fin 17 := ⟨s0, Nat.lt_succ_of_le hs16⟩
  -- Every bar touching `SE` MUST be at row `s0 - 1` with `blk a = blk0`!
  let F0 : Finset (Fin q) := Finset.univ.filter fun i => ¬ ∃ a : Fin m, wi a = i ∧ (r a).val = s0 - 1
  have hF0 : ∀ i ∈ F0, (k0, i) ∉ P_W ∧ (k1, i) ∉ P_W ∧ (k2, i) ∉ P_W := by
    intro i hi; have h0 := (Finset.mem_filter.mp hi).2
    have hno : ∀ k : Fin 17, s0 - 2 ≤ k.val → k.val ≤ s0 → (k, i) ∉ P_W := by
      intro k hk1 hk2 hm
      obtain ⟨a, _, hb⟩ := Finset.mem_biUnion.mp hm
      simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hb
      rcases hiso a with ⟨hra, _⟩ | hra | hra
      · rcases hb with ⟨_, hi'⟩ | ⟨_, hi'⟩ | ⟨_, hi'⟩ <;> exact h0 ⟨a, hi'.symm, hra⟩
      · rcases hb with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ <;> (have hv := congrArg Fin.val hk; dsimp at hv; omega)
      · rcases hb with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ <;> (have hv := congrArg Fin.val hk; dsimp at hv; omega)
    exact ⟨hno k0 (by dsimp [k0]; omega) (by dsimp [k0]; omega),
           hno k1 (by dsimp [k1]; omega) (by dsimp [k1]; omega),
           hno k2 (by dsimp [k2]; omega) (by dsimp [k2]; omega)⟩
  -- For every `i ∈ Rem := univ \ F0`, there is a bar `a` at `s0 - 1` with `blk a = blk0`, fixing `g(k0,i) = blk0/8, g(k1,i) = blk0%8, g(k2,i) = lf a`!
  have hrem_vals : ∀ (gU : SE_free → Fin 8) (i : Fin q), i ∈ Finset.univ \ F0 →
      ∃ a : Fin m, wi a = i ∧ (r a).val = s0 - 1 ∧ blk a = blk0 ∧
        (if h : (k0, i) ∈ P_W then gW0 ⟨_, h⟩ else if h2 : (k0, i) ∈ SE_free then gU ⟨_, h2⟩ else 0) = ⟨blk0.val / 8, by omega⟩ ∧
        (if h : (k1, i) ∈ P_W then gW0 ⟨_, h⟩ else if h2 : (k1, i) ∈ SE_free then gU ⟨_, h2⟩ else 0) = ⟨blk0.val % 8, Nat.mod_lt _ (by decide)⟩ ∧
        (if h : (k2, i) ∈ P_W then gW0 ⟨_, h⟩ else if h2 : (k2, i) ∈ SE_free then gU ⟨_, h2⟩ else 0) = lf a := by
    intro gU i hi
    have hnot0 := (Finset.mem_sdiff.mp hi).2
    simp only [F0, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot0
    obtain ⟨a, hia, hra⟩ := hnot0
    have hblk : blk a = blk0 := by rcases hiso a with ⟨_, hb⟩ | h | h; exact hb; omega; omega
    have e0 : (⟨(r a).val - 1, by have := (r a).isLt; unfold R_MID at *; omega⟩ : Fin 17) = k0 := Fin.ext (by dsimp [k0]; omega)
    have e1 : (⟨(r a).val, by have := (r a).isLt; unfold R_MID at *; omega⟩ : Fin 17) = k1 := Fin.ext (by dsimp [k1]; omega)
    have e2 : (⟨(r a).val + 1, by have := (r a).isLt; unfold R_MID at *; omega⟩ : Fin 17) = k2 := Fin.ext (by dsimp [k2]; omega)
    have m0 : (k0, i) ∈ P_W := by rw [← e0, ← hia]; exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩
    have m1 : (k1, i) ∈ P_W := by rw [← e1, ← hia]; exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩
    have m2 : (k2, i) ∈ P_W := by rw [← e2, ← hia]; exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩
    refine ⟨a, hia, hra, hblk, ?_, ?_, ?_⟩
    · rw [dif_pos m0]
      have hs : (⟨(k0, i), m0⟩ : P_W) = ⟨(⟨(r a).val - 1, _⟩, wi a), Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩⟩ :=
        Subtype.ext (Prod.ext e0.symm hia.symm)
      rw [hs, (hgW0 a).1]; exact Fin.ext (by dsimp; rw [hblk])
    · rw [dif_pos m1]
      have hs : (⟨(k1, i), m1⟩ : P_W) = ⟨(⟨(r a).val, _⟩, wi a), Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩⟩ :=
        Subtype.ext (Prod.ext e1.symm hia.symm)
      rw [hs, (hgW0 a).2.1]; exact Fin.ext (by dsimp; rw [hblk])
    · rw [dif_pos m2]
      have hs : (⟨(k2, i), m2⟩ : P_W) = ⟨(⟨(r a).val + 1, _⟩, wi a), Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩⟩ :=
        Subtype.ext (Prod.ext e2.symm hia.symm)
      rw [hs, (hgW0 a).2.2]
  -- At most ONE `i ∈ univ \ F0` can have `g(k2, i) = td k2` (by `hleaf_inj`!)!
  have hcard1 : ∀ (gU : SE_free → Fin 8) (S : Finset (Fin q)),
      (∀ i ∈ S, i ∈ Finset.univ \ F0 ∧ (if h : (k2, i) ∈ P_W then gW0 ⟨_, h⟩ else if h2 : (k2, i) ∈ SE_free then gU ⟨_, h2⟩ else 0) = td k2) →
      S.card ≤ 1 := by
    intro gU S hS
    refine Finset.card_le_one.mpr fun i1 hi1 i2 hi2 => ?_
    obtain ⟨a1, hi1a, hr1, hb1, _, _, hg1⟩ := hrem_vals gU i1 (hS i1 hi1).1
    obtain ⟨a2, hi2a, hr2, hb2, _, _, hg2⟩ := hrem_vals gU i2 (hS i2 hi2).1
    have hlf1 : lf a1 = td k2 := hg1.symm.trans (hS i1 hi1).2
    have hlf2 : lf a2 = td k2 := hg2.symm.trans (hS i2 hi2).2
    have heq : a1 = a2 := hleaf_inj a1 a2 (Fin.ext (hr1.trans hr2.symm)) (hb1.trans hb2.symm) (hlf1.trans hlf2.symm)
    rw [← hi1a, ← hi2a, heq]
  have hF0_u : F0 ∪ ∅ ∪ ∅ ∪ ∅ = F0 := by simp
  by_cases hc1 : td k0 = ⟨blk0.val / 8, by omega⟩ ∧ td k1 = ⟨blk0.val % 8, Nat.mod_lt _ (by decide)⟩
  · rw [if_pos hc1]
    refine avg_grid_entry_le_exactSeg1D s0 kMid hasLeaf hs2 hs16 P_W gW0 td F0 ∅ ∅ ∅
      (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
      (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
      hF0 (by simp) (by simp) (by simp) 1 1 0 0 (by simp) ?_ ?_ ?_
    · intro gU; rw [hF0_u]; exact hcard1 gU _ fun i hi => ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.2.2⟩
    · intro gU; rw [hF0_u, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi h; obtain ⟨_, _, _, _, hg0, _, _⟩ := hrem_vals gU i hi; exact h.1 (hg0.trans hc1.1.symm)
    · intro gU; rw [hF0_u, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi h; obtain ⟨_, _, _, _, _, hg1, _⟩ := hrem_vals gU i hi; exact h.1 (hg1.trans hc1.2.symm)
  · rw [if_neg hc1]
    by_cases hc2 : td k0 ≠ ⟨blk0.val / 8, by omega⟩ ∧ td k1 = ⟨blk0.val % 8, Nat.mod_lt _ (by decide)⟩
    · rw [if_pos hc2]
      refine avg_grid_entry_le_exactSeg1D s0 kMid hasLeaf hs2 hs16 P_W gW0 td F0 ∅ ∅ ∅
        (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
        (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
        hF0 (by simp) (by simp) (by simp) 0 0 1 0 (by simp) ?_ ?_ ?_
      · intro gU; rw [hF0_u, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi h; obtain ⟨_, _, _, _, hg0, _, _⟩ := hrem_vals gU i hi; exact hc2.1 (h.1.symm.trans hg0)
      · intro gU; rw [hF0_u]; exact hcard1 gU _ fun i hi => ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.2.2⟩
      · intro gU; rw [hF0_u, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi h; obtain ⟨_, _, _, _, _, hg1, _⟩ := hrem_vals gU i hi; exact h.1 (hg1.trans hc2.2.symm)
    · rw [if_neg hc2]
      have hne1 : td k1 ≠ ⟨blk0.val % 8, Nat.mod_lt _ (by decide)⟩ := by
        intro heq; by_cases h0 : td k0 = ⟨blk0.val / 8, by omega⟩
        · exact hc1 ⟨h0, heq⟩
        · exact hc2 ⟨h0, heq⟩
      refine avg_grid_entry_le_exactSeg1D s0 kMid hasLeaf hs2 hs16 P_W gW0 td F0 ∅ ∅ ∅
        (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
        (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
        hF0 (by simp) (by simp) (by simp) 0 0 0 1 (by simp) ?_ ?_ ?_
      · intro gU; rw [hF0_u, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi h; obtain ⟨_, _, _, _, _, hg1, _⟩ := hrem_vals gU i hi; exact hne1 (h.2.1.symm.trans hg1)
      · intro gU; rw [hF0_u, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi h; obtain ⟨_, _, _, _, _, hg1, _⟩ := hrem_vals gU i hi; exact hne1 (h.2.1.symm.trans hg1)
      · intro gU; rw [hF0_u]; exact hcard1 gU _ fun i hi => ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.2⟩

/-- Averaging the 3-case isolated bound over `(t0, t1) : Fin 8 × Fin 8` equals `exactSegIso q kMid hasLeaf`! -/
theorem avg_iso_three_cases_le_exactSegIso (q kMid : Nat) (hasLeaf : Bool) (blk0 : Fin 64) :
    ((64 : ℚ)⁻¹ * ∑ a : Fin 8, ∑ b : Fin 8,
      if a = ⟨blk0.val / 8, by omega⟩ ∧ b = ⟨blk0.val % 8, Nat.mod_lt _ (by decide)⟩
      then exactSeg1D q kMid hasLeaf 1 0 0
      else if a ≠ ⟨blk0.val / 8, by omega⟩ ∧ b = ⟨blk0.val % 8, Nat.mod_lt _ (by decide)⟩
      then exactSeg1D q kMid hasLeaf 0 1 0
      else exactSeg1D q kMid hasLeaf 0 0 1) ≤
    exactSegIso q kMid hasLeaf := by
  by_cases htriv : kMid = 0 ∧ !hasLeaf
  · have h1 : exactSeg1D q kMid hasLeaf 1 0 0 = 1 := by unfold exactSeg1D; rw [if_pos htriv]
    have h2 : exactSeg1D q kMid hasLeaf 0 1 0 = 1 := by unfold exactSeg1D; rw [if_pos htriv]
    have h3 : exactSeg1D q kMid hasLeaf 0 0 1 = 1 := by unfold exactSeg1D; rw [if_pos htriv]
    have hi : exactSegIso q kMid hasLeaf = 1 := by unfold exactSegIso; rw [if_pos htriv]
    simp only [h1, h2, h3, hi, ite_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · unfold exactSegIso; rw [if_neg htriv]
    set s100 := exactSeg1D q kMid hasLeaf 1 0 0
    set s010 := exactSeg1D q kMid hasLeaf 0 1 0
    set s001 := exactSeg1D q kMid hasLeaf 0 0 1
    set b0 : Fin 8 := ⟨blk0.val / 8, by omega⟩
    set b1 : Fin 8 := ⟨blk0.val % 8, Nat.mod_lt _ (by decide)⟩
    have hc8 : ∀ (x : Fin 8) (u v : ℚ), (∑ y : Fin 8, if y = x then u else v) = u + 7 * v := fun x u v => by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), if_pos rfl]
      rw [Finset.sum_congr rfl (fun y hy => if_neg (Finset.ne_of_mem_erase hy)),
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
      norm_num
    have hinner : ∀ a : Fin 8,
        (∑ b : Fin 8, if a = b0 ∧ b = b1 then s100 else if a ≠ b0 ∧ b = b1 then s010 else s001) =
        (if a = b0 then s100 else s010) + 7 * s001 := fun a => by
      have heq : ∀ b : Fin 8,
          (if a = b0 ∧ b = b1 then s100 else if a ≠ b0 ∧ b = b1 then s010 else s001) =
          if b = b1 then (if a = b0 then s100 else s010) else s001 := fun b => by
        by_cases ha : a = b0 <;> by_cases hb : b = b1 <;> simp [ha, hb]
      simp_rw [heq]; exact hc8 b1 _ _
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hc8 b0]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    linarith

/-! ### 2. Unified Multi-Segment Factorization Theorem (`avg_body_bars_segs_le`) -/

/-- Specification of one surviving segment (`hasLeaf = false` mid segment, or `hasLeaf = true` bottom segment). -/
structure GridSeg where
  s0 : Nat
  kMid : Nat
  hasLeaf : Bool
  hs2 : 2 ≤ s0
  hsk : s0 + kMid ≤ 16
  mB : Nat
  n1B : Nat
  n2B : Nat
  isoBlk : Option (Fin 64)

/-- Exact rational upper bound for one `GridSeg`. -/
def GridSeg.bound (q : Nat) (seg : GridSeg) : ℚ :=
  match seg.isoBlk with
  | some _ => exactSegIso q seg.kMid seg.hasLeaf
  | none   => exactSeg1D q seg.kMid seg.hasLeaf seg.mB seg.n1B seg.n2B

theorem GridSeg.bound_nonneg (q : Nat) (seg : GridSeg) : 0 ≤ seg.bound q := by
  unfold GridSeg.bound; cases seg.isoBlk
  · exact exactSeg1D_nonneg q seg.kMid seg.hasLeaf seg.mB seg.n1B seg.n2B
  · exact exactSegIso_nonneg q seg.kMid seg.hasLeaf

/-- Digit indices in `Fin 17` used by `seg` (`{s0 - 2 .. s0 + kMid}`). -/
def GridSeg.digits (seg : GridSeg) : Finset (Fin 17) :=
  Finset.univ.filter fun k => seg.s0 - 2 ≤ k.val ∧ k.val ≤ seg.s0 + seg.kMid

/-- Mid-row rank indices in `Fin 16` used by `seg` (`{s0 .. s0 + kMid - 1}`). -/
def GridSeg.ranks (seg : GridSeg) : Finset (Fin 16) :=
  Finset.univ.filter fun s => seg.s0 ≤ s.val ∧ s.val < seg.s0 + seg.kMid

/-- Full 2D grid cells in `Fin 17 × Fin q` used by `seg` (`seg.digits ×ˢ Finset.univ`). -/
def GridSeg.cells (q : Nat) (seg : GridSeg) : Finset (Fin 17 × Fin q) :=
  Finset.univ.filter fun ki => seg.s0 - 2 ≤ ki.1.val ∧ ki.1.val ≤ seg.s0 + seg.kMid

/-- Target digits averaged by `seg` (`{s0 - 2, s0 - 1}` for `isoBlk = some _`, `∅` for `none`). -/
def GridSeg.tdDigits (seg : GridSeg) : Finset (Fin 17) :=
  match seg.isoBlk with
  | some _ => {⟨seg.s0 - 2, by have := seg.hs2; have := seg.hsk; omega⟩,
               ⟨seg.s0 - 1, by have := seg.hs2; have := seg.hsk; omega⟩}
  | none   => ∅

/-- Compatibility of a `GridSeg` with a bar family `(r, blk)`. -/
def GridSeg.okForBars {m : Nat} (seg : GridSeg) (r : Fin m → Fin R_MID) (blk : Fin m → Fin 64) : Prop :=
  (∀ a : Fin m, (r a).val ≤ seg.s0 - 1 ∨ seg.s0 + seg.kMid + 2 ≤ (r a).val) ∧
  match seg.isoBlk with
  | some blk0 =>
      ∀ a : Fin m, ((r a).val = seg.s0 - 1 ∧ blk a = blk0) ∨ (r a).val + 4 ≤ seg.s0 ∨ seg.s0 + seg.kMid + 2 ≤ (r a).val
  | none =>
      (barBlocksAt r blk (seg.s0 - 1)).card + (barBlocksAt r blk (seg.s0 - 2)).card + (barBlocksAt r blk (seg.s0 - 3)).card ≤ seg.mB ∧
      (barBlocksAt r blk (seg.s0 - 1)).card + (barBlocksAt r blk (seg.s0 - 2)).card ≤ seg.n1B ∧
      (barBlocksAt r blk (seg.s0 - 1)).card ≤ seg.n2B

private def seCells (q s0 : Nat) : Finset (Fin 17 × Fin q) :=
  Finset.univ.filter fun ki : Fin 17 × Fin q => s0 - 2 ≤ ki.1.val ∧ ki.1.val ≤ s0

private def seFree {q : Nat} (s0 : Nat) (P_W : Finset (Fin 17 × Fin q)) : Finset (Fin 17 × Fin q) :=
  seCells q s0 \ P_W

private def entryStateB {q : Nat} (s0 kMid : Nat) (hasLeaf : Bool) (hs16 : s0 ≤ 16)
    (P_W : Finset (Fin 17 × Fin q)) (gW0 : P_W → Fin 8) (td : Fin 17 → Fin 8)
    (gU : ↥(seFree s0 P_W) → Fin 8) : ℚ :=
  let g : Fin 17 × Fin q → Fin 8 := fun ki =>
    if h : ki ∈ P_W then gW0 ⟨ki, h⟩ else if h2 : ki ∈ seFree s0 P_W then gU ⟨ki, h2⟩ else 0
  exact3DStateB hasLeaf kMid
    (Finset.univ.filter fun i : Fin q => g (⟨s0, Nat.lt_succ_of_le hs16⟩, i) ≠ td ⟨s0, Nat.lt_succ_of_le hs16⟩).card
    (Finset.univ.filter fun i : Fin q => g (⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩, i) ≠ td ⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩ ∧ g (⟨s0, Nat.lt_succ_of_le hs16⟩, i) = td ⟨s0, Nat.lt_succ_of_le hs16⟩).card
    (Finset.univ.filter fun i : Fin q => g (⟨s0 - 2, Nat.lt_of_le_of_lt (Nat.sub_le s0 2) (Nat.lt_succ_of_le hs16)⟩, i) ≠ td ⟨s0 - 2, Nat.lt_of_le_of_lt (Nat.sub_le s0 2) (Nat.lt_succ_of_le hs16)⟩ ∧ g (⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩, i) = td ⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩ ∧ g (⟨s0, Nat.lt_succ_of_le hs16⟩, i) = td ⟨s0, Nat.lt_succ_of_le hs16⟩).card
    (Finset.univ.filter fun i : Fin q => g (⟨s0 - 2, Nat.lt_of_le_of_lt (Nat.sub_le s0 2) (Nat.lt_succ_of_le hs16)⟩, i) = td ⟨s0 - 2, Nat.lt_of_le_of_lt (Nat.sub_le s0 2) (Nat.lt_succ_of_le hs16)⟩ ∧ g (⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩, i) = td ⟨s0 - 1, Nat.lt_of_le_of_lt (Nat.sub_le s0 1) (Nat.lt_succ_of_le hs16)⟩ ∧ g (⟨s0, Nat.lt_succ_of_le hs16⟩, i) = td ⟨s0, Nat.lt_succ_of_le hs16⟩).card

private theorem exact3DStateB_congr_cards {q : Nat} (hasLeaf : Bool) (k : Nat)
    {A A' B B' C C' D D' : Finset (Fin q)}
    (hA : A = A') (hB : B = B') (hC : C = C') (hD : D = D') :
    exact3DStateB hasLeaf k A.card B.card C.card D.card =
    exact3DStateB hasLeaf k A'.card B'.card C'.card D'.card := by
  subst hA hB hC hD; rfl

/-- **Single-Segment Master Step**:
    For fixed `gW0` on `P_W = ⋃ a, hit3Bar`, fixed `tx` and `td` outside `seg.tdDigits`, averaging
    `segSliceGridOk` over `(td|_{seg.tdDigits}, tmr|_{seg.ranks}, g|_{seg.cells \ P_W}, pmr|_{seg.ranks})`
    (plus `(ttr, px, ptr)` when `seg.hasLeaf = true`) is `≤ seg.bound q`! -/
theorem avg_one_gridSeg_le {q m : Nat}
    (r : Fin m → Fin R_MID) (hr : ∀ a, 1 ≤ (r a).val)
    (wi : Fin m → Fin q) (blk : Fin m → Fin 64) (lf : Fin m → Fin 8)
    (hdisj : ∀ a b : Fin m, a ≠ b → Disjoint (hit3Bar (r a) (hr a) (wi a)) (hit3Bar (r b) (hr b) (wi b)))
    (hleaf_inj : ∀ a b : Fin m, r a = r b → blk a = blk b → lf a = lf b → a = b)
    (gW0 : ↥(Finset.univ.biUnion fun a : Fin m => hit3Bar (r a) (hr a) (wi a)) → Fin 8)
    (hgW0 : ∀ a : Fin m,
      gW0 ⟨(⟨(r a).val - 1, by have := (r a).isLt; unfold R_MID at *; omega⟩, wi a),
        Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩⟩ = ⟨(blk a).val / 8, by omega⟩ ∧
      gW0 ⟨(⟨(r a).val, by have := (r a).isLt; unfold R_MID at *; omega⟩, wi a),
        Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩⟩ = ⟨(blk a).val % 8, Nat.mod_lt _ (by decide)⟩ ∧
      gW0 ⟨(⟨(r a).val + 1, by have := (r a).isLt; unfold R_MID at *; omega⟩, wi a),
        Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩⟩ = lf a)
    (seg : GridSeg) (hok : seg.okForBars r blk)
    (td0 : Fin 17 → Fin 8) (tx : Unit → Fin 4) :
    let P_W : Finset (Fin 17 × Fin q) := Finset.univ.biUnion fun a => hit3Bar (r a) (hr a) (wi a)
    let C_free := seg.cells q \ P_W
    let evalSeg : (seg.tdDigits → Fin 8) → (seg.ranks → Fin 40) → (C_free → Fin 8) → (seg.ranks → Fin q → Fin 40) →
        (Unit → Fin 60) → (Fin q → Fin 4) → (Fin q → Fin 60) → ℚ :=
      fun tdS tmrS gC pmrS ttr px ptr =>
        let td : Fin 17 → Fin 8 := fun k => if h : k ∈ seg.tdDigits then tdS ⟨k, h⟩ else td0 k
        let tmr : Fin 16 → Fin 40 := fun s => if h : s ∈ seg.ranks then tmrS ⟨s, h⟩ else 0
        let g : Fin 17 × Fin q → Fin 8 := fun ki =>
          if h : ki ∈ P_W then gW0 ⟨ki, h⟩ else if h2 : ki ∈ C_free then gC ⟨ki, h2⟩ else 0
        let pmr : Fin 16 → Fin q → Fin 40 := fun s => if h : s ∈ seg.ranks then pmrS ⟨s, h⟩ else fun _ => 0
        if segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr
        then (1 : ℚ) else 0
    (avgPi seg.tdDigits (Fin 8) fun tdS =>
      avgPi seg.ranks (Fin 40) fun tmrS =>
        avgPi C_free (Fin 8) fun gC =>
          avgPi seg.ranks (Fin q → Fin 40) fun pmrS =>
            if seg.hasLeaf then
              avgPi Unit (Fin 60) fun ttr => avgPi (Fin q) (Fin 4) fun px => avgPi (Fin q) (Fin 60) fun ptr =>
                evalSeg tdS tmrS gC pmrS ttr px ptr
            else
              evalSeg tdS tmrS gC pmrS (fun _ => 0) (fun _ => 0) (fun _ => 0)) ≤
    seg.bound q := by
  intro P_W C_free evalSeg
  -- Split `C_free = (SE \ P_W) ∪ SD` where `SD = {s0+1..s0+kMid} × Fin q` is 100% DISJOINT from `P_W`!
  set SE : Finset (Fin 17 × Fin q) := seCells q seg.s0
  set SE_free : Finset (Fin 17 × Fin q) := seFree seg.s0 P_W
  set SD : Finset (Fin 17 × Fin q) := Finset.univ.filter fun ki => seg.s0 + 1 ≤ ki.1.val ∧ ki.1.val ≤ seg.s0 + seg.kMid
  have hSD_disj_PW : Disjoint SD P_W := by
    rw [Finset.disjoint_left]
    intro ⟨k, i⟩ hSD hPW
    have hk := (Finset.mem_filter.mp hSD).2
    dsimp only at hk
    obtain ⟨a, _, hb⟩ := Finset.mem_biUnion.mp hPW
    simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hb
    have hbr := hok.1 a
    have hra := hr a
    have hs2 := seg.hs2
    rcases hb with ⟨ek, _⟩ | ⟨ek, _⟩ | ⟨ek, _⟩ <;> (have hv := congrArg Fin.val ek; dsimp at hv; omega)
  have hSE_SD_disj : Disjoint SE_free SD := Finset.disjoint_left.mpr fun ki h1 h2 => by
    have a := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2
    have b := (Finset.mem_filter.mp h2).2
    omega
  have hC_eq : C_free = SE_free ∪ SD := by
    ext ⟨k, i⟩
    simp only [C_free, GridSeg.cells, SE_free, seFree, SE, seCells, SD, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, hnp⟩
      by_cases hle : k.val ≤ seg.s0
      · exact Or.inl ⟨⟨h1, hle⟩, hnp⟩
      · exact Or.inr ⟨by omega, h2⟩
    · rintro (⟨⟨h1, h2⟩, hnp⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨h1, by omega⟩, hnp⟩
      · exact ⟨⟨by omega, h2⟩, fun hp => Finset.disjoint_left.mp hSD_disj_PW (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩) hp⟩
  -- For any fixed `tdS : seg.tdDigits → Fin 8`, split `C_free` into `SE_free := SE \ P_W` and `SD`,
  -- evaluate the inner `(tmrS, SD, pmrS, ttr?, px?, ptr?)` via `avg_segSliceGridOk_steps` / `_false` into `exact3DStateB`,
  -- and then bound the `SE_free` average!
  have hfixed_td : ∀ tdS : seg.tdDigits → Fin 8,
      let td : Fin 17 → Fin 8 := fun k => if h : k ∈ seg.tdDigits then tdS ⟨k, h⟩ else td0 k
      (avgPi seg.ranks (Fin 40) fun tmrS =>
        avgPi C_free (Fin 8) fun gC =>
          avgPi seg.ranks (Fin q → Fin 40) fun pmrS =>
            if seg.hasLeaf then
              avgPi Unit (Fin 60) fun ttr => avgPi (Fin q) (Fin 4) fun px => avgPi (Fin q) (Fin 60) fun ptr =>
                evalSeg tdS tmrS gC pmrS ttr px ptr
            else
              evalSeg tdS tmrS gC pmrS (fun _ => 0) (fun _ => 0) (fun _ => 0)) =
      avgPi ↥SE_free (Fin 8) (entryStateB seg.s0 seg.kMid seg.hasLeaf (by have := seg.hsk; omega) P_W gW0 td) := by
    intro tdS
    dsimp only
    let td : Fin 17 → Fin 8 := fun k => if h : k ∈ seg.tdDigits then tdS ⟨k, h⟩ else td0 k
    -- Split `C_free` into `SE_sub : Finset C_free` and `univ \ SE_sub ≃ SD`!
    let SE_sub : Finset C_free := Finset.univ.filter fun x => x.1 ∈ SE_free
    let eU : ↥(SE_free) ≃ SE_sub :=
      { toFun := fun x => ⟨⟨x.1, by rw [hC_eq]; exact Finset.mem_union_left SD x.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        invFun := fun y => ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    let eS : SD ≃ ↥(Finset.univ \ SE_sub) :=
      { toFun := fun x => ⟨⟨x.1, by rw [hC_eq]; exact Finset.mem_union_right _ x.2⟩,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => Finset.disjoint_left.mp hSE_SD_disj (Finset.mem_filter.mp hm).2 x.2⟩⟩
        invFun := fun y => ⟨y.1.1, by
          have hy : y.1.1 ∈ (SE_free) ∪ SD := hC_eq ▸ y.1.2
          exact (Finset.mem_union.mp hy).resolve_left fun h => (Finset.mem_sdiff.mp y.2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    simp_rw [avgPi_split SE_sub]
    rw [avgPi_comm seg.ranks (Fin 40) SE_sub (Fin 8), avgPi_reind eU]
    refine avgPi_congr fun gU => ?_
    -- Define the entry triple `gE : Fin 3 → Fin q → Fin 8` from `(gW0, gU)`!
    let gE : Fin 3 → Fin q → Fin 8 := fun j i =>
      let k : Fin 17 := match j with
        | ⟨0, _⟩ => ⟨seg.s0 - 2, by have := seg.hs2; have := seg.hsk; omega⟩
        | ⟨1, _⟩ => ⟨seg.s0 - 1, by have := seg.hs2; have := seg.hsk; omega⟩
        | ⟨2, _⟩ => ⟨seg.s0, by have := seg.hsk; omega⟩
      if h : (k, i) ∈ P_W then gW0 ⟨(k, i), h⟩ else if h2 : (k, i) ∈ SE_free then gU ⟨(k, i), h2⟩ else 0
    cases hhl : seg.hasLeaf with
      | true =>
          simp only [hhl, ↓reduceIte]
          -- Reorder `(tmrS, gS, pmrS, ttr, px, ptr)` → `(tmrS, ttr, gS, px, pmrS, ptr)` and apply `avg_segSliceGridOk_steps`!
          have hrew : (avgPi seg.ranks (Fin 40) fun tmrS =>
              avgPi ↥(Finset.univ \ SE_sub) (Fin 8) fun gS =>
                avgPi seg.ranks (Fin q → Fin 40) fun pmrS =>
                  avgPi Unit (Fin 60) fun ttr => avgPi (Fin q) (Fin 4) fun px => avgPi (Fin q) (Fin 60) fun ptr =>
                    evalSeg tdS tmrS (fun c => if h : c ∈ SE_sub then gU (eU.symm ⟨c, h⟩) else gS ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) pmrS ttr px ptr) =
              avgPi seg.ranks (Fin 40) fun tmrS =>
                avgPi Unit (Fin 60) fun ttr =>
                  avgPi SD (Fin 8) fun gS =>
                    avgPi (Fin q) (Fin 4) fun px =>
                      avgPi seg.ranks (Fin q → Fin 40) fun pmrS => avgPi (Fin q) (Fin 60) fun ptr =>
                        evalSeg tdS tmrS (fun c => if h : c ∈ SE_sub then gU (eU.symm ⟨c, h⟩) else gS (eS.symm ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩)) pmrS ttr px ptr := by
            refine avgPi_congr fun tmrS => ?_
            rw [avgPi_reind eS]
            simp_rw [avgPi_comm seg.ranks (Fin q → Fin 40) Unit (Fin 60)]
            rw [avgPi_comm SD (Fin 8) Unit (Fin 60)]
            refine avgPi_congr fun ttr => avgPi_congr fun gS => ?_
            rw [avgPi_comm seg.ranks (Fin q → Fin 40) (Fin q) (Fin 4)]
          rw [hrew]
          have hst := avg_segSliceGridOk_steps seg.s0 seg.kMid true seg.hs2 seg.hsk td tx gE
          dsimp only [entryStateB, gE]
          rw [← hst]
          refine avgPi_congr fun tmrS => avgPi_congr fun ttr => avgPi_congr fun gS =>
            avgPi_congr fun px => avgPi_congr fun pmrS => avgPi_congr fun ptr => ?_
          dsimp only [evalSeg, segSliceGridOk]
          rw [hhl]
          -- Match entry digits `(gE 0, gE 1, gE 2)` and step digits `(gS)` + ranks `(tmrS, pmrS)`!
          have he0 : ∀ i : Fin q,
              (if h : (⟨seg.s0 - 2, by have := seg.hs2; have := seg.hsk; omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩
               else if h2 : (⟨seg.s0 - 2, by have := seg.hs2; have := seg.hsk; omega⟩, i) ∈ C_free then
                 (if h3 : ⟨_, h2⟩ ∈ SE_sub then gU (eU.symm ⟨⟨_, h2⟩, h3⟩) else gS (eS.symm ⟨⟨_, h2⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h3⟩⟩))
               else 0) = gE 0 i := fun i => by
            dsimp only [gE]
            by_cases hP : (⟨seg.s0 - 2, by have := seg.hs2; have := seg.hsk; omega⟩, i) ∈ P_W
            · rw [dif_pos hP, dif_pos hP]
            · have hmSE : (⟨seg.s0 - 2, by have := seg.hs2; have := seg.hsk; omega⟩, i) ∈ SE_free :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := seg.hs2; have := seg.hsk; omega, by dsimp; have := seg.hs2; have := seg.hsk; omega⟩, hP⟩
              have hmC : (⟨seg.s0 - 2, by have := seg.hs2; have := seg.hsk; omega⟩, i) ∈ C_free := by rw [hC_eq]; exact Finset.mem_union_left SD hmSE
              have hmSub : ⟨_, hmC⟩ ∈ SE_sub := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmSE⟩
              rw [dif_neg hP, dif_neg hP, dif_pos hmC, dif_pos hmSub, dif_pos hmSE]; rfl
          have he1 : ∀ i : Fin q,
              (if h : (⟨seg.s0 - 1, by have := seg.hs2; have := seg.hsk; omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩
               else if h2 : (⟨seg.s0 - 1, by have := seg.hs2; have := seg.hsk; omega⟩, i) ∈ C_free then
                 (if h3 : ⟨_, h2⟩ ∈ SE_sub then gU (eU.symm ⟨⟨_, h2⟩, h3⟩) else gS (eS.symm ⟨⟨_, h2⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h3⟩⟩))
               else 0) = gE 1 i := fun i => by
            dsimp only [gE]
            by_cases hP : (⟨seg.s0 - 1, by have := seg.hs2; have := seg.hsk; omega⟩, i) ∈ P_W
            · rw [dif_pos hP, dif_pos hP]
            · have hmSE : (⟨seg.s0 - 1, by have := seg.hs2; have := seg.hsk; omega⟩, i) ∈ SE_free :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := seg.hs2; have := seg.hsk; omega, by dsimp; have := seg.hs2; have := seg.hsk; omega⟩, hP⟩
              have hmC : (⟨seg.s0 - 1, by have := seg.hs2; have := seg.hsk; omega⟩, i) ∈ C_free := by rw [hC_eq]; exact Finset.mem_union_left SD hmSE
              have hmSub : ⟨_, hmC⟩ ∈ SE_sub := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmSE⟩
              rw [dif_neg hP, dif_neg hP, dif_pos hmC, dif_pos hmSub, dif_pos hmSE]; rfl
          have he2 : ∀ i : Fin q,
              (if h : (⟨seg.s0, by have := seg.hsk; omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩
               else if h2 : (⟨seg.s0, by have := seg.hsk; omega⟩, i) ∈ C_free then
                 (if h3 : ⟨_, h2⟩ ∈ SE_sub then gU (eU.symm ⟨⟨_, h2⟩, h3⟩) else gS (eS.symm ⟨⟨_, h2⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h3⟩⟩))
               else 0) = gE 2 i := fun i => by
            dsimp only [gE]
            by_cases hP : (⟨seg.s0, by have := seg.hsk; omega⟩, i) ∈ P_W
            · rw [dif_pos hP, dif_pos hP]
            · have hmSE : (⟨seg.s0, by have := seg.hsk; omega⟩, i) ∈ SE_free :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := seg.hs2; have := seg.hsk; omega, by dsimp; have := seg.hs2; have := seg.hsk; omega⟩, hP⟩
              have hmC : (⟨seg.s0, by have := seg.hsk; omega⟩, i) ∈ C_free := by rw [hC_eq]; exact Finset.mem_union_left SD hmSE
              have hmSub : ⟨_, hmC⟩ ∈ SE_sub := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmSE⟩
              rw [dif_neg hP, dif_neg hP, dif_pos hmC, dif_pos hmSub, dif_pos hmSE]; rfl
          have hstep_g : ∀ (j : Fin seg.kMid) (i : Fin q),
              (if h : (⟨seg.s0 + 1 + j.val, by have := seg.hsk; omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩
               else if h2 : (⟨seg.s0 + 1 + j.val, by have := seg.hsk; omega⟩, i) ∈ C_free then
                 (if h3 : ⟨_, h2⟩ ∈ SE_sub then gU (eU.symm ⟨⟨_, h2⟩, h3⟩) else gS (eS.symm ⟨⟨_, h2⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h3⟩⟩))
               else 0) = gS ⟨(⟨seg.s0 + 1 + j.val, by have := seg.hsk; omega⟩, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := seg.hs2; have := seg.hsk; omega, by dsimp; have := seg.hs2; have := seg.hsk; omega⟩⟩ := fun j i => by
            have hmSD : (⟨seg.s0 + 1 + j.val, by have := seg.hsk; omega⟩, i) ∈ SD := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := seg.hs2; have := seg.hsk; omega, by dsimp; have := seg.hs2; have := seg.hsk; omega⟩
            have hnp : (⟨seg.s0 + 1 + j.val, by have := seg.hsk; omega⟩, i) ∉ P_W := Finset.disjoint_left.mp hSD_disj_PW hmSD
            have hmC : (⟨seg.s0 + 1 + j.val, by have := seg.hsk; omega⟩, i) ∈ C_free := by rw [hC_eq]; exact Finset.mem_union_right _ hmSD
            have hns : ⟨_, hmC⟩ ∉ SE_sub := fun hm => Finset.disjoint_left.mp hSE_SD_disj (Finset.mem_filter.mp hm).2 hmSD
            rw [dif_neg hnp, dif_pos hmC, dif_neg hns]; rfl
          have htmr_eq : ∀ j : Fin seg.kMid,
              (if h : ⟨seg.s0 + j.val, by have := seg.hsk; omega⟩ ∈ seg.ranks then tmrS ⟨_, h⟩ else 0) =
              tmrS ⟨⟨seg.s0 + j.val, by have := seg.hsk; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := seg.hs2; have := seg.hsk; omega, by dsimp; have := seg.hs2; have := seg.hsk; omega⟩⟩ := fun j =>
            dif_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := seg.hs2; have := seg.hsk; omega, by dsimp; have := seg.hs2; have := seg.hsk; omega⟩)
          have hpmr_eq : ∀ j : Fin seg.kMid,
              (if h : ⟨seg.s0 + j.val, by have := seg.hsk; omega⟩ ∈ seg.ranks then pmrS ⟨_, h⟩ else fun _ => 0) =
              pmrS ⟨⟨seg.s0 + j.val, by have := seg.hsk; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := seg.hs2; have := seg.hsk; omega, by dsimp; have := seg.hs2; have := seg.hsk; omega⟩⟩ := fun j =>
            dif_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := seg.hs2; have := seg.hsk; omega, by dsimp; have := seg.hs2; have := seg.hsk; omega⟩)
          simp only [he0, he1, he2, hstep_g, htmr_eq, hpmr_eq]
          exact if_congr (sliceDirectOk_congr_sets true seg.kMid _ _ _ _
            (Finset.filter_congr_decidable _ _ _) (Finset.filter_congr_decidable _ _ _)
            (Finset.filter_congr_decidable _ _ _) (Finset.filter_congr_decidable _ _ _) _ _ _ _) rfl rfl
      | false =>
          simp only [hhl, Bool.false_eq_true, ↓reduceIte]
          have hrew : (avgPi seg.ranks (Fin 40) fun tmrS =>
              avgPi ↥(Finset.univ \ SE_sub) (Fin 8) fun gS =>
                avgPi seg.ranks (Fin q → Fin 40) fun pmrS =>
                  evalSeg tdS tmrS (fun c => if h : c ∈ SE_sub then gU (eU.symm ⟨c, h⟩) else gS ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) pmrS (fun _ => 0) (fun _ => 0) (fun _ => 0)) =
              avgPi seg.ranks (Fin 40) fun tmrS =>
                avgPi SD (Fin 8) fun gS =>
                  avgPi seg.ranks (Fin q → Fin 40) fun pmrS =>
                    evalSeg tdS tmrS (fun c => if h : c ∈ SE_sub then gU (eU.symm ⟨c, h⟩) else gS (eS.symm ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩)) pmrS (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
            avgPi_congr fun tmrS => avgPi_reind eS _
          rw [hrew]
          have hst := avg_segSliceGridOk_steps_false seg.s0 seg.kMid seg.hs2 seg.hsk td gE
          dsimp only [entryStateB, gE]
          rw [← hst]
          refine avgPi_congr fun tmrS => avgPi_congr fun gS => avgPi_congr fun pmrS => ?_
          dsimp only [evalSeg, segSliceGridOk]
          rw [hhl]
          have he0 : ∀ i : Fin q,
              (if h : (⟨seg.s0 - 2, by have := seg.hs2; have := seg.hsk; omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩
               else if h2 : (⟨seg.s0 - 2, by have := seg.hs2; have := seg.hsk; omega⟩, i) ∈ C_free then
                 (if h3 : ⟨_, h2⟩ ∈ SE_sub then gU (eU.symm ⟨⟨_, h2⟩, h3⟩) else gS (eS.symm ⟨⟨_, h2⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h3⟩⟩))
               else 0) = gE 0 i := fun i => by
            dsimp only [gE]
            by_cases hP : (⟨seg.s0 - 2, by have := seg.hs2; have := seg.hsk; omega⟩, i) ∈ P_W
            · rw [dif_pos hP, dif_pos hP]
            · have hmSE : (⟨seg.s0 - 2, by have := seg.hs2; have := seg.hsk; omega⟩, i) ∈ SE_free :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := seg.hs2; have := seg.hsk; omega, by dsimp; have := seg.hs2; have := seg.hsk; omega⟩, hP⟩
              have hmC : (⟨seg.s0 - 2, by have := seg.hs2; have := seg.hsk; omega⟩, i) ∈ C_free := by rw [hC_eq]; exact Finset.mem_union_left SD hmSE
              have hmSub : ⟨_, hmC⟩ ∈ SE_sub := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmSE⟩
              rw [dif_neg hP, dif_neg hP, dif_pos hmC, dif_pos hmSub, dif_pos hmSE]; rfl
          have he1 : ∀ i : Fin q,
              (if h : (⟨seg.s0 - 1, by have := seg.hs2; have := seg.hsk; omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩
               else if h2 : (⟨seg.s0 - 1, by have := seg.hs2; have := seg.hsk; omega⟩, i) ∈ C_free then
                 (if h3 : ⟨_, h2⟩ ∈ SE_sub then gU (eU.symm ⟨⟨_, h2⟩, h3⟩) else gS (eS.symm ⟨⟨_, h2⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h3⟩⟩))
               else 0) = gE 1 i := fun i => by
            dsimp only [gE]
            by_cases hP : (⟨seg.s0 - 1, by have := seg.hs2; have := seg.hsk; omega⟩, i) ∈ P_W
            · rw [dif_pos hP, dif_pos hP]
            · have hmSE : (⟨seg.s0 - 1, by have := seg.hs2; have := seg.hsk; omega⟩, i) ∈ SE_free :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := seg.hs2; have := seg.hsk; omega, by dsimp; have := seg.hs2; have := seg.hsk; omega⟩, hP⟩
              have hmC : (⟨seg.s0 - 1, by have := seg.hs2; have := seg.hsk; omega⟩, i) ∈ C_free := by rw [hC_eq]; exact Finset.mem_union_left SD hmSE
              have hmSub : ⟨_, hmC⟩ ∈ SE_sub := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmSE⟩
              rw [dif_neg hP, dif_neg hP, dif_pos hmC, dif_pos hmSub, dif_pos hmSE]; rfl
          have he2 : ∀ i : Fin q,
              (if h : (⟨seg.s0, by have := seg.hsk; omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩
               else if h2 : (⟨seg.s0, by have := seg.hsk; omega⟩, i) ∈ C_free then
                 (if h3 : ⟨_, h2⟩ ∈ SE_sub then gU (eU.symm ⟨⟨_, h2⟩, h3⟩) else gS (eS.symm ⟨⟨_, h2⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h3⟩⟩))
               else 0) = gE 2 i := fun i => by
            dsimp only [gE]
            by_cases hP : (⟨seg.s0, by have := seg.hsk; omega⟩, i) ∈ P_W
            · rw [dif_pos hP, dif_pos hP]
            · have hmSE : (⟨seg.s0, by have := seg.hsk; omega⟩, i) ∈ SE_free :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := seg.hs2; have := seg.hsk; omega, by dsimp; have := seg.hs2; have := seg.hsk; omega⟩, hP⟩
              have hmC : (⟨seg.s0, by have := seg.hsk; omega⟩, i) ∈ C_free := by rw [hC_eq]; exact Finset.mem_union_left SD hmSE
              have hmSub : ⟨_, hmC⟩ ∈ SE_sub := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmSE⟩
              rw [dif_neg hP, dif_neg hP, dif_pos hmC, dif_pos hmSub, dif_pos hmSE]; rfl
          have hstep_g : ∀ (j : Fin seg.kMid) (i : Fin q),
              (if h : (⟨seg.s0 + 1 + j.val, by have := seg.hsk; omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩
               else if h2 : (⟨seg.s0 + 1 + j.val, by have := seg.hsk; omega⟩, i) ∈ C_free then
                 (if h3 : ⟨_, h2⟩ ∈ SE_sub then gU (eU.symm ⟨⟨_, h2⟩, h3⟩) else gS (eS.symm ⟨⟨_, h2⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h3⟩⟩))
               else 0) = gS ⟨(⟨seg.s0 + 1 + j.val, by have := seg.hsk; omega⟩, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := seg.hs2; have := seg.hsk; omega, by dsimp; have := seg.hs2; have := seg.hsk; omega⟩⟩ := fun j i => by
            have hmSD : (⟨seg.s0 + 1 + j.val, by have := seg.hsk; omega⟩, i) ∈ SD := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := seg.hs2; have := seg.hsk; omega, by dsimp; have := seg.hs2; have := seg.hsk; omega⟩
            have hnp : (⟨seg.s0 + 1 + j.val, by have := seg.hsk; omega⟩, i) ∉ P_W := Finset.disjoint_left.mp hSD_disj_PW hmSD
            have hmC : (⟨seg.s0 + 1 + j.val, by have := seg.hsk; omega⟩, i) ∈ C_free := by rw [hC_eq]; exact Finset.mem_union_right _ hmSD
            have hns : ⟨_, hmC⟩ ∉ SE_sub := fun hm => Finset.disjoint_left.mp hSE_SD_disj (Finset.mem_filter.mp hm).2 hmSD
            rw [dif_neg hnp, dif_pos hmC, dif_neg hns]; rfl
          have htmr_eq : ∀ j : Fin seg.kMid,
              (if h : ⟨seg.s0 + j.val, by have := seg.hsk; omega⟩ ∈ seg.ranks then tmrS ⟨_, h⟩ else 0) =
              tmrS ⟨⟨seg.s0 + j.val, by have := seg.hsk; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := seg.hs2; have := seg.hsk; omega, by dsimp; have := seg.hs2; have := seg.hsk; omega⟩⟩ := fun j =>
            dif_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := seg.hs2; have := seg.hsk; omega, by dsimp; have := seg.hs2; have := seg.hsk; omega⟩)
          have hpmr_eq : ∀ j : Fin seg.kMid,
              (if h : ⟨seg.s0 + j.val, by have := seg.hsk; omega⟩ ∈ seg.ranks then pmrS ⟨_, h⟩ else fun _ => 0) =
              pmrS ⟨⟨seg.s0 + j.val, by have := seg.hsk; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := seg.hs2; have := seg.hsk; omega, by dsimp; have := seg.hs2; have := seg.hsk; omega⟩⟩ := fun j =>
            dif_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := seg.hs2; have := seg.hsk; omega, by dsimp; have := seg.hs2; have := seg.hsk; omega⟩)
          have hdrop_tx : ∀ (k : Nat) (td' : Fin k → Fin 8) (tx' : Fin 4) (tmr' : Fin k → Fin 40)
              (A B C D : Finset (Fin q)) (pd' : Fin k → Fin q → Fin 8) (pmr' : Fin k → Fin q → Fin 40),
              sliceDirectOk false k td' tx' tmr' 0 A B C D pd' (fun _ => 0) pmr' (fun _ => 0) ↔
              sliceDirectOk false k td' 0 tmr' 0 A B C D pd' (fun _ => 0) pmr' (fun _ => 0) := by
            intro k; induction k with
            | zero => intros; rfl
            | succ k' ihk => intro td' tx' tmr' A B C D pd' pmr'; unfold sliceDirectOk; exact and_congr_right fun _ => ihk _ _ _ _ _ _ _ _ _
          simp only [he0, he1, he2, hstep_g, htmr_eq, hpmr_eq]
          exact if_congr ((hdrop_tx _ _ _ _ _ _ _ _ _ _).trans
            (sliceDirectOk_congr_sets false seg.kMid _ _ _ _
              (Finset.filter_congr_decidable _ _ _) (Finset.filter_congr_decidable _ _ _)
              (Finset.filter_congr_decidable _ _ _) (Finset.filter_congr_decidable _ _ _) _ _ _ _)) rfl rfl
  rw [avgPi_congr hfixed_td]
  -- Now finish both `isoBlk = none` (`exactSeg1D`) and `isoBlk = some blk0` (`exactSegIso`)!
  cases hiso : seg.isoBlk with
  | none =>
      have hok' := hok.2; rw [hiso] at hok'
      refine (avgPi_mono (g := fun _ => exactSeg1D q seg.kMid seg.hasLeaf seg.mB seg.n1B seg.n2B) fun tdS => ?_).trans_eq ?_
      · exact avg_bars_entry_le_exactSeg1D r hr wi blk lf hdisj hleaf_inj seg.s0 seg.kMid seg.hasLeaf seg.hs2 (by have := seg.hsk; omega)
          (fun a => by rcases hok.1 a with h | h; exact Or.inl h; exact Or.inr (by omega))
          gW0 hgW0 (fun k => if h : k ∈ seg.tdDigits then tdS ⟨k, h⟩ else td0 k) seg.mB seg.n1B seg.n2B hok'.1 hok'.2.1 hok'.2.2
      · rw [avgPi_const]; simp [GridSeg.bound, hiso]
  | some blk0 =>
      have hok' := hok.2; rw [hiso] at hok'
      refine (avgPi_mono (g := fun tdS =>
          if tdS ⟨⟨seg.s0 - 2, by have := seg.hs2; have := seg.hsk; omega⟩, by simp [GridSeg.tdDigits, hiso]⟩ = ⟨blk0.val / 8, by omega⟩ ∧
             tdS ⟨⟨seg.s0 - 1, by have := seg.hs2; have := seg.hsk; omega⟩, by simp [GridSeg.tdDigits, hiso]⟩ = ⟨blk0.val % 8, Nat.mod_lt _ (by decide)⟩
          then exactSeg1D q seg.kMid seg.hasLeaf 1 0 0
          else if tdS ⟨⟨seg.s0 - 2, by have := seg.hs2; have := seg.hsk; omega⟩, by simp [GridSeg.tdDigits, hiso]⟩ ≠ ⟨blk0.val / 8, by omega⟩ ∧
                  tdS ⟨⟨seg.s0 - 1, by have := seg.hs2; have := seg.hsk; omega⟩, by simp [GridSeg.tdDigits, hiso]⟩ = ⟨blk0.val % 8, Nat.mod_lt _ (by decide)⟩
          then exactSeg1D q seg.kMid seg.hasLeaf 0 1 0
          else exactSeg1D q seg.kMid seg.hasLeaf 0 0 1) fun tdS => ?_).trans ?_
      · have h := avg_bars_entry_iso_pointwise r hr wi blk lf hdisj hleaf_inj seg.s0 seg.kMid seg.hasLeaf seg.hs2 (by have := seg.hsk; omega)
          blk0 (fun a => by rcases hok' a with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (by omega)))
          gW0 hgW0 (fun k => if h : k ∈ seg.tdDigits then tdS ⟨k, h⟩ else td0 k)
        have m0 : (⟨seg.s0 - 2, by have := seg.hs2; have := seg.hsk; omega⟩ : Fin 17) ∈ seg.tdDigits := by simp [GridSeg.tdDigits, hiso]
        have m1 : (⟨seg.s0 - 1, by have := seg.hs2; have := seg.hsk; omega⟩ : Fin 17) ∈ seg.tdDigits := by simp [GridSeg.tdDigits, hiso]
        refine h.trans_eq ?_
        simp only [dif_pos m0, dif_pos m1]
      -- Reindex `seg.tdDigits ≃ Fin 2` and apply `avg_iso_three_cases_le_exactSegIso`!
      have hne_k : (⟨seg.s0 - 2, by have := seg.hs2; have := seg.hsk; omega⟩ : Fin 17) ≠
          ⟨seg.s0 - 1, by have := seg.hs2; have := seg.hsk; omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; have := seg.hs2; omega
      let e2 : Fin 2 ≃ seg.tdDigits :=
        { toFun := fun j => if j.val = 0 then ⟨⟨seg.s0 - 2, by have := seg.hs2; have := seg.hsk; omega⟩, by simp [GridSeg.tdDigits, hiso]⟩
                            else ⟨⟨seg.s0 - 1, by have := seg.hs2; have := seg.hsk; omega⟩, by simp [GridSeg.tdDigits, hiso]⟩
          invFun := fun k => if k.1 = ⟨seg.s0 - 2, by have := seg.hs2; have := seg.hsk; omega⟩ then 0 else 1
          left_inv := fun j => by fin_cases j <;> simp [hne_k.symm]
          right_inv := fun k => by
            have hk := k.2; simp only [GridSeg.tdDigits, hiso, Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with h | h
            · simp [h]; exact Subtype.ext h.symm
            · simp [h, hne_k.symm]; exact Subtype.ext h.symm }
      rw [avgPi_reind e2]
      simp_rw [avgPi_eq_sum]
      let eP2 : (Fin 2 → Fin 8) ≃ Fin 8 × Fin 8 :=
        { toFun := fun f => (f 0, f 1)
          invFun := fun p j => if j.val = 0 then p.1 else p.2
          left_inv := fun f => funext fun j => by fin_cases j <;> rfl
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp eP2.symm, Fintype.sum_prod_type]
      simp only [Fintype.card_fin, Nat.cast_ofNat]
      have h64 : ((8 : ℚ) ^ 2)⁻¹ = 64⁻¹ := by norm_num
      rw [h64]
      have heq_f : ∀ a b : Fin 8,
          (if (eP2.symm (a, b)) (e2.symm ⟨⟨seg.s0 - 2, by have := seg.hs2; have := seg.hsk; omega⟩, by simp [GridSeg.tdDigits, hiso]⟩) = ⟨blk0.val / 8, by omega⟩ ∧
              (eP2.symm (a, b)) (e2.symm ⟨⟨seg.s0 - 1, by have := seg.hs2; have := seg.hsk; omega⟩, by simp [GridSeg.tdDigits, hiso]⟩) = ⟨blk0.val % 8, Nat.mod_lt _ (by decide)⟩
           then exactSeg1D q seg.kMid seg.hasLeaf 1 0 0
           else if (eP2.symm (a, b)) (e2.symm ⟨⟨seg.s0 - 2, by have := seg.hs2; have := seg.hsk; omega⟩, by simp [GridSeg.tdDigits, hiso]⟩) ≠ ⟨blk0.val / 8, by omega⟩ ∧
                   (eP2.symm (a, b)) (e2.symm ⟨⟨seg.s0 - 1, by have := seg.hs2; have := seg.hsk; omega⟩, by simp [GridSeg.tdDigits, hiso]⟩) = ⟨blk0.val % 8, Nat.mod_lt _ (by decide)⟩
           then exactSeg1D q seg.kMid seg.hasLeaf 0 1 0
           else exactSeg1D q seg.kMid seg.hasLeaf 0 0 1) =
          if a = ⟨blk0.val / 8, by omega⟩ ∧ b = ⟨blk0.val % 8, Nat.mod_lt _ (by decide)⟩
          then exactSeg1D q seg.kMid seg.hasLeaf 1 0 0
          else if a ≠ ⟨blk0.val / 8, by omega⟩ ∧ b = ⟨blk0.val % 8, Nat.mod_lt _ (by decide)⟩
          then exactSeg1D q seg.kMid seg.hasLeaf 0 1 0
          else exactSeg1D q seg.kMid seg.hasLeaf 0 0 1 := fun a b => by simp [e2, eP2, hne_k.symm]
      simp_rw [heq_f]
      simpa [GridSeg.bound, hiso] using avg_iso_three_cases_le_exactSegIso q seg.kMid seg.hasLeaf blk0

/-- **MASTER MULTI-SEGMENT PRODUCT THEOREM (`avg_body_bars_segs_le`)**:
    For ANY pairwise-disjoint witness bar family `(r, wi, blk, lf)`, top length `nt ≤ 15`,
    and list `segs : List GridSeg` whose digit ranges (`{0..nt}` + each `seg.digits`) are pairwise
    disjoint, with at most ONE segment having `hasLeaf = true` (at the end of `segs`), and every
    `seg ∈ segs` satisfying `seg.okForBars r blk`:
    The joint body-coordinate probability of `Hit3Grid(bars) ∧ topSliceOk nt ∧ ∀ seg ∈ segs, segSliceGridOk seg`
    is `≤ ((512 : ℚ) ^ m)⁻¹ * exactTop1D q nt * (segs.map (GridSeg.bound q)).prod`!! -/
theorem avg_body_bars_segs_le {q m : Nat}
    (r : Fin m → Fin R_MID) (hr : ∀ a, 1 ≤ (r a).val)
    (wi : Fin m → Fin q) (blk : Fin m → Fin 64) (lf : Fin m → Fin 8)
    (hdisj : ∀ a b : Fin m, a ≠ b → Disjoint (hit3Bar (r a) (hr a) (wi a)) (hit3Bar (r b) (hr b) (wi b)))
    (hleaf_inj : ∀ a b : Fin m, r a = r b → blk a = blk b → lf a = lf b → a = b)
    (nt : Nat) (hnt : nt ≤ 15)
    (htop_bars : nt ≠ 0 → ∀ a : Fin m, nt + 2 ≤ (r a).val)
    (segs : List GridSeg)
    (htop_segs : nt ≠ 0 → ∀ seg ∈ segs, nt + 3 ≤ seg.s0)
    (hseg_disj : segs.Pairwise fun s1 s2 => s1.s0 + s1.kMid + 3 ≤ s2.s0)
    (hseg_leaf : ∀ seg ∈ segs, seg.hasLeaf = true → ∀ seg' ∈ segs, seg' ≠ seg → seg'.hasLeaf = false)
    (hseg_ok : ∀ seg ∈ segs, seg.okForBars r blk) :
    avgPi (Fin 17) (Fin 8) (fun td =>
      avgPi Unit (Fin 4) (fun tx =>
        avgPi (Fin 16) (Fin 40) (fun tmr =>
          avgPi Unit (Fin 60) (fun ttr =>
            avgPi (Fin 17 × Fin q) (Fin 8) (fun g =>
              avgPi (Fin q) (Fin 4) (fun px =>
                avgPi (Fin 16) (Fin q → Fin 40) (fun pmr =>
                  avgPi (Fin q) (Fin 60) (fun ptr =>
                    if (∀ a : Fin m, Hit3Grid g (r a) (hr a) (wi a) (blk a) (lf a)) ∧
                       topSliceOk nt hnt (fun j => td ⟨j.val, by omega⟩) (fun j => tmr ⟨j.val, by omega⟩)
                         (fun j i => g (⟨j.val, by omega⟩, i)) (fun j => pmr ⟨j.val, by omega⟩) ∧
                       (∀ seg ∈ segs, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
                    then (1 : ℚ) else 0)))))))) ≤
    ((512 : ℚ) ^ m)⁻¹ * exactTop1D q nt * (segs.map (GridSeg.bound q)).prod := by
  -- Step 1: Move `g` outermost (past `td, tx, tmr, ttr`), apply `avgPi_grid_pin_bars` to extract `(512^m)⁻¹` and `gW0`!
  set P_W : Finset (Fin 17 × Fin q) := Finset.univ.biUnion fun a => hit3Bar (r a) (hr a) (wi a)
  have hcomm_g :
      avgPi (Fin 17) (Fin 8) (fun td => avgPi Unit (Fin 4) (fun tx =>
        avgPi (Fin 16) (Fin 40) (fun tmr => avgPi Unit (Fin 60) (fun ttr =>
          avgPi (Fin 17 × Fin q) (Fin 8) (fun g => avgPi (Fin q) (Fin 4) (fun px =>
            avgPi (Fin 16) (Fin q → Fin 40) (fun pmr => avgPi (Fin q) (Fin 60) (fun ptr =>
              if (∀ a : Fin m, Hit3Grid g (r a) (hr a) (wi a) (blk a) (lf a)) ∧
                 topSliceOk nt hnt (fun j => td ⟨j.val, by omega⟩) (fun j => tmr ⟨j.val, by omega⟩)
                   (fun j i => g (⟨j.val, by omega⟩, i)) (fun j => pmr ⟨j.val, by omega⟩) ∧
                 (∀ seg ∈ segs, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
              then (1 : ℚ) else 0)))))))) =
      avgPi (Fin 17 × Fin q) (Fin 8) fun g =>
        (if ∀ a : Fin m, Hit3Grid g (r a) (hr a) (wi a) (blk a) (lf a) then (1 : ℚ) else 0) *
        (avgPi (Fin 17) (Fin 8) fun td => avgPi Unit (Fin 4) fun tx =>
          avgPi (Fin 16) (Fin 40) fun tmr => avgPi Unit (Fin 60) fun ttr =>
            avgPi (Fin q) (Fin 4) fun px => avgPi (Fin 16) (Fin q → Fin 40) fun pmr =>
              avgPi (Fin q) (Fin 60) fun ptr =>
                if topSliceOk nt hnt (fun j => td ⟨j.val, by omega⟩) (fun j => tmr ⟨j.val, by omega⟩)
                     (fun j i => g (⟨j.val, by omega⟩, i)) (fun j => pmr ⟨j.val, by omega⟩) ∧
                   (∀ seg ∈ segs, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
                then (1 : ℚ) else 0) := by
    simp_rw [avgPi_comm Unit (Fin 60) (Fin 17 × Fin q) (Fin 8)]
    simp_rw [avgPi_comm (Fin 16) (Fin 40) (Fin 17 × Fin q) (Fin 8)]
    simp_rw [avgPi_comm Unit (Fin 4) (Fin 17 × Fin q) (Fin 8)]
    rw [avgPi_comm (Fin 17) (Fin 8) (Fin 17 × Fin q) (Fin 8)]
    refine avgPi_congr fun g => ?_
    have hpt : ∀ td tx tmr ttr px pmr ptr,
        (if (∀ a : Fin m, Hit3Grid g (r a) (hr a) (wi a) (blk a) (lf a)) ∧
            topSliceOk nt hnt (fun j => td ⟨j.val, by omega⟩) (fun j => tmr ⟨j.val, by omega⟩)
              (fun j i => g (⟨j.val, by omega⟩, i)) (fun j => pmr ⟨j.val, by omega⟩) ∧
            (∀ seg ∈ segs, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
         then (1 : ℚ) else 0) =
        (if ∀ a : Fin m, Hit3Grid g (r a) (hr a) (wi a) (blk a) (lf a) then (1 : ℚ) else 0) *
        (if topSliceOk nt hnt (fun j => td ⟨j.val, by omega⟩) (fun j => tmr ⟨j.val, by omega⟩)
              (fun j i => g (⟨j.val, by omega⟩, i)) (fun j => pmr ⟨j.val, by omega⟩) ∧
            (∀ seg ∈ segs, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
         then (1 : ℚ) else 0) := fun _ _ _ _ _ _ _ => ind_and_mul _ _
    simp_rw [hpt, avgPi_mul_left]
  rw [hcomm_g]; clear hcomm_g
  obtain ⟨gW0, hgW0, hpin⟩ := avgPi_grid_pin_bars r hr wi blk lf hdisj _
  rw [hpin, mul_assoc]; clear hpin
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- Now we have a fixed `gW0` on `P_W`, and average over `gC : (univ \ P_W) → Fin 8` + `(td, tx, tmr, ttr, px, pmr, ptr)`!
  -- Commute `tx` outermost (all bounds are uniform in `tx`!).
  rw [avgPi_comm ↥(Finset.univ \ P_W) (Fin 8) (Fin 17) (Fin 8)]
  simp_rw [avgPi_comm ↥(Finset.univ \ P_W) (Fin 8) Unit (Fin 4)]
  rw [avgPi_comm (Fin 17) (Fin 8) Unit (Fin 4)]
  suffices htx : ∀ tx : Unit → Fin 4,
      (avgPi (Fin 17) (Fin 8) fun td =>
        avgPi ↥(Finset.univ \ P_W) (Fin 8) fun gC =>
          avgPi (Fin 16) (Fin 40) fun tmr => avgPi Unit (Fin 60) fun ttr =>
            avgPi (Fin q) (Fin 4) fun px => avgPi (Fin 16) (Fin q → Fin 40) fun pmr =>
              avgPi (Fin q) (Fin 60) fun ptr =>
                let g : Fin 17 × Fin q → Fin 8 := fun ki =>
                  if h : ki ∈ P_W then gW0 ⟨ki, h⟩ else gC ⟨ki, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
                if topSliceOk nt hnt (fun j => td ⟨j.val, by omega⟩) (fun j => tmr ⟨j.val, by omega⟩)
                     (fun j i => g (⟨j.val, by omega⟩, i)) (fun j => pmr ⟨j.val, by omega⟩) ∧
                   (∀ seg ∈ segs, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
                then (1 : ℚ) else 0) ≤
      exactTop1D q nt * (segs.map (GridSeg.bound q)).prod by
    exact (avgPi_mono htx).trans_eq (avgPi_const _ _ _)
  intro tx
  -- Step 2: Peel off `topSliceOk nt` using disjoint sets `(S_topR, S_topC)` vs remaining `segs`!
  -- Actually, prove by induction on `segs` that for ANY fixed `td` outside `⋃ seg.tdDigits`,
  -- the remaining segments factor cleanly, and THEN peel `topSliceOk nt` first!
  -- Let's peel `topSliceOk nt` first:
  -- Top uses `S_topR = {s | s < nt}`, `S_topC = {x ∈ univ \ P_W | x.1.1 ≤ nt}` (empty if `nt = 0`).
  -- All `segs` use `S_segsR = ⋃ seg.ranks`, `S_segsC = {x ∈ univ \ P_W | ∃ seg ∈ segs, x.1 ∈ seg.cells q}`, `S_segsTd = ⋃ seg.tdDigits`!
  -- Notice `S_topR` is disjoint from `S_segsR`, `S_topC` is disjoint from `S_segsC`!
  let S_topR : Finset (Fin 16) := Finset.univ.filter fun s => s.val < nt
  let S_topC : Finset ↥(Finset.univ \ P_W) :=
    if nt = 0 then ∅ else Finset.univ.filter fun x => x.1.1.val ≤ nt
  let S_segsR : Finset (Fin 16) := segs.foldr (fun seg acc => seg.ranks ∪ acc) ∅
  let S_segsC : Finset ↥(Finset.univ \ P_W) :=
    Finset.univ.filter fun x => ∃ seg ∈ segs, x.1 ∈ seg.cells q
  have htop_disj_R : Disjoint S_topR S_segsR := by
    rw [Finset.disjoint_left]; intro s hs1 hs2
    have hlt := (Finset.mem_filter.mp hs1).2
    have hnt0 : nt ≠ 0 := by omega
    have hmem : ∃ seg ∈ segs, s ∈ seg.ranks := by
      clear htop_segs hseg_disj hseg_leaf hseg_ok
      induction segs with
      | nil => simp [S_segsR] at hs2
      | cons hd tl ih =>
          simp only [S_segsR, List.foldr_cons, Finset.mem_union] at hs2
          rcases hs2 with h | h
          · exact ⟨hd, by simp, h⟩
          · obtain ⟨seg, hsm, hsr⟩ := ih h; exact ⟨seg, by simp [hsm], hsr⟩
    obtain ⟨seg, hsm, hsr⟩ := hmem
    have h1 := (Finset.mem_filter.mp hsr).2.1
    have h2 := htop_segs hnt0 seg hsm
    omega
  have htop_disj_C : Disjoint S_topC S_segsC := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    by_cases hnt0 : nt = 0
    · simp [S_topC, hnt0] at hx1
    · simp only [S_topC, hnt0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hx1
      obtain ⟨seg, hsm, hsc⟩ := (Finset.mem_filter.mp hx2).2
      have h1 := (Finset.mem_filter.mp hsc).2.1
      have h2 := htop_segs hnt0 seg hsm
      omega
  -- Check that every `(k, i)` with `k ≤ nt` is NOT in `P_W` (when `nt ≠ 0`)!
  have htop_not_PW : ∀ (hnt0 : nt ≠ 0) (j : Fin (nt + 1)) (i : Fin q),
      (⟨j.val, by omega⟩, i) ∉ P_W := by
    intro hnt0 j i hm
    obtain ⟨a, _, hb⟩ := Finset.mem_biUnion.mp hm
    simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hb
    have hba := htop_bars hnt0 a
    rcases hb with ⟨ek, _⟩ | ⟨ek, _⟩ | ⟨ek, _⟩ <;> (have hv := congrArg Fin.val ek; dsimp at hv; omega)
  -- For EVERY fixed `td : Fin 17 → Fin 8`, factor `top` out of `(gC, tmr, ttr, px, pmr, ptr)` via `avgPi_prod`!
  have hpeel_top : ∀ td : Fin 17 → Fin 8,
      (avgPi ↥(Finset.univ \ P_W) (Fin 8) fun gC =>
        avgPi (Fin 16) (Fin 40) fun tmr => avgPi Unit (Fin 60) fun ttr =>
          avgPi (Fin q) (Fin 4) fun px => avgPi (Fin 16) (Fin q → Fin 40) fun pmr =>
            avgPi (Fin q) (Fin 60) fun ptr =>
              let g : Fin 17 × Fin q → Fin 8 := fun ki =>
                if h : ki ∈ P_W then gW0 ⟨ki, h⟩ else gC ⟨ki, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
              if topSliceOk nt hnt (fun j => td ⟨j.val, by omega⟩) (fun j => tmr ⟨j.val, by omega⟩)
                   (fun j i => g (⟨j.val, by omega⟩, i)) (fun j => pmr ⟨j.val, by omega⟩) ∧
                 (∀ seg ∈ segs, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
              then (1 : ℚ) else 0) ≤
      exactTop1D q nt *
      (avgPi ↥(Finset.univ \ P_W) (Fin 8) fun gC =>
        avgPi (Fin 16) (Fin 40) fun tmr => avgPi Unit (Fin 60) fun ttr =>
          avgPi (Fin q) (Fin 4) fun px => avgPi (Fin 16) (Fin q → Fin 40) fun pmr =>
            avgPi (Fin q) (Fin 60) fun ptr =>
              let g : Fin 17 × Fin q → Fin 8 := fun ki =>
                if h : ki ∈ P_W then gW0 ⟨ki, h⟩ else gC ⟨ki, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
              if ∀ seg ∈ segs, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr
              then (1 : ℚ) else 0) := by
    intro td
    -- Define `fTop` on `(S_topC, S_topR, S_topR)` and `fSegs` on `(S_segsC, S_segsR, ttr, px, S_segsR, ptr)`!
    let fTop : (S_topC → Fin 8) → (S_topR → Fin 40) → (S_topR → Fin q → Fin 40) → ℚ :=
      fun gT tmrT pmrT =>
        if h0 : nt = 0 then 1
        else if topSliceOk nt hnt (fun j => td ⟨j.val, by omega⟩)
            (fun j => tmrT ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩⟩)
            (fun j i => gT ⟨⟨(⟨j.val, by omega⟩, i), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, htop_not_PW h0 j i⟩⟩,
              by simp [S_topC, h0]; omega⟩)
            (fun j => pmrT ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩⟩)
        then 1 else 0
    let fSegs : (S_segsC → Fin 8) → (S_segsR → Fin 40) → (Unit → Fin 60) → (Fin q → Fin 4) →
        (S_segsR → Fin q → Fin 40) → (Fin q → Fin 60) → ℚ :=
      fun gS tmrS ttr px pmrS ptr =>
        let g : Fin 17 × Fin q → Fin 8 := fun ki =>
          if h : ki ∈ P_W then gW0 ⟨ki, h⟩
          else if h2 : ⟨ki, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ ∈ S_segsC then gS ⟨_, h2⟩ else 0
        let tmr : Fin 16 → Fin 40 := fun s => if h : s ∈ S_segsR then tmrS ⟨s, h⟩ else 0
        let pmr : Fin 16 → Fin q → Fin 40 := fun s => if h : s ∈ S_segsR then pmrS ⟨s, h⟩ else fun _ => 0
        if ∀ seg ∈ segs, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr
        then 1 else 0
    have hmem_S_segsR : ∀ seg ∈ segs, ∀ s ∈ seg.ranks, s ∈ S_segsR := by
      intro seg hsm s hsr
      clear htop_segs hseg_disj hseg_leaf hseg_ok htop_disj_R htop_disj_C
      induction segs with
      | nil => simp at hsm
      | cons hd tl ih =>
          simp only [List.mem_cons] at hsm
          simp only [S_segsR, List.foldr_cons, Finset.mem_union]
          rcases hsm with rfl | htl
          · exact Or.inl hsr
          · exact Or.inr (ih htl)
    have hseg_dep : ∀ (gC : ↥(Finset.univ \ P_W) → Fin 8) (tmr : Fin 16 → Fin 40) (ttr : Unit → Fin 60)
        (px : Fin q → Fin 4) (pmr : Fin 16 → Fin q → Fin 40) (ptr : Fin q → Fin 60),
        (if ∀ seg ∈ segs, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr
            (fun ki => if h : ki ∈ P_W then gW0 ⟨ki, h⟩ else gC ⟨ki, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) px pmr ptr
         then (1 : ℚ) else 0) =
        fSegs (fun x => gC x.1) (fun s => tmr s.1) ttr px (fun s => pmr s.1) ptr := by
      intro gC tmr ttr px pmr ptr
      dsimp only [fSegs]
      refine if_congr (forall₂_congr fun seg hsm => ?_) rfl rfl
      -- Both `g` and `tmr`/`pmr` agree on `seg.cells q` and `seg.ranks`!
      have hg_ag : ∀ (k : Fin 17) (i : Fin q), seg.s0 - 2 ≤ k.val → k.val ≤ seg.s0 + seg.kMid →
          (if h : (k, i) ∈ P_W then gW0 ⟨_, h⟩ else gC ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) =
          (if h : (k, i) ∈ P_W then gW0 ⟨_, h⟩ else if h2 : ⟨(k, i), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ ∈ S_segsC then gC ⟨(k, i), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ else 0) := by
        intro k i h1 h2
        by_cases hP : (k, i) ∈ P_W
        · rw [dif_pos hP, dif_pos hP]
        · have hm : ⟨(k, i), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hP⟩⟩ ∈ S_segsC :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, seg, hsm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
          rw [dif_neg hP, dif_neg hP, dif_pos hm]
      have hr_ag : ∀ j : Fin seg.kMid,
          tmr ⟨seg.s0 + j.val, by have := seg.hsk; omega⟩ =
          (if h : ⟨seg.s0 + j.val, by have := seg.hsk; omega⟩ ∈ S_segsR then tmr ⟨seg.s0 + j.val, by have := seg.hsk; omega⟩ else 0) := fun j =>
        by rw [dif_pos (hmem_S_segsR seg hsm ⟨seg.s0 + j.val, by have := seg.hsk; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩))]
      have hp_ag : ∀ j : Fin seg.kMid,
          pmr ⟨seg.s0 + j.val, by have := seg.hsk; omega⟩ =
          (if h : ⟨seg.s0 + j.val, by have := seg.hsk; omega⟩ ∈ S_segsR then pmr ⟨seg.s0 + j.val, by have := seg.hsk; omega⟩ else fun _ => 0) := fun j =>
        by rw [dif_pos (hmem_S_segsR seg hsm ⟨seg.s0 + j.val, by have := seg.hsk; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩))]
      unfold segSliceGridOk
      have h0 : ∀ i, (if h : (⟨seg.s0 - 2, by have := seg.hs2; have := seg.hsk; omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩ else gC ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) =
          (if h : (⟨seg.s0 - 2, by have := seg.hs2; have := seg.hsk; omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩ else if h2 : ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ ∈ S_segsC then gC _ else 0) :=
        fun i => hg_ag _ i (by dsimp; omega) (by dsimp; omega)
      have h1 : ∀ i, (if h : (⟨seg.s0 - 1, by have := seg.hs2; have := seg.hsk; omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩ else gC ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) =
          (if h : (⟨seg.s0 - 1, by have := seg.hs2; have := seg.hsk; omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩ else if h2 : ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ ∈ S_segsC then gC _ else 0) :=
        fun i => hg_ag _ i (by dsimp; omega) (by dsimp; omega)
      have h2 : ∀ i, (if h : (⟨seg.s0, by have := seg.hsk; omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩ else gC ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) =
          (if h : (⟨seg.s0, by have := seg.hsk; omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩ else if h2 : ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ ∈ S_segsC then gC _ else 0) :=
        fun i => hg_ag _ i (by dsimp; omega) (by dsimp; omega)
      have h3 : ∀ (j : Fin seg.kMid) i,
          (if h : (⟨seg.s0 + 1 + j.val, by have := seg.hsk; omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩ else gC ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) =
          (if h : (⟨seg.s0 + 1 + j.val, by have := seg.hsk; omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩ else if h2 : ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ ∈ S_segsC then gC _ else 0) :=
        fun j i => hg_ag _ i (by dsimp; omega) (by dsimp; omega)
      simp only [← h0, ← h1, ← h2, ← h3, ← hr_ag, ← hp_ag]
    have hpt : ∀ (gC : ↥(Finset.univ \ P_W) → Fin 8) (tmr : Fin 16 → Fin 40) (ttr : Unit → Fin 60) (px : Fin q → Fin 4) (pmr : Fin 16 → Fin q → Fin 40) (ptr : Fin q → Fin 60),
        (if topSliceOk nt hnt (fun j => td ⟨j.val, by omega⟩) (fun j => tmr ⟨j.val, by omega⟩)
              (fun j i => (if h : (⟨j.val, by omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩ else gC ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩))
              (fun j => pmr ⟨j.val, by omega⟩) ∧
            (∀ seg ∈ segs, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr
              (fun ki => if h : ki ∈ P_W then gW0 ⟨ki, h⟩ else gC ⟨ki, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) px pmr ptr)
         then (1 : ℚ) else 0) =
        fTop (fun x => gC x.1) (fun s => tmr s.1) (fun s => pmr s.1) *
        fSegs (fun x => gC x.1) (fun s => tmr s.1) ttr px (fun s => pmr s.1) ptr := by
      intro gC tmr ttr px pmr ptr
      rw [← hseg_dep gC tmr ttr px pmr ptr]
      dsimp only [fTop]
      by_cases h0 : nt = 0
      · simp only [h0, ↓reduceDIte, one_mul]
        subst h0
        simp [topSliceOk]
      · simp only [h0, ↓reduceDIte]
        have htop_eq : (fun j i => if h : (⟨j.val, by omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩ else gC ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) =
            fun j i => gC ⟨(⟨j.val, by omega⟩, i), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, htop_not_PW h0 j i⟩⟩ := by
          funext j i; rw [dif_neg (htop_not_PW h0 j i)]
        rw [htop_eq]
        exact ind_and_mul _ _
    simp_rw [hpt]
    simp_rw [avgPi_mul_left (Fin q) (Fin 60)]
    have hstep1 : ∀ (gC : ↥(Finset.univ \ P_W) → Fin 8) (tmr : Fin 16 → Fin 40) (ttr : Unit → Fin 60) (px : Fin q → Fin 4),
        (avgPi (Fin 16) (Fin q → Fin 40) fun pmr =>
          fTop (fun x => gC x.1) (fun s => tmr s.1) (fun s => pmr s.1) *
          avgPi (Fin q) (Fin 60) (fun ptr => fSegs (fun x => gC x.1) (fun s => tmr s.1) ttr px (fun s => pmr s.1) ptr)) =
        (avgPi S_topR (Fin q → Fin 40) fun pmrT => fTop (fun x => gC x.1) (fun s => tmr s.1) pmrT) *
        (avgPi S_segsR (Fin q → Fin 40) fun pmrS => avgPi (Fin q) (Fin 60) fun ptr => fSegs (fun x => gC x.1) (fun s => tmr s.1) ttr px pmrS ptr) :=
      fun gC tmr ttr px =>
        avgPi_prod htop_disj_R (fun pmrT => fTop (fun x => gC x.1) (fun s => tmr s.1) pmrT)
          (fun pmrS => avgPi (Fin q) (Fin 60) fun ptr => fSegs (fun x => gC x.1) (fun s => tmr s.1) ttr px pmrS ptr)
    simp_rw [hstep1, avgPi_mul_left (Fin q) (Fin 4), avgPi_mul_left Unit (Fin 60)]
    have hstep2 : ∀ (gC : ↥(Finset.univ \ P_W) → Fin 8),
        (avgPi (Fin 16) (Fin 40) fun tmr =>
          (avgPi S_topR (Fin q → Fin 40) fun pmrT => fTop (fun x => gC x.1) (fun s => tmr s.1) pmrT) *
          (avgPi Unit (Fin 60) fun ttr => avgPi (Fin q) (Fin 4) fun px =>
            avgPi S_segsR (Fin q → Fin 40) fun pmrS => avgPi (Fin q) (Fin 60) fun ptr =>
              fSegs (fun x => gC x.1) (fun s => tmr s.1) ttr px pmrS ptr)) =
        (avgPi S_topR (Fin 40) fun tmrT => avgPi S_topR (Fin q → Fin 40) fun pmrT => fTop (fun x => gC x.1) tmrT pmrT) *
        (avgPi S_segsR (Fin 40) fun tmrS => avgPi Unit (Fin 60) fun ttr => avgPi (Fin q) (Fin 4) fun px =>
          avgPi S_segsR (Fin q → Fin 40) fun pmrS => avgPi (Fin q) (Fin 60) fun ptr =>
            fSegs (fun x => gC x.1) tmrS ttr px pmrS ptr) :=
      fun gC =>
        avgPi_prod htop_disj_R
          (fun tmrT => avgPi S_topR (Fin q → Fin 40) fun pmrT => fTop (fun x => gC x.1) tmrT pmrT)
          (fun tmrS => avgPi Unit (Fin 60) fun ttr => avgPi (Fin q) (Fin 4) fun px =>
            avgPi S_segsR (Fin q → Fin 40) fun pmrS => avgPi (Fin q) (Fin 60) fun ptr =>
              fSegs (fun x => gC x.1) tmrS ttr px pmrS ptr)
    simp_rw [hstep2]
    rw [avgPi_prod htop_disj_C
      (fun gT => avgPi S_topR (Fin 40) fun tmrT => avgPi S_topR (Fin q → Fin 40) fun pmrT => fTop gT tmrT pmrT)
      (fun gS => avgPi S_segsR (Fin 40) fun tmrS => avgPi Unit (Fin 60) fun ttr => avgPi (Fin q) (Fin 4) fun px =>
        avgPi S_segsR (Fin q → Fin 40) fun pmrS => avgPi (Fin q) (Fin 60) fun ptr => fSegs gS tmrS ttr px pmrS ptr)]
    -- Re-expand `fSegs` back to full `(univ \ P_W, Fin 16, Fin 16)` via `avgPi_restrict` and bound `fTop ≤ exactTop1D q nt`!
    have hsegs_eq :
        (avgPi S_segsC (Fin 8) fun gS => avgPi S_segsR (Fin 40) fun tmrS =>
          avgPi Unit (Fin 60) fun ttr => avgPi (Fin q) (Fin 4) fun px =>
            avgPi S_segsR (Fin q → Fin 40) fun pmrS => avgPi (Fin q) (Fin 60) fun ptr =>
              fSegs gS tmrS ttr px pmrS ptr) =
        avgPi ↥(Finset.univ \ P_W) (Fin 8) fun gC => avgPi (Fin 16) (Fin 40) fun tmr =>
          avgPi Unit (Fin 60) fun ttr => avgPi (Fin q) (Fin 4) fun px =>
            avgPi (Fin 16) (Fin q → Fin 40) fun pmr => avgPi (Fin q) (Fin 60) fun ptr =>
              if ∀ seg ∈ segs, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr
                (fun ki => if h : ki ∈ P_W then gW0 ⟨ki, h⟩ else gC ⟨ki, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) px pmr ptr
              then (1 : ℚ) else 0 := by
      simp_rw [hseg_dep]
      rw [← avgPi_restrict S_segsC]
      refine avgPi_congr fun gC => ?_
      rw [← avgPi_restrict S_segsR]
      refine avgPi_congr fun tmr => avgPi_congr fun ttr => avgPi_congr fun px => ?_
      rw [← avgPi_restrict S_segsR]
    rw [hsegs_eq]
    refine mul_le_mul_of_nonneg_right ?_ (avgPi_nonneg fun _ => avgPi_nonneg fun _ => avgPi_nonneg fun _ =>
      avgPi_nonneg fun _ => avgPi_nonneg fun _ => avgPi_nonneg fun _ => by split_ifs <;> norm_num)
    -- Bound `avg(fTop) ≤ exactTop1D q nt` via `avg_topSliceOk_le_exactTop1D`!
    by_cases h0 : nt = 0
    · have hf1 : ∀ a b c, fTop a b c = 1 := fun a b c => by simp [fTop, h0]
      simp_rw [hf1, avgPi_const]; simp [h0, exactTop1D]
    · let eR : Fin nt ≃ S_topR :=
        { toFun := fun j => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩⟩
          invFun := fun s => ⟨s.1.val, (Finset.mem_filter.mp s.2).2⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      let eC : (Fin (nt + 1) × Fin q) ≃ S_topC :=
        { toFun := fun ji => ⟨⟨(⟨ji.1.val, by omega⟩, ji.2), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, htop_not_PW h0 ji.1 ji.2⟩⟩,
            by simp [S_topC, h0]; omega⟩
          invFun := fun x => (⟨x.1.1.1.val, by have hx := x.2; simp only [S_topC, h0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hx; omega⟩, x.1.1.2)
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [avgPi_reind eC]
      simp_rw [avgPi_reind eR]
      rw [avgPi_comm (Fin (nt + 1) × Fin q) (Fin 8) (Fin nt) (Fin 40)]
      have hconv :
          (avgPi (Fin nt) (Fin 40) fun tmrT => avgPi (Fin (nt + 1) × Fin q) (Fin 8) fun gT =>
            avgPi (Fin nt) (Fin q → Fin 40) fun pmrT =>
              fTop (fun x => gT (eC.symm x)) (fun s => tmrT (eR.symm s)) (fun s => pmrT (eR.symm s))) =
          ((40 : ℚ) ^ nt * (8 : ℚ) ^ ((nt + 1) * q) * (40 : ℚ) ^ (nt * q))⁻¹ *
            (∑ tmrT : Fin nt → Fin 40, ∑ pdT : Fin (nt + 1) → Fin q → Fin 8, ∑ pmrT : Fin nt → Fin q → Fin 40,
              if topSliceOk nt hnt (fun j => td ⟨j.val, by omega⟩) tmrT pdT pmrT then (1 : ℚ) else 0) := by
        simp_rw [avgPi_eq_sum]
        simp_rw [← Finset.mul_sum]
        simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_prod, Nat.cast_pow, Nat.cast_ofNat]
        rw [← pow_mul, show q * nt = nt * q by ring, ← mul_assoc, ← mul_assoc, ← mul_inv, ← mul_inv]
        congr 1
        refine Finset.sum_congr rfl fun tmrT _ => ?_
        let eUC : (Fin (nt + 1) → Fin q → Fin 8) ≃ (Fin (nt + 1) × Fin q → Fin 8) :=
          { toFun := fun f p => f p.1 p.2, invFun := fun g j i => g (j, i), left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [← Equiv.sum_comp eUC]
        refine Finset.sum_congr rfl fun pdT _ => Finset.sum_congr rfl fun pmrT _ => ?_
        simp only [fTop, h0, ↓reduceDIte, eC, eR, eUC, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      rw [hconv]
      exact avg_topSliceOk_le_exactTop1D nt hnt (fun j => td ⟨j.val, by omega⟩)
  refine (avgPi_mono hpeel_top).trans ?_
  rw [avgPi_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ (exactTop1D_nonneg q nt)
  -- Step 3: Prove the pure-`segs` product bound by induction on `segs`!
  clear htop_bars htop_segs htop_disj_R htop_disj_C htop_not_PW hpeel_top hnt nt S_topR S_topC S_segsR S_segsC
  induction segs with
  | nil =>
      simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, ↓reduceIte, avgPi_const, List.map_nil, List.prod_nil, le_refl]
  | cons seg tl ih =>
      have htl_disj : tl.Pairwise fun s1 s2 => s1.s0 + s1.kMid + 3 ≤ s2.s0 := (List.pairwise_cons.mp hseg_disj).2
      have hseg_lt_tl : ∀ seg' ∈ tl, seg.s0 + seg.kMid + 3 ≤ seg'.s0 := (List.pairwise_cons.mp hseg_disj).1
      have htl_leaf : ∀ seg' ∈ tl, seg'.hasLeaf = true → ∀ seg'' ∈ tl, seg'' ≠ seg' → seg''.hasLeaf = false :=
        fun s1 h1 hl s2 h2 hne => hseg_leaf s1 (by simp [h1]) hl s2 (by simp [h2]) hne
      have htl_ok : ∀ seg' ∈ tl, seg'.okForBars r blk := fun s h => hseg_ok s (by simp [h])
      have hseg_ok0 : seg.okForBars r blk := hseg_ok seg (by simp)
      -- Disjoint sets for `seg` vs `tl` across `td`, `univ \ P_W`, `tmr`, `pmr`, AND `(ttr, px, ptr)`!
      let S_tlC : Finset ↥(Finset.univ \ P_W) := Finset.univ.filter fun x => ∃ seg' ∈ tl, x.1 ∈ seg'.cells q
      let S_segC : Finset ↥(Finset.univ \ P_W) := Finset.univ.filter fun x => x.1 ∈ seg.cells q
      let S_tlR : Finset (Fin 16) := tl.foldr (fun seg' acc => seg'.ranks ∪ acc) ∅
      let S_tlTd : Finset (Fin 17) := Finset.univ.filter fun k => ∃ seg' ∈ tl, k ∈ seg'.digits
      have hdC : Disjoint S_segC S_tlC := Finset.disjoint_left.mpr fun x h1 h2 => by
        have a := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).2).2
        obtain ⟨seg', hsm, hsc⟩ := (Finset.mem_filter.mp h2).2
        have b := (Finset.mem_filter.mp hsc).2
        have hlt := hseg_lt_tl seg' hsm
        omega
      have hdR : Disjoint seg.ranks S_tlR := Finset.disjoint_left.mpr fun s h1 h2 => by
        have a := (Finset.mem_filter.mp h1).2
        have hmem : ∃ seg' ∈ tl, s ∈ seg'.ranks := by
          clear hdC hseg_lt_tl htl_disj htl_leaf htl_ok hseg_leaf hseg_ok hseg_disj ih
          induction tl with
          | nil => simp [S_tlR] at h2
          | cons hd tl' iht =>
              simp only [S_tlR, List.foldr_cons, Finset.mem_union] at h2
              rcases h2 with h | h
              · exact ⟨hd, by simp, h⟩
              · obtain ⟨seg', hsm, hsr⟩ := iht h; exact ⟨seg', by simp [hsm], hsr⟩
        obtain ⟨seg', hsm, hsr⟩ := hmem
        have b := (Finset.mem_filter.mp hsr).2
        have hlt := hseg_lt_tl seg' hsm
        omega
      have hdTd : Disjoint seg.tdDigits S_tlTd := Finset.disjoint_left.mpr fun k h1 h2 => by
        obtain ⟨seg', hsm, hsd⟩ := (Finset.mem_filter.mp h2).2
        have b := (Finset.mem_filter.mp hsd).2
        have hlt := hseg_lt_tl seg' hsm
        unfold GridSeg.tdDigits at h1
        cases hiso : seg.isoBlk with
        | none => simp [hiso] at h1
        | some _ =>
            simp only [hiso, Finset.mem_insert, Finset.mem_singleton] at h1
            rcases h1 with rfl | rfl <;> (dsimp at b; omega)
      -- Split `td` on `seg.tdDigits`, `gC` on `S_segC`, `tmr`/`pmr` on `seg.ranks`!
      -- Notice:
      --   * `segSliceGridOk seg` depends ONLY on `(td|_{seg.digits}, gC|_{S_segC}, tmr|_{seg.ranks}, pmr|_{seg.ranks})` (+ `(ttr,px,ptr)` if `seg.hasLeaf`)!
      --   * `tl` depends ONLY on `(td|_{S_tlTd}, gC|_{S_tlC}, tmr|_{S_tlR}, pmr|_{S_tlR})` (+ `(ttr,px,ptr)` if `¬ seg.hasLeaf`!)
      --   * Since `seg.tdDigits ⊆ seg.digits` is DISJOINT from `S_tlTd`, splitting `td` on `seg.tdDigits` fixes `td0` on `univ \ seg.tdDigits`,
      --     then inside fixed `td0` (`tl` does NOT see `tdS` at all!), `avgPi_prod` factors `seg` × `tl` cleanly!
      rw [avgPi_split seg.tdDigits]
      rw [avgPi_comm seg.tdDigits (Fin 8) ↥(Finset.univ \ seg.tdDigits) (Fin 8)]
      -- Now `tdC : (univ \ seg.tdDigits) → Fin 8` is outermost! For each fixed `tdC`:
      have hstep_tdC : ∀ tdC : ↥(Finset.univ \ seg.tdDigits) → Fin 8,
          let td0 : Fin 17 → Fin 8 := fun k => if h : k ∈ seg.tdDigits then 0 else tdC ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
          (avgPi seg.tdDigits (Fin 8) fun tdS =>
            avgPi ↥(Finset.univ \ P_W) (Fin 8) fun gC =>
              avgPi (Fin 16) (Fin 40) fun tmr => avgPi Unit (Fin 60) fun ttr =>
                avgPi (Fin q) (Fin 4) fun px => avgPi (Fin 16) (Fin q → Fin 40) fun pmr =>
                  avgPi (Fin q) (Fin 60) fun ptr =>
                    let td : Fin 17 → Fin 8 := fun k => if h : k ∈ seg.tdDigits then tdS ⟨k, h⟩ else tdC ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
                    let g : Fin 17 × Fin q → Fin 8 := fun ki => if h : ki ∈ P_W then gW0 ⟨ki, h⟩ else gC ⟨ki, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
                    if ∀ seg' ∈ seg :: tl, segSliceGridOk seg'.s0 seg'.kMid seg'.hasLeaf seg'.hs2 seg'.hsk td tx tmr ttr g px pmr ptr
                    then (1 : ℚ) else 0) ≤
          seg.bound q *
          (avgPi ↥(Finset.univ \ P_W) (Fin 8) fun gC =>
            avgPi (Fin 16) (Fin 40) fun tmr => avgPi Unit (Fin 60) fun ttr =>
              avgPi (Fin q) (Fin 4) fun px => avgPi (Fin 16) (Fin q → Fin 40) fun pmr =>
                avgPi (Fin q) (Fin 60) fun ptr =>
                  let g : Fin 17 × Fin q → Fin 8 := fun ki => if h : ki ∈ P_W then gW0 ⟨ki, h⟩ else gC ⟨ki, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
                  if ∀ seg' ∈ tl, segSliceGridOk seg'.s0 seg'.kMid seg'.hasLeaf seg'.hs2 seg'.hsk td0 tx tmr ttr g px pmr ptr
                  then (1 : ℚ) else 0) := by
        intro tdC
        dsimp only
        let td0 : Fin 17 → Fin 8 := fun k => if h : k ∈ seg.tdDigits then 0 else tdC ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
        -- Notice `tl` does NOT read `tdS` (`hdTd`)!
        have htl_indep_tdS : ∀ (tdS : seg.tdDigits → Fin 8) (tmr : Fin 16 → Fin 40) (ttr : Unit → Fin 60) (g : Fin 17 × Fin q → Fin 8) (px : Fin q → Fin 4) (pmr : Fin 16 → Fin q → Fin 40) (ptr : Fin q → Fin 60),
            (∀ seg' ∈ tl, segSliceGridOk seg'.s0 seg'.kMid seg'.hasLeaf seg'.hs2 seg'.hsk
              (fun k => if h : k ∈ seg.tdDigits then tdS ⟨k, h⟩ else tdC ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) tx tmr ttr g px pmr ptr) ↔
            (∀ seg' ∈ tl, segSliceGridOk seg'.s0 seg'.kMid seg'.hasLeaf seg'.hs2 seg'.hsk td0 tx tmr ttr g px pmr ptr) := by
          intro tdS tmr ttr g px pmr ptr
          refine forall₂_congr fun seg' hsm => ?_
          have hnot : ∀ k : Fin 17, seg'.s0 - 2 ≤ k.val → k.val ≤ seg'.s0 + seg'.kMid → k ∉ seg.tdDigits := fun k h1 h2 hk =>
            Finset.disjoint_left.mp hdTd hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, seg', hsm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩)
          have e0 := hnot ⟨seg'.s0 - 2, by have := seg'.hs2; have := seg'.hsk; omega⟩ (by dsimp; omega) (by dsimp; omega)
          have e1 := hnot ⟨seg'.s0 - 1, by have := seg'.hs2; have := seg'.hsk; omega⟩ (by dsimp; omega) (by dsimp; omega)
          have e2 := hnot ⟨seg'.s0, by have := seg'.hsk; omega⟩ (by dsimp; omega) (by dsimp; omega)
          have e3 : ∀ j : Fin seg'.kMid, ⟨seg'.s0 + 1 + j.val, by have := seg'.hsk; omega⟩ ∉ seg.tdDigits :=
            fun j => hnot _ (by dsimp; omega) (by dsimp; omega)
          unfold segSliceGridOk; simp only [td0, dif_neg e0, dif_neg e1, dif_neg e2, dif_neg (e3 _)]
        -- Also if `seg.hasLeaf = true`, then EVERY `seg' ∈ tl` has `seg'.hasLeaf = false`, so `tl` ignores `(ttr, px, ptr)`!
        -- And if `seg.hasLeaf = false`, then `seg` ignores `(ttr, px, ptr)`!
        have htl_mem_R : ∀ seg' ∈ tl, ∀ s ∈ seg'.ranks, s ∈ S_tlR :=
          fun _ hsm _ hsr => mem_ranks_foldr (f := GridSeg.ranks) hsm hsr
        -- Factor `seg` × `tl` via `avgPi_prod hdC`, `avgPi_prod hdR`!
        let eSegC : ↥(seg.cells q \ P_W) ≃ S_segC :=
          { toFun := fun x => ⟨⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp x.2).2⟩⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp x.2).1⟩⟩
            invFun := fun y => ⟨y.1.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp y.2).2, (Finset.mem_sdiff.mp y.1.2).2⟩⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        let fS : (seg.tdDigits → Fin 8) → (S_segC → Fin 8) → (seg.ranks → Fin 40) → (seg.ranks → Fin q → Fin 40) →
            (Unit → Fin 60) → (Fin q → Fin 4) → (Fin q → Fin 60) → ℚ :=
          fun tdS gS tmrS pmrS ttr px ptr =>
            let td : Fin 17 → Fin 8 := fun k => if h : k ∈ seg.tdDigits then tdS ⟨k, h⟩ else td0 k
            let g : Fin 17 × Fin q → Fin 8 := fun ki =>
              if h : ki ∈ P_W then gW0 ⟨ki, h⟩
              else if h2 : ⟨ki, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ ∈ S_segC then gS ⟨_, h2⟩ else 0
            let tmr : Fin 16 → Fin 40 := fun s => if h : s ∈ seg.ranks then tmrS ⟨s, h⟩ else 0
            let pmr : Fin 16 → Fin q → Fin 40 := fun s => if h : s ∈ seg.ranks then pmrS ⟨s, h⟩ else fun _ => 0
            if segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr then 1 else 0
        let fT : (S_tlC → Fin 8) → (S_tlR → Fin 40) → (S_tlR → Fin q → Fin 40) →
            (Unit → Fin 60) → (Fin q → Fin 4) → (Fin q → Fin 60) → ℚ :=
          fun gT tmrT pmrT ttr px ptr =>
            let g : Fin 17 × Fin q → Fin 8 := fun ki =>
              if h : ki ∈ P_W then gW0 ⟨ki, h⟩
              else if h2 : ⟨ki, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ ∈ S_tlC then gT ⟨_, h2⟩ else 0
            let tmr : Fin 16 → Fin 40 := fun s => if h : s ∈ S_tlR then tmrT ⟨s, h⟩ else 0
            let pmr : Fin 16 → Fin q → Fin 40 := fun s => if h : s ∈ S_tlR then pmrT ⟨s, h⟩ else fun _ => 0
            if ∀ seg' ∈ tl, segSliceGridOk seg'.s0 seg'.kMid seg'.hasLeaf seg'.hs2 seg'.hsk td0 tx tmr ttr g px pmr ptr
            then 1 else 0
        have hdrop_false : ∀ (k : Nat) (td' : Fin k → Fin 8) (tx' : Fin 4) (tmr' : Fin k → Fin 40) (ttr' : Fin 60)
            (A B C D : Finset (Fin q)) (pd' : Fin k → Fin q → Fin 8) (px' : Fin q → Fin 4)
            (pmr' : Fin k → Fin q → Fin 40) (ptr' : Fin q → Fin 60),
            sliceDirectOk false k td' tx' tmr' ttr' A B C D pd' px' pmr' ptr' ↔
            sliceDirectOk false k td' tx' tmr' 0 A B C D pd' (fun _ => 0) pmr' (fun _ => 0) := by
          intro k; induction k with
          | zero => intros; rfl
          | succ k' ihk => intro td' tx' tmr' ttr' A B C D pd' px' pmr' ptr'; unfold sliceDirectOk; exact and_congr_right fun _ => ihk _ _ _ _ _ _ _ _ _ _ _ _
        have hseg_dep1 : ∀ (tdS : seg.tdDigits → Fin 8) (gC : ↥(Finset.univ \ P_W) → Fin 8) (tmr : Fin 16 → Fin 40) (ttr : Unit → Fin 60) (px : Fin q → Fin 4) (pmr : Fin 16 → Fin q → Fin 40) (ptr : Fin q → Fin 60),
            (if segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk
                (fun k => if h : k ∈ seg.tdDigits then tdS ⟨k, h⟩ else tdC ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) tx tmr ttr
                (fun ki => if h : ki ∈ P_W then gW0 ⟨ki, h⟩ else gC ⟨ki, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) px pmr ptr
             then (1 : ℚ) else 0) =
            fS tdS (fun x => gC x.1) (fun s => tmr s.1) (fun s => pmr s.1) ttr px ptr := by
          intro tdS gC tmr ttr px pmr ptr
          dsimp only [fS, segSliceGridOk]
          refine if_congr ?_ rfl rfl
          have htd_ag : ∀ k : Fin 17,
              (if h : k ∈ seg.tdDigits then tdS ⟨k, h⟩ else tdC ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) =
              (if h : k ∈ seg.tdDigits then tdS ⟨k, h⟩ else td0 k) := fun k => by
            by_cases hk : k ∈ seg.tdDigits <;> simp [td0, hk]
          have hg_ag : ∀ (k : Fin 17) (i : Fin q), seg.s0 - 2 ≤ k.val → k.val ≤ seg.s0 + seg.kMid →
              (if h : (k, i) ∈ P_W then gW0 ⟨_, h⟩ else gC ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) =
              (if h : (k, i) ∈ P_W then gW0 ⟨_, h⟩ else if h2 : ⟨(k, i), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ ∈ S_segC then gC ⟨(k, i), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ else 0) := by
            intro k i h1 h2; by_cases hP : (k, i) ∈ P_W
            · rw [dif_pos hP, dif_pos hP]
            · have hm : ⟨(k, i), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hP⟩⟩ ∈ S_segC :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
              rw [dif_neg hP, dif_neg hP, dif_pos hm]
          have hr_ag : ∀ j : Fin seg.kMid,
              tmr ⟨seg.s0 + j.val, by have := seg.hsk; omega⟩ =
              (if h : ⟨seg.s0 + j.val, by have := seg.hsk; omega⟩ ∈ seg.ranks then tmr ⟨seg.s0 + j.val, by have := seg.hsk; omega⟩ else 0) := fun j =>
            by have hm : ⟨seg.s0 + j.val, by have := seg.hsk; omega⟩ ∈ seg.ranks := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩; rw [dif_pos hm]
          have hp_ag : ∀ j : Fin seg.kMid,
              pmr ⟨seg.s0 + j.val, by have := seg.hsk; omega⟩ =
              (if h : ⟨seg.s0 + j.val, by have := seg.hsk; omega⟩ ∈ seg.ranks then pmr ⟨seg.s0 + j.val, by have := seg.hsk; omega⟩ else fun _ => 0) := fun j =>
            by have hm : ⟨seg.s0 + j.val, by have := seg.hsk; omega⟩ ∈ seg.ranks := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩; rw [dif_pos hm]
          have h0 : ∀ i, (if h : (⟨seg.s0 - 2, by have := seg.hs2; have := seg.hsk; omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩ else gC ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) =
              (if h : (⟨seg.s0 - 2, by have := seg.hs2; have := seg.hsk; omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩ else if h2 : ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ ∈ S_segC then gC _ else 0) :=
            fun i => hg_ag _ i (by dsimp; omega) (by dsimp; omega)
          have h1 : ∀ i, (if h : (⟨seg.s0 - 1, by have := seg.hs2; have := seg.hsk; omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩ else gC ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) =
              (if h : (⟨seg.s0 - 1, by have := seg.hs2; have := seg.hsk; omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩ else if h2 : ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ ∈ S_segC then gC _ else 0) :=
            fun i => hg_ag _ i (by dsimp; omega) (by dsimp; omega)
          have h2 : ∀ i, (if h : (⟨seg.s0, by have := seg.hsk; omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩ else gC ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) =
              (if h : (⟨seg.s0, by have := seg.hsk; omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩ else if h2 : ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ ∈ S_segC then gC _ else 0) :=
            fun i => hg_ag _ i (by dsimp; omega) (by dsimp; omega)
          have h3 : ∀ (j : Fin seg.kMid) i,
              (if h : (⟨seg.s0 + 1 + j.val, by have := seg.hsk; omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩ else gC ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) =
              (if h : (⟨seg.s0 + 1 + j.val, by have := seg.hsk; omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩ else if h2 : ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ ∈ S_segC then gC _ else 0) :=
            fun j i => hg_ag _ i (by dsimp; omega) (by dsimp; omega)
          simp only [htd_ag, ← h0, ← h1, ← h2, ← h3, ← hr_ag, ← hp_ag]
        have htl_dep1 : ∀ (gC : ↥(Finset.univ \ P_W) → Fin 8) (tmr : Fin 16 → Fin 40) (ttr : Unit → Fin 60) (px : Fin q → Fin 4) (pmr : Fin 16 → Fin q → Fin 40) (ptr : Fin q → Fin 60),
            (if ∀ seg' ∈ tl, segSliceGridOk seg'.s0 seg'.kMid seg'.hasLeaf seg'.hs2 seg'.hsk td0 tx tmr ttr
                (fun ki => if h : ki ∈ P_W then gW0 ⟨ki, h⟩ else gC ⟨ki, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) px pmr ptr
             then (1 : ℚ) else 0) =
            fT (fun x => gC x.1) (fun s => tmr s.1) (fun s => pmr s.1) ttr px ptr := by
          intro gC tmr ttr px pmr ptr
          dsimp only [fT]
          refine if_congr (forall₂_congr fun seg' hsm => ?_) rfl rfl
          have hg_ag : ∀ (k : Fin 17) (i : Fin q), seg'.s0 - 2 ≤ k.val → k.val ≤ seg'.s0 + seg'.kMid →
              (if h : (k, i) ∈ P_W then gW0 ⟨_, h⟩ else gC ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) =
              (if h : (k, i) ∈ P_W then gW0 ⟨_, h⟩ else if h2 : ⟨(k, i), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ ∈ S_tlC then gC ⟨(k, i), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ else 0) := by
            intro k i h1 h2; by_cases hP : (k, i) ∈ P_W
            · rw [dif_pos hP, dif_pos hP]
            · have hm : ⟨(k, i), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hP⟩⟩ ∈ S_tlC :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, seg', hsm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
              rw [dif_neg hP, dif_neg hP, dif_pos hm]
          have hr_ag : ∀ j : Fin seg'.kMid,
              tmr ⟨seg'.s0 + j.val, by have := seg'.hsk; omega⟩ =
              (if h : ⟨seg'.s0 + j.val, by have := seg'.hsk; omega⟩ ∈ S_tlR then tmr ⟨seg'.s0 + j.val, by have := seg'.hsk; omega⟩ else 0) := fun j =>
            by rw [dif_pos (htl_mem_R seg' hsm ⟨seg'.s0 + j.val, by have := seg'.hsk; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩))]
          have hp_ag : ∀ j : Fin seg'.kMid,
              pmr ⟨seg'.s0 + j.val, by have := seg'.hsk; omega⟩ =
              (if h : ⟨seg'.s0 + j.val, by have := seg'.hsk; omega⟩ ∈ S_tlR then pmr ⟨seg'.s0 + j.val, by have := seg'.hsk; omega⟩ else fun _ => 0) := fun j =>
            by rw [dif_pos (htl_mem_R seg' hsm ⟨seg'.s0 + j.val, by have := seg'.hsk; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩))]
          unfold segSliceGridOk
          have h0 : ∀ i, (if h : (⟨seg'.s0 - 2, by have := seg'.hs2; have := seg'.hsk; omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩ else gC ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) =
              (if h : (⟨seg'.s0 - 2, by have := seg'.hs2; have := seg'.hsk; omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩ else if h2 : ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ ∈ S_tlC then gC _ else 0) :=
            fun i => hg_ag _ i (by dsimp; omega) (by dsimp; omega)
          have h1 : ∀ i, (if h : (⟨seg'.s0 - 1, by have := seg'.hs2; have := seg'.hsk; omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩ else gC ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) =
              (if h : (⟨seg'.s0 - 1, by have := seg'.hs2; have := seg'.hsk; omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩ else if h2 : ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ ∈ S_tlC then gC _ else 0) :=
            fun i => hg_ag _ i (by dsimp; omega) (by dsimp; omega)
          have h2 : ∀ i, (if h : (⟨seg'.s0, by have := seg'.hsk; omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩ else gC ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) =
              (if h : (⟨seg'.s0, by have := seg'.hsk; omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩ else if h2 : ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ ∈ S_tlC then gC _ else 0) :=
            fun i => hg_ag _ i (by dsimp; omega) (by dsimp; omega)
          have h3 : ∀ (j : Fin seg'.kMid) i,
              (if h : (⟨seg'.s0 + 1 + j.val, by have := seg'.hsk; omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩ else gC ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) =
              (if h : (⟨seg'.s0 + 1 + j.val, by have := seg'.hsk; omega⟩, i) ∈ P_W then gW0 ⟨_, h⟩ else if h2 : ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ ∈ S_tlC then gC _ else 0) :=
            fun j i => hg_ag _ i (by dsimp; omega) (by dsimp; omega)
          simp only [← h0, ← h1, ← h2, ← h3, ← hr_ag, ← hp_ag]
        cases hhl : seg.hasLeaf with
          | true =>
              -- `seg.hasLeaf = true` ⇒ every `seg' ∈ tl` has `hasLeaf = false`, so `fT` ignores `(ttr, px, ptr)`!
              have hfT_const : ∀ gT tmrT pmrT ttr px ptr, fT gT tmrT pmrT ttr px ptr = fT gT tmrT pmrT (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
                intro gT tmrT pmrT ttr px ptr
                dsimp only [fT]
                refine if_congr (forall₂_congr fun seg' hsm => ?_) rfl rfl
                have hne : seg' ≠ seg := fun heq => by rw [heq] at hsm; have := hseg_lt_tl seg hsm; omega
                have hf' : seg'.hasLeaf = false := hseg_leaf seg (by simp) hhl seg' (by simp [hsm]) hne
                unfold segSliceGridOk; rw [hf']; exact hdrop_false _ _ _ _ _ _ _ _ _ _ _ _ _
              have hprod_pt : ∀ (tdS : seg.tdDigits → Fin 8) (gC : ↥(Finset.univ \ P_W) → Fin 8) (tmr : Fin 16 → Fin 40) (ttr : Unit → Fin 60) (px : Fin q → Fin 4) (pmr : Fin 16 → Fin q → Fin 40) (ptr : Fin q → Fin 60),
                  (if ∀ seg' ∈ seg :: tl, segSliceGridOk seg'.s0 seg'.kMid seg'.hasLeaf seg'.hs2 seg'.hsk
                      (fun k => if h : k ∈ seg.tdDigits then tdS ⟨k, h⟩ else tdC ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) tx tmr ttr
                      (fun ki => if h : ki ∈ P_W then gW0 ⟨ki, h⟩ else gC ⟨ki, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) px pmr ptr
                   then (1 : ℚ) else 0) =
                  fS tdS (fun x => gC x.1) (fun s => tmr s.1) (fun s => pmr s.1) ttr px ptr *
                  fT (fun x => gC x.1) (fun s => tmr s.1) (fun s => pmr s.1) (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
                intro tdS gC tmr ttr px pmr ptr
                rw [← hfT_const (fun x => gC x.1) (fun s => tmr s.1) (fun s => pmr s.1) ttr px ptr, ← hseg_dep1, ← htl_dep1]
                simp only [List.forall_mem_cons, htl_indep_tdS]
                exact ind_and_mul _ _
              simp_rw [hprod_pt]
              simp_rw [avgPi_mul_right (Fin q) (Fin 60)]
              have hp1 : ∀ (tdS : seg.tdDigits → Fin 8) (gC : ↥(Finset.univ \ P_W) → Fin 8) (tmr : Fin 16 → Fin 40) (ttr : Unit → Fin 60) (px : Fin q → Fin 4),
                  (avgPi (Fin 16) (Fin q → Fin 40) fun pmr =>
                    (avgPi (Fin q) (Fin 60) fun ptr => fS tdS (fun x => gC x.1) (fun s => tmr s.1) (fun s => pmr s.1) ttr px ptr) *
                    fT (fun x => gC x.1) (fun s => tmr s.1) (fun s => pmr s.1) (fun _ => 0) (fun _ => 0) (fun _ => 0)) =
                  (avgPi seg.ranks (Fin q → Fin 40) fun pmrS => avgPi (Fin q) (Fin 60) fun ptr => fS tdS (fun x => gC x.1) (fun s => tmr s.1) pmrS ttr px ptr) *
                  (avgPi S_tlR (Fin q → Fin 40) fun pmrT => fT (fun x => gC x.1) (fun s => tmr s.1) pmrT (fun _ => 0) (fun _ => 0) (fun _ => 0)) :=
                fun tdS gC tmr ttr px => avgPi_prod hdR
                  (fun pmrS => avgPi (Fin q) (Fin 60) fun ptr => fS tdS (fun x => gC x.1) (fun s => tmr s.1) pmrS ttr px ptr)
                  (fun pmrT => fT (fun x => gC x.1) (fun s => tmr s.1) pmrT (fun _ => 0) (fun _ => 0) (fun _ => 0))
              simp_rw [hp1, avgPi_mul_right (Fin q) (Fin 4), avgPi_mul_right Unit (Fin 60)]
              have hp2 : ∀ (tdS : seg.tdDigits → Fin 8) (gC : ↥(Finset.univ \ P_W) → Fin 8),
                  (avgPi (Fin 16) (Fin 40) fun tmr =>
                    (avgPi Unit (Fin 60) fun ttr => avgPi (Fin q) (Fin 4) fun px =>
                      avgPi seg.ranks (Fin q → Fin 40) fun pmrS => avgPi (Fin q) (Fin 60) fun ptr =>
                        fS tdS (fun x => gC x.1) (fun s => tmr s.1) pmrS ttr px ptr) *
                    (avgPi S_tlR (Fin q → Fin 40) fun pmrT => fT (fun x => gC x.1) (fun s => tmr s.1) pmrT (fun _ => 0) (fun _ => 0) (fun _ => 0))) =
                  (avgPi seg.ranks (Fin 40) fun tmrS => avgPi Unit (Fin 60) fun ttr => avgPi (Fin q) (Fin 4) fun px =>
                    avgPi seg.ranks (Fin q → Fin 40) fun pmrS => avgPi (Fin q) (Fin 60) fun ptr =>
                      fS tdS (fun x => gC x.1) tmrS pmrS ttr px ptr) *
                  (avgPi S_tlR (Fin 40) fun tmrT => avgPi S_tlR (Fin q → Fin 40) fun pmrT => fT (fun x => gC x.1) tmrT pmrT (fun _ => 0) (fun _ => 0) (fun _ => 0)) :=
                fun tdS gC => avgPi_prod hdR
                  (fun tmrS => avgPi Unit (Fin 60) fun ttr => avgPi (Fin q) (Fin 4) fun px =>
                    avgPi seg.ranks (Fin q → Fin 40) fun pmrS => avgPi (Fin q) (Fin 60) fun ptr =>
                      fS tdS (fun x => gC x.1) tmrS pmrS ttr px ptr)
                  (fun tmrT => avgPi S_tlR (Fin q → Fin 40) fun pmrT => fT (fun x => gC x.1) tmrT pmrT (fun _ => 0) (fun _ => 0) (fun _ => 0))
              simp_rw [hp2]
              have hp3 : ∀ (tdS : seg.tdDigits → Fin 8),
                  (avgPi ↥(Finset.univ \ P_W) (Fin 8) fun gC =>
                    (avgPi seg.ranks (Fin 40) fun tmrS => avgPi Unit (Fin 60) fun ttr => avgPi (Fin q) (Fin 4) fun px =>
                      avgPi seg.ranks (Fin q → Fin 40) fun pmrS => avgPi (Fin q) (Fin 60) fun ptr =>
                        fS tdS (fun x => gC x.1) tmrS pmrS ttr px ptr) *
                    (avgPi S_tlR (Fin 40) fun tmrT => avgPi S_tlR (Fin q → Fin 40) fun pmrT => fT (fun x => gC x.1) tmrT pmrT (fun _ => 0) (fun _ => 0) (fun _ => 0))) =
                  (avgPi S_segC (Fin 8) fun gS => avgPi seg.ranks (Fin 40) fun tmrS => avgPi Unit (Fin 60) fun ttr => avgPi (Fin q) (Fin 4) fun px =>
                    avgPi seg.ranks (Fin q → Fin 40) fun pmrS => avgPi (Fin q) (Fin 60) fun ptr =>
                      fS tdS gS tmrS pmrS ttr px ptr) *
                  (avgPi S_tlC (Fin 8) fun gT => avgPi S_tlR (Fin 40) fun tmrT => avgPi S_tlR (Fin q → Fin 40) fun pmrT =>
                    fT gT tmrT pmrT (fun _ => 0) (fun _ => 0) (fun _ => 0)) :=
                fun tdS => avgPi_prod hdC
                  (fun gS => avgPi seg.ranks (Fin 40) fun tmrS => avgPi Unit (Fin 60) fun ttr => avgPi (Fin q) (Fin 4) fun px =>
                    avgPi seg.ranks (Fin q → Fin 40) fun pmrS => avgPi (Fin q) (Fin 60) fun ptr =>
                      fS tdS gS tmrS pmrS ttr px ptr)
                  (fun gT => avgPi S_tlR (Fin 40) fun tmrT => avgPi S_tlR (Fin q → Fin 40) fun pmrT =>
                    fT gT tmrT pmrT (fun _ => 0) (fun _ => 0) (fun _ => 0))
              simp_rw [hp3]
              rw [avgPi_mul_right seg.tdDigits (Fin 8)]
              have htl_back :
                  (avgPi S_tlC (Fin 8) fun gT => avgPi S_tlR (Fin 40) fun tmrT =>
                    avgPi S_tlR (Fin q → Fin 40) fun pmrT => fT gT tmrT pmrT (fun _ => 0) (fun _ => 0) (fun _ => 0)) =
                  avgPi ↥(Finset.univ \ P_W) (Fin 8) fun gC => avgPi (Fin 16) (Fin 40) fun tmr =>
                    avgPi Unit (Fin 60) fun ttr => avgPi (Fin q) (Fin 4) fun px =>
                      avgPi (Fin 16) (Fin q → Fin 40) fun pmr => avgPi (Fin q) (Fin 60) fun ptr =>
                        if ∀ seg' ∈ tl, segSliceGridOk seg'.s0 seg'.kMid seg'.hasLeaf seg'.hs2 seg'.hsk td0 tx tmr ttr
                          (fun ki => if h : ki ∈ P_W then gW0 ⟨ki, h⟩ else gC ⟨ki, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) px pmr ptr
                        then (1 : ℚ) else 0 := by
                simp_rw [htl_dep1, hfT_const, avgPi_const]
                rw [← avgPi_restrict S_tlC]
                refine avgPi_congr fun gC => ?_
                rw [← avgPi_restrict S_tlR]
                refine avgPi_congr fun tmr => ?_
                rw [← avgPi_restrict S_tlR]
              rw [htl_back]
              refine mul_le_mul_of_nonneg_right ?_ (avgPi_nonneg fun _ => avgPi_nonneg fun _ => avgPi_nonneg fun _ =>
                avgPi_nonneg fun _ => avgPi_nonneg fun _ => avgPi_nonneg fun _ => by split_ifs <;> norm_num)
              -- Match LHS with `avg_one_gridSeg_le`!
              have h1 := avg_one_gridSeg_le r hr wi blk lf hdisj hleaf_inj gW0 hgW0 seg hseg_ok0 td0 tx
              simp only [hhl, ↓reduceIte] at h1
              refine le_trans (le_of_eq ?_) h1
              refine avgPi_congr fun tdS => ?_
              rw [avgPi_reind eSegC, avgPi_comm ↥(seg.cells q \ P_W) (Fin 8) seg.ranks (Fin 40)]
              refine avgPi_congr fun tmrS => avgPi_congr fun gC => ?_
              simp_rw [avgPi_comm (Fin q) (Fin 4) seg.ranks (Fin q → Fin 40)]
              rw [avgPi_comm Unit (Fin 60) seg.ranks (Fin q → Fin 40)]
              refine avgPi_congr fun pmrS => avgPi_congr fun ttr => avgPi_congr fun px => avgPi_congr fun ptr => ?_
              dsimp only [fS, segSliceGridOk]
              refine if_congr ?_ rfl rfl
              have heq_g : ∀ ki : Fin 17 × Fin q,
                  (if h : ki ∈ P_W then gW0 ⟨ki, h⟩
                   else if h2 : ⟨ki, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ ∈ S_segC then gC (eSegC.symm ⟨_, h2⟩) else 0) =
                  (if h : ki ∈ P_W then gW0 ⟨ki, h⟩ else if h2 : ki ∈ seg.cells q \ P_W then gC ⟨ki, h2⟩ else 0) := fun ki => by
                by_cases hP : ki ∈ P_W
                · rw [dif_pos hP, dif_pos hP]
                · by_cases hC : ki ∈ seg.cells q
                  · have h1' : ⟨ki, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hP⟩⟩ ∈ S_segC := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩
                    have h2' : ki ∈ seg.cells q \ P_W := Finset.mem_sdiff.mpr ⟨hC, hP⟩
                    rw [dif_neg hP, dif_neg hP, dif_pos h1', dif_pos h2']; rfl
                  · have h1' : ⟨ki, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hP⟩⟩ ∉ S_segC := by simp [S_segC, hC]
                    have h2' : ki ∉ seg.cells q \ P_W := by simp [hC]
                    rw [dif_neg hP, dif_neg hP, dif_neg h1', dif_neg h2']
              simp only [heq_g, P_W, hhl]
          | false =>
              -- `seg.hasLeaf = false` ⇒ `fS` ignores `(ttr, px, ptr)`!
              have hfS_const : ∀ tdS gS tmrS pmrS ttr px ptr, fS tdS gS tmrS pmrS ttr px ptr = fS tdS gS tmrS pmrS (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
                intro tdS gS tmrS pmrS ttr px ptr
                dsimp only [fS]; unfold segSliceGridOk; rw [hhl]
                exact if_congr (hdrop_false _ _ _ _ _ _ _ _ _ _ _ _ _) rfl rfl
              have hprod_pt : ∀ (tdS : seg.tdDigits → Fin 8) (gC : ↥(Finset.univ \ P_W) → Fin 8) (tmr : Fin 16 → Fin 40) (ttr : Unit → Fin 60) (px : Fin q → Fin 4) (pmr : Fin 16 → Fin q → Fin 40) (ptr : Fin q → Fin 60),
                  (if ∀ seg' ∈ seg :: tl, segSliceGridOk seg'.s0 seg'.kMid seg'.hasLeaf seg'.hs2 seg'.hsk
                      (fun k => if h : k ∈ seg.tdDigits then tdS ⟨k, h⟩ else tdC ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) tx tmr ttr
                      (fun ki => if h : ki ∈ P_W then gW0 ⟨ki, h⟩ else gC ⟨ki, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) px pmr ptr
                   then (1 : ℚ) else 0) =
                  fS tdS (fun x => gC x.1) (fun s => tmr s.1) (fun s => pmr s.1) (fun _ => 0) (fun _ => 0) (fun _ => 0) *
                  fT (fun x => gC x.1) (fun s => tmr s.1) (fun s => pmr s.1) ttr px ptr := by
                intro tdS gC tmr ttr px pmr ptr
                rw [← hfS_const tdS (fun x => gC x.1) (fun s => tmr s.1) (fun s => pmr s.1) ttr px ptr, ← hseg_dep1, ← htl_dep1]
                simp only [List.forall_mem_cons, htl_indep_tdS]
                exact ind_and_mul _ _
              simp_rw [hprod_pt]
              simp_rw [avgPi_mul_left (Fin q) (Fin 60)]
              have hp1 : ∀ (tdS : seg.tdDigits → Fin 8) (gC : ↥(Finset.univ \ P_W) → Fin 8) (tmr : Fin 16 → Fin 40) (ttr : Unit → Fin 60) (px : Fin q → Fin 4),
                  (avgPi (Fin 16) (Fin q → Fin 40) fun pmr =>
                    fS tdS (fun x => gC x.1) (fun s => tmr s.1) (fun s => pmr s.1) (fun _ => 0) (fun _ => 0) (fun _ => 0) *
                    (avgPi (Fin q) (Fin 60) fun ptr => fT (fun x => gC x.1) (fun s => tmr s.1) (fun s => pmr s.1) ttr px ptr)) =
                  (avgPi seg.ranks (Fin q → Fin 40) fun pmrS => fS tdS (fun x => gC x.1) (fun s => tmr s.1) pmrS (fun _ => 0) (fun _ => 0) (fun _ => 0)) *
                  (avgPi S_tlR (Fin q → Fin 40) fun pmrT => avgPi (Fin q) (Fin 60) fun ptr => fT (fun x => gC x.1) (fun s => tmr s.1) pmrT ttr px ptr) :=
                fun tdS gC tmr ttr px => avgPi_prod hdR
                  (fun pmrS => fS tdS (fun x => gC x.1) (fun s => tmr s.1) pmrS (fun _ => 0) (fun _ => 0) (fun _ => 0))
                  (fun pmrT => avgPi (Fin q) (Fin 60) fun ptr => fT (fun x => gC x.1) (fun s => tmr s.1) pmrT ttr px ptr)
              simp_rw [hp1, avgPi_mul_left (Fin q) (Fin 4), avgPi_mul_left Unit (Fin 60)]
              have hp2 : ∀ (tdS : seg.tdDigits → Fin 8) (gC : ↥(Finset.univ \ P_W) → Fin 8),
                  (avgPi (Fin 16) (Fin 40) fun tmr =>
                    (avgPi seg.ranks (Fin q → Fin 40) fun pmrS => fS tdS (fun x => gC x.1) (fun s => tmr s.1) pmrS (fun _ => 0) (fun _ => 0) (fun _ => 0)) *
                    (avgPi Unit (Fin 60) fun ttr => avgPi (Fin q) (Fin 4) fun px =>
                      avgPi S_tlR (Fin q → Fin 40) fun pmrT => avgPi (Fin q) (Fin 60) fun ptr =>
                        fT (fun x => gC x.1) (fun s => tmr s.1) pmrT ttr px ptr)) =
                  (avgPi seg.ranks (Fin 40) fun tmrS => avgPi seg.ranks (Fin q → Fin 40) fun pmrS =>
                    fS tdS (fun x => gC x.1) tmrS pmrS (fun _ => 0) (fun _ => 0) (fun _ => 0)) *
                  (avgPi S_tlR (Fin 40) fun tmrT => avgPi Unit (Fin 60) fun ttr => avgPi (Fin q) (Fin 4) fun px =>
                    avgPi S_tlR (Fin q → Fin 40) fun pmrT => avgPi (Fin q) (Fin 60) fun ptr =>
                      fT (fun x => gC x.1) tmrT pmrT ttr px ptr) :=
                fun tdS gC => avgPi_prod hdR
                  (fun tmrS => avgPi seg.ranks (Fin q → Fin 40) fun pmrS =>
                    fS tdS (fun x => gC x.1) tmrS pmrS (fun _ => 0) (fun _ => 0) (fun _ => 0))
                  (fun tmrT => avgPi Unit (Fin 60) fun ttr => avgPi (Fin q) (Fin 4) fun px =>
                    avgPi S_tlR (Fin q → Fin 40) fun pmrT => avgPi (Fin q) (Fin 60) fun ptr =>
                      fT (fun x => gC x.1) tmrT pmrT ttr px ptr)
              simp_rw [hp2]
              have hp3 : ∀ (tdS : seg.tdDigits → Fin 8),
                  (avgPi ↥(Finset.univ \ P_W) (Fin 8) fun gC =>
                    (avgPi seg.ranks (Fin 40) fun tmrS => avgPi seg.ranks (Fin q → Fin 40) fun pmrS =>
                      fS tdS (fun x => gC x.1) tmrS pmrS (fun _ => 0) (fun _ => 0) (fun _ => 0)) *
                    (avgPi S_tlR (Fin 40) fun tmrT => avgPi Unit (Fin 60) fun ttr => avgPi (Fin q) (Fin 4) fun px =>
                      avgPi S_tlR (Fin q → Fin 40) fun pmrT => avgPi (Fin q) (Fin 60) fun ptr =>
                        fT (fun x => gC x.1) tmrT pmrT ttr px ptr)) =
                  (avgPi S_segC (Fin 8) fun gS => avgPi seg.ranks (Fin 40) fun tmrS => avgPi seg.ranks (Fin q → Fin 40) fun pmrS =>
                    fS tdS gS tmrS pmrS (fun _ => 0) (fun _ => 0) (fun _ => 0)) *
                  (avgPi S_tlC (Fin 8) fun gT => avgPi S_tlR (Fin 40) fun tmrT => avgPi Unit (Fin 60) fun ttr => avgPi (Fin q) (Fin 4) fun px =>
                    avgPi S_tlR (Fin q → Fin 40) fun pmrT => avgPi (Fin q) (Fin 60) fun ptr =>
                      fT gT tmrT pmrT ttr px ptr) :=
                fun tdS => avgPi_prod hdC
                  (fun gS => avgPi seg.ranks (Fin 40) fun tmrS => avgPi seg.ranks (Fin q → Fin 40) fun pmrS =>
                    fS tdS gS tmrS pmrS (fun _ => 0) (fun _ => 0) (fun _ => 0))
                  (fun gT => avgPi S_tlR (Fin 40) fun tmrT => avgPi Unit (Fin 60) fun ttr => avgPi (Fin q) (Fin 4) fun px =>
                    avgPi S_tlR (Fin q → Fin 40) fun pmrT => avgPi (Fin q) (Fin 60) fun ptr =>
                      fT gT tmrT pmrT ttr px ptr)
              simp_rw [hp3]
              rw [avgPi_mul_right seg.tdDigits (Fin 8)]
              have htl_back :
                  (avgPi S_tlC (Fin 8) fun gT => avgPi S_tlR (Fin 40) fun tmrT =>
                    avgPi Unit (Fin 60) fun ttr => avgPi (Fin q) (Fin 4) fun px =>
                      avgPi S_tlR (Fin q → Fin 40) fun pmrT => avgPi (Fin q) (Fin 60) fun ptr => fT gT tmrT pmrT ttr px ptr) =
                  avgPi ↥(Finset.univ \ P_W) (Fin 8) fun gC => avgPi (Fin 16) (Fin 40) fun tmr =>
                    avgPi Unit (Fin 60) fun ttr => avgPi (Fin q) (Fin 4) fun px =>
                      avgPi (Fin 16) (Fin q → Fin 40) fun pmr => avgPi (Fin q) (Fin 60) fun ptr =>
                        if ∀ seg' ∈ tl, segSliceGridOk seg'.s0 seg'.kMid seg'.hasLeaf seg'.hs2 seg'.hsk td0 tx tmr ttr
                          (fun ki => if h : ki ∈ P_W then gW0 ⟨ki, h⟩ else gC ⟨ki, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) px pmr ptr
                        then (1 : ℚ) else 0 := by
                simp_rw [htl_dep1]
                rw [← avgPi_restrict S_tlC]
                refine avgPi_congr fun gC => ?_
                rw [← avgPi_restrict S_tlR]
                refine avgPi_congr fun tmr => avgPi_congr fun ttr => avgPi_congr fun px => ?_
                rw [← avgPi_restrict S_tlR]
              rw [htl_back]
              refine mul_le_mul_of_nonneg_right ?_ (avgPi_nonneg fun _ => avgPi_nonneg fun _ => avgPi_nonneg fun _ =>
                avgPi_nonneg fun _ => avgPi_nonneg fun _ => avgPi_nonneg fun _ => by split_ifs <;> norm_num)
              have h1 := avg_one_gridSeg_le r hr wi blk lf hdisj hleaf_inj gW0 hgW0 seg hseg_ok0 td0 tx
              simp only [hhl, Bool.false_eq_true, ↓reduceIte] at h1
              refine le_trans (le_of_eq ?_) h1
              refine avgPi_congr fun tdS => ?_
              rw [avgPi_reind eSegC, avgPi_comm ↥(seg.cells q \ P_W) (Fin 8) seg.ranks (Fin 40)]
              refine avgPi_congr fun tmrS => avgPi_congr fun gC => avgPi_congr fun pmrS => ?_
              dsimp only [fS, segSliceGridOk]
              refine if_congr ?_ rfl rfl
              have heq_g : ∀ ki : Fin 17 × Fin q,
                  (if h : ki ∈ P_W then gW0 ⟨ki, h⟩
                   else if h2 : ⟨ki, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ ∈ S_segC then gC (eSegC.symm ⟨_, h2⟩) else 0) =
                  (if h : ki ∈ P_W then gW0 ⟨ki, h⟩ else if h2 : ki ∈ seg.cells q \ P_W then gC ⟨ki, h2⟩ else 0) := fun ki => by
                by_cases hP : ki ∈ P_W
                · rw [dif_pos hP, dif_pos hP]
                · by_cases hC : ki ∈ seg.cells q
                  · have h1' : ⟨ki, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hP⟩⟩ ∈ S_segC := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩
                    have h2' : ki ∈ seg.cells q \ P_W := Finset.mem_sdiff.mpr ⟨hC, hP⟩
                    rw [dif_neg hP, dif_neg hP, dif_pos h1', dif_pos h2']; rfl
                  · have h1' : ⟨ki, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hP⟩⟩ ∉ S_segC := by simp [S_segC, hC]
                    have h2' : ki ∉ seg.cells q \ P_W := by simp [hC]
                    rw [dif_neg hP, dif_neg hP, dif_neg h1', dif_neg h2']
              simp only [heq_g, P_W, hhl]
      refine (avgPi_mono hstep_tdC).trans ?_
      rw [avgPi_mul_left]
      simp only [List.map_cons, List.prod_cons]
      refine mul_le_mul_of_nonneg_left ?_ (GridSeg.bound_nonneg q seg)
      -- Re-introduce the dummy `seg.tdDigits` average (`tl` doesn't depend on it!) and apply `ih`!
      have hre : (avgPi ↥(Finset.univ \ seg.tdDigits) (Fin 8) fun tdC =>
          avgPi ↥(Finset.univ \ P_W) (Fin 8) fun gC =>
            avgPi (Fin 16) (Fin 40) fun tmr => avgPi Unit (Fin 60) fun ttr =>
              avgPi (Fin q) (Fin 4) fun px => avgPi (Fin 16) (Fin q → Fin 40) fun pmr =>
                avgPi (Fin q) (Fin 60) fun ptr =>
                  if ∀ seg' ∈ tl, segSliceGridOk seg'.s0 seg'.kMid seg'.hasLeaf seg'.hs2 seg'.hsk
                    (fun k => if h : k ∈ seg.tdDigits then 0 else tdC ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) tx tmr ttr
                    (fun ki => if h : ki ∈ P_W then gW0 ⟨ki, h⟩ else gC ⟨ki, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) px pmr ptr
                  then (1 : ℚ) else 0) =
          avgPi (Fin 17) (Fin 8) fun td =>
            avgPi ↥(Finset.univ \ P_W) (Fin 8) fun gC =>
              avgPi (Fin 16) (Fin 40) fun tmr => avgPi Unit (Fin 60) fun ttr =>
                avgPi (Fin q) (Fin 4) fun px => avgPi (Fin 16) (Fin q → Fin 40) fun pmr =>
                  avgPi (Fin q) (Fin 60) fun ptr =>
                    if ∀ seg' ∈ tl, segSliceGridOk seg'.s0 seg'.kMid seg'.hasLeaf seg'.hs2 seg'.hsk td tx tmr ttr
                      (fun ki => if h : ki ∈ P_W then gW0 ⟨ki, h⟩ else gC ⟨ki, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) px pmr ptr
                    then (1 : ℚ) else 0 := by
        conv_rhs => rw [avgPi_split seg.tdDigits, avgPi_comm seg.tdDigits (Fin 8) ↥(Finset.univ \ seg.tdDigits) (Fin 8)]
        refine avgPi_congr fun tdC => ?_
        have hconst : ∀ tdS : seg.tdDigits → Fin 8,
            (avgPi ↥(Finset.univ \ P_W) (Fin 8) fun gC =>
              avgPi (Fin 16) (Fin 40) fun tmr => avgPi Unit (Fin 60) fun ttr =>
                avgPi (Fin q) (Fin 4) fun px => avgPi (Fin 16) (Fin q → Fin 40) fun pmr =>
                  avgPi (Fin q) (Fin 60) fun ptr =>
                    if ∀ seg' ∈ tl, segSliceGridOk seg'.s0 seg'.kMid seg'.hasLeaf seg'.hs2 seg'.hsk
                      (fun k => if h : k ∈ seg.tdDigits then tdS ⟨k, h⟩ else tdC ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) tx tmr ttr
                      (fun ki => if h : ki ∈ P_W then gW0 ⟨ki, h⟩ else gC ⟨ki, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) px pmr ptr
                    then (1 : ℚ) else 0) =
            (avgPi ↥(Finset.univ \ P_W) (Fin 8) fun gC =>
              avgPi (Fin 16) (Fin 40) fun tmr => avgPi Unit (Fin 60) fun ttr =>
                avgPi (Fin q) (Fin 4) fun px => avgPi (Fin 16) (Fin q → Fin 40) fun pmr =>
                  avgPi (Fin q) (Fin 60) fun ptr =>
                    if ∀ seg' ∈ tl, segSliceGridOk seg'.s0 seg'.kMid seg'.hasLeaf seg'.hs2 seg'.hsk
                      (fun k => if h : k ∈ seg.tdDigits then 0 else tdC ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) tx tmr ttr
                      (fun ki => if h : ki ∈ P_W then gW0 ⟨ki, h⟩ else gC ⟨ki, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) px pmr ptr
                    then (1 : ℚ) else 0) := fun tdS => by
          refine avgPi_congr fun gC => avgPi_congr fun tmr => avgPi_congr fun ttr =>
            avgPi_congr fun px => avgPi_congr fun pmr => avgPi_congr fun ptr => if_congr ?_ rfl rfl
          refine forall₂_congr fun seg' hsm => ?_
          have hnot : ∀ k : Fin 17, seg'.s0 - 2 ≤ k.val → k.val ≤ seg'.s0 + seg'.kMid → k ∉ seg.tdDigits := fun k h1 h2 hk =>
            Finset.disjoint_left.mp hdTd hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, seg', hsm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩)
          have e0 := hnot ⟨seg'.s0 - 2, by have := seg'.hs2; have := seg'.hsk; omega⟩ (by dsimp; omega) (by dsimp; omega)
          have e1 := hnot ⟨seg'.s0 - 1, by have := seg'.hs2; have := seg'.hsk; omega⟩ (by dsimp; omega) (by dsimp; omega)
          have e2 := hnot ⟨seg'.s0, by have := seg'.hsk; omega⟩ (by dsimp; omega) (by dsimp; omega)
          have e3 : ∀ j : Fin seg'.kMid, ⟨seg'.s0 + 1 + j.val, by have := seg'.hsk; omega⟩ ∉ seg.tdDigits :=
            fun j => hnot _ (by dsimp; omega) (by dsimp; omega)
          unfold segSliceGridOk; simp only [dif_neg e0, dif_neg e1, dif_neg e2, dif_neg (e3 _)]
        rw [avgPi_congr hconst, avgPi_const]
      rw [hre]
      exact ih htl_disj htl_leaf htl_ok

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcBridge

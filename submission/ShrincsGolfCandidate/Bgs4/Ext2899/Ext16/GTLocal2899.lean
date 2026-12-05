import ShrincsGolfCandidate.Bgs4.Ext2899.OccLayer2899

/-!
# EXT-16 · `GTLocal2899`: the bottom-layer guard-top excess in one owner tree (`9L5`, `S = 2,883 B`)

EXT-13's true coverage predicate `bgsDigestCoveredGT` differs from EXT-9's `bgsDigestCovered` only on the bottom
BGS layer `s = 8`: requirement `5` (the leaf guard) is also met when the target digit `e5 = 0` and an active prior at
the **sibling** leaf has depth-4 digit `cap 4 = 5` (`gtRoute`). This file works on one owner tree of that layer,
with EXT-9's layer data (`LeafRank = Fin 32 × Fin 2300`, digits `bgsUnrank (kr9 ·)`, EXT-4's `priorCoversReq`):

* `baseCov A tgt pri` : the predicate inside EXT-9's `exactLayerCover`;
* `gtCov A tgt pri`   : the guard-top-aware version (requirement `5` may use `gtRoute`);
* `gtOnly := gtCov ∧ ¬ baseCov` : the **excess** event, and `gtOnly_char` (it forces `e5 = 0`, no active prior at
  the target leaf, a special prior at the sibling leaf, and edges `0..3` covered).

Main result (`gtOnly_total_le`): for every active set `A` with `|A| = n`,
`Σ_{tgt} #{pri | gtOnly A tgt pri} ≤ 32 · n · Num(n) · LRN^(q-n)`, where
`Num(n) = Σ_e 1[e5 = 0] · Σ_{U ⊆ Fin 4} (-1)^|U| F7(U) D(U)^(n-1)`.

No `sorry`, no `admit`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.Ext16

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ2899
open ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899
open scoped BigOperators ENNReal

set_option maxHeartbeats 800000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] bgsUnrank

/-! ### 1. Local predicates on one owner tree -/

/-- Sibling index `2b ↔ 2b + 1` (the body of EXT-8's `Security.Circuit.siblingIdx`). -/
def sib (n : Nat) : Nat := if n % 2 = 0 then n + 1 else n - 1

theorem sib_sib (n : Nat) : sib (sib n) = n := by unfold sib; split_ifs <;> omega

theorem sib_lt {n : Nat} (h : n < 32) : sib n < 32 := by unfold sib; split_ifs <;> omega

/-- Digit `i` of kept index `k` (EXT-4's `bgsUnrank (kr9 k)`, i.e. the scheme's `d180Unrank k`). -/
def dg (k : Fin BGS_NK) (i : Fin 6) : Nat := (bgsUnrank (kr9 k) i).val

/-- Prior `p` covers requirement `i` of target `tgt` (EXT-4's `priorCoversReq`, as in `exactLayerCover`). -/
def cv (tgt p : LeafRank) (i : Fin 6) : Prop :=
  BgsLocal.priorCoversReq (tgt.1, bgsUnrank (kr9 tgt.2)) (p.1, bgsUnrank (kr9 p.2)) i

instance (tgt p : LeafRank) (i : Fin 6) : Decidable (cv tgt p i) := by unfold cv; infer_instance

/-- Base local coverage of a layer by the active set `A` (the predicate of EXT-9's `exactLayerCover`). -/
def baseCov {q : Nat} (A : Finset (Fin q)) (tgt : LeafRank) (pri : Fin q → LeafRank) : Prop :=
  ∀ i : Fin 6, ∃ a ∈ A, cv tgt (pri a) i

instance {q : Nat} (A : Finset (Fin q)) (tgt : LeafRank) (pri : Fin q → LeafRank) :
    Decidable (baseCov A tgt pri) := by unfold baseCov; infer_instance

/-- EXT-13's guard-top route on the bottom layer: `e5 = 0` and an active prior whose sibling leaf is the target
leaf, with depth-4 digit `cap 4 = 5`. -/
def gtRoute {q : Nat} (A : Finset (Fin q)) (tgt : LeafRank) (pri : Fin q → LeafRank) : Prop :=
  dg tgt.2 5 = 0 ∧ ∃ a ∈ A, sib (pri a).1.val = tgt.1.val ∧ dg (pri a).2 4 = 5

instance {q : Nat} (A : Finset (Fin q)) (tgt : LeafRank) (pri : Fin q → LeafRank) :
    Decidable (gtRoute A tgt pri) := by unfold gtRoute; infer_instance

/-- Guard-top-aware local coverage of the bottom layer. -/
def gtCov {q : Nat} (A : Finset (Fin q)) (tgt : LeafRank) (pri : Fin q → LeafRank) : Prop :=
  ∀ i : Fin 6, (∃ a ∈ A, cv tgt (pri a) i) ∨ (i.val = 5 ∧ gtRoute A tgt pri)

instance {q : Nat} (A : Finset (Fin q)) (tgt : LeafRank) (pri : Fin q → LeafRank) :
    Decidable (gtCov A tgt pri) := by unfold gtCov; infer_instance

/-- The excess event: covered with the guard-top route, not covered without it. -/
def gtOnly {q : Nat} (A : Finset (Fin q)) (tgt : LeafRank) (pri : Fin q → LeafRank) : Prop :=
  gtCov A tgt pri ∧ ¬ baseCov A tgt pri

instance {q : Nat} (A : Finset (Fin q)) (tgt : LeafRank) (pri : Fin q → LeafRank) :
    Decidable (gtOnly A tgt pri) := by unfold gtOnly; infer_instance

theorem baseCov_gtCov {q : Nat} {A : Finset (Fin q)} {tgt : LeafRank} {pri : Fin q → LeafRank}
    (h : baseCov A tgt pri) : gtCov A tgt pri := fun i => Or.inl (h i)

/-- Edge `j ∈ Fin 4` as a requirement index. -/
def e4 (j : Fin 4) : Fin 6 := ⟨j.val, by omega⟩

/-- **Characterization of the excess.** `gtOnly` forces `e5 = 0`, no active prior at the target leaf, a special
active prior at the sibling leaf (`x4 = 5`), and every edge `0..3` covered by the active set. -/
theorem gtOnly_char {q : Nat} {A : Finset (Fin q)} {tgt : LeafRank} {pri : Fin q → LeafRank}
    (h : gtOnly A tgt pri) :
    dg tgt.2 5 = 0 ∧ (∀ b ∈ A, (pri b).1 ≠ tgt.1) ∧
      (∃ a ∈ A, sib (pri a).1.val = tgt.1.val ∧ dg (pri a).2 4 = 5) ∧
      ∀ j : Fin 4, ∃ b ∈ A, cv tgt (pri b) (e4 j) := by
  obtain ⟨hgt, hnb⟩ := h
  have h5 : ¬ ∃ a ∈ A, cv tgt (pri a) 5 := by
    intro h5; apply hnb; intro i
    rcases hgt i with h | ⟨hi, _⟩
    · exact h
    · have : i = 5 := Fin.ext hi
      subst this; exact h5
  rcases hgt 5 with h | ⟨_, hr⟩
  · exact absurd h h5
  obtain ⟨he5, hsp⟩ := hr
  refine ⟨he5, fun b hb hbl => h5 ⟨b, hb, ?_⟩, hsp, fun j => ?_⟩
  · unfold cv BgsLocal.priorCoversReq
    simp only [show ¬ ((5 : Fin 6).val < 5) by decide, ↓reduceDIte]
    refine ⟨hbl, ?_⟩
    unfold dg at he5
    rw [he5]; exact Nat.zero_le _
  · rcases hgt (e4 j) with h | ⟨hi, _⟩
    · exact h
    · exfalso; simp only [e4] at hi; omega

/-! ### 2. Inclusion–exclusion over a finite index type -/

/-- `1[∀ i, P i] = Σ_S (-1)^|S| 1[∀ i ∈ S, ¬ P i]` (for any finite type). -/
theorem ie_all {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Prop) [DecidablePred P] :
    (if ∀ i : ι, P i then (1 : Int) else 0) =
      ∑ S : Finset ι, (-1 : Int) ^ S.card * (if ∀ i ∈ S, ¬ P i then 1 else 0) := by
  let F : Finset ι := Finset.univ.filter fun i => ¬ P i
  have hsub : ∀ S : Finset ι, (∀ i ∈ S, ¬ P i) ↔ S ∈ F.powerset := by
    intro S; simp only [Finset.mem_powerset, Finset.subset_iff, F, Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 : (∑ S : Finset ι, (-1 : Int) ^ S.card * (if ∀ i ∈ S, ¬ P i then 1 else 0)) =
      ∑ S ∈ F.powerset, (-1 : Int) ^ S.card := by
    rw [← Finset.sum_subset (Finset.subset_univ F.powerset)]
    · apply Finset.sum_congr rfl; intro S hS; rw [if_pos ((hsub S).mpr hS), mul_one]
    · intro S _ hnot; rw [if_neg (fun h => hnot ((hsub S).mp h)), mul_zero]
  rw [h1, sum_powerset_neg_one_pow]
  have hiff : F = ∅ ↔ ∀ i : ι, P i := by
    simp [F, Finset.filter_eq_empty_iff]
  by_cases h : ∀ i : ι, P i
  · rw [if_pos h, if_pos (hiff.mpr h)]
  · rw [if_neg h, if_neg (fun he => h (hiff.mp he))]

/-! ### 3. Per-target count of the excess: union bound over the special prior, inclusion–exclusion on edges -/

/-- A special prior for target `tgt`: at the sibling leaf, with `x4 = cap 4 = 5`. -/
def spec (tgt x : LeafRank) : Prop := sib x.1.val = tgt.1.val ∧ dg x.2 4 = 5

instance (tgt x : LeafRank) : Decidable (spec tgt x) := by unfold spec; infer_instance

/-- Prior `x` fails every edge of `U`. -/
def failU (tgt x : LeafRank) (U : Finset (Fin 4)) : Prop := ∀ j ∈ U, ¬ cv tgt x (e4 j)

instance (tgt x : LeafRank) (U : Finset (Fin 4)) : Decidable (failU tgt x U) := by
  unfold failU; infer_instance

/-- `F7(U)`: special priors failing every edge of `U`. -/
def F7c (tgt : LeafRank) (U : Finset (Fin 4)) : Nat :=
  (Finset.univ.filter fun x : LeafRank => spec tgt x ∧ failU tgt x U).card

/-- `D(U)`: priors off the target leaf failing every edge of `U`. -/
def Dc (tgt : LeafRank) (U : Finset (Fin 4)) : Nat :=
  (Finset.univ.filter fun x : LeafRank => x.1 ≠ tgt.1 ∧ failU tgt x U).card

/-- Number of `(leaf, rank)` pairs of one layer. -/
def LRN : Nat := 32 * D180.BGS_NK

theorem card_LeafRank : Fintype.card LeafRank = LRN := by
  simp only [LeafRank, Fintype.card_prod, Fintype.card_fin]; rfl

/-- The event bounding `gtOnly` for one chosen special prior `a`. -/
def excA {q : Nat} (A : Finset (Fin q)) (tgt : LeafRank) (a : Fin q) (pri : Fin q → LeafRank) : Prop :=
  spec tgt (pri a) ∧ (∀ b ∈ A, b ≠ a → (pri b).1 ≠ tgt.1) ∧ ∀ j : Fin 4, ∃ b ∈ A, cv tgt (pri b) (e4 j)

instance {q : Nat} (A : Finset (Fin q)) (tgt : LeafRank) (a : Fin q) (pri : Fin q → LeafRank) :
    Decidable (excA A tgt a pri) := by unfold excA; infer_instance

/-- One factor of the product form. -/
def gfac {q : Nat} (A : Finset (Fin q)) (tgt : LeafRank) (a : Fin q) (U : Finset (Fin 4)) (b : Fin q)
    (x : LeafRank) : Prop :=
  (b = a → spec tgt x) ∧ (b ≠ a → b ∈ A → x.1 ≠ tgt.1) ∧ (b ∈ A → failU tgt x U)

instance {q : Nat} (A : Finset (Fin q)) (tgt : LeafRank) (a : Fin q) (U : Finset (Fin 4)) (b : Fin q)
    (x : LeafRank) : Decidable (gfac A tgt a U b x) := by unfold gfac; infer_instance

theorem gfac_sum {q : Nat} (A : Finset (Fin q)) (tgt : LeafRank) {a : Fin q} (ha : a ∈ A)
    (U : Finset (Fin 4)) (b : Fin q) :
    (∑ x : LeafRank, (if gfac A tgt a U b x then (1 : Int) else 0)) =
      if b = a then (F7c tgt U : Int) else if b ∈ A then (Dc tgt U : Int) else (LRN : Int) := by
  rw [Finset.sum_boole]
  by_cases hba : b = a
  · subst hba
    rw [if_pos rfl]
    unfold F7c
    rw [Finset.filter_congr (fun x _ => (show gfac A tgt b U b x ↔ spec tgt x ∧ failU tgt x U from
      ⟨fun h => ⟨h.1 rfl, h.2.2 ha⟩, fun h => ⟨fun _ => h.1, fun hne => absurd rfl hne, fun _ => h.2⟩⟩))]
  · rw [if_neg hba]
    by_cases hbA : b ∈ A
    · rw [if_pos hbA]
      unfold Dc
      rw [Finset.filter_congr (fun x _ => (show gfac A tgt a U b x ↔ x.1 ≠ tgt.1 ∧ failU tgt x U from
        ⟨fun h => ⟨h.2.1 hba hbA, h.2.2 hbA⟩, fun h => ⟨fun h' => absurd h' hba, fun _ _ => h.1, fun _ => h.2⟩⟩))]
    · rw [if_neg hbA]
      rw [Finset.filter_true_of_mem (fun x _ => (show gfac A tgt a U b x from
        ⟨fun h => absurd h hba, fun _ h => absurd h hbA, fun h => absurd h hbA⟩))]
      rw [Finset.card_univ, card_LeafRank]

theorem prod_cases {q : Nat} (A : Finset (Fin q)) {a : Fin q} (ha : a ∈ A) (F D M : Int) :
    (∏ b : Fin q, (if b = a then F else if b ∈ A then D else M)) = F * D ^ (A.card - 1) * M ^ (q - A.card) := by
  rw [← Finset.prod_mul_prod_compl A]
  have h1 : (∏ b ∈ A, (if b = a then F else if b ∈ A then D else M)) = F * D ^ (A.card - 1) := by
    rw [← Finset.mul_prod_erase A _ ha, if_pos rfl]
    refine congrArg (HMul.hMul F) ?_
    rw [Finset.prod_congr rfl (g := fun _ => D) (fun b hb => by
      rw [if_neg (Finset.ne_of_mem_erase hb), if_pos (Finset.mem_of_mem_erase hb)])]
    rw [Finset.prod_const, Finset.card_erase_of_mem ha]
  have h2 : (∏ b ∈ Aᶜ, (if b = a then F else if b ∈ A then D else M)) = M ^ (q - A.card) := by
    rw [Finset.prod_congr rfl (g := fun _ => M) (fun b hb => by
      have hb' : b ∉ A := Finset.mem_compl.mp hb
      rw [if_neg (by rintro rfl; exact hb' ha), if_neg hb'])]
    rw [Finset.prod_const, Finset.card_compl, Fintype.card_fin]
  rw [h1, h2]

/-- **Exact count for one special prior** (inclusion–exclusion on edges `0..3`, product over priors). -/
theorem excA_count {q : Nat} (A : Finset (Fin q)) (tgt : LeafRank) {a : Fin q} (ha : a ∈ A) :
    ((Finset.univ.filter fun pri : Fin q → LeafRank => excA A tgt a pri).card : Int) =
      ∑ U : Finset (Fin 4), (-1 : Int) ^ U.card * ((F7c tgt U : Int) * (Dc tgt U : Int) ^ (A.card - 1) *
        (LRN : Int) ^ (q - A.card)) := by
  rw [Finset.natCast_card_filter]
  have hpt : ∀ pri : Fin q → LeafRank,
      (if excA A tgt a pri then (1 : Int) else 0) =
        ∑ U : Finset (Fin 4), (-1 : Int) ^ U.card *
          ∏ b : Fin q, (if gfac A tgt a U b (pri b) then (1 : Int) else 0) := by
    intro pri
    have hie : (if ∀ j : Fin 4, ∃ b ∈ A, cv tgt (pri b) (e4 j) then (1 : Int) else 0) =
        ∑ S : Finset (Fin 4), (-1 : Int) ^ S.card *
          (if ∀ j ∈ S, ¬ ∃ b ∈ A, cv tgt (pri b) (e4 j) then 1 else 0) := by
      convert ie_all (fun j : Fin 4 => ∃ b ∈ A, cv tgt (pri b) (e4 j))
    have hsplit : (if excA A tgt a pri then (1 : Int) else 0) =
        (if spec tgt (pri a) ∧ (∀ b ∈ A, b ≠ a → (pri b).1 ≠ tgt.1) then (1 : Int) else 0) *
          (if ∀ j : Fin 4, ∃ b ∈ A, cv tgt (pri b) (e4 j) then (1 : Int) else 0) := by
      by_cases h1 : spec tgt (pri a) ∧ (∀ b ∈ A, b ≠ a → (pri b).1 ≠ tgt.1)
      · by_cases h2 : ∀ j : Fin 4, ∃ b ∈ A, cv tgt (pri b) (e4 j)
        · rw [if_pos (show excA A tgt a pri from ⟨h1.1, h1.2, h2⟩), if_pos h1, if_pos h2, mul_one]
        · rw [if_neg (fun h : excA A tgt a pri => h2 h.2.2), if_pos h1, if_neg h2, mul_zero]
      · rw [if_neg (fun h : excA A tgt a pri => h1 ⟨h.1, h.2.1⟩), if_neg h1, zero_mul]
    rw [hsplit, hie, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro U _
    rw [mul_left_comm, Fintype.prod_boole]
    refine congrArg (HMul.hMul _) ?_
    have hiff : ((spec tgt (pri a) ∧ ∀ b ∈ A, b ≠ a → (pri b).1 ≠ tgt.1) ∧
        ∀ j ∈ U, ¬ ∃ b ∈ A, cv tgt (pri b) (e4 j)) ↔ ∀ b : Fin q, gfac A tgt a U b (pri b) := by
      constructor
      · rintro ⟨⟨hs, hn⟩, hU⟩ b
        refine ⟨fun hb => hb ▸ hs, fun hb hbA => hn b hbA hb, fun hbA j hj hc => hU j hj ⟨b, hbA, hc⟩⟩
      · intro h
        refine ⟨⟨(h a).1 rfl, fun b hbA hb => (h b).2.1 hb hbA⟩,
          fun j hj ⟨b, hbA, hc⟩ => (h b).2.2 hbA j hj hc⟩
    by_cases hL : (spec tgt (pri a) ∧ ∀ b ∈ A, b ≠ a → (pri b).1 ≠ tgt.1)
    · by_cases hR : ∀ j ∈ U, ¬ ∃ b ∈ A, cv tgt (pri b) (e4 j)
      · rw [if_pos hL, if_pos hR, one_mul, if_pos (hiff.mp ⟨hL, hR⟩)]
      · rw [if_pos hL, if_neg hR, mul_zero, if_neg (fun h => hR (hiff.mpr h).2)]
    · rw [if_neg hL, zero_mul, if_neg (fun h => hL (hiff.mpr h).1)]
  rw [Finset.sum_congr rfl (fun pri _ => hpt pri), Finset.sum_comm]
  apply Finset.sum_congr rfl; intro U _
  rw [← Finset.mul_sum]
  refine congrArg (HMul.hMul _) ?_
  rw [← Fintype.prod_sum (fun b x => if gfac A tgt a U b x then (1 : Int) else 0)]
  rw [Finset.prod_congr rfl (fun b _ => gfac_sum A tgt ha U b)]
  exact prod_cases A ha _ _ _

/-- **Per-target excess count** (union bound over the special prior). -/
theorem gtOnly_count_le {q : Nat} (A : Finset (Fin q)) (tgt : LeafRank) :
    ((Finset.univ.filter fun pri : Fin q → LeafRank => gtOnly A tgt pri).card : Int) ≤
      if dg tgt.2 5 = 0 then
        (A.card : Int) * ∑ U : Finset (Fin 4), (-1 : Int) ^ U.card * ((F7c tgt U : Int) *
          (Dc tgt U : Int) ^ (A.card - 1) * (LRN : Int) ^ (q - A.card))
      else 0 := by
  by_cases h5 : dg tgt.2 5 = 0
  · rw [if_pos h5]
    have hsub : (Finset.univ.filter fun pri : Fin q → LeafRank => gtOnly A tgt pri) ⊆
        A.biUnion fun a => Finset.univ.filter fun pri => excA A tgt a pri := by
      intro pri hp
      obtain ⟨_, hnb, ⟨a, ha, hsp⟩, hedge⟩ := gtOnly_char (Finset.mem_filter.mp hp).2
      exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hsp, fun b hb _ => hnb b hb, hedge⟩⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ((∑ a ∈ A, (Finset.univ.filter fun pri : Fin q → LeafRank => excA A tgt a pri).card : Nat) : Int) =
        (A.card : Int) * ∑ U : Finset (Fin 4), (-1 : Int) ^ U.card * ((F7c tgt U : Int) *
          (Dc tgt U : Int) ^ (A.card - 1) * (LRN : Int) ^ (q - A.card)) := by
      rw [Nat.cast_sum, Finset.sum_congr rfl (fun a ha => excA_count A tgt ha), Finset.sum_const, nsmul_eq_mul]
    rw [← h2]; exact_mod_cast h1
  · rw [if_neg h5]
    have : (Finset.univ.filter fun pri : Fin q → LeafRank => gtOnly A tgt pri) = ∅ := by
      ext pri; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun h => h5 (gtOnly_char h).1
    rw [this, Finset.card_empty, Nat.cast_zero]

/-! ### 4. The counts do not depend on the target leaf -/

theorem sib_div_two (n : Nat) : sib n / 2 = n / 2 := by unfold sib; split_ifs <;> omega

theorem sib_div_pow (n k : Nat) (hk : 1 ≤ k) : sib n / 2 ^ k = n / 2 ^ k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, sib_div_two]

/-- Sibling leaves share every tree prefix down to depth `4`. -/
theorem sib_shares {a b : Fin 32} (h : sib a.val = b.val) {m : Nat} (hm : m ≤ 4) :
    BgsLocal.sharesPrefix m a b := by
  unfold BgsLocal.sharesPrefix
  rw [← h, sib_div_pow _ _ (by omega)]

/-- At the sibling leaf, edge `j ≤ 3` is covered exactly by the digit comparison. -/
theorem cv_sib {tgt x : LeafRank} (h : sib x.1.val = tgt.1.val) (j : Fin 4) :
    cv tgt x (e4 j) ↔ dg tgt.2 (e4 j) ≤ dg x.2 (e4 j) := by
  have hj : (e4 j).val < 5 := by simp only [e4]; omega
  unfold cv BgsLocal.priorCoversReq
  rw [dif_pos hj]
  have hsh := sib_shares h (m := (e4 j).val + 1) (by simp only [e4]; omega)
  constructor
  · rintro (⟨_, hn⟩ | ⟨_, hle⟩)
    · exact absurd hsh hn
    · exact hle
  · intro hle; exact Or.inr ⟨hsh, hle⟩

/-- `F7(U)` as a count of kept codewords (leaf-independent). -/
def f7k (k : Fin D180.BGS_NK) (U : Finset (Fin 4)) : Nat :=
  (Finset.univ.filter fun k' : Fin D180.BGS_NK => dg k' 4 = 5 ∧ ∀ j ∈ U, dg k' (e4 j) < dg k (e4 j)).card

theorem F7c_eq (tgt : LeafRank) (U : Finset (Fin 4)) : F7c tgt U = f7k tgt.2 U := by
  unfold F7c f7k
  apply Finset.card_bij (fun (x : LeafRank) _ => x.2)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨⟨hs, h4⟩, hf⟩ := hx
    exact ⟨h4, fun j hj => by
      have := hf j hj; rw [cv_sib hs] at this; omega⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have h1 : x.1 = y.1 := by
      apply Fin.ext
      have := congrArg sib (hx.1.1.trans hy.1.1.symm)
      rwa [sib_sib, sib_sib] at this
    exact Prod.ext h1 hxy
  · intro k' hk'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk'
    refine ⟨(⟨sib tgt.1.val, sib_lt tgt.1.isLt⟩, k'), ?_, rfl⟩
    have hs : sib (⟨sib tgt.1.val, sib_lt tgt.1.isLt⟩ : Fin 32).val = tgt.1.val := sib_sib _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨hs, hk'.1⟩, fun j hj hc => ?_⟩
    rw [cv_sib hs] at hc
    change dg tgt.2 (e4 j) ≤ dg k' (e4 j) at hc
    have := hk'.2 j hj; omega

/-- `Fin 4 ↪ Fin 6` (edges `0..3`). -/
def e4emb : Fin 4 ↪ Fin 6 := ⟨e4, fun a b h => Fin.ext (by simpa [e4] using congrArg Fin.val h)⟩

theorem Dc_eq (tgt : LeafRank) (U : Finset (Fin 4)) :
    Dc tgt U = BgsLocal.D_count (bgsUnrank (kr9 tgt.2)) (U.map e4emb) := by
  rw [← BgsLocal.D_count_eq_card_otherFailing tgt.1 (bgsUnrank (kr9 tgt.2)) (U.map e4emb)]
  unfold Dc
  apply Finset.card_bij (fun (x : LeafRank) _ => (x.1, kr9 x.2))
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hx ⊢
    refine ⟨⟨Finset.mem_erase.mpr ⟨hx.1, Finset.mem_univ _⟩, kr9_mem x.2⟩, fun i hi => ?_⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact hx.2 j hj
  · intro x _ y _ hxy
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext hxy.1 (kr9_injective hxy.2)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hl, hr⟩, hf⟩ := hp
    refine ⟨(p.1, keptEquiv9.symm ⟨p.2, hr⟩), ?_, ?_⟩
    · have hk : kr9 (keptEquiv9.symm ⟨p.2, hr⟩) = p.2 := by
        rw [← keptEquiv9_apply, Equiv.apply_symm_apply]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(Finset.mem_erase.mp hl).1, fun j hj hc => hf (e4emb j) (Finset.mem_map_of_mem _ hj) ?_⟩
      unfold cv at hc; rw [hk] at hc; exact hc
    · have hk : kr9 (keptEquiv9.symm ⟨p.2, hr⟩) = p.2 := by
        rw [← keptEquiv9_apply, Equiv.apply_symm_apply]
      simp only [hk]

/-! ### 5. Sum over targets -/

/-- Per-codeword inclusion–exclusion term (`n` active priors). -/
def tk (n : Nat) (k : Fin D180.BGS_NK) : Int :=
  if dg k 5 = 0 then
    ∑ U : Finset (Fin 4), (-1 : Int) ^ U.card * ((f7k k U : Int) *
      (BgsLocal.D_count (bgsUnrank (kr9 k)) (U.map e4emb) : Int) ^ (n - 1))
  else 0

/-- `Num(n) = Σ_k tk n k`. -/
def numGT (n : Nat) : Int := ∑ k : Fin D180.BGS_NK, tk n k

/-- **Excess count over all targets.** `#{(tgt, pri) | gtOnly A tgt pri} ≤ 32 · |A| · Num(|A|) · LRN^(q - |A|)`. -/
theorem gtOnly_total_le {q : Nat} (A : Finset (Fin q)) :
    (∑ tgt : LeafRank, ((Finset.univ.filter fun pri : Fin q → LeafRank => gtOnly A tgt pri).card : Int)) ≤
      32 * (A.card : Int) * numGT A.card * (LRN : Int) ^ (q - A.card) := by
  have hpt : ∀ tgt : LeafRank,
      ((Finset.univ.filter fun pri : Fin q → LeafRank => gtOnly A tgt pri).card : Int) ≤
        (A.card : Int) * (LRN : Int) ^ (q - A.card) * tk A.card tgt.2 := by
    intro tgt
    refine (gtOnly_count_le A tgt).trans (le_of_eq ?_)
    unfold tk
    by_cases h5 : dg tgt.2 5 = 0
    · rw [if_pos h5, if_pos h5, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro U _
      rw [F7c_eq, Dc_eq]; ring
    · rw [if_neg h5, if_neg h5, mul_zero]
  refine (Finset.sum_le_sum fun tgt _ => hpt tgt).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold numGT; push_cast; ring

/-! ### 6. From the target sum to EXT-4's kept list (`keptRanks` → `keptList` → `KD`) -/

/-- `F7(U)` over EXT-4's kept ranks, for a target codeword `e`. -/
def f7E (e : BgsDigits) (U : Finset (Fin 4)) : Nat :=
  (BgsLocal.keptRanks.filter fun r => (bgsUnrank r 4).val = 5 ∧
    ∀ j ∈ U, (bgsUnrank r (e4 j)).val < (e (e4 j)).val).card

/-- The inclusion–exclusion term as a function of the target codeword. -/
def tkE (n : Nat) (e : BgsDigits) : Int :=
  if (e 5).val = 0 then
    ∑ U : Finset (Fin 4), (-1 : Int) ^ U.card * ((f7E e U : Int) *
      (BgsLocal.D_count e (U.map e4emb) : Int) ^ (n - 1))
  else 0

theorem f7k_eq (k : Fin D180.BGS_NK) (U : Finset (Fin 4)) : f7k k U = f7E (bgsUnrank (kr9 k)) U := by
  unfold f7k f7E
  apply Finset.card_bij (fun (k' : Fin D180.BGS_NK) _ => kr9 k')
  · intro k' hk'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
    exact ⟨kr9_mem k', hk'⟩
  · intro a _ b _ h; exact kr9_injective h
  · intro r hr
    simp only [Finset.mem_filter] at hr
    have hk : kr9 (keptEquiv9.symm ⟨r, hr.1⟩) = r := by
      rw [← keptEquiv9_apply, Equiv.apply_symm_apply]
    refine ⟨keptEquiv9.symm ⟨r, hr.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hk⟩
    unfold dg; rw [hk]; exact hr.2

theorem tk_eq (n : Nat) (k : Fin D180.BGS_NK) : tk n k = tkE n (bgsUnrank (kr9 k)) := by
  unfold tk tkE
  by_cases h : dg k 5 = 0
  · rw [if_pos h, if_pos (show (bgsUnrank (kr9 k) 5).val = 0 from h)]
    exact Finset.sum_congr rfl (fun U _ => by rw [f7k_eq])
  · rw [if_neg h, if_neg (show ¬ (bgsUnrank (kr9 k) 5).val = 0 from h)]

theorem numGT_eq_kept (n : Nat) :
    numGT n = ∑ r ∈ BgsLocal.keptRanks, tkE n (bgsUnrank r) := by
  unfold numGT
  simp only [tk_eq]
  rw [← Finset.sum_coe_sort BgsLocal.keptRanks]
  exact Fintype.sum_equiv keptEquiv9 _ _ (fun k => rfl)

/-- List sum over `range`. -/
theorem sum_range_list {M : Type} [AddCommMonoid M] (f : Nat → M) :
    ∀ n, ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]; simp

theorem sum_map_ite_filter {M : Type} [AddCommMonoid M] (p : Nat → Bool) (g : Nat → M) :
    ∀ l : List Nat, (l.map fun i => if p i = true then g i else 0).sum = ((l.filter p).map g).sum := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.filter_cons, List.sum_cons]
    rcases Bool.eq_false_or_eq_true (p a) with h | h
    · simp [h, ih]
    · simp [h, ih]

/-- Sums over EXT-4's kept ranks are sums over `keptList`. -/
theorem sum_keptRanks {M : Type} [AddCommMonoid M] (g : Nat → M) :
    ∑ r ∈ BgsLocal.keptRanks, g r.val = (BgsLocal.keptList.map g).sum := by
  unfold BgsLocal.keptRanks BgsLocal.keptList
  rw [Finset.sum_filter]
  rw [show (∑ r : Fin D180.BGS_N, if D180.Codebook.pcwKeep r.val = true then g r.val else 0) =
      ∑ i ∈ Finset.range D180.BGS_N, (if D180.Codebook.pcwMask.testBit i = true then g i else 0) by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if D180.Codebook.pcwMask.testBit i = true then g i else 0)
      D180.BGS_N]
    rfl]
  rw [sum_range_list, sum_map_ite_filter]

/-- Kernel-friendly counts on digit functions `d` (`d i` = digit `i` of the target). -/
def cntF7 (d : Nat → Nat) (U : Finset (Fin 4)) : Nat :=
  BgsLocal.keptList.countP fun r => decide (BgsLocal.digNat r 4 = 5 ∧ ∀ j ∈ U, BgsLocal.digNat r j.val < d j.val)

def cntA (d : Nat → Nat) (S : Finset (Fin 6)) : Nat :=
  BgsLocal.keptList.countP fun r => decide (∀ i ∈ S, BgsLocal.digNat r i.val < d i.val)

def cntD (d : Nat → Nat) (S : Finset (Fin 6)) : Nat :=
  ∑ j : Fin 5, if (⟨j.val, by omega⟩ : Fin 6) ∈ S then 0
    else 2 ^ (4 - j.val) * cntA d (S.filter fun i : Fin 6 => i.val < j.val)

def tkD (n : Nat) (d : Nat → Nat) : Int :=
  if d 5 = 0 then
    ∑ U : Finset (Fin 4), (-1 : Int) ^ U.card * ((cntF7 d U : Int) * (cntD d (U.map e4emb) : Int) ^ (n - 1))
  else 0

theorem f7E_eq (r : Fin D180.BGS_N) (U : Finset (Fin 4)) :
    f7E (bgsUnrank r) U = cntF7 (BgsLocal.digNat r.val) U := by
  unfold f7E cntF7
  rw [← BgsLocal.card_keptRanks_filter]
  have hx : ∀ (x : Fin D180.BGS_N) (j : Fin 4), (bgsUnrank x (e4 j)).val = BgsLocal.digNat x.val j.val :=
    fun x j => (BgsLocal.digNat_fin x (e4 j)).symm
  rw [Finset.filter_congr (fun x _ => (show ((bgsUnrank x 4).val = 5 ∧
      ∀ j ∈ U, (bgsUnrank x (e4 j)).val < (bgsUnrank r (e4 j)).val) ↔
      decide (BgsLocal.digNat x.val 4 = 5 ∧ ∀ j ∈ U, BgsLocal.digNat x.val j.val < BgsLocal.digNat r.val j.val) = true by
    rw [decide_eq_true_eq, ← BgsLocal.digNat_fin x 4]
    simp only [hx]
    rfl))]

theorem A_count_eq (r : Fin D180.BGS_N) (S : Finset (Fin 6)) :
    BgsLocal.A_count (bgsUnrank r) S = cntA (BgsLocal.digNat r.val) S := by
  unfold BgsLocal.A_count cntA
  rw [← BgsLocal.card_keptRanks_filter]
  rw [Finset.filter_congr (fun x _ => (show (∀ i ∈ S, (bgsUnrank x i).val < (bgsUnrank r i).val) ↔
      decide (∀ i ∈ S, BgsLocal.digNat x.val i.val < BgsLocal.digNat r.val i.val) = true by
    simp only [decide_eq_true_eq, BgsLocal.digNat_fin]))]

theorem D_count_eq (r : Fin D180.BGS_N) (S : Finset (Fin 6)) :
    BgsLocal.D_count (bgsUnrank r) S = cntD (BgsLocal.digNat r.val) S := by
  unfold BgsLocal.D_count cntD
  simp only [A_count_eq]

theorem tkE_eq (n : Nat) (r : Fin D180.BGS_N) : tkE n (bgsUnrank r) = tkD n (BgsLocal.digNat r.val) := by
  unfold tkE tkD
  have h5 : (bgsUnrank r 5).val = BgsLocal.digNat r.val 5 := (BgsLocal.digNat_fin r 5).symm
  rw [h5]
  by_cases h : BgsLocal.digNat r.val 5 = 0
  · rw [if_pos h, if_pos h]
    exact Finset.sum_congr rfl (fun U _ => by rw [f7E_eq, D_count_eq])
  · rw [if_neg h, if_neg h]

theorem numGT_eq_list (n : Nat) :
    numGT n = (BgsLocal.keptList.map fun r => tkD n (BgsLocal.digNat r)).sum := by
  rw [numGT_eq_kept]
  simp only [tkE_eq]
  exact sum_keptRanks (fun r => tkD n (BgsLocal.digNat r))

/-- Digits of a packed `KD` entry (local helper; distinct from `GTKernel2899.dKD`). -/
def dKDLocal (x : Nat) : Nat → Nat := fun i => if i < 6 then BgsLocal.digP x i else 0

theorem tkD_congr (n : Nat) {d d' : Nat → Nat} (h : ∀ i < 6, d i = d' i) : tkD n d = tkD n d' := by
  have hF : ∀ U, cntF7 d U = cntF7 d' U := fun U => by
    unfold cntF7; congr 1; funext r; congr 1; apply propext
    exact and_congr_right fun _ => forall₂_congr fun j _ => by rw [h j.val (by omega)]
  have hA : ∀ S, cntA d S = cntA d' S := fun S => by
    unfold cntA; congr 1; funext r; congr 1; apply propext
    exact forall₂_congr fun i _ => by rw [h i.val i.isLt]
  have hD : ∀ S, cntD d S = cntD d' S := fun S => by unfold cntD; simp only [hA]
  unfold tkD
  rw [h 5 (by decide)]
  simp only [hF, hD]

theorem numGT_eq_KD (n : Nat) : numGT n = (BgsLocal.KD.map fun x => tkD n (dKDLocal x)).sum := by
  rw [numGT_eq_list, ← BgsLocal.KD_rank, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x hx
  exact tkD_congr n (fun i hi => by
    simp only [Function.comp, dKDLocal, if_pos hi]
    exact BgsLocal.digNat_KD x hx i hi)

end ShrincsGolfCandidate.Bgs4.Ext2899.Ext16

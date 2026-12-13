import ShrincsGolfCandidate.Match.J8LemmaS
import ShrincsGolfCandidate.Match.J8RepWeight

/-!
# Gate G2: Abstract Merge-Group Weight Step on Top of `J8LemmaS` (`SmWeight.lean`)

Proves `mergeWeight_step` as an abstract lemma on top of `J8LemmaS` and `J8RepWeight`
for a masked few-time merge group that derives 3 synthesized merge outputs (`Y0, Y1, Y2`)
from 5 raw hash answers (`l3, l4, l5, l6, l7`) along the dependency forest:

```text
  4 ──Y0── 3 ──Y1── 5       6 ──Y2── 7
```

## Components
1. **Tree constants and numeric room**: reuses `PkE.nC`, `PkE.nS`, and `S2769.Security.cE`
   directly from the repository without redefining numerals, and proves the master room
   inequality `2 * nC + nC^2 + 2 * nC * cE ≤ cE`.
2. **Generalized consumption helpers (`step_consume_gen`, `consume_room_gen`)**: extends
   `J8.step_consume` and `J8.consume_room_of_cE` to cover both 1-credit consumption
   (`1 - nC`) and 2-credit consumption (`(1 - nC)^2`).
3. **Dependency forest (`RawLane`, `SynLane`, `synEndpoints`, `forest_bound`)**: proves the
   structural forest bound `|synReady Q| + 1 ≤ |Q|` for every nonempty `Q ⊆ RawLane`.
4. **Disclosure history, R1 stateful guess price (`guessCharge`), and credit counter**:
   models monotone parent disclosure `disc ⊆ Fin 2`, hidden parent sets `hiddenParents`,
   deduplicated R1 guess charging (`mergeGuess_dup`, `trace_mergeGuess_le_sum_charge`),
   and the half-call credit counter `credit = |Q| - |synReady Q| - singleCharged ≥ 0`.
5. **R3 two-answer event (`SynHit`) and `mergeWeight_step`**: defines `RawHit`, `SynHit`,
   `GroupHit`, and `mergeWeight` carrying `(1 - nC)^credit`, proves the fresh-query hit
   bound `Pr[GroupHit'] ≤ (1 + deg) * nC`, proves the general `mergeWeight_step` theorem
   for all fresh queries in any order and any monotone disclosure history (via the 6
   structural transitions, not enumeration), and lifts adaptive players to `J8.GoodW` and
   `J8.lemmaSW_one`.
6. **Product form with `J8.repWeight`**: proves both the single-group product
   `repWeight * mergeWeight` (`prodWeight_step_rep`, `prodWeight_step_merge`) and the
   multi-group product `repWeight * ∏ i, mergeWeight i` (`totalProdWeight_step_rep`,
   `totalProdWeight_step_merge`), moving only one factor per query through the scale `sv`.
7. **GPT's kill test**: explicit step-by-step and 3-step `J8.GoodW` / `J8.lemmaSW_one`
   corollaries for query order `4, 5, 3` with a concealed genuine child and all three
   parent merges disclosed, plus the intervening-signing-disclosure variant and the
   tightest double-consumption (`credit : 2 → 0`) corner.
-/

namespace ShrincsGolfCandidate.J8

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2769.Security (cE)
open Bgs4.Security.WaveD.Kernel (fr fr_add fr_le_fr)
open SpikeJ (SAdv play J)
open SpikeJ.Real (memo)
open J3 (checkFlag)
open J4 (baseGuess baseGuess_le_nS nC_le_nS nC_ne_top nS_ne_top cE_ne_top
  nC_sq_le_nS nC_sq_le_fr256)
open scoped ENNReal

/-! ### 1. Tree constants (`nC`, `nS`, `cE`) and numeric room inequalities -/

theorem nC_le_one : PkE.nC ≤ 1 := by
  refine nC_le_nS.trans ?_
  unfold PkE.nS
  rw [show (1 : ℝ≥0∞) = fr 1 1 by unfold fr; simp]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

theorem nC_mul_cE_le : PkE.nC * cE ≤ fr 1 (2 ^ 255) := by
  refine (mul_le_mul' nC_le_nS cE_le_fr127).trans (le_of_eq ?_)
  unfold PkE.nS
  rw [fr_mul_fr (by positivity)]
  norm_num

/-- Master numeric room inequality for all merge-group credit transitions
(deposit, neutral, 1-credit consumption, and 2-credit consumption):
`2 * nC + nC^2 + 2 * nC * cE ≤ cE`. -/
theorem two_nC_add_room_le_cE :
    2 * PkE.nC + PkE.nC * PkE.nC + 2 * PkE.nC * cE ≤ cE := by
  have h2mul : 2 * PkE.nC * cE ≤ fr 1 (2 ^ 254) := by
    calc 2 * PkE.nC * cE
        = 2 * (PkE.nC * cE) := by rw [mul_assoc]
      _ ≤ 2 * fr 1 (2 ^ 255) := mul_le_mul' le_rfl nC_mul_cE_le
      _ = fr 2 1 * fr 1 (2 ^ 255) := by unfold fr; simp
      _ = fr 2 (2 ^ 255) := by rw [fr_mul_fr (by norm_num)]; norm_num
      _ ≤ fr 1 (2 ^ 254) := fr_le_fr (by norm_num) (by norm_num) (by norm_num)
  have hstep : 2 * PkE.nC + PkE.nC * PkE.nC + 2 * PkE.nC * cE ≤
      (PkE.nC + PkE.nC) + fr 1 (2 ^ 256) + fr 1 (2 ^ 254) :=
    add_le_add (add_le_add (le_of_eq (two_mul PkE.nC)) nC_sq_le_fr256) h2mul
  refine hstep.trans ?_
  rw [PkE.cE_eq]
  unfold PkE.nC
  repeat rw [fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

theorem nC_sq_add_two_nC_le_cE :
    PkE.nC * PkE.nC + 2 * PkE.nC ≤ cE := by
  calc PkE.nC * PkE.nC + 2 * PkE.nC
      = 2 * PkE.nC + PkE.nC * PkE.nC := by ring
    _ ≤ 2 * PkE.nC + PkE.nC * PkE.nC + 2 * PkE.nC * cE := le_self_add
    _ ≤ cE := two_nC_add_room_le_cE

theorem nC_sq_add_two_nC_add_mul_le_cE :
    PkE.nC * PkE.nC + 2 * PkE.nC + PkE.nC * cE ≤ cE := by
  have h1 : PkE.nC * cE ≤ 2 * PkE.nC * cE := by
    calc PkE.nC * cE = 1 * PkE.nC * cE := by rw [one_mul]
      _ ≤ 2 * PkE.nC * cE := mul_le_mul' (mul_le_mul' (by norm_num) le_rfl) le_rfl
  calc PkE.nC * PkE.nC + 2 * PkE.nC + PkE.nC * cE
      = (2 * PkE.nC + PkE.nC * PkE.nC) + PkE.nC * cE := by ring
    _ ≤ (2 * PkE.nC + PkE.nC * PkE.nC) + 2 * PkE.nC * cE := add_le_add le_rfl h1
    _ ≤ cE := two_nC_add_room_le_cE

theorem two_nC_add_mul_le_cE :
    2 * PkE.nC + PkE.nC * cE ≤ cE := by
  calc 2 * PkE.nC + PkE.nC * cE
      ≤ 2 * PkE.nC + PkE.nC * PkE.nC + PkE.nC * cE :=
        add_le_add le_self_add le_rfl
    _ = PkE.nC * PkE.nC + 2 * PkE.nC + PkE.nC * cE := by ring
    _ ≤ cE := nC_sq_add_two_nC_add_mul_le_cE

/-- Exact `ENNReal` identity avoiding negative terms for 2-credit consumption:
`(1 - nC)^2 + 2 * nC = 1 + nC^2`. -/
theorem one_sub_nC_sq_add_two_nC :
    (1 - PkE.nC) ^ 2 + 2 * PkE.nC = 1 + PkE.nC * PkE.nC := by
  have hsum : (1 - PkE.nC) + PkE.nC = 1 := tsub_add_cancel_of_le nC_le_one
  have hsplit : (1 - PkE.nC) * PkE.nC + PkE.nC * PkE.nC = PkE.nC := by
    rw [← add_mul, hsum, one_mul]
  calc (1 - PkE.nC) ^ 2 + 2 * PkE.nC
      = (1 - PkE.nC) * (1 - PkE.nC) + PkE.nC + PkE.nC := by rw [sq, two_mul, add_assoc]
    _ = (1 - PkE.nC) * (1 - PkE.nC) + ((1 - PkE.nC) * PkE.nC + PkE.nC * PkE.nC) + PkE.nC := by
          rw [hsplit]
    _ = (1 - PkE.nC) * ((1 - PkE.nC) + PkE.nC) + PkE.nC + PkE.nC * PkE.nC := by ring
    _ = 1 + PkE.nC * PkE.nC := by rw [hsum, mul_one, hsum]

/-- Effective discount `β = 1 - (1 - nC)^2` for consuming 2 credits is at most `2 * nC`. -/
theorem two_credit_beta_le :
    1 - (1 - PkE.nC) ^ 2 ≤ 2 * PkE.nC := by
  rw [tsub_le_iff_right]
  calc (1 : ℝ≥0∞) ≤ 1 + PkE.nC * PkE.nC := le_self_add
    _ = (1 - PkE.nC) ^ 2 + 2 * PkE.nC := one_sub_nC_sq_add_two_nC.symm
    _ = 2 * PkE.nC + (1 - PkE.nC) ^ 2 := add_comm _ _

/-! ### 2. Generalized credit-consumption helpers on top of `J8LemmaS` -/

/-- Generalized consumption step helper for `J8.GoodW`: when `M = (1 - β) * M'`,
`β ≤ 1`, `M' ≤ 1`, `s ≤ 1`, `g ≤ gs`, `1 - β ≤ q + rRem`, `q * M' ≤ E`, and
`g + rRem ≤ gs + (1 - β) * h`, we obtain `g + s * (((1 - β) * M') * (1 - h)) ≤ gs + s * E`.
Covers both 1-credit (`β = nC`) and 2-credit (`β = 1 - (1 - nC)^2`) consumption. -/
theorem step_consume_gen {g gs h β rRem M' q E s : ℝ≥0∞}
    (hM' : M' ≤ 1) (hs : s ≤ 1)
    (hg : g ≤ gs) (hga : g + rRem ≤ gs + (1 - β) * h)
    (hq : 1 - β ≤ q + rRem) (hE : q * M' ≤ E) :
    g + s * (((1 - β) * M') * (1 - h)) ≤ gs + s * E := by
  set s' := s * M'
  have hs' : s' ≤ 1 := (mul_le_mul' hs hM').trans (by simp)
  suffices hmain : g + s' * ((1 - β) * (1 - h)) ≤ gs + s' * q by
    calc g + s * (((1 - β) * M') * (1 - h))
        = g + s' * ((1 - β) * (1 - h)) := by simp only [s']; ring
      _ ≤ gs + s' * q := hmain
      _ = gs + s * (q * M') := by simp only [s']; ring
      _ ≤ gs + s * E := add_le_add le_rfl (mul_le_mul' le_rfl hE)
  rcases le_total 1 h with hh1 | hh1
  · rw [tsub_eq_zero_of_le hh1, mul_zero, mul_zero, add_zero]
    exact hg.trans le_self_add
  rcases le_total ((1 - β) * (1 - h)) q with hle | hle
  · exact add_le_add hg (mul_le_mul' le_rfl hle)
  · set d := (1 - β) * (1 - h) - q
    have hd_add : q + d = (1 - β) * (1 - h) := add_tsub_cancel_of_le hle
    have hsum : (1 - β) * (1 - h) + (1 - β) * h = 1 - β := by
      rw [← mul_add, tsub_add_cancel_of_le hh1, mul_one]
    have hqt : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
      (hle.trans ((mul_le_mul' tsub_le_self tsub_le_self).trans (by simp)))
    have hht : (1 - β) * h ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
      ((mul_le_mul' tsub_le_self hh1).trans (by simp))
    have hgd : g + d ≤ gs := by
      refine ENNReal.le_of_add_le_add_right (ENNReal.add_ne_top.2 ⟨hqt, hht⟩) ?_
      calc g + d + (q + (1 - β) * h)
          = g + (q + d) + (1 - β) * h := by ring
        _ = g + ((1 - β) * (1 - h) + (1 - β) * h) := by rw [hd_add, add_assoc]
        _ = g + (1 - β) := by rw [hsum]
        _ ≤ g + (q + rRem) := add_le_add le_rfl hq
        _ = (g + rRem) + q := by ring
        _ ≤ (gs + (1 - β) * h) + q := add_le_add hga le_rfl
        _ = gs + (q + (1 - β) * h) := by ring
    calc g + s' * ((1 - β) * (1 - h))
        = g + s' * (q + d) := by rw [hd_add]
      _ = g + (s' * q + s' * d) := by rw [mul_add]
      _ ≤ g + (s' * q + d) := add_le_add le_rfl (add_le_add le_rfl (mul_le_of_le_one_left' hs'))
      _ = (g + d) + s' * q := by ring
      _ ≤ gs + s' * q := add_le_add hgd le_rfl

/-- Derives the generalized consumption budget `g + rRem ≤ gs + (1 - β) * h` from
`g + rRem + β * c ≤ c` and `c ≤ gs + h`, valid for arbitrary `h : ℝ≥0∞`. -/
theorem consume_room_gen {g gs h β rRem c : ℝ≥0∞}
    (hβ : β ≤ 1) (hc_fin : c ≠ ⊤)
    (hroom : g + rRem + β * c ≤ c) (hch : c ≤ gs + h) :
    g + rRem ≤ gs + (1 - β) * h := by
  have h1 : (1 - β) * c ≤ gs + (1 - β) * h := by
    calc (1 - β) * c ≤ (1 - β) * (gs + h) := mul_le_mul' le_rfl hch
      _ = (1 - β) * gs + (1 - β) * h := mul_add _ _ _
      _ ≤ gs + (1 - β) * h := add_le_add (mul_le_of_le_one_left' tsub_le_self) le_rfl
  have h2 : (1 - β) * c + β * c = c := by
    rw [← add_mul, tsub_add_cancel_of_le hβ, one_mul]
  have hβc_fin : β * c ≠ ⊤ :=
    ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hβ) hc_fin
  refine ENNReal.le_of_add_le_add_right hβc_fin ?_
  calc g + rRem + β * c ≤ c := hroom
    _ = (1 - β) * c + β * c := h2.symm
    _ ≤ gs + (1 - β) * h + β * c := add_le_add h1 le_rfl

/-! ### 3. Abstract masked group and dependency forest `4-Y0-3-Y1-5`, `6-Y2-7` -/

/-- The five raw merge lanes queried in a masked group (`3, 4, 5, 6, 7`). -/
inductive RawLane : Type
  | l3 | l4 | l5 | l6 | l7
  deriving DecidableEq, Repr

instance : Fintype RawLane where
  elems := {.l3, .l4, .l5, .l6, .l7}
  complete x := by cases x <;> simp

/-- The three synthesized merge lanes derived from pairs of raw answers (`Y0, Y1, Y2`). -/
inductive SynLane : Type
  | y0 | y1 | y2
  deriving DecidableEq, Repr

instance : Fintype SynLane where
  elems := {.y0, .y1, .y2}
  complete x := by cases x <;> simp

/-- Endpoints of each synthesized lane in the dependency forest `4-Y0-3-Y1-5` and `6-Y2-7`. -/
def synEndpoints : SynLane → RawLane × RawLane
  | .y0 => (.l3, .l4)
  | .y1 => (.l3, .l5)
  | .y2 => (.l6, .l7)

theorem synEndpoints_ne (s : SynLane) : (synEndpoints s).1 ≠ (synEndpoints s).2 := by
  cases s <;> decide

/-- Synthesized lanes incident to a raw lane in the dependency forest. -/
def synNeighbors : RawLane → Finset SynLane
  | .l3 => {.y0, .y1}
  | .l4 => {.y0}
  | .l5 => {.y1}
  | .l6 => {.y2}
  | .l7 => {.y2}

theorem synNeighbors_card_le (v : RawLane) : (synNeighbors v).card ≤ 2 := by
  cases v <;> decide

/-- Synthesized lanes whose two raw endpoints have both been queried in `Q`. -/
def synReady (Q : Finset RawLane) : Finset SynLane :=
  Finset.univ.filter fun s => (synEndpoints s).1 ∈ Q ∧ (synEndpoints s).2 ∈ Q

/-- Synthesized lanes newly completed when fresh raw lane `v` is added to `Q`. -/
def newSyns (Q : Finset RawLane) (v : RawLane) : Finset SynLane :=
  Finset.univ.filter fun s =>
    ((synEndpoints s).1 = v ∧ (synEndpoints s).2 ∈ Q) ∨
    ((synEndpoints s).2 = v ∧ (synEndpoints s).1 ∈ Q)

theorem mem_synReady {Q : Finset RawLane} {s : SynLane} :
    s ∈ synReady Q ↔ (synEndpoints s).1 ∈ Q ∧ (synEndpoints s).2 ∈ Q := by
  simp [synReady]

theorem mem_newSyns {Q : Finset RawLane} {v : RawLane} {s : SynLane} :
    s ∈ newSyns Q v ↔
      ((synEndpoints s).1 = v ∧ (synEndpoints s).2 ∈ Q) ∨
      ((synEndpoints s).2 = v ∧ (synEndpoints s).1 ∈ Q) := by
  simp [newSyns]

theorem synReady_empty : synReady ∅ = ∅ := by
  ext s; simp [mem_synReady]

theorem newSyns_empty (v : RawLane) : newSyns ∅ v = ∅ := by
  ext s; simp [mem_newSyns]

theorem newSyns_subset_neighbors (Q : Finset RawLane) (v : RawLane) :
    newSyns Q v ⊆ synNeighbors v := by
  intro s hs
  rw [mem_newSyns] at hs
  cases s <;> cases v <;> simp_all [synEndpoints, synNeighbors]

theorem newSyns_card_le (Q : Finset RawLane) (v : RawLane) :
    (newSyns Q v).card ≤ 2 :=
  (Finset.card_le_card (newSyns_subset_neighbors Q v)).trans (synNeighbors_card_le v)

theorem synReady_insert {Q : Finset RawLane} {v : RawLane} (hv : v ∉ Q) :
    synReady (insert v Q) = synReady Q ∪ newSyns Q v := by
  ext s
  simp only [mem_synReady, Finset.mem_insert, Finset.mem_union, mem_newSyns]
  have hne := synEndpoints_ne s
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact absurd (h1.trans h2.symm) hne
    · exact .inr (.inl ⟨h1, h2⟩)
    · exact .inr (.inr ⟨h2, h1⟩)
    · exact .inl ⟨h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h1⟩)
    · exact ⟨.inr h1, .inr h2⟩
    · exact ⟨.inl rfl, .inr h2⟩
    · exact ⟨.inr h1, .inl rfl⟩

theorem disjoint_synReady_newSyns {Q : Finset RawLane} {v : RawLane} (hv : v ∉ Q) :
    Disjoint (synReady Q) (newSyns Q v) := by
  rw [Finset.disjoint_left]
  intro s hs1 hs2
  rw [mem_synReady] at hs1
  rw [mem_newSyns] at hs2
  rcases hs2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact hv hs1.1
  · exact hv hs1.2

theorem synReady_insert_card {Q : Finset RawLane} {v : RawLane} (hv : v ∉ Q) :
    (synReady (insert v Q)).card = (synReady Q).card + (newSyns Q v).card := by
  rw [synReady_insert hv, Finset.card_union_of_disjoint (disjoint_synReady_newSyns hv)]

/-- **Structural forest bound** for `4-Y0-3-Y1-5` and `6-Y2-7`: any nonempty queried set
`Q ⊆ RawLane` spans at most `|Q| - 1` synthesized outputs. Proved by component
decomposition into `C1 = {l3, l4, l5}` (edges `Y0, Y1`) and `C2 = {l6, l7}` (edge `Y2`). -/
theorem forest_bound (Q : Finset RawLane) (hne : Q.Nonempty) :
    (synReady Q).card + 1 ≤ Q.card := by
  let C1 : Finset RawLane := {.l3, .l4, .l5}
  let C2 : Finset RawLane := {.l6, .l7}
  let E1 : Finset SynLane := {.y0, .y1}
  let E2 : Finset SynLane := {.y2}
  have hQ_part : Q = (Q ∩ C1) ∪ (Q ∩ C2) := by
    ext v; cases v <;> simp [C1, C2]
  have hQ_disj : Disjoint (Q ∩ C1) (Q ∩ C2) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have h1' := (Finset.mem_inter.1 h1).2
    have h2' := (Finset.mem_inter.1 h2).2
    cases v <;> simp [C1, C2] at h1' h2'
  have hQ_card : Q.card = (Q ∩ C1).card + (Q ∩ C2).card := by
    conv_lhs => rw [hQ_part]
    exact Finset.card_union_of_disjoint hQ_disj
  have hE_part : synReady Q = (synReady Q ∩ E1) ∪ (synReady Q ∩ E2) := by
    ext s; cases s <;> simp [E1, E2]
  have hE_disj : Disjoint (synReady Q ∩ E1) (synReady Q ∩ E2) := by
    rw [Finset.disjoint_left]; intro s h1 h2
    have h1' := (Finset.mem_inter.1 h1).2
    have h2' := (Finset.mem_inter.1 h2).2
    cases s <;> simp [E1, E2] at h1' h2'
  have hE_card : (synReady Q).card = (synReady Q ∩ E1).card + (synReady Q ∩ E2).card := by
    conv_lhs => rw [hE_part]
    exact Finset.card_union_of_disjoint hE_disj
  -- Component 1 (`4-Y0-3-Y1-5`): `|E ∩ E1| ≤ |Q ∩ C1|`, and strict if `Q ∩ C1` is nonempty.
  have hC1 : (synReady Q ∩ E1).card + (if (Q ∩ C1).Nonempty then 1 else 0) ≤ (Q ∩ C1).card := by
    by_cases h3 : RawLane.l3 ∈ Q
    · have hne1 : (Q ∩ C1).Nonempty := ⟨.l3, Finset.mem_inter.2 ⟨h3, by simp [C1]⟩⟩
      rw [if_pos hne1]
      -- Inject `synReady Q ∩ E1` into `(Q ∩ C1).erase .l3` via `y0 ↦ l4`, `y1 ↦ l5`.
      have hcard_er : ((Q ∩ C1).erase .l3).card + 1 = (Q ∩ C1).card :=
        Finset.card_erase_add_one (Finset.mem_inter.2 ⟨h3, by simp [C1]⟩)
      suffices hle : (synReady Q ∩ E1).card ≤ ((Q ∩ C1).erase .l3).card by omega
      refine Finset.card_le_card_of_injOn (fun s => (synEndpoints s).2) ?_ ?_
      · intro s hs
        obtain ⟨hsR, hsE⟩ := Finset.mem_inter.1 hs
        rw [mem_synReady] at hsR
        cases s with
        | y0 =>
          exact Finset.mem_erase.2 ⟨by decide, Finset.mem_inter.2 ⟨hsR.2, by simp [C1, synEndpoints]⟩⟩
        | y1 =>
          exact Finset.mem_erase.2 ⟨by decide, Finset.mem_inter.2 ⟨hsR.2, by simp [C1, synEndpoints]⟩⟩
        | y2 => simp [E1] at hsE
      · intro s1 hs1 s2 hs2 heq
        have h1 := (Finset.mem_inter.1 hs1).2
        have h2 := (Finset.mem_inter.1 hs2).2
        cases s1 <;> cases s2 <;> simp [E1, synEndpoints] at h1 h2 heq ⊢
    · have hE1_empty : synReady Q ∩ E1 = ∅ := by
        ext s; simp only [Finset.mem_inter, mem_synReady, Finset.notMem_empty, iff_false]
        rintro ⟨⟨h1, _⟩, hsE⟩
        cases s <;> simp [E1, synEndpoints] at h1 hsE
        · exact h3 h1
        · exact h3 h1
      rw [hE1_empty, Finset.card_empty, zero_add]
      split_ifs with hne1
      · exact Finset.one_le_card.2 hne1
      · exact Nat.zero_le _
  -- Component 2 (`6-Y2-7`): `|E ∩ E2| ≤ |Q ∩ C2|`, and strict if `Q ∩ C2` is nonempty.
  have hC2 : (synReady Q ∩ E2).card + (if (Q ∩ C2).Nonempty then 1 else 0) ≤ (Q ∩ C2).card := by
    by_cases h6 : RawLane.l6 ∈ Q
    · have hne2 : (Q ∩ C2).Nonempty := ⟨.l6, Finset.mem_inter.2 ⟨h6, by simp [C2]⟩⟩
      rw [if_pos hne2]
      have hcard_er : ((Q ∩ C2).erase .l6).card + 1 = (Q ∩ C2).card :=
        Finset.card_erase_add_one (Finset.mem_inter.2 ⟨h6, by simp [C2]⟩)
      suffices hle : (synReady Q ∩ E2).card ≤ ((Q ∩ C2).erase .l6).card by omega
      refine Finset.card_le_card_of_injOn (fun s => (synEndpoints s).2) ?_ ?_
      · intro s hs
        obtain ⟨hsR, hsE⟩ := Finset.mem_inter.1 hs
        rw [mem_synReady] at hsR
        cases s with
        | y0 => simp [E2] at hsE
        | y1 => simp [E2] at hsE
        | y2 =>
          exact Finset.mem_erase.2 ⟨by decide, Finset.mem_inter.2 ⟨hsR.2, by simp [C2, synEndpoints]⟩⟩
      · intro s1 hs1 s2 hs2 _
        have h1 := (Finset.mem_inter.1 hs1).2
        have h2 := (Finset.mem_inter.1 hs2).2
        cases s1 <;> cases s2 <;> simp [E2] at h1 h2 ⊢
    · have hE2_empty : synReady Q ∩ E2 = ∅ := by
        ext s; simp only [Finset.mem_inter, mem_synReady, Finset.notMem_empty, iff_false]
        rintro ⟨⟨h1, _⟩, hsE⟩
        cases s <;> simp [E2, synEndpoints] at h1 hsE
        exact h6 h1
      rw [hE2_empty, Finset.card_empty, zero_add]
      split_ifs with hne2
      · exact Finset.one_le_card.2 hne2
      · exact Nat.zero_le _
  have hne_either : (Q ∩ C1).Nonempty ∨ (Q ∩ C2).Nonempty := by
    obtain ⟨v, hv⟩ := hne
    rw [hQ_part, Finset.mem_union] at hv
    rcases hv with h1 | h2
    · exact .inl ⟨v, h1⟩
    · exact .inr ⟨v, h2⟩
  rw [hE_card, hQ_card]
  rcases hne_either with h1 | h2
  · rw [if_pos h1] at hC1; omega
  · rw [if_pos h2] at hC2; omega

/-! ### 4. Disclosure set, monotone history, R1 stateful guess price, and credit counter -/

/-- The hidden parent inputs (out of the two child top edges `{0, 1}`) under disclosure set `D`. -/
def hiddenParents (D : Finset (Fin 2)) : Finset (Fin 2) :=
  Finset.univ \ D

theorem hiddenParents_anti {D1 D2 : Finset (Fin 2)} (h : D1 ⊆ D2) :
    hiddenParents D2 ⊆ hiddenParents D1 :=
  Finset.sdiff_subset_sdiff (Finset.Subset.refl _) h

theorem hiddenParents_card_le_two (D : Finset (Fin 2)) :
    (hiddenParents D).card ≤ 2 := by
  calc (hiddenParents D).card ≤ (Finset.univ : Finset (Fin 2)).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = 2 := by decide

/-- Abstract R1 `HiddenMatch` event for a merge group with candidate inputs `xs`
and genuine child top-edge values `trueParents`, under parent disclosure set `D`.
Depends only on `(trueParents, xs, hiddenParents D)` and not on the queried lane. -/
def MergeHiddenMatch {α : Type} (trueParents xs : Fin 2 → α) (D : Finset (Fin 2)) : Prop :=
  (hiddenParents D).Nonempty ∧ ∀ i ∈ hiddenParents D, xs i = trueParents i

/-- **R1 deduplication soundness (`mergeGuess_dup`)**: if two queries in the same merge group
occur under equal hidden parent sets, their `HiddenMatch` events coincide. -/
theorem mergeGuess_dup {α : Type} (trueParents xs : Fin 2 → α) {D1 D2 : Finset (Fin 2)}
    (heq : hiddenParents D1 = hiddenParents D2) :
    MergeHiddenMatch trueParents xs D2 → MergeHiddenMatch trueParents xs D1 := by
  unfold MergeHiddenMatch
  rw [heq]
  exact id

/-- Abstract state of one masked merge group `(pos, r, child, inputs)` along a run.
- `ans`: raw oracle answers recorded so far (each raw lane queried at most once).
- `disc`: current disclosed parent inputs in `Fin 2` (monotonically non-decreasing).
- `seenH`: hidden parent sets at which this group has already been queried. -/
structure GroupState where
  ans : RawLane → Option (BitVec 256)
  disc : Finset (Fin 2)
  seenH : Finset (Finset (Fin 2))

/-- Initial state before any queries or disclosures in the group. -/
def GroupState.init : GroupState :=
  ⟨fun _ => none, ∅, ∅⟩

/-- Advance parent disclosures monotonically (e.g., after an intervening signing request). -/
def GroupState.disclose (st : GroupState) (D' : Finset (Fin 2)) : GroupState :=
  { st with disc := D' }

/-- Record a fresh raw query at lane `v` returning `y : BitVec 256` under current `st.disc`. -/
def GroupState.query (st : GroupState) (v : RawLane) (y : BitVec 256) : GroupState :=
  { ans := Function.update st.ans v (some y)
    disc := st.disc
    seenH := insert (hiddenParents st.disc) st.seenH }

/-- Set of raw lanes queried so far in `st`. -/
def GroupState.queried (st : GroupState) : Finset RawLane :=
  Finset.univ.filter fun l => (st.ans l).isSome

/-- Whether a one-hidden-parent guess (`nC`) has already been charged in this group. -/
def GroupState.hasSingleHidden (st : GroupState) : Prop :=
  ∃ H ∈ st.seenH, H.card = 1

instance (st : GroupState) : Decidable st.hasSingleHidden :=
  inferInstanceAs (Decidable (∃ H ∈ st.seenH, H.card = 1))

/-- Indicator (`0` or `1`) of whether a one-hidden-parent guess has been charged. -/
def GroupState.singleCharged (st : GroupState) : ℕ :=
  if st.hasSingleHidden then 1 else 0

/-- Half-call credit counter: `2k - (k + e) - c1 = k - e - c1`, where `k = |Q|` is the number
of raw queries made, `e = |synReady Q|` is the number of determined synthesized outputs,
and `c1 ∈ {0, 1}` records whether a 1-hidden guess (`nC`) has been charged.
(A 2-hidden guess costs `nC^2`, which is absorbed inside the room `cE - 2 * nC` and takes
0 half-calls of credit.) -/
def GroupState.credit (st : GroupState) : ℕ :=
  st.queried.card - (synReady st.queried).card - st.singleCharged

/-- **R1 stateful guess price** for the next fresh query in `st`:
- `0` if `hiddenParents st.disc` was already queried earlier in this group, or if both parents
  are disclosed (`hiddenParents st.disc = ∅`);
- `PkE.nC` on the first query with one hidden parent;
- `PkE.nC * PkE.nC` on the first query with two hidden parents. -/
noncomputable def GroupState.guessCharge (st : GroupState) : ℝ≥0∞ :=
  let H := hiddenParents st.disc
  if H ∈ st.seenH then 0
  else match H.card with
    | 0 => 0
    | 1 => PkE.nC
    | _ => PkE.nC * PkE.nC

/-- Reachability invariant on `GroupState` induced by monotone disclosure histories:
1. `seenH` is empty iff no raw lane has been queried yet;
2. every previously recorded hidden set `H ∈ seenH` contains the current `hiddenParents disc`. -/
structure GroupState.Valid (st : GroupState) : Prop where
  queried_empty_iff : st.queried = ∅ ↔ st.seenH = ∅
  hidden_sub_seen : ∀ H ∈ st.seenH, hiddenParents st.disc ⊆ H

theorem GroupState.queried_init : GroupState.init.queried = ∅ := by
  ext l; simp [GroupState.queried, GroupState.init]

theorem GroupState.valid_init : GroupState.init.Valid where
  queried_empty_iff := by rw [GroupState.queried_init]; simp [GroupState.init]
  hidden_sub_seen := by intro H hH; simp [GroupState.init] at hH

theorem GroupState.credit_init : GroupState.init.credit = 0 := by
  classical
  unfold GroupState.credit GroupState.singleCharged GroupState.hasSingleHidden
  rw [GroupState.queried_init, synReady_empty]
  simp [GroupState.init]

theorem GroupState.Valid.disclose {st : GroupState} (hv : st.Valid)
    {D' : Finset (Fin 2)} (hsub : st.disc ⊆ D') : (st.disclose D').Valid where
  queried_empty_iff := hv.queried_empty_iff
  hidden_sub_seen := fun H hH => (hiddenParents_anti hsub).trans (hv.hidden_sub_seen H hH)

theorem GroupState.queried_query (st : GroupState) (v : RawLane) (y : BitVec 256) :
    (st.query v y).queried = insert v st.queried := by
  ext l
  unfold GroupState.queried GroupState.query
  rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter]
  by_cases hl : l = v
  · subst hl; simp
  · simp [hl]

theorem GroupState.not_mem_queried_of_none {st : GroupState} {v : RawLane}
    (hfresh : st.ans v = none) : v ∉ st.queried := by
  simp [GroupState.queried, hfresh]

theorem GroupState.Valid.query {st : GroupState} (hv : st.Valid)
    (v : RawLane) (y : BitVec 256) : (st.query v y).Valid where
  queried_empty_iff := by
    rw [GroupState.queried_query]
    simp [GroupState.query]
  hidden_sub_seen := by
    intro H hH
    simp only [GroupState.query, Finset.mem_insert] at hH
    rcases hH with rfl | hH
    · exact Finset.Subset.refl _
    · exact hv.hidden_sub_seen H hH

theorem GroupState.guessCharge_le_nS (st : GroupState) : st.guessCharge ≤ PkE.nS := by
  unfold GroupState.guessCharge
  dsimp only
  split_ifs
  · exact bot_le
  · cases (hiddenParents st.disc).card with
    | zero => exact bot_le
    | succ k =>
      cases k with
      | zero => exact nC_le_nS
      | succ _ => exact nC_sq_le_nS

/-- Under `st.Valid`, if the current hidden set has size 1 and has not been seen before,
then NO 1-hidden set has ever been seen before (`singleCharged = 0`). -/
theorem GroupState.Valid.not_hasSingleHidden_of_fresh_one {st : GroupState} (hv : st.Valid)
    (hcard : (hiddenParents st.disc).card = 1) (hnot : hiddenParents st.disc ∉ st.seenH) :
    ¬ st.hasSingleHidden := by
  rintro ⟨H, hH, hHcard⟩
  have hsub := hv.hidden_sub_seen H hH
  have heq : hiddenParents st.disc = H :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  exact hnot (heq ▸ hH)

/-- Under `st.Valid`, `credit` never underflows in `ℕ`:
`(synReady st.queried).card + st.singleCharged ≤ st.queried.card`. -/
theorem GroupState.Valid.credit_balance {st : GroupState} (hv : st.Valid) :
    (synReady st.queried).card + st.singleCharged ≤ st.queried.card := by
  classical
  by_cases hq : st.queried = ∅
  · have hseen : st.seenH = ∅ := hv.queried_empty_iff.1 hq
    have hno : ¬ st.hasSingleHidden := by
      rintro ⟨H, hH, _⟩; rw [hseen] at hH; exact Finset.notMem_empty H hH
    simp [hq, synReady_empty, GroupState.singleCharged, hno]
  · have hne : st.queried.Nonempty := Finset.nonempty_iff_ne_empty.2 hq
    have hf := forest_bound st.queried hne
    have hs : st.singleCharged ≤ 1 := by
      unfold GroupState.singleCharged; split_ifs <;> omega
    omega

/-- Explicit `2k` accounting identity on every valid state:
`credit + outputs + singleCharged = 2 * k`, where `k = |queried|` and
`outputs = |queried| + |synReady queried|`. -/
theorem GroupState.Valid.credit_eq_two_k {st : GroupState} (hv : st.Valid) :
    st.credit + (st.queried.card + (synReady st.queried).card) + st.singleCharged =
      2 * st.queried.card := by
  have hbal := hv.credit_balance
  unfold GroupState.credit
  omega

/-- Indicator (`0` or `1`) of whether the next query in `st` pays a fresh 1-hidden charge `nC`. -/
def GroupState.deltaOne (st : GroupState) : ℕ :=
  if (hiddenParents st.disc).card = 1 ∧ hiddenParents st.disc ∉ st.seenH then 1 else 0

theorem GroupState.Valid.singleCharged_query {st : GroupState} (hv : st.Valid)
    (v : RawLane) (y : BitVec 256) :
    (st.query v y).singleCharged = st.singleCharged + st.deltaOne := by
  unfold GroupState.singleCharged GroupState.deltaOne
  by_cases hnew : (hiddenParents st.disc).card = 1 ∧ hiddenParents st.disc ∉ st.seenH
  · have hnot : ¬ st.hasSingleHidden := hv.not_hasSingleHidden_of_fresh_one hnew.1 hnew.2
    have hnow : (st.query v y).hasSingleHidden :=
      ⟨hiddenParents st.disc, Finset.mem_insert_self _ _, hnew.1⟩
    rw [if_pos hnow, if_neg hnot, if_pos hnew]
  · rw [if_neg hnew, add_zero]
    have hiff : (st.query v y).hasSingleHidden ↔ st.hasSingleHidden := by
      unfold GroupState.hasSingleHidden
      constructor
      · rintro ⟨H, hH, hHc⟩
        simp only [GroupState.query, Finset.mem_insert] at hH
        rcases hH with rfl | hH
        · by_cases hmem : hiddenParents st.disc ∈ st.seenH
          · exact ⟨hiddenParents st.disc, hmem, hHc⟩
          · exact absurd ⟨hHc, hmem⟩ hnew
        · exact ⟨H, hH, hHc⟩
      · rintro ⟨H, hH, hHc⟩
        exact ⟨H, Finset.mem_insert_of_mem hH, hHc⟩
    by_cases h : st.hasSingleHidden
    · rw [if_pos (hiff.2 h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]

/-- Exact half-call credit conservation law on any fresh query `v` in a valid state:
`credit' + deg(v) + δ1 = credit + 1`. -/
theorem GroupState.Valid.credit_transition {st : GroupState} (hv : st.Valid)
    {v : RawLane} (hfresh : st.ans v = none) (y : BitVec 256) :
    (st.query v y).credit + (newSyns st.queried v).card + st.deltaOne = st.credit + 1 := by
  have hv' : (st.query v y).Valid := hv.query v y
  have hbal := hv.credit_balance
  have hbal' := hv'.credit_balance
  have hnotmem : v ∉ st.queried := st.not_mem_queried_of_none hfresh
  have hqcard : (st.query v y).queried.card = st.queried.card + 1 := by
    rw [GroupState.queried_query, Finset.card_insert_of_notMem hnotmem]
  have hscard : (synReady (st.query v y).queried).card =
      (synReady st.queried).card + (newSyns st.queried v).card := by
    rw [GroupState.queried_query, synReady_insert_card hnotmem]
  have hsingle : (st.query v y).singleCharged = st.singleCharged + st.deltaOne :=
    hv.singleCharged_query v y
  unfold GroupState.credit at *
  omega

/-- Relation between `deltaOne` and `guessCharge`:
- `deltaOne = 1` iff a fresh 1-hidden guess is charged (`guessCharge = PkE.nC`);
- `deltaOne = 0` otherwise (`guessCharge ≤ PkE.nC * PkE.nC`). -/
theorem GroupState.guessCharge_of_deltaOne (st : GroupState) :
    (st.deltaOne = 1 ∧ st.guessCharge = PkE.nC) ∨
    (st.deltaOne = 0 ∧ st.guessCharge ≤ PkE.nC * PkE.nC) := by
  classical
  unfold GroupState.deltaOne GroupState.guessCharge
  by_cases hmem : hiddenParents st.disc ∈ st.seenH
  · right
    simp [hmem]
  · rw [if_neg hmem]
    cases hc : (hiddenParents st.disc).card with
    | zero =>
      right
      simp
    | succ k =>
      cases k with
      | zero =>
        left
        simp [hmem]
      | succ m =>
        right
        simp

/-! #### R1 trace soundness for deduplicated merge guesses -/

/-- Posterior upper bound hypothesis for one masked group's two parent values under `μ`:
each individual hidden parent has point mass `≤ PkE.nC`, and when both are hidden the pair
has joint point mass `≤ PkE.nC * PkE.nC`. -/
structure ParentPosterior {α : Type} (μ : ProbComp (Fin 2 → α)) (xs : Fin 2 → α) : Prop where
  one_le : ∀ i : Fin 2, Pr[fun tp => xs i = tp i | μ] ≤ PkE.nC
  two_le : Pr[fun tp => xs 0 = tp 0 ∧ xs 1 = tp 1 | μ] ≤ PkE.nC * PkE.nC

/-- Single-step R1 guess bound: when `hiddenParents st.disc ∉ st.seenH`, the posterior
probability of `MergeHiddenMatch` is at most `st.guessCharge`. -/
theorem mergeGuess_prob_le {α : Type} {μ : ProbComp (Fin 2 → α)} {xs : Fin 2 → α}
    (hp : ParentPosterior μ xs) (st : GroupState) (hnot : hiddenParents st.disc ∉ st.seenH) :
    Pr[fun tp => MergeHiddenMatch tp xs st.disc | μ] ≤ st.guessCharge := by
  unfold GroupState.guessCharge
  rw [if_neg hnot]
  cases hc : (hiddenParents st.disc).card with
  | zero =>
    have hempty : hiddenParents st.disc = ∅ := Finset.card_eq_zero.1 hc
    rw [probEvent_eq_zero_iff.2 fun tp _ h => by
      obtain ⟨⟨i, hi⟩, _⟩ := h
      rw [hempty] at hi; exact Finset.notMem_empty i hi]
    exact bot_le
  | succ k =>
    cases k with
    | zero =>
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hc
      refine (probEvent_mono fun tp _ h => ?_).trans (hp.one_le i)
      exact h.2 i (by rw [hi]; exact Finset.mem_singleton_self i)
    | succ m =>
      have hle2 := hiddenParents_card_le_two st.disc
      have hm0 : m = 0 := by omega
      subst hm0
      have huniv : hiddenParents st.disc = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using hc)
      refine (probEvent_mono fun tp _ h => ?_).trans hp.two_le
      exact ⟨h.2 0 (by rw [huniv]; simp), h.2 1 (by rw [huniv]; simp)⟩

/-- Accumulate R1 deduplicated guess charges over a disclosure history `Ds : List (Finset (Fin 2))`,
starting from an already-seen set `seen`. -/
noncomputable def r1ChargeSum (seen : Finset (Finset (Fin 2))) : List (Finset (Fin 2)) → ℝ≥0∞
  | [] => 0
  | D :: Ds =>
      let st : GroupState := ⟨fun _ => none, D, seen⟩
      st.guessCharge + r1ChargeSum (insert (hiddenParents D) seen) Ds

/-- **R1 trace soundness**: along any disclosure history `Ds`, the probability that
`MergeHiddenMatch` occurs at SOME query in `Ds` (and not already covered by `seen`) is
bounded by the sum of the R1 deduplicated charges `r1ChargeSum seen Ds` — repeated hidden
sets pay `0` because `mergeGuess_dup` implies the earlier event. -/
theorem trace_mergeGuess_le_sum_charge {α : Type} {μ : ProbComp (Fin 2 → α)} {xs : Fin 2 → α}
    (hp : ParentPosterior μ xs) :
    ∀ (seen : Finset (Finset (Fin 2))) (Ds : List (Finset (Fin 2))),
      Pr[fun tp => ∃ D ∈ Ds, hiddenParents D ∉ seen ∧ MergeHiddenMatch tp xs D | μ] ≤
        r1ChargeSum seen Ds := by
  intro seen Ds
  induction Ds generalizing seen with
  | nil =>
    rw [probEvent_eq_zero_iff.2 fun tp _ h => by obtain ⟨_, h, _⟩ := h; cases h]
    exact bot_le
  | cons D Ds ih =>
    simp only [r1ChargeSum]
    by_cases hmem : hiddenParents D ∈ seen
    · have hzero : (GroupState.mk (fun _ => none) D seen).guessCharge = 0 := by
        unfold GroupState.guessCharge; rw [if_pos hmem]
      rw [hzero, zero_add, Finset.insert_eq_of_mem hmem]
      refine (probEvent_mono fun tp _ h => ?_).trans (ih seen)
      obtain ⟨D', hD', hnot, hm⟩ := h
      rcases List.mem_cons.1 hD' with rfl | hD'
      · exact absurd hmem hnot
      · exact ⟨D', hD', hnot, hm⟩
    · have hsplit :
          Pr[fun tp => ∃ D' ∈ D :: Ds, hiddenParents D' ∉ seen ∧ MergeHiddenMatch tp xs D' | μ] ≤
          Pr[fun tp => MergeHiddenMatch tp xs D | μ] +
          Pr[fun tp => ∃ D' ∈ Ds, hiddenParents D' ∉ insert (hiddenParents D) seen ∧
              MergeHiddenMatch tp xs D' | μ] := by
        refine (probEvent_mono fun tp _ h => ?_).trans (probEvent_or_le μ _ _)
        obtain ⟨D', hD', hnot, hm⟩ := h
        rcases List.mem_cons.1 hD' with rfl | hD'
        · exact .inl hm
        · by_cases heq : hiddenParents D' = hiddenParents D
          · exact .inl (mergeGuess_dup tp xs heq.symm hm)
          · exact .inr ⟨D', hD', by simp [heq, hnot], hm⟩
      exact hsplit.trans (add_le_add
        (mergeGuess_prob_le hp ⟨fun _ => none, D, seen⟩ hmem)
        (ih (insert (hiddenParents D) seen)))

/-- Specialization of `trace_mergeGuess_le_sum_charge` from an empty initial `seen = ∅`. -/
theorem trace_mergeGuess_le_sum_charge_empty {α : Type} {μ : ProbComp (Fin 2 → α)} {xs : Fin 2 → α}
    (hp : ParentPosterior μ xs) (Ds : List (Finset (Fin 2))) :
    Pr[fun tp => ∃ D ∈ Ds, MergeHiddenMatch tp xs D | μ] ≤ r1ChargeSum ∅ Ds := by
  have h := trace_mergeGuess_le_sum_charge hp ∅ Ds
  refine (probEvent_mono fun tp _ ⟨D, hD, hm⟩ => ⟨D, hD, Finset.notMem_empty _, hm⟩).trans h

/-! ### 5. R3 two-answer event (`SynHit`), fresh-query hit bound, and `mergeWeight_step` -/

/-- Abstract oracle/target specification for one masked merge group:
- `rawOut l y`: merge output derived from raw lane `l`'s 256-bit answer `y`;
- `synOut s y1 y2`: synthesized merge output for lane `s` from the raw answers at its
  two endpoints `(synEndpoints s).1` and `(synEndpoints s).2`;
- `rawTarget`, `synTarget`: genuine merge targets for all 8 lanes;
- `raw_mass`, `syn_mass_fst`, `syn_mass_snd`: fresh-answer marginal bounds `≤ PkE.nC`
  (covering both argument orders for every synthesized lane). -/
structure GroupSpec (α : Type) where
  rawOut : RawLane → BitVec 256 → α
  synOut : SynLane → BitVec 256 → BitVec 256 → α
  rawTarget : RawLane → α
  synTarget : SynLane → α
  raw_mass : ∀ (l : RawLane) (g : α),
    Pr[fun y : BitVec 256 => rawOut l y = g | ($ᵗ BitVec 256)] ≤ PkE.nC
  syn_mass_fst : ∀ (s : SynLane) (y2 : BitVec 256) (g : α),
    Pr[fun y1 : BitVec 256 => synOut s y1 y2 = g | ($ᵗ BitVec 256)] ≤ PkE.nC
  syn_mass_snd : ∀ (s : SynLane) (y1 : BitVec 256) (g : α),
    Pr[fun y2 : BitVec 256 => synOut s y1 y2 = g | ($ᵗ BitVec 256)] ≤ PkE.nC

/-- Single-answer hit on one of the 5 raw merge lanes. -/
def RawHit {α : Type} (spec : GroupSpec α) (ans : RawLane → Option (BitVec 256)) : Prop :=
  ∃ l : RawLane, ∃ y : BitVec 256, ans l = some y ∧ spec.rawOut l y = spec.rawTarget l

/-- **R3 two-answer event `SynHit`**: both endpoint raw lanes of a synthesized lane `s`
have been queried and their synthesized output hits `s`'s merge target. -/
def SynHit {α : Type} (spec : GroupSpec α) (ans : RawLane → Option (BitVec 256)) : Prop :=
  ∃ s : SynLane, ∃ y1 y2 : BitVec 256,
    ans (synEndpoints s).1 = some y1 ∧
    ans (synEndpoints s).2 = some y2 ∧
    spec.synOut s y1 y2 = spec.synTarget s

/-- Combined output-or-synthesis strike event for one masked merge group. -/
def GroupHit {α : Type} (spec : GroupSpec α) (ans : RawLane → Option (BitVec 256)) : Prop :=
  RawHit spec ans ∨ SynHit spec ans

theorem groupHit_init {α : Type} (spec : GroupSpec α) :
    ¬ GroupHit spec GroupState.init.ans := by
  rintro (⟨l, y, h, _⟩ | ⟨s, y1, y2, h, _⟩) <;> simp [GroupState.init] at h

theorem groupHit_mono_query {α : Type} (spec : GroupSpec α) {st : GroupState}
    {v : RawLane} (hfresh : st.ans v = none) (y : BitVec 256) :
    GroupHit spec st.ans → GroupHit spec (st.query v y).ans := by
  have hup : ∀ {l : RawLane} {z : BitVec 256}, st.ans l = some z →
      (st.query v y).ans l = some z := by
    intro l z hl
    have hne : l ≠ v := fun e => by subst e; rw [hfresh] at hl; cases hl
    simp [GroupState.query, Function.update_of_ne hne, hl]
  rintro (⟨l, z, hl, ht⟩ | ⟨s, y1, y2, h1, h2, ht⟩)
  · exact .inl ⟨l, z, hup hl, ht⟩
  · exact .inr ⟨s, y1, y2, hup h1, hup h2, ht⟩

/-- Helper: finite union bound over a `Finset` of events on a `ProbComp`. -/
private theorem probEvent_exists_finset_le {β γ : Type} [DecidableEq γ]
    (μ : ProbComp β) (S : Finset γ) (P : γ → β → Prop) (b : ℝ≥0∞)
    (hP : ∀ x ∈ S, Pr[P x | μ] ≤ b) :
    Pr[fun y => ∃ x ∈ S, P x y | μ] ≤ (S.card : ℝ≥0∞) * b := by
  induction S using Finset.induction_on with
  | empty =>
    rw [probEvent_eq_zero_iff.2 fun y _ h => by obtain ⟨_, hx, _⟩ := h; exact Finset.notMem_empty _ hx]
    simp
  | insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    have hsplit : Pr[fun y => ∃ x ∈ insert a S, P x y | μ] ≤
        Pr[P a | μ] + Pr[fun y => ∃ x ∈ S, P x y | μ] := by
      refine (probEvent_mono fun y _ h => ?_).trans (probEvent_or_le μ _ _)
      obtain ⟨x, hx, hpx⟩ := h
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact .inl hpx
      · exact .inr ⟨x, hx, hpx⟩
    exact hsplit.trans (add_le_add (hP a (Finset.mem_insert_self a S))
      (ih fun x hx => hP x (Finset.mem_insert_of_mem hx)))

/-- Fresh-query hit probability bound for one masked merge group:
when `v` is fresh (`st.ans v = none`) and the group has not yet been struck,
the probability that the fresh answer `y` triggers `RawHit ∨ SynHit` is at most
`(1 + (newSyns st.queried v).card) * PkE.nC`. -/
theorem prob_groupHit_step_le {α : Type} (spec : GroupSpec α) (st : GroupState)
    {v : RawLane} (hfresh : st.ans v = none) (hnot : ¬ GroupHit spec st.ans) :
    Pr[fun y : BitVec 256 => GroupHit spec (st.query v y).ans | ($ᵗ BitVec 256)] ≤
      ((1 + (newSyns st.queried v).card : ℕ) : ℝ≥0∞) * PkE.nC := by
  let SynEv : SynLane → BitVec 256 → Prop := fun s y =>
    ∃ y1 y2 : BitVec 256,
      (st.query v y).ans (synEndpoints s).1 = some y1 ∧
      (st.query v y).ans (synEndpoints s).2 = some y2 ∧
      spec.synOut s y1 y2 = spec.synTarget s
  have himp : ∀ y : BitVec 256, GroupHit spec (st.query v y).ans →
      spec.rawOut v y = spec.rawTarget v ∨ ∃ s ∈ newSyns st.queried v, SynEv s y := by
    intro y hy
    rcases hy with ⟨l, z, hl, ht⟩ | ⟨s, y1, y2, h1, h2, ht⟩
    · by_cases hlv : l = v
      · subst hlv
        simp only [GroupState.query, Function.update_self, Option.some.injEq] at hl
        subst hl
        exact .inl ht
      · simp only [GroupState.query, Function.update_of_ne hlv] at hl
        exact absurd (.inl ⟨l, z, hl, ht⟩) hnot
    · by_cases he1 : (synEndpoints s).1 = v
      · have he2 : (synEndpoints s).2 ≠ v := fun e => synEndpoints_ne s (he1.trans e.symm)
        simp only [GroupState.query, Function.update_of_ne he2] at h2
        have hmem2 : (synEndpoints s).2 ∈ st.queried := by
          simp [GroupState.queried, h2]
        refine .inr ⟨s, mem_newSyns.2 (.inl ⟨he1, hmem2⟩), y1, y2, h1, ?_, ht⟩
        simp only [GroupState.query, Function.update_of_ne he2, h2]
      · by_cases he2 : (synEndpoints s).2 = v
        · simp only [GroupState.query, Function.update_of_ne he1] at h1
          have hmem1 : (synEndpoints s).1 ∈ st.queried := by
            simp [GroupState.queried, h1]
          refine .inr ⟨s, mem_newSyns.2 (.inr ⟨he2, hmem1⟩), y1, y2, ?_, h2, ht⟩
          simp only [GroupState.query, Function.update_of_ne he1, h1]
        · simp only [GroupState.query, Function.update_of_ne he1] at h1
          simp only [GroupState.query, Function.update_of_ne he2] at h2
          exact absurd (.inr ⟨s, y1, y2, h1, h2, ht⟩) hnot
  have hSyn_le : ∀ s ∈ newSyns st.queried v, Pr[SynEv s | ($ᵗ BitVec 256)] ≤ PkE.nC := by
    intro s hs
    rw [mem_newSyns] at hs
    rcases hs with ⟨he1, hmem2⟩ | ⟨he2, hmem1⟩
    · have he2 : (synEndpoints s).2 ≠ v := fun e => synEndpoints_ne s (he1.trans e.symm)
      simp only [GroupState.queried, Finset.mem_filter, Finset.mem_univ, true_and] at hmem2
      obtain ⟨y2, hy2⟩ := Option.isSome_iff_exists.1 hmem2
      refine (probEvent_mono fun y _ h => ?_).trans (spec.syn_mass_fst s y2 (spec.synTarget s))
      obtain ⟨a1, a2, h1, h2, ht⟩ := h
      simp only [GroupState.query, he1, Function.update_self, Option.some.injEq] at h1
      simp only [GroupState.query, Function.update_of_ne he2, hy2, Option.some.injEq] at h2
      subst h1; subst h2; exact ht
    · have he1 : (synEndpoints s).1 ≠ v := fun e => synEndpoints_ne s (e.trans he2.symm)
      simp only [GroupState.queried, Finset.mem_filter, Finset.mem_univ, true_and] at hmem1
      obtain ⟨y1, hy1⟩ := Option.isSome_iff_exists.1 hmem1
      refine (probEvent_mono fun y _ h => ?_).trans (spec.syn_mass_snd s y1 (spec.synTarget s))
      obtain ⟨a1, a2, h1, h2, ht⟩ := h
      simp only [GroupState.query, Function.update_of_ne he1, hy1, Option.some.injEq] at h1
      simp only [GroupState.query, he2, Function.update_self, Option.some.injEq] at h2
      subst h1; subst h2; exact ht
  have hor := (probEvent_mono fun y _ hy => himp y hy).trans (probEvent_or_le ($ᵗ BitVec 256) _ _)
  have hfin := probEvent_exists_finset_le ($ᵗ BitVec 256) (newSyns st.queried v) SynEv PkE.nC hSyn_le
  calc Pr[fun y : BitVec 256 => GroupHit spec (st.query v y).ans | ($ᵗ BitVec 256)]
      ≤ Pr[fun y : BitVec 256 => spec.rawOut v y = spec.rawTarget v | ($ᵗ BitVec 256)] +
        Pr[fun y : BitVec 256 => ∃ s ∈ newSyns st.queried v, SynEv s y | ($ᵗ BitVec 256)] := hor
    _ ≤ PkE.nC + ((newSyns st.queried v).card : ℝ≥0∞) * PkE.nC :=
        add_le_add (spec.raw_mass v (spec.rawTarget v)) hfin
    _ = ((1 + (newSyns st.queried v).card : ℕ) : ℝ≥0∞) * PkE.nC := by
        push_cast; ring

/-- Raw credit weight `(1 - nC)^credit` for a masked merge group. -/
noncomputable def mergeRawWeight (st : GroupState) : ℝ≥0∞ :=
  (1 - PkE.nC) ^ st.credit

/-- **R2 state weight** for one masked merge group inside `J8.GoodW`:
`0` once `GroupHit spec st.ans` (`RawHit ∨ SynHit`) has triggered, else `(1 - nC)^credit`. -/
noncomputable def mergeWeight {α : Type} (spec : GroupSpec α) (st : GroupState) : ℝ≥0∞ := by
  classical exact if GroupHit spec st.ans then 0 else mergeRawWeight st

/-- First-hit step flag for a fresh query `v` returning `y` in the masked merge group. -/
noncomputable def mergeFlag {α : Type} (spec : GroupSpec α) (st : GroupState)
    (v : RawLane) (y : BitVec 256) : Bool := by
  classical exact decide (¬ GroupHit spec st.ans ∧ GroupHit spec (st.query v y).ans)

theorem mergeRawWeight_le_one (st : GroupState) : mergeRawWeight st ≤ 1 :=
  pow_le_one₀ (by simp) tsub_le_self

theorem mergeWeight_le_one {α : Type} (spec : GroupSpec α) (st : GroupState) :
    mergeWeight spec st ≤ 1 := by
  classical
  unfold mergeWeight
  split_ifs
  · exact bot_le
  · exact mergeRawWeight_le_one st

theorem mergeWeight_init {α : Type} (spec : GroupSpec α) :
    mergeWeight spec GroupState.init = 1 := by
  classical
  unfold mergeWeight mergeRawWeight
  rw [if_neg (groupHit_init spec), GroupState.credit_init, pow_zero]

/-- Monotone disclosure updates leave `mergeWeight` unchanged. -/
theorem mergeWeight_disclose {α : Type} (spec : GroupSpec α) (st : GroupState)
    (D' : Finset (Fin 2)) :
    mergeWeight spec (st.disclose D') = mergeWeight spec st := rfl

/-- The post-query credit does not depend on the 256-bit oracle answer `y`. -/
theorem GroupState.credit_query_indep (st : GroupState) (v : RawLane) (y1 y2 : BitVec 256) :
    (st.query v y1).credit = (st.query v y2).credit := by
  unfold GroupState.credit GroupState.singleCharged GroupState.hasSingleHidden
  have hq : (st.query v y1).queried = (st.query v y2).queried := by
    rw [GroupState.queried_query, GroupState.queried_query]
  rw [hq]; rfl

/-- **Headline Gate G2 theorem (`mergeWeight_step`)**: analogue of `J8.repWeight_step` for a
masked merge-group call. After any fresh raw query `v` in any order and any valid monotone
disclosure history, the credit weight `(1 - nC)^credit` preserves the `J8.GoodW` per-query
hazard inequality with linear floor `PkE.nS` and any hazard `h` satisfying `cE ≤ PkE.nS + h`,
for any external weight scale `sv ≤ 1`. -/
theorem mergeWeight_step {α : Type} (spec : GroupSpec α) {h : ℝ≥0∞} (hh : h ≠ ⊤)
    (hc : cE ≤ PkE.nS + h) (st : GroupState) (hv : st.Valid)
    (v : RawLane) (hfresh : st.ans v = none) (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    st.guessCharge + sv * (mergeWeight spec st * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if mergeFlag spec st v y then 0
        else mergeWeight spec (st.query v y)) := by
  classical
  by_cases hhit : GroupHit spec st.ans
  · have hzero : mergeWeight spec st = 0 := by unfold mergeWeight; rw [if_pos hhit]
    rw [hzero]
    exact step_zero (st.guessCharge_le_nS)
  · have hW : mergeWeight spec st = mergeRawWeight st := by
      unfold mergeWeight; rw [if_neg hhit]
    rw [hW]
    set M := mergeRawWeight st
    set M' := mergeRawWeight (st.query v 0)
    have hM_le : M ≤ 1 := mergeRawWeight_le_one st
    have hM'_le : M' ≤ 1 := mergeRawWeight_le_one (st.query v 0)
    set qMiss := expectedValue ($ᵗ BitVec 256) fun y =>
      if GroupHit spec (st.query v y).ans then (0 : ℝ≥0∞) else 1
    set E := expectedValue ($ᵗ BitVec 256) (fun y =>
      if mergeFlag spec st v y then 0 else mergeWeight spec (st.query v y))
    have hE_eq : qMiss * M' = E := by
      dsimp only [qMiss, E]
      rw [← expectedValue_mul_const]
      congr 1; funext y
      by_cases hy : GroupHit spec (st.query v y).ans
      · have hfl : mergeFlag spec st v y = true := by
          unfold mergeFlag; exact decide_eq_true ⟨hhit, hy⟩
        simp [hy, hfl]
      · have hfl : mergeFlag spec st v y = false := by
          unfold mergeFlag; exact decide_eq_false fun h => hy h.2
        have hcr : mergeRawWeight (st.query v y) = M' := by
          unfold M' mergeRawWeight
          rw [st.credit_query_indep v y 0]
        simp [hy, hfl, mergeWeight, hcr]
    have hSplit : qMiss + Pr[fun y : BitVec 256 => GroupHit spec (st.query v y).ans | ($ᵗ BitVec 256)] = 1 :=
      pr_split_prop ($ᵗ BitVec 256) (fun y => GroupHit spec (st.query v y).ans)
    have hqMiss_le : qMiss ≤ 1 := by
      calc qMiss ≤ qMiss + Pr[fun y : BitVec 256 => GroupHit spec (st.query v y).ans | ($ᵗ BitVec 256)] :=
            le_self_add
        _ = 1 := hSplit
    have hHitProb := prob_groupHit_step_le spec st hfresh hhit
    have hq_gen : 1 ≤ qMiss + ((1 + (newSyns st.queried v).card : ℕ) : ℝ≥0∞) * PkE.nC := by
      rw [← hSplit]; exact add_le_add le_rfl hHitProb
    have htr := hv.credit_transition hfresh 0
    have hdeg_le : (newSyns st.queried v).card ≤ 2 := newSyns_card_le st.queried v
    have h2nC_fin : 2 * PkE.nC ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) nC_ne_top
    -- Structural split on `(δ1 ∈ {0, 1}, deg(v) ∈ {0, 1, 2})`: 6 cases covering all transitions.
    rcases st.guessCharge_of_deltaOne with ⟨hd1, hg_eq⟩ | ⟨hd0, hg_le⟩
    · -- Fresh 1-hidden guess charged (`δ1 = 1`, `g = PkE.nC`).
      rw [hd1] at htr
      have hdeg_cases : (newSyns st.queried v).card = 0 ∨
          (newSyns st.queried v).card = 1 ∨ (newSyns st.queried v).card = 2 := by omega
      rcases hdeg_cases with hd | hd | hd
      · -- Case C1: `δ1 = 1, d = 0` (`m = 1`, credit unchanged `M' = M`).
        rw [hd] at htr hq_gen
        have hcr : (st.query v 0).credit = st.credit := by omega
        have hM_eq : M' = M := by unfold M M' mergeRawWeight; rw [hcr]
        have hq1 : 1 ≤ qMiss + PkE.nC := by simpa using hq_gen
        have hE_ge : M ≤ E + PkE.nC * M := by
          rw [← hE_eq, hM_eq, ← add_mul]
          calc M = 1 * M := (one_mul M).symm
            _ ≤ (qMiss + PkE.nC) * M := mul_le_mul' hq1 le_rfl
        have hgo : st.guessCharge + PkE.nC ≤ PkE.nS + h := by
          rw [hg_eq]; exact PkE.chain_chain.trans hc
        exact step_scaled hM_le hsv hh st.guessCharge_le_nS hgo hE_ge
      · -- Case C2: `δ1 = 1, d = 1` (`m = 2`, consume 1 credit `M = (1 - nC) * M'`).
        rw [hd] at htr hq_gen
        have hcr : st.credit = (st.query v 0).credit + 1 := by omega
        have hM_fac : M = (1 - PkE.nC) * M' := by
          unfold M M' mergeRawWeight; rw [hcr, pow_succ']
        have hq2 : 1 ≤ qMiss + 2 * PkE.nC := by
          simpa [Nat.cast_add, Nat.cast_one, one_add_one_eq_two] using hq_gen
        have hq_sub : 1 - PkE.nC ≤ qMiss + PkE.nC := by
          refine ENNReal.le_of_add_le_add_right nC_ne_top ?_
          rw [tsub_add_cancel_of_le nC_le_one]
          calc (1 : ℝ≥0∞) ≤ qMiss + 2 * PkE.nC := hq2
            _ = qMiss + PkE.nC + PkE.nC := by rw [two_mul, add_assoc]
        have hroom : st.guessCharge + PkE.nC + PkE.nC * cE ≤ cE := by
          rw [hg_eq, ← two_mul]; exact two_nC_add_mul_le_cE
        have hga := consume_room_gen nC_le_one cE_ne_top hroom hc
        rw [hM_fac]
        exact step_consume_gen hM'_le hsv st.guessCharge_le_nS hga hq_sub hE_eq.le
      · -- Case C3: `δ1 = 1, d = 2` (`m = 3`, consume 2 credits `M = (1 - nC)^2 * M'`).
        rw [hd] at htr hq_gen
        have hcr : st.credit = (st.query v 0).credit + 2 := by omega
        have hM_fac : M = (1 - PkE.nC) ^ 2 * M' := by
          unfold M M' mergeRawWeight; rw [hcr, pow_add, mul_comm]
        have hq3 : 1 ≤ qMiss + 3 * PkE.nC := by
          have h3 : ((1 + 2 : ℕ) : ℝ≥0∞) = (3 : ℝ≥0∞) := by norm_num
          rw [h3] at hq_gen; exact hq_gen
        set β := 1 - (1 - PkE.nC) ^ 2
        have hβ_le_one : β ≤ 1 := tsub_le_self
        have h1_sub_β : 1 - β = (1 - PkE.nC) ^ 2 :=
          ENNReal.sub_sub_cancel ENNReal.one_ne_top (pow_le_one₀ (by simp) tsub_le_self)
        have hq_sub : 1 - β ≤ qMiss + (PkE.nC + PkE.nC * PkE.nC) := by
          rw [h1_sub_β]
          refine ENNReal.le_of_add_le_add_right h2nC_fin ?_
          rw [one_sub_nC_sq_add_two_nC]
          calc 1 + PkE.nC * PkE.nC
              ≤ (qMiss + 3 * PkE.nC) + PkE.nC * PkE.nC := add_le_add hq3 le_rfl
            _ = qMiss + (PkE.nC + PkE.nC * PkE.nC) + 2 * PkE.nC := by ring
        have hroom : st.guessCharge + (PkE.nC + PkE.nC * PkE.nC) + β * cE ≤ cE := by
          rw [hg_eq]
          calc PkE.nC + (PkE.nC + PkE.nC * PkE.nC) + β * cE
              ≤ PkE.nC + (PkE.nC + PkE.nC * PkE.nC) + (2 * PkE.nC) * cE :=
                add_le_add le_rfl (mul_le_mul' two_credit_beta_le le_rfl)
            _ = 2 * PkE.nC + PkE.nC * PkE.nC + 2 * PkE.nC * cE := by ring
            _ ≤ cE := two_nC_add_room_le_cE
        have hga := consume_room_gen hβ_le_one cE_ne_top hroom hc
        rw [hM_fac, ← h1_sub_β]
        exact step_consume_gen hM'_le hsv st.guessCharge_le_nS hga hq_sub hE_eq.le
    · -- No fresh 1-hidden guess (`δ1 = 0`, `g ≤ PkE.nC * PkE.nC`).
      rw [hd0] at htr
      have hdeg_cases : (newSyns st.queried v).card = 0 ∨
          (newSyns st.queried v).card = 1 ∨ (newSyns st.queried v).card = 2 := by omega
      rcases hdeg_cases with hd | hd | hd
      · -- Case A1/B1: `δ1 = 0, d = 0` (`m = 1`, deposit 1 credit `M' = (1 - nC) * M`).
        rw [hd] at htr hq_gen
        have hcr : (st.query v 0).credit = st.credit + 1 := by omega
        have hM'_fac : M' = (1 - PkE.nC) * M := by
          unfold M M' mergeRawWeight; rw [hcr, pow_succ']
        have hq1 : 1 ≤ qMiss + PkE.nC := by simpa using hq_gen
        have h1_le : 1 ≤ qMiss * (1 - PkE.nC) + 2 * PkE.nC := by
          calc (1 : ℝ≥0∞)
              ≤ qMiss + PkE.nC := hq1
            _ = qMiss * (1 - PkE.nC) + qMiss * PkE.nC + PkE.nC := by
                  rw [← mul_add, tsub_add_cancel_of_le nC_le_one, mul_one]
            _ ≤ qMiss * (1 - PkE.nC) + 1 * PkE.nC + PkE.nC :=
                  add_le_add (add_le_add le_rfl (mul_le_mul' hqMiss_le le_rfl)) le_rfl
            _ = qMiss * (1 - PkE.nC) + 2 * PkE.nC := by rw [one_mul, add_assoc, ← two_mul]
        have hE_ge : M ≤ E + (2 * PkE.nC) * M := by
          calc M = 1 * M := (one_mul M).symm
            _ ≤ (qMiss * (1 - PkE.nC) + 2 * PkE.nC) * M := mul_le_mul' h1_le le_rfl
            _ = qMiss * ((1 - PkE.nC) * M) + (2 * PkE.nC) * M := by rw [add_mul, mul_assoc]
            _ = E + (2 * PkE.nC) * M := by rw [← hM'_fac, hE_eq]
        have hgo : st.guessCharge + 2 * PkE.nC ≤ PkE.nS + h :=
          ((add_le_add hg_le le_rfl).trans nC_sq_add_two_nC_le_cE).trans hc
        exact step_scaled hM_le hsv hh st.guessCharge_le_nS hgo hE_ge
      · -- Case A2: `δ1 = 0, d = 1` (`m = 2`, credit unchanged `M' = M`).
        rw [hd] at htr hq_gen
        have hcr : (st.query v 0).credit = st.credit := by omega
        have hM_eq : M' = M := by unfold M M' mergeRawWeight; rw [hcr]
        have hq2 : 1 ≤ qMiss + 2 * PkE.nC := by
          simpa [Nat.cast_add, Nat.cast_one, one_add_one_eq_two] using hq_gen
        have hE_ge : M ≤ E + (2 * PkE.nC) * M := by
          rw [← hE_eq, hM_eq, ← add_mul]
          calc M = 1 * M := (one_mul M).symm
            _ ≤ (qMiss + 2 * PkE.nC) * M := mul_le_mul' hq2 le_rfl
        have hgo : st.guessCharge + 2 * PkE.nC ≤ PkE.nS + h :=
          ((add_le_add hg_le le_rfl).trans nC_sq_add_two_nC_le_cE).trans hc
        exact step_scaled hM_le hsv hh st.guessCharge_le_nS hgo hE_ge
      · -- Case A3: `δ1 = 0, d = 2` (`m = 3`, consume 1 credit `M = (1 - nC) * M'`).
        rw [hd] at htr hq_gen
        have hcr : st.credit = (st.query v 0).credit + 1 := by omega
        have hM_fac : M = (1 - PkE.nC) * M' := by
          unfold M M' mergeRawWeight; rw [hcr, pow_succ']
        have hq3 : 1 ≤ qMiss + 3 * PkE.nC := by
          have h3 : ((1 + 2 : ℕ) : ℝ≥0∞) = (3 : ℝ≥0∞) := by norm_num
          rw [h3] at hq_gen; exact hq_gen
        have hq_sub : 1 - PkE.nC ≤ qMiss + 2 * PkE.nC := by
          refine ENNReal.le_of_add_le_add_right nC_ne_top ?_
          rw [tsub_add_cancel_of_le nC_le_one]
          calc (1 : ℝ≥0∞) ≤ qMiss + 3 * PkE.nC := hq3
            _ = qMiss + 2 * PkE.nC + PkE.nC := by ring
        have hroom : st.guessCharge + 2 * PkE.nC + PkE.nC * cE ≤ cE :=
          (add_le_add (add_le_add hg_le le_rfl) le_rfl).trans nC_sq_add_two_nC_add_mul_le_cE
        have hga := consume_room_gen nC_le_one cE_ne_top hroom hc
        rw [hM_fac]
        exact step_consume_gen hM'_le hsv st.guessCharge_le_nS hga hq_sub hE_eq.le

/-! #### Lifting an adaptive masked-group player to `J8.GoodW` and `J8.lemmaSW_one` -/

/-- Adaptive adversary interacting with one masked merge group: it may stop, advance the
monotone parent disclosure set (modeling intervening signing queries), or make a fresh
raw merge query `v` and branch adaptively on the 256-bit oracle answer `y`. -/
inductive GroupAdv : Type where
  | stop : GroupAdv
  | disclose (D' : Finset (Fin 2)) (next : GroupAdv) : GroupAdv
  | query (v : RawLane) (next : BitVec 256 → GroupAdv) : GroupAdv

/-- Interpret an adaptive `GroupAdv` as a `SpikeJ.SAdv` game node starting from `st`.
Non-monotone disclosures or duplicate raw queries terminate cleanly as `.done`. -/
noncomputable def GroupAdv.toSAdv {α : Type} (spec : GroupSpec α) (st : GroupState) :
    GroupAdv → SAdv
  | .stop => .done
  | .disclose D' next =>
      if st.disc ⊆ D' then next.toSAdv spec (st.disclose D') else .done
  | .query v next =>
      if st.ans v = none then
        .node ($ᵗ BitVec 256) (mergeFlag spec st v) st.guessCharge
          (fun y => (next y).toSAdv spec (st.query v y))
      else .done

/-- Every adaptive masked-group adversary satisfies `J8.GoodW PkE.nS h (mergeWeight spec st)`. -/
theorem groupAdv_goodW {α : Type} (spec : GroupSpec α) {h : ℝ≥0∞} (hh : h ≠ ⊤)
    (hc : cE ≤ PkE.nS + h) (adv : GroupAdv) :
    ∀ (st : GroupState), st.Valid →
      GoodW PkE.nS h (mergeWeight spec st) (adv.toSAdv spec st) := by
  induction adv with
  | stop =>
    intro st _
    exact mergeWeight_le_one spec st
  | disclose D' next ih =>
    intro st hv
    unfold GroupAdv.toSAdv
    split_ifs with hsub
    · exact ih (st.disclose D') (hv.disclose hsub)
    · exact mergeWeight_le_one spec st
  | query v next ih =>
    intro st hv
    unfold GroupAdv.toSAdv
    split_ifs with hfresh
    · refine ⟨mergeWeight_le_one spec st, st.guessCharge_le_nS,
        fun y => mergeWeight spec (st.query v y),
        fun y => mergeWeight_le_one spec _,
        fun sv hsv => mergeWeight_step spec hh hc st hv v hfresh sv hsv,
        fun y => ih y (st.query v y) (hv.query v y)⟩
    · exact mergeWeight_le_one spec st

/-- Survival bound via `J8.lemmaSW_one`: for any adaptive masked-group adversary `adv`
and query count `n`, `E[1[GroupHit] + Σ guessCharge] ≤ nS * n + (1 - (1 - h)^n)`. -/
theorem groupAdv_survival {α : Type} (spec : GroupSpec α) {h : ℝ≥0∞} (hh : h ≠ ⊤)
    (hc : cE ≤ PkE.nS + h) (adv : GroupAdv) (n : ℕ) :
    expectedValue (play (adv.toSAdv spec GroupState.init) n) J ≤
      PkE.nS * (n : ℝ≥0∞) + (1 - (1 - h) ^ n) := by
  have hg := groupAdv_goodW spec hh hc adv GroupState.init GroupState.valid_init
  rw [mergeWeight_init] at hg
  exact lemmaSW_one PkE.nS h nS_ne_top _ hg n

/-! ### 6. Product form with `J8.repWeight` through the scale `sv` -/

/-- Combined product weight `repWeight * mergeWeight` for one doubled-leaf tracker and
one masked merge group. -/
noncomputable def prodWeight {α : Type} (w : Plant) (raw : CtrTab) (checks : List Check)
    (spec : GroupSpec α) (mst : GroupState) : ℝ≥0∞ :=
  repWeight w raw checks * mergeWeight spec mst

/-- Combined first-hit flag when a non-merge J8 query `q` executes (`mst` unchanged). -/
noncomputable def prodFlagRep {α : Type} (w : Plant) (raw : CtrTab) (spec : GroupSpec α)
    (dst : DetSt) (mst : GroupState) (q : Query) (y : BitVec 256) : Bool := by
  classical
  exact decide (¬ (outOrRepChecks w raw dst.checks ∨ GroupHit spec mst.ans) ∧
    (outOrRepChecks w raw ((dst.sd, dst.sw (wordsOf w.sr raw), q, y) :: dst.checks) ∨
      GroupHit spec mst.ans))

/-- Combined first-hit flag when a masked merge-group query `v` executes (`dst` unchanged). -/
noncomputable def prodFlagMerge {α : Type} (w : Plant) (raw : CtrTab) (spec : GroupSpec α)
    (dst : DetSt) (mst : GroupState) (v : RawLane) (y : BitVec 256) : Bool := by
  classical
  exact decide (¬ (outOrRepChecks w raw dst.checks ∨ GroupHit spec mst.ans) ∧
    (outOrRepChecks w raw dst.checks ∨ GroupHit spec (mst.query v y).ans))

theorem prodWeight_le_one {α : Type} (w : Plant) (raw : CtrTab) (checks : List Check)
    (spec : GroupSpec α) (mst : GroupState) :
    prodWeight w raw checks spec mst ≤ 1 := by
  unfold prodWeight
  exact (mul_le_mul' (repWeight_le_one w raw checks) (mergeWeight_le_one spec mst)).trans (by simp)

theorem prodWeight_init {α : Type} (w : Plant) (raw : CtrTab) (spec : GroupSpec α) :
    prodWeight w raw [] spec GroupState.init = 1 := by
  unfold prodWeight
  rw [repWeight_nil, mergeWeight_init, mul_one]

/-- **Product form (existing J8 query)**: a fresh non-merge J8 query `q` moves ONLY
`repWeight`, multiplying `mergeWeight` into the scale `sv' = sv * mergeWeight ≤ 1`. -/
theorem prodWeight_step_rep {α : Type} (w : Plant) (raw : CtrTab) (spec : GroupSpec α)
    {h : ℝ≥0∞} (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h)
    (dst : DetSt) (mst : GroupState) (q : Query)
    (hmsg : hMsgFrameM q = none) (hmemo : memo dst q = none)
    (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    baseGuess w q + sv * (prodWeight w raw dst.checks spec mst * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if prodFlagRep w raw spec dst mst q y then 0
        else prodWeight w raw (dst.record (wordsOf w.sr raw) q y).checks spec mst) := by
  have hsv' : sv * mergeWeight spec mst ≤ 1 :=
    (mul_le_mul' hsv (mergeWeight_le_one spec mst)).trans (by simp)
  have hstep := repOnly_step w raw hh hc dst q hmsg hmemo (sv * mergeWeight spec mst) hsv'
  have hE_eq : mergeWeight spec mst * expectedValue ($ᵗ BitVec 256) (fun y =>
      if checkFlag w raw (outOrRepChecks w raw) dst q y then 0
      else repWeight w raw (dst.record (wordsOf w.sr raw) q y).checks) =
      expectedValue ($ᵗ BitVec 256) (fun y =>
        if prodFlagRep w raw spec dst mst q y then 0
        else prodWeight w raw (dst.record (wordsOf w.sr raw) q y).checks spec mst) := by
    rw [mul_comm, ← expectedValue_mul_const]
    congr 1; funext y
    by_cases hgm : GroupHit spec mst.ans
    · have hzero : mergeWeight spec mst = 0 := by
        classical unfold mergeWeight; rw [if_pos hgm]
      simp [prodWeight, hzero]
    · have hfl : prodFlagRep w raw spec dst mst q y =
          checkFlag w raw (outOrRepChecks w raw) dst q y := by
        classical
        unfold prodFlagRep checkFlag
        simp [hgm]
      rw [hfl]
      cases checkFlag w raw (outOrRepChecks w raw) dst q y <;> simp [prodWeight]
  calc baseGuess w q + sv * (prodWeight w raw dst.checks spec mst * (1 - h))
      = baseGuess w q + (sv * mergeWeight spec mst) * (repWeight w raw dst.checks * (1 - h)) := by
          unfold prodWeight; ring
    _ ≤ PkE.nS + (sv * mergeWeight spec mst) * expectedValue ($ᵗ BitVec 256) (fun y =>
          if checkFlag w raw (outOrRepChecks w raw) dst q y then 0
          else repWeight w raw (dst.record (wordsOf w.sr raw) q y).checks) := hstep
    _ = PkE.nS + sv * (mergeWeight spec mst * expectedValue ($ᵗ BitVec 256) (fun y =>
          if checkFlag w raw (outOrRepChecks w raw) dst q y then 0
          else repWeight w raw (dst.record (wordsOf w.sr raw) q y).checks)) := by rw [mul_assoc]
    _ = PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
          if prodFlagRep w raw spec dst mst q y then 0
          else prodWeight w raw (dst.record (wordsOf w.sr raw) q y).checks spec mst) := by
          rw [hE_eq]

/-- **Product form (masked merge-group query)**: a fresh masked merge-group query `v` moves
ONLY `mergeWeight`, multiplying `repWeight` into the scale `sv' = sv * repWeight ≤ 1`. -/
theorem prodWeight_step_merge {α : Type} (w : Plant) (raw : CtrTab) (spec : GroupSpec α)
    {h : ℝ≥0∞} (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h)
    (dst : DetSt) (mst : GroupState) (hv : mst.Valid)
    (v : RawLane) (hfresh : mst.ans v = none)
    (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    mst.guessCharge + sv * (prodWeight w raw dst.checks spec mst * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if prodFlagMerge w raw spec dst mst v y then 0
        else prodWeight w raw dst.checks spec (mst.query v y)) := by
  have hsv' : sv * repWeight w raw dst.checks ≤ 1 :=
    (mul_le_mul' hsv (repWeight_le_one w raw dst.checks)).trans (by simp)
  have hstep := mergeWeight_step spec hh hc mst hv v hfresh (sv * repWeight w raw dst.checks) hsv'
  have hE_eq : repWeight w raw dst.checks * expectedValue ($ᵗ BitVec 256) (fun y =>
      if mergeFlag spec mst v y then 0
      else mergeWeight spec (mst.query v y)) =
      expectedValue ($ᵗ BitVec 256) (fun y =>
        if prodFlagMerge w raw spec dst mst v y then 0
        else prodWeight w raw dst.checks spec (mst.query v y)) := by
    rw [mul_comm, ← expectedValue_mul_const]
    congr 1; funext y
    by_cases hrp : outOrRepChecks w raw dst.checks
    · have hzero : repWeight w raw dst.checks = 0 := by
        unfold repWeight; rw [if_pos hrp]
      simp [prodWeight, hzero]
    · have hfl : prodFlagMerge w raw spec dst mst v y = mergeFlag spec mst v y := by
        classical
        unfold prodFlagMerge mergeFlag
        simp [hrp]
      rw [hfl]
      cases mergeFlag spec mst v y <;> simp [prodWeight, mul_comm]
  calc mst.guessCharge + sv * (prodWeight w raw dst.checks spec mst * (1 - h))
      = mst.guessCharge + (sv * repWeight w raw dst.checks) * (mergeWeight spec mst * (1 - h)) := by
          unfold prodWeight; ring
    _ ≤ PkE.nS + (sv * repWeight w raw dst.checks) * expectedValue ($ᵗ BitVec 256) (fun y =>
          if mergeFlag spec mst v y then 0
          else mergeWeight spec (mst.query v y)) := hstep
    _ = PkE.nS + sv * (repWeight w raw dst.checks * expectedValue ($ᵗ BitVec 256) (fun y =>
          if mergeFlag spec mst v y then 0
          else mergeWeight spec (mst.query v y))) := by rw [mul_assoc]
    _ = PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
          if prodFlagMerge w raw spec dst mst v y then 0
          else prodWeight w raw dst.checks spec (mst.query v y)) := by rw [hE_eq]

/-- **Product form (disclosure / signing step)**: advancing parent disclosures leaves
`prodWeight` unchanged. -/
theorem prodWeight_disclose {α : Type} (w : Plant) (raw : CtrTab) (checks : List Check)
    (spec : GroupSpec α) (mst : GroupState) (D' : Finset (Fin 2)) :
    prodWeight w raw checks spec (mst.disclose D') = prodWeight w raw checks spec mst := rfl

/-! #### Multi-group product form across a finite family of masked merge groups -/

private theorem finset_prod_le_one {ι : Type} (S : Finset ι) (f : ι → ℝ≥0∞)
    (hf : ∀ i ∈ S, f i ≤ 1) : ∏ i ∈ S, f i ≤ 1 := by
  let _ : DecidableEq ι := Classical.decEq ι
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    exact (mul_le_mul' (hf a (Finset.mem_insert_self a S))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))).trans (by simp)

/-- Product of merge weights across a finite family `ι` of masked merge groups. -/
noncomputable def allMergeWeight {ι α : Type} [Fintype ι]
    (specs : ι → GroupSpec α) (msts : ι → GroupState) : ℝ≥0∞ :=
  ∏ i : ι, mergeWeight (specs i) (msts i)

/-- Total product weight `repWeight * ∏ i, mergeWeight i`. -/
noncomputable def totalProdWeight {ι α : Type} [Fintype ι]
    (w : Plant) (raw : CtrTab) (checks : List Check)
    (specs : ι → GroupSpec α) (msts : ι → GroupState) : ℝ≥0∞ :=
  repWeight w raw checks * allMergeWeight specs msts

/-- Any masked merge group in the family `ι` has been struck. -/
def AnyGroupHit {ι α : Type} (specs : ι → GroupSpec α) (msts : ι → GroupState) : Prop :=
  ∃ i : ι, GroupHit (specs i) (msts i).ans

/-- Combined first-hit flag across `repWeight` and a finite family `ι` of merge groups
when a non-merge J8 query `q` executes. -/
noncomputable def totalFlagRep {ι α : Type} (w : Plant) (raw : CtrTab)
    (specs : ι → GroupSpec α) (dst : DetSt) (msts : ι → GroupState)
    (q : Query) (y : BitVec 256) : Bool := by
  classical
  exact decide (¬ (outOrRepChecks w raw dst.checks ∨ AnyGroupHit specs msts) ∧
    (outOrRepChecks w raw ((dst.sd, dst.sw (wordsOf w.sr raw), q, y) :: dst.checks) ∨
      AnyGroupHit specs msts))

/-- Combined first-hit flag across `repWeight` and a finite family `ι` of merge groups
when a fresh merge query `v` executes in group `i0`. -/
noncomputable def totalFlagMerge {ι α : Type} [DecidableEq ι] (w : Plant) (raw : CtrTab)
    (specs : ι → GroupSpec α) (dst : DetSt) (msts : ι → GroupState)
    (i0 : ι) (v : RawLane) (y : BitVec 256) : Bool := by
  classical
  exact decide (¬ (outOrRepChecks w raw dst.checks ∨ AnyGroupHit specs msts) ∧
    (outOrRepChecks w raw dst.checks ∨
      AnyGroupHit specs (Function.update msts i0 ((msts i0).query v y))))

theorem allMergeWeight_le_one {ι α : Type} [Fintype ι]
    (specs : ι → GroupSpec α) (msts : ι → GroupState) :
    allMergeWeight specs msts ≤ 1 :=
  finset_prod_le_one Finset.univ _ fun i _ => mergeWeight_le_one (specs i) (msts i)

theorem totalProdWeight_le_one {ι α : Type} [Fintype ι]
    (w : Plant) (raw : CtrTab) (checks : List Check)
    (specs : ι → GroupSpec α) (msts : ι → GroupState) :
    totalProdWeight w raw checks specs msts ≤ 1 :=
  (mul_le_mul' (repWeight_le_one w raw checks) (allMergeWeight_le_one specs msts)).trans (by simp)

theorem totalProdWeight_init {ι α : Type} [Fintype ι]
    (w : Plant) (raw : CtrTab) (specs : ι → GroupSpec α) :
    totalProdWeight w raw [] specs (fun _ => GroupState.init) = 1 := by
  unfold totalProdWeight allMergeWeight
  rw [repWeight_nil, one_mul]
  exact Finset.prod_eq_one fun i _ => mergeWeight_init (specs i)

private theorem allMergeWeight_eq_zero_of_hit {ι α : Type} [Fintype ι]
    (specs : ι → GroupSpec α) (msts : ι → GroupState)
    (h : AnyGroupHit specs msts) : allMergeWeight specs msts = 0 := by
  obtain ⟨i, hi⟩ := h
  unfold allMergeWeight
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  classical unfold mergeWeight; rw [if_pos hi]

/-- **Multi-group product form (existing J8 query)**: moves ONLY `repWeight`, scaling by
`sv * ∏ i, mergeWeight i ≤ 1`. -/
theorem totalProdWeight_step_rep {ι α : Type} [Fintype ι]
    (w : Plant) (raw : CtrTab) (specs : ι → GroupSpec α)
    {h : ℝ≥0∞} (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h)
    (dst : DetSt) (msts : ι → GroupState) (q : Query)
    (hmsg : hMsgFrameM q = none) (hmemo : memo dst q = none)
    (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    baseGuess w q + sv * (totalProdWeight w raw dst.checks specs msts * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if totalFlagRep w raw specs dst msts q y then 0
        else totalProdWeight w raw (dst.record (wordsOf w.sr raw) q y).checks specs msts) := by
  have hsv' : sv * allMergeWeight specs msts ≤ 1 :=
    (mul_le_mul' hsv (allMergeWeight_le_one specs msts)).trans (by simp)
  have hstep := repOnly_step w raw hh hc dst q hmsg hmemo (sv * allMergeWeight specs msts) hsv'
  have hE_eq : allMergeWeight specs msts * expectedValue ($ᵗ BitVec 256) (fun y =>
      if checkFlag w raw (outOrRepChecks w raw) dst q y then 0
      else repWeight w raw (dst.record (wordsOf w.sr raw) q y).checks) =
      expectedValue ($ᵗ BitVec 256) (fun y =>
        if totalFlagRep w raw specs dst msts q y then 0
        else totalProdWeight w raw (dst.record (wordsOf w.sr raw) q y).checks specs msts) := by
    rw [mul_comm, ← expectedValue_mul_const]
    congr 1; funext y
    by_cases hgm : AnyGroupHit specs msts
    · rw [allMergeWeight_eq_zero_of_hit specs msts hgm]
      simp [totalProdWeight, allMergeWeight_eq_zero_of_hit specs msts hgm]
    · have hfl : totalFlagRep w raw specs dst msts q y =
          checkFlag w raw (outOrRepChecks w raw) dst q y := by
        classical unfold totalFlagRep checkFlag; simp [hgm]
      rw [hfl]
      cases checkFlag w raw (outOrRepChecks w raw) dst q y <;> simp [totalProdWeight]
  calc baseGuess w q + sv * (totalProdWeight w raw dst.checks specs msts * (1 - h))
      = baseGuess w q + (sv * allMergeWeight specs msts) * (repWeight w raw dst.checks * (1 - h)) := by
          unfold totalProdWeight; ring
    _ ≤ PkE.nS + (sv * allMergeWeight specs msts) * expectedValue ($ᵗ BitVec 256) (fun y =>
          if checkFlag w raw (outOrRepChecks w raw) dst q y then 0
          else repWeight w raw (dst.record (wordsOf w.sr raw) q y).checks) := hstep
    _ = PkE.nS + sv * (allMergeWeight specs msts * expectedValue ($ᵗ BitVec 256) (fun y =>
          if checkFlag w raw (outOrRepChecks w raw) dst q y then 0
          else repWeight w raw (dst.record (wordsOf w.sr raw) q y).checks)) := by rw [mul_assoc]
    _ = PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
          if totalFlagRep w raw specs dst msts q y then 0
          else totalProdWeight w raw (dst.record (wordsOf w.sr raw) q y).checks specs msts) := by
          rw [hE_eq]

/-- **Multi-group product form (masked merge-group query in group `i0`)**: moves ONLY
`mergeWeight (specs i0) (msts i0)`, scaling by `sv * repWeight * ∏_{i ≠ i0} mergeWeight i ≤ 1`. -/
theorem totalProdWeight_step_merge {ι α : Type} [Fintype ι] [DecidableEq ι]
    (w : Plant) (raw : CtrTab) (specs : ι → GroupSpec α)
    {h : ℝ≥0∞} (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h)
    (dst : DetSt) (msts : ι → GroupState) (i0 : ι) (hv : (msts i0).Valid)
    (v : RawLane) (hfresh : (msts i0).ans v = none)
    (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    (msts i0).guessCharge + sv * (totalProdWeight w raw dst.checks specs msts * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if totalFlagMerge w raw specs dst msts i0 v y then 0
        else totalProdWeight w raw dst.checks specs
          (Function.update msts i0 ((msts i0).query v y))) := by
  set otherMerge : ℝ≥0∞ := ∏ i ∈ Finset.univ.erase i0, mergeWeight (specs i) (msts i)
  have hother_le : otherMerge ≤ 1 :=
    finset_prod_le_one _ _ fun i _ => mergeWeight_le_one (specs i) (msts i)
  have hall_split : allMergeWeight specs msts =
      mergeWeight (specs i0) (msts i0) * otherMerge := by
    unfold allMergeWeight otherMerge
    exact (Finset.mul_prod_erase Finset.univ (fun i => mergeWeight (specs i) (msts i))
      (Finset.mem_univ i0)).symm
  have hall_upd : ∀ y : BitVec 256,
      allMergeWeight specs (Function.update msts i0 ((msts i0).query v y)) =
        mergeWeight (specs i0) ((msts i0).query v y) * otherMerge := by
    intro y
    unfold allMergeWeight otherMerge
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i => mergeWeight (specs i) (Function.update msts i0 ((msts i0).query v y) i))
      (Finset.mem_univ i0), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  set rest : ℝ≥0∞ := repWeight w raw dst.checks * otherMerge
  have hrest_le : rest ≤ 1 :=
    (mul_le_mul' (repWeight_le_one w raw dst.checks) hother_le).trans (by simp)
  have hsv' : sv * rest ≤ 1 := (mul_le_mul' hsv hrest_le).trans (by simp)
  have hstep := mergeWeight_step (specs i0) hh hc (msts i0) hv v hfresh (sv * rest) hsv'
  have hE_eq : rest * expectedValue ($ᵗ BitVec 256) (fun y =>
      if mergeFlag (specs i0) (msts i0) v y then 0
      else mergeWeight (specs i0) ((msts i0).query v y)) =
      expectedValue ($ᵗ BitVec 256) (fun y =>
        if totalFlagMerge w raw specs dst msts i0 v y then 0
        else totalProdWeight w raw dst.checks specs
          (Function.update msts i0 ((msts i0).query v y))) := by
    rw [mul_comm, ← expectedValue_mul_const]
    congr 1; funext y
    by_cases hrp : outOrRepChecks w raw dst.checks
    · have hzero : repWeight w raw dst.checks = 0 := by unfold repWeight; rw [if_pos hrp]
      simp [rest, totalProdWeight, hzero]
    · by_cases hoth : ∃ i ∈ Finset.univ.erase i0, GroupHit (specs i) (msts i).ans
      · obtain ⟨i, hi, hhit⟩ := hoth
        have hzero : otherMerge = 0 :=
          Finset.prod_eq_zero hi (by classical unfold mergeWeight; rw [if_pos hhit])
        simp [rest, totalProdWeight, hall_upd y, hzero]
      · have hno_other : ∀ i, i ≠ i0 → ¬ GroupHit (specs i) (msts i).ans := fun i hne hhit =>
          hoth ⟨i, Finset.mem_erase.2 ⟨hne, Finset.mem_univ i⟩, hhit⟩
        have hfl : totalFlagMerge w raw specs dst msts i0 v y =
            mergeFlag (specs i0) (msts i0) v y := by
          classical
          unfold totalFlagMerge mergeFlag AnyGroupHit
          have h1 : (∃ i, GroupHit (specs i) (msts i).ans) ↔
              GroupHit (specs i0) (msts i0).ans := by
            constructor
            · rintro ⟨i, hi⟩
              by_cases hne : i = i0
              · subst hne; exact hi
              · exact absurd hi (hno_other i hne)
            · intro hi; exact ⟨i0, hi⟩
          have h2 : (∃ i, GroupHit (specs i) (Function.update msts i0 ((msts i0).query v y) i).ans) ↔
              GroupHit (specs i0) ((msts i0).query v y).ans := by
            constructor
            · rintro ⟨i, hi⟩
              by_cases hne : i = i0
              · subst hne; simpa using hi
              · rw [Function.update_of_ne hne] at hi
                exact absurd hi (hno_other i hne)
            · intro hi; exact ⟨i0, by simpa using hi⟩
          simp [hrp, h1, h2]
        rw [hfl]
        cases mergeFlag (specs i0) (msts i0) v y with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, totalProdWeight, hall_upd y, rest]
          ring
  calc (msts i0).guessCharge + sv * (totalProdWeight w raw dst.checks specs msts * (1 - h))
      = (msts i0).guessCharge + (sv * rest) * (mergeWeight (specs i0) (msts i0) * (1 - h)) := by
          unfold totalProdWeight rest; rw [hall_split]; ring
    _ ≤ PkE.nS + (sv * rest) * expectedValue ($ᵗ BitVec 256) (fun y =>
          if mergeFlag (specs i0) (msts i0) v y then 0
          else mergeWeight (specs i0) ((msts i0).query v y)) := hstep
    _ = PkE.nS + sv * (rest * expectedValue ($ᵗ BitVec 256) (fun y =>
          if mergeFlag (specs i0) (msts i0) v y then 0
          else mergeWeight (specs i0) ((msts i0).query v y))) := by rw [mul_assoc]
    _ = PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
          if totalFlagMerge w raw specs dst msts i0 v y then 0
          else totalProdWeight w raw dst.checks specs
            (Function.update msts i0 ((msts i0).query v y))) := by rw [hE_eq]

/-! ### 7. Explicit Corollaries: GPT's Kill Test (`4, 5, 3`) and Disclosure Variants -/

/-- Parent disclosure state for GPT's kill test: parent `0` disclosed, parent `1` concealed
(`hiddenParents = {1}`, one concealed genuine child endpoint). -/
def killDiscOne : Finset (Fin 2) := {0}

/-- Parent disclosure state after an intervening signing request reveals the concealed child:
both parents disclosed (`hiddenParents = ∅`). -/
def killDiscBoth : Finset (Fin 2) := Finset.univ

theorem hiddenParents_killDiscOne : hiddenParents killDiscOne = {1} := by decide
theorem hiddenParents_killDiscBoth : hiddenParents killDiscBoth = ∅ := by decide
theorem hiddenParents_empty : hiddenParents (∅ : Finset (Fin 2)) = Finset.univ := by decide

/-- Explicit 3-step adaptive adversary for GPT's kill test: queries raw lanes in order
`4, 5, 3` under parent disclosure schedule `D1 ⊆ D2 ⊆ D3`. All 8 merge outputs (in
particular all three newly available component-1 targets `X3, Y0, Y1` on query 3, as well
as `X4` and `X5`) are active strike targets in `GroupHit`. -/
def killTestAdv (D1 D2 D3 : Finset (Fin 2)) : GroupAdv :=
  .disclose D1 (.query .l4 fun _ =>
    .disclose D2 (.query .l5 fun _ =>
      .disclose D3 (.query .l3 fun _ => .stop)))

/-- Explicit step-by-step witness for **GPT's kill test** (order `4, 5, 3` with one concealed
genuine child endpoint `killDiscOne = {0}` and all three component-1 parent merges active):
- Step 1 (`l4`): `guessCharge = nC`, `newSyns = ∅` (1 output `X4`), `credit : 0 → 0`;
- Step 2 (`l5`): `guessCharge = 0` (R1 dedupe), `newSyns = ∅` (1 output `X5`), `credit : 0 → 1`
  (banks one unused half-call `(1 - nC)`);
- Step 3 (`l3`): `guessCharge = 0` (R1 dedupe), `newSyns = {Y0, Y1}` (3 active outputs
  `X3, Y0, Y1`), `credit : 1 → 0` (consumes the banked half-call);
and all three steps satisfy `mergeWeight_step` with linear floor `PkE.nS` and any hazard `h`
satisfying `cE ≤ PkE.nS + h`. -/
theorem gpt_killTest_steps {α : Type} (spec : GroupSpec α) {h : ℝ≥0∞} (hh : h ≠ ⊤)
    (hc : cE ≤ PkE.nS + h) (y4 y5 y3 : BitVec 256) (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    let st0 := GroupState.init.disclose killDiscOne
    let st1 := st0.query .l4 y4
    let st2 := st1.query .l5 y5
    let st3 := st2.query .l3 y3
    st0.guessCharge = PkE.nC ∧ st1.guessCharge = 0 ∧ st2.guessCharge = 0 ∧
    newSyns st0.queried .l4 = ∅ ∧
    newSyns st1.queried .l5 = ∅ ∧
    newSyns st2.queried .l3 = {.y0, .y1} ∧
    st0.credit = 0 ∧ st1.credit = 0 ∧ st2.credit = 1 ∧ st3.credit = 0 ∧
    (st0.guessCharge + sv * (mergeWeight spec st0 * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if mergeFlag spec st0 .l4 y then 0 else mergeWeight spec (st0.query .l4 y))) ∧
    (st1.guessCharge + sv * (mergeWeight spec st1 * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if mergeFlag spec st1 .l5 y then 0 else mergeWeight spec (st1.query .l5 y))) ∧
    (st2.guessCharge + sv * (mergeWeight spec st2 * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if mergeFlag spec st2 .l3 y then 0 else mergeWeight spec (st2.query .l3 y))) := by
  intro st0 st1 st2 st3
  have hv0 : st0.Valid := GroupState.valid_init.disclose (Finset.empty_subset _)
  have hv1 : st1.Valid := hv0.query .l4 y4
  have hv2 : st2.Valid := hv1.query .l5 y5
  have hf0 : st0.ans .l4 = none := rfl
  have hf1 : st1.ans .l5 = none := by
    simp [st1, st0, GroupState.query, GroupState.disclose, GroupState.init]
  have hf2 : st2.ans .l3 = none := by
    simp [st2, st1, st0, GroupState.query, GroupState.disclose, GroupState.init]
  have hq0 : st0.queried = ∅ := GroupState.queried_init
  have hq1 : st1.queried = {.l4} := by
    rw [GroupState.queried_query, hq0]; simp
  have hq2 : st2.queried = {.l5, .l4} := by
    rw [GroupState.queried_query, hq1]
  have hq3 : st3.queried = {.l3, .l5, .l4} := by
    rw [GroupState.queried_query, hq2]
  have hg0 : st0.guessCharge = PkE.nC := by
    simp [st0, GroupState.guessCharge, GroupState.disclose, GroupState.init,
      hiddenParents_killDiscOne]
  have hg1 : st1.guessCharge = 0 := by
    simp [st1, st0, GroupState.guessCharge, GroupState.query, GroupState.disclose,
      hiddenParents_killDiscOne]
  have hg2 : st2.guessCharge = 0 := by
    simp [st2, st1, st0, GroupState.guessCharge, GroupState.query, GroupState.disclose,
      hiddenParents_killDiscOne]
  have hns0 : newSyns st0.queried .l4 = ∅ := by rw [hq0, newSyns_empty]
  have hns1 : newSyns st1.queried .l5 = ∅ := by
    rw [hq1]; ext s; cases s <;> decide
  have hns2 : newSyns st2.queried .l3 = {.y0, .y1} := by
    rw [hq2]; ext s; cases s <;> decide
  have hc0 : st0.credit = 0 := GroupState.credit_init
  have hc1 : st1.credit = 0 := by
    change (st0.query .l4 y4).credit = 0
    have ht := hv0.credit_transition hf0 y4
    have hd1 : st0.deltaOne = 1 := by
      classical
      simp [st0, GroupState.deltaOne, GroupState.disclose, GroupState.init,
        hiddenParents_killDiscOne]
    rw [hns0, Finset.card_empty, hd1, hc0] at ht; omega
  have hc2 : st2.credit = 1 := by
    change (st1.query .l5 y5).credit = 1
    have ht := hv1.credit_transition hf1 y5
    have hd1 : st1.deltaOne = 0 := by
      classical
      simp [st1, st0, GroupState.deltaOne, GroupState.query, GroupState.disclose,
        hiddenParents_killDiscOne]
    rw [hns1, Finset.card_empty, hd1, hc1] at ht; omega
  have hc3 : st3.credit = 0 := by
    change (st2.query .l3 y3).credit = 0
    have ht := hv2.credit_transition hf2 y3
    have hd1 : st2.deltaOne = 0 := by
      classical
      simp [st2, st1, st0, GroupState.deltaOne, GroupState.query, GroupState.disclose,
        hiddenParents_killDiscOne]
    have hns2c : (newSyns st2.queried .l3).card = 2 := by rw [hns2]; decide
    rw [hns2c, hd1, hc2] at ht; omega
  exact ⟨hg0, hg1, hg2, hns0, hns1, hns2, hc0, hc1, hc2, hc3,
    mergeWeight_step spec hh hc st0 hv0 .l4 hf0 sv hsv,
    mergeWeight_step spec hh hc st1 hv1 .l5 hf1 sv hsv,
    mergeWeight_step spec hh hc st2 hv2 .l3 hf2 sv hsv⟩

/-- On query 3 (`l3`) of GPT's kill test (after `l4` and `l5`), ALL THREE newly available
parent merge targets (`X3`, `Y0`, `Y1`) trigger `GroupHit`. -/
theorem gpt_killTest_step3_triggers {α : Type} (spec : GroupSpec α)
    (y4 y5 y3 : BitVec 256) :
    let st3 := (((GroupState.init.disclose killDiscOne).query .l4 y4).query .l5 y5).query .l3 y3
    (spec.rawOut .l3 y3 = spec.rawTarget .l3 ∨
     spec.synOut .y0 y3 y4 = spec.synTarget .y0 ∨
     spec.synOut .y1 y3 y5 = spec.synTarget .y1) →
    GroupHit spec st3.ans := by
  intro st3 hor
  have ha3 : st3.ans .l3 = some y3 := by
    simp [st3, GroupState.query]
  have ha4 : st3.ans .l4 = some y4 := by
    simp [st3, GroupState.query]
  have ha5 : st3.ans .l5 = some y5 := by
    simp [st3, GroupState.query]
  rcases hor with hx3 | hy0 | hy1
  · exact .inl ⟨.l3, y3, ha3, hx3⟩
  · exact .inr ⟨.y0, y3, y4, ha3, ha4, hy0⟩
  · exact .inr ⟨.y1, y3, y5, ha3, ha5, hy1⟩

/-- **GPT's kill test (`J8.GoodW` form)**: the 3-step `SAdv` for query order `4, 5, 3` with
one concealed genuine child endpoint (`killDiscOne`) satisfies `GoodW PkE.nS h 1`. -/
theorem gpt_killTest_goodW {α : Type} (spec : GroupSpec α) {h : ℝ≥0∞} (hh : h ≠ ⊤)
    (hc : cE ≤ PkE.nS + h) :
    GoodW PkE.nS h 1
      ((killTestAdv killDiscOne killDiscOne killDiscOne).toSAdv spec GroupState.init) := by
  rw [← mergeWeight_init spec]
  exact groupAdv_goodW spec hh hc _ GroupState.init GroupState.valid_init

/-- **GPT's kill test (survival bound via `J8.lemmaSW_one`)**:
`E[1[GroupHit] + Σ guessCharge] ≤ 3 * PkE.nS + (1 - (1 - h)^3)`. -/
theorem gpt_killTest_survival {α : Type} (spec : GroupSpec α) {h : ℝ≥0∞} (hh : h ≠ ⊤)
    (hc : cE ≤ PkE.nS + h) :
    expectedValue
      (play ((killTestAdv killDiscOne killDiscOne killDiscOne).toSAdv spec GroupState.init) 3) J ≤
      PkE.nS * (3 : ℝ≥0∞) + (1 - (1 - h) ^ 3) :=
  groupAdv_survival spec hh hc _ 3

/-- **GPT's kill test, item 4 (intervening signing request reveals the concealed child)**:
whether the signing request reveals the child between queries `4` and `5`, or between
queries `5` and `3`, the exact same 3-step `J8` survival bound holds. -/
theorem gpt_killTest_intervening_sign_survival {α : Type} (spec : GroupSpec α)
    {h : ℝ≥0∞} (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h) :
    expectedValue
      (play ((killTestAdv killDiscOne killDiscBoth killDiscBoth).toSAdv spec GroupState.init) 3) J ≤
      PkE.nS * (3 : ℝ≥0∞) + (1 - (1 - h) ^ 3) ∧
    expectedValue
      (play ((killTestAdv killDiscOne killDiscOne killDiscBoth).toSAdv spec GroupState.init) 3) J ≤
      PkE.nS * (3 : ℝ≥0∞) + (1 - (1 - h) ^ 3) :=
  ⟨groupAdv_survival spec hh hc _ 3, groupAdv_survival spec hh hc _ 3⟩

/-- **Tightest worst-case corner (double credit consumption, `credit : 2 → 0`)**:
order `4, 5, 3` where BOTH child endpoints are concealed during queries `4` and `5`
(`D = ∅`, charging `nC^2` then `0` and banking 2 half-calls `0 → 1 → 2`), then an
intervening signing request reveals ONE child endpoint (`D = {0}`, `H = {1}` fresh!)
immediately before query `3`. Query `3` faces a fresh 1-hidden guess (`nC`) PLUS all
three output targets (`X3, Y0, Y1`), consuming both banked half-calls (`2 → 0`), and
still passes `mergeWeight_step` and the 3-step `J8` survival bound. -/
theorem gpt_killTest_doubleConsume_step3 {α : Type} (spec : GroupSpec α)
    {h : ℝ≥0∞} (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h)
    (y4 y5 y3 : BitVec 256) (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    let st1 := GroupState.init.query .l4 y4
    let st2 := (st1.query .l5 y5).disclose killDiscOne
    let st3 := st2.query .l3 y3
    GroupState.init.guessCharge = PkE.nC * PkE.nC ∧
    st1.guessCharge = 0 ∧
    st2.guessCharge = PkE.nC ∧
    newSyns st2.queried .l3 = {.y0, .y1} ∧
    st1.credit = 1 ∧ st2.credit = 2 ∧ st3.credit = 0 ∧
    (st2.guessCharge + sv * (mergeWeight spec st2 * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if mergeFlag spec st2 .l3 y then 0 else mergeWeight spec (st2.query .l3 y))) := by
  intro st1 st2 st3
  have hv0 : GroupState.init.Valid := GroupState.valid_init
  have hv1 : st1.Valid := hv0.query .l4 y4
  have hv2a : (st1.query .l5 y5).Valid := hv1.query .l5 y5
  have hv2 : st2.Valid := hv2a.disclose (Finset.empty_subset _)
  have hf0 : GroupState.init.ans .l4 = none := rfl
  have hf1 : st1.ans .l5 = none := by simp [st1, GroupState.query, GroupState.init]
  have hf2 : st2.ans .l3 = none := by
    simp [st2, st1, GroupState.query, GroupState.disclose, GroupState.init]
  have hq0 : GroupState.init.queried = ∅ := GroupState.queried_init
  have hq1 : st1.queried = {.l4} := by rw [GroupState.queried_query, hq0]; simp
  have hq2 : st2.queried = {.l5, .l4} := by
    change (st1.query .l5 y5).queried = {.l5, .l4}
    rw [GroupState.queried_query, hq1]
  have hns0 : newSyns GroupState.init.queried .l4 = ∅ := by rw [hq0, newSyns_empty]
  have hns1 : newSyns st1.queried .l5 = ∅ := by rw [hq1]; ext s; cases s <;> decide
  have hns2 : newSyns st2.queried .l3 = {.y0, .y1} := by rw [hq2]; ext s; cases s <;> decide
  have hg0 : GroupState.init.guessCharge = PkE.nC * PkE.nC := by
    simp [GroupState.guessCharge, GroupState.init, hiddenParents_empty]
  have hg1 : st1.guessCharge = 0 := by
    simp [st1, GroupState.guessCharge, GroupState.query, GroupState.init, hiddenParents_empty]
  have hg2 : st2.guessCharge = PkE.nC := by
    have hnot : hiddenParents killDiscOne ∉ st2.seenH := by
      simp [st2, st1, GroupState.disclose, GroupState.query, GroupState.init,
        hiddenParents_killDiscOne, hiddenParents_empty]
    have hdisc : st2.disc = killDiscOne := rfl
    unfold GroupState.guessCharge
    rw [hdisc, if_neg hnot, hiddenParents_killDiscOne]
    simp
  have hc1 : st1.credit = 1 := by
    change (GroupState.init.query .l4 y4).credit = 1
    have ht := hv0.credit_transition hf0 y4
    have hd1 : GroupState.init.deltaOne = 0 := by
      classical simp [GroupState.deltaOne, GroupState.init, hiddenParents_empty]
    rw [hns0, Finset.card_empty, hd1, GroupState.credit_init] at ht; omega
  have hc2 : st2.credit = 2 := by
    change (st1.query .l5 y5).credit = 2
    have ht := hv1.credit_transition hf1 y5
    have hd1 : st1.deltaOne = 0 := by
      classical simp [st1, GroupState.deltaOne, GroupState.query, GroupState.init,
        hiddenParents_empty]
    rw [hns1, Finset.card_empty, hd1, hc1] at ht; omega
  have hc3 : st3.credit = 0 := by
    change (st2.query .l3 y3).credit = 0
    have ht := hv2.credit_transition hf2 y3
    have hd1 : st2.deltaOne = 1 := by
      classical
      have hnot : hiddenParents killDiscOne ∉ st2.seenH := by
        simp [st2, st1, GroupState.disclose, GroupState.query, GroupState.init,
          hiddenParents_killDiscOne, hiddenParents_empty]
      have hdisc : st2.disc = killDiscOne := rfl
      unfold GroupState.deltaOne
      rw [hdisc, if_pos ⟨by rw [hiddenParents_killDiscOne]; decide, hnot⟩]
    have hns2c : (newSyns st2.queried .l3).card = 2 := by rw [hns2]; decide
    rw [hns2c, hd1, hc2] at ht; omega
  exact ⟨hg0, hg1, hg2, hns2, hc1, hc2, hc3,
    mergeWeight_step spec hh hc st2 hv2 .l3 hf2 sv hsv⟩

/-- Full 3-step `J8` survival bound for the double-consumption corner (`D = ∅, ∅, {0}`). -/
theorem gpt_killTest_doubleConsume_survival {α : Type} (spec : GroupSpec α)
    {h : ℝ≥0∞} (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h) :
    expectedValue
      (play ((killTestAdv ∅ ∅ killDiscOne).toSAdv spec GroupState.init) 3) J ≤
      PkE.nS * (3 : ℝ≥0∞) + (1 - (1 - h) ^ 3) :=
  groupAdv_survival spec hh hc _ 3

end ShrincsGolfCandidate.J8

/-! ### 8. Axiom Audit -/

#print axioms ShrincsGolfCandidate.J8.two_nC_add_room_le_cE
#print axioms ShrincsGolfCandidate.J8.step_consume_gen
#print axioms ShrincsGolfCandidate.J8.consume_room_gen
#print axioms ShrincsGolfCandidate.J8.forest_bound
#print axioms ShrincsGolfCandidate.J8.mergeGuess_dup
#print axioms ShrincsGolfCandidate.J8.trace_mergeGuess_le_sum_charge
#print axioms ShrincsGolfCandidate.J8.prob_groupHit_step_le
#print axioms ShrincsGolfCandidate.J8.mergeWeight_step
#print axioms ShrincsGolfCandidate.J8.groupAdv_goodW
#print axioms ShrincsGolfCandidate.J8.groupAdv_survival
#print axioms ShrincsGolfCandidate.J8.prodWeight_step_rep
#print axioms ShrincsGolfCandidate.J8.prodWeight_step_merge
#print axioms ShrincsGolfCandidate.J8.totalProdWeight_step_rep
#print axioms ShrincsGolfCandidate.J8.totalProdWeight_step_merge
#print axioms ShrincsGolfCandidate.J8.gpt_killTest_steps
#print axioms ShrincsGolfCandidate.J8.gpt_killTest_step3_triggers
#print axioms ShrincsGolfCandidate.J8.gpt_killTest_goodW
#print axioms ShrincsGolfCandidate.J8.gpt_killTest_survival
#print axioms ShrincsGolfCandidate.J8.gpt_killTest_intervening_sign_survival
#print axioms ShrincsGolfCandidate.J8.gpt_killTest_doubleConsume_step3
#print axioms ShrincsGolfCandidate.J8.gpt_killTest_doubleConsume_survival

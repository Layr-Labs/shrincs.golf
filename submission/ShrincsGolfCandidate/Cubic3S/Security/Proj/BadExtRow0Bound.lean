import ShrincsGolfCandidate.Cubic3S.Security.CoverGT
import ShrincsGolfCandidate.Lib.PmfUb320
import ShrincsGolfCandidate.Lib.BlindBoundMaxForm
import ShrincsGolfCandidate.Lib.BudgetsInfra
import ShrincsGolfCandidate.Cubic3S.Security.Proj.EarlyTailBridge

/-!
# `Cubic3S` Track S4 · Tail Bound for `BadExtRow0M` (`BadExtRow0Bound.lean`)

Proves the unconditional tail bound on the monotone row-0 external-closure super-event
`BadExtRow0M`:
1. `BadExtRow0M sd`: at some `pos : Fin HT_INST` and half `b : Fin 2`, all 256 row-3 owners
   `{256*b .. 256*b + 255}` satisfy `ownerRootDisclosed sd pos 3 w3`.
2. **Deterministic rectangle lower bound** (`pathBadAt_imp_mod3_sum_ge_14`): for any list
   `ps : List (BitVec PATH_BITS)` with `ps.length ≤ 91`, `PathBadAt ps` implies `F_4.card ≥ 42`,
   and telescoping `F_s.card - F_{s+1}.card ≤ ∑ b : Fin 8, maxRectDelta (Vset ps s) b` over
   `s ∈ {4..16}` forces at least one of the three `3`-separated (independent 9-bit slice)
   classes `{4,7,10,13,16}`, `{5,8,11,14}`, `{6,9,12,15}` to have total rectangle surplus `≥ 14`.
3. **Single-row exponential moment** (`ev_rowDelta_le`): for `q ≤ 91` i.i.d. uniform draws in
   `Fin 512`, `E[(2^15)^(rowDelta V)] ≤ (8/5)^8`, using only the elementary 10-line induction
   `Pr[S ⊆ xs] ≤ (q / 512)^|S|` and a 36-term exact `Nat` certificate.
4. **Independence across 3-separated rows & Markov** (`probEvent_pathBadAt_le`): for `q ≤ 91`,
   `Pr[PathBadAt | sampleList ($ᵗ BitVec PATH_BITS) q] ≤ 3 * (8/5)^40 / 2^210`.
5. **Binomial load mixing (`Q0 = 92`)** (`probEvent_badExtRow0M_le`): for any `dist` supported on
   `S × Uniform(BitVec PATH_BITS)` with `M_PR_FLOOR_BE ≤ S.card` (`126,272,000,000`) and
   `N_LOAD_BE = 2^40 + 2^31 + 2^20`,
   `Pr[BadExtRow0M | sampleList dist N_LOAD_BE] ≤ 2^-144`.
6. **Detached-game transfer** (`detGame_monotone_bad_le`): transports any monotone `Bad : List D → Prop`
   from `detGame P adv Q L` to `sampleList P.dist (L + N)` plus `Pr[N < c.early.length | detGame]`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Proj.BadExt

open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Security.CoverGT
open ShrincsGolfCandidate.Lib.NegAssoc (avg)
open ShrincsGolfCandidate.Lib.PmfUb320
open ShrincsGolfCandidate.Lib.R97ProbBase (evalSPMF_bind_left)
open ShrincsGolfCandidate.Lib.BudgetsInfra (card_bitVec_any)
open ShrincsGolfCandidate.Lib.R97
open scoped BigOperators ENNReal

set_option maxHeartbeats 1200000
set_option maxRecDepth 2048
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

/-! ### 0. Constants, Helper Lemmas & Definition of `BadExtRow0M` -/

/-- Conservative 98% PR survivor floor (matching `OccEval.M_PR_FLOOR`). -/
def M_PR_FLOOR_BE : ℕ := 126272000000

/-- Capped signing load `2^40 + 2^31 + 2^20` (matching `OccEval.N_LOAD`). -/
def N_LOAD_BE : ℕ := 2 ^ 40 + 2 ^ 31 + 2 ^ 20

/-- Monotone super-event of `Disclosed.BadExtRow0`: at some `pos` and half `b ∈ {0, 1}`, all
    `256` row-3 owners `{256*b .. 256*b + 255}` satisfy `ownerRootDisclosed sd pos 3 w3`. -/
def BadExtRow0M (sd : List HMsgOut) : Prop :=
  ∃ (pos : Fin HT_INST) (b : Fin 2),
    ∀ w3 : Fin 256, ownerRootDisclosed sd pos 3 (256 * b.val + w3.val)

def BadExtRow0At (pos : Fin HT_INST) (sd : List HMsgOut) : Prop :=
  ∃ b : Fin 2, ∀ w3 : Fin 256, ownerRootDisclosed sd pos 3 (256 * b.val + w3.val)

theorem badExtRow0M_mono {sd sd' : List HMsgOut} (hsub : ∀ x ∈ sd, x ∈ sd')
    (h : BadExtRow0M sd) : BadExtRow0M sd' := by
  obtain ⟨pos, b, hall⟩ := h
  exact ⟨pos, b, fun w3 => ownerRootDisclosed_mono hsub pos (R_MID - 3) _ (hall w3)⟩

private theorem ev_finset_sum {ι α : Type} (mx : ProbComp α) (s : Finset ι)
    (f : ι → α → ℝ≥0∞) :
    expectedValue mx (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, expectedValue mx (f i) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact ev_const mx 0
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    rw [expectedValue_add, ih]

private theorem card_bitVec_pathBits : Fintype.card (BitVec PATH_BITS) = 2 ^ 53 := by
  simpa [PATH_BITS] using card_bitVec_any PATH_BITS

/-! ### 1. Path-Only Reduction & Deterministic Rectangle Surplus Lower Bound -/

/-- Row owner index extracted directly from `path53`. -/
def pathOwnerAt (p : BitVec PATH_BITS) (s : Nat) : Nat :=
  if s < R_MID then (p.toNat / 2 ^ (50 - 3 * s)) % ftsRowWidth s
  else (p.toNat / 4) % W_FULL

theorem ftsOwnerAt_eq_pathOwnerAt (gd : HMsgOut) (s : Nat) :
    ftsOwnerAt gd s = pathOwnerAt gd.path53 s := by
  unfold ftsOwnerAt pathOwnerAt
  split_ifs <;> rfl

/-- Reverse-depth owner-root disclosure on a list of `BitVec PATH_BITS` paths. -/
def pathRootRev (ps : List (BitVec PATH_BITS)) : Nat → Nat → Prop
  | 0, who => ∃ p ∈ ps, (p.toNat / 4) % W_FULL = who
  | k + 1, who =>
      (∃ p ∈ ps, pathOwnerAt p (R_MID - 1 - k) = who) ∨
      (∀ lf : Fin 8, pathRootRev ps k (childOwner (R_MID - 1 - k) who lf.val))

theorem ownerRootDisclosedRev_iff_path (sd : List HMsgOut) (pos : Fin HT_INST) :
    ∀ (k who : Nat),
      ownerRootDisclosedRev sd pos k who ↔
        pathRootRev ((sd.filter (fun gd => decide (gd.pos = pos))).map (·.path53)) k who
  | 0, who => by
    unfold ownerRootDisclosedRev termRootDisclosed pathRootRev ftsTermOwner
    dsimp only
    constructor
    · rintro ⟨p, hp, hpos, hown⟩
      refine ⟨p.path53, ?_, hown⟩
      exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true hpos⟩, rfl⟩
    · rintro ⟨q, hq, hown⟩
      rcases List.mem_map.mp hq with ⟨p, hpf, rfl⟩
      rcases List.mem_filter.mp hpf with ⟨hp, hpos⟩
      exact ⟨p, hp, of_decide_eq_true hpos, hown⟩
  | k + 1, who => by
    unfold ownerRootDisclosedRev pathRootRev
    apply or_congr
    · constructor
      · rintro ⟨p, hp, hpos, hown⟩
        refine ⟨p.path53, List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true hpos⟩, rfl⟩, ?_⟩
        rw [← ftsOwnerAt_eq_pathOwnerAt]; exact hown
      · rintro ⟨q, hq, hown⟩
        rcases List.mem_map.mp hq with ⟨p, hpf, rfl⟩
        rcases List.mem_filter.mp hpf with ⟨hp, hpos⟩
        exact ⟨p, hp, of_decide_eq_true hpos, by rw [ftsOwnerAt_eq_pathOwnerAt]; exact hown⟩
    · exact forall_congr' fun lf => ownerRootDisclosedRev_iff_path sd pos k _

/-- Path-only bad event for a single position. -/
def PathBadAt (ps : List (BitVec PATH_BITS)) : Prop :=
  ∃ b : Fin 2, ∀ w3 : Fin 256, pathRootRev ps (R_MID - 3) (256 * b.val + w3.val)

theorem badExtRow0At_iff_pathBadAt (pos : Fin HT_INST) (sd : List HMsgOut) :
    BadExtRow0At pos sd ↔
      PathBadAt ((sd.filter (fun gd => decide (gd.pos = pos))).map (·.path53)) := by
  unfold BadExtRow0At PathBadAt ownerRootDisclosed
  exact exists_congr fun b => forall_congr' fun w3 => ownerRootDisclosedRev_iff_path sd pos (R_MID - 3) _

/-- 9-bit row slice `(path53 / 2^(50 - 3*s)) % 512` for `s ∈ 2..16`. -/
def rowSlice (p : BitVec PATH_BITS) (s : Nat) : Fin 512 :=
  ⟨(p.toNat / 2 ^ (50 - 3 * s)) % 512, Nat.mod_lt _ (by decide)⟩

theorem pathOwnerAt_eq_rowSlice (p : BitVec PATH_BITS) {s : Nat} (hs2 : 2 ≤ s) (hs16 : s ≤ 16) :
    pathOwnerAt p s = (rowSlice p s).val := by
  unfold pathOwnerAt rowSlice
  by_cases hlt : s < R_MID
  · rw [if_pos hlt]
    have hw : ftsRowWidth s = 512 := by
      match s with
      | 0 | 1 => omega
      | _ + 2 => rfl
    rw [hw]
  · rw [if_neg hlt]
    have h16 : s = 16 := by unfold R_MID at hlt; omega
    subst h16; rfl

/-- Set of 9-bit row-`s` owners directly visited by `ps`. -/
def Vset (ps : List (BitVec PATH_BITS)) (s : Nat) : Finset (Fin 512) :=
  (ps.map (fun p => rowSlice p s)).toFinset

theorem card_Vset_le (ps : List (BitVec PATH_BITS)) (s : Nat) : (Vset ps s).card ≤ ps.length :=
  (List.toFinset_card_le _).trans (by simp)

/-- Pack `(a, b, c) : Fin 8 × Fin 8 × Fin 8` into `Fin 512`. -/
def pack3 (a b c : Fin 8) : Fin 512 :=
  ⟨64 * a.val + 8 * b.val + c.val, by omega⟩

theorem pack3_inj {a1 b1 c1 a2 b2 c2 : Fin 8}
    (h : pack3 a1 b1 c1 = pack3 a2 b2 c2) : a1 = a2 ∧ b1 = b2 ∧ c1 = c2 := by
  have hv := congrArg Fin.val h
  simp only [pack3] at hv
  exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩

/-- Rectangle surplus at a fixed middle nibble `b : Fin 8` for a single row's visited set `V`. -/
def maxRectDelta (V : Finset (Fin 512)) (b : Fin 8) : Nat :=
  Finset.univ.sup fun (p : Finset (Fin 8) × Finset (Fin 8)) =>
    if p.1.Nonempty ∧ p.2.Nonempty ∧ ∀ a ∈ p.1, ∀ c ∈ p.2, pack3 a b c ∈ V then
      p.1.card + p.2.card - 8
    else 0

/-- Total rectangle surplus across `b : Fin 8` for one row. -/
def rowDelta (V : Finset (Fin 512)) : Nat :=
  ∑ b : Fin 8, maxRectDelta V b

/-- Disclosed row-`s` owners (`Finset (Fin 512)`), for `s ∈ 3..16`, and `∅` for `s ≥ 17`. -/
noncomputable def Dset (ps : List (BitVec PATH_BITS)) (s : Nat) : Finset (Fin 512) :=
  by classical exact
    if s ≤ 16 then Finset.univ.filter (fun w : Fin 512 => pathRootRev ps (R_MID - s) w.val)
    else ∅

/-- Full 8-blocks at row `s` (`Finset (Fin 64)`): `r ∈ Fset ps s` iff all 8 children `8*r + c` are in `Dset ps s`. -/
noncomputable def Fset (ps : List (BitVec PATH_BITS)) (s : Nat) : Finset (Fin 64) :=
  by classical exact
    Finset.univ.filter (fun r : Fin 64 => ∀ c : Fin 8, (⟨8 * r.val + c.val, by omega⟩ : Fin 512) ∈ Dset ps s)

theorem Fset_17_empty (ps : List (BitVec PATH_BITS)) : Fset ps 17 = ∅ := by
  classical
  ext r
  simp only [Fset, Dset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false, show ¬ (17 ≤ 16) by omega, ↓reduceIte]
  intro h; exact h ⟨0, by decide⟩

theorem mem_Dset_mid (ps : List (BitVec PATH_BITS)) {s : Nat} (hs2 : 2 ≤ s) (hs15 : s ≤ 15) (w : Fin 512) :
    w ∈ Dset ps s ↔ w ∈ Vset ps s ∨ (⟨w.val % 64, Nat.mod_lt _ (by decide)⟩ : Fin 64) ∈ Fset ps (s + 1) := by
  classical
  have hs16 : s ≤ 16 := by omega
  have hs1_16 : s + 1 ≤ 16 := by omega
  have hsub : R_MID - s = (R_MID - (s + 1)) + 1 := by unfold R_MID; omega
  have hidx : R_MID - 1 - (R_MID - (s + 1)) = s := by unfold R_MID; omega
  have hw1 : ftsRowWidth (s + 1) = 512 := by
    match s with
    | 0 | 1 => omega
    | _ + 2 => rfl
  simp only [Dset, Fset, hs16, hs1_16, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hsub]
  simp only [pathRootRev, hidx]
  apply or_congr
  · simp only [Vset, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨p, hp, hown⟩
      refine ⟨p, hp, Fin.ext ?_⟩
      rw [← pathOwnerAt_eq_rowSlice p hs2 hs16, hown]
    · rintro ⟨p, hp, heq⟩
      refine ⟨p, hp, ?_⟩
      rw [pathOwnerAt_eq_rowSlice p hs2 hs16, heq]
  · refine forall_congr' fun lf => ?_
    have hch : childOwner s w.val lf.val = 8 * (w.val % 64) + lf.val := by
      unfold childOwner
      rw [hw1]
      have h1 : w.val * 8 + lf.val = (8 * (w.val % 64) + lf.val) + 512 * (w.val / 64) := by omega
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hch]

theorem mem_Dset_16 (ps : List (BitVec PATH_BITS)) (w : Fin 512) :
    w ∈ Dset ps 16 ↔ w ∈ Vset ps 16 := by
  classical
  simp only [Dset, show (16 : Nat) ≤ 16 by omega, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
    true_and, show R_MID - 16 = 0 by decide, pathRootRev, Vset, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨p, hp, hown⟩
    refine ⟨p, hp, Fin.ext ?_⟩
    simpa [rowSlice, W_FULL] using hown
  · rintro ⟨p, hp, heq⟩
    refine ⟨p, hp, ?_⟩
    have := congrArg Fin.val heq
    simpa [rowSlice, W_FULL] using this

/-- Row 3 deterministic lower bound:
    `PathBadAt ps → 256 ≤ ps.length + 4 * (Fset ps 4).card`. -/
theorem pathBadAt_imp_card_F4 {ps : List (BitVec PATH_BITS)} (hbad : PathBadAt ps) :
    256 ≤ ps.length + 4 * (Fset ps 4).card := by
  classical
  obtain ⟨b, hall⟩ := hbad
  let H : Finset (Fin 512) := Finset.univ.image (fun w3 : Fin 256 => (⟨256 * b.val + w3.val, by omega⟩ : Fin 512))
  have hHcard : H.card = 256 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      have hv : 256 * b.val + x.val = 256 * b.val + y.val := congrArg Fin.val hxy
      exact Fin.ext (by omega)
  let E : Finset (Fin 512) :=
    (Finset.univ : Finset (Fin 4)).biUnion fun q =>
      (Fset ps 4).image fun r => (⟨256 * b.val + 64 * q.val + r.val, by omega⟩ : Fin 512)
  have hEcard : E.card ≤ 4 * (Fset ps 4).card := by
    calc E.card ≤ ∑ q : Fin 4, ((Fset ps 4).image fun r =>
            (⟨256 * b.val + 64 * q.val + r.val, by omega⟩ : Fin 512)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _q : Fin 4, (Fset ps 4).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = 4 * (Fset ps 4).card := by simp
  have hsub : H ⊆ Vset ps 3 ∪ E := by
    intro w hw
    rw [Finset.mem_image] at hw
    obtain ⟨w3, _, rfl⟩ := hw
    have hmemD : (⟨256 * b.val + w3.val, by omega⟩ : Fin 512) ∈ Dset ps 3 := by
      simp only [Dset, show (3 : Nat) ≤ 16 by decide, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hall w3
    rcases (mem_Dset_mid ps (by decide) (by decide) _).mp hmemD with hv | hf
    · exact Finset.mem_union_left _ hv
    · apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      refine ⟨⟨w3.val / 64, by have := w3.isLt; omega⟩, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_image]
      refine ⟨⟨(256 * b.val + w3.val) % 64, Nat.mod_lt _ (by decide)⟩, hf, Fin.ext ?_⟩
      dsimp only
      have := b.isLt; have := w3.isLt; omega
  calc 256 = H.card := hHcard.symm
    _ ≤ (Vset ps 3 ∪ E).card := Finset.card_le_card hsub
    _ ≤ (Vset ps 3).card + E.card := Finset.card_union_le _ _
    _ ≤ ps.length + 4 * (Fset ps 4).card := add_le_add (card_Vset_le ps 3) hEcard

/-- Single-row telescoping bound: `(Fset ps s).card ≤ (Fset ps (s + 1)).card + rowDelta (Vset ps s)` for `4 ≤ s ≤ 16`. -/
theorem card_Fset_step (ps : List (BitVec PATH_BITS)) {s : Nat} (hs4 : 4 ≤ s) (hs16 : s ≤ 16) :
    (Fset ps s).card ≤ (Fset ps (s + 1)).card + rowDelta (Vset ps s) := by
  classical
  let Ab : Fin 8 → Finset (Fin 8) := fun b =>
    Finset.univ.filter fun a : Fin 8 => (⟨8 * a.val + b.val, by omega⟩ : Fin 64) ∈ Fset ps s
  let Mb : Fin 8 → Finset (Fin 8) := fun b =>
    Finset.univ.filter fun c : Fin 8 => (⟨8 * b.val + c.val, by omega⟩ : Fin 64) ∉ Fset ps (s + 1)
  let Pb : Fin 8 → Finset (Fin 8) := fun b =>
    Finset.univ.filter fun c : Fin 8 => (⟨8 * b.val + c.val, by omega⟩ : Fin 64) ∈ Fset ps (s + 1)
  have hFs_eq : (Fset ps s).card = ∑ b : Fin 8, (Ab b).card := by
    have hbij : (Fset ps s).card =
        (Finset.univ.biUnion fun b : Fin 8 =>
          (Ab b).image fun a : Fin 8 => (⟨8 * a.val + b.val, by omega⟩ : Fin 64)).card := by
      congr 1; ext r
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Ab, Finset.mem_filter]
      constructor
      · intro hr
        refine ⟨⟨r.val % 8, Nat.mod_lt _ (by decide)⟩, ⟨r.val / 8, by omega⟩, ?_,
          Fin.ext (by dsimp only; omega)⟩
        have hEq : (⟨8 * (r.val / 8) + r.val % 8, by omega⟩ : Fin 64) = r :=
          Fin.ext (by dsimp only; omega)
        rwa [hEq]
      · rintro ⟨b, a, ha, rfl⟩; exact ha
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun b _ => Finset.card_image_of_injective _ fun x y h =>
        Fin.ext (by have hv : 8 * x.val + b.val = 8 * y.val + b.val := congrArg Fin.val h; omega)
    · intro b1 _ b2 _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      rw [Finset.mem_image] at hr1 hr2
      obtain ⟨a1, _, rfl⟩ := hr1
      obtain ⟨a2, _, hEq⟩ := hr2
      have hv : 8 * a2.val + b2.val = 8 * a1.val + b1.val := congrArg Fin.val hEq
      exact hne (Fin.ext (by omega))
  have hFs1_eq : (Fset ps (s + 1)).card = ∑ b : Fin 8, (Pb b).card := by
    have hbij : (Fset ps (s + 1)).card =
        (Finset.univ.biUnion fun b : Fin 8 =>
          (Pb b).image fun c : Fin 8 => (⟨8 * b.val + c.val, by omega⟩ : Fin 64)).card := by
      congr 1; ext r
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Pb, Finset.mem_filter]
      constructor
      · intro hr
        refine ⟨⟨r.val / 8, by omega⟩, ⟨r.val % 8, Nat.mod_lt _ (by decide)⟩, ?_,
          Fin.ext (by dsimp only; omega)⟩
        have hEq : (⟨8 * (r.val / 8) + r.val % 8, by omega⟩ : Fin 64) = r :=
          Fin.ext (by dsimp only; omega)
        rwa [hEq]
      · rintro ⟨b, c, hc, rfl⟩; exact hc
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun b _ => Finset.card_image_of_injective _ fun x y h =>
        Fin.ext (by have hv : 8 * b.val + x.val = 8 * b.val + y.val := congrArg Fin.val h; omega)
    · intro b1 _ b2 _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      rw [Finset.mem_image] at hr1 hr2
      obtain ⟨c1, _, rfl⟩ := hr1
      obtain ⟨c2, _, hEq⟩ := hr2
      have hv : 8 * b2.val + c2.val = 8 * b1.val + c1.val := congrArg Fin.val hEq
      exact hne (Fin.ext (by omega))
  rw [hFs_eq, hFs1_eq, rowDelta, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  have hPM : (Pb b).card + (Mb b).card = 8 := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 8)))
      (p := fun c : Fin 8 => (⟨8 * b.val + c.val, by omega⟩ : Fin 64) ∈ Fset ps (s + 1))
    simpa [Pb, Mb] using this
  have hAb_le : (Ab b).card ≤ 8 := (Finset.card_le_univ _).trans (by simp)
  have hMb_le : (Mb b).card ≤ 8 := (Finset.card_le_univ _).trans (by simp)
  by_cases hle : (Ab b).card ≤ (Pb b).card
  · omega
  · have hA_ne : (Ab b).Nonempty := Finset.card_pos.mp (by omega)
    have hM_ne : (Mb b).Nonempty := Finset.card_pos.mp (by omega)
    have hrect : ∀ a ∈ Ab b, ∀ c ∈ Mb b, pack3 a b c ∈ Vset ps s := by
      intro a ha c hc
      simp only [Ab, Mb, Finset.mem_filter, Finset.mem_univ, true_and] at ha hc
      simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have hD : pack3 a b c ∈ Dset ps s := by
        have h' := ha c
        have heq : (⟨8 * (8 * a.val + b.val) + c.val, by omega⟩ : Fin 512) = pack3 a b c :=
          Fin.ext (by simp [pack3]; omega)
        rwa [← heq]
      by_cases h16 : s = 16
      · subst h16; exact (mem_Dset_16 ps _).mp hD
      · rcases (mem_Dset_mid ps (by omega) (by omega) _).mp hD with hv | hf
        · exact hv
        · exfalso; apply hc
          have heq : (⟨(pack3 a b c).val % 64, Nat.mod_lt _ (by decide)⟩ : Fin 64) =
              ⟨8 * b.val + c.val, by omega⟩ := Fin.ext (by simp [pack3]; omega)
          rwa [← heq]
    have hcond : (Ab b).Nonempty ∧ (Mb b).Nonempty ∧ ∀ a ∈ Ab b, ∀ c ∈ Mb b, pack3 a b c ∈ Vset ps s :=
      ⟨hA_ne, hM_ne, hrect⟩
    have hsup : (Ab b).card + (Mb b).card - 8 ≤ maxRectDelta (Vset ps s) b := by
      unfold maxRectDelta
      have hle' := Finset.le_sup (f := fun (p : Finset (Fin 8) × Finset (Fin 8)) =>
        if p.1.Nonempty ∧ p.2.Nonempty ∧ ∀ a ∈ p.1, ∀ c ∈ p.2, pack3 a b c ∈ Vset ps s then
          p.1.card + p.2.card - 8
        else 0) (Finset.mem_univ (Ab b, Mb b))
      rwa [if_pos hcond] at hle'
    omega

/-- Deterministic lower bound: for `ps.length ≤ 91`, `PathBadAt ps` forces one of the three
    3-separated row classes to have total `rowDelta ≥ 14`. -/
theorem pathBadAt_imp_mod3_sum_ge_14 {ps : List (BitVec PATH_BITS)}
    (hlen : ps.length ≤ 91) (hbad : PathBadAt ps) :
    14 ≤ (rowDelta (Vset ps 4) + rowDelta (Vset ps 7) + rowDelta (Vset ps 10) +
          rowDelta (Vset ps 13) + rowDelta (Vset ps 16)) ∨
    14 ≤ (rowDelta (Vset ps 5) + rowDelta (Vset ps 8) + rowDelta (Vset ps 11) +
          rowDelta (Vset ps 14)) ∨
    14 ≤ (rowDelta (Vset ps 6) + rowDelta (Vset ps 9) + rowDelta (Vset ps 12) +
          rowDelta (Vset ps 15)) := by
  have hF4 := pathBadAt_imp_card_F4 hbad
  have h17 : (Fset ps 17).card = 0 := by rw [Fset_17_empty]; rfl
  have s4  : (Fset ps 4).card  ≤ (Fset ps 5).card  + rowDelta (Vset ps 4)  := card_Fset_step ps (by decide) (by decide)
  have s5  : (Fset ps 5).card  ≤ (Fset ps 6).card  + rowDelta (Vset ps 5)  := card_Fset_step ps (by decide) (by decide)
  have s6  : (Fset ps 6).card  ≤ (Fset ps 7).card  + rowDelta (Vset ps 6)  := card_Fset_step ps (by decide) (by decide)
  have s7  : (Fset ps 7).card  ≤ (Fset ps 8).card  + rowDelta (Vset ps 7)  := card_Fset_step ps (by decide) (by decide)
  have s8  : (Fset ps 8).card  ≤ (Fset ps 9).card  + rowDelta (Vset ps 8)  := card_Fset_step ps (by decide) (by decide)
  have s9  : (Fset ps 9).card  ≤ (Fset ps 10).card + rowDelta (Vset ps 9)  := card_Fset_step ps (by decide) (by decide)
  have s10 : (Fset ps 10).card ≤ (Fset ps 11).card + rowDelta (Vset ps 10) := card_Fset_step ps (by decide) (by decide)
  have s11 : (Fset ps 11).card ≤ (Fset ps 12).card + rowDelta (Vset ps 11) := card_Fset_step ps (by decide) (by decide)
  have s12 : (Fset ps 12).card ≤ (Fset ps 13).card + rowDelta (Vset ps 12) := card_Fset_step ps (by decide) (by decide)
  have s13 : (Fset ps 13).card ≤ (Fset ps 14).card + rowDelta (Vset ps 13) := card_Fset_step ps (by decide) (by decide)
  have s14 : (Fset ps 14).card ≤ (Fset ps 15).card + rowDelta (Vset ps 14) := card_Fset_step ps (by decide) (by decide)
  have s15 : (Fset ps 15).card ≤ (Fset ps 16).card + rowDelta (Vset ps 15) := card_Fset_step ps (by decide) (by decide)
  have s16 : (Fset ps 16).card ≤ (Fset ps 17).card + rowDelta (Vset ps 16) := card_Fset_step ps (by decide) (by decide)
  omega

/-! ### 2. Single-Row Exponential Moment Bound (`E[(2^15)^(rowDelta V)] ≤ (8/5)^8`) -/

/-- Bernoulli-like `Nat` inequality `q^k + k * q^(k-1) ≤ (q + 1)^k` for `k ≥ 1`. -/
private theorem nat_pow_add_mul_le_succ (q : Nat) :
    ∀ k : Nat, 1 ≤ k → q ^ k + k * q ^ (k - 1) ≤ (q + 1) ^ k
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih : q ^ (k + 1) + (k + 1) * q ^ k ≤ (q + 1) ^ (k + 1) := by
      simpa using nat_pow_add_mul_le_succ q (k + 1) (by omega)
    have h1 : (q + 1) ^ (k + 2) = (q + 1) * (q + 1) ^ (k + 1) := by rw [pow_succ, Nat.mul_comm]
    have h2 : (q + 1) * (q ^ (k + 1) + (k + 1) * q ^ k) ≤ (q + 1) * (q + 1) ^ (k + 1) :=
      Nat.mul_le_mul_left _ ih
    have h3 : (q + 1) * (q ^ (k + 1) + (k + 1) * q ^ k) =
        q ^ (k + 2) + (k + 2) * q ^ (k + 1) + (k + 1) * q ^ k := by
      rw [pow_succ, pow_succ]; ring
    show q ^ (k + 2) + (k + 2) * q ^ (k + 1) ≤ (q + 1) ^ (k + 2)
    omega

/-- Elementary subset-hitting bound: `Pr[S ⊆ xs | sampleList ($ᵗ Fin 512) q] ≤ (q / 512)^S.card`. -/
theorem probEvent_subset_sampleList_fin512 (q : Nat) :
    ∀ S : Finset (Fin 512),
      Pr[fun xs : List (Fin 512) => ∀ y ∈ S, y ∈ xs | sampleList ($ᵗ Fin 512 : ProbComp (Fin 512)) q] ≤
        ((q : ℝ≥0∞) / 512) ^ S.card := by
  induction q with
  | zero =>
    intro S
    by_cases hS : S = ∅
    · subst hS; simp [sampleList]
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
      obtain ⟨y0, hy0⟩ := hne
      have hz : Pr[fun xs : List (Fin 512) => ∀ y ∈ S, y ∈ xs |
          sampleList ($ᵗ Fin 512 : ProbComp (Fin 512)) 0] = 0 := by
        rw [probEvent_eq_zero_iff]
        intro xs hxs hall
        simp only [sampleList, support_pure, Set.mem_singleton_iff] at hxs
        subst hxs
        exact List.not_mem_nil (hall y0 hy0)
      rw [hz]; exact bot_le
  | succ q ih =>
    intro S
    by_cases hS : S = ∅
    · subst hS
      have h1 : Pr[fun xs : List (Fin 512) => ∀ y ∈ (∅ : Finset (Fin 512)), y ∈ xs |
          sampleList ($ᵗ Fin 512 : ProbComp (Fin 512)) (q + 1)] ≤ 1 := probEvent_le_one
      exact h1.trans (by simp)
    · have hpos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      simp only [sampleList]
      rw [probEvent_bind_eq_tsum]
      have hstep : ∀ x : Fin 512,
          Pr[= x | ($ᵗ Fin 512 : ProbComp (Fin 512))] *
            Pr[fun xs : List (Fin 512) => ∀ y ∈ S, y ∈ xs |
              sampleList ($ᵗ Fin 512 : ProbComp (Fin 512)) q >>= fun xs => pure (x :: xs)] ≤
            (512 : ℝ≥0∞)⁻¹ * (if x ∈ S then ((q : ℝ≥0∞) / 512) ^ (S.card - 1) else ((q : ℝ≥0∞) / 512) ^ S.card) := by
        intro x
        rw [probOutput_uniformSample, Fintype.card_fin]
        apply mul_le_mul' le_rfl
        have hrew : Pr[fun xs : List (Fin 512) => ∀ y ∈ S, y ∈ xs |
            sampleList ($ᵗ Fin 512 : ProbComp (Fin 512)) q >>= fun xs => pure (x :: xs)] =
            Pr[fun xs : List (Fin 512) => ∀ y ∈ S.erase x, y ∈ xs |
              sampleList ($ᵗ Fin 512 : ProbComp (Fin 512)) q] := by
          rw [show (sampleList ($ᵗ Fin 512 : ProbComp (Fin 512)) q >>= fun xs => pure (x :: xs)) =
              (fun xs => x :: xs) <$> sampleList ($ᵗ Fin 512 : ProbComp (Fin 512)) q by
                rw [map_eq_bind_pure_comp]; rfl, probEvent_map]
          congr 1; funext xs
          apply propext
          simp only [Function.comp_apply, List.mem_cons, Finset.mem_erase]
          constructor
          · intro h y hy; exact (h y hy.2).resolve_left hy.1
          · intro h y hy
            by_cases hxy : y = x
            · exact Or.inl hxy
            · exact Or.inr (h y ⟨hxy, hy⟩)
        rw [hrew]
        refine (ih (S.erase x)).trans ?_
        by_cases hx : x ∈ S
        · rw [if_pos hx, Finset.card_erase_of_mem hx]
        · rw [if_neg hx, Finset.erase_eq_of_notMem hx]
      calc ∑' x : Fin 512, Pr[= x | ($ᵗ Fin 512 : ProbComp (Fin 512))] *
              Pr[fun xs : List (Fin 512) => ∀ y ∈ S, y ∈ xs |
                sampleList ($ᵗ Fin 512 : ProbComp (Fin 512)) q >>= fun xs => pure (x :: xs)]
          ≤ ∑' x : Fin 512, (512 : ℝ≥0∞)⁻¹ *
              (if x ∈ S then ((q : ℝ≥0∞) / 512) ^ (S.card - 1) else ((q : ℝ≥0∞) / 512) ^ S.card) :=
            ENNReal.tsum_le_tsum hstep
        _ = (512 : ℝ≥0∞)⁻¹ * ∑ x : Fin 512,
              (if x ∈ S then ((q : ℝ≥0∞) / 512) ^ (S.card - 1) else ((q : ℝ≥0∞) / 512) ^ S.card) := by
            rw [ENNReal.tsum_mul_left, tsum_fintype]
        _ = (512 : ℝ≥0∞)⁻¹ * ((S.card : ℝ≥0∞) * ((q : ℝ≥0∞) / 512) ^ (S.card - 1) +
              ((512 - S.card : Nat) : ℝ≥0∞) * ((q : ℝ≥0∞) / 512) ^ S.card) := by
            congr 1
            rw [Finset.sum_ite]
            have hc1 : (Finset.univ.filter fun x : Fin 512 => x ∈ S).card = S.card := by
              have : Finset.univ.filter (fun x : Fin 512 => x ∈ S) = S := by ext x; simp
              rw [this]
            have hc2 : (Finset.univ.filter fun x : Fin 512 => x ∉ S).card = 512 - S.card := by
              have htot := Finset.card_filter_add_card_filter_not
                (s := (Finset.univ : Finset (Fin 512))) (p := fun x : Fin 512 => x ∈ S)
              rw [hc1, Finset.card_univ, Fintype.card_fin] at htot
              omega
            rw [Finset.sum_const, Finset.sum_const, hc1, hc2, nsmul_eq_mul, nsmul_eq_mul]
        _ ≤ (512 : ℝ≥0∞)⁻¹ * ((S.card : ℝ≥0∞) * ((q : ℝ≥0∞) / 512) ^ (S.card - 1) +
              (512 : ℝ≥0∞) * ((q : ℝ≥0∞) / 512) ^ S.card) := by
            gcongr; exact_mod_cast Nat.sub_le 512 S.card
        _ = ((q ^ S.card + S.card * q ^ (S.card - 1) : Nat) : ℝ≥0∞) / (512 : ℝ≥0∞) ^ S.card := by
            have h512_0 : (512 : ℝ≥0∞) ≠ 0 := by norm_num
            have h512_t : (512 : ℝ≥0∞) ≠ ⊤ := by norm_num
            have hpow : (512 : ℝ≥0∞) ^ S.card = 512 * (512 : ℝ≥0∞) ^ (S.card - 1) := by
              conv_lhs => rw [show S.card = (S.card - 1) + 1 by omega, pow_succ, mul_comm]
            have hdivpow : ∀ (a : ℝ≥0∞) (k : ℕ), (a / 512) ^ k = a ^ k / 512 ^ k := fun a k => by
              rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv]
            have hinv : (512 : ℝ≥0∞)⁻¹ * ((512 : ℝ≥0∞) * ((q : ℝ≥0∞) / 512) ^ S.card) =
                ((q : ℝ≥0∞) / 512) ^ S.card := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel h512_0 h512_t, one_mul]
            rw [mul_add, hinv, hdivpow, hdivpow, Nat.cast_add, Nat.cast_mul,
              Nat.cast_pow, Nat.cast_pow, ENNReal.add_div, add_comm]
            congr 1
            rw [hpow, div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl h512_0) (Or.inl h512_t)]
            ring
        _ ≤ (((q + 1) ^ S.card : Nat) : ℝ≥0∞) / (512 : ℝ≥0∞) ^ S.card := by
            gcongr; exact_mod_cast nat_pow_add_mul_le_succ q S.card hpos
        _ = (((q + 1 : Nat) : ℝ≥0∞) / 512) ^ S.card := by
            symm
            rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv, Nat.cast_pow]

/-- Choice type for a single middle nibble `b : Fin 8`. -/
abbrev RectOpt := Unit ⊕ { p : Finset (Fin 8) × Finset (Fin 8) //
  p.1.Nonempty ∧ p.2.Nonempty ∧ 8 < p.1.card + p.2.card }

def optDelta : RectOpt → Nat
  | .inl () => 0
  | .inr ⟨p, _⟩ => p.1.card + p.2.card - 8

def optPts (b : Fin 8) : RectOpt → Finset (Fin 512)
  | .inl () => ∅
  | .inr ⟨p, _⟩ => p.1.biUnion fun a => p.2.image fun c => pack3 a b c

theorem card_optPts (b : Fin 8) (o : RectOpt) :
    (optPts b o).card = match o with | .inl () => 0 | .inr ⟨p, _⟩ => p.1.card * p.2.card := by
  cases o with
  | inl u => cases u; simp [optPts]
  | inr p =>
    rcases p with ⟨⟨A, C⟩, _⟩
    simp only [optPts]
    rw [Finset.card_biUnion]
    · simp only [Finset.card_image_of_injective _ (fun c1 c2 h => (pack3_inj h).2.2),
        Finset.sum_const, smul_eq_mul]
    · intro a1 _ a2 _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_image] at hx1 hx2
      obtain ⟨c1, _, rfl⟩ := hx1
      obtain ⟨c2, _, hEq⟩ := hx2
      exact hne (pack3_inj hEq).1.symm

theorem optPts_disjoint {b1 b2 : Fin 8} (hne : b1 ≠ b2) (o1 o2 : RectOpt) :
    Disjoint (optPts b1 o1) (optPts b2 o2) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  cases o1 with
  | inl u => cases u; simp [optPts] at hx1
  | inr p1 =>
    cases o2 with
    | inl u => cases u; simp [optPts] at hx2
    | inr p2 =>
      simp only [optPts, Finset.mem_biUnion, Finset.mem_image] at hx1 hx2
      obtain ⟨a1, _, c1, _, rfl⟩ := hx1
      obtain ⟨a2, _, c2, _, hEq⟩ := hx2
      exact hne (pack3_inj hEq).2.1.symm

theorem exists_opt_attaining (V : Finset (Fin 512)) (b : Fin 8) :
    ∃ o : RectOpt, optDelta o = maxRectDelta V b ∧ optPts b o ⊆ V := by
  by_cases h0 : maxRectDelta V b = 0
  · exact ⟨.inl (), h0.symm, Finset.empty_subset _⟩
  · have hne : (Finset.univ : Finset (Finset (Fin 8) × Finset (Fin 8))).Nonempty := Finset.univ_nonempty
    obtain ⟨p, _, hpmax⟩ := Finset.exists_mem_eq_sup _ hne (fun (p : Finset (Fin 8) × Finset (Fin 8)) =>
      if p.1.Nonempty ∧ p.2.Nonempty ∧ ∀ a ∈ p.1, ∀ c ∈ p.2, pack3 a b c ∈ V then
        p.1.card + p.2.card - 8
      else 0)
    change maxRectDelta V b = _ at hpmax
    split_ifs at hpmax with hcond
    · have hgt8 : 8 < p.1.card + p.2.card := by omega
      refine ⟨.inr ⟨p, hcond.1, hcond.2.1, hgt8⟩, hpmax.symm, ?_⟩
      intro x hx
      simp only [optPts, Finset.mem_biUnion, Finset.mem_image] at hx
      obtain ⟨a, ha, c, hc, rfl⟩ := hx
      exact hcond.2.2 a ha c hc
    · exact absurd hpmax h0

/-- Base `t = 2^15` for the exponential moment. -/
def T_BASE : ℕ := 2 ^ 15

/-- Explicit lookup table for `Nat.choose 8 k` (`k ≤ 8`), avoiding kernel reduction of `Nat.choose`. -/
def choose8 : ℕ → ℕ
  | 0 => 1 | 1 => 8 | 2 => 28 | 3 => 56 | 4 => 70 | 5 => 56 | 6 => 28 | 7 => 8 | 8 => 1 | _ => 0

private theorem choose8_eq {k : ℕ} (hk : k ≤ 8) : Nat.choose 8 k = choose8 k := by
  interval_cases k <;> decide

/-- Exact rational single-nibble generating sum. -/
def singleNibbleSumQ : ℚ :=
  1 + ∑ a ∈ Finset.Icc 1 8, ∑ c ∈ Finset.Icc 1 8,
    if 8 < a + c then
      ((T_BASE : ℚ) ^ (a + c - 8)) * (Nat.choose 8 a : ℚ) * (Nat.choose 8 c : ℚ) *
        ((91 : ℚ) / 512) ^ (a * c)
    else 0

/-- Low-exponent upper bound using `a*c = 8*(a+c-8) + (8-a)*(8-c)`, `2^15*(91/512)^8 ≤ 33/1000`, `91/512 ≤ 1/5`. -/
theorem singleNibbleSumQ_le : singleNibbleSumQ ≤ (8 : ℚ) / 5 := by
  have hr : (T_BASE : ℚ) * ((91 : ℚ) / 512) ^ 8 ≤ (33 : ℚ) / 1000 := by
    unfold T_BASE; norm_num
  have h5 : (91 : ℚ) / 512 ≤ (1 : ℚ) / 5 := by norm_num
  have hdom :
      singleNibbleSumQ ≤
        1 + ∑ a ∈ Finset.Icc 1 8, ∑ c ∈ Finset.Icc 1 8,
          if 8 < a + c then
            ((33 : ℚ) / 1000) ^ (a + c - 8) * (choose8 a : ℚ) * (choose8 c : ℚ) *
              ((1 : ℚ) / 5) ^ ((8 - a) * (8 - c))
          else 0 := by
    unfold singleNibbleSumQ
    gcongr with a ha c hc
    rw [Finset.mem_Icc] at ha hc
    split_ifs with hgt
    · have hid : a * c = 8 * (a + c - 8) + (8 - a) * (8 - c) := by
        have h1 : a ≤ 8 := ha.2; have h2 : c ≤ 8 := hc.2
        zify [h1, h2, le_of_lt hgt]
        ring
      rw [choose8_eq ha.2, choose8_eq hc.2, hid, pow_add, pow_mul]
      have hfac :
          ((T_BASE : ℚ) ^ (a + c - 8)) * (choose8 a : ℚ) * (choose8 c : ℚ) *
            ((((91 : ℚ) / 512) ^ 8) ^ (a + c - 8) * ((91 : ℚ) / 512) ^ ((8 - a) * (8 - c))) =
          ((T_BASE : ℚ) * ((91 : ℚ) / 512) ^ 8) ^ (a + c - 8) * (choose8 a : ℚ) * (choose8 c : ℚ) *
            ((91 : ℚ) / 512) ^ ((8 - a) * (8 - c)) := by
        rw [mul_pow]; ring
      rw [hfac]
      gcongr
    · exact le_rfl
  refine hdom.trans ?_
  norm_num [Finset.sum_Icc_succ_top, choose8]

private theorem card_powersetCard_fin8 (k : Nat) :
    (Finset.powersetCard k (Finset.univ : Finset (Fin 8))).card = Nat.choose 8 k := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Single-nibble sum over `RectOpt` is `≤ 8 / 5` for every `q ≤ 91`. -/
theorem sum_rectOpt_le {q : Nat} (hq : q ≤ 91) :
    ∑ o : RectOpt, ((T_BASE : ℝ≥0∞) ^ optDelta o) * (((q : ℝ≥0∞) / 512) ^ (optPts 0 o).card) ≤
      (8 : ℝ≥0∞) / 5 := by
  have hle91 :
      ∑ o : RectOpt, ((T_BASE : ℝ≥0∞) ^ optDelta o) * (((q : ℝ≥0∞) / 512) ^ (optPts 0 o).card) ≤
      ∑ o : RectOpt, ((T_BASE : ℝ≥0∞) ^ optDelta o) * (((91 : ℝ≥0∞) / 512) ^ (optPts 0 o).card) := by
    refine Finset.sum_le_sum fun o _ => ?_
    exact mul_le_mul' le_rfl (pow_le_pow_left' (ENNReal.div_le_div_right (by exact_mod_cast hq) _) _)
  refine hle91.trans ?_
  rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
  have hinl : ((T_BASE : ℝ≥0∞) ^ optDelta (.inl ())) * (((91 : ℝ≥0∞) / 512) ^ (optPts 0 (.inl ())).card) = 1 := by
    simp [optDelta, optPts]
  rw [hinl]
  have hsub_eq :
      ∑ p : { p : Finset (Fin 8) × Finset (Fin 8) //
          p.1.Nonempty ∧ p.2.Nonempty ∧ 8 < p.1.card + p.2.card },
        ((T_BASE : ℝ≥0∞) ^ optDelta (.inr p)) *
          (((91 : ℝ≥0∞) / 512) ^ (optPts 0 (.inr p)).card) =
      ENNReal.ofReal ((∑ a ∈ Finset.Icc 1 8, ∑ c ∈ Finset.Icc 1 8,
        if 8 < a + c then
          ((T_BASE : ℚ) ^ (a + c - 8)) * (Nat.choose 8 a : ℚ) * (Nat.choose 8 c : ℚ) *
            ((91 : ℚ) / 512) ^ (a * c)
        else 0 : ℚ) : ℝ) := by
    have hterm : ∀ p : { p : Finset (Fin 8) × Finset (Fin 8) //
          p.1.Nonempty ∧ p.2.Nonempty ∧ 8 < p.1.card + p.2.card },
        ((T_BASE : ℝ≥0∞) ^ optDelta (.inr p)) *
          (((91 : ℝ≥0∞) / 512) ^ (optPts 0 (.inr p)).card) =
        ENNReal.ofReal (((((T_BASE : ℚ) ^ (p.val.1.card + p.val.2.card - 8)) *
          ((91 : ℚ) / 512) ^ (p.val.1.card * p.val.2.card) : ℚ) : ℝ)) := by
      intro p
      rw [card_optPts]
      simp only [optDelta, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_div_of_pos (by positivity)]
      norm_num
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    apply congrArg ENNReal.ofReal
    rw [← Rat.cast_sum]
    apply congrArg (Rat.cast (K := ℝ))
    let Ssub : Finset (Finset (Fin 8) × Finset (Fin 8)) :=
      Finset.univ.filter fun p => p.1.Nonempty ∧ p.2.Nonempty ∧ 8 < p.1.card + p.2.card
    rw [← Finset.sum_subtype Ssub (fun p => by simp [Ssub])
      (fun p => ((T_BASE : ℚ) ^ (p.1.card + p.2.card - 8)) * ((91 : ℚ) / 512) ^ (p.1.card * p.2.card))]
    have hmap : ∀ p ∈ Ssub, (p.1.card, p.2.card) ∈ Finset.Icc 1 8 ×ˢ Finset.Icc 1 8 := by
      intro p hp
      simp only [Ssub, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      have h1 : 1 ≤ p.1.card := Finset.card_pos.mpr hp.1
      have h2 : 1 ≤ p.2.card := Finset.card_pos.mpr hp.2.1
      have h1u : p.1.card ≤ 8 := (Finset.card_le_univ _).trans (by simp)
      have h2u : p.2.card ≤ 8 := (Finset.card_le_univ _).trans (by simp)
      exact ⟨⟨h1, h1u⟩, ⟨h2, h2u⟩⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.mem_Icc] at ha hc
    by_cases hgt : 8 < a + c
    · rw [if_pos hgt]
      have hfib : Ssub.filter (fun p => (p.1.card, p.2.card) = (a, c)) =
          Finset.powersetCard a Finset.univ ×ˢ Finset.powersetCard c Finset.univ := by
        ext ⟨A, C⟩
        simp only [Ssub, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
          Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ]
        constructor
        · rintro ⟨_, rfl, rfl⟩; exact ⟨rfl, rfl⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨⟨Finset.card_pos.mp (by omega), Finset.card_pos.mp (by omega), hgt⟩, rfl, rfl⟩
      rw [hfib]
      have hconst : ∀ p ∈ Finset.powersetCard a (Finset.univ : Finset (Fin 8)) ×ˢ
            Finset.powersetCard c (Finset.univ : Finset (Fin 8)),
          ((T_BASE : ℚ) ^ (p.1.card + p.2.card - 8)) * ((91 : ℚ) / 512) ^ (p.1.card * p.2.card) =
          ((T_BASE : ℚ) ^ (a + c - 8)) * ((91 : ℚ) / 512) ^ (a * c) := by
        intro ⟨A, C⟩ hAC
        simp only [Finset.mem_product, Finset.mem_powersetCard] at hAC
        rw [hAC.1.2, hAC.2.2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_product,
        card_powersetCard_fin8, card_powersetCard_fin8, nsmul_eq_mul, Nat.cast_mul]
      ring
    · rw [if_neg hgt]
      apply Finset.sum_eq_zero
      intro p hp
      simp only [Ssub, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hp
      omega
  rw [hsub_eq]
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal ((1 : ℚ) : ℝ) := by simp
  have h85 : (8 : ℝ≥0∞) / 5 = ENNReal.ofReal (((8 : ℚ) / 5 : ℚ) : ℝ) := by
    rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat, ENNReal.ofReal_div_of_pos (by positivity)]
    norm_num
  rw [h1, ← ENNReal.ofReal_add (by norm_num) (by
    rw [← Rat.cast_zero]; exact Rat.cast_le.mpr (Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun c _ => by split_ifs <;> positivity)),
    ← Rat.cast_add, h85]
  apply ENNReal.ofReal_le_ofReal
  exact Rat.cast_le.mpr singleNibbleSumQ_le

/-- Single-row exponential moment bound: for `q ≤ 91`,
    `E[(2^15)^(rowDelta xs.toFinset) | sampleList ($ᵗ Fin 512) q] ≤ (8 / 5)^8`. -/
theorem ev_rowDelta_le {q : Nat} (hq : q ≤ 91) :
    expectedValue (sampleList ($ᵗ Fin 512 : ProbComp (Fin 512)) q)
      (fun xs => (T_BASE : ℝ≥0∞) ^ rowDelta xs.toFinset) ≤ ((8 : ℝ≥0∞) / 5) ^ 8 := by
  have hpt : ∀ xs : List (Fin 512),
      (T_BASE : ℝ≥0∞) ^ rowDelta xs.toFinset ≤
        ∑ f : Fin 8 → RectOpt,
          (∏ b : Fin 8, (T_BASE : ℝ≥0∞) ^ optDelta (f b)) *
            ind (∀ y ∈ Finset.univ.biUnion (fun b : Fin 8 => optPts b (f b)), y ∈ xs) := by
    intro xs
    have hex : ∀ b : Fin 8, ∃ o : RectOpt, optDelta o = maxRectDelta xs.toFinset b ∧ optPts b o ⊆ xs.toFinset :=
      fun b => exists_opt_attaining xs.toFinset b
    choose f hfDelta hfSub using hex
    have hmem : ∀ y ∈ Finset.univ.biUnion (fun b : Fin 8 => optPts b (f b)), y ∈ xs := by
      intro y hy
      rw [Finset.mem_biUnion] at hy
      obtain ⟨b, _, hb⟩ := hy
      exact List.mem_toFinset.mp (hfSub b hb)
    have hpow : (T_BASE : ℝ≥0∞) ^ rowDelta xs.toFinset = ∏ b : Fin 8, (T_BASE : ℝ≥0∞) ^ optDelta (f b) := by
      unfold rowDelta
      rw [Finset.prod_pow_eq_pow_sum]
      exact congrArg ((T_BASE : ℝ≥0∞) ^ ·) (Finset.sum_congr rfl fun b _ => (hfDelta b).symm)
    calc (T_BASE : ℝ≥0∞) ^ rowDelta xs.toFinset
        = (∏ b : Fin 8, (T_BASE : ℝ≥0∞) ^ optDelta (f b)) *
            ind (∀ y ∈ Finset.univ.biUnion (fun b : Fin 8 => optPts b (f b)), y ∈ xs) := by
          rw [hpow, ind_of hmem, mul_one]
      _ ≤ ∑ g : Fin 8 → RectOpt,
            (∏ b : Fin 8, (T_BASE : ℝ≥0∞) ^ optDelta (g b)) *
              ind (∀ y ∈ Finset.univ.biUnion (fun b : Fin 8 => optPts b (g b)), y ∈ xs) := by
          have hsingle : ∀ {ι : Type} [Fintype ι] (F : ι → ℝ≥0∞) (a : ι), F a ≤ ∑ i : ι, F i :=
            fun F a => Finset.single_le_sum (f := F) (fun _ _ => bot_le) (Finset.mem_univ a)
          exact hsingle _ f
  calc expectedValue (sampleList ($ᵗ Fin 512 : ProbComp (Fin 512)) q)
          (fun xs => (T_BASE : ℝ≥0∞) ^ rowDelta xs.toFinset)
      ≤ expectedValue (sampleList ($ᵗ Fin 512 : ProbComp (Fin 512)) q)
          (fun xs => ∑ f : Fin 8 → RectOpt,
            (∏ b : Fin 8, (T_BASE : ℝ≥0∞) ^ optDelta (f b)) *
              ind (∀ y ∈ Finset.univ.biUnion (fun b : Fin 8 => optPts b (f b)), y ∈ xs)) :=
        expectedValue_mono _ hpt
    _ = ∑ f : Fin 8 → RectOpt,
          (∏ b : Fin 8, (T_BASE : ℝ≥0∞) ^ optDelta (f b)) *
            Pr[fun xs : List (Fin 512) => ∀ y ∈ Finset.univ.biUnion (fun b : Fin 8 => optPts b (f b)), y ∈ xs |
              sampleList ($ᵗ Fin 512 : ProbComp (Fin 512)) q] := by
        rw [ev_finset_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [ev_const_mul, probEvent_eq_ev_ind]
    _ ≤ ∑ f : Fin 8 → RectOpt,
          (∏ b : Fin 8, (T_BASE : ℝ≥0∞) ^ optDelta (f b)) *
            (((q : ℝ≥0∞) / 512) ^ (Finset.univ.biUnion (fun b : Fin 8 => optPts b (f b))).card) := by
        refine Finset.sum_le_sum fun f _ => mul_le_mul' le_rfl (probEvent_subset_sampleList_fin512 q _)
    _ = ∑ f : Fin 8 → RectOpt,
          ∏ b : Fin 8, ((T_BASE : ℝ≥0∞) ^ optDelta (f b)) * (((q : ℝ≥0∞) / 512) ^ (optPts 0 (f b)).card) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        have hcard : (Finset.univ.biUnion (fun b : Fin 8 => optPts b (f b))).card =
            ∑ b : Fin 8, (optPts 0 (f b)).card := by
          rw [Finset.card_biUnion (fun b1 _ b2 _ hne => optPts_disjoint hne _ _)]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [card_optPts, card_optPts]
        rw [hcard, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    _ = ∏ _b : Fin 8, ∑ o : RectOpt,
          ((T_BASE : ℝ≥0∞) ^ optDelta o) * (((q : ℝ≥0∞) / 512) ^ (optPts 0 o).card) := by
        rw [Fintype.prod_sum]
    _ = (∑ o : RectOpt, ((T_BASE : ℝ≥0∞) ^ optDelta o) * (((q : ℝ≥0∞) / 512) ^ (optPts 0 o).card)) ^ 8 := by
        simp
    _ ≤ ((8 : ℝ≥0∞) / 5) ^ 8 := pow_le_pow_left' (sum_rectOpt_le hq) 8

/-! ### 3. Disjoint 9-Bit Slices of `BitVec PATH_BITS` Are Independent -/

/-- Extract `m` disjoint 9-bit slices starting at bit offset `lo`. -/
def extractSlices (lo m : Nat) (p : BitVec PATH_BITS) : Fin m → Fin 512 :=
  fun i => ⟨(p.toNat / 2 ^ (lo + 9 * i.val)) % 512, Nat.mod_lt _ (by decide)⟩

private def packDigits (m : Nat) (v : Fin m → Fin 512) : Nat :=
  ∑ i : Fin m, (v i).val * 512 ^ i.val

private theorem packDigits_lt (m : Nat) (v : Fin m → Fin 512) :
    packDigits m v < 512 ^ m := by
  induction m with
  | zero => simp [packDigits]
  | succ m ih =>
    unfold packDigits
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ i : Fin m, (v i.castSucc).val * 512 ^ i.val < 512 ^ m := ih (fun i => v i.castSucc)
    have h2 : (v (Fin.last m)).val ≤ 511 := by have := (v (Fin.last m)).isLt; omega
    simp only [Fin.val_castSucc, Fin.val_last]
    have hmul : 512 ^ m + (v (Fin.last m)).val * 512 ^ m ≤ 512 ^ (m + 1) := by
      have : 1 + (v (Fin.last m)).val ≤ 512 := by omega
      calc 512 ^ m + (v (Fin.last m)).val * 512 ^ m
          = (1 + (v (Fin.last m)).val) * 512 ^ m := by ring
        _ ≤ 512 * 512 ^ m := Nat.mul_le_mul_right _ this
        _ = 512 ^ (m + 1) := by rw [pow_succ, Nat.mul_comm]
    omega

private theorem packDigits_div_mod (m : Nat) (v : Fin m → Fin 512) (i : Fin m) :
    (packDigits m v / 512 ^ i.val) % 512 = (v i).val := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    unfold packDigits
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlo : ∑ x : Fin m, (v x.castSucc).val * 512 ^ x.val < 512 ^ m :=
      packDigits_lt m (fun x => v x.castSucc)
    by_cases hlast : i = Fin.last m
    · subst hlast
      simp only [Fin.val_last]
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, zero_add]
      exact Nat.mod_eq_of_lt (v (Fin.last m)).isLt
    · have hilt : i.val < m := by
        have := i.isLt
        have : i.val ≠ m := fun h => hlast (Fin.ext h)
        omega
      let i' : Fin m := ⟨i.val, hilt⟩
      have hhi : 512 ^ m = 512 ^ i.val * 512 ^ (m - i.val) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hilt)]
      have hdiv : (∑ x : Fin m, (v x.castSucc).val * 512 ^ x.val + (v (Fin.last m)).val * 512 ^ m) /
            512 ^ i.val =
          (∑ x : Fin m, (v x.castSucc).val * 512 ^ x.val) / 512 ^ i.val +
            (v (Fin.last m)).val * 512 ^ (m - i.val) := by
        rw [hhi, show (v (Fin.last m)).val * (512 ^ i.val * 512 ^ (m - i.val)) =
          ((v (Fin.last m)).val * 512 ^ (m - i.val)) * 512 ^ i.val by ring]
        exact Nat.add_mul_div_right _ _ (by positivity)
      rw [hdiv]
      have hdvd : 512 ∣ 512 ^ (m - i.val) := by
        rw [show m - i.val = (m - i.val - 1) + 1 by omega, pow_succ]
        exact dvd_mul_left _ _
      obtain ⟨k, hk⟩ := hdvd
      rw [hk, show (v (Fin.last m)).val * (512 * k) = 512 * ((v (Fin.last m)).val * k) by ring,
        Nat.add_mul_mod_self_left]
      exact ih (fun x => v x.castSucc) i'

/-- Pushing uniform `BitVec PATH_BITS` through `extractSlices lo m` yields uniform `Fin m → Fin 512`. -/
theorem map_extractSlices_uniform (lo m hi : Nat) (hsum : lo + 9 * m + hi = 53) :
    𝒮[(extractSlices lo m) <$> ($ᵗ BitVec PATH_BITS : ProbComp (BitVec PATH_BITS))] =
      𝒮[($ᵗ (Fin m → Fin 512) : ProbComp (Fin m → Fin 512))] := by
  have h512 : 512 ^ m = 2 ^ (9 * m) := by
    rw [show (512 : Nat) = 2 ^ 9 by decide, ← pow_mul]
  let fwd : Fin (2 ^ lo) × (Fin m → Fin 512) × Fin (2 ^ hi) → BitVec PATH_BITS := fun ⟨a, v, b⟩ =>
    BitVec.ofNat PATH_BITS (a.val + 2 ^ lo * packDigits m v + 2 ^ (lo + 9 * m) * b.val)
  have hlt : ∀ t : Fin (2 ^ lo) × (Fin m → Fin 512) × Fin (2 ^ hi),
      t.1.val + 2 ^ lo * packDigits m t.2.1 + 2 ^ (lo + 9 * m) * t.2.2.val < 2 ^ PATH_BITS := by
    rintro ⟨a, v, b⟩
    have ha := a.isLt
    have hv := packDigits_lt m v
    rw [h512] at hv
    have hb := b.isLt
    have h1 : a.val + 2 ^ lo * packDigits m v < 2 ^ (lo + 9 * m) := by
      rw [pow_add]
      have : 1 + packDigits m v ≤ 2 ^ (9 * m) := by omega
      calc a.val + 2 ^ lo * packDigits m v
          < 2 ^ lo + 2 ^ lo * packDigits m v := Nat.add_lt_add_right ha _
        _ = 2 ^ lo * (1 + packDigits m v) := by ring
        _ ≤ 2 ^ lo * 2 ^ (9 * m) := Nat.mul_le_mul_left _ this
    have h2 : 2 ^ (lo + 9 * m) * (1 + b.val) ≤ 2 ^ PATH_BITS := by
      have hb1 : 1 + b.val ≤ 2 ^ hi := by omega
      rw [show PATH_BITS = 53 from rfl, ← hsum, pow_add 2 (lo + 9 * m) hi]
      exact Nat.mul_le_mul_left _ hb1
    calc a.val + 2 ^ lo * packDigits m v + 2 ^ (lo + 9 * m) * b.val
        < 2 ^ (lo + 9 * m) + 2 ^ (lo + 9 * m) * b.val := Nat.add_lt_add_right h1 _
      _ = 2 ^ (lo + 9 * m) * (1 + b.val) := by ring
      _ ≤ 2 ^ PATH_BITS := h2
  have hfwd_ext : ∀ a v b, extractSlices lo m (fwd (a, v, b)) = v := by
    intro a v b
    funext i
    apply Fin.ext
    simp only [extractSlices, fwd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt (a, v, b))]
    have ha := a.isLt
    have hpow1 : 2 ^ (lo + 9 * i.val) = 2 ^ lo * 512 ^ i.val := by
      rw [pow_add, show (512 : Nat) = 2 ^ 9 by decide, ← pow_mul]
    have hpow2 : 2 ^ (lo + 9 * m) = 2 ^ (lo + 9 * i.val) * 512 ^ (m - i.val) := by
      rw [show (512 : Nat) = 2 ^ 9 by decide, ← pow_mul, ← pow_add]
      congr 1; have := i.isLt; omega
    have hdiv1 : (a.val + 2 ^ lo * packDigits m v + 2 ^ (lo + 9 * m) * b.val) / 2 ^ (lo + 9 * i.val) =
        packDigits m v / 512 ^ i.val + 512 ^ (m - i.val) * b.val := by
      rw [hpow2, show 2 ^ (lo + 9 * i.val) * 512 ^ (m - i.val) * b.val =
        (512 ^ (m - i.val) * b.val) * 2 ^ (lo + 9 * i.val) by ring,
        Nat.add_mul_div_right _ _ (by positivity)]
      congr 1
      rw [hpow1, ← Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ lo), Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt ha, zero_add]
    rw [hdiv1]
    have hdvd : 512 ∣ 512 ^ (m - i.val) := by
      have := i.isLt
      rw [show m - i.val = (m - i.val - 1) + 1 by omega, pow_succ]
      exact dvd_mul_left _ _
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, show 512 * k * b.val = 512 * (k * b.val) by ring, Nat.add_mul_mod_self_left]
    exact packDigits_div_mod m v i
  have hfwd_inj : Function.Injective fwd := by
    intro ⟨a1, v1, b1⟩ ⟨a2, v2, b2⟩ h
    have hv : v1 = v2 := by
      have := congrArg (extractSlices lo m) h
      rwa [hfwd_ext, hfwd_ext] at this
    subst hv
    have hnat : a1.val + 2 ^ lo * packDigits m v1 + 2 ^ (lo + 9 * m) * b1.val =
        a2.val + 2 ^ lo * packDigits m v1 + 2 ^ (lo + 9 * m) * b2.val := by
      have h0 := congrArg BitVec.toNat h
      simp only [fwd, BitVec.toNat_ofNat] at h0
      rwa [Nat.mod_eq_of_lt (hlt (a1, v1, b1)), Nat.mod_eq_of_lt (hlt (a2, v1, b2))] at h0
    have ha1 := a1.isLt; have ha2 := a2.isLt
    have ha : a1 = a2 := Fin.ext (by
      have hm1 : (a1.val + 2 ^ lo * packDigits m v1 + 2 ^ (lo + 9 * m) * b1.val) % 2 ^ lo = a1.val := by
        rw [pow_add, show 2 ^ lo * 2 ^ (9 * m) * b1.val = 2 ^ lo * (2 ^ (9 * m) * b1.val) by ring,
          add_assoc, ← mul_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha1]
      have hm2 : (a2.val + 2 ^ lo * packDigits m v1 + 2 ^ (lo + 9 * m) * b2.val) % 2 ^ lo = a2.val := by
        rw [pow_add, show 2 ^ lo * 2 ^ (9 * m) * b2.val = 2 ^ lo * (2 ^ (9 * m) * b2.val) by ring,
          add_assoc, ← mul_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha2]
      rw [← hm1, hnat, hm2])
    subst ha
    have hb : b1 = b2 := Fin.ext (by
      have hpos : 0 < 2 ^ (lo + 9 * m) := by positivity
      have hmul : 2 ^ (lo + 9 * m) * b1.val = 2 ^ (lo + 9 * m) * b2.val := by omega
      exact Nat.eq_of_mul_eq_mul_left hpos hmul)
    subst hb; rfl
  have hcard_eq : Fintype.card (Fin (2 ^ lo) × (Fin m → Fin 512) × Fin (2 ^ hi)) =
      Fintype.card (BitVec PATH_BITS) := by
    rw [card_bitVec_pathBits]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, h512]
    rw [← pow_add, ← pow_add, ← Nat.add_assoc, hsum]
  have hfwd_bij : Function.Bijective fwd :=
    (Fintype.bijective_iff_injective_and_card fwd).mpr ⟨hfwd_inj, hcard_eq⟩
  let eqv : Fin (2 ^ lo) × (Fin m → Fin 512) × Fin (2 ^ hi) ≃ BitVec PATH_BITS :=
    Equiv.ofBijective fwd hfwd_bij
  apply PMF.ext; intro o
  cases o with
  | none =>
    show Pr[⊥ | (extractSlices lo m) <$> ($ᵗ BitVec PATH_BITS : ProbComp (BitVec PATH_BITS))] =
      Pr[⊥ | ($ᵗ (Fin m → Fin 512) : ProbComp (Fin m → Fin 512))]
    simp
  | some v =>
    show Pr[= v | (extractSlices lo m) <$> ($ᵗ BitVec PATH_BITS : ProbComp (BitVec PATH_BITS))] =
      Pr[= v | ($ᵗ (Fin m → Fin 512) : ProbComp (Fin m → Fin 512))]
    rw [probOutput_map_eq_tsum, probOutput_uniformSample]
    have hcard_v : Fintype.card (Fin m → Fin 512) = 2 ^ (9 * m) := by
      rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, h512]
    rw [hcard_v, tsum_fintype, ← Equiv.sum_comp eqv]
    have hsum_eq :
        ∑ t : Fin (2 ^ lo) × (Fin m → Fin 512) × Fin (2 ^ hi),
          Pr[= eqv t | ($ᵗ BitVec PATH_BITS : ProbComp (BitVec PATH_BITS))] *
            Pr[= v | (pure (extractSlices lo m (eqv t)) : ProbComp (Fin m → Fin 512))] =
        ∑ t : Fin (2 ^ lo) × (Fin m → Fin 512) × Fin (2 ^ hi),
          (if t.2.1 = v then ((2 ^ 53 : ℕ) : ℝ≥0∞)⁻¹ else 0) := by
      refine Finset.sum_congr rfl fun ⟨a, v', b⟩ _ => ?_
      have heq : extractSlices lo m (eqv (a, v', b)) = v' := hfwd_ext a v' b
      rw [heq, probOutput_uniformSample, card_bitVec_pathBits, probOutput_pure]
      by_cases hvv : v' = v
      · subst hvv; simp
      · rw [if_neg (Ne.symm hvv), if_neg hvv, mul_zero]
    rw [hsum_eq, Fintype.sum_prod_type]
    have hprod2 :
        ∑ x : Fin (2 ^ lo), ∑ y : (Fin m → Fin 512) × Fin (2 ^ hi),
          (if (x, y).2.1 = v then ((2 ^ 53 : ℕ) : ℝ≥0∞)⁻¹ else 0) =
        ∑ _x : Fin (2 ^ lo), ∑ v' : Fin m → Fin 512, ∑ _b : Fin (2 ^ hi),
          (if v' = v then ((2 ^ 53 : ℕ) : ℝ≥0∞)⁻¹ else 0) :=
      Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
    rw [hprod2]
    have hinner : ∀ x : Fin (2 ^ lo),
        ∑ v' : Fin m → Fin 512, ∑ _b : Fin (2 ^ hi), (if v' = v then ((2 ^ 53 : ℕ) : ℝ≥0∞)⁻¹ else 0) =
          (2 ^ hi : ℝ≥0∞) * ((2 ^ 53 : ℕ) : ℝ≥0∞)⁻¹ := fun _ => by
      have hc : ∀ v' : Fin m → Fin 512,
          ∑ _b : Fin (2 ^ hi), (if v' = v then ((2 ^ 53 : ℕ) : ℝ≥0∞)⁻¹ else 0) =
          if v' = v then (2 ^ hi : ℝ≥0∞) * ((2 ^ 53 : ℕ) : ℝ≥0∞)⁻¹ else 0 := fun v' => by
        by_cases hv' : v' = v
        · subst hv'; simp [Finset.sum_const, nsmul_eq_mul]
        · simp [hv']
      simp_rw [hc]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_congr rfl fun x _ => hinner x]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpow53 : (2 ^ 53 : ℝ≥0∞) = (2 ^ lo : ℝ≥0∞) * (2 ^ (9 * m) : ℝ≥0∞) * (2 ^ hi : ℝ≥0∞) := by
      rw [← pow_add, ← pow_add, hsum]
    have h0lo : (2 ^ lo : ℝ≥0∞) ≠ 0 := by positivity
    have htlo : (2 ^ lo : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    have h0hi : (2 ^ hi : ℝ≥0∞) ≠ 0 := by positivity
    have hthi : (2 ^ hi : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    have h0m : (2 ^ (9 * m) : ℝ≥0∞) ≠ 0 := by positivity
    have htm : (2 ^ (9 * m) : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    rw [hpow53, ENNReal.mul_inv (Or.inl (mul_ne_zero h0lo h0m)) (Or.inl (ENNReal.mul_ne_top htlo htm)),
      ENNReal.mul_inv (Or.inl h0lo) (Or.inl htlo)]
    calc (2 ^ lo : ℝ≥0∞) * ((2 ^ hi : ℝ≥0∞) * ((2 ^ lo : ℝ≥0∞)⁻¹ * (2 ^ (9 * m) : ℝ≥0∞)⁻¹ * (2 ^ hi : ℝ≥0∞)⁻¹))
        = ((2 ^ lo : ℝ≥0∞) * (2 ^ lo : ℝ≥0∞)⁻¹) * ((2 ^ hi : ℝ≥0∞) * (2 ^ hi : ℝ≥0∞)⁻¹) *
            (2 ^ (9 * m) : ℝ≥0∞)⁻¹ := by ring
      _ = (2 ^ (9 * m) : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.mul_inv_cancel h0lo htlo, ENNReal.mul_inv_cancel h0hi hthi, one_mul, one_mul]

/-- Mapping a `sampleList` through `f` equals `sampleList (f <$> dist)`. -/
theorem sampleList_map {α β : Type} (dist : ProbComp α) (f : α → β) :
    ∀ n : Nat,
      𝒮[(List.map f) <$> sampleList dist n] = 𝒮[sampleList (f <$> dist) n]
  | 0 => by simp [sampleList]
  | n + 1 => by
    simp only [sampleList, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, List.map_cons]
    apply evalSPMF_bind_congr' _; intro x
    have ih := sampleList_map dist f n
    simp only [map_eq_bind_pure_comp] at ih
    simpa only [bind_assoc, pure_bind, Function.comp_apply] using evalSPMF_bind_left ih (fun ys => pure (f x :: ys))

/-- Product of expectations of `m` independent uniform `Fin 512` streams of length `q`. -/
theorem ev_prod_sampleList_pi (m q : Nat) (F : List (Fin 512) → ℝ≥0∞) :
    expectedValue (sampleList ($ᵗ (Fin m → Fin 512) : ProbComp (Fin m → Fin 512)) q)
      (fun xs => ∏ i : Fin m, F (xs.map fun v => v i)) =
      (expectedValue (sampleList ($ᵗ Fin 512 : ProbComp (Fin 512)) q) F) ^ m := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero]
    exact ev_const _ 1
  | succ m ih =>
    let split : (Fin (m + 1) → Fin 512) ≃ Fin 512 × (Fin m → Fin 512) :=
      ⟨fun v => (v 0, fun i => v i.succ),
       fun p => Fin.cons p.1 p.2,
       fun v => by funext j; refine Fin.cases rfl (fun i => rfl) j,
       fun ⟨a, u⟩ => rfl⟩
    have hunif : 𝒮[($ᵗ (Fin (m + 1) → Fin 512) : ProbComp (Fin (m + 1) → Fin 512))] =
        𝒮[($ᵗ Fin 512 : ProbComp (Fin 512)) >>= fun a =>
          ($ᵗ (Fin m → Fin 512) : ProbComp (Fin m → Fin 512)) >>= fun u =>
            pure (split.symm (a, u))] := by
      apply PMF.ext; intro o
      cases o with
      | none =>
        show Pr[⊥ | ($ᵗ (Fin (m + 1) → Fin 512) : ProbComp (Fin (m + 1) → Fin 512))] =
          Pr[⊥ | ($ᵗ Fin 512 : ProbComp (Fin 512)) >>= fun a =>
            ($ᵗ (Fin m → Fin 512) : ProbComp (Fin m → Fin 512)) >>= fun u =>
              pure (split.symm (a, u))]
        simp
      | some v =>
        show Pr[= v | ($ᵗ (Fin (m + 1) → Fin 512) : ProbComp (Fin (m + 1) → Fin 512))] =
          Pr[= v | ($ᵗ Fin 512 : ProbComp (Fin 512)) >>= fun a =>
            ($ᵗ (Fin m → Fin 512) : ProbComp (Fin m → Fin 512)) >>= fun u =>
              pure (split.symm (a, u))]
        simp only [probOutput_uniformSample, probOutput_bind_eq_tsum, probOutput_pure]
        rw [tsum_fintype]
        have h1 : ∀ a : Fin 512,
            ((512 : ℝ≥0∞)⁻¹) * ∑' u : Fin m → Fin 512,
              ((Fintype.card (Fin m → Fin 512) : ℝ≥0∞)⁻¹) * (if v = split.symm (a, u) then 1 else 0) =
            if a = v 0 then (512 : ℝ≥0∞)⁻¹ * (Fintype.card (Fin m → Fin 512) : ℝ≥0∞)⁻¹ else 0 := by
          intro a
          rw [tsum_fintype]
          by_cases ha : a = v 0
          · rw [if_pos ha]
            congr 1
            have huniq : ∑ u : Fin m → Fin 512,
                (Fintype.card (Fin m → Fin 512) : ℝ≥0∞)⁻¹ * (if v = split.symm (a, u) then 1 else 0) =
                ∑ u : Fin m → Fin 512,
                if u = (fun i => v i.succ) then (Fintype.card (Fin m → Fin 512) : ℝ≥0∞)⁻¹ else 0 := by
              refine Finset.sum_congr rfl fun u _ => ?_
              have hiff : v = split.symm (a, u) ↔ u = (fun i => v i.succ) := by
                constructor
                · intro hv; funext i; rw [hv]; rfl
                · intro hu; subst ha hu; exact (split.symm_apply_apply v).symm
              by_cases hu : u = (fun i => v i.succ)
              · rw [if_pos (hiff.mpr hu), if_pos hu, mul_one]
              · rw [if_neg (fun h => hu (hiff.mp h)), if_neg hu, mul_zero]
            rw [huniq, Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ↓reduceIte]
          · rw [if_neg ha]
            have hz : ∑ u : Fin m → Fin 512,
                (Fintype.card (Fin m → Fin 512) : ℝ≥0∞)⁻¹ * (if v = split.symm (a, u) then 1 else 0) = 0 := by
              apply Finset.sum_eq_zero; intro u _
              have hne : v ≠ split.symm (a, u) :=
                fun hv => ha (Eq.symm (show v 0 = a by simpa [split] using congrFun hv 0))
              rw [if_neg hne, mul_zero]
            rw [hz, mul_zero]
        have hsum_a :
            ∑ a : Fin 512,
              ((Fintype.card (Fin 512) : ℝ≥0∞)⁻¹) * ∑' u : Fin m → Fin 512,
                ((Fintype.card (Fin m → Fin 512) : ℝ≥0∞)⁻¹) * (if v = split.symm (a, u) then 1 else 0) =
            ∑ a : Fin 512,
              if a = v 0 then (512 : ℝ≥0∞)⁻¹ * (Fintype.card (Fin m → Fin 512) : ℝ≥0∞)⁻¹ else 0 :=
          Finset.sum_congr rfl fun a _ => by
            rw [Fintype.card_fin]; simpa using h1 a
        rw [hsum_a, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        have hcard : Fintype.card (Fin (m + 1) → Fin 512) = 512 * Fintype.card (Fin m → Fin 512) := by
          rw [Fintype.card_pi, Fintype.card_pi, Finset.prod_const, Finset.prod_const,
            Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
            pow_succ, Nat.mul_comm]
        rw [hcard, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
          Nat.cast_ofNat]
    have hzip : ∀ n : Nat,
        𝒮[sampleList ($ᵗ (Fin (m + 1) → Fin 512) : ProbComp (Fin (m + 1) → Fin 512)) n] =
        𝒮[sampleList ($ᵗ Fin 512 : ProbComp (Fin 512)) n >>= fun as =>
          sampleList ($ᵗ (Fin m → Fin 512) : ProbComp (Fin m → Fin 512)) n >>= fun us =>
            pure (List.zipWith (fun a u => split.symm (a, u)) as us)] := by
      intro n
      induction n with
      | zero => simp [sampleList]
      | succ n ihn =>
        simp only [sampleList, bind_assoc, pure_bind]
        rw [evalSPMF_bind_left hunif]
        simp only [bind_assoc, pure_bind]
        trans 𝒮[($ᵗ Fin 512 : ProbComp (Fin 512)) >>= fun a =>
            sampleList ($ᵗ Fin 512 : ProbComp (Fin 512)) n >>= fun as =>
            ($ᵗ (Fin m → Fin 512) : ProbComp (Fin m → Fin 512)) >>= fun u =>
            sampleList ($ᵗ (Fin m → Fin 512) : ProbComp (Fin m → Fin 512)) n >>= fun us =>
              pure (split.symm (a, u) :: List.zipWith (fun a u => split.symm (a, u)) as us)]
        · apply evalSPMF_bind_congr' _; intro a
          trans 𝒮[($ᵗ (Fin m → Fin 512) : ProbComp (Fin m → Fin 512)) >>= fun u =>
              sampleList ($ᵗ Fin 512 : ProbComp (Fin 512)) n >>= fun as =>
              sampleList ($ᵗ (Fin m → Fin 512) : ProbComp (Fin m → Fin 512)) n >>= fun us =>
                pure (split.symm (a, u) :: List.zipWith (fun a u => split.symm (a, u)) as us)]
          · apply evalSPMF_bind_congr' _; intro u
            rw [evalSPMF_bind_left ihn]
            simp only [bind_assoc, pure_bind]
          · rw [evalSPMF_bind_bind_swap]
        · apply evalSPMF_bind_congr' _; intro a
          apply evalSPMF_bind_congr' _; intro as
          apply evalSPMF_bind_congr' _; intro u
          apply evalSPMF_bind_congr' _; intro us
          rfl
    rw [ev_congr_S (hzip q)]
    simp only [expectedValue_bind, expectedValue_pure]
    have hstep : ∀ as ∈ support (sampleList ($ᵗ Fin 512 : ProbComp (Fin 512)) q),
        ∀ us ∈ support (sampleList ($ᵗ (Fin m → Fin 512) : ProbComp (Fin m → Fin 512)) q),
          ∏ i : Fin (m + 1), F ((List.zipWith (fun a u => split.symm (a, u)) as us).map fun v => v i) =
            F as * ∏ i : Fin m, F (us.map fun u => u i) := by
      intro as has us hus
      have hlen : as.length = us.length := by
        rw [sampleList_length_of_mem _ q as has, sampleList_length_of_mem _ q us hus]
      rw [Fin.prod_univ_succ]
      congr 1
      · congr 1
        clear has hus
        induction as generalizing us with
        | nil => cases us <;> simp at hlen ⊢
        | cons a as iha =>
          cases us with
          | nil => simp at hlen
          | cons u us =>
            simp only [List.zipWith_cons_cons, List.map_cons, List.cons.injEq]
            exact ⟨rfl, iha us (by simpa using hlen)⟩
      · refine Finset.prod_congr rfl fun i _ => ?_
        congr 1
        clear has hus
        induction as generalizing us with
        | nil => cases us <;> simp at hlen ⊢
        | cons a as iha =>
          cases us with
          | nil => simp at hlen
          | cons u us =>
            simp only [List.zipWith_cons_cons, List.map_cons, List.cons.injEq]
            exact ⟨rfl, iha us (by simpa using hlen)⟩
    have hev :
        expectedValue (sampleList ($ᵗ Fin 512 : ProbComp (Fin 512)) q) (fun as =>
          expectedValue (sampleList ($ᵗ (Fin m → Fin 512) : ProbComp (Fin m → Fin 512)) q) (fun us =>
            ∏ i : Fin (m + 1), F ((List.zipWith (fun a u => split.symm (a, u)) as us).map fun v => v i))) =
        expectedValue (sampleList ($ᵗ Fin 512 : ProbComp (Fin 512)) q) (fun as =>
          F as * expectedValue (sampleList ($ᵗ (Fin m → Fin 512) : ProbComp (Fin m → Fin 512)) q) (fun us =>
            ∏ i : Fin m, F (us.map fun u => u i))) := by
      apply expectedValue_congr_of_support; intro as has
      rw [← ev_const_mul]
      exact expectedValue_congr_of_support fun us hus => hstep as has us hus
    rw [hev, expectedValue_mul_const, ih, pow_succ, mul_comm]

/-- Tail bound for a single `3`-separated class of `m ≤ 5` rows starting at offset `lo` (`lo + 9*m + hi = 53`). -/
theorem probEvent_slices_sum_ge_14 (lo m hi q : Nat) (hsum : lo + 9 * m + hi = 53)
    (hm : m ≤ 5) (hq : q ≤ 91) :
    Pr[fun ps : List (BitVec PATH_BITS) =>
        14 ≤ ∑ i : Fin m, rowDelta ((ps.map fun p => extractSlices lo m p i).toFinset) |
      sampleList ($ᵗ BitVec PATH_BITS : ProbComp (BitVec PATH_BITS)) q] ≤
      ((8 : ℝ≥0∞) / 5) ^ 40 / (2 : ℝ≥0∞) ^ 210 := by
  have hT_ne0 : ((T_BASE : ℝ≥0∞) ^ 14) ≠ 0 := by unfold T_BASE; positivity
  have hT_net : ((T_BASE : ℝ≥0∞) ^ 14) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  have hmarkov :
      ((T_BASE : ℝ≥0∞) ^ 14) *
        Pr[fun ps : List (BitVec PATH_BITS) =>
            14 ≤ ∑ i : Fin m, rowDelta ((ps.map fun p => extractSlices lo m p i).toFinset) |
          sampleList ($ᵗ BitVec PATH_BITS : ProbComp (BitVec PATH_BITS)) q] ≤
        expectedValue (sampleList ($ᵗ BitVec PATH_BITS : ProbComp (BitVec PATH_BITS)) q)
          (fun ps => ∏ i : Fin m, (T_BASE : ℝ≥0∞) ^ rowDelta ((ps.map fun p => extractSlices lo m p i).toFinset)) := by
    rw [probEvent_eq_ev_ind, ← ev_const_mul]
    apply expectedValue_mono; intro ps
    by_cases h14 : 14 ≤ ∑ i : Fin m, rowDelta ((ps.map fun p => extractSlices lo m p i).toFinset)
    · rw [ind_of h14, mul_one, Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right' (by unfold T_BASE; norm_num) h14
    · rw [ind_of_not h14, mul_zero]; exact bot_le
  have hev :
      expectedValue (sampleList ($ᵗ BitVec PATH_BITS : ProbComp (BitVec PATH_BITS)) q)
        (fun ps => ∏ i : Fin m, (T_BASE : ℝ≥0∞) ^ rowDelta ((ps.map fun p => extractSlices lo m p i).toFinset)) ≤
      ((8 : ℝ≥0∞) / 5) ^ 40 := by
    have hlaw : 𝒮[(List.map (extractSlices lo m)) <$> sampleList ($ᵗ BitVec PATH_BITS : ProbComp (BitVec PATH_BITS)) q] =
        𝒮[sampleList ($ᵗ (Fin m → Fin 512) : ProbComp (Fin m → Fin 512)) q] := by
      rw [sampleList_map]
      have hcongr : ∀ n : Nat,
          𝒮[sampleList (extractSlices lo m <$> ($ᵗ BitVec PATH_BITS : ProbComp (BitVec PATH_BITS))) n] =
          𝒮[sampleList ($ᵗ (Fin m → Fin 512) : ProbComp (Fin m → Fin 512)) n] := by
        intro n
        induction n with
        | zero => rfl
        | succ n ihn =>
          simp only [sampleList]
          rw [evalSPMF_bind_left (map_extractSlices_uniform lo m hi hsum)]
          apply evalSPMF_bind_congr' _; intro x
          exact evalSPMF_bind_left ihn _
      exact hcongr q
    have hrew :
        expectedValue (sampleList ($ᵗ BitVec PATH_BITS : ProbComp (BitVec PATH_BITS)) q)
          (fun ps => ∏ i : Fin m, (T_BASE : ℝ≥0∞) ^ rowDelta ((ps.map fun p => extractSlices lo m p i).toFinset)) =
        expectedValue (sampleList ($ᵗ (Fin m → Fin 512) : ProbComp (Fin m → Fin 512)) q)
          (fun xs => ∏ i : Fin m, (T_BASE : ℝ≥0∞) ^ rowDelta ((xs.map fun v => v i).toFinset)) := by
      rw [← ev_congr_S hlaw, expectedValue_map]
      refine congrArg (expectedValue _) (funext fun ps => Finset.prod_congr rfl fun i _ => ?_)
      simp [List.map_map, Function.comp_def]
    rw [hrew, ev_prod_sampleList_pi m q (fun xs => (T_BASE : ℝ≥0∞) ^ rowDelta xs.toFinset)]
    calc (expectedValue (sampleList ($ᵗ Fin 512 : ProbComp (Fin 512)) q)
            (fun xs => (T_BASE : ℝ≥0∞) ^ rowDelta xs.toFinset)) ^ m
        ≤ (((8 : ℝ≥0∞) / 5) ^ 8) ^ m := pow_le_pow_left' (ev_rowDelta_le hq) m
      _ = ((8 : ℝ≥0∞) / 5) ^ (8 * m) := by rw [← pow_mul]
      _ ≤ ((8 : ℝ≥0∞) / 5) ^ 40 := by
          apply pow_le_pow_right'
          · rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]
            norm_num
          · omega
  have h210 : (T_BASE : ℝ≥0∞) ^ 14 = (2 : ℝ≥0∞) ^ 210 := by
    unfold T_BASE; norm_num
  rw [← h210]
  exact (ENNReal.le_div_iff_mul_le (Or.inl hT_ne0) (Or.inl hT_net)).mpr
    (by rw [mul_comm]; exact hmarkov.trans hev)

/-- **Master fixed-`q` bound (`q ≤ 91`)**:
    `Pr[PathBadAt | sampleList ($ᵗ BitVec PATH_BITS) q] ≤ 3 * ((8/5)^40 / 2^210)`. -/
theorem probEvent_pathBadAt_le {q : Nat} (hq : q ≤ 91) :
    Pr[PathBadAt | sampleList ($ᵗ BitVec PATH_BITS : ProbComp (BitVec PATH_BITS)) q] ≤
      3 * (((8 : ℝ≥0∞) / 5) ^ 40 / (2 : ℝ≥0∞) ^ 210) := by
  let E0 : List (BitVec PATH_BITS) → Prop := fun ps =>
    14 ≤ ∑ i : Fin 5, rowDelta ((ps.map fun p => extractSlices 2 5 p i).toFinset)
  let E1 : List (BitVec PATH_BITS) → Prop := fun ps =>
    14 ≤ ∑ i : Fin 4, rowDelta ((ps.map fun p => extractSlices 8 4 p i).toFinset)
  let E2 : List (BitVec PATH_BITS) → Prop := fun ps =>
    14 ≤ ∑ i : Fin 4, rowDelta ((ps.map fun p => extractSlices 5 4 p i).toFinset)
  have hsub : ∀ ps ∈ support (sampleList ($ᵗ BitVec PATH_BITS : ProbComp (BitVec PATH_BITS)) q),
      PathBadAt ps → (E0 ps ∨ E1 ps) ∨ E2 ps := by
    intro ps hps hbad
    have hlen : ps.length ≤ 91 := by
      rw [sampleList_length_of_mem _ q ps hps]; exact hq
    rcases pathBadAt_imp_mod3_sum_ge_14 hlen hbad with h0 | h1 | h2
    · left; left
      change 14 ≤ ∑ i : Fin 5, rowDelta ((ps.map fun p => extractSlices 2 5 p i).toFinset)
      rw [Fin.sum_univ_five]
      have hEq : ∀ (p : BitVec PATH_BITS),
          extractSlices 2 5 p 0 = rowSlice p 16 ∧
          extractSlices 2 5 p 1 = rowSlice p 13 ∧
          extractSlices 2 5 p 2 = rowSlice p 10 ∧
          extractSlices 2 5 p 3 = rowSlice p 7 ∧
          extractSlices 2 5 p 4 = rowSlice p 4 := fun p => ⟨rfl, rfl, rfl, rfl, rfl⟩
      simp only [Vset] at h0
      have e0 : (ps.map fun p => extractSlices 2 5 p 0) = ps.map (fun p => rowSlice p 16) :=
        List.map_congr_left fun p _ => (hEq p).1
      have e1 : (ps.map fun p => extractSlices 2 5 p 1) = ps.map (fun p => rowSlice p 13) :=
        List.map_congr_left fun p _ => (hEq p).2.1
      have e2 : (ps.map fun p => extractSlices 2 5 p 2) = ps.map (fun p => rowSlice p 10) :=
        List.map_congr_left fun p _ => (hEq p).2.2.1
      have e3 : (ps.map fun p => extractSlices 2 5 p 3) = ps.map (fun p => rowSlice p 7) :=
        List.map_congr_left fun p _ => (hEq p).2.2.2.1
      have e4 : (ps.map fun p => extractSlices 2 5 p 4) = ps.map (fun p => rowSlice p 4) :=
        List.map_congr_left fun p _ => (hEq p).2.2.2.2
      rw [e0, e1, e2, e3, e4]; omega
    · left; right
      change 14 ≤ ∑ i : Fin 4, rowDelta ((ps.map fun p => extractSlices 8 4 p i).toFinset)
      rw [Fin.sum_univ_four]
      have hEq : ∀ (p : BitVec PATH_BITS),
          extractSlices 8 4 p 0 = rowSlice p 14 ∧
          extractSlices 8 4 p 1 = rowSlice p 11 ∧
          extractSlices 8 4 p 2 = rowSlice p 8 ∧
          extractSlices 8 4 p 3 = rowSlice p 5 := fun p => ⟨rfl, rfl, rfl, rfl⟩
      simp only [Vset] at h1
      have e0 : (ps.map fun p => extractSlices 8 4 p 0) = ps.map (fun p => rowSlice p 14) :=
        List.map_congr_left fun p _ => (hEq p).1
      have e1 : (ps.map fun p => extractSlices 8 4 p 1) = ps.map (fun p => rowSlice p 11) :=
        List.map_congr_left fun p _ => (hEq p).2.1
      have e2 : (ps.map fun p => extractSlices 8 4 p 2) = ps.map (fun p => rowSlice p 8) :=
        List.map_congr_left fun p _ => (hEq p).2.2.1
      have e3 : (ps.map fun p => extractSlices 8 4 p 3) = ps.map (fun p => rowSlice p 5) :=
        List.map_congr_left fun p _ => (hEq p).2.2.2
      rw [e0, e1, e2, e3]; omega
    · right
      change 14 ≤ ∑ i : Fin 4, rowDelta ((ps.map fun p => extractSlices 5 4 p i).toFinset)
      rw [Fin.sum_univ_four]
      have hEq : ∀ (p : BitVec PATH_BITS),
          extractSlices 5 4 p 0 = rowSlice p 15 ∧
          extractSlices 5 4 p 1 = rowSlice p 12 ∧
          extractSlices 5 4 p 2 = rowSlice p 9 ∧
          extractSlices 5 4 p 3 = rowSlice p 6 := fun p => ⟨rfl, rfl, rfl, rfl⟩
      simp only [Vset] at h2
      have e0 : (ps.map fun p => extractSlices 5 4 p 0) = ps.map (fun p => rowSlice p 15) :=
        List.map_congr_left fun p _ => (hEq p).1
      have e1 : (ps.map fun p => extractSlices 5 4 p 1) = ps.map (fun p => rowSlice p 12) :=
        List.map_congr_left fun p _ => (hEq p).2.1
      have e2 : (ps.map fun p => extractSlices 5 4 p 2) = ps.map (fun p => rowSlice p 9) :=
        List.map_congr_left fun p _ => (hEq p).2.2.1
      have e3 : (ps.map fun p => extractSlices 5 4 p 3) = ps.map (fun p => rowSlice p 6) :=
        List.map_congr_left fun p _ => (hEq p).2.2.2
      rw [e0, e1, e2, e3]; omega
  calc Pr[PathBadAt | sampleList ($ᵗ BitVec PATH_BITS : ProbComp (BitVec PATH_BITS)) q]
      ≤ Pr[fun ps => (E0 ps ∨ E1 ps) ∨ E2 ps | sampleList ($ᵗ BitVec PATH_BITS : ProbComp (BitVec PATH_BITS)) q] :=
        probEvent_mono hsub
    _ ≤ (Pr[E0 | sampleList ($ᵗ BitVec PATH_BITS : ProbComp (BitVec PATH_BITS)) q] +
          Pr[E1 | sampleList ($ᵗ BitVec PATH_BITS : ProbComp (BitVec PATH_BITS)) q]) +
          Pr[E2 | sampleList ($ᵗ BitVec PATH_BITS : ProbComp (BitVec PATH_BITS)) q] :=
        (probEvent_or_le _ _ _).trans (add_le_add (probEvent_or_le _ _ _) le_rfl)
    _ ≤ (((8 : ℝ≥0∞) / 5) ^ 40 / (2 : ℝ≥0∞) ^ 210 + ((8 : ℝ≥0∞) / 5) ^ 40 / (2 : ℝ≥0∞) ^ 210) +
          ((8 : ℝ≥0∞) / 5) ^ 40 / (2 : ℝ≥0∞) ^ 210 := by
        exact add_le_add (add_le_add
          (probEvent_slices_sum_ge_14 2 5 6 q (by decide) (by decide) hq)
          (probEvent_slices_sum_ge_14 8 4 9 q (by decide) (by decide) hq))
          (probEvent_slices_sum_ge_14 5 4 12 q (by decide) (by decide) hq)
    _ = 3 * (((8 : ℝ≥0∞) / 5) ^ 40 / (2 : ℝ≥0∞) ^ 210) := by ring

/-! ### 4. Binomial Mixing over `sampleList dist N_LOAD_BE` & Final `≤ 2^-144` Bound -/

theorem probEvent_filter_path_eq_avg
    (dist : ProbComp HMsgOut) (_hpf : Pr[⊥ | dist] = 0)
    (pos : Fin HT_INST) (M : Nat) (hM : 1 ≤ M)
    (hjoint : ∀ b : BitVec PATH_BITS,
      Pr[fun gd : HMsgOut => gd.pos = pos ∧ gd.path53 = b | dist] =
        (M : ℝ≥0∞)⁻¹ * ((2 ^ 53 : ℕ) : ℝ≥0∞)⁻¹)
    (hmiss : Pr[fun gd : HMsgOut => gd.pos ≠ pos | dist] = 1 - (M : ℝ≥0∞)⁻¹)
    (P : List (BitVec PATH_BITS) → Prop) :
    ∀ (n : Nat) (acc : List (BitVec PATH_BITS)),
      (Pr[fun t : List HMsgOut =>
          P (acc ++ (t.filter (fun gd => decide (gd.pos = pos))).map (·.path53)) |
        sampleList dist n]).toReal =
      avg (1 / (M : ℝ)) n (fun q =>
        (Pr[fun ps : List (BitVec PATH_BITS) => P (acc ++ ps) |
          sampleList ($ᵗ BitVec PATH_BITS : ProbComp (BitVec PATH_BITS)) q]).toReal) := by
  intro n
  induction n with
  | zero =>
    intro acc
    classical
    show (Pr[fun t : List HMsgOut =>
        P (acc ++ (t.filter (fun gd => decide (gd.pos = pos))).map (·.path53)) | pure []]).toReal =
      (Pr[fun ps : List (BitVec PATH_BITS) => P (acc ++ ps) | pure []]).toReal
    rw [probEvent_pure, probEvent_pure]
    simp only [List.filter_nil, List.map_nil]
  | succ n ih =>
    intro acc
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have h1M_le : (M : ℝ≥0∞)⁻¹ ≤ 1 := by
      rw [ENNReal.inv_le_one]; exact_mod_cast hM
    have hunfold :
        Pr[fun t : List HMsgOut =>
            P (acc ++ (t.filter (fun gd => decide (gd.pos = pos))).map (·.path53)) |
          sampleList dist (n + 1)] =
        (1 - (M : ℝ≥0∞)⁻¹) *
          Pr[fun t : List HMsgOut =>
              P (acc ++ (t.filter (fun gd => decide (gd.pos = pos))).map (·.path53)) |
            sampleList dist n] +
        (M : ℝ≥0∞)⁻¹ * ∑' b : BitVec PATH_BITS, ((2 ^ 53 : ℕ) : ℝ≥0∞)⁻¹ *
          Pr[fun t : List HMsgOut =>
              P ((acc ++ [b]) ++ (t.filter (fun gd => decide (gd.pos = pos))).map (·.path53)) |
            sampleList dist n] := by
      simp only [sampleList]
      rw [probEvent_bind_eq_tsum]
      have hsplit : ∀ gd : HMsgOut,
          Pr[= gd | dist] *
            Pr[fun t : List HMsgOut =>
                P (acc ++ (t.filter (fun gd => decide (gd.pos = pos))).map (·.path53)) |
              sampleList dist n >>= fun ts => pure (gd :: ts)] =
          (if gd.pos ≠ pos then Pr[= gd | dist] *
            Pr[fun t : List HMsgOut =>
                P (acc ++ (t.filter (fun gd => decide (gd.pos = pos))).map (·.path53)) |
              sampleList dist n] else 0) +
          (if gd.pos = pos then Pr[= gd | dist] *
            Pr[fun t : List HMsgOut =>
                P ((acc ++ [gd.path53]) ++ (t.filter (fun gd => decide (gd.pos = pos))).map (·.path53)) |
              sampleList dist n] else 0) := by
        intro gd
        have hmap : Pr[fun t : List HMsgOut =>
              P (acc ++ (t.filter (fun gd => decide (gd.pos = pos))).map (·.path53)) |
            sampleList dist n >>= fun ts => pure (gd :: ts)] =
            Pr[fun ts : List HMsgOut =>
              P (acc ++ ((gd :: ts).filter (fun g => decide (g.pos = pos))).map (·.path53)) |
              sampleList dist n] := by
          rw [show (sampleList dist n >>= fun ts => pure (gd :: ts)) = (fun ts => gd :: ts) <$> sampleList dist n by
            rw [map_eq_bind_pure_comp]; rfl, probEvent_map]; rfl
        rw [hmap]
        by_cases hgp : gd.pos = pos
        · rw [if_neg (not_not.mpr hgp), if_pos hgp, zero_add]
          congr 1; congr 1; funext ts
          simp only [List.filter_cons, hgp, decide_true, ↓reduceIte, List.map_cons, List.append_assoc,
            List.singleton_append]
        · rw [if_pos hgp, if_neg hgp, add_zero]
          congr 1; congr 1; funext ts
          simp only [List.filter_cons, decide_eq_false hgp, Bool.false_eq_true, ↓reduceIte]
      simp_rw [hsplit]
      rw [ENNReal.tsum_add]
      congr 1
      · have h1 : (∑' gd : HMsgOut, if gd.pos ≠ pos then Pr[= gd | dist] *
            Pr[fun t : List HMsgOut =>
                P (acc ++ (t.filter (fun gd => decide (gd.pos = pos))).map (·.path53)) |
              sampleList dist n] else 0) =
            (∑' gd : HMsgOut, if gd.pos ≠ pos then Pr[= gd | dist] else 0) *
            Pr[fun t : List HMsgOut =>
                P (acc ++ (t.filter (fun gd => decide (gd.pos = pos))).map (·.path53)) |
              sampleList dist n] := by
          rw [← ENNReal.tsum_mul_right]
          refine tsum_congr fun gd => by split_ifs <;> simp
        rw [h1, ← probEvent_eq_tsum_ite, hmiss]
      · have hgroup :
            (∑' gd : HMsgOut, if gd.pos = pos then Pr[= gd | dist] *
              Pr[fun t : List HMsgOut =>
                  P ((acc ++ [gd.path53]) ++ (t.filter (fun gd => decide (gd.pos = pos))).map (·.path53)) |
                sampleList dist n] else 0) =
            ∑' b : BitVec PATH_BITS, ∑' gd : HMsgOut,
              if gd.pos = pos ∧ gd.path53 = b then Pr[= gd | dist] *
                Pr[fun t : List HMsgOut =>
                    P ((acc ++ [b]) ++ (t.filter (fun gd => decide (gd.pos = pos))).map (·.path53)) |
                  sampleList dist n] else 0 := by
          rw [ENNReal.tsum_comm]
          refine tsum_congr fun gd => ?_
          rw [tsum_fintype]
          by_cases hgp : gd.pos = pos
          · rw [if_pos hgp]
            have : ∀ b : BitVec PATH_BITS,
                (if gd.pos = pos ∧ gd.path53 = b then Pr[= gd | dist] *
                  Pr[fun t : List HMsgOut =>
                      P ((acc ++ [b]) ++ (t.filter (fun gd => decide (gd.pos = pos))).map (·.path53)) |
                    sampleList dist n] else 0) =
                if b = gd.path53 then Pr[= gd | dist] *
                  Pr[fun t : List HMsgOut =>
                      P ((acc ++ [gd.path53]) ++ (t.filter (fun gd => decide (gd.pos = pos))).map (·.path53)) |
                    sampleList dist n] else 0 := fun b => by
              by_cases hb : b = gd.path53
              · subst hb; simp [hgp]
              · rw [if_neg (fun h => hb h.2.symm), if_neg hb]
            simp_rw [this]
            rw [Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ↓reduceIte]
          · rw [if_neg hgp]
            symm
            apply Finset.sum_eq_zero; intro b _
            rw [if_neg (fun h => hgp h.1)]
        rw [hgroup, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun b => ?_
        have hpull : (∑' gd : HMsgOut, if gd.pos = pos ∧ gd.path53 = b then Pr[= gd | dist] *
            Pr[fun t : List HMsgOut =>
                P ((acc ++ [b]) ++ (t.filter (fun gd => decide (gd.pos = pos))).map (·.path53)) |
              sampleList dist n] else 0) =
            (∑' gd : HMsgOut, if gd.pos = pos ∧ gd.path53 = b then Pr[= gd | dist] else 0) *
            Pr[fun t : List HMsgOut =>
                P ((acc ++ [b]) ++ (t.filter (fun gd => decide (gd.pos = pos))).map (·.path53)) |
              sampleList dist n] := by
          rw [← ENNReal.tsum_mul_right]
          refine tsum_congr fun gd => by split_ifs <;> simp
        rw [hpull, ← probEvent_eq_tsum_ite, hjoint b, mul_assoc]
    rw [hunfold]
    have hfin1 : (1 - (M : ℝ≥0∞)⁻¹) *
        Pr[fun t : List HMsgOut =>
            P (acc ++ (t.filter (fun gd => decide (gd.pos = pos))).map (·.path53)) |
          sampleList dist n] ≠ ⊤ :=
      ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
        (ne_top_of_le_ne_top ENNReal.one_ne_top probEvent_le_one)
    have hfin_b : ∀ b : BitVec PATH_BITS, ((2 ^ 53 : ℕ) : ℝ≥0∞)⁻¹ *
        Pr[fun t : List HMsgOut =>
            P ((acc ++ [b]) ++ (t.filter (fun gd => decide (gd.pos = pos))).map (·.path53)) |
          sampleList dist n] ≠ ⊤ := fun b =>
      ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top ENNReal.one_ne_top probEvent_le_one)
    have hfin2 : (M : ℝ≥0∞)⁻¹ * ∑' b : BitVec PATH_BITS, ((2 ^ 53 : ℕ) : ℝ≥0∞)⁻¹ *
        Pr[fun t : List HMsgOut =>
            P ((acc ++ [b]) ++ (t.filter (fun gd => decide (gd.pos = pos))).map (·.path53)) |
          sampleList dist n] ≠ ⊤ := by
      rw [tsum_fintype]
      have hMinv : (M : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by exact_mod_cast (by omega : M ≠ 0))
      exact ENNReal.mul_ne_top hMinv (ENNReal.sum_ne_top.mpr fun b _ => hfin_b b)
    rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_sub_of_le h1M_le ENNReal.one_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ← one_div]
    rw [ih acc]
    rw [tsum_fintype, ENNReal.toReal_sum (fun b _ => hfin_b b)]
    simp_rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ih]
    have havg_sum :
        ∑ b : BitVec PATH_BITS, ((2 ^ 53 : ℕ) : ℝ)⁻¹ *
          avg (1 / (M : ℝ)) n (fun q =>
            (Pr[fun ps : List (BitVec PATH_BITS) => P ((acc ++ [b]) ++ ps) |
              sampleList ($ᵗ BitVec PATH_BITS : ProbComp (BitVec PATH_BITS)) q]).toReal) =
        avg (1 / (M : ℝ)) n (fun q =>
          (Pr[fun ps : List (BitVec PATH_BITS) => P (acc ++ ps) |
            sampleList ($ᵗ BitVec PATH_BITS : ProbComp (BitVec PATH_BITS)) (q + 1)]).toReal) := by
      have hlin : ∀ (s : Finset (BitVec PATH_BITS)) (g : BitVec PATH_BITS → Nat → ℝ),
          ∑ b ∈ s, avg (1 / (M : ℝ)) n (g b) = avg (1 / (M : ℝ)) n (fun q => ∑ b ∈ s, g b q) := by
        intro s g
        induction s using Finset.cons_induction with
        | empty =>
          simp only [Finset.sum_empty]
          exact (avg_const' _ 0 n).symm
        | cons a s ha ihs =>
          rw [Finset.sum_cons, ihs, ← avg_add']
          congr 1; funext q; rw [Finset.sum_cons]
      simp_rw [← avg_mul_left']
      rw [hlin]
      refine congrArg (avg (1 / (M : ℝ)) n) (funext fun q => ?_)
      have hstep53 :
          Pr[fun ps : List (BitVec PATH_BITS) => P (acc ++ ps) |
            sampleList ($ᵗ BitVec PATH_BITS : ProbComp (BitVec PATH_BITS)) (q + 1)] =
          ∑ b : BitVec PATH_BITS, ((2 ^ 53 : ℕ) : ℝ≥0∞)⁻¹ *
            Pr[fun ps : List (BitVec PATH_BITS) => P ((acc ++ [b]) ++ ps) |
              sampleList ($ᵗ BitVec PATH_BITS : ProbComp (BitVec PATH_BITS)) q] := by
        simp only [sampleList]
        rw [probEvent_bind_eq_tsum, tsum_fintype]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [probOutput_uniformSample, card_bitVec_pathBits]
        congr 1
        rw [show (sampleList ($ᵗ BitVec PATH_BITS : ProbComp (BitVec PATH_BITS)) q >>= fun ps => pure (b :: ps)) =
            (fun ps => b :: ps) <$> sampleList ($ᵗ BitVec PATH_BITS : ProbComp (BitVec PATH_BITS)) q by
              rw [map_eq_bind_pure_comp]; rfl, probEvent_map]
        congr 1; funext ps
        simp only [Function.comp_apply, List.append_assoc, List.singleton_append]
      rw [hstep53, ENNReal.toReal_sum (fun b _ =>
        ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top ENNReal.one_ne_top probEvent_le_one))]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [havg_sum]
    simp only [avg]
    ring

/-- Upper bound on `tailUbN M_PR_FLOOR_BE N_LOAD_BE 92` via `norm_num` (no `decide` on `92!`). -/
theorem tailUbN_92_le : tailUbN M_PR_FLOOR_BE N_LOAD_BE 92 ≤ 61 * 10 ^ 39 := by
  unfold tailUbN dcl
  apply Nat.div_le_of_le_mul
  have h1 : S320 * N_LOAD_BE ^ 92 ≤ (61 * 10 ^ 39 - 1) * ((92 : ℕ).factorial * M_PR_FLOOR_BE ^ 92) := by
    unfold S320 N_LOAD_BE M_PR_FLOOR_BE
    rw [show (2 : ℕ) ^ 320 = 2 ^ 160 * 2 ^ 160 by rw [← pow_add]]
    norm_num [Nat.factorial]
  have h2 : (61 * 10 ^ 39 - 1) * ((92 : ℕ).factorial * M_PR_FLOOR_BE ^ 92) +
      (92 : ℕ).factorial * M_PR_FLOOR_BE ^ 92 =
      (61 * 10 ^ 39) * ((92 : ℕ).factorial * M_PR_FLOOR_BE ^ 92) := by
    have : 1 ≤ 61 * 10 ^ 39 := by norm_num
    zify [this]; ring
  omega

/-- Arithmetic certificate:
    `HT_INST * (tailUbN M_PR_FLOOR_BE N_LOAD_BE 92 / 2^320 + 3 * (8/5)^40 / 2^210) ≤ 2^-144`. -/
theorem badExtRow0M_arith_cert :
    (HT_INST : ℝ) * ((tailUbN M_PR_FLOOR_BE N_LOAD_BE 92 : ℝ) / (S320 : ℝ) +
      3 * (((8 : ℝ) / 5) ^ 40 / (2 : ℝ) ^ 210)) ≤ (1 : ℝ) / (2 : ℝ) ^ 144 := by
  have ht : (tailUbN M_PR_FLOOR_BE N_LOAD_BE 92 : ℝ) ≤ (61 * 10 ^ 39 : ℝ) := by
    exact_mod_cast tailUbN_92_le
  calc (HT_INST : ℝ) * ((tailUbN M_PR_FLOOR_BE N_LOAD_BE 92 : ℝ) / (S320 : ℝ) +
          3 * (((8 : ℝ) / 5) ^ 40 / (2 : ℝ) ^ 210))
      ≤ (HT_INST : ℝ) * ((61 * 10 ^ 39 : ℝ) / (S320 : ℝ) +
          3 * (((8 : ℝ) / 5) ^ 40 / (2 : ℝ) ^ 210)) := by gcongr
    _ ≤ (1 : ℝ) / (2 : ℝ) ^ 144 := by
        have hS320 : (S320 : ℝ) = (2 : ℝ) ^ 160 * (2 : ℝ) ^ 160 := by
          unfold S320
          rw [show (2 : ℕ) ^ 320 = 2 ^ 160 * 2 ^ 160 by rw [← pow_add]]
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [hS320]; unfold HT_INST; norm_num

/-- **Master `BadExtRow0M` Tail Bound (`≤ 2^-144`)** on `sampleList dist N_LOAD_BE`
    for ANY survivor set `S : Finset (Fin HT_INST)` with `M_PR_FLOOR_BE ≤ S.card`. -/
theorem probEvent_badExtRow0M_le
    (dist : ProbComp HMsgOut) (hpf : Pr[⊥ | dist] = 0)
    (S : Finset (Fin HT_INST)) (hS : M_PR_FLOOR_BE ≤ S.card)
    (hsupp : ∀ gd ∈ support dist, gd.pos ∈ S)
    (hjoint : ∀ pos ∈ S, ∀ b : BitVec PATH_BITS,
      Pr[fun gd : HMsgOut => gd.pos = pos ∧ gd.path53 = b | dist] =
        (S.card : ℝ≥0∞)⁻¹ * ((2 ^ 53 : ℕ) : ℝ≥0∞)⁻¹)
    (hmiss : ∀ pos ∈ S,
      Pr[fun gd : HMsgOut => gd.pos ≠ pos | dist] = 1 - (S.card : ℝ≥0∞)⁻¹) :
    Pr[BadExtRow0M | sampleList dist N_LOAD_BE] ≤ ((2 : ℝ≥0∞) ^ 144)⁻¹ := by
  have hmem_S : ∀ t ∈ support (sampleList dist N_LOAD_BE), ∀ gd ∈ t, gd.pos ∈ S := by
    have hall : ∀ n t, t ∈ support (sampleList dist n) → ∀ gd ∈ t, gd.pos ∈ S := by
      intro n
      induction n with
      | zero => intro t ht; simp [sampleList] at ht; subst ht; intro gd h; cases h
      | succ n ihn =>
        intro t ht
        simp only [sampleList, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ht
        obtain ⟨x, hx, ts, hts, rfl⟩ := ht
        intro gd hgd
        rcases List.mem_cons.mp hgd with rfl | hgd
        · exact hsupp gd hx
        · exact ihn ts hts gd hgd
    exact hall N_LOAD_BE
  have hincl : ∀ t ∈ support (sampleList dist N_LOAD_BE), BadExtRow0M t → ∃ pos ∈ S, BadExtRow0At pos t := by
    intro t ht ⟨pos, b, hall⟩
    by_cases hpos : pos ∈ S
    · exact ⟨pos, hpos, b, hall⟩
    · exfalso
      have h0 := hall ⟨0, by decide⟩
      have hflt : (t.filter (fun gd => decide (gd.pos = pos))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro gd hgd
        simp only [decide_eq_true_eq]
        intro heq; exact hpos (heq ▸ hmem_S t ht gd hgd)
      have hnil : ownerRootDisclosedRev [] pos (R_MID - 3) (256 * b.val + 0) := by
        have h1 := (ownerRootDisclosedRev_iff_path t pos (R_MID - 3) (256 * b.val + 0)).mp h0
        rw [hflt] at h1
        exact (ownerRootDisclosedRev_iff_path [] pos (R_MID - 3) (256 * b.val + 0)).mpr h1
      exact not_ownerRootDisclosed_nil pos (R_MID - 3) _ hnil
  have hunion :
      Pr[BadExtRow0M | sampleList dist N_LOAD_BE] ≤
        ∑ pos ∈ S, Pr[BadExtRow0At pos | sampleList dist N_LOAD_BE] := by
    calc Pr[BadExtRow0M | sampleList dist N_LOAD_BE]
        ≤ Pr[fun t => ∃ pos ∈ S, BadExtRow0At pos t | sampleList dist N_LOAD_BE] :=
          probEvent_mono hincl
      _ ≤ ∑ pos ∈ S, Pr[BadExtRow0At pos | sampleList dist N_LOAD_BE] := by
          rw [probEvent_eq_ev_ind]
          calc expectedValue (sampleList dist N_LOAD_BE) (fun t => ind (∃ pos ∈ S, BadExtRow0At pos t))
              ≤ expectedValue (sampleList dist N_LOAD_BE) (fun t => ∑ pos ∈ S, ind (BadExtRow0At pos t)) := by
                apply expectedValue_mono; intro t
                by_cases h : ∃ pos ∈ S, BadExtRow0At pos t
                · obtain ⟨pos, hpos, hAt⟩ := h
                  rw [ind_of ⟨pos, hpos, hAt⟩]
                  calc (1 : ℝ≥0∞) = ind (BadExtRow0At pos t) := (ind_of hAt).symm
                    _ ≤ ∑ p ∈ S, ind (BadExtRow0At p t) :=
                        Finset.single_le_sum (f := fun p => ind (BadExtRow0At p t))
                          (fun _ _ => bot_le) hpos
                · rw [ind_of_not h]; exact bot_le
            _ = ∑ pos ∈ S, Pr[BadExtRow0At pos | sampleList dist N_LOAD_BE] := by
                rw [ev_finset_sum]
                refine Finset.sum_congr rfl fun pos _ => (probEvent_eq_ev_ind _ _).symm
  let cBad : ℝ := 3 * (((8 : ℝ) / 5) ^ 40 / (2 : ℝ) ^ 210)
  have hpos_bd : ∀ pos ∈ S,
      Pr[BadExtRow0At pos | sampleList dist N_LOAD_BE] ≤
        ENNReal.ofReal ((tailUbN M_PR_FLOOR_BE N_LOAD_BE 92 : ℝ) / (S320 : ℝ) + cBad) := by
    intro pos hpos
    have hS1 : 1 ≤ S.card := by unfold M_PR_FLOOR_BE at hS; omega
    have htoR : (Pr[BadExtRow0At pos | sampleList dist N_LOAD_BE]).toReal ≤
        (tailUbN M_PR_FLOOR_BE N_LOAD_BE 92 : ℝ) / (S320 : ℝ) + cBad := by
      have heq_f : Pr[BadExtRow0At pos | sampleList dist N_LOAD_BE] =
          Pr[fun t : List HMsgOut =>
              PathBadAt ([] ++ (t.filter (fun gd => decide (gd.pos = pos))).map (·.path53)) |
            sampleList dist N_LOAD_BE] := by
        congr 1; funext t
        rw [List.nil_append]
        exact propext (badExtRow0At_iff_pathBadAt pos t)
      rw [heq_f, probEvent_filter_path_eq_avg dist hpf pos S.card hS1 (hjoint pos hpos) (hmiss pos hpos) PathBadAt]
      have hp0 : (0 : ℝ) ≤ 1 / (S.card : ℝ) := by positivity
      have hp_le : 1 / (S.card : ℝ) ≤ 1 / (M_PR_FLOOR_BE : ℝ) :=
        one_div_le_one_div_of_le (by unfold M_PR_FLOOR_BE; positivity) (by exact_mod_cast hS)
      have hp1 : 1 / (M_PR_FLOOR_BE : ℝ) ≤ 1 := by
        rw [div_le_one (by unfold M_PR_FLOOR_BE; positivity)]; unfold M_PR_FLOOR_BE; norm_num
      have hpS1 : 1 / (S.card : ℝ) ≤ 1 := hp_le.trans hp1
      have hpt : ∀ q : Nat,
          (Pr[fun ps : List (BitVec PATH_BITS) => PathBadAt ([] ++ ps) |
            sampleList ($ᵗ BitVec PATH_BITS : ProbComp (BitVec PATH_BITS)) q]).toReal ≤
          (if 92 ≤ q then (1 : ℝ) else 0) + cBad := by
        intro q
        simp only [List.nil_append]
        by_cases hq : 92 ≤ q
        · rw [if_pos hq]
          have h1le : Pr[PathBadAt | sampleList ($ᵗ BitVec PATH_BITS : ProbComp (BitVec PATH_BITS)) q] ≤ 1 :=
            probEvent_le_one
          have h1 : (Pr[PathBadAt | sampleList ($ᵗ BitVec PATH_BITS : ProbComp (BitVec PATH_BITS)) q]).toReal ≤ 1 := by
            have := ENNReal.toReal_mono ENNReal.one_ne_top h1le
            simpa using this
          have hc0 : 0 ≤ cBad := by unfold cBad; positivity
          linarith
        · rw [if_neg hq, zero_add]
          have hbd := probEvent_pathBadAt_le (q := q) (by omega)
          have hfin : (3 : ℝ≥0∞) * (((8 : ℝ≥0∞) / 5) ^ 40 / (2 : ℝ≥0∞) ^ 210) ≠ ⊤ := by
            refine ENNReal.mul_ne_top (by norm_num) (ENNReal.div_ne_top ?_ (by norm_num))
            exact ENNReal.pow_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))
          have hto := ENNReal.toReal_mono hfin hbd
          have hcEq : ((3 : ℝ≥0∞) * (((8 : ℝ≥0∞) / 5) ^ 40 / (2 : ℝ≥0∞) ^ 210)).toReal = cBad := by
            unfold cBad
            rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_div,
              ENNReal.toReal_pow]
            norm_num
          rwa [hcEq] at hto
      have hmono_tail : Monotone (fun q : Nat => if 92 ≤ q then (1 : ℝ) else 0) := by
        intro a b hab
        dsimp only
        split_ifs <;> linarith
      calc avg (1 / (S.card : ℝ)) N_LOAD_BE (fun q =>
              (Pr[fun ps : List (BitVec PATH_BITS) => PathBadAt ([] ++ ps) |
                sampleList ($ᵗ BitVec PATH_BITS : ProbComp (BitVec PATH_BITS)) q]).toReal)
          ≤ avg (1 / (S.card : ℝ)) N_LOAD_BE (fun q => (if 92 ≤ q then (1 : ℝ) else 0) + cBad) := by
            have hle := avg_nonneg' hp0 hpS1 N_LOAD_BE (f := fun q =>
              ((if 92 ≤ q then (1 : ℝ) else 0) + cBad) -
                (Pr[fun ps : List (BitVec PATH_BITS) => PathBadAt ([] ++ ps) |
                  sampleList ($ᵗ BitVec PATH_BITS : ProbComp (BitVec PATH_BITS)) q]).toReal)
              (fun q => sub_nonneg.mpr (hpt q))
            have hsub_eq := avg_add' (1 / (S.card : ℝ)) N_LOAD_BE
              (fun q => ((if 92 ≤ q then (1 : ℝ) else 0) + cBad) -
                (Pr[fun ps : List (BitVec PATH_BITS) => PathBadAt ([] ++ ps) |
                  sampleList ($ᵗ BitVec PATH_BITS : ProbComp (BitVec PATH_BITS)) q]).toReal)
              (fun q => (Pr[fun ps : List (BitVec PATH_BITS) => PathBadAt ([] ++ ps) |
                sampleList ($ᵗ BitVec PATH_BITS : ProbComp (BitVec PATH_BITS)) q]).toReal)
            simp only [sub_add_cancel] at hsub_eq
            linarith
        _ = avg (1 / (S.card : ℝ)) N_LOAD_BE (fun q => if 92 ≤ q then (1 : ℝ) else 0) + cBad := by
            rw [avg_add', avg_const']
        _ ≤ avg (1 / (M_PR_FLOOR_BE : ℝ)) N_LOAD_BE (fun q => if 92 ≤ q then (1 : ℝ) else 0) + cBad := by
            gcongr
            exact avg_mono_p hp0 hp_le hp1 N_LOAD_BE (fun q => if 92 ≤ q then (1 : ℝ) else 0) hmono_tail
        _ ≤ (tailUbN M_PR_FLOOR_BE N_LOAD_BE 92 : ℝ) / (S320 : ℝ) + cBad := by
            gcongr
            exact avg_tail_le_tailUbN (by unfold M_PR_FLOOR_BE; omega) N_LOAD_BE 92
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top probEvent_le_one)]
    exact ENNReal.ofReal_le_ofReal htoR
  have hScard_le : S.card ≤ HT_INST := (Finset.card_le_univ S).trans (by simp)
  calc Pr[BadExtRow0M | sampleList dist N_LOAD_BE]
      ≤ ∑ pos ∈ S, Pr[BadExtRow0At pos | sampleList dist N_LOAD_BE] := hunion
    _ ≤ ∑ _pos ∈ S, ENNReal.ofReal ((tailUbN M_PR_FLOOR_BE N_LOAD_BE 92 : ℝ) / (S320 : ℝ) + cBad) :=
        Finset.sum_le_sum hpos_bd
    _ = (S.card : ℝ≥0∞) * ENNReal.ofReal ((tailUbN M_PR_FLOOR_BE N_LOAD_BE 92 : ℝ) / (S320 : ℝ) + cBad) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (HT_INST : ℝ≥0∞) * ENNReal.ofReal ((tailUbN M_PR_FLOOR_BE N_LOAD_BE 92 : ℝ) / (S320 : ℝ) + cBad) := by
        gcongr
    _ = ENNReal.ofReal ((HT_INST : ℝ) * ((tailUbN M_PR_FLOOR_BE N_LOAD_BE 92 : ℝ) / (S320 : ℝ) + cBad)) := by
        rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ 144) := ENNReal.ofReal_le_ofReal badExtRow0M_arith_cert
    _ = ((2 : ℝ≥0∞) ^ 144)⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity)]
        norm_num

/-! ### 5. Detached-Game Transfer for Monotone `Bad : List D → Prop` -/

theorem sd_subset_append_of_inv {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]
    {base0 early0 : List D} {srem : Nat} {s : St G Msg D}
    (hI : Inv base0 early0 srem s) (hK : s.core.early.length ≤ early0.length) :
    ∀ x ∈ s.core.sd, x ∈ base0 ++ early0 := by
  intro x hx
  rcases hI.core.hsd x hx with hb | ⟨k, g, m, he, _⟩
  · apply List.mem_append_left
    rw [← hI.hbase]
    exact List.mem_append_left _ (List.mem_reverse.mpr hb)
  · apply List.mem_append_right
    have hk_lt : k < s.core.early.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at he
      cases he
    have he0 := hI.hval k g m x he (lt_of_lt_of_le hk_lt hK)
    exact List.mem_of_getElem? he0

/-- **Detached-game transfer for any monotone bad predicate on `c.sd`**:
    `Pr[Bad c.sd | detGame P adv Q L] ≤ Pr[Bad | sampleList P.dist (L + N)] + Pr[N < c.early.length | detGame P adv Q L]`. -/
theorem detGame_monotone_bad_le
    {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]
    (P : Prm G D) (adv : Adv G Msg D) (Q L N : Nat)
    (Bad : List D → Prop) (hmono : ∀ {s t : List D}, (∀ x ∈ s, x ∈ t) → Bad s → Bad t) :
    Pr[fun c => Bad c.sd | detGame P adv Q L] ≤
      Pr[Bad | sampleList P.dist (L + N)] +
        Pr[fun c => N < c.early.length | detGame P adv Q L] := by
  classical
  have h1 : Pr[fun c => Bad c.sd | detGame P adv Q L] =
      expectedValue (sampleList P.dist L) (fun b =>
        expectedValue (sampleList P.dist N) (fun e =>
          Pr[fun s => Bad s.core.sd | run P adv Q L (initSt b e)])) := by
    rw [probEvent_eq_ev_ind, ev_congr_S (detGame_eq_blind P adv Q L N), ← probEvent_eq_ev_ind]
    rw [probEvent_bind_eq_ev']
    refine congrArg (expectedValue _) (funext fun b => ?_)
    rw [probEvent_bind_eq_ev']
    refine congrArg (expectedValue _) (funext fun e => ?_)
    rw [show (run P adv Q L (initSt b e) >>= fun s => pure s.core) =
        (fun s => s.core) <$> run P adv Q L (initSt b e) by rw [map_eq_bind_pure_comp]; rfl,
      probEvent_map]; rfl
  have h2 : Pr[fun c => N < c.early.length | detGame P adv Q L] =
      expectedValue (sampleList P.dist L) (fun b =>
        expectedValue (sampleList P.dist N) (fun e =>
          Pr[fun s => N < s.core.early.length | run P adv Q L (initSt b e)])) := by
    rw [probEvent_eq_ev_ind, ev_congr_S (detGame_eq_blind P adv Q L N), ← probEvent_eq_ev_ind]
    rw [probEvent_bind_eq_ev']
    refine congrArg (expectedValue _) (funext fun b => ?_)
    rw [probEvent_bind_eq_ev']
    refine congrArg (expectedValue _) (funext fun e => ?_)
    rw [show (run P adv Q L (initSt b e) >>= fun s => pure s.core) =
        (fun s => s.core) <$> run P adv Q L (initSt b e) by rw [map_eq_bind_pure_comp]; rfl,
      probEvent_map]; rfl
  have hper : ∀ b ∈ support (sampleList P.dist L), ∀ e ∈ support (sampleList P.dist N),
      Pr[fun s => Bad s.core.sd | run P adv Q L (initSt b e)] ≤
        ind (Bad (b ++ e)) + Pr[fun s => N < s.core.early.length | run P adv Q L (initSt b e)] := by
    intro b hb e he
    have hbl : b.length = L := sampleList_length_of_mem P.dist L b hb
    have hel : e.length = N := sampleList_length_of_mem P.dist N e he
    by_cases hbe : Bad (b ++ e)
    · rw [ind_of hbe]
      exact probEvent_le_one.trans le_self_add
    · rw [ind_of_not hbe, zero_add]
      apply probEvent_mono
      intro s hs hbad
      obtain ⟨srem', hI⟩ := run_inv P b e adv Q L (initSt b e) (inv_init b e L (by omega)) s hs
      by_contra hle
      have hK : s.core.early.length ≤ e.length := by omega
      exact hbe (hmono (sd_subset_append_of_inv hI hK) hbad)
  rw [h1, h2]
  calc expectedValue (sampleList P.dist L) (fun b =>
          expectedValue (sampleList P.dist N) (fun e =>
            Pr[fun s => Bad s.core.sd | run P adv Q L (initSt b e)]))
      ≤ expectedValue (sampleList P.dist L) (fun b =>
          expectedValue (sampleList P.dist N) (fun e =>
            ind (Bad (b ++ e)) + Pr[fun s => N < s.core.early.length | run P adv Q L (initSt b e)])) := by
        apply expectedValue_mono_of_support; intro b hb
        exact expectedValue_mono_of_support fun e he => hper b hb e he
    _ = expectedValue (sampleList P.dist L) (fun b =>
          expectedValue (sampleList P.dist N) (fun e => ind (Bad (b ++ e)))) +
        expectedValue (sampleList P.dist L) (fun b =>
          expectedValue (sampleList P.dist N) (fun e =>
            Pr[fun s => N < s.core.early.length | run P adv Q L (initSt b e)])) := by
        have hadd : ∀ b, expectedValue (sampleList P.dist N) (fun e =>
            ind (Bad (b ++ e)) + Pr[fun s => N < s.core.early.length | run P adv Q L (initSt b e)]) =
          expectedValue (sampleList P.dist N) (fun e => ind (Bad (b ++ e))) +
          expectedValue (sampleList P.dist N) (fun e =>
            Pr[fun s => N < s.core.early.length | run P adv Q L (initSt b e)]) :=
          fun b => expectedValue_add _ _ _
        simp_rw [hadd]
        exact expectedValue_add _ _ _
    _ = Pr[Bad | sampleList P.dist (L + N)] +
        expectedValue (sampleList P.dist L) (fun b =>
          expectedValue (sampleList P.dist N) (fun e =>
            Pr[fun s => N < s.core.early.length | run P adv Q L (initSt b e)])) := by
        congr 1
        rw [probEvent_eq_ev_ind]
        have hcat : expectedValue (sampleList P.dist L >>= fun b =>
            sampleList P.dist N >>= fun e => pure (b ++ e)) (fun t => ind (Bad t)) =
          expectedValue (sampleList P.dist L) (fun b =>
            expectedValue (sampleList P.dist N) (fun e => ind (Bad (b ++ e)))) := by
          simp only [expectedValue_bind, expectedValue_pure]
        rw [← hcat]
        exact ev_congr_S (sampleList_append P.dist L N) _

end ShrincsGolfCandidate.Cubic3S.Security.Proj.BadExt

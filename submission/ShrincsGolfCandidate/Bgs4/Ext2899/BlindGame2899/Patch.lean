import ShrincsGolfCandidate.Bgs4.Security.FiniteTable
import ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899
import ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.Frame

/-!
# `S = 2,899 B` blind game, §4a–§4b: sampling primitives, search-prefix overlay, patching laws
(`BlindGame2899/Patch.lean`)

EXT-13 port of Wave D's `BlindGame.lean` §4a–§4b. The primitives EXT-8 already ships in
`Security/WaveD/WotsPatch2899.lean` are **consumed, not re-declared**: `sampleVec`, `patchAt`, `patchAt_law`,
`reencode_single_law`, `ValidWots`, `sampleValidWots`, `reencodeWots`, `decodeValidWots`, `wotsAcceptEquiv`
(`Fin 489 × BitVec 120` fibres) and `patchWots_law` (Wave D's text for these is identical, except for the
489-multiplicity `H_wots` decoder). This module adds Wave D's remaining §4a–§4b content: `sampleFn` and its
absorption laws, the `tableDraw` absorption laws, `firstSome` / `inSearchPrefix` / `overlaySearch_law`, the
`vecPrefix` split/merge laws and `patchWotsPrefix_law`.

Wave D's `H_msg` patching law (`patchFts_law`) is not used anywhere downstream in Wave D (`H_msg` is never planted
by `fullOverlay`); its 2,899 B port lives in `PatchFts.lean`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-! ### 4. Eager Full-Overlay, Search Absorption, and Patching Laws -/

/-! #### 4a. Generic Sampling Primitives (`sampleVec`, `sampleFn`, Bijection Absorption) -/

/-- Sample a total function `α → β` independently from `m` on keys in `L`, returning `dflt`
    outside `L`. Works for any `m : ProbComp β` without `Fintype` or `SampleableType`. -/
def sampleFn {α β : Type} [DecidableEq α] (L : List α) (dflt : β) (m : ProbComp β) :
    ProbComp (α → β) :=
  match L with
  | [] => pure (fun _ => dflt)
  | a :: rest => do
      let v ← m
      let f ← sampleFn rest dflt m
      return Function.update f a v

theorem probFailure_sampleFn {α β : Type} [DecidableEq α] (L : List α) (dflt : β)
    (m : ProbComp β) :
    Pr[⊥ | sampleFn L dflt m] = 0 := by
  induction L with
  | nil => simp [sampleFn]
  | cons a rest ih => simp [sampleFn]

theorem sampleFn_erase {α β : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup) (dflt : β)
    (m : ProbComp β) (a : α) (ha : a ∈ L) :
    𝒮[sampleFn L dflt m] =
      𝒮[m >>= fun v => sampleFn (L.erase a) dflt m >>= fun f => pure (Function.update f a v)] := by
  induction L with
  | nil => cases ha
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hxNot, hndRest⟩
    by_cases hax : a = x
    · subst hax
      simp [sampleFn, List.erase_cons_head]
    · have haRest : a ∈ rest := by
        rcases List.mem_cons.mp ha with rfl | hr
        · exact absurd rfl hax
        · exact hr
      have herase : (x :: rest).erase a = x :: rest.erase a := List.erase_cons_tail (by simp [Ne.symm hax])
      rw [herase]
      simp only [sampleFn, bind_assoc, pure_bind]
      trans 𝒮[m >>= fun vx => m >>= fun va => sampleFn (rest.erase a) dflt m >>= fun f =>
          pure (Function.update (Function.update f a va) x vx)]
      · apply evalSPMF_bind_congr' _; intro vx
        simpa only [bind_assoc, pure_bind] using
          evalSPMF_bind_left (ih hndRest haRest) (fun f => pure (Function.update f x vx))
      · rw [evalSPMF_bind_bind_swap]
        apply evalSPMF_bind_congr' _; intro va
        apply evalSPMF_bind_congr' _; intro vx
        apply evalSPMF_bind_congr' _; intro f
        rw [Function.update_comm hax]

theorem sampleFn_update_absorb {α β γ : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (dflt : β) (m : ProbComp β) (hm : Pr[⊥ | m] = 0) (a : α) (ha : a ∈ L)
    (k : (α → β) → ProbComp γ) :
    𝒮[m >>= fun v => sampleFn L dflt m >>= fun f => k (Function.update f a v)] =
      𝒮[sampleFn L dflt m >>= k] := by
  rw [evalSPMF_bind_left (sampleFn_erase L hnd dflt m a ha) k]
  simp only [bind_assoc, pure_bind]
  trans 𝒮[m >>= fun v => m >>= fun v0 => sampleFn (L.erase a) dflt m >>= fun f =>
      k (Function.update (Function.update f a v0) a v)]
  · apply evalSPMF_bind_congr' _; intro v
    simpa only [bind_assoc, pure_bind] using
      evalSPMF_bind_left (sampleFn_erase L hnd dflt m a ha) (fun f => k (Function.update f a v))
  · apply evalSPMF_bind_congr' _; intro v
    have hupd : ∀ (v0 : β) (f : α → β), Function.update (Function.update f a v0) a v = Function.update f a v :=
      fun v0 f => Function.update_idem (f := f) (a := a) v0 v
    simp_rw [hupd]
    exact evalSPMF_bind_const_of_probFailure_zero m hm _

/-- Uniformity of `combinePrfAns` on `BitVec 128 × BitVec 128`. -/
theorem uniform_combinePrfAns :
    𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
        ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun hi => pure (combinePrfAns lo hi)] =
      𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  apply evalSPMF_ext; intro y
  rw [probOutput_bind_eq_tsum, probOutput_uniformSample, card_bitVec_any 256]
  have hlo : ∀ lo : BitVec 128,
      Pr[= y | ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun hi => pure (combinePrfAns lo hi)] =
      if lo = y.extractLsb' 0 128 then ((2 ^ 128 : Nat) : ENNReal)⁻¹ else 0 := by
    intro lo
    rw [probOutput_bind_eq_tsum]
    by_cases h : lo = y.extractLsb' 0 128
    · subst h
      rw [if_pos rfl, tsum_eq_single (y.extractLsb' 128 128)]
      · have hre : combinePrfAns (y.extractLsb' 0 128) (y.extractLsb' 128 128) = y := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi'
          simp only [combinePrfAns, BitVec.getLsbD_append]
          by_cases h128 : i < 128
          · simp [h128]
          · simp [h128, show i - 128 < 128 by omega, show 128 + (i - 128) = i by omega]
        simp [hre, probOutput_uniformSample, card_bitVec_any 128]
      · intro hi hne
        have hne' : y ≠ combinePrfAns (y.extractLsb' 0 128) hi := fun heq => by
          have := congrArg (fun a => a.extractLsb' 128 128) heq
          simp at this
          exact hne this.symm
        simp [hne']
    · rw [if_neg h]
      refine ENNReal.tsum_eq_zero.mpr fun hi => ?_
      have hne' : y ≠ combinePrfAns lo hi := fun heq => by
        have := congrArg (fun a => a.extractLsb' 0 128) heq
        simp at this
        exact h this.symm
      simp [hne']
  simp_rw [hlo]
  rw [tsum_eq_single (y.extractLsb' 0 128) (fun lo hne => by simp [hne])]
  simp only [↓reduceIte, probOutput_uniformSample, card_bitVec_any 128]
  rw [← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]
  congr 1; norm_cast

/-- Replacing the low 128 bits of a uniform 256-bit word with an independent uniform 128-bit word
    keeps the 256-bit word uniform. -/
theorem uniform_combinePrfAns_lo :
    𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
        pure (combinePrfAns lo (y.extractLsb' 128 128))] =
      𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  have h1 : 𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
      pure (combinePrfAns lo (y.extractLsb' 128 128))] =
      𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
        ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun _lo0 =>
        ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun hi =>
        pure (combinePrfAns lo hi)] := by
    apply evalSPMF_bind_congr' _; intro lo
    simpa only [bind_assoc, pure_bind, extractHi_combinePrfAns] using
      evalSPMF_bind_left uniform_combinePrfAns.symm (fun y => pure (combinePrfAns lo (y.extractLsb' 128 128)))
  rw [h1]
  have h2 : 𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
      ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun _lo0 =>
      ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun hi =>
      pure (combinePrfAns lo hi)] =
      𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
        ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun hi =>
        pure (combinePrfAns lo hi)] := by
    apply evalSPMF_bind_congr' _; intro lo
    exact evalSPMF_bind_const_of_probFailure_zero ($ᵗ BitVec 128) (by simp) _
  rw [h2]
  exact uniform_combinePrfAns

/-- Single-coordinate absorption into `tableDraw D`. -/
theorem tableDraw_update_absorb {α : Type} (D : Finset Query) (q : Query) (hq : q ∈ D)
    (k : (D → BitVec 256) → ProbComp α) :
    𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v => tableDraw D >>= fun g =>
      k (Function.update g ⟨q, hq⟩ v)] =
      𝒮[tableDraw D >>= k] := by
  classical
  unfold tableDraw
  let _ : SampleableType (D → BitVec 256) := Security.FiniteTable.tableSampler D
  have h := evalSPMF_uniformSample_bind_update (R := BitVec 256) (⟨q, hq⟩ : D)
  have he := congrArg (fun m => m >>= fun t => 𝒮[k t]) h
  simpa only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using he

/-- Low-128-bit single-coordinate absorption into `tableDraw D`. -/
theorem tableDraw_update_lo_absorb {α : Type} (D : Finset Query) (q : Query) (hq : q ∈ D)
    (k : (D → BitVec 256) → ProbComp α) :
    𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo => tableDraw D >>= fun g =>
      k (Function.update g ⟨q, hq⟩ (combinePrfAns lo ((g ⟨q, hq⟩).extractLsb' 128 128)))] =
      𝒮[tableDraw D >>= k] := by
  have h1 : 𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo => tableDraw D >>= fun g =>
      k (Function.update g ⟨q, hq⟩ (combinePrfAns lo ((g ⟨q, hq⟩).extractLsb' 128 128)))] =
      𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
        tableDraw D >>= fun g =>
        k (Function.update g ⟨q, hq⟩ (combinePrfAns lo (y.extractLsb' 128 128)))] := by
    apply evalSPMF_bind_congr' _; intro lo
    symm
    have hab := tableDraw_update_absorb D q hq (fun g =>
      k (Function.update g ⟨q, hq⟩ (combinePrfAns lo ((g ⟨q, hq⟩).extractLsb' 128 128))))
    have heq : ∀ (y : BitVec 256) (g : D → BitVec 256),
        Function.update (Function.update g ⟨q, hq⟩ y) ⟨q, hq⟩
          (combinePrfAns lo (((Function.update g ⟨q, hq⟩ y) ⟨q, hq⟩).extractLsb' 128 128)) =
        Function.update g ⟨q, hq⟩ (combinePrfAns lo (y.extractLsb' 128 128)) := by
      intro y g
      simp only [Function.update_self, Function.update_idem]
    simpa only [heq] using hab
  rw [h1]
  have h2 : 𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
      tableDraw D >>= fun g =>
      k (Function.update g ⟨q, hq⟩ (combinePrfAns lo (y.extractLsb' 128 128)))] =
      𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v =>
        tableDraw D >>= fun g => k (Function.update g ⟨q, hq⟩ v)] := by
    simpa only [bind_assoc, pure_bind] using
      evalSPMF_bind_left uniform_combinePrfAns_lo (fun v => tableDraw D >>= fun g => k (Function.update g ⟨q, hq⟩ v))
  rw [h2]
  exact tableDraw_update_absorb D q hq k

/-! #### 4b. Search-Prefix Overlay and Target Patching (Symbolic in `M`) -/

/-- Pure functional version of `searchLoop` over a vector `raw : Fin M → BitVec 256`. -/
def firstSome {β : Type} (dec : BitVec 256 → Option β) :
    (M : Nat) → (Fin M → BitVec 256) → Option (Nat × β)
  | 0, _ => none
  | M + 1, raw =>
      match dec (raw 0) with
      | some b => some (0, b)
      | none => (fun p => (p.1 + 1, p.2)) <$> firstSome dec M (fun i => raw i.succ)

/-- Whether counter `c` lies in the prefix visited by `firstSome dec M raw`
    (i.e. `c < M` and all indices `< c` decoded to `none`). -/
def inSearchPrefix {β : Type} (dec : BitVec 256 → Option β) (M : Nat)
    (raw : Fin M → BitVec 256) (c : Nat) : Prop :=
  ∃ hc : c < M, ∀ c' (hc' : c' < c), dec (raw ⟨c', lt_trans hc' hc⟩) = none

theorem firstSome_some_spec {β : Type} (dec : BitVec 256 → Option β) :
    ∀ (M : Nat) (raw : Fin M → BitVec 256) (c0 : Nat) (b : β),
      firstSome dec M raw = some (c0, b) →
      ∃ hc0 : c0 < M,
        dec (raw ⟨c0, hc0⟩) = some b ∧
        (∀ c' (hc' : c' < c0), dec (raw ⟨c', lt_trans hc' hc0⟩) = none) ∧
        (∀ c, inSearchPrefix dec M raw c ↔ c ≤ c0) := by
  intro M
  induction M with
  | zero => intro raw c0 b h; simp [firstSome] at h
  | succ M ih =>
    intro raw c0 b h
    unfold firstSome at h
    cases h0 : dec (raw 0) with
    | some b0 =>
      rw [h0] at h
      injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      refine ⟨Nat.zero_lt_succ M, h0, fun c' hc' => absurd hc' (Nat.not_lt_zero _), fun c => ?_⟩
      constructor
      · rintro ⟨hc, hprev⟩
        by_contra hpos
        have hlt : 0 < c := by omega
        have := hprev 0 hlt
        rw [show (⟨0, lt_trans hlt hc⟩ : Fin (M + 1)) = 0 from rfl, h0] at this
        cases this
      · intro hle
        have hc0 : c = 0 := by omega
        subst hc0
        exact ⟨Nat.zero_lt_succ M, fun c' hc' => absurd hc' (Nat.not_lt_zero _)⟩
    | none =>
      rw [h0] at h
      cases ht : firstSome dec M (fun i => raw i.succ) with
      | none => rw [ht] at h; simp at h
      | some p =>
        rw [ht] at h; rcases p with ⟨c1, b1⟩
        change some (c1 + 1, b1) = some (c0, b) at h
        injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        obtain ⟨hc1, hdec1, hprev1, hpref1⟩ := ih (fun i => raw i.succ) c1 b1 ht
        refine ⟨Nat.succ_lt_succ hc1, hdec1, ?_, fun c => ?_⟩
        · intro c' hc'
          cases c' with
          | zero => exact h0
          | succ k => exact hprev1 k (Nat.lt_of_succ_lt_succ hc')
        · constructor
          · rintro ⟨hc, hprev⟩
            cases c with
            | zero => exact Nat.zero_le _
            | succ k =>
              have hk : inSearchPrefix dec M (fun i => raw i.succ) k :=
                ⟨Nat.lt_of_succ_lt_succ hc, fun c' hc' => hprev (c' + 1) (Nat.succ_lt_succ hc')⟩
              exact Nat.succ_le_succ ((hpref1 k).mp hk)
          · intro hle
            cases c with
            | zero => exact ⟨Nat.zero_lt_succ M, fun c' hc' => absurd hc' (Nat.not_lt_zero _)⟩
            | succ k =>
              obtain ⟨hk, hprevk⟩ := (hpref1 k).mpr (Nat.le_of_succ_le_succ hle)
              refine ⟨Nat.succ_lt_succ hk, fun c' hc' => ?_⟩
              cases c' with
              | zero => exact h0
              | succ j => exact hprevk j (Nat.lt_of_succ_lt_succ hc')

theorem firstSome_none_spec {β : Type} (dec : BitVec 256 → Option β) :
    ∀ (M : Nat) (raw : Fin M → BitVec 256),
      firstSome dec M raw = none →
      (∀ c (hc : c < M), dec (raw ⟨c, hc⟩) = none) ∧
      (∀ c, inSearchPrefix dec M raw c ↔ c < M) := by
  intro M
  induction M with
  | zero =>
    intro raw _
    exact ⟨fun c hc => absurd hc (Nat.not_lt_zero _),
      fun c => ⟨fun ⟨hc, _⟩ => hc, fun hc => absurd hc (Nat.not_lt_zero _)⟩⟩
  | succ M ih =>
    intro raw h
    unfold firstSome at h
    cases h0 : dec (raw 0) with
    | some b => rw [h0] at h; cases h
    | none =>
      rw [h0] at h
      cases ht : firstSome dec M (fun i => raw i.succ) with
      | some p => rw [ht] at h; simp at h
      | none =>
        obtain ⟨hdec, hpref⟩ := ih (fun i => raw i.succ) ht
        refine ⟨fun c hc => ?_, fun c => ?_⟩
        · cases c with
          | zero => exact h0
          | succ k => exact hdec k (Nat.lt_of_succ_lt_succ hc)
        · constructor
          · rintro ⟨hc, _⟩; exact hc
          · intro hc
            refine ⟨hc, fun c' hc' => ?_⟩
            cases c' with
            | zero => exact h0
            | succ j => exact hdec j (by omega)

/-- Evaluating `searchLoop` when `h` matches `raw` on `inSearchPrefix` yields `firstSome`. -/
theorem eval_searchLoop_eq_firstSome {β : Type} (h : Hash) (qAt : Nat → Query)
    (dec : BitVec 256 → Option β) :
    ∀ (M start : Nat) (raw : Fin M → BitVec 256),
      (∀ (c : Fin M), inSearchPrefix dec M raw c.val → h (qAt (start + c.val)) = raw c) →
      evalWithAnswerFn h (searchLoop qAt dec M start) =
        (fun p => (start + p.1, p.2)) <$> firstSome dec M raw := by
  intro M
  induction M with
  | zero =>
    intro start raw _
    simp [searchLoop, firstSome]
  | succ M ih =>
    intro start raw hag
    unfold searchLoop firstSome
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have h0in : inSearchPrefix dec (M + 1) raw 0 :=
      ⟨Nat.zero_lt_succ M, fun c' hc' => absurd hc' (Nat.not_lt_zero _)⟩
    have hq0 : h (qAt start) = raw 0 := by
      have := hag 0 h0in
      simpa using this
    rw [hq0]
    cases hd0 : dec (raw 0) with
    | some b =>
      simp [evalWithAnswerFn_pure]
    | none =>
      have hagTail : ∀ (c : Fin M), inSearchPrefix dec M (fun i => raw i.succ) c.val →
          h (qAt ((start + 1) + c.val)) = raw c.succ := by
        intro c hc
        have hc' : inSearchPrefix dec (M + 1) raw (c.val + 1) := by
          refine ⟨Nat.succ_lt_succ hc.1, fun j hj => ?_⟩
          cases j with
          | zero => exact hd0
          | succ j' => exact hc.2 j' (Nat.lt_of_succ_lt_succ hj)
        have hEq := hag c.succ hc'
        simp only [Fin.val_succ] at hEq
        rwa [show start + (c.val + 1) = (start + 1) + c.val by omega] at hEq
      rw [ih (start + 1) (fun i => raw i.succ) hagTail]
      cases firstSome dec M (fun i => raw i.succ) with
      | none => rfl
      | some p =>
        change some ((start + 1) + p.1, p.2) = some (start + (p.1 + 1), p.2)
        congr 1; exact Prod.ext (by omega) rfl

/-- Overlay `raw : Fin M → BitVec 256` onto table `g : D → BitVec 256` at `qAt (start + i)` for
    all `i` up to (and including) the first index decoding to `some`. -/
def overlaySearchAux {β : Type} (dec : BitVec 256 → Option β) (qAt : Nat → Query)
    (D : Finset Query) :
    (M start : Nat) → (Fin M → BitVec 256) → (D → BitVec 256) → (D → BitVec 256)
  | 0, _, _, g => g
  | M + 1, start, raw, g =>
      let y := raw 0
      let g' := if h : qAt start ∈ D then Function.update g ⟨qAt start, h⟩ y else g
      match dec y with
      | some _ => g'
      | none => overlaySearchAux dec qAt D M (start + 1) (fun i => raw i.succ) g'

theorem overlaySearchAux_update_comm {β : Type} (dec : BitVec 256 → Option β)
    (qAt : Nat → Query) (D : Finset Query) (q0 : D) (y : BitVec 256) :
    ∀ (M start : Nat) (raw : Fin M → BitVec 256) (g : D → BitVec 256),
      (∀ i : Fin M, qAt (start + i.val) ≠ q0.val) →
      overlaySearchAux dec qAt D M start raw (Function.update g q0 y) =
        Function.update (overlaySearchAux dec qAt D M start raw g) q0 y := by
  intro M
  induction M with
  | zero => intro _ _ _ _; rfl
  | succ M ih =>
    intro start raw g hne
    unfold overlaySearchAux; dsimp only
    have hne0 : qAt start ≠ q0.val := by simpa using hne 0
    have hstep :
        (if h : qAt start ∈ D then Function.update (Function.update g q0 y) ⟨qAt start, h⟩ (raw 0)
          else Function.update g q0 y) =
        Function.update (if h : qAt start ∈ D then Function.update g ⟨qAt start, h⟩ (raw 0) else g) q0 y := by
      by_cases hmem : qAt start ∈ D
      · rw [dif_pos hmem, dif_pos hmem]
        have hqne : q0 ≠ (⟨qAt start, hmem⟩ : D) := fun he => hne0 (congrArg Subtype.val he).symm
        exact Function.update_comm hqne y (raw 0) g
      · rw [dif_neg hmem, dif_neg hmem]
    rw [hstep]
    cases dec (raw 0) with
    | some _ => rfl
    | none =>
      exact ih (start + 1) (fun i => raw i.succ) _ (fun i => by
        have := hne i.succ; simp only [Fin.val_succ] at this
        rwa [show start + (i.val + 1) = (start + 1) + i.val by omega] at this)

theorem overlaySearchAux_apply_of_not_range {β : Type} (dec : BitVec 256 → Option β)
    (qAt : Nat → Query) (D : Finset Query) :
    ∀ (M start : Nat) (raw : Fin M → BitVec 256) (g : D → BitVec 256) (q : D),
      (∀ i : Fin M, q.val ≠ qAt (start + i.val)) →
      overlaySearchAux dec qAt D M start raw g q = g q := by
  intro M
  induction M with
  | zero => intro _ _ _ _ _; rfl
  | succ M ih =>
    intro start raw g q hne
    unfold overlaySearchAux; dsimp only
    have hne0 : q.val ≠ qAt start := by simpa using hne 0
    have hg' : (if h : qAt start ∈ D then Function.update g ⟨qAt start, h⟩ (raw 0) else g) q = g q := by
      by_cases hmem : qAt start ∈ D
      · rw [dif_pos hmem]
        have hqne : q ≠ ⟨qAt start, hmem⟩ := fun he => hne0 (congrArg Subtype.val he)
        exact Function.update_of_ne hqne (raw 0) g
      · rw [dif_neg hmem]
    cases dec (raw 0) with
    | some _ => exact hg'
    | none =>
      dsimp only
      rw [ih (start + 1) (fun i => raw i.succ) _ q (fun i => by
        have := hne i.succ; simp only [Fin.val_succ] at this
        rwa [show start + (i.val + 1) = (start + 1) + i.val by omega] at this), hg']

theorem overlaySearchAux_apply_eq {β : Type} (dec : BitVec 256 → Option β)
    (qAt : Nat → Query) (D : Finset Query) :
    ∀ (M start : Nat) (raw : Fin M → BitVec 256) (g : D → BitVec 256)
      (_hinj : ∀ i j : Fin M, qAt (start + i.val) = qAt (start + j.val) → i = j)
      (q : D),
      overlaySearchAux dec qAt D M start raw g q =
        letI := Classical.propDecidable
        if h : ∃ c : Fin M, inSearchPrefix dec M raw c.val ∧ q.val = qAt (start + c.val) then
          raw (Classical.choose h)
        else g q := by
  classical
  intro M
  induction M with
  | zero =>
    intro start raw g _ q
    simp [overlaySearchAux]
  | succ M ih =>
    intro start raw g hinj q
    unfold overlaySearchAux; dsimp only
    by_cases hq0 : q.val = qAt start
    · have hmem : qAt start ∈ D := hq0 ▸ q.property
      have hqEq : q = ⟨qAt start, hmem⟩ := Subtype.ext hq0
      have hex : ∃ c : Fin (M + 1), inSearchPrefix dec (M + 1) raw c.val ∧ q.val = qAt (start + c.val) :=
        ⟨0, ⟨Nat.zero_lt_succ M, fun _ h => absurd h (Nat.not_lt_zero _)⟩, by simpa using hq0⟩
      have hch0 : Classical.choose hex = 0 := by
        have hspec := (Classical.choose_spec hex).2
        have heq : qAt (start + (Classical.choose hex).val) = qAt (start + 0) := by
          simpa using hspec.symm.trans hq0
        exact hinj _ 0 heq
      rw [dif_pos hex, hch0]
      have hstep : (if h : qAt start ∈ D then Function.update g ⟨qAt start, h⟩ (raw 0) else g) q = raw 0 := by
        rw [dif_pos hmem, hqEq, Function.update_self]
      cases dec (raw 0) with
      | some _ => exact hstep
      | none =>
        dsimp only
        rw [overlaySearchAux_apply_of_not_range dec qAt D M (start + 1) (fun i => raw i.succ) _ q (fun i heq => by
          have : qAt (start + 0) = qAt (start + (i.val + 1)) := by
            rw [Nat.add_zero, ← hq0, heq]; congr 1; omega
          have := hinj 0 i.succ this
          exact Fin.succ_ne_zero i this.symm), hstep]
    · have hg' : (if h : qAt start ∈ D then Function.update g ⟨qAt start, h⟩ (raw 0) else g) q = g q := by
        by_cases hmem : qAt start ∈ D
        · rw [dif_pos hmem]
          have hqne : q ≠ ⟨qAt start, hmem⟩ := fun he => hq0 (congrArg Subtype.val he)
          exact Function.update_of_ne hqne (raw 0) g
        · rw [dif_neg hmem]
      cases hd0 : dec (raw 0) with
      | some b =>
        dsimp only
        have hnot : ¬ ∃ c : Fin (M + 1), inSearchPrefix dec (M + 1) raw c.val ∧ q.val = qAt (start + c.val) := by
          rintro ⟨c, hcPref, hcEq⟩
          cases c using Fin.cases with
          | zero => exact hq0 (by simpa using hcEq)
          | succ j =>
            have h0 := hcPref.2 0 (Nat.zero_lt_succ j.val)
            rw [show (⟨0, lt_trans (Nat.zero_lt_succ j.val) hcPref.1⟩ : Fin (M + 1)) = 0 from rfl, hd0] at h0
            cases h0
        rw [dif_neg hnot, hg']
      | none =>
        dsimp only
        have hinjTail : ∀ i j : Fin M, qAt ((start + 1) + i.val) = qAt ((start + 1) + j.val) → i = j := by
          intro i j heq
          have heq' : qAt (start + (i.val + 1)) = qAt (start + (j.val + 1)) := by
            simpa only [show start + (i.val + 1) = (start + 1) + i.val by omega,
                        show start + (j.val + 1) = (start + 1) + j.val by omega] using heq
          exact Fin.succ_injective _ (hinj i.succ j.succ heq')
        rw [ih (start + 1) (fun i => raw i.succ) _ hinjTail q, hg']
        have hiff :
            (∃ c : Fin M, inSearchPrefix dec M (fun i => raw i.succ) c.val ∧ q.val = qAt ((start + 1) + c.val)) ↔
            (∃ c : Fin (M + 1), inSearchPrefix dec (M + 1) raw c.val ∧ q.val = qAt (start + c.val)) := by
          constructor
          · rintro ⟨c, hcPref, hcEq⟩
            refine ⟨c.succ, ⟨Nat.succ_lt_succ hcPref.1, fun k hk => ?_⟩, by
              simp only [Fin.val_succ]
              rwa [show start + (c.val + 1) = (start + 1) + c.val by omega]⟩
            cases k with
            | zero => exact hd0
            | succ k' => exact hcPref.2 k' (Nat.lt_of_succ_lt_succ hk)
          · rintro ⟨c, hcPref, hcEq⟩
            cases c using Fin.cases with
            | zero => exact absurd (by simpa using hcEq) hq0
            | succ j =>
              simp only [Fin.val_succ] at hcEq
              refine ⟨j, ⟨Nat.lt_of_succ_lt_succ hcPref.1, fun k hk => hcPref.2 (k + 1) (Nat.succ_lt_succ hk)⟩, ?_⟩
              rwa [show (start + 1) + j.val = start + (j.val + 1) by omega]
        by_cases hEx : ∃ c : Fin M, inSearchPrefix dec M (fun i => raw i.succ) c.val ∧ q.val = qAt ((start + 1) + c.val)
        · have hEx' := hiff.mp hEx
          rw [dif_pos hEx, dif_pos hEx']
          have hSpec1 := (Classical.choose_spec hEx).2
          have hSpec2 := (Classical.choose_spec hEx').2
          have hEqC : (Classical.choose hEx).succ = Classical.choose hEx' := by
            apply hinj
            simp only [Fin.val_succ]
            rw [show start + ((Classical.choose hEx).val + 1) = (start + 1) + (Classical.choose hEx).val by omega]
            exact hSpec1.symm.trans hSpec2
          rw [← hEqC]
        · rw [dif_neg hEx, dif_neg (mt hiff.mpr hEx)]

/-- **Search-overlay absorption law**: overlaying a prefix-stopped search sequence `raw ← sampleVec M`
    onto `g ← tableDraw D` along any injective family `qAt` preserves `tableDraw D`. -/
theorem overlaySearch_law {α β : Type} (dec : BitVec 256 → Option β) (qAt : Nat → Query)
    (D : Finset Query) :
    ∀ (M start : Nat)
      (_hinj : ∀ i j : Fin M, qAt (start + i.val) = qAt (start + j.val) → i = j)
      (k : (D → BitVec 256) → ProbComp α),
      𝒮[sampleVec M >>= fun raw => tableDraw D >>= fun g =>
        k (overlaySearchAux dec qAt D M start raw g)] =
      𝒮[tableDraw D >>= k] := by
  intro M
  induction M with
  | zero =>
    intro start _ k
    simp [sampleVec, overlaySearchAux]
  | succ M ih =>
    intro start hinj k
    simp only [sampleVec, bind_assoc, pure_bind]
    have hinner : ∀ (y : BitVec 256),
        𝒮[sampleVec M >>= fun tail => tableDraw D >>= fun g =>
          k (overlaySearchAux dec qAt D (M + 1) start (Fin.cons y tail) g)] =
        𝒮[tableDraw D >>= fun g =>
          k (if h : qAt start ∈ D then Function.update g ⟨qAt start, h⟩ y else g)] := by
      intro y
      have hcons : ∀ (tail : Fin M → BitVec 256) (g : D → BitVec 256),
          overlaySearchAux dec qAt D (M + 1) start (Fin.cons y tail) g =
          match dec y with
          | some _ => if h : qAt start ∈ D then Function.update g ⟨qAt start, h⟩ y else g
          | none => overlaySearchAux dec qAt D M (start + 1) tail
              (if h : qAt start ∈ D then Function.update g ⟨qAt start, h⟩ y else g) := by
        intro tail g; simp [overlaySearchAux]
      simp_rw [hcons]
      cases dec y with
      | some _ =>
        dsimp only
        exact evalSPMF_bind_const_of_probFailure_zero (sampleVec M) (probFailure_sampleVec M) _
      | none =>
        dsimp only
        have hinjTail : ∀ i j : Fin M, qAt ((start + 1) + i.val) = qAt ((start + 1) + j.val) → i = j := by
          intro i j heq
          have heq' : qAt (start + (i.val + 1)) = qAt (start + (j.val + 1)) := by
            simpa only [show start + (i.val + 1) = (start + 1) + i.val by omega,
                        show start + (j.val + 1) = (start + 1) + j.val by omega] using heq
          exact Fin.succ_injective _ (hinj i.succ j.succ heq')
        by_cases hmem : qAt start ∈ D
        · simp only [hmem, ↓reduceDIte]
          have hcomm : ∀ (tail : Fin M → BitVec 256) (g : D → BitVec 256),
              overlaySearchAux dec qAt D M (start + 1) tail (Function.update g ⟨qAt start, hmem⟩ y) =
              Function.update (overlaySearchAux dec qAt D M (start + 1) tail g) ⟨qAt start, hmem⟩ y := by
            intro tail g
            apply overlaySearchAux_update_comm
            intro i heq
            have : qAt (start + (i.val + 1)) = qAt (start + 0) := by
              simpa [show start + (i.val + 1) = (start + 1) + i.val by omega] using heq
            exact Fin.succ_ne_zero i (hinj i.succ 0 this)
          simp_rw [hcomm]
          exact ih (start + 1) hinjTail (fun g => k (Function.update g ⟨qAt start, hmem⟩ y))
        · simp only [hmem, ↓reduceDIte]
          exact ih (start + 1) hinjTail k
    have hstep := evalSPMF_bind_congr' ($ᵗ BitVec 256 : ProbComp (BitVec 256)) hinner
    rw [hstep]
    by_cases hmem : qAt start ∈ D
    · simp only [hmem, ↓reduceDIte]
      exact tableDraw_update_absorb D (qAt start) hmem k
    · simp only [hmem, ↓reduceDIte]
      exact evalSPMF_bind_const_of_probFailure_zero ($ᵗ BitVec 256) (by simp) _

theorem firstSome_patchAt {β : Type} (dec : BitVec 256 → Option β)
    (reencode : BitVec 256 → β → BitVec 256)
    (hre : ∀ y b b0, dec y = some b0 → dec (reencode y b) = some b) :
    ∀ (M : Nat) (raw : Fin M → BitVec 256) (b : β),
      firstSome dec M (patchAt dec reencode M raw b) =
        (fun p => (p.1, b)) <$> firstSome dec M raw := by
  intro M
  induction M with
  | zero => intro _ _; rfl
  | succ M ih =>
    intro raw b
    unfold patchAt firstSome
    cases h0 : dec (raw 0) with
    | some b0 =>
      simp only [Fin.cons_zero, hre (raw 0) b b0 h0]
      rfl
    | none =>
      simp only [Fin.cons_zero, Fin.cons_succ, h0]
      rw [ih (fun i => raw i.succ) b]
      cases firstSome dec M (fun i => raw i.succ) <;> rfl

theorem inSearchPrefix_patchAt_iff {β : Type} (dec : BitVec 256 → Option β)
    (reencode : BitVec 256 → β → BitVec 256)
    (hre : ∀ y b b0, dec y = some b0 → dec (reencode y b) = some b)
    (M : Nat) (raw : Fin M → BitVec 256) (b : β) (c : Nat) :
    inSearchPrefix dec M (patchAt dec reencode M raw b) c ↔ inSearchPrefix dec M raw c := by
  have hfs := firstSome_patchAt dec reencode hre M raw b
  cases hf : firstSome dec M raw with
  | none =>
    rw [hf] at hfs
    rw [(firstSome_none_spec dec M _ hfs).2, (firstSome_none_spec dec M raw hf).2]
  | some p =>
    rcases p with ⟨c0, b0⟩
    rw [hf] at hfs
    obtain ⟨_, _, _, h1⟩ := firstSome_some_spec dec M _ c0 b hfs
    obtain ⟨_, _, _, h2⟩ := firstSome_some_spec dec M raw c0 b0 hf
    rw [h1, h2]

/-! #### 4b (cont.). Concrete `H_msg` and `H_wots` Patching Laws -/

/-- Split/merge helpers on `Fin M → BitVec 256` for prefix `k ≤ M` (uniform `htSearchCap` vs `M_WOTS`). -/
def vecPrefix {M : Nat} (k : Nat) (hk : k ≤ M) (raw : Fin M → BitVec 256) : Fin k → BitVec 256 :=
  fun i => raw ⟨i.val, lt_of_lt_of_le i.isLt hk⟩

def vecPatch {M : Nat} (k : Nat) (_hk : k ≤ M) (raw : Fin M → BitVec 256)
    (p : Fin k → BitVec 256) : Fin M → BitVec 256 :=
  fun i => if hi : i.val < k then p ⟨i.val, hi⟩ else raw i

def vecMerge {M : Nat} (k : Nat) (hk : k ≤ M) (a : Fin k → BitVec 256)
    (b : Fin (M - k) → BitVec 256) : Fin M → BitVec 256 :=
  fun i => if hi : i.val < k then a ⟨i.val, hi⟩ else b ⟨i.val - k, by omega⟩

@[simp] theorem vecPrefix_vecPatch {M : Nat} (k : Nat) (hk : k ≤ M)
    (raw : Fin M → BitVec 256) (p : Fin k → BitVec 256) :
    vecPrefix k hk (vecPatch k hk raw p) = p := by
  funext i; simp [vecPrefix, vecPatch, i.isLt]

@[simp] theorem vecPrefix_vecMerge {M : Nat} (k : Nat) (hk : k ≤ M)
    (a : Fin k → BitVec 256) (b : Fin (M - k) → BitVec 256) :
    vecPrefix k hk (vecMerge k hk a b) = a := by
  funext i; simp [vecPrefix, vecMerge, i.isLt]

@[simp] theorem vecPatch_vecMerge {M : Nat} (k : Nat) (hk : k ≤ M)
    (a p : Fin k → BitVec 256) (b : Fin (M - k) → BitVec 256) :
    vecPatch k hk (vecMerge k hk a b) p = vecMerge k hk p b := by
  funext i; dsimp only [vecPatch, vecMerge]; split_ifs <;> rfl

theorem sampleVec_cast {n m : Nat} (h : n = m) :
    𝒮[sampleVec n] =
    𝒮[sampleVec m >>= fun b => pure (fun r => b (Fin.cast h r))] := by
  subst h; simp

theorem sampleVec_split_merge : ∀ (k M : Nat) (hk : k ≤ M),
    𝒮[sampleVec k >>= fun a => sampleVec (M - k) >>= fun b => pure (vecMerge k hk a b)] =
      𝒮[sampleVec M] := by
  intro k
  induction k with
  | zero =>
    intro M _
    simp only [sampleVec, Nat.sub_zero, pure_bind]
    have hme : ∀ b : Fin M → BitVec 256, vecMerge 0 (Nat.zero_le M) Fin.elim0 b = b := by
      intro b; funext i; simp [vecMerge]
    simp_rw [hme, bind_pure]
  | succ k ih =>
    intro M hk
    cases M with
    | zero => omega
    | succ M' =>
      have hk' : k ≤ M' := by omega
      have hsub : (M' + 1) - (k + 1) = M' - k := by omega
      have hCons : ∀ (y : BitVec 256) (a : Fin k → BitVec 256) (b : Fin (M' - k) → BitVec 256),
          vecMerge (k + 1) hk (Fin.cons y a) (fun r => b (Fin.cast hsub r)) =
            Fin.cons y (vecMerge k hk' a b) := by
        intro y a b; funext i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · simp [vecMerge, Fin.cons_zero]
        · simp only [vecMerge, Fin.val_succ, Fin.cons_succ]
          by_cases hj : j.val < k
          · have hj1 : j.val + 1 < k + 1 := by omega
            rw [dif_pos hj1, dif_pos hj]; rfl
          · have hj1 : ¬ (j.val + 1 < k + 1) := by omega
            rw [dif_neg hj1, dif_neg hj]
            exact congrArg b (Fin.ext (by simp))
      have hcast :
          𝒮[sampleVec ((M' + 1) - (k + 1))] =
          𝒮[sampleVec (M' - k) >>= fun b => pure (fun r => b (Fin.cast hsub r))] :=
        sampleVec_cast hsub
      simp only [sampleVec, bind_assoc, pure_bind]
      apply evalSPMF_bind_congr' _; intro y
      calc
        𝒮[sampleVec k >>= fun a => sampleVec ((M' + 1) - (k + 1)) >>= fun b =>
            pure (vecMerge (k + 1) hk (Fin.cons y a) b)]
          = 𝒮[sampleVec k >>= fun a => sampleVec (M' - k) >>= fun b =>
              pure (Fin.cons y (vecMerge k hk' a b))] := by
            apply evalSPMF_bind_congr' _; intro a
            rw [evalSPMF_bind_left hcast]
            simp only [bind_assoc, pure_bind]
            apply evalSPMF_bind_congr' _; intro b
            rw [hCons y a b]
        _ = 𝒮[(sampleVec k >>= fun a => sampleVec (M' - k) >>= fun b =>
              pure (vecMerge k hk' a b)) >>= fun t => pure (Fin.cons y t)] := by
            simp only [bind_assoc, pure_bind]
        _ = 𝒮[sampleVec M' >>= fun tail => pure (Fin.cons y tail)] :=
            evalSPMF_bind_left (ih M' hk') _

theorem sampleVec_prefix_map {α : Type} {M : Nat} (k : Nat) (hk : k ≤ M)
    (f : (Fin k → BitVec 256) → ProbComp α) :
    𝒮[sampleVec M >>= fun raw => f (vecPrefix k hk raw)] = 𝒮[sampleVec k >>= f] := by
  rw [← evalSPMF_bind_left (sampleVec_split_merge k M hk)]
  simp only [bind_assoc, pure_bind, vecPrefix_vecMerge]
  apply evalSPMF_bind_congr' _; intro a
  exact evalSPMF_bind_const_of_probFailure_zero _ (probFailure_sampleVec _) _

/-- Patch the `htSearchCap mWots w.l.val`-prefix inside `Fin mWots → BitVec 256`. -/
def patchWotsPrefix (w : WotsLeaf) (mWots : Nat) (raw : Fin mWots → BitVec 256)
    (tgt : ValidWots w.l.val) : Fin mWots → BitVec 256 :=
  vecPatch (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) raw
    (patchAt (decodeValidWots w.l.val) (reencodeWots w.l.val) (htSearchCap mWots w.l.val)
      (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) raw) tgt)

theorem patchWotsPrefix_law (w : WotsLeaf) (mWots : Nat) :
    𝒮[sampleVec mWots >>= fun raw => sampleValidWots w.l.val >>= fun v =>
      pure (patchWotsPrefix w mWots raw v)] =
    𝒮[sampleVec mWots] := by
  let k := htSearchCap mWots w.l.val
  have hk : k ≤ mWots := htSearchCap_le mWots w.l.val
  rw [← evalSPMF_bind_left (sampleVec_split_merge k mWots hk)]
  simp only [bind_assoc, pure_bind]
  have hswap : ∀ (a : Fin k → BitVec 256),
      𝒮[sampleVec (mWots - k) >>= fun b => sampleValidWots w.l.val >>= fun v =>
        pure (patchWotsPrefix w mWots (vecMerge k hk a b) v)] =
      𝒮[sampleValidWots w.l.val >>= fun v => sampleVec (mWots - k) >>= fun b =>
        pure (vecMerge k hk (patchAt (decodeValidWots w.l.val) (reencodeWots w.l.val) k a v) b)] := by
    intro a
    rw [evalSPMF_bind_bind_swap]
    apply evalSPMF_bind_congr' _; intro v
    apply evalSPMF_bind_congr' _; intro b
    simp only [patchWotsPrefix, k, vecPrefix_vecMerge, vecPatch_vecMerge]
  have hStep :
      𝒮[sampleVec k >>= fun a => sampleVec (mWots - k) >>= fun b =>
          sampleValidWots w.l.val >>= fun v =>
            pure (patchWotsPrefix w mWots (vecMerge k hk a b) v)] =
      𝒮[sampleVec k >>= fun a => sampleValidWots w.l.val >>= fun v =>
          sampleVec (mWots - k) >>= fun b =>
            pure (vecMerge k hk (patchAt (decodeValidWots w.l.val) (reencodeWots w.l.val) k a v) b)] := by
    apply evalSPMF_bind_congr' _; intro a; exact hswap a
  rw [hStep]
  have hOuter :
      𝒮[sampleVec k >>= fun a => sampleValidWots w.l.val >>= fun v =>
        sampleVec (mWots - k) >>= fun b =>
          pure (vecMerge k hk (patchAt (decodeValidWots w.l.val) (reencodeWots w.l.val) k a v) b)] =
      𝒮[(sampleVec k >>= fun a => sampleValidWots w.l.val >>= fun v =>
          pure (patchAt (decodeValidWots w.l.val) (reencodeWots w.l.val) k a v)) >>= fun p =>
        sampleVec (mWots - k) >>= fun b => pure (vecMerge k hk p b)] := by
    simp only [bind_assoc, pure_bind]
  rw [hOuter, evalSPMF_bind_left (patchWots_law w.l.val k), sampleVec_split_merge k mWots hk]

/-! #### 4b (residue-major). `resSearch` pure model, prefix overlay, and absorption law -/

/-- Wire counter `(t / K) + (t % K) * R` corresponding to residue-major index `t = r * K + j`. -/
def ctrOfResIdx (R K t : Nat) : Nat := t / K + (t % K) * R

/-- Residue-major index `(c % R) * K + (c / R)` corresponding to wire counter `c = r + j * R`. -/
def resIdxOfCtr (R K c : Nat) : Nat := (c % R) * K + c / R

theorem ctrOfResIdx_lt {R K t : Nat} (hK : 0 < K) (ht : t < K * R) : ctrOfResIdx R K t < K * R := by
  unfold ctrOfResIdx
  have hr : t / K < R := (Nat.div_lt_iff_lt_mul hK).mpr (by simpa [Nat.mul_comm] using ht)
  have hj : t % K < K := Nat.mod_lt t hK
  have h1 : (t % K) * R + R ≤ K * R := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right R hj
  omega

theorem resIdxOfCtr_ctrOfResIdx {R K t : Nat} (hR : 0 < R) (hK : 0 < K) (ht : t < K * R) :
    resIdxOfCtr R K (ctrOfResIdx R K t) = t := by
  unfold resIdxOfCtr ctrOfResIdx
  have hr : t / K < R := (Nat.div_lt_iff_lt_mul hK).mpr (by simpa [Nat.mul_comm] using ht)
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr,
    Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hr, Nat.zero_add, Nat.mul_comm, Nat.div_add_mod]

theorem ctrOfResIdx_resIdxOfCtr {R K c : Nat} (hR : 0 < R) (hK : 0 < K) (hc : c < K * R) :
    ctrOfResIdx R K (resIdxOfCtr R K c) = c := by
  unfold ctrOfResIdx resIdxOfCtr
  have hj : c / R < K := (Nat.div_lt_iff_lt_mul hR).mpr hc
  rw [Nat.mul_comm (c % R) K, Nat.mul_add_div hK, Nat.div_eq_of_lt hj, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.mul_comm, Nat.mod_add_div]

theorem ctrOfResIdx_inj {R K t1 t2 : Nat} (hR : 0 < R) (hK : 0 < K)
    (ht1 : t1 < K * R) (ht2 : t2 < K * R) (h : ctrOfResIdx R K t1 = ctrOfResIdx R K t2) : t1 = t2 := by
  have := congrArg (resIdxOfCtr R K) h
  rwa [resIdxOfCtr_ctrOfResIdx hR hK ht1, resIdxOfCtr_ctrOfResIdx hR hK ht2] at this

/-- Residue-major vector length capped inside `Fin mWots` (`= HT_RES_SPACE` when `mWots = M_WOTS`). -/
def htResCap (mWots : Nat) : Nat := min mWots HT_RES_SPACE

theorem htResCap_le (mWots : Nat) : htResCap mWots ≤ mWots := Nat.min_le_left _ _
theorem htResCap_le_space (mWots : Nat) : htResCap mWots ≤ HT_RES_SPACE := Nat.min_le_right _ _
theorem htResCap_M_WOTS : htResCap M_WOTS = HT_RES_SPACE := by decide

/-- Pure functional version of `resSearch` over residue-major suffix `raw : Fin rem → BitVec 256`
    starting at residue-major index `t0`. -/
def resSearchFirstAux (decAny : BitVec 256 → Option (WotsDigits × Nat)) (tc R K : Nat) :
    (fuel rem t0 : Nat) → (Fin rem → BitVec 256) → Option (Nat × WotsDigits)
  | 0, _, _, _ => none
  | _, 0, _, _ => none
  | fuel + 1, rem + 1, t0, raw =>
      match decAny (raw 0) with
      | some (v, c) =>
          if c = tc then some (ctrOfResIdx R K t0, v)
          else
            let skip := K - 1 - t0 % K
            if _ : skip < rem then
              resSearchFirstAux decAny tc R K fuel (rem - skip) (t0 + 1 + skip)
                (fun i => raw ⟨i.val + 1 + skip, by omega⟩)
            else none
      | none =>
          resSearchFirstAux decAny tc R K fuel rem (t0 + 1) (fun i => raw i.succ)

/-- Whether wire counter `c` is visited by `resSearchFirstAux` on suffix `raw`. -/
def inResPrefixAux (decAny : BitVec 256 → Option (WotsDigits × Nat)) (tc R K : Nat) :
    (fuel rem t0 : Nat) → (Fin rem → BitVec 256) → Nat → Prop
  | 0, _, _, _, _ => False
  | _, 0, _, _, _ => False
  | fuel + 1, rem + 1, t0, raw, c =>
      c = ctrOfResIdx R K t0 ∨
      match decAny (raw 0) with
      | some (_, c0) =>
          if c0 = tc then False
          else
            let skip := K - 1 - t0 % K
            if _ : skip < rem then
              inResPrefixAux decAny tc R K fuel (rem - skip) (t0 + 1 + skip)
                (fun i => raw ⟨i.val + 1 + skip, by omega⟩) c
            else False
      | none =>
          inResPrefixAux decAny tc R K fuel rem (t0 + 1) (fun i => raw i.succ) c

/-- Overlay the visited counters of `resSearchFirstAux` onto `g : D → BitVec 256`. -/
def overlayResSearchAux (decAny : BitVec 256 → Option (WotsDigits × Nat)) (tc R K : Nat)
    (qAt : Nat → Query) (D : Finset Query) :
    (fuel rem t0 : Nat) → (Fin rem → BitVec 256) → (D → BitVec 256) → (D → BitVec 256)
  | 0, _, _, _, g => g
  | _, 0, _, _, g => g
  | fuel + 1, rem + 1, t0, raw, g =>
      let q0 := qAt (ctrOfResIdx R K t0)
      let g' := if h : q0 ∈ D then Function.update g ⟨q0, h⟩ (raw 0) else g
      match decAny (raw 0) with
      | some (_, c0) =>
          if c0 = tc then g'
          else
            let skip := K - 1 - t0 % K
            if _ : skip < rem then
              overlayResSearchAux decAny tc R K qAt D fuel (rem - skip) (t0 + 1 + skip)
                (fun i => raw ⟨i.val + 1 + skip, by omega⟩) g'
            else g'
      | none =>
          overlayResSearchAux decAny tc R K qAt D fuel rem (t0 + 1) (fun i => raw i.succ) g'

theorem inResPrefixAux_idx (decAny : BitVec 256 → Option (WotsDigits × Nat)) (tc R K : Nat) :
    ∀ fuel rem t0 (raw : Fin rem → BitVec 256) c,
      inResPrefixAux decAny tc R K fuel rem t0 raw c →
      ∃ idx : Fin rem, c = ctrOfResIdx R K (t0 + idx.val) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; cases h
  | succ fuel ih =>
    intro rem t0 raw c h
    cases rem with
    | zero => cases h
    | succ rem =>
      unfold inResPrefixAux at h
      rcases h with rfl | hrest
      · exact ⟨0, by simp⟩
      · cases hd : decAny (raw 0) with
        | none =>
          rw [hd] at hrest
          obtain ⟨idx, hidx⟩ := ih rem (t0 + 1) (fun i => raw i.succ) c hrest
          exact ⟨idx.succ, by simpa [show t0 + (idx.val + 1) = t0 + 1 + idx.val by omega] using hidx⟩
        | some vc =>
          rcases vc with ⟨v, c0⟩
          rw [hd] at hrest; dsimp only at hrest
          split_ifs at hrest with hc hsk
          obtain ⟨idx, hidx⟩ := ih (rem - (K - 1 - t0 % K)) (t0 + 1 + (K - 1 - t0 % K)) _ c hrest
          exact ⟨⟨idx.val + 1 + (K - 1 - t0 % K), by omega⟩,
            by simpa [show t0 + (idx.val + 1 + (K - 1 - t0 % K)) = t0 + 1 + (K - 1 - t0 % K) + idx.val by omega] using hidx⟩

theorem resSearchFirstAux_eq_of_inResPrefixAux_some (decAny : BitVec 256 → Option (WotsDigits × Nat))
    (tc R K : Nat) (hR : 0 < R) (hK : 0 < K) :
    ∀ fuel rem t0 (raw : Fin rem → BitVec 256) (idx : Fin rem) (v : WotsDigits),
      t0 + rem ≤ K * R →
      inResPrefixAux decAny tc R K fuel rem t0 raw (ctrOfResIdx R K (t0 + idx.val)) →
      decAny (raw idx) = some (v, tc) →
      resSearchFirstAux decAny tc R K fuel rem t0 raw = some (ctrOfResIdx R K (t0 + idx.val), v) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ fuel ih =>
    intro rem t0 raw idx v hbound hpref hdec
    cases rem with
    | zero => exact idx.elim0
    | succ rem =>
      unfold inResPrefixAux at hpref
      unfold resSearchFirstAux
      have hidx0 : ctrOfResIdx R K (t0 + idx.val) = ctrOfResIdx R K t0 → idx = 0 := by
        intro heq
        have h := ctrOfResIdx_inj hR hK (by omega) (by omega) heq
        exact Fin.ext (show idx.val = 0 by omega)
      rcases hpref with h0 | hrest
      · have hi0 := hidx0 h0; subst hi0
        rw [hdec]; simp
      · cases hd : decAny (raw 0) with
        | none =>
          rw [hd] at hrest
          have hne0 : idx ≠ 0 := fun h => by subst h; rw [hd] at hdec; cases hdec
          obtain ⟨idx', rfl⟩ := Fin.exists_succ_eq_of_ne_zero hne0
          have h1 := ih rem (t0 + 1) (fun i => raw i.succ) idx' v (by omega)
            (by simpa [show t0 + 1 + idx'.val = t0 + (idx'.val + 1) by omega] using hrest) hdec
          simpa [show t0 + 1 + idx'.val = t0 + (idx'.val + 1) by omega] using h1
        | some vc =>
          rcases vc with ⟨v0, c0⟩
          rw [hd] at hrest; dsimp only at hrest
          split_ifs at hrest with hc hsk
          dsimp only; rw [if_neg hc, dif_pos hsk]
          obtain ⟨idx2, hidx2⟩ := inResPrefixAux_idx decAny tc R K fuel (rem - (K - 1 - t0 % K))
            (t0 + 1 + (K - 1 - t0 % K)) _ _ hrest
          have heqVal : t0 + idx.val = t0 + 1 + (K - 1 - t0 % K) + idx2.val :=
            ctrOfResIdx_inj hR hK (by omega) (by omega) hidx2
          have hdec2 : decAny (raw ⟨idx2.val + 1 + (K - 1 - t0 % K), by have := idx2.isLt; omega⟩) = some (v, tc) := by
            have : (⟨idx2.val + 1 + (K - 1 - t0 % K), by have := idx2.isLt; omega⟩ : Fin (rem + 1)) = idx :=
              Fin.ext (by dsimp only; omega)
            rw [this]; exact hdec
          have h1 := ih (rem - (K - 1 - t0 % K)) (t0 + 1 + (K - 1 - t0 % K)) _ idx2 v (by omega)
            (by rw [← hidx2]; exact hrest) hdec2
          rwa [← hidx2] at h1

theorem eval_resSearch_eq_resSearchFirstAux (h : Hash) (qAt : Nat → Query)
    (decAny : BitVec 256 → Option (WotsDigits × Nat)) (tc R K : Nat) (hK : 0 < K) :
    ∀ fuel r j rem (raw : Fin rem → BitVec 256),
      j < K → rem = K * R - (r * K + j) →
      (∀ idx : Fin rem, inResPrefixAux decAny tc R K fuel rem (r * K + j) raw
          (ctrOfResIdx R K (r * K + j + idx.val)) →
        h (qAt (ctrOfResIdx R K (r * K + j + idx.val))) = raw idx) →
      evalWithAnswerFn h (resSearch qAt decAny tc R K fuel r j) =
        resSearchFirstAux decAny tc R K fuel rem (r * K + j) raw := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _; simp [resSearch, resSearchFirstAux]
  | succ fuel ih =>
    intro r j rem raw hj hrem hag
    unfold resSearch
    by_cases hr : r < R
    · rw [if_pos hr, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      have hremPos : 0 < rem := by
        rw [hrem]
        have : r * K + K ≤ R * K := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right K hr
        rw [Nat.mul_comm R K] at this; omega
      cases rem with
      | zero => omega
      | succ rem' =>
        unfold resSearchFirstAux
        have hctr0 : ctrOfResIdx R K (r * K + j) = r + j * R := by
          unfold ctrOfResIdx
          rw [Nat.mul_comm r K, Nat.mul_add_div hK, Nat.div_eq_of_lt hj, Nat.add_zero,
            Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        have h0in : inResPrefixAux decAny tc R K (fuel + 1) (rem' + 1) (r * K + j) raw
            (ctrOfResIdx R K (r * K + j + (0 : Fin (rem' + 1)).val)) := by
          unfold inResPrefixAux; left; simp
        have hq0 : h (qAt (r + j * R)) = raw 0 := by
          rw [← hctr0]
          simpa using hag 0 h0in
        rw [hq0]
        cases hd : decAny (raw 0) with
        | none =>
          dsimp only
          have hremNext : rem' = K * R - (r * K + j + 1) := by omega
          have hagNext : ∀ idx : Fin rem',
              inResPrefixAux decAny tc R K fuel rem' (r * K + j + 1) (fun i => raw i.succ)
                (ctrOfResIdx R K (r * K + j + 1 + idx.val)) →
              h (qAt (ctrOfResIdx R K (r * K + j + 1 + idx.val))) = raw idx.succ := by
            intro idx hidx
            have h1 := hag idx.succ (by
              unfold inResPrefixAux; right; rw [hd]
              simp only [Fin.val_succ]
              rw [show r * K + j + (idx.val + 1) = r * K + j + 1 + idx.val by omega]
              exact hidx)
            simp only [Fin.val_succ] at h1
            rw [show r * K + j + (idx.val + 1) = r * K + j + 1 + idx.val by omega] at h1
            exact h1
          by_cases hj' : j + 1 < K
          · rw [if_pos hj']
            have h1 := ih r (j + 1) rem' (fun i => raw i.succ) hj' (by omega) (fun idx hidx => by
              rw [← Nat.add_assoc (r * K) j 1]
              exact hagNext idx (by rwa [Nat.add_assoc (r * K) j 1]))
            rwa [← Nat.add_assoc (r * K) j 1] at h1
          · rw [if_neg hj']
            have htEq : (r + 1) * K + 0 = r * K + j + 1 := by
              have : j + 1 = K := by omega
              rw [Nat.add_zero, Nat.add_mul, Nat.one_mul]; omega
            have := ih (r + 1) 0 rem' (fun i => raw i.succ) hK (by rw [htEq]; exact hremNext)
              (by rw [htEq]; exact hagNext)
            rwa [htEq] at this
        | some vc =>
          rcases vc with ⟨v, c0⟩
          dsimp only
          by_cases hc : c0 = tc
          · rw [if_pos hc, if_pos hc, hctr0]; rfl
          · rw [if_neg hc, if_neg hc]
            have hmod : (r * K + j) % K = j := by
              rw [Nat.mul_comm r K, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
            have hsk : K - 1 - (r * K + j) % K = K - 1 - j := by rw [hmod]
            have htEq : (r + 1) * K + 0 = r * K + j + 1 + (K - 1 - j) := by
              rw [Nat.add_zero, Nat.add_mul, Nat.one_mul]; omega
            by_cases hr' : r + 1 < R
            · have hskLt : K - 1 - (r * K + j) % K < rem' := by
                rw [hsk]
                have h1 : (r + 1) * K + K ≤ R * K := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right K hr'
                rw [Nat.mul_comm R K] at h1
                omega
              rw [dif_pos hskLt]
              have hremNext : rem' - (K - 1 - (r * K + j) % K) = K * R - ((r + 1) * K + 0) := by
                rw [hsk, htEq]; omega
              have h1 := ih (r + 1) 0 (rem' - (K - 1 - (r * K + j) % K))
                (fun i => raw ⟨i.val + 1 + (K - 1 - (r * K + j) % K), by omega⟩) hK hremNext (by
                  intro idx hidx
                  rw [htEq, ← hsk] at hidx ⊢
                  have h2 := hag ⟨idx.val + 1 + (K - 1 - (r * K + j) % K), by omega⟩ (by
                    unfold inResPrefixAux; right; rw [hd]; dsimp only; rw [if_neg hc, dif_pos hskLt]
                    rw [show r * K + j + (idx.val + 1 + (K - 1 - (r * K + j) % K)) =
                      r * K + j + 1 + (K - 1 - (r * K + j) % K) + idx.val by omega]
                    exact hidx)
                  rw [show r * K + j + (idx.val + 1 + (K - 1 - (r * K + j) % K)) =
                    r * K + j + 1 + (K - 1 - (r * K + j) % K) + idx.val by omega] at h2
                  exact h2)
              rwa [htEq, ← hsk] at h1
            · have hskGe : ¬ (K - 1 - (r * K + j) % K < rem') := by
                rw [hsk]
                have hrEq : r + 1 = R := by omega
                have hKR : K * R = r * K + K := by rw [← hrEq, Nat.mul_comm, Nat.add_mul, Nat.one_mul]
                omega
              rw [dif_neg hskGe]
              cases fuel with
              | zero => rfl
              | succ fuel' => unfold resSearch; rw [if_neg hr']; rfl
    · rw [if_neg hr, evalWithAnswerFn_pure]
      have hrem0 : rem = 0 := by
        rw [hrem]
        have : R * K ≤ r * K := Nat.mul_le_mul_right K (by omega)
        rw [Nat.mul_comm R K] at this; omega
      subst hrem0; rfl

theorem overlayResSearchAux_update_comm (decAny : BitVec 256 → Option (WotsDigits × Nat)) (tc R K : Nat)
    (qAt : Nat → Query) (D : Finset Query) :
    ∀ fuel rem t0 (raw : Fin rem → BitVec 256) (g : D → BitVec 256) (q0 : D) (v : BitVec 256),
      (∀ i : Fin rem, q0.val ≠ qAt (ctrOfResIdx R K (t0 + i.val))) →
      overlayResSearchAux decAny tc R K qAt D fuel rem t0 raw (Function.update g q0 v) =
        Function.update (overlayResSearchAux decAny tc R K qAt D fuel rem t0 raw g) q0 v := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _; rfl
  | succ fuel ih =>
    intro rem t0 raw g q0 v hne
    cases rem with
    | zero => rfl
    | succ rem =>
      unfold overlayResSearchAux; dsimp only
      have hne0 : q0.val ≠ qAt (ctrOfResIdx R K t0) := by simpa using hne 0
      have hstep :
          (if h : qAt (ctrOfResIdx R K t0) ∈ D then
            Function.update (Function.update g q0 v) ⟨qAt (ctrOfResIdx R K t0), h⟩ (raw 0)
          else Function.update g q0 v) =
          Function.update (if h : qAt (ctrOfResIdx R K t0) ∈ D then
            Function.update g ⟨qAt (ctrOfResIdx R K t0), h⟩ (raw 0) else g) q0 v := by
        by_cases hmem : qAt (ctrOfResIdx R K t0) ∈ D
        · rw [dif_pos hmem, dif_pos hmem]
          exact Function.update_comm (fun he => hne0 (congrArg Subtype.val he)) _ _ _
        · rw [dif_neg hmem, dif_neg hmem]
      rw [hstep]
      cases decAny (raw 0) with
      | none =>
        exact ih rem (t0 + 1) (fun i => raw i.succ) _ q0 v (fun i => by
          simpa [show t0 + (i.val + 1) = t0 + 1 + i.val by omega] using hne i.succ)
      | some vc =>
        rcases vc with ⟨_, c0⟩
        dsimp only
        by_cases hc : c0 = tc
        · rw [if_pos hc, if_pos hc]
        · rw [if_neg hc, if_neg hc]
          by_cases hsk : K - 1 - t0 % K < rem
          · rw [dif_pos hsk, dif_pos hsk]
            exact ih (rem - (K - 1 - t0 % K)) (t0 + 1 + (K - 1 - t0 % K)) _ _ q0 v (fun i => by
              simpa [show t0 + (i.val + 1 + (K - 1 - t0 % K)) = t0 + 1 + (K - 1 - t0 % K) + i.val by omega] using
                hne ⟨i.val + 1 + (K - 1 - t0 % K), by omega⟩)
          · rw [dif_neg hsk, dif_neg hsk]

theorem overlayResSearchAux_apply_of_not_range (decAny : BitVec 256 → Option (WotsDigits × Nat)) (tc R K : Nat)
    (qAt : Nat → Query) (D : Finset Query) :
    ∀ fuel rem t0 (raw : Fin rem → BitVec 256) (g : D → BitVec 256) (q : D),
      (∀ i : Fin rem, q.val ≠ qAt (ctrOfResIdx R K (t0 + i.val))) →
      overlayResSearchAux decAny tc R K qAt D fuel rem t0 raw g q = g q := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _; rfl
  | succ fuel ih =>
    intro rem t0 raw g q hne
    cases rem with
    | zero => rfl
    | succ rem =>
      unfold overlayResSearchAux; dsimp only
      have hne0 : q.val ≠ qAt (ctrOfResIdx R K t0) := by simpa using hne 0
      have hg' : (if h : qAt (ctrOfResIdx R K t0) ∈ D then
          Function.update g ⟨qAt (ctrOfResIdx R K t0), h⟩ (raw 0) else g) q = g q := by
        by_cases hmem : qAt (ctrOfResIdx R K t0) ∈ D
        · rw [dif_pos hmem]; exact Function.update_of_ne (fun he => hne0 (congrArg Subtype.val he)) _ _
        · rw [dif_neg hmem]
      cases decAny (raw 0) with
      | none =>
        dsimp only
        rw [ih rem (t0 + 1) (fun i => raw i.succ) _ q (fun i => by
          simpa [show t0 + (i.val + 1) = t0 + 1 + i.val by omega] using hne i.succ), hg']
      | some vc =>
        rcases vc with ⟨_, c0⟩
        dsimp only
        by_cases hc : c0 = tc
        · rw [if_pos hc]; exact hg'
        · rw [if_neg hc]
          by_cases hsk : K - 1 - t0 % K < rem
          · rw [dif_pos hsk, ih (rem - (K - 1 - t0 % K)) (t0 + 1 + (K - 1 - t0 % K)) _ _ q (fun i => by
              simpa [show t0 + (i.val + 1 + (K - 1 - t0 % K)) = t0 + 1 + (K - 1 - t0 % K) + i.val by omega] using
                hne ⟨i.val + 1 + (K - 1 - t0 % K), by omega⟩), hg']
          · rw [dif_neg hsk]; exact hg'

theorem overlayResSearchAux_apply_eq (decAny : BitVec 256 → Option (WotsDigits × Nat)) (tc R K : Nat)
    (qAt : Nat → Query) (D : Finset Query) :
    ∀ fuel rem t0 (raw : Fin rem → BitVec 256) (g : D → BitVec 256)
      (_hinj : ∀ i j : Fin rem, qAt (ctrOfResIdx R K (t0 + i.val)) = qAt (ctrOfResIdx R K (t0 + j.val)) → i = j)
      (q : D),
      overlayResSearchAux decAny tc R K qAt D fuel rem t0 raw g q =
        letI := Classical.propDecidable
        if h : ∃ i : Fin rem, inResPrefixAux decAny tc R K fuel rem t0 raw (ctrOfResIdx R K (t0 + i.val)) ∧
            q.val = qAt (ctrOfResIdx R K (t0 + i.val)) then
          raw (Classical.choose h)
        else g q := by
  classical
  intro fuel
  induction fuel with
  | zero => intro rem t0 raw g _ q; simp [overlayResSearchAux, inResPrefixAux]
  | succ fuel ih =>
    intro rem t0 raw g hinj q
    cases rem with
    | zero => simp [overlayResSearchAux]
    | succ rem =>
      unfold overlayResSearchAux; dsimp only
      by_cases hq0 : q.val = qAt (ctrOfResIdx R K t0)
      · have hmem : qAt (ctrOfResIdx R K t0) ∈ D := hq0 ▸ q.property
        have hqEq : q = ⟨qAt (ctrOfResIdx R K t0), hmem⟩ := Subtype.ext hq0
        have hex : ∃ i : Fin (rem + 1),
            inResPrefixAux decAny tc R K (fuel + 1) (rem + 1) t0 raw (ctrOfResIdx R K (t0 + i.val)) ∧
            q.val = qAt (ctrOfResIdx R K (t0 + i.val)) :=
          ⟨0, by unfold inResPrefixAux; left; simp, by simpa using hq0⟩
        have hch0 : Classical.choose hex = 0 :=
          hinj _ 0 (by simpa using (Classical.choose_spec hex).2.symm.trans hq0)
        rw [dif_pos hex, hch0]
        have hstep : (if h : qAt (ctrOfResIdx R K t0) ∈ D then
            Function.update g ⟨qAt (ctrOfResIdx R K t0), h⟩ (raw 0) else g) q = raw 0 := by
          rw [dif_pos hmem, hqEq, Function.update_self]
        cases decAny (raw 0) with
        | none =>
          dsimp only
          rw [overlayResSearchAux_apply_of_not_range decAny tc R K qAt D fuel rem (t0 + 1) _ _ q (fun i heq => by
            have := hinj 0 i.succ (by simpa [show t0 + (i.val + 1) = t0 + 1 + i.val by omega] using hq0.symm.trans heq)
            exact Fin.succ_ne_zero i this.symm), hstep]
        | some vc =>
          rcases vc with ⟨_, c0⟩
          dsimp only
          by_cases hc : c0 = tc
          · rw [if_pos hc]; exact hstep
          · rw [if_neg hc]
            by_cases hsk : K - 1 - t0 % K < rem
            · rw [dif_pos hsk, overlayResSearchAux_apply_of_not_range decAny tc R K qAt D fuel (rem - (K - 1 - t0 % K))
                (t0 + 1 + (K - 1 - t0 % K)) _ _ q (fun i heq => by
                  have := hinj 0 ⟨i.val + 1 + (K - 1 - t0 % K), by omega⟩
                    (by simpa [show t0 + (i.val + 1 + (K - 1 - t0 % K)) =
                      t0 + 1 + (K - 1 - t0 % K) + i.val by omega] using hq0.symm.trans heq)
                  have hval := congrArg Fin.val this
                  simp only [Fin.val_zero, Fin.val_mk] at hval; omega), hstep]
            · rw [dif_neg hsk]; exact hstep
      · have hg' : (if h : qAt (ctrOfResIdx R K t0) ∈ D then
            Function.update g ⟨qAt (ctrOfResIdx R K t0), h⟩ (raw 0) else g) q = g q := by
          by_cases hmem : qAt (ctrOfResIdx R K t0) ∈ D
          · rw [dif_pos hmem]; exact Function.update_of_ne (fun he => hq0 (congrArg Subtype.val he)) _ _
          · rw [dif_neg hmem]
        cases hd : decAny (raw 0) with
        | none =>
          dsimp only
          have hinjTail : ∀ i j : Fin rem,
              qAt (ctrOfResIdx R K (t0 + 1 + i.val)) = qAt (ctrOfResIdx R K (t0 + 1 + j.val)) → i = j := by
            intro i j heq
            exact Fin.succ_injective _ (hinj i.succ j.succ (by
              simpa [show t0 + (i.val + 1) = t0 + 1 + i.val by omega,
                     show t0 + (j.val + 1) = t0 + 1 + j.val by omega] using heq))
          rw [ih rem (t0 + 1) (fun i => raw i.succ) _ hinjTail q, hg']
          have hiff :
              (∃ i : Fin rem, inResPrefixAux decAny tc R K fuel rem (t0 + 1) (fun j => raw j.succ)
                  (ctrOfResIdx R K (t0 + 1 + i.val)) ∧ q.val = qAt (ctrOfResIdx R K (t0 + 1 + i.val))) ↔
              (∃ i : Fin (rem + 1), inResPrefixAux decAny tc R K (fuel + 1) (rem + 1) t0 raw
                  (ctrOfResIdx R K (t0 + i.val)) ∧ q.val = qAt (ctrOfResIdx R K (t0 + i.val))) := by
            constructor
            · rintro ⟨i, hi, hqi⟩
              refine ⟨i.succ, ?_, by simpa [show t0 + (i.val + 1) = t0 + 1 + i.val by omega] using hqi⟩
              unfold inResPrefixAux; right; rw [hd]
              simpa [show t0 + (i.val + 1) = t0 + 1 + i.val by omega] using hi
            · rintro ⟨i, hi, hqi⟩
              unfold inResPrefixAux at hi; rw [hd] at hi
              rcases hi with h0 | hrest
              · rw [h0] at hqi; exact absurd hqi hq0
              · have hne0 : i ≠ 0 := fun h => by subst h; exact hq0 (by simpa using hqi)
                obtain ⟨i', rfl⟩ := Fin.exists_succ_eq_of_ne_zero hne0
                exact ⟨i', by simpa [show t0 + 1 + i'.val = t0 + (i'.val + 1) by omega] using hrest,
                  by simpa [show t0 + 1 + i'.val = t0 + (i'.val + 1) by omega] using hqi⟩
          by_cases hEx : ∃ i : Fin rem, inResPrefixAux decAny tc R K fuel rem (t0 + 1) (fun j => raw j.succ)
              (ctrOfResIdx R K (t0 + 1 + i.val)) ∧ q.val = qAt (ctrOfResIdx R K (t0 + 1 + i.val))
          · have hEx' := hiff.mp hEx
            rw [dif_pos hEx, dif_pos hEx']
            have hEq : (Classical.choose hEx).succ = Classical.choose hEx' := hinj _ _ (by
              simpa [show t0 + ((Classical.choose hEx).val + 1) = t0 + 1 + (Classical.choose hEx).val by omega] using
                (Classical.choose_spec hEx).2.symm.trans (Classical.choose_spec hEx').2)
            rw [← hEq]
          · rw [dif_neg hEx, dif_neg (mt hiff.mpr hEx)]
        | some vc =>
          rcases vc with ⟨_, c0⟩
          dsimp only
          by_cases hc : c0 = tc
          · rw [if_pos hc]
            have hnot : ¬ ∃ i : Fin (rem + 1),
                inResPrefixAux decAny tc R K (fuel + 1) (rem + 1) t0 raw (ctrOfResIdx R K (t0 + i.val)) ∧
                q.val = qAt (ctrOfResIdx R K (t0 + i.val)) := by
              rintro ⟨i, hi, hqi⟩
              unfold inResPrefixAux at hi; rw [hd] at hi; simp [hc] at hi
              rw [hi] at hqi; exact hq0 hqi
            rw [dif_neg hnot, hg']
          · rw [if_neg hc]
            set skip := K - 1 - t0 % K
            by_cases hsk : skip < rem
            · have hsk' : K - 1 - t0 % K < rem := hsk
              simp_rw [dif_pos hsk']
              have hinjTail : ∀ i j : Fin (rem - skip),
                  qAt (ctrOfResIdx R K (t0 + 1 + skip + i.val)) =
                  qAt (ctrOfResIdx R K (t0 + 1 + skip + j.val)) → i = j := by
                intro i j heq
                have h := hinj ⟨i.val + 1 + skip, by omega⟩ ⟨j.val + 1 + skip, by omega⟩ (by
                  simpa [show t0 + (i.val + 1 + skip) = t0 + 1 + skip + i.val by omega,
                         show t0 + (j.val + 1 + skip) = t0 + 1 + skip + j.val by omega] using heq)
                exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
              rw [ih (rem - skip) (t0 + 1 + skip) _ _ hinjTail q, hg']
              have hiff :
                  (∃ i : Fin (rem - skip), inResPrefixAux decAny tc R K fuel (rem - skip) (t0 + 1 + skip)
                      (fun j => raw ⟨j.val + 1 + skip, by omega⟩)
                      (ctrOfResIdx R K (t0 + 1 + skip + i.val)) ∧
                      q.val = qAt (ctrOfResIdx R K (t0 + 1 + skip + i.val))) ↔
                  (∃ i : Fin (rem + 1), inResPrefixAux decAny tc R K (fuel + 1) (rem + 1) t0 raw
                      (ctrOfResIdx R K (t0 + i.val)) ∧ q.val = qAt (ctrOfResIdx R K (t0 + i.val))) := by
                constructor
                · rintro ⟨i, hi, hqi⟩
                  refine ⟨⟨i.val + 1 + skip, by omega⟩, ?_,
                    by simpa [show t0 + (i.val + 1 + skip) = t0 + 1 + skip + i.val by omega] using hqi⟩
                  unfold inResPrefixAux; right; rw [hd]; dsimp only; rw [if_neg hc, dif_pos hsk]
                  simpa [show t0 + (i.val + 1 + skip) = t0 + 1 + skip + i.val by omega] using hi
                · rintro ⟨i, hi, hqi⟩
                  unfold inResPrefixAux at hi; rw [hd] at hi; dsimp only at hi; rw [if_neg hc, dif_pos hsk] at hi
                  rcases hi with h0 | hrest
                  · rw [h0] at hqi; exact absurd hqi hq0
                  · obtain ⟨j, hj⟩ := inResPrefixAux_idx decAny tc R K fuel (rem - skip) (t0 + 1 + skip) _ _ hrest
                    exact ⟨j, by rw [← hj]; exact hrest, by rw [← hj]; exact hqi⟩
              by_cases hEx : ∃ i : Fin (rem - skip), inResPrefixAux decAny tc R K fuel (rem - skip) (t0 + 1 + skip)
                  (fun j => raw ⟨j.val + 1 + skip, by omega⟩) (ctrOfResIdx R K (t0 + 1 + skip + i.val)) ∧
                  q.val = qAt (ctrOfResIdx R K (t0 + 1 + skip + i.val))
              · have hEx' := hiff.mp hEx
                rw [dif_pos hEx, dif_pos hEx']
                have hEq : (⟨(Classical.choose hEx).val + 1 + skip, by omega⟩ : Fin (rem + 1)) =
                    Classical.choose hEx' := hinj _ _ (by
                  simpa [show t0 + ((Classical.choose hEx).val + 1 + skip) =
                    t0 + 1 + skip + (Classical.choose hEx).val by omega] using
                    (Classical.choose_spec hEx).2.symm.trans (Classical.choose_spec hEx').2)
                rw [← hEq]
              · rw [dif_neg hEx, dif_neg (mt hiff.mpr hEx)]
            · rw [dif_neg hsk]
              have hnot : ¬ ∃ i : Fin (rem + 1),
                  inResPrefixAux decAny tc R K (fuel + 1) (rem + 1) t0 raw (ctrOfResIdx R K (t0 + i.val)) ∧
                  q.val = qAt (ctrOfResIdx R K (t0 + i.val)) := by
                rintro ⟨i, hi, hqi⟩
                unfold inResPrefixAux at hi; rw [hd] at hi; dsimp only at hi; rw [if_neg hc, dif_neg hsk] at hi
                rcases hi with h0 | hF
                · rw [h0] at hqi; exact hq0 hqi
                · exact hF
              rw [dif_neg hnot, hg']

/-- **Residue-major search-overlay absorption law**: overlaying a `resSearch` trace from
    `raw ← sampleVec rem` onto `g ← tableDraw D` preserves `tableDraw D`. -/
theorem overlayResSearch_law {α : Type} (decAny : BitVec 256 → Option (WotsDigits × Nat))
    (tc R K : Nat) (qAt : Nat → Query) (D : Finset Query) :
    ∀ fuel rem t0
      (_hinj : ∀ i j : Fin rem, qAt (ctrOfResIdx R K (t0 + i.val)) = qAt (ctrOfResIdx R K (t0 + j.val)) → i = j)
      (k : (D → BitVec 256) → ProbComp α),
      𝒮[sampleVec rem >>= fun raw => tableDraw D >>= fun g =>
        k (overlayResSearchAux decAny tc R K qAt D fuel rem t0 raw g)] =
      𝒮[tableDraw D >>= k] := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem t0 _ k
    simp only [overlayResSearchAux]
    exact evalSPMF_bind_const_of_probFailure_zero (sampleVec rem) (probFailure_sampleVec rem) _
  | succ fuel ih =>
    intro rem t0 hinj k
    cases rem with
    | zero => simp [sampleVec, overlayResSearchAux]
    | succ rem =>
      simp only [sampleVec, bind_assoc, pure_bind]
      have hinner : ∀ (y : BitVec 256),
          𝒮[sampleVec rem >>= fun tail => tableDraw D >>= fun g =>
            k (overlayResSearchAux decAny tc R K qAt D (fuel + 1) (rem + 1) t0 (Fin.cons y tail) g)] =
          𝒮[tableDraw D >>= fun g =>
            k (if h : qAt (ctrOfResIdx R K t0) ∈ D then
                Function.update g ⟨qAt (ctrOfResIdx R K t0), h⟩ y else g)] := by
        intro y
        have hcons : ∀ (tail : Fin rem → BitVec 256) (g : D → BitVec 256),
            overlayResSearchAux decAny tc R K qAt D (fuel + 1) (rem + 1) t0 (Fin.cons y tail) g =
            let g' := if h : qAt (ctrOfResIdx R K t0) ∈ D then
              Function.update g ⟨qAt (ctrOfResIdx R K t0), h⟩ y else g
            match decAny y with
            | some (_, c0) =>
                if c0 = tc then g'
                else
                  let skip := K - 1 - t0 % K
                  if _ : skip < rem then
                    overlayResSearchAux decAny tc R K qAt D fuel (rem - skip) (t0 + 1 + skip)
                      (fun i => tail ⟨i.val + skip, by omega⟩) g'
                  else g'
            | none =>
                overlayResSearchAux decAny tc R K qAt D fuel rem (t0 + 1) tail g' := by
          intro tail g
          conv_lhs => unfold overlayResSearchAux
          simp only [Fin.cons_zero, Fin.cons_succ]
          cases hdy : decAny y with
          | none => rfl
          | some vc =>
            rcases vc with ⟨_, c0⟩
            dsimp only
            by_cases hc : c0 = tc
            · rw [if_pos hc, if_pos hc]
            · rw [if_neg hc, if_neg hc]
              by_cases hsk : K - 1 - t0 % K < rem
              · rw [dif_pos hsk, dif_pos hsk]
                congr 1; funext i
                have hfeq : (⟨i.val + 1 + (K - 1 - t0 % K), by omega⟩ : Fin (rem + 1)) =
                    (⟨i.val + (K - 1 - t0 % K), by omega⟩ : Fin rem).succ := Fin.ext (by simp; omega)
                rw [hfeq, Fin.cons_succ]
              · rw [dif_neg hsk, dif_neg hsk]
        simp_rw [hcons]
        cases decAny y with
        | none =>
          dsimp only
          have hinjTail : ∀ i j : Fin rem,
              qAt (ctrOfResIdx R K (t0 + 1 + i.val)) = qAt (ctrOfResIdx R K (t0 + 1 + j.val)) → i = j := by
            intro i j heq
            exact Fin.succ_injective _ (hinj i.succ j.succ (by
              simpa [show t0 + (i.val + 1) = t0 + 1 + i.val by omega,
                     show t0 + (j.val + 1) = t0 + 1 + j.val by omega] using heq))
          by_cases hmem : qAt (ctrOfResIdx R K t0) ∈ D
          · simp only [hmem, ↓reduceDIte]
            have hcomm : ∀ (tail : Fin rem → BitVec 256) (g : D → BitVec 256),
                overlayResSearchAux decAny tc R K qAt D fuel rem (t0 + 1) tail
                  (Function.update g ⟨qAt (ctrOfResIdx R K t0), hmem⟩ y) =
                Function.update (overlayResSearchAux decAny tc R K qAt D fuel rem (t0 + 1) tail g)
                  ⟨qAt (ctrOfResIdx R K t0), hmem⟩ y := fun tail g =>
              overlayResSearchAux_update_comm decAny tc R K qAt D fuel rem (t0 + 1) tail g _ y (fun i heq =>
                Fin.succ_ne_zero i (hinj i.succ 0 (by
                  simpa [show t0 + (i.val + 1) = t0 + 1 + i.val by omega] using heq.symm)))
            simp_rw [hcomm]
            exact ih rem (t0 + 1) hinjTail (fun g => k (Function.update g ⟨qAt (ctrOfResIdx R K t0), hmem⟩ y))
          · simp only [hmem, ↓reduceDIte]
            exact ih rem (t0 + 1) hinjTail k
        | some vc =>
          rcases vc with ⟨_, c0⟩
          dsimp only
          by_cases hc : c0 = tc
          · simp only [hc, ↓reduceIte]
            exact evalSPMF_bind_const_of_probFailure_zero (sampleVec rem) (probFailure_sampleVec rem) _
          · simp only [hc, ↓reduceIte]
            set skip := K - 1 - t0 % K
            by_cases hsk : skip < rem
            · have hsk' : K - 1 - t0 % K < rem := hsk
              simp_rw [dif_pos hsk']
              have hskLe : skip ≤ rem := Nat.le_of_lt hsk
              rw [← evalSPMF_bind_left (sampleVec_split_merge skip rem hskLe)]
              simp only [bind_assoc, pure_bind]
              have htailEq : ∀ (a : Fin skip → BitVec 256) (b : Fin (rem - skip) → BitVec 256)
                  (i : Fin (rem - skip)) (h : i.val + (K - 1 - t0 % K) < rem),
                  vecMerge skip hskLe a b ⟨i.val + (K - 1 - t0 % K), h⟩ = b i := by
                intro a b i h; unfold vecMerge
                rw [dif_neg (by dsimp only; omega)]; exact congrArg b (Fin.ext (by dsimp only; omega))
              simp only [htailEq]
              rw [evalSPMF_bind_const_of_probFailure_zero (sampleVec skip) (probFailure_sampleVec skip)]
              have hinjTail : ∀ i j : Fin (rem - skip),
                  qAt (ctrOfResIdx R K (t0 + 1 + skip + i.val)) =
                  qAt (ctrOfResIdx R K (t0 + 1 + skip + j.val)) → i = j := by
                intro i j heq
                have h := hinj ⟨i.val + 1 + skip, by omega⟩ ⟨j.val + 1 + skip, by omega⟩ (by
                  simpa [show t0 + (i.val + 1 + skip) = t0 + 1 + skip + i.val by omega,
                         show t0 + (j.val + 1 + skip) = t0 + 1 + skip + j.val by omega] using heq)
                exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
              by_cases hmem : qAt (ctrOfResIdx R K t0) ∈ D
              · simp only [hmem, ↓reduceDIte]
                have hcomm : ∀ (b : Fin (rem - skip) → BitVec 256) (g : D → BitVec 256),
                    overlayResSearchAux decAny tc R K qAt D fuel (rem - (K - 1 - t0 % K))
                      (t0 + 1 + (K - 1 - t0 % K)) (fun i => b i)
                      (Function.update g ⟨qAt (ctrOfResIdx R K t0), hmem⟩ y) =
                    Function.update (overlayResSearchAux decAny tc R K qAt D fuel (rem - (K - 1 - t0 % K))
                      (t0 + 1 + (K - 1 - t0 % K)) (fun i => b i) g)
                      ⟨qAt (ctrOfResIdx R K t0), hmem⟩ y := fun b g =>
                  overlayResSearchAux_update_comm decAny tc R K qAt D fuel (rem - skip) (t0 + 1 + skip) b g _ y (fun i heq => by
                    have h := hinj ⟨i.val + 1 + skip, by omega⟩ 0 (by
                      simpa [show t0 + (i.val + 1 + skip) = t0 + 1 + skip + i.val by omega] using heq.symm)
                    exact absurd (congrArg Fin.val h) (by simp))
                simp only [hcomm]
                exact ih (rem - skip) (t0 + 1 + skip) hinjTail (fun g => k (Function.update g ⟨qAt (ctrOfResIdx R K t0), hmem⟩ y))
              · simp only [hmem, ↓reduceDIte]
                exact ih (rem - skip) (t0 + 1 + skip) hinjTail k
            · have hsk' : ¬ (K - 1 - t0 % K < rem) := hsk
              simp_rw [dif_neg hsk']
              exact evalSPMF_bind_const_of_probFailure_zero (sampleVec rem) (probFailure_sampleVec rem) _
      rw [evalSPMF_bind_congr' ($ᵗ BitVec 256 : ProbComp (BitVec 256)) hinner]
      by_cases hmem : qAt (ctrOfResIdx R K t0) ∈ D
      · simp only [hmem, ↓reduceDIte]
        exact tableDraw_update_absorb D (qAt (ctrOfResIdx R K t0)) hmem k
      · simp only [hmem, ↓reduceDIte]
        exact evalSPMF_bind_const_of_probFailure_zero ($ᵗ BitVec 256) (by simp) _

theorem resSearchFirstAux_carryShift (l carry : Nat) (hc : carry < htCarryT l) (R K : Nat) :
    ∀ fuel rem t0 (raw : Fin rem → BitVec 256),
      resSearchFirstAux (decodeHWotsCarry l) carry R K fuel rem t0 (fun i => carryShift l carry (raw i)) =
        resSearchFirstAux (decodeHWotsCarry l) 0 R K fuel rem t0 raw := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ fuel ih =>
    intro rem t0 raw
    cases rem with
    | zero => rfl
    | succ rem =>
      unfold resSearchFirstAux
      cases h0 : decodeHWotsCarry l (raw 0) with
      | none =>
        have hcs : decodeHWotsCarry l (carryShift l carry (raw 0)) = none :=
          (decodeHWotsCarry_isNone_carryShift l carry (raw 0)).mpr h0
        rw [hcs]; exact ih rem (t0 + 1) (fun i => raw i.succ)
      | some vc =>
        rcases vc with ⟨v, c0⟩
        have hne : decodeHWotsCarry l (carryShift l carry (raw 0)) ≠ none :=
          fun h => by rw [(decodeHWotsCarry_isNone_carryShift l carry (raw 0)).mp h] at h0; cases h0
        obtain ⟨⟨v', c'⟩, hcs⟩ := Option.ne_none_iff_exists'.mp hne
        rw [hcs]; dsimp only
        have htEq := decodeHWotsTarget_carryShift l carry hc (raw 0)
        by_cases hc0 : c0 = 0
        · subst hc0
          have ht0 : decodeHWots0 l (raw 0) = some v := (decodeHWotsTarget_some_iff l 0 (raw 0) v).mpr h0
          rw [ht0] at htEq
          have hcEq := (decodeHWotsTarget_some_iff l carry (carryShift l carry (raw 0)) v).mp htEq
          rw [hcs] at hcEq; injection hcEq with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
          simp
        · have ht0 : decodeHWots0 l (raw 0) = none := by unfold decodeHWots0 decodeHWotsTarget; rw [h0]; simp [hc0]
          rw [ht0] at htEq
          have hcNe : c' ≠ carry := fun h => by
            subst h; have := (decodeHWotsTarget_some_iff l c' (carryShift l c' (raw 0)) v').mpr hcs
            rw [htEq] at this; cases this
          rw [if_neg hcNe, if_neg hc0]
          split_ifs with hsk
          · exact ih (rem - (K - 1 - t0 % K)) (t0 + 1 + (K - 1 - t0 % K)) _
          · rfl

theorem inResPrefixAux_carryShift (l carry : Nat) (hc : carry < htCarryT l) (R K : Nat) :
    ∀ fuel rem t0 (raw : Fin rem → BitVec 256) c,
      inResPrefixAux (decodeHWotsCarry l) carry R K fuel rem t0 (fun i => carryShift l carry (raw i)) c ↔
        inResPrefixAux (decodeHWotsCarry l) 0 R K fuel rem t0 raw c := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _; rfl
  | succ fuel ih =>
    intro rem t0 raw c
    cases rem with
    | zero => rfl
    | succ rem =>
      unfold inResPrefixAux
      refine or_congr_right ?_
      cases h0 : decodeHWotsCarry l (raw 0) with
      | none =>
        have hcs : decodeHWotsCarry l (carryShift l carry (raw 0)) = none :=
          (decodeHWotsCarry_isNone_carryShift l carry (raw 0)).mpr h0
        rw [hcs]; exact ih rem (t0 + 1) (fun i => raw i.succ) c
      | some vc =>
        rcases vc with ⟨v, c0⟩
        have hne : decodeHWotsCarry l (carryShift l carry (raw 0)) ≠ none :=
          fun h => by rw [(decodeHWotsCarry_isNone_carryShift l carry (raw 0)).mp h] at h0; cases h0
        obtain ⟨⟨v', c'⟩, hcs⟩ := Option.ne_none_iff_exists'.mp hne
        rw [hcs]; dsimp only
        have htEq := decodeHWotsTarget_carryShift l carry hc (raw 0)
        by_cases hc0 : c0 = 0
        · subst hc0
          have ht0 : decodeHWots0 l (raw 0) = some v := (decodeHWotsTarget_some_iff l 0 (raw 0) v).mpr h0
          rw [ht0] at htEq
          have hcEq := (decodeHWotsTarget_some_iff l carry (carryShift l carry (raw 0)) v).mp htEq
          rw [hcs] at hcEq; injection hcEq with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
          simp
        · have ht0 : decodeHWots0 l (raw 0) = none := by unfold decodeHWots0 decodeHWotsTarget; rw [h0]; simp [hc0]
          rw [ht0] at htEq
          have hcNe : c' ≠ carry := fun h => by
            subst h; have := (decodeHWotsTarget_some_iff l c' (carryShift l c' (raw 0)) v').mpr hcs
            rw [htEq] at this; cases this
          rw [if_neg hcNe, if_neg hc0]
          split_ifs with hsk
          · exact ih (rem - (K - 1 - t0 % K)) (t0 + 1 + (K - 1 - t0 % K)) _ c
          · rfl

/-- Convenience wrapper: whether wire counter `c` is in the `resSearch` prefix of layer `l` on `raw : Fin mWots → BitVec 256`. -/
def inResSearchPrefix (l mWots : Nat) (raw : Fin mWots → BitVec 256) (c : Nat) : Prop :=
  inResPrefixAux (decodeHWotsCarry l) 0 (htWireRadix l) HT_CANDS (htMaxCtr l) (htResCap mWots) 0
    (vecPrefix (htResCap mWots) (htResCap_le mWots) raw) c

theorem inResSearchPrefix_lt {l mWots : Nat} {raw : Fin mWots → BitVec 256} {c : Nat}
    (h : inResSearchPrefix l mWots raw c) :
    c < HT_RES_SPACE ∧ resIdxOfCtr (htWireRadix l) HT_CANDS c < htResCap mWots := by
  obtain ⟨idx, hidx⟩ := inResPrefixAux_idx _ _ _ _ _ _ _ _ _ h
  simp only [Nat.zero_add] at hidx
  have hltSpace : idx.val < HT_CANDS * htWireRadix l := by
    have h1 := lt_of_lt_of_le idx.isLt (htResCap_le_space mWots)
    rw [htWireRadix_eq l]; exact h1
  have hcLt : c < HT_RES_SPACE := by
    rw [hidx]
    have h2 := ctrOfResIdx_lt (by decide : 0 < HT_CANDS) hltSpace
    rwa [htWireRadix_eq l] at h2
  have hresEq : resIdxOfCtr (htWireRadix l) HT_CANDS c = idx.val := by
    rw [hidx]; exact resIdxOfCtr_ctrOfResIdx (htWireRadix_pos l) (by decide) hltSpace
  exact ⟨hcLt, by rw [hresEq]; exact idx.isLt⟩

/-- Convenience wrapper: `resSearch` result on layer `l` for `raw : Fin mWots → BitVec 256`. -/
def resSearchFirst (l mWots : Nat) (raw : Fin mWots → BitVec 256) : Option (Nat × WotsDigits) :=
  resSearchFirstAux (decodeHWotsCarry l) 0 (htWireRadix l) HT_CANDS (htMaxCtr l) (htResCap mWots) 0
    (vecPrefix (htResCap mWots) (htResCap_le mWots) raw)

end ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899

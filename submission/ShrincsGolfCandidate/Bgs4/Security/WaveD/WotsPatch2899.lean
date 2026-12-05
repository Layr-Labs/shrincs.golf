import ShrincsGolfCandidate.Bgs4.Security.Circuit

/-!
# `S = 2,899 B`: `H_wots` patching law (`489`-multiplicity decoder) and the pair-site lemma (`WotsPatch2899.lean`)

EXT-8 companion of `Security/Circuit.lean` for EXT-3's blind game (`BlindGameR97` / `BlindBoundMaxForm`):

1. **Generic sampling / patching** (self-contained copies of the Wave D §4a/§4b primitives, so this module does
   not depend on `BlindGame`): `sampleVec`, `patchAt`, `patchAt_law` (patching the first decoding entry of a
   uniform search vector with an independent target preserves the law) and `reencode_single_law` (a decoder
   whose accepted answers factor as `value × fiber` re-encodes uniformly).
2. **`H_wots` at the 2,899 B decoder** (`decodeHWots`: hit `489/2^136`, `w1' = ans[64,136)` 72-bit, top 120 bits
   free): `ValidWots`, `sampleValidWots` (uniform over the `N_HTX l` accepted codewords), `reencodeWots`,
   `decodeValidWots`, **`wotsAcceptEquiv`** (`accepted answers ≃ codeword × (Fin 489 × BitVec 120)`) and
   **`patchWots_law`**.
3. **`Disclosed2899`**: the Wave D upward-closed disclosure predicate ported to the 2,899 B labels (D180
   `layerCw`; on the bottom BGS layer the sibling leaf's guard top is disclosed when the depth-5 edge digit is
   `cap 5`, because bottom leaf = guard top), and the **pair-site lemma** `pair_site_all_or_none` /
   **`pair_site_undisclosed_ne_one`**: at `bgsNode`, `bgsMerkle`, `htLeaf`, `htH` the parents are disclosed all
   together or not at all, so the number of undisclosed parents is never exactly `1`.
-/

namespace ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-! ### 1. Generic sampling primitives and the search-target patching law -/

/-- Sample `M` independent uniform 256-bit answers recursively (symbolic in `M`, never instantiates
    `Fintype` on `Fin M → BitVec 256`). -/
def sampleVec : (M : Nat) → ProbComp (Fin M → BitVec 256)
  | 0 => pure Fin.elim0
  | M + 1 => do
      let y ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
      let tail ← sampleVec M
      return Fin.cons y tail

@[simp] theorem probFailure_sampleVec : ∀ M, Pr[⊥ | sampleVec M] = 0
  | 0 => by simp [sampleVec]
  | M + 1 => by simp [sampleVec]

theorem evalSPMF_bind_left {α β : Type} {m1 m2 : ProbComp α}
    (h : 𝒮[m1] = 𝒮[m2]) (k : α → ProbComp β) :
    𝒮[m1 >>= k] = 𝒮[m2 >>= k] := by
  simp only [evalSPMF_bind, h]

theorem uniform_map_equiv (e : BitVec 256 ≃ BitVec 256) :
    𝒮[e <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
    𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  apply evalSPMF_ext; intro y
  conv_lhs => rw [← e.apply_symm_apply y]
  rw [probOutput_map_injective _ e.injective]
  simp [probOutput_uniformSample]

theorem sampleVec_map_equiv (e : BitVec 256 ≃ BitVec 256) :
    ∀ M : Nat,
      𝒮[(fun v c => e (v c)) <$> sampleVec M] = 𝒮[sampleVec M] := by
  intro M
  induction M with
  | zero =>
    simp only [sampleVec, map_pure]
    congr 2; funext i; exact i.elim0
  | succ M ih =>
    have hsplit : (fun (v : Fin (M + 1) → BitVec 256) (c : Fin (M + 1)) => e (v c)) <$> sampleVec (M + 1) =
        ((e <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))) >>= fun y =>
          ((fun (v : Fin M → BitVec 256) (c : Fin M) => e (v c)) <$> sampleVec M) >>= fun tail =>
            pure (Fin.cons y tail)) := by
      simp only [sampleVec, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      congr 1; funext y; congr 1; funext tail; congr 1
      funext c; refine Fin.cases rfl (fun _ => rfl) c
    rw [hsplit, evalSPMF_bind_left (uniform_map_equiv e)]
    simp only [sampleVec, evalSPMF_bind]
    congr 1; funext y
    simp only [← evalSPMF_bind]
    exact evalSPMF_bind_left ih _

theorem evalSPMF_bind_const_of_probFailure_zero {α β : Type}
    (m : ProbComp α) (hm : Pr[⊥ | m] = 0) (k : ProbComp β) :
    𝒮[m >>= fun _ => k] = 𝒮[k] := by
  apply evalSPMF_ext; intro y
  rw [probOutput_bind_eq_tsum, ENNReal.tsum_mul_right, tsum_probOutput_eq_sub, hm, tsub_zero, one_mul]

theorem tsum_probOutput_of_probFailure_zero {α : Type}
    (m : ProbComp α) (hm : Pr[⊥ | m] = 0) :
    ∑' a : α, Pr[= a | m] = 1 := by
  rw [tsum_probOutput_eq_sub, hm, tsub_zero]

/-- Replace the first decoding entry of `raw : Fin M → BitVec 256` with `reencode (raw c0) b`. -/
def patchAt {β : Type} (dec : BitVec 256 → Option β) (reencode : BitVec 256 → β → BitVec 256) :
    (M : Nat) → (Fin M → BitVec 256) → β → (Fin M → BitVec 256)
  | 0, raw, _ => raw
  | M + 1, raw, b =>
      match dec (raw 0) with
      | some _ => Fin.cons (reencode (raw 0) b) (fun i => raw i.succ)
      | none => Fin.cons (raw 0) (patchAt dec reencode M (fun i => raw i.succ) b)

/-- **Generic search-target patching law** (symbolic in `M`): patching the first decoding entry of
    `raw ← sampleVec M` with an independent target `b ← sampleB` preserves `sampleVec M`. -/
theorem patchAt_law {β : Type} (dec : BitVec 256 → Option β)
    (reencode : BitVec 256 → β → BitVec 256) (sampleB : ProbComp β)
    (hsamp : Pr[⊥ | sampleB] = 0)
    (hsingle : 𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => sampleB >>= fun b =>
      pure (match dec y with | none => y | some _ => reencode y b)] =
      𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256))]) :
    ∀ M : Nat,
      𝒮[sampleVec M >>= fun raw => sampleB >>= fun b => pure (patchAt dec reencode M raw b)] =
        𝒮[sampleVec M] := by
  intro M
  induction M with
  | zero =>
    simp only [sampleVec, pure_bind, patchAt]
    exact evalSPMF_bind_const_of_probFailure_zero sampleB hsamp _
  | succ M ih =>
    simp only [sampleVec, bind_assoc, pure_bind]
    have hinner : ∀ (y : BitVec 256),
        𝒮[sampleVec M >>= fun tail => sampleB >>= fun b =>
          pure (patchAt dec reencode (M + 1) (Fin.cons y tail) b)] =
        𝒮[sampleB >>= fun b => sampleVec M >>= fun tail =>
          pure (Fin.cons (match dec y with | none => y | some _ => reencode y b) tail)] := by
      intro y
      unfold patchAt
      simp only [Fin.cons_zero, Fin.cons_succ]
      cases dec y with
      | some b0 =>
        exact evalSPMF_bind_bind_swap _ _ _
      | none =>
        have h1 : 𝒮[sampleVec M >>= fun tail => sampleB >>= fun b =>
            pure (Fin.cons (α := fun _ => BitVec 256) y (patchAt dec reencode M tail b))] =
            𝒮[sampleVec M >>= fun tail => pure (Fin.cons (α := fun _ => BitVec 256) y tail)] := by
          simpa only [bind_assoc, pure_bind] using
            evalSPMF_bind_left ih (fun t => pure (Fin.cons (α := fun _ => BitVec 256) y t))
        rw [h1]
        symm; dsimp only
        exact evalSPMF_bind_const_of_probFailure_zero sampleB hsamp _
    rw [evalSPMF_bind_congr' _ hinner]
    simpa only [bind_assoc, pure_bind] using
      evalSPMF_bind_left hsingle (fun y => sampleVec M >>= fun tail => pure (Fin.cons (α := fun _ => BitVec 256) y tail))

/-! ### 2. Generic fiber re-encoding law -/

/-- **Generic fiber re-encoding law**: if accepted answers split as `B × F` (decoded value × fiber)
    and `reencode y b` swaps the decoded value while keeping the fiber, then re-encoding an
    accepted uniform answer with an independent `b ← sampleB` (uniform on `B`) is uniform. -/
theorem reencode_single_law {B F : Type} [DecidableEq F] (dec : BitVec 256 → Option B)
    (reencode : BitVec 256 → B → BitVec 256) (sampleB : ProbComp B) (hsamp : Pr[⊥ | sampleB] = 0)
    (pB : ENNReal) (hpB : ∀ b, Pr[= b | sampleB] = pB)
    (e : {a : BitVec 256 // (dec a).isSome = true} ≃ B × F)
    (he1 : ∀ a, dec a.1 = some (e a).1)
    (hre : ∀ (y : BitVec 256) (hy : (dec y).isSome = true) (b : B),
      reencode y b = (e.symm (b, (e ⟨y, hy⟩).2)).1) :
    𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => sampleB >>= fun b =>
      pure (match dec y with | none => y | some _ => reencode y b)] =
      𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  have hdecRe : ∀ y (hy : (dec y).isSome = true) b, dec (reencode y b) = some b := by
    intro y hy b
    rw [hre y hy b, he1, Equiv.apply_symm_apply]
  apply evalSPMF_ext; intro z
  rw [probOutput_bind_eq_tsum, probOutput_uniformSample, card_bitVec_any 256]
  have hu256 : ∀ y : BitVec 256, Pr[= y | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      ((2 ^ 256 : Nat) : ENNReal)⁻¹ := fun y => by rw [probOutput_uniformSample, card_bitVec_any 256]
  simp_rw [hu256]
  by_cases hzs : (dec z).isSome = true
  · let fz : F := (e ⟨z, hzs⟩).2
    let bz : B := (e ⟨z, hzs⟩).1
    let H : BitVec 256 → ENNReal := fun y =>
      if h : (dec y).isSome = true then (if (e ⟨y, h⟩).2 = fz then pB else 0) else 0
    have hL_pt : ∀ y : BitVec 256,
        Pr[= z | sampleB >>= fun b => pure (match dec y with | none => y | some _ => reencode y b)] = H y := by
      intro y
      by_cases hy : (dec y).isSome = true
      · obtain ⟨by0, hby⟩ := Option.isSome_iff_exists.mp hy
        dsimp only [H]
        rw [dif_pos hy, hby]
        dsimp only
        rw [probOutput_bind_eq_tsum]
        by_cases hfb : (e ⟨y, hy⟩).2 = fz
        · rw [if_pos hfb, tsum_eq_single bz]
          · have hz' : reencode y bz = z := by
              rw [hre y hy bz, hfb]
              have : e.symm (bz, fz) = ⟨z, hzs⟩ := by simp [bz, fz]
              rw [this]
            simp only [hz', probOutput_pure, ↓reduceIte, mul_one, hpB]
          · intro b hne
            have hnez : z ≠ reencode y b := fun heq => by
              have h1 := hdecRe y hy b
              rw [← heq, he1 ⟨z, hzs⟩] at h1
              exact hne (Option.some.inj h1).symm
            rw [probOutput_pure, if_neg hnez, mul_zero]
        · rw [if_neg hfb]
          refine ENNReal.tsum_eq_zero.mpr fun b => ?_
          have hnez : z ≠ reencode y b := fun heq => by
            apply hfb
            have h1 : (⟨reencode y b, by rw [hdecRe y hy b]; rfl⟩ :
                {a : BitVec 256 // (dec a).isSome = true}) = e.symm (b, (e ⟨y, hy⟩).2) :=
              Subtype.ext (hre y hy b)
            have h2 : (⟨z, hzs⟩ : {a : BitVec 256 // (dec a).isSome = true}) =
                ⟨reencode y b, by rw [hdecRe y hy b]; rfl⟩ := Subtype.ext heq
            have h3 := congrArg (fun a => (e a).2) (h2.trans h1)
            simp only [Equiv.apply_symm_apply] at h3
            exact h3.symm
          rw [probOutput_pure, if_neg hnez, mul_zero]
      · have hnone : dec y = none := Option.not_isSome_iff_eq_none.mp hy
        dsimp only [H]
        rw [dif_neg hy, hnone]
        dsimp only
        have hyz : z ≠ y := fun heq => by rw [← heq] at hy; exact hy hzs
        rw [probOutput_bind_eq_tsum]
        exact ENNReal.tsum_eq_zero.mpr fun b => by rw [probOutput_pure, if_neg hyz, mul_zero]
    simp_rw [hL_pt]
    have hzero : ∀ y : BitVec 256, y ∉ { a : BitVec 256 | (dec a).isSome = true } →
        ((2 ^ 256 : Nat) : ENNReal)⁻¹ * H y = 0 := by
      intro y hy
      simp only [Set.mem_ofPred_eq] at hy
      simp [H, hy]
    have hind : (∑' y : BitVec 256, ((2 ^ 256 : Nat) : ENNReal)⁻¹ * H y) =
        ∑' y : { a : BitVec 256 // (dec a).isSome = true }, ((2 ^ 256 : Nat) : ENNReal)⁻¹ * H y.1 := by
      refine (tsum_subtype_eq_of_support_subset (s := { a : BitVec 256 | (dec a).isSome = true }) ?_).symm
      intro y hy
      by_contra hn
      exact hy (hzero y hn)
    rw [hind, ← Equiv.tsum_eq e.symm, ENNReal.tsum_prod', ENNReal.tsum_comm, tsum_eq_single fz]
    · have hinner : ∀ b : B, ((2 ^ 256 : Nat) : ENNReal)⁻¹ * H (e.symm (b, fz)).1 =
          ((2 ^ 256 : Nat) : ENNReal)⁻¹ * Pr[= b | sampleB] := by
        intro b
        dsimp only [H]
        have hs := (e.symm (b, fz)).2
        rw [dif_pos hs]
        have : (e ⟨(e.symm (b, fz)).1, hs⟩) = (b, fz) := by
          rw [Subtype.coe_eta, Equiv.apply_symm_apply]
        rw [this, if_pos rfl, hpB]
      simp_rw [hinner]
      rw [ENNReal.tsum_mul_left, tsum_probOutput_of_probFailure_zero sampleB hsamp, mul_one]
    · intro f hne
      refine ENNReal.tsum_eq_zero.mpr fun b => ?_
      dsimp only [H]
      have hs := (e.symm (b, f)).2
      rw [dif_pos hs]
      have : (e ⟨(e.symm (b, f)).1, hs⟩) = (b, f) := by
        rw [Subtype.coe_eta, Equiv.apply_symm_apply]
      rw [this, if_neg hne, mul_zero]
  · have hnone : dec z = none := Option.not_isSome_iff_eq_none.mp hzs
    trans (∑' y : BitVec 256, ((2 ^ 256 : Nat) : ENNReal)⁻¹ * if y = z then 1 else 0)
    · apply tsum_congr; intro y; congr 1
      by_cases hy : (dec y).isSome = true
      · obtain ⟨b0, hb0⟩ := Option.isSome_iff_exists.mp hy
        rw [hb0]
        dsimp only
        have hyz : y ≠ z := fun heq => by rw [heq] at hy; exact hzs hy
        rw [if_neg hyz, probOutput_bind_eq_tsum]
        refine ENNReal.tsum_eq_zero.mpr fun b => ?_
        have hne : z ≠ reencode y b := fun heq => by
          have := hdecRe y hy b; rw [← heq, hnone] at this; cases this
        rw [probOutput_pure, if_neg hne, mul_zero]
      · rw [Option.not_isSome_iff_eq_none.mp hy]
        dsimp only
        rw [probOutput_bind_eq_tsum]
        by_cases hyz : y = z
        · subst hyz
          simp only [probOutput_pure, ↓reduceIte, mul_one, tsum_probOutput_of_probFailure_zero sampleB hsamp]
        · rw [if_neg hyz]
          exact ENNReal.tsum_eq_zero.mpr fun b => by rw [probOutput_pure, if_neg (Ne.symm hyz), mul_zero]
    rw [tsum_eq_single z (fun y hy => by simp [hy])]
    simp

/-! ### 3. `H_wots` at the 2,899 B decoder (`489`-multiplicity) -/

/-- Accepted Method-B WOTS+C codewords at HT layer `l` (`wotsValidX l v`: valid, `≤ 1` step-1 digit). -/
abbrev ValidWots (l : Nat) := { v : WotsDigits // wotsValidX l v }

theorem N_HTX_pos (l : Nat) : 0 < N_HTX l := by
  unfold N_HTX; split_ifs <;> decide

noncomputable def validWotsEquiv (l : Nat) : ValidWots l ≃ Fin ((N_HTX l - 1) + 1) := by
  classical
  have hcard : Fintype.card (ValidWots l) = (N_HTX l - 1) + 1 := by
    rw [Fintype.card_subtype, Nat.sub_add_cancel (N_HTX_pos l)]
    convert Codebook.card_validWotsX l
  exact Fintype.equivFinOfCardEq hcard

noncomputable def sampleValidWots (l : Nat) : ProbComp (ValidWots l) :=
  (validWotsEquiv l).symm <$> ($ᵗ Fin ((N_HTX l - 1) + 1) : ProbComp (Fin ((N_HTX l - 1) + 1)))

@[simp] theorem probFailure_sampleValidWots (l : Nat) : Pr[⊥ | sampleValidWots l] = 0 := by
  simp [sampleValidWots]

theorem probOutput_sampleValidWots (l : Nat) (v : ValidWots l) :
    Pr[= v | sampleValidWots l] = (N_HTX l : ENNReal)⁻¹ := by
  unfold sampleValidWots
  conv_lhs => rw [← (validWotsEquiv l).symm_apply_apply v]
  rw [probOutput_map_injective _ (validWotsEquiv l).symm.injective ((validWotsEquiv l) v)]
  simp only [probOutput_uniformSample, Fintype.card_fin]
  rw [Nat.sub_add_cancel (N_HTX_pos l)]

/-- Reference carry-`0` `H_wots` decoder; any carry `c < htCarryT l` reduces to `decodeHWots0` via `carryShift`. -/
def decodeHWots0 (l : Nat) (ans : BitVec 256) : Option WotsDigits :=
  decodeHWotsTarget l 0 ans

theorem decodeHWots0_some_iff (l : Nat) (ans : BitVec 256) (v : WotsDigits) :
    decodeHWots0 l ans = some v ↔
      wotsValidX l v ∧
        (hWotsW0 ans).toNat = wotsEnc0 l v ∧
        (hWotsW1 ans).toNat < WOTS_HIT_K * htCarryT1 l * htW1 l ∧
        (hWotsW1 ans).toNat % htW1 l = wotsEnc1 l v ∧
        ((hWotsW1 ans).toNat / htW1 l) % htCarryT1 l = 0 := by
  unfold decodeHWots0
  rw [decodeHWotsTarget_some_iff, decodeHWotsCarry_some_iff]
  have hT := htCarryT_pos l
  simp [hT]

theorem decodeHWots0_validX {l : Nat} {ans : BitVec 256} {v : WotsDigits}
    (h : decodeHWots0 l ans = some v) : wotsValidX l v :=
  decodeHWotsTarget_validX h

theorem decodeHWots0_valid {l : Nat} {ans : BitVec 256} {v : WotsDigits}
    (h : decodeHWots0 l ans = some v) : wotsValid l v :=
  decodeHWotsTarget_valid h

theorem decodeHWots0_hwBuild (l : Nat) (hi : BitVec 120) {v : WotsDigits} (hv : wotsValidX l v)
    {j : Nat} (hj : j < WOTS_HIT_K) :
    decodeHWots0 l (hwBuild hi (wotsEnc0 l v) (wotsEnc1 l v + (htCarryT1 l * j) * htW1 l)) = some v := by
  have h := decodeHWotsTarget_hwBuild l hi hv (htCarryT_pos l) hj
  simpa [decodeHWots0] using h

theorem decodeHWotsCarry_zero (l : Nat) : decodeHWotsCarry l (0#256) = none := by
  by_contra h
  obtain ⟨⟨v, c⟩, hvc⟩ := Option.ne_none_iff_exists'.mp h
  unfold decodeHWotsCarry at hvc
  have hw0 : (hWotsW0 (0#256)).toNat = 0 := by decide
  have hw1 : (hWotsW1 (0#256)).toNat = 0 := by decide
  rw [hw0, hw1] at hvc
  dsimp only at hvc
  split_ifs at hvc with hacc
  simp only [Nat.zero_mod] at hvc
  have hun : unrankWotsCarry l 0 0 = none := by
    unfold unrankWotsCarry
    have hps : wotsPrefSum l 0 0 = 0 := by
      unfold wotsPrefSum
      apply Finset.sum_eq_zero; intro i _
      unfold wotsDigitOf; split_ifs <;> simp
    have hge : htW l ≤ htV l := by rcases l with _ | _ | _ | _ | k <;> simp [htW, htV]
    dsimp only; rw [dif_neg (by rw [hps]; omega)]
  rw [hun] at hvc
  simp at hvc

theorem decodeHWotsTarget_zero (l c : Nat) : decodeHWotsTarget l c (0#256) = none := by
  unfold decodeHWotsTarget; rw [decodeHWotsCarry_zero]

theorem decodeHWots0_zero (l : Nat) : decodeHWots0 l (0#256) = none :=
  decodeHWotsTarget_zero l 0

/-! #### `carryShift`: measure-preserving bijection relating carry `c` to carry `0` -/

/-- Cyclic carry shift on the low 64-bit word `w0`: adds `d (mod T0)` to `w0 / W0` inside `< T0 * W0`. -/
def carryShiftW0 (l d w0 : Nat) : Nat :=
  if w0 < htCarryT0 l * htW0 l then
    w0 % htW0 l + ((w0 / htW0 l + d) % htCarryT0 l) * htW0 l
  else w0

/-- Cyclic carry shift on the 72-bit word `w1`: adds `d (mod T1)` to `(w1 / W1) % T1` inside `< K * T1 * W1`. -/
def carryShiftW1 (l d w1 : Nat) : Nat :=
  if w1 < WOTS_HIT_K * htCarryT1 l * htW1 l then
    let r := w1 % htW1 l
    let q := w1 / htW1 l
    let j := q / htCarryT1 l
    let q1 := (q % htCarryT1 l + d) % htCarryT1 l
    r + (q1 + htCarryT1 l * j) * htW1 l
  else w1

private theorem carryShiftW0_lt_cap {l d w0 : Nat} (h : w0 < htCarryT0 l * htW0 l) :
    carryShiftW0 l d w0 < htCarryT0 l * htW0 l := by
  unfold carryShiftW0; rw [if_pos h]
  have hW0 := htW0_pos l; have hT0 := htCarryT0_pos l
  have hr : w0 % htW0 l < htW0 l := Nat.mod_lt _ hW0
  have hq : (w0 / htW0 l + d) % htCarryT0 l < htCarryT0 l := Nat.mod_lt _ hT0
  have hm : ((w0 / htW0 l + d) % htCarryT0 l) * htW0 l + htW0 l ≤ htCarryT0 l * htW0 l := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hq
  omega

private theorem carryShiftW0_lt64 {l d w0 : Nat} (h : w0 < 2 ^ 64) :
    carryShiftW0 l d w0 < 2 ^ 64 := by
  by_cases hc : w0 < htCarryT0 l * htW0 l
  · exact lt_of_lt_of_le (carryShiftW0_lt_cap hc) (wots_cap0 l)
  · unfold carryShiftW0; rw [if_neg hc]; exact h

private theorem carryShiftW0_inv (l d w0 : Nat) :
    carryShiftW0 l (htCarryT0 l - d % htCarryT0 l) (carryShiftW0 l d w0) = w0 := by
  have hW0 := htW0_pos l; have hT0 := htCarryT0_pos l
  by_cases hc : w0 < htCarryT0 l * htW0 l
  · have hc' : carryShiftW0 l d w0 < htCarryT0 l * htW0 l := carryShiftW0_lt_cap hc
    unfold carryShiftW0 at hc' ⊢
    rw [if_pos hc] at hc' ⊢
    rw [if_pos hc']
    have hr : w0 % htW0 l < htW0 l := Nat.mod_lt _ hW0
    have hqlt : w0 / htW0 l < htCarryT0 l := (Nat.div_lt_iff_lt_mul hW0).mpr hc
    have hmod : (w0 % htW0 l + ((w0 / htW0 l + d) % htCarryT0 l) * htW0 l) % htW0 l = w0 % htW0 l := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    have hdiv : (w0 % htW0 l + ((w0 / htW0 l + d) % htCarryT0 l) * htW0 l) / htW0 l =
        (w0 / htW0 l + d) % htCarryT0 l := by
      rw [Nat.add_mul_div_right _ _ hW0, Nat.div_eq_of_lt hr, Nat.zero_add]
    rw [hmod, hdiv]
    have hcy : ((w0 / htW0 l + d) % htCarryT0 l + (htCarryT0 l - d % htCarryT0 l)) % htCarryT0 l =
        w0 / htW0 l := by
      have hdlt : d % htCarryT0 l < htCarryT0 l := Nat.mod_lt _ hT0
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have heq : w0 / htW0 l + d + (htCarryT0 l - d % htCarryT0 l) =
          w0 / htW0 l + htCarryT0 l * (d / htCarryT0 l + 1) := by
        have hdm := Nat.div_add_mod d (htCarryT0 l)
        have : htCarryT0 l * (d / htCarryT0 l + 1) = htCarryT0 l * (d / htCarryT0 l) + htCarryT0 l := by ring
        omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hqlt]
    rw [hcy, Nat.mul_comm, Nat.mod_add_div]
  · unfold carryShiftW0; rw [if_neg hc, if_neg hc]

private theorem carryShiftW1_lt_cap {l d w1 : Nat} (h : w1 < WOTS_HIT_K * htCarryT1 l * htW1 l) :
    carryShiftW1 l d w1 < WOTS_HIT_K * htCarryT1 l * htW1 l := by
  unfold carryShiftW1; rw [if_pos h]; dsimp only
  have hW1 := htW1_pos l; have hT1 := htCarryT1_pos l
  have hr : w1 % htW1 l < htW1 l := Nat.mod_lt _ hW1
  have hq : w1 / htW1 l < WOTS_HIT_K * htCarryT1 l := (Nat.div_lt_iff_lt_mul hW1).mpr h
  have hj : (w1 / htW1 l) / htCarryT1 l < WOTS_HIT_K :=
    (Nat.div_lt_iff_lt_mul hT1).mpr (by simpa [Nat.mul_comm] using hq)
  have hq1 : ((w1 / htW1 l) % htCarryT1 l + d) % htCarryT1 l < htCarryT1 l := Nat.mod_lt _ hT1
  have hcomb : ((w1 / htW1 l) % htCarryT1 l + d) % htCarryT1 l +
      htCarryT1 l * ((w1 / htW1 l) / htCarryT1 l) < WOTS_HIT_K * htCarryT1 l := by
    have : htCarryT1 l * ((w1 / htW1 l) / htCarryT1 l) + htCarryT1 l ≤ WOTS_HIT_K * htCarryT1 l := by
      have : htCarryT1 l * ((w1 / htW1 l) / htCarryT1 l + 1) ≤ htCarryT1 l * WOTS_HIT_K :=
        Nat.mul_le_mul_left _ hj
      rw [Nat.mul_comm] at this; linarith
    omega
  have hm : (((w1 / htW1 l) % htCarryT1 l + d) % htCarryT1 l +
      htCarryT1 l * ((w1 / htW1 l) / htCarryT1 l)) * htW1 l + htW1 l ≤
      WOTS_HIT_K * htCarryT1 l * htW1 l := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hcomb
  omega

private theorem carryShiftW1_lt72 {l d w1 : Nat} (h : w1 < 2 ^ 72) :
    carryShiftW1 l d w1 < 2 ^ 72 := by
  by_cases hc : w1 < WOTS_HIT_K * htCarryT1 l * htW1 l
  · exact lt_of_lt_of_le (carryShiftW1_lt_cap hc) (wots_cap1 l)
  · unfold carryShiftW1; rw [if_neg hc]; exact h

private theorem carryShiftW1_inv (l d w1 : Nat) :
    carryShiftW1 l (htCarryT1 l - d % htCarryT1 l) (carryShiftW1 l d w1) = w1 := by
  have hW1 := htW1_pos l; have hT1 := htCarryT1_pos l
  by_cases hc : w1 < WOTS_HIT_K * htCarryT1 l * htW1 l
  · have hc' : carryShiftW1 l d w1 < WOTS_HIT_K * htCarryT1 l * htW1 l := carryShiftW1_lt_cap hc
    unfold carryShiftW1 at hc' ⊢
    rw [if_pos hc] at hc' ⊢
    dsimp only at hc' ⊢
    rw [if_pos hc']
    have hr : w1 % htW1 l < htW1 l := Nat.mod_lt _ hW1
    have hq1lt : ((w1 / htW1 l) % htCarryT1 l + d) % htCarryT1 l < htCarryT1 l := Nat.mod_lt _ hT1
    have hmod : (w1 % htW1 l + (((w1 / htW1 l) % htCarryT1 l + d) % htCarryT1 l +
        htCarryT1 l * ((w1 / htW1 l) / htCarryT1 l)) * htW1 l) % htW1 l = w1 % htW1 l := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    have hdiv : (w1 % htW1 l + (((w1 / htW1 l) % htCarryT1 l + d) % htCarryT1 l +
        htCarryT1 l * ((w1 / htW1 l) / htCarryT1 l)) * htW1 l) / htW1 l =
        ((w1 / htW1 l) % htCarryT1 l + d) % htCarryT1 l + htCarryT1 l * ((w1 / htW1 l) / htCarryT1 l) := by
      rw [Nat.add_mul_div_right _ _ hW1, Nat.div_eq_of_lt hr, Nat.zero_add]
    rw [hmod, hdiv]
    rw [Nat.add_mul_div_left _ _ hT1, Nat.div_eq_of_lt hq1lt, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq1lt]
    have hcy : (((w1 / htW1 l) % htCarryT1 l + d) % htCarryT1 l + (htCarryT1 l - d % htCarryT1 l)) %
        htCarryT1 l = (w1 / htW1 l) % htCarryT1 l := by
      have hdlt : d % htCarryT1 l < htCarryT1 l := Nat.mod_lt _ hT1
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have heq : (w1 / htW1 l) % htCarryT1 l + d + (htCarryT1 l - d % htCarryT1 l) =
          (w1 / htW1 l) % htCarryT1 l + htCarryT1 l * (d / htCarryT1 l + 1) := by
        have hdm := Nat.div_add_mod d (htCarryT1 l)
        have : htCarryT1 l * (d / htCarryT1 l + 1) = htCarryT1 l * (d / htCarryT1 l) + htCarryT1 l := by ring
        omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.mod_lt _ hT1)]
    rw [hcy, Nat.mod_add_div, Nat.mul_comm, Nat.mod_add_div]
  · unfold carryShiftW1; rw [if_neg hc, if_neg hc]

/-- Apply cyclic carry shifts `(d0, d1)` to a 256-bit `H_wots` output (preserving the top 120 bits). -/
def carryShiftFn (l d0 d1 : Nat) (y : BitVec 256) : BitVec 256 :=
  hwBuild (y.extractLsb' 136 120)
    (carryShiftW0 l d0 (hWotsW0 y).toNat)
    (carryShiftW1 l d1 (hWotsW1 y).toNat)

private theorem carryShiftFn_inv (l d0 d1 : Nat) (y : BitVec 256) :
    carryShiftFn l (htCarryT0 l - d0 % htCarryT0 l) (htCarryT1 l - d1 % htCarryT1 l)
      (carryShiftFn l d0 d1 y) = y := by
  unfold carryShiftFn
  rw [hi_hwBuild, hWotsW0_hwBuild, hWotsW1_hwBuild,
    Nat.mod_eq_of_lt (carryShiftW0_lt64 (hWotsW0 y).isLt),
    Nat.mod_eq_of_lt (carryShiftW1_lt72 (hWotsW1 y).isLt),
    carryShiftW0_inv, carryShiftW1_inv]
  exact hwBuild_eta y

/-- Bijection on `BitVec 256` mapping carry-`0` `H_wots` answers to carry-`c` answers. -/
def carryShift (l c : Nat) : BitVec 256 ≃ BitVec 256 where
  toFun := carryShiftFn l (c % htCarryT0 l) (c / htCarryT0 l)
  invFun := carryShiftFn l
    (htCarryT0 l - (c % htCarryT0 l) % htCarryT0 l)
    (htCarryT1 l - (c / htCarryT0 l) % htCarryT1 l)
  left_inv y := carryShiftFn_inv l (c % htCarryT0 l) (c / htCarryT0 l) y
  right_inv y := by
    have h0 : htCarryT0 l - (htCarryT0 l - (c % htCarryT0 l) % htCarryT0 l) % htCarryT0 l =
        if c % htCarryT0 l = 0 then htCarryT0 l else c % htCarryT0 l := by
      have hT0 := htCarryT0_pos l
      have hlt : c % htCarryT0 l < htCarryT0 l := Nat.mod_lt _ hT0
      rw [Nat.mod_eq_of_lt hlt]
      split_ifs with h0
      · simp [h0]
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have h1 : htCarryT1 l - (htCarryT1 l - (c / htCarryT0 l) % htCarryT1 l) % htCarryT1 l =
        if (c / htCarryT0 l) % htCarryT1 l = 0 then htCarryT1 l else (c / htCarryT0 l) % htCarryT1 l := by
      have hT1 := htCarryT1_pos l
      have hlt : (c / htCarryT0 l) % htCarryT1 l < htCarryT1 l := Nat.mod_lt _ hT1
      split_ifs with h0
      · simp [h0]
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hinv := carryShiftFn_inv l
      (htCarryT0 l - (c % htCarryT0 l) % htCarryT0 l)
      (htCarryT1 l - (c / htCarryT0 l) % htCarryT1 l) y
    have hW0eq : ∀ w0, carryShiftW0 l (c % htCarryT0 l) w0 =
        carryShiftW0 l (htCarryT0 l - (htCarryT0 l - (c % htCarryT0 l) % htCarryT0 l) % htCarryT0 l) w0 := by
      intro w0; rw [h0]; unfold carryShiftW0
      split_ifs with hc h0' <;> simp_all
    have hW1eq : ∀ w1, carryShiftW1 l (c / htCarryT0 l) w1 =
        carryShiftW1 l (htCarryT1 l - (htCarryT1 l - (c / htCarryT0 l) % htCarryT1 l) % htCarryT1 l) w1 := by
      intro w1; rw [h1]; unfold carryShiftW1
      split_ifs with hc h1'
      · dsimp only
        rw [Nat.add_mod _ (c / htCarryT0 l), h1', Nat.add_zero, Nat.mod_mod, Nat.add_mod_right]
      · dsimp only
        have hm : ((w1 / htW1 l) % htCarryT1 l + c / htCarryT0 l) % htCarryT1 l =
            ((w1 / htW1 l) % htCarryT1 l + (c / htCarryT0 l) % htCarryT1 l) % htCarryT1 l := by
          rw [Nat.add_mod, Nat.add_mod _ ((c / htCarryT0 l) % htCarryT1 l)]; simp only [Nat.mod_mod]
        rw [hm]
      · rfl
    calc carryShiftFn l (c % htCarryT0 l) (c / htCarryT0 l)
          (carryShiftFn l (htCarryT0 l - (c % htCarryT0 l) % htCarryT0 l)
            (htCarryT1 l - (c / htCarryT0 l) % htCarryT1 l) y)
        = carryShiftFn l
            (htCarryT0 l - (htCarryT0 l - (c % htCarryT0 l) % htCarryT0 l) % htCarryT0 l)
            (htCarryT1 l - (htCarryT1 l - (c / htCarryT0 l) % htCarryT1 l) % htCarryT1 l)
            (carryShiftFn l (htCarryT0 l - (c % htCarryT0 l) % htCarryT0 l)
              (htCarryT1 l - (c / htCarryT0 l) % htCarryT1 l) y) := by
          unfold carryShiftFn; rw [hW0eq, hW1eq]
      _ = y := hinv

theorem decodeHWotsTarget_carryShift (l c : Nat) (hc : c < htCarryT l) (y : BitVec 256) :
    decodeHWotsTarget l c (carryShift l c y) = decodeHWots0 l y := by
  have hW0 := htW0_pos l; have hW1 := htW1_pos l
  have hT0 := htCarryT0_pos l; have hT1 := htCarryT1_pos l
  have hc0 : c % htCarryT0 l < htCarryT0 l := Nat.mod_lt _ hT0
  have hc1 : c / htCarryT0 l < htCarryT1 l :=
    (Nat.div_lt_iff_lt_mul hT0).mpr (by simpa [htCarryT, Nat.mul_comm] using hc)
  have hw0_cs : (hWotsW0 (carryShift l c y)).toNat = carryShiftW0 l (c % htCarryT0 l) (hWotsW0 y).toNat := by
    change (hWotsW0 (carryShiftFn l (c % htCarryT0 l) (c / htCarryT0 l) y)).toNat = _
    unfold carryShiftFn
    rw [hWotsW0_hwBuild, Nat.mod_eq_of_lt (carryShiftW0_lt64 (hWotsW0 y).isLt)]
  have hw1_cs : (hWotsW1 (carryShift l c y)).toNat = carryShiftW1 l (c / htCarryT0 l) (hWotsW1 y).toNat := by
    change (hWotsW1 (carryShiftFn l (c % htCarryT0 l) (c / htCarryT0 l) y)).toNat = _
    unfold carryShiftFn
    rw [hWotsW1_hwBuild, Nat.mod_eq_of_lt (carryShiftW1_lt72 (hWotsW1 y).isLt)]
  have hiff : ∀ v : WotsDigits, decodeHWotsTarget l c (carryShift l c y) = some v ↔ decodeHWots0 l y = some v := by
    intro v
    rw [decodeHWotsTarget_some_iff, decodeHWotsCarry_some_iff, decodeHWots0_some_iff, hw0_cs, hw1_cs]
    constructor
    · rintro ⟨hvx, _, h0, h1, h2, h3⟩
      have h0lt : (hWotsW0 y).toNat < htCarryT0 l * htW0 l := by
        by_contra hge
        unfold carryShiftW0 at h0; rw [if_neg hge] at h0
        have he0 := wotsEnc0_lt hvx.1
        have : (c % htCarryT0 l) * htW0 l + htW0 l ≤ htCarryT0 l * htW0 l := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc0
        omega
      have h1lt : (hWotsW1 y).toNat < WOTS_HIT_K * htCarryT1 l * htW1 l := by
        by_contra hge
        unfold carryShiftW1 at h1; rw [if_neg hge] at h1; omega
      unfold carryShiftW0 at h0; rw [if_pos h0lt] at h0
      unfold carryShiftW1 at h2 h3; rw [if_pos h1lt] at h2 h3; dsimp only at h2 h3
      have hq0lt : (hWotsW0 y).toNat / htW0 l < htCarryT0 l := (Nat.div_lt_iff_lt_mul hW0).mpr h0lt
      have hmod0 : (hWotsW0 y).toNat % htW0 l = wotsEnc0 l v := by
        have hm := congrArg (· % htW0 l) h0
        rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (Nat.mod_lt _ hW0), Nat.mod_eq_of_lt (wotsEnc0_lt hvx.1)] at hm
        exact hm
      have hdiv0 : (hWotsW0 y).toNat / htW0 l = 0 := by
        have hd := congrArg (· / htW0 l) h0
        rw [Nat.add_mul_div_right _ _ hW0, Nat.add_mul_div_right _ _ hW0,
          Nat.div_eq_of_lt (Nat.mod_lt _ hW0), Nat.div_eq_of_lt (wotsEnc0_lt hvx.1),
          Nat.zero_add, Nat.zero_add] at hd
        by_cases hsum : (hWotsW0 y).toNat / htW0 l + c % htCarryT0 l < htCarryT0 l
        · rw [Nat.mod_eq_of_lt hsum] at hd; omega
        · have hsub : ((hWotsW0 y).toNat / htW0 l + c % htCarryT0 l) % htCarryT0 l =
              (hWotsW0 y).toNat / htW0 l + c % htCarryT0 l - htCarryT0 l := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hd; omega
      have hw0eq : (hWotsW0 y).toNat = wotsEnc0 l v := by
        have := (Nat.div_add_mod (hWotsW0 y).toNat (htW0 l)).symm
        rw [hdiv0, hmod0] at this; omega
      have hr1 : (hWotsW1 y).toNat % htW1 l < htW1 l := Nat.mod_lt _ hW1
      have hmod1 : (hWotsW1 y).toNat % htW1 l = wotsEnc1 l v := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr1] at h2; exact h2
      have hq1eq : ((hWotsW1 y).toNat / htW1 l) % htCarryT1 l = 0 := by
        rw [Nat.add_mul_div_right _ _ hW1, Nat.div_eq_of_lt hr1, Nat.zero_add,
          Nat.add_mul_mod_self_left, Nat.mod_mod] at h3
        have hqlt : ((hWotsW1 y).toNat / htW1 l) % htCarryT1 l < htCarryT1 l := Nat.mod_lt _ hT1
        by_cases hsum : ((hWotsW1 y).toNat / htW1 l) % htCarryT1 l + c / htCarryT0 l < htCarryT1 l
        · rw [Nat.mod_eq_of_lt hsum] at h3; omega
        · have hsub : (((hWotsW1 y).toNat / htW1 l) % htCarryT1 l + c / htCarryT0 l) % htCarryT1 l =
              ((hWotsW1 y).toNat / htW1 l) % htCarryT1 l + c / htCarryT0 l - htCarryT1 l := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at h3; omega
      exact ⟨hvx, hw0eq, h1lt, hmod1, hq1eq⟩
    · rintro ⟨hvx, h0, h1, h2, h3⟩
      have he0 := wotsEnc0_lt hvx.1
      have h0lt : (hWotsW0 y).toNat < htCarryT0 l * htW0 l := by
        rw [h0]
        have : 1 * htW0 l ≤ htCarryT0 l * htW0 l := Nat.mul_le_mul_right _ hT0
        omega
      refine ⟨hvx, hc, ?_, carryShiftW1_lt_cap h1, ?_, ?_⟩
      · unfold carryShiftW0; rw [if_pos h0lt, h0, Nat.mod_eq_of_lt he0, Nat.div_eq_of_lt he0,
          Nat.zero_add, Nat.mod_eq_of_lt hc0]
      · unfold carryShiftW1; rw [if_pos h1]; dsimp only
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hW1), h2]
      · unfold carryShiftW1; rw [if_pos h1]; dsimp only
        rw [Nat.add_mul_div_right _ _ hW1, Nat.div_eq_of_lt (Nat.mod_lt _ hW1), Nat.zero_add,
          Nat.add_mul_mod_self_left, h3, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hc1]
  cases ha : decodeHWotsTarget l c (carryShift l c y) with
  | none =>
    cases hb : decodeHWots0 l y with
    | none => rfl
    | some v => exact absurd ((hiff v).mpr hb) (by rw [ha]; simp)
  | some v =>
    exact ((hiff v).mp ha).symm

theorem decodeHWotsTarget_eq_decodeHWots0_symm (l c : Nat) (hc : c < htCarryT l) (y : BitVec 256) :
    decodeHWotsTarget l c y = decodeHWots0 l ((carryShift l c).symm y) := by
  rw [← decodeHWotsTarget_carryShift l c hc ((carryShift l c).symm y), Equiv.apply_symm_apply]

theorem decodeHWotsCarry_isNone_carryShift (l c : Nat) (y : BitVec 256) :
    (decodeHWotsCarry l (carryShift l c y) = none) ↔ (decodeHWotsCarry l y = none) := by
  have hW0 := htW0_pos l; have hW1 := htW1_pos l
  have hw0_cs : (hWotsW0 (carryShift l c y)).toNat = carryShiftW0 l (c % htCarryT0 l) (hWotsW0 y).toNat := by
    change (hWotsW0 (carryShiftFn l (c % htCarryT0 l) (c / htCarryT0 l) y)).toNat = _
    unfold carryShiftFn
    rw [hWotsW0_hwBuild, Nat.mod_eq_of_lt (carryShiftW0_lt64 (hWotsW0 y).isLt)]
  have hw1_cs : (hWotsW1 (carryShift l c y)).toNat = carryShiftW1 l (c / htCarryT0 l) (hWotsW1 y).toNat := by
    change (hWotsW1 (carryShiftFn l (c % htCarryT0 l) (c / htCarryT0 l) y)).toNat = _
    unfold carryShiftFn
    rw [hWotsW1_hwBuild, Nat.mod_eq_of_lt (carryShiftW1_lt72 (hWotsW1 y).isLt)]
  unfold decodeHWotsCarry
  rw [hw0_cs, hw1_cs]
  dsimp only
  by_cases h0 : (hWotsW0 y).toNat < htCarryT0 l * htW0 l
  · by_cases h1 : (hWotsW1 y).toNat < WOTS_HIT_K * htCarryT1 l * htW1 l
    · have h0' : carryShiftW0 l (c % htCarryT0 l) (hWotsW0 y).toNat < htCarryT0 l * htW0 l :=
        carryShiftW0_lt_cap h0
      have h1' : carryShiftW1 l (c / htCarryT0 l) (hWotsW1 y).toNat < WOTS_HIT_K * htCarryT1 l * htW1 l :=
        carryShiftW1_lt_cap h1
      rw [if_pos ⟨h0', h1'⟩, if_pos ⟨h0, h1⟩]
      have hm0 : carryShiftW0 l (c % htCarryT0 l) (hWotsW0 y).toNat % htW0 l = (hWotsW0 y).toNat % htW0 l := by
        unfold carryShiftW0; rw [if_pos h0, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hW0)]
      have hm1 : carryShiftW1 l (c / htCarryT0 l) (hWotsW1 y).toNat % htW1 l = (hWotsW1 y).toNat % htW1 l := by
        unfold carryShiftW1; rw [if_pos h1]; dsimp only
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hW1)]
      rw [hm0, hm1]
      cases unrankWotsCarry l ((hWotsW0 y).toNat % htW0 l) ((hWotsW1 y).toNat % htW1 l) with
      | none => simp
      | some v => dsimp only; split_ifs <;> simp
    · have h1' : ¬ carryShiftW1 l (c / htCarryT0 l) (hWotsW1 y).toNat < WOTS_HIT_K * htCarryT1 l * htW1 l := by
        unfold carryShiftW1; rw [if_neg h1]; exact h1
      rw [if_neg (fun h => h1' h.2), if_neg (fun h => h1 h.2)]
  · have h0' : ¬ carryShiftW0 l (c % htCarryT0 l) (hWotsW0 y).toNat < htCarryT0 l * htW0 l := by
      unfold carryShiftW0; rw [if_neg h0]; exact h0
    rw [if_neg (fun h => h0' h.1), if_neg (fun h => h0 h.1)]

theorem decodeHWotsCarry_isNone_carryShift_symm (l c : Nat) (y : BitVec 256) :
    (decodeHWotsCarry l ((carryShift l c).symm y) = none) ↔ (decodeHWotsCarry l y = none) := by
  have := decodeHWotsCarry_isNone_carryShift l c ((carryShift l c).symm y)
  simpa only [Equiv.apply_symm_apply] using this.symm

/-- Re-encode a carry-`0` 256-bit `H_wots` answer at layer `l` to decode to `v`, keeping its top `120` bits and
    its hit-multiplicity index `w1' / (T1 * W1) < 489`. -/
def reencodeWots (l : Nat) (y : BitVec 256) (v : ValidWots l) : BitVec 256 :=
  hwBuild (y.extractLsb' 136 120) (wotsEnc0 l v.1)
    (wotsEnc1 l v.1 + (htCarryT1 l * ((hWotsW1 y).toNat / (htCarryT1 l * htW1 l))) * htW1 l)

/-- Variant of `decodeHWots0 l` returning `Option (ValidWots l)`. -/
def decodeValidWots (l : Nat) (y : BitVec 256) : Option (ValidWots l) :=
  match h : decodeHWots0 l y with
  | none => none
  | some w => some ⟨w, decodeHWots0_validX h⟩

theorem decodeValidWots_eq_none_iff (l : Nat) (y : BitVec 256) :
    decodeValidWots l y = none ↔ decodeHWots0 l y = none := by
  unfold decodeValidWots
  split <;> simp_all

theorem decodeValidWots_eq_some_iff (l : Nat) (y : BitVec 256) (v : ValidWots l) :
    decodeValidWots l y = some v ↔ decodeHWots0 l y = some v.1 := by
  unfold decodeValidWots
  split
  · next h => simp [h]
  · next w h =>
    simp only [h, Option.some.injEq]
    exact ⟨fun hv => congrArg Subtype.val hv, fun hw => Subtype.ext hw⟩

private theorem hitIdx_lt {l : Nat} {y : BitVec 256} (hy : (decodeHWots0 l y).isSome = true) :
    (hWotsW1 y).toNat / (htCarryT1 l * htW1 l) < WOTS_HIT_K := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hy
  have h1 := ((decodeHWots0_some_iff l y v).mp hv).2.2.1
  rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos (htCarryT1_pos l) (htW1_pos l))]
  simpa [Nat.mul_assoc] using h1

theorem decodeValidWots_reencodeWots (l : Nat) (y : BitVec 256) (v v0 : ValidWots l)
    (hy : decodeValidWots l y = some v0) :
    decodeValidWots l (reencodeWots l y v) = some v := by
  rw [decodeValidWots_eq_some_iff]
  have hy' := (decodeValidWots_eq_some_iff l y v0).mp hy
  exact decodeHWots0_hwBuild l _ v.2 (hitIdx_lt (by rw [hy']; rfl))

/-- The accepted carry-`0` `H_wots` answers split as codeword × (multiplicity index `< 489` × top 120 bits). -/
noncomputable def wotsAcceptEquiv (l : Nat) :
    {a : BitVec 256 // (decodeValidWots l a).isSome = true} ≃ ValidWots l × (Fin WOTS_HIT_K × BitVec 120) where
  toFun a := (Option.get _ a.2, ⟨(hWotsW1 a.1).toNat / (htCarryT1 l * htW1 l), hitIdx_lt (by
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp a.2
      rw [(decodeValidWots_eq_some_iff l _ v).mp hv]; rfl)⟩, a.1.extractLsb' 136 120)
  invFun p := ⟨hwBuild p.2.2 (wotsEnc0 l p.1.1) (wotsEnc1 l p.1.1 + (htCarryT1 l * p.2.1.val) * htW1 l), by
      rw [show decodeValidWots l _ = some p.1 from
        (decodeValidWots_eq_some_iff l _ p.1).mpr (decodeHWots0_hwBuild l _ p.1.2 p.2.1.isLt)]; rfl⟩
  left_inv a := by
    obtain ⟨a, ha⟩ := a
    apply Subtype.ext
    dsimp only
    have hv := Option.some_get ha
    have hdec := (decodeValidWots_eq_some_iff l a _).mp hv.symm
    obtain ⟨_, h0, _, h2, h3⟩ := (decodeHWots0_some_iff l a _).mp hdec
    have hw1eq : wotsEnc1 l (Option.get _ ha).1 +
        (htCarryT1 l * ((hWotsW1 a).toNat / (htCarryT1 l * htW1 l))) * htW1 l = (hWotsW1 a).toNat := by
      have hdiv : (hWotsW1 a).toNat / (htCarryT1 l * htW1 l) = ((hWotsW1 a).toNat / htW1 l) / htCarryT1 l := by
        rw [Nat.mul_comm, Nat.div_div_eq_div_mul]
      rw [hdiv, ← h2]
      have hdm1 := Nat.div_add_mod ((hWotsW1 a).toNat / htW1 l) (htCarryT1 l)
      rw [h3, Nat.add_zero] at hdm1
      rw [hdm1, Nat.mul_comm, Nat.mod_add_div]
    rw [← h0, hw1eq]
    exact hwBuild_eta a
  right_inv p := by
    obtain ⟨⟨v, hv⟩, j, hi⟩ := p
    have hdec := decodeHWots0_hwBuild l hi hv j.isLt
    have h1 := wotsEnc1_lt hv.1
    have hc1 := wots_cap1 l
    have hW1 := htW1_pos l
    have hT1 := htCarryT1_pos l
    have hM1 : 0 < htCarryT1 l * htW1 l := Nat.mul_pos hT1 hW1
    have h1ltM : wotsEnc1 l v < htCarryT1 l * htW1 l := by
      have : 1 * htW1 l ≤ htCarryT1 l * htW1 l := Nat.mul_le_mul_right _ hT1
      omega
    have hlt1 : wotsEnc1 l v + (htCarryT1 l * j.val) * htW1 l < 2 ^ 72 := by
      have : (htCarryT1 l * j.val) * htW1 l + htCarryT1 l * htW1 l ≤ WOTS_HIT_K * htCarryT1 l * htW1 l := by
        have hstep : (j.val + 1) * (htCarryT1 l * htW1 l) ≤ WOTS_HIT_K * (htCarryT1 l * htW1 l) :=
          Nat.mul_le_mul_right _ j.isLt
        linarith
      omega
    dsimp only
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · apply Option.some_injective
      rw [Option.some_get]
      exact (decodeValidWots_eq_some_iff l _ ⟨v, hv⟩).mpr hdec
    · apply Fin.ext; dsimp only
      rw [hWotsW1_hwBuild, Nat.mod_eq_of_lt hlt1,
        show (htCarryT1 l * j.val) * htW1 l = (htCarryT1 l * htW1 l) * j.val by ring,
        Nat.add_mul_div_left _ _ hM1, Nat.div_eq_of_lt h1ltM, Nat.zero_add]
    · exact hi_hwBuild hi _ _

theorem patchWots_law (l : Nat) (M : Nat) :
    𝒮[sampleVec M >>= fun raw => sampleValidWots l >>= fun v =>
      pure (patchAt (decodeValidWots l) (reencodeWots l) M raw v)] =
    𝒮[sampleVec M] := by
  apply patchAt_law (decodeValidWots l) (reencodeWots l) (sampleValidWots l) (probFailure_sampleValidWots l)
  apply reencode_single_law (decodeValidWots l) (reencodeWots l) (sampleValidWots l)
    (probFailure_sampleValidWots l) _ (probOutput_sampleValidWots l) (wotsAcceptEquiv l)
  · intro a; exact (Option.some_get a.2).symm
  · intro y hy b
    rfl

/-! ### 3b. `Disclosed2899`: the upward-closed disclosure predicate at the 2,899 B labels -/

/-- Upward-closed disclosure set D+: the old signed-path disclosure, the public
root, and both height-8 top nodes, fixed before any H_MSG query or signing trial. -/
def Disclosed2899 (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits)) : Label → Prop
  | .inl (.bgs pos layer owner leaf) =>
      ∃ gd ∈ sd, gd.pos.toNat = pos.val ∧ openOwner gd layer = owner ∧ gd.leaves layer = leaf ∧
        (layerCw gd layer.val ⟨BGS_L, by decide⟩).val = bgsCap BGS_L
  | .inr (.bgsLeafChain pos layer owner leaf step) =>
      ∃ gd ∈ sd, gd.pos.toNat = pos.val ∧ openOwner gd layer = owner ∧
        ((gd.leaves layer = leaf ∧
          bgsCap BGS_L - (layerCw gd layer.val ⟨BGS_L, by decide⟩).val ≤ step.val + 1) ∨
         (layer.val + 1 = BGS_R ∧ step.val + 1 = bgsCap BGS_L ∧ siblingIdx (gd.leaves layer).val = leaf.val ∧
          (layerCw gd layer.val ⟨5, by decide⟩).val = bgsCap 5))
  | .inr (.bgsLeaf pos layer owner leaf) =>
      ∃ gd ∈ sd, gd.pos.toNat = pos.val ∧ openOwner gd layer = owner ∧
        (gd.leaves layer = leaf ∨
          (siblingIdx (gd.leaves layer).val = leaf.val ∧
            (layerCw gd layer.val ⟨5, by decide⟩).val = bgsCap 5))
  | .inr (.bgsEdgeChain pos layer owner depth nodeIdx step) =>
      ∃ gd ∈ sd, gd.pos.toNat = pos.val ∧ openOwner gd layer = owner ∧
        ((gd.leaves layer).val / 2 ^ (5 - depth.val) = nodeIdx.val ∨
         (siblingIdx ((gd.leaves layer).val / 2 ^ (5 - depth.val)) = nodeIdx.val ∧
           bgsCap depth.val - (layerCw gd layer.val ⟨depth.val, lt_trans depth.isLt (by decide)⟩).val ≤ step.val + 1))
  | .inr (.bgsNode pos layer owner depth nodeIdx) =>
      ∃ gd ∈ sd, gd.pos.toNat = pos.val ∧
        if depth.val = 0 then
          (openOwner gd layer = owner ∨
            (layer.val = 0 ∧ siblingIdx gd.uIdx.val = owner.val)) ∧
          nodeIdx.val = 0
        else
          openOwner gd layer = owner ∧
          ((gd.leaves layer).val / 2 ^ (BGS_L - depth.val) = nodeIdx.val ∨
            (siblingIdx ((gd.leaves layer).val / 2 ^ (BGS_L - depth.val)) = nodeIdx.val ∧
              (layerCw gd layer.val ⟨depth.val - 1, by have := depth.isLt; unfold BGS_L at *; omega⟩).val = bgsCap (depth.val - 1)))
  | .inr (.bgsMerkle pos h idx) =>
      ∃ gd ∈ sd, gd.pos.toNat = pos.val ∧
        (gd.uIdx.val / 2 ^ (h.val + 1) = idx.val ∨
         (h.val + 1 < BGS_U ∧ siblingIdx (gd.uIdx.val / 2 ^ (h.val + 1)) = idx.val))
  | .inl (.ht l tree leaf ci) =>
      ∃ ctr0 cw0, sw ⟨l, tree, leaf⟩ = some (ctr0, cw0) ∧
        htW l.val - 1 ≤ (cw0 ⟨ci.val, lt_of_lt_of_le ci.isLt (Codebook.htL_le_24 l.val)⟩).val
  | .inr (.htF l tree leaf ci step) =>
      ∃ ctr0 cw0, sw ⟨l, tree, leaf⟩ = some (ctr0, cw0) ∧
        htW l.val - 1 - (cw0 ⟨ci.val, lt_of_lt_of_le ci.isLt (Codebook.htL_le_24 l.val)⟩).val ≤ step.val + 1
  | .inr (.htLeaf l tree leaf) =>
      ∃ leaf' : Fin (2 ^ htHeight l.val), (sw ⟨l, tree, leaf'⟩).isSome ∧
        (leaf'.val = leaf.val ∨ siblingIdx leaf'.val = leaf.val)
  | .inr (.htH l tree h idx) =>
      (Site.htH l tree h idx = topRootSite ∨ (l.val = 3 ∧ h.val = 7)) ∨
      ∃ leaf' : Fin (2 ^ htHeight l.val), (sw ⟨l, tree, leaf'⟩).isSome ∧
        (leaf'.val / 2 ^ (h.val + 1) = idx.val ∨
         (h.val + 1 < htHeight l.val ∧ siblingIdx (leaf'.val / 2 ^ (h.val + 1)) = idx.val))


/-! ### 4. The pair-site lemma -/

/-- The pair-pending site kinds of the per-tag table (`bgsNode`, `bgsMerkle`, `htLeaf`, `htH`). -/
def PairSite : Site → Prop
  | .bgsNode .. => True
  | .bgsMerkle .. => True
  | .htLeaf .. => True
  | .htH .. => True
  | _ => False

private theorem sib_pair_iff (i x : Nat) :
    (x = 2 * i ∨ siblingIdx x = 2 * i) ↔ (x = 2 * i + 1 ∨ siblingIdx x = 2 * i + 1) := by
  unfold siblingIdx; split_ifs <;> omega

theorem htW_gt_one' (l : Nat) : 1 < htW l := by
  rcases l with _ | _ | _ | _ | n <;> simp [htW]

private theorem htChainLabel_top_eq (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
    (leaf : Fin (2 ^ htHeight l.val)) (c : Fin (htL l.val)) :
    htChainLabel l tree leaf c (htW l.val - 1) le_rfl =
      .inr (.htF l tree leaf c ⟨htW l.val - 2, by have := htW_gt_one' l.val; omega⟩) := by
  have h2 : 1 < htW l.val := htW_gt_one' l.val
  have hfn : ∀ st (hst : st ≤ htW l.val - 1) (k : Nat) (hk : k < htW l.val - 1), st = k + 1 →
      htChainLabel l tree leaf c st hst = .inr (.htF l tree leaf c ⟨k, hk⟩) := by
    rintro st hst k hk rfl; rfl
  exact hfn _ _ _ _ (by omega)

/-- **Pair-site lemma (all-or-none form)**: under `Disclosed2899`, the parents of a `bgsNode`, `bgsMerkle`,
    `htLeaf` or `htH` site are either all disclosed or all undisclosed. -/
theorem pair_site_all_or_none (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits))
    (hsw : ∀ w : WotsLeaf, (sw w).isSome → w.leaf.val < htN w.l.val)
    (s : Site) (hs : PairSite s) :
    (∀ u ∈ parents s, Disclosed2899 sd sw u) ∨ (∀ u ∈ parents s, ¬ Disclosed2899 sd sw u) := by
  cases s with
  | bgsNode pos layer owner depth idx =>
    have hcap := bgsCap_pos depth.val
    have key : Disclosed2899 sd sw (.inr (.bgsEdgeChain pos layer owner depth ⟨2 * idx.val, by
          have := idx.isLt; (try simp only [Fin.val_mk, Nat.sub_zero] at this); rw [pow_succ]; omega⟩ ⟨bgsCap depth.val - 1, by omega⟩)) ↔
        Disclosed2899 sd sw (.inr (.bgsEdgeChain pos layer owner depth ⟨2 * idx.val + 1, by
          have := idx.isLt; (try simp only [Fin.val_mk, Nat.sub_zero] at this); rw [pow_succ]; omega⟩ ⟨bgsCap depth.val - 1, by omega⟩)) := by
      simp only [Disclosed2899]
      constructor
      · rintro ⟨gd, hm, hp, ho, hx⟩
        refine ⟨gd, hm, hp, ho, ?_⟩
        have hx' : ((gd.leaves layer).val / 2 ^ (5 - depth.val) = 2 * idx.val ∨
            siblingIdx ((gd.leaves layer).val / 2 ^ (5 - depth.val)) = 2 * idx.val) := by
          rcases hx with h | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
        rcases (sib_pair_iff idx.val _).mp hx' with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, by omega⟩
      · rintro ⟨gd, hm, hp, ho, hx⟩
        refine ⟨gd, hm, hp, ho, ?_⟩
        have hx' : ((gd.leaves layer).val / 2 ^ (5 - depth.val) = 2 * idx.val + 1 ∨
            siblingIdx ((gd.leaves layer).val / 2 ^ (5 - depth.val)) = 2 * idx.val + 1) := by
          rcases hx with h | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
        rcases (sib_pair_iff idx.val _).mpr hx' with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, by omega⟩
    by_cases hD : Disclosed2899 sd sw (.inr (.bgsEdgeChain pos layer owner depth ⟨2 * idx.val, by
          have := idx.isLt; (try simp only [Fin.val_mk, Nat.sub_zero] at this); rw [pow_succ]; omega⟩ ⟨bgsCap depth.val - 1, by omega⟩))
    · left; intro u hu
      simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact hD
      · exact key.mp hD
    · right; intro u hu
      simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact hD
      · exact fun h => hD (key.mpr h)
  | bgsMerkle pos h idx =>
    rcases h with ⟨_ | k, hk⟩
    · have key : Disclosed2899 sd sw (.inr (bgsOwnerRootSite pos ⟨0, by decide⟩ ⟨2 * idx.val, by
            have := idx.isLt; (try simp only [Fin.val_mk, Nat.sub_zero] at this); simp only [BGS_T]; simp only [BGS_U] at this; omega⟩)) ↔
          Disclosed2899 sd sw (.inr (bgsOwnerRootSite pos ⟨0, by decide⟩ ⟨2 * idx.val + 1, by
            have := idx.isLt; (try simp only [Fin.val_mk, Nat.sub_zero] at this); simp only [BGS_T]; simp only [BGS_U] at this; omega⟩)) := by
        simp only [bgsOwnerRootSite, Disclosed2899, ↓reduceIte, and_true]
        constructor
        · rintro ⟨gd, hm, hp, hx⟩
          refine ⟨gd, hm, hp, ?_⟩
          have hx' : ((openOwner gd ⟨0, by decide⟩).val = 2 * idx.val ∨ siblingIdx (openOwner gd ⟨0, by decide⟩).val =
              2 * idx.val) := by
            rcases hx with h | ⟨_, h⟩
            · exact Or.inl (congrArg Fin.val h)
            · right; simpa [openOwner] using h
          rcases (sib_pair_iff idx.val _).mp hx' with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr ⟨trivial, by simpa [openOwner] using h⟩
        · rintro ⟨gd, hm, hp, hx⟩
          refine ⟨gd, hm, hp, ?_⟩
          have hx' : ((openOwner gd ⟨0, by decide⟩).val = 2 * idx.val + 1 ∨
              siblingIdx (openOwner gd ⟨0, by decide⟩).val = 2 * idx.val + 1) := by
            rcases hx with h | ⟨_, h⟩
            · exact Or.inl (congrArg Fin.val h)
            · right; simpa [openOwner] using h
          rcases (sib_pair_iff idx.val _).mpr hx' with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr ⟨trivial, by simpa [openOwner] using h⟩
      by_cases hD : Disclosed2899 sd sw (.inr (bgsOwnerRootSite pos ⟨0, by decide⟩ ⟨2 * idx.val, by
            have := idx.isLt; (try simp only [Fin.val_mk, Nat.sub_zero] at this); simp only [BGS_T]; simp only [BGS_U] at this; omega⟩))
      · left; intro u hu
        simp only [parents, bgsMerkleSite, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact hD
        · exact key.mp hD
      · right; intro u hu
        simp only [parents, bgsMerkleSite, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact hD
        · exact fun h => hD (key.mpr h)
    · have hkU : k + 1 < BGS_U := hk
      have hidx2 : 2 * idx.val + 1 < 2 ^ (BGS_U - 1 - k) := by
        have := idx.isLt; (try simp only [Fin.val_mk] at this)
        have hp : 2 ^ (BGS_U - 1 - k) = 2 * 2 ^ (BGS_U - 1 - (k + 1)) := by
          rw [show BGS_U - 1 - k = (BGS_U - 1 - (k + 1)) + 1 by omega, pow_succ, Nat.mul_comm]
        omega
      have key : Disclosed2899 sd sw (.inr (.bgsMerkle pos ⟨k, by omega⟩ ⟨2 * idx.val, Nat.lt_of_succ_lt hidx2⟩)) ↔
          Disclosed2899 sd sw (.inr (.bgsMerkle pos ⟨k, by omega⟩ ⟨2 * idx.val + 1, hidx2⟩)) := by
        simp only [Disclosed2899]
        constructor
        · rintro ⟨gd, hm, hp, hx⟩
          refine ⟨gd, hm, hp, ?_⟩
          have hx' : (gd.uIdx.val / 2 ^ (k + 1) = 2 * idx.val ∨
              siblingIdx (gd.uIdx.val / 2 ^ (k + 1)) = 2 * idx.val) := by
            rcases hx with h | ⟨_, h⟩ <;> [exact Or.inl h; exact Or.inr h]
          rcases (sib_pair_iff idx.val _).mp hx' with h | h
          · exact Or.inl h
          · exact Or.inr ⟨hkU, h⟩
        · rintro ⟨gd, hm, hp, hx⟩
          refine ⟨gd, hm, hp, ?_⟩
          have hx' : (gd.uIdx.val / 2 ^ (k + 1) = 2 * idx.val + 1 ∨
              siblingIdx (gd.uIdx.val / 2 ^ (k + 1)) = 2 * idx.val + 1) := by
            rcases hx with h | ⟨_, h⟩ <;> [exact Or.inl h; exact Or.inr h]
          rcases (sib_pair_iff idx.val _).mpr hx' with h | h
          · exact Or.inl h
          · exact Or.inr ⟨hkU, h⟩
      by_cases hD : Disclosed2899 sd sw (.inr (.bgsMerkle pos ⟨k, by omega⟩ ⟨2 * idx.val, Nat.lt_of_succ_lt hidx2⟩))
      · left; intro u hu
        simp only [parents, bgsMerkleSite, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact hD
        · exact key.mp hD
      · right; intro u hu
        simp only [parents, bgsMerkleSite, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact hD
        · exact fun h => hD (key.mpr h)
  | htLeaf l tree leaf =>
    have h2 : 1 < htW l.val := htW_gt_one' l.val
    have hiff : ∀ c : Fin (htL l.val), Disclosed2899 sd sw (htChainLabel l tree leaf c (htW l.val - 1) le_rfl) ↔
        (sw ⟨l, tree, leaf⟩).isSome := by
      intro c
      rw [htChainLabel_top_eq]
      simp only [Disclosed2899]
      constructor
      · rintro ⟨ctr0, cw0, hs, _⟩; rw [hs]; rfl
      · intro hs
        obtain ⟨⟨ctr0, cw0⟩, hp⟩ := Option.isSome_iff_exists.mp hs
        exact ⟨ctr0, cw0, hp, by show htW l.val - 1 - _ ≤ htW l.val - 2 + 1; omega⟩
    by_cases hpres : leaf.val < htN l.val
    · by_cases hS : (sw ⟨l, tree, leaf⟩).isSome
      · left; intro u hu
        rw [parents_htLeaf_present l tree leaf hpres, List.mem_map] at hu
        obtain ⟨c, _, rfl⟩ := hu
        exact (hiff c).mpr hS
      · right; intro u hu
        rw [parents_htLeaf_present l tree leaf hpres, List.mem_map] at hu
        obtain ⟨c, _, rfl⟩ := hu
        exact fun h => hS ((hiff c).mp h)
    · -- EXT-PAD secret pad leaf: its two PRF seeds are never disclosed (no signature opens a pad leaf)
      right; intro u hu
      have hnone : sw ⟨l, tree, leaf⟩ = none := by
        cases hw : sw ⟨l, tree, leaf⟩ with
        | none => rfl
        | some _ => exact absurd (hsw ⟨l, tree, leaf⟩ (by simp [hw])) hpres
      rw [parents_htLeaf_pad l tree leaf hpres] at hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> simp [Disclosed2899, hnone]
  | htH l tree h idx =>
    rcases h with ⟨_ | k, hk⟩
    · have key : Disclosed2899 sd sw (.inr (.htLeaf l tree ⟨2 * idx.val, by
            have := idx.isLt; simp only [Fin.val_mk, Nat.sub_zero] at this
            have hp : 2 ^ htHeight l.val = 2 * 2 ^ (htHeight l.val - 1) := by
              rw [← pow_succ']; congr 1; have := htHeight_pos l.val; omega
            omega⟩)) ↔
          Disclosed2899 sd sw (.inr (.htLeaf l tree ⟨2 * idx.val + 1, by
            have := idx.isLt; simp only [Fin.val_mk, Nat.sub_zero] at this
            have hp : 2 ^ htHeight l.val = 2 * 2 ^ (htHeight l.val - 1) := by
              rw [← pow_succ']; congr 1; have := htHeight_pos l.val; omega
            omega⟩)) := by
        simp only [Disclosed2899]
        constructor
        · rintro ⟨lf, hs, hx⟩
          refine ⟨lf, hs, ?_⟩
          exact (sib_pair_iff idx.val _).mp hx
        · rintro ⟨lf, hs, hx⟩
          refine ⟨lf, hs, ?_⟩
          exact (sib_pair_iff idx.val _).mpr hx
      by_cases hD : Disclosed2899 sd sw (.inr (.htLeaf l tree ⟨2 * idx.val, by
            have := idx.isLt; simp only [Fin.val_mk, Nat.sub_zero] at this
            have hp : 2 ^ htHeight l.val = 2 * 2 ^ (htHeight l.val - 1) := by
              rw [← pow_succ']; congr 1; have := htHeight_pos l.val; omega
            omega⟩))
      · left; intro u hu
        simp only [parents, htTreeLabel, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact hD
        · exact key.mp hD
      · right; intro u hu
        simp only [parents, htTreeLabel, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact hD
        · exact fun h => hD (key.mpr h)
    · have hkH : k + 1 < htHeight l.val := hk
      have hidx2 : 2 * idx.val + 1 < 2 ^ (htHeight l.val - 1 - k) := by
        have := idx.isLt; (try simp only [Fin.val_mk] at this)
        have hp : 2 ^ (htHeight l.val - 1 - k) = 2 * 2 ^ (htHeight l.val - 1 - (k + 1)) := by
          rw [show htHeight l.val - 1 - k = (htHeight l.val - 1 - (k + 1)) + 1 by omega, pow_succ, Nat.mul_comm]
        omega
      have hneTop : ∀ j (hj : j < 2 ^ (htHeight l.val - 1 - k)),
          Site.htH l tree ⟨k, by omega⟩ ⟨j, hj⟩ ≠ topRootSite := by
        intro j hj
        have := htTreeLabel_ne_top l tree (k + 1) j (by omega)
          (by rwa [show htHeight l.val - (k + 1) = htHeight l.val - 1 - k by omega]) hkH
        exact this
      have key : Disclosed2899 sd sw (.inr (.htH l tree ⟨k, by omega⟩ ⟨2 * idx.val, Nat.lt_of_succ_lt hidx2⟩)) ↔
          Disclosed2899 sd sw (.inr (.htH l tree ⟨k, by omega⟩ ⟨2 * idx.val + 1, hidx2⟩)) := by
        by_cases hc : l.val = 3 ∧ k = 7
        · simp [Disclosed2899, hc.1, hc.2]
        simp only [Disclosed2899, Fin.val_mk, hc, or_false]
        constructor
        · rintro (htop | ⟨lf, hs, hx⟩)
          · exact absurd htop (hneTop _ _)
          · refine Or.inr ⟨lf, hs, ?_⟩
            have hx' : (lf.val / 2 ^ (k + 1) = 2 * idx.val ∨ siblingIdx (lf.val / 2 ^ (k + 1)) = 2 * idx.val) := by
              rcases hx with h | ⟨_, h⟩ <;> [exact Or.inl h; exact Or.inr h]
            rcases (sib_pair_iff idx.val _).mp hx' with h | h
            · exact Or.inl h
            · exact Or.inr ⟨hkH, h⟩
        · rintro (htop | ⟨lf, hs, hx⟩)
          · exact absurd htop (hneTop _ _)
          · refine Or.inr ⟨lf, hs, ?_⟩
            have hx' : (lf.val / 2 ^ (k + 1) = 2 * idx.val + 1 ∨
                siblingIdx (lf.val / 2 ^ (k + 1)) = 2 * idx.val + 1) := by
              rcases hx with h | ⟨_, h⟩ <;> [exact Or.inl h; exact Or.inr h]
            rcases (sib_pair_iff idx.val _).mpr hx' with h | h
            · exact Or.inl h
            · exact Or.inr ⟨hkH, h⟩
      by_cases hD : Disclosed2899 sd sw (.inr (.htH l tree ⟨k, by omega⟩ ⟨2 * idx.val, Nat.lt_of_succ_lt hidx2⟩))
      · left; intro u hu
        simp only [parents, htTreeLabel, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact hD
        · exact key.mp hD
      · right; intro u hu
        simp only [parents, htTreeLabel, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact hD
        · exact fun h => hD (key.mpr h)
  | _ => exact absurd hs (by simp [PairSite])

/-- Every pair site has at least two parents (`htLeaf`: `htL l ≥ 20`). -/
theorem pair_site_parents_ge_two (s : Site) (hs : PairSite s) : 2 ≤ (parents s).length := by
  cases s with
  | htLeaf l _ leaf =>
    rw [parents_length_htLeaf]; unfold htLeafArity; split_ifs
    · rcases l with ⟨_ | _ | _ | _ | n, hl⟩ <;> simp [htL] <;> omega
    · exact le_rfl
  | bgsNode => simp
  | bgsMerkle => simp
  | htH => simp
  | _ => exact absurd hs (by simp [PairSite])

open Classical in
/-- **Pair-site lemma** (`EXT8_CIRCUIT_2899.md`): under `Disclosed2899`, the number of undisclosed parents of
    a `bgsNode`, `bgsMerkle`, `htLeaf` or `htH` site is never exactly `1`. -/
theorem pair_site_undisclosed_ne_one (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits))
    (hsw : ∀ w : WotsLeaf, (sw w).isSome → w.leaf.val < htN w.l.val)
    (s : Site) (hs : PairSite s) :
    ((parents s).filter (fun u => ¬ Disclosed2899 sd sw u)).length ≠ 1 := by
  rcases pair_site_all_or_none sd sw hsw s hs with hall | hnone
  · rw [List.filter_eq_nil_iff.mpr (fun u hu => by simpa using hall u hu)]; simp
  · rw [List.filter_eq_self.mpr (fun u hu => by simpa using hnone u hu)]
    have := pair_site_parents_ge_two s hs; omega

end ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899

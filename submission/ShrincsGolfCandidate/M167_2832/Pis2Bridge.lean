import ShrincsGolfCandidate.M167_2832.Pis2Hop
import ShrincsGolfCandidate.M167_2832.Pis2Sampler

/-!
# PIS-2 (WP4): coefficient-table sampler and its law bridge (`Pis2Bridge.lean`)

The real PIS scheme draws, per non-pad WOTS leaf, two PRF answers = 4 coefficients; its chain starts
are `F.start coef c`. `sampleFullSecretsCoef F D` is the planted-table sampler of that shape
(D7's overlay law plants the coefficients as PRF answers). D1 was proved for the completed sampler
`sampleFullSecretsPIS F D`; `sampleFullSecretsCoef_eq_PIS` shows the two samplers have the same law,
leaf by leaf, from the 4-wise bijection (`F.fourWise`), so D1 holds for the coefficient sampler too
(`detached_finalBadOSafe_le_coef`).

Contest entry #612; `TwoTier.StrongFacts` is what the proof needs from the tables.
-/

namespace ShrincsGolfCandidate.M167_2832.Pis2

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Budgets (M167Sizes tableDraw extend idealProgram)
open ShrincsGolfCandidate.M167_2832.SecTransfer
open ShrincsGolfCandidate.M167_2832.SecCircuit hiding M_WOTS htSearchCap htSearchCap_le htSearchCap_M_WOTS M_WOTS_le_pow24
open ShrincsGolfCandidate.M167_2832.SecFrame
open ShrincsGolfCandidate.M167_2832.SecDisclosed
open ShrincsGolfCandidate.M167_2832.SecPatch
open ShrincsGolfCandidate.M167_2832.SecOverlay
open ShrincsGolfCandidate.M167_2832.SecDetached
open ShrincsGolfCandidate.M167_2832.SecProjO2
open ShrincsGolfCandidate.M167_2832.MaxFormClosure (cMax)
open scoped BigOperators ENNReal

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
set_option autoImplicit false
set_option linter.constructorNameAsVariable false

attribute [local irreducible] allDomain M_WOTS

/-! ### 1-2. `uniform_fin4_eq`, `update4`, `sampleFn_update4_absorb`: see `Pis2Sampler`. -/

/-! ### 3. Coefficient-table starts and the partial table -/

variable (F : PisFamily)

-- `seedLeaf?`, `pisLeafList`, `mem_pisLeafList`: see `Pis2Sampler`.

/-- Coefficient-table starts: non-pad leaves `F.start (coef w)`; every other seed from `iid`. -/
noncomputable def coefSv (coef : WotsLeaf → Fin 4 → BitVec 128) (iid : Seed → BitVec 128) :
    Seed → BitVec 128
  | .bgs11 pos ow lf => iid (.bgs11 pos ow lf)
  | .ht l tr lf ci =>
      if lf.val < htN l.val then F.start (coef ⟨l, tr, lf⟩) (chainPt l.val ci)
      else iid (.ht l tr lf ci)

/-- Leaves in `ws` from `coef`; other non-pad leaves completed from `iid`. -/
noncomputable def partialSv (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (ws : List WotsLeaf)
    (coef : WotsLeaf → Fin 4 → BitVec 128) (iid : Seed → BitVec 128) : Seed → BitVec 128
  | .bgs11 pos ow lf => iid (.bgs11 pos ow lf)
  | .ht l tr lf ci =>
      if lf.val < htN l.val then
        (if (⟨l, tr, lf⟩ : WotsLeaf) ∈ ws then F.start (coef ⟨l, tr, lf⟩) (chainPt l.val ci)
         else completeSv F wotsRaw iid (.ht l tr lf ci))
      else iid (.ht l tr lf ci)

theorem partialSv_nil (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (coef : WotsLeaf → Fin 4 → BitVec 128) (iid : Seed → BitVec 128) :
    partialSv F wotsRaw [] coef iid = completeSv F wotsRaw iid := by
  funext s
  cases s with
  | bgs11 => rfl
  | ht l tr lf ci =>
    simp only [partialSv, List.not_mem_nil, ↓reduceIte]
    split_ifs with h
    · rfl
    · simp only [completeSv, h, ↓reduceIte]

theorem partialSv_all (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (ws : List WotsLeaf)
    (hall : ∀ w : WotsLeaf, w ∈ ws) (coef : WotsLeaf → Fin 4 → BitVec 128) (iid : Seed → BitVec 128) :
    partialSv F wotsRaw ws coef iid = coefSv F coef iid := by
  funext s
  cases s with
  | bgs11 => rfl
  | ht l tr lf ci => simp only [partialSv, coefSv, hall, ↓reduceIte]

/-- The 4 primary start cells of a leaf. -/
noncomputable def cellsW (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (w : WotsLeaf) : Fin 4 → Seed :=
  fun i => .ht w.l w.tree w.leaf (primW wotsRaw w i)

theorem cellsW_injective (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (w : WotsLeaf) :
    Function.Injective (cellsW wotsRaw w) := by
  intro i j h
  simp only [cellsW, Seed.ht.injEq, heq_eq_eq, true_and] at h
  exact prim_injective _ _ h

theorem update4_apply_of_leaf_ne (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (w : WotsLeaf)
    (f : Seed → BitVec 128) (vals : Fin 4 → BitVec 128) {l : Fin D_LAYERS}
    {tr : Fin (2 ^ htTreeBits l.val)} {lf : Fin (2 ^ htHeight l.val)} (ci : Fin (htL l.val))
    (hne : (⟨l, tr, lf⟩ : WotsLeaf) ≠ w) :
    update4 f (cellsW wotsRaw w) vals (.ht l tr lf ci) = f (.ht l tr lf ci) := by
  have h : ∀ i, (Seed.ht l tr lf ci) ≠ cellsW wotsRaw w i := by
    intro i hc
    apply hne
    have := leaf_eq_of_ht_eq hc
    rw [this]
  simp only [update4]
  rw [Function.update_of_ne (h 3), Function.update_of_ne (h 2), Function.update_of_ne (h 1),
    Function.update_of_ne (h 0)]

theorem update4_apply_bgs (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (w : WotsLeaf)
    (f : Seed → BitVec 128) (vals : Fin 4 → BitVec 128) (pos : Fin (2 ^ H_TOTAL)) (ow : Fin 256)
    (lf : Fin 4) :
    update4 f (cellsW wotsRaw w) vals (.bgs11 pos ow lf) = f (.bgs11 pos ow lf) := by
  have h : ∀ i, (Seed.bgs11 pos ow lf) ≠ cellsW wotsRaw w i := fun i hc => by cases hc
  simp only [update4]
  rw [Function.update_of_ne (h 3), Function.update_of_ne (h 2), Function.update_of_ne (h 1),
    Function.update_of_ne (h 0)]

/-- Completion at leaf `v` reads only the starts of leaf `v`. -/
theorem completeSv_update4_of_ne (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (w : WotsLeaf)
    (f : Seed → BitVec 128) (vals : Fin 4 → BitVec 128) {l : Fin D_LAYERS}
    {tr : Fin (2 ^ htTreeBits l.val)} {lf : Fin (2 ^ htHeight l.val)} (ci : Fin (htL l.val))
    (hne : (⟨l, tr, lf⟩ : WotsLeaf) ≠ w) :
    completeSv F wotsRaw (update4 f (cellsW wotsRaw w) vals) (.ht l tr lf ci) =
      completeSv F wotsRaw f (.ht l tr lf ci) := by
  simp only [completeSv]
  split_ifs with h
  · congr 2
    funext i
    exact update4_apply_of_leaf_ne wotsRaw w f vals _ hne
  · exact update4_apply_of_leaf_ne wotsRaw w f vals ci hne

theorem interp_start (x : Fin 4 → Fin 22) (hx : Function.Injective x) (c : Fin 4 → BitVec 128) :
    interp F x hx (fun i => F.start c (x i)) = c :=
  (Equiv.ofBijective _ (F.fourWise x hx)).symm_apply_apply c

/-- One leaf step: putting leaf `w` on its own coefficients = resampling its 4 primary cells. -/
theorem partialSv_cons (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (w : WotsLeaf)
    (hw : w.leaf.val < htN w.l.val) (ws : List WotsLeaf) (hnot : w ∉ ws)
    (coef : WotsLeaf → Fin 4 → BitVec 128) (c : Fin 4 → BitVec 128) (iid : Seed → BitVec 128) :
    partialSv F wotsRaw (w :: ws) (Function.update coef w c) iid =
      partialSv F wotsRaw ws coef (update4 iid (cellsW wotsRaw w) (fun i => F.start c (primC wotsRaw w i))) := by
  funext s
  cases s with
  | bgs11 pos ow lf =>
    simp only [partialSv]
    rw [update4_apply_bgs]
  | ht l tr lf ci =>
    by_cases hv : (⟨l, tr, lf⟩ : WotsLeaf) = w
    · subst hv
      simp only [partialSv, hw, ↓reduceIte, List.mem_cons, true_or, Function.update_self, hnot]
      simp only [completeSv, hw, ↓reduceIte]
      congr 1
      have hcell : (fun i => update4 iid (cellsW wotsRaw ⟨l, tr, lf⟩)
          (fun i => F.start c (primC wotsRaw ⟨l, tr, lf⟩ i)) (Seed.ht l tr lf (primW wotsRaw ⟨l, tr, lf⟩ i))) =
          (fun i => F.start c (primC wotsRaw ⟨l, tr, lf⟩ i)) := by
        funext i
        exact update4_apply_cell iid (cellsW wotsRaw ⟨l, tr, lf⟩) (cellsW_injective wotsRaw _) _ i
      rw [hcell, interp_start]
    · simp only [partialSv]
      split_ifs with hlf h1 h2 h2
      · rw [Function.update_of_ne hv]
      · exact absurd ((List.mem_cons.mp h1).resolve_left hv) h2
      · exact absurd (List.mem_cons_of_mem w h2) h1
      · exact (completeSv_update4_of_ne F wotsRaw w iid _ ci hv).symm
      · exact (update4_apply_of_leaf_ne wotsRaw w iid _ ci hv).symm

/-- A pad leaf's coefficients are never read. -/
theorem partialSv_cons_pad (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (w : WotsLeaf)
    (hw : ¬ w.leaf.val < htN w.l.val) (ws : List WotsLeaf)
    (coef : WotsLeaf → Fin 4 → BitVec 128) (c : Fin 4 → BitVec 128) (iid : Seed → BitVec 128) :
    partialSv F wotsRaw (w :: ws) (Function.update coef w c) iid = partialSv F wotsRaw ws coef iid := by
  funext s
  cases s with
  | bgs11 => rfl
  | ht l tr lf ci =>
    simp only [partialSv]
    split_ifs with hlf h1 h2 h2
    · have hv : (⟨l, tr, lf⟩ : WotsLeaf) ≠ w := by
        intro hv; subst hv; exact hw hlf
      rw [Function.update_of_ne hv]
    · have hv : (⟨l, tr, lf⟩ : WotsLeaf) ≠ w := by
        intro hv; subst hv; exact hw hlf
      exact absurd ((List.mem_cons.mp h1).resolve_left hv) h2
    · exact absurd (List.mem_cons_of_mem w h2) h1
    · rfl
    · rfl

/-! ### 4. The law bridge -/

theorem partial_law (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (D : Finset Query)
    (hSeed : ∀ s : Seed, s ∈ domSeed D) :
    ∀ ws : List WotsLeaf, ws.Nodup →
      𝒮[sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun iid =>
          sampleFn ws (fun _ => 0) ($ᵗ (Fin 4 → BitVec 128)) >>= fun coef =>
            (pure (partialSv F wotsRaw ws coef iid) : ProbComp (Seed → BitVec 128))] =
        𝒮[sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun iid =>
          (pure (completeSv F wotsRaw iid) : ProbComp (Seed → BitVec 128))] := by
  intro ws
  induction ws with
  | nil =>
    intro _
    simp only [sampleFn, pure_bind, partialSv_nil]
  | cons w ws ih =>
    intro hnd
    rw [List.nodup_cons] at hnd
    obtain ⟨hnot, hndws⟩ := hnd
    have hmem : ∀ i, cellsW wotsRaw w i ∈ listSeed D := fun i => (mem_listSeed D _).mpr (hSeed _)
    simp only [sampleFn, bind_assoc, pure_bind]
    have hU4 : Pr[⊥ | ($ᵗ (Fin 4 → BitVec 128) : ProbComp (Fin 4 → BitVec 128))] = 0 :=
      probFailure_uniformSample _
    by_cases hw : w.leaf.val < htN w.l.val
    · simp_rw [partialSv_cons F wotsRaw w hw ws hnot]
      set φ : (Fin 4 → BitVec 128) → (Fin 4 → BitVec 128) := fun c i => F.start c (primC wotsRaw w i)
        with hφdef
      have hφ : Function.Bijective φ := F.fourWise (primC wotsRaw w) (primC_injective wotsRaw w)
      -- (1) reorder (iid, c, coef) ↦ (coef, iid, c)
      have hre : 𝒮[sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun iid =>
          ($ᵗ (Fin 4 → BitVec 128)) >>= fun c =>
          sampleFn ws (fun _ => 0) ($ᵗ (Fin 4 → BitVec 128)) >>= fun coef =>
          (pure (partialSv F wotsRaw ws coef (update4 iid (cellsW wotsRaw w) (φ c))) :
            ProbComp (Seed → BitVec 128))] =
          𝒮[sampleFn ws (fun _ => 0) ($ᵗ (Fin 4 → BitVec 128)) >>= fun coef =>
          sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun iid =>
          ($ᵗ (Fin 4 → BitVec 128)) >>= fun c =>
          (pure (partialSv F wotsRaw ws coef (update4 iid (cellsW wotsRaw w) (φ c))) :
            ProbComp (Seed → BitVec 128))] := by
        trans 𝒮[sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun iid =>
            sampleFn ws (fun _ => 0) ($ᵗ (Fin 4 → BitVec 128)) >>= fun coef =>
            ($ᵗ (Fin 4 → BitVec 128)) >>= fun c =>
            (pure (partialSv F wotsRaw ws coef (update4 iid (cellsW wotsRaw w) (φ c))) :
              ProbComp (Seed → BitVec 128))]
        · apply evalSPMF_bind_congr'; intro iid
          exact evalSPMF_bind_bind_swap _ _ _
        · exact evalSPMF_bind_bind_swap _ _ _
      rw [hre]
      -- (2)+(3) for each coef: drop φ, then absorb the 4 cells
      have hin : ∀ coef : WotsLeaf → Fin 4 → BitVec 128,
          𝒮[sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun iid =>
            ($ᵗ (Fin 4 → BitVec 128)) >>= fun c =>
            (pure (partialSv F wotsRaw ws coef (update4 iid (cellsW wotsRaw w) (φ c))) :
              ProbComp (Seed → BitVec 128))] =
          𝒮[sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun iid =>
            (pure (partialSv F wotsRaw ws coef iid) : ProbComp (Seed → BitVec 128))] := by
        intro coef
        have hdrop : ∀ iid : Seed → BitVec 128,
            𝒮[($ᵗ (Fin 4 → BitVec 128)) >>= fun c =>
              (pure (partialSv F wotsRaw ws coef (update4 iid (cellsW wotsRaw w) (φ c))) :
                ProbComp (Seed → BitVec 128))] =
            𝒮[($ᵗ (Fin 4 → BitVec 128)) >>= fun c =>
              (pure (partialSv F wotsRaw ws coef (update4 iid (cellsW wotsRaw w) c)) :
                ProbComp (Seed → BitVec 128))] := by
          intro iid
          have hmap := evalSPMF_bind_left (evalSPMF_map_bijective_uniform_cross (Fin 4 → BitVec 128) φ hφ)
            (fun c => (pure (partialSv F wotsRaw ws coef (update4 iid (cellsW wotsRaw w) c)) :
              ProbComp (Seed → BitVec 128)))
          simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp] at hmap
          exact hmap
        rw [evalSPMF_bind_congr' _ hdrop]
        exact sampleFn_update4_absorb (listSeed D) (listSeed_nodup D) 0 (cellsW wotsRaw w) hmem
          (fun iid => (pure (partialSv F wotsRaw ws coef iid) : ProbComp (Seed → BitVec 128)))
      rw [evalSPMF_bind_congr' _ hin, evalSPMF_bind_bind_swap]
      exact ih hndws
    · simp_rw [partialSv_cons_pad F wotsRaw w hw ws]
      have hconst : ∀ iid : Seed → BitVec 128,
          𝒮[($ᵗ (Fin 4 → BitVec 128)) >>= fun _ =>
            sampleFn ws (fun _ => 0) ($ᵗ (Fin 4 → BitVec 128)) >>= fun coef =>
            (pure (partialSv F wotsRaw ws coef iid) : ProbComp (Seed → BitVec 128))] =
          𝒮[sampleFn ws (fun _ => 0) ($ᵗ (Fin 4 → BitVec 128)) >>= fun coef =>
            (pure (partialSv F wotsRaw ws coef iid) : ProbComp (Seed → BitVec 128))] :=
        fun iid => evalSPMF_bind_const_of_probFailure_zero _ hU4 _
      rw [evalSPMF_bind_congr' _ hconst]
      exact ih hndws

/-- **Coefficient-table PIS sampler**: one uniform coefficient vector per WOTS leaf (non-pad leaves'
starts are `F.start coef c`), all other cells as in `sampleFullSecretsForSk`. -/
noncomputable def sampleFullSecretsCoefForSk (D : Finset Query) (sk : SecretKey) :
    ProbComp (FullSecrets M_FTS M_WOTS) := do
  let iid ← sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))
  let coef ← sampleFn (pisLeafList D) (fun _ => 0) ($ᵗ (Fin 4 → BitVec 128))
  let av ← sampleFn (listSite D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  let mv ← sampleFn (listMid D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  let prfMsg ← sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  let wotsRaw ← sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS)
  return { sk, v := ⟨coefSv F coef iid, av, mv⟩, prfMsg, wotsRaw }

noncomputable def sampleFullSecretsCoef (D : Finset Query) : ProbComp (FullSecrets M_FTS M_WOTS) := do
  let sk ← ($ᵗ SecretKey : ProbComp SecretKey)
  sampleFullSecretsCoefForSk F D sk

/-- **Law bridge.** The coefficient-table sampler and the completed sampler (D1's) have the same law. -/
theorem sampleFullSecretsCoef_eq_PIS (D : Finset Query) (hSeed : ∀ s : Seed, s ∈ domSeed D) :
    𝒮[sampleFullSecretsCoef F D] = 𝒮[sampleFullSecretsPIS F D] := by
  unfold sampleFullSecretsCoef sampleFullSecretsCoefForSk sampleFullSecretsPIS sampleFullSecrets
    sampleFullSecretsForSk
  simp only [bind_assoc, pure_bind]
  apply evalSPMF_bind_congr'; intro sk
  -- RHS: move `sv` innermost
  have hR : 𝒮[sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun sv =>
      sampleFn (listSite D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun av =>
      sampleFn (listMid D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun mv =>
      sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun prfMsg =>
      sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS) >>= fun wotsRaw =>
      (pure (pisComplete F { sk, v := ⟨sv, av, mv⟩, prfMsg, wotsRaw }) : ProbComp (FullSecrets M_FTS M_WOTS))] =
    𝒮[sampleFn (listSite D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun av =>
      sampleFn (listMid D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun mv =>
      sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun prfMsg =>
      sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS) >>= fun wotsRaw =>
      sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun sv =>
      (pure (pisComplete F { sk, v := ⟨sv, av, mv⟩, prfMsg, wotsRaw }) : ProbComp (FullSecrets M_FTS M_WOTS))] := by
    rw [evalSPMF_bind_bind_swap]
    apply evalSPMF_bind_congr'; intro av
    rw [evalSPMF_bind_bind_swap]
    apply evalSPMF_bind_congr'; intro mv
    rw [evalSPMF_bind_bind_swap]
    apply evalSPMF_bind_congr'; intro prfMsg
    rw [evalSPMF_bind_bind_swap]
  -- LHS: move `iid`, `coef` innermost
  have hL : 𝒮[sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun iid =>
      sampleFn (pisLeafList D) (fun _ => 0) ($ᵗ (Fin 4 → BitVec 128)) >>= fun coef =>
      sampleFn (listSite D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun av =>
      sampleFn (listMid D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun mv =>
      sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun prfMsg =>
      sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS) >>= fun wotsRaw =>
      (pure { sk, v := ⟨coefSv F coef iid, av, mv⟩, prfMsg, wotsRaw } : ProbComp (FullSecrets M_FTS M_WOTS))] =
    𝒮[sampleFn (listSite D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun av =>
      sampleFn (listMid D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun mv =>
      sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun prfMsg =>
      sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS) >>= fun wotsRaw =>
      sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun iid =>
      sampleFn (pisLeafList D) (fun _ => 0) ($ᵗ (Fin 4 → BitVec 128)) >>= fun coef =>
      (pure { sk, v := ⟨coefSv F coef iid, av, mv⟩, prfMsg, wotsRaw } : ProbComp (FullSecrets M_FTS M_WOTS))] := by
    -- move av to the front
    trans 𝒮[sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun iid =>
        sampleFn (listSite D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun av =>
        sampleFn (pisLeafList D) (fun _ => 0) ($ᵗ (Fin 4 → BitVec 128)) >>= fun coef =>
        sampleFn (listMid D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun mv =>
        sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun prfMsg =>
        sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS) >>= fun wotsRaw =>
        (pure { sk, v := ⟨coefSv F coef iid, av, mv⟩, prfMsg, wotsRaw } : ProbComp (FullSecrets M_FTS M_WOTS))]
    · apply evalSPMF_bind_congr'; intro iid; exact evalSPMF_bind_bind_swap _ _ _
    rw [evalSPMF_bind_bind_swap]
    apply evalSPMF_bind_congr'; intro av
    -- move mv
    trans 𝒮[sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun iid =>
        sampleFn (listMid D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun mv =>
        sampleFn (pisLeafList D) (fun _ => 0) ($ᵗ (Fin 4 → BitVec 128)) >>= fun coef =>
        sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun prfMsg =>
        sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS) >>= fun wotsRaw =>
        (pure { sk, v := ⟨coefSv F coef iid, av, mv⟩, prfMsg, wotsRaw } : ProbComp (FullSecrets M_FTS M_WOTS))]
    · apply evalSPMF_bind_congr'; intro iid; exact evalSPMF_bind_bind_swap _ _ _
    rw [evalSPMF_bind_bind_swap]
    apply evalSPMF_bind_congr'; intro mv
    -- move prfMsg
    trans 𝒮[sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun iid =>
        sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun prfMsg =>
        sampleFn (pisLeafList D) (fun _ => 0) ($ᵗ (Fin 4 → BitVec 128)) >>= fun coef =>
        sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS) >>= fun wotsRaw =>
        (pure { sk, v := ⟨coefSv F coef iid, av, mv⟩, prfMsg, wotsRaw } : ProbComp (FullSecrets M_FTS M_WOTS))]
    · apply evalSPMF_bind_congr'; intro iid; exact evalSPMF_bind_bind_swap _ _ _
    rw [evalSPMF_bind_bind_swap]
    apply evalSPMF_bind_congr'; intro prfMsg
    -- move wotsRaw
    trans 𝒮[sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun iid =>
        sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS) >>= fun wotsRaw =>
        sampleFn (pisLeafList D) (fun _ => 0) ($ᵗ (Fin 4 → BitVec 128)) >>= fun coef =>
        (pure { sk, v := ⟨coefSv F coef iid, av, mv⟩, prfMsg, wotsRaw } : ProbComp (FullSecrets M_FTS M_WOTS))]
    · apply evalSPMF_bind_congr'; intro iid; exact evalSPMF_bind_bind_swap _ _ _
    exact evalSPMF_bind_bind_swap _ _ _
  rw [hL, hR]
  apply evalSPMF_bind_congr'; intro av
  apply evalSPMF_bind_congr'; intro mv
  apply evalSPMF_bind_congr'; intro prfMsg
  apply evalSPMF_bind_congr'; intro wotsRaw
  have hlaw := partial_law F wotsRaw D hSeed (pisLeafList D) (pisLeafList_nodup D)
  simp only [partialSv_all F wotsRaw (pisLeafList D) (mem_pisLeafList hSeed)] at hlaw
  have hmk := evalSPMF_bind_left hlaw
    (fun sv => (pure ({ sk, v := ⟨sv, av, mv⟩, prfMsg, wotsRaw } : FullSecrets M_FTS M_WOTS) :
      ProbComp (FullSecrets M_FTS M_WOTS)))
  simp only [bind_assoc, pure_bind] at hmk
  simpa only [pisComplete, completeV] using hmk

/-- The detached game's final-state law with coefficient-table PIS tables. -/
noncomputable def detachedWinStCoef (Q : Nat) (adv : Adversary M167Sizes) : ProbComp DetState :=
  sampleFullSecretsCoef F (allDomain Q adv) >>= fun ω =>
    (simulateQ shared (detachedFinal ω Q adv)).run' ∅

theorem hSeed_allDomain (Q : Nat) (adv : Adversary M167Sizes) :
    ∀ s : Seed, s ∈ domSeed (allDomain Q adv) := by
  intro s
  exact (mem_listSeed (allDomain Q adv) s).mp (mem_listSeed_allDomain Q adv s)

theorem detachedWinStCoef_eq_PIS (Q : Nat) (adv : Adversary M167Sizes) :
    𝒮[detachedWinStCoef F Q adv] = 𝒮[detachedWinStPIS F Q adv] := by
  unfold detachedWinStCoef detachedWinStPIS
  exact evalSPMF_bind_left (sampleFullSecretsCoef_eq_PIS F (allDomain Q adv) (hSeed_allDomain Q adv))
    (fun ω => (simulateQ shared (detachedFinal ω Q adv)).run' ∅)

/-- **D1 for the coefficient-table sampler.** -/
theorem detached_finalBadOSafe_le_coef (hskip : SkipRuleW) (adv : Adversary M167Sizes) (Q : Nat) :
    Pr[fun st => finalBadOSafe st = true | detachedWinStCoef F Q adv] ≤
      cMax * expectedValue (detachedWinStCoef F Q adv) (fun st => (otherCountO st : ℝ≥0∞)) := by
  rw [probEvent_of_evalSPMF_eq (detachedWinStCoef_eq_PIS F Q adv),
    expectedValue_of_evalSPMF_eq (detachedWinStCoef_eq_PIS F Q adv)]
  exact detached_finalBadOSafe_le_PIS F hskip adv Q

/-- **Closure for the coefficient-table sampler**: T1 in this form gives the filed bound. -/
theorem pis_closure_coef (hPair : TwoTier.StrongFacts) (hskip : SkipRuleW)
    (adv : Adversary M167Sizes) {Q : Nat}
    (hQge : MaxFormClosure.Q_MIN_M167 ≤ Q) (hQhi : Q ≤ 2 ^ 127) (p : ℝ≥0∞)
    (hreal : p ≤ Pr[= true | sampleFullSecretsCoef F (allDomain Q adv) >>= fun ω =>
        (simulateQ shared (detachedGame ω Q adv)).run' ∅] + ENNReal.ofReal ((1 / 2 : ℝ) ^ 145)) :
    p ≤ (Q : ℝ≥0∞) / 2 ^ SECURITY_BITS := by
  have heq : Pr[= true | sampleFullSecretsCoef F (allDomain Q adv) >>= fun ω =>
      (simulateQ shared (detachedGame ω Q adv)).run' ∅] =
      Pr[= true | sampleFullSecretsPIS F (allDomain Q adv) >>= fun ω =>
      (simulateQ shared (detachedGame ω Q adv)).run' ∅] := by
    have h := evalSPMF_bind_left (sampleFullSecretsCoef_eq_PIS F (allDomain Q adv) (hSeed_allDomain Q adv))
      (fun ω => (simulateQ shared (detachedGame ω Q adv)).run' ∅)
    rw [← probEvent_eq_eq_probOutput, ← probEvent_eq_eq_probOutput]
    exact probEvent_of_evalSPMF_eq h _
  rw [heq] at hreal
  exact pis_closure F hPair hskip adv hQge hQhi p hreal


/-! ### 5. The concrete coefficient sampler (`Pis2Sampler`) is the completed sampler -/

theorem coefSv_eq_coefSvC (hF : ∀ a c, F.start a c = pisStart (a 0) (a 1) (a 2) (a 3) c.val)
    (coef : WotsLeaf → Fin 4 → BitVec 128) (iid : Seed → BitVec 128) :
    coefSv F coef iid = coefSvC coef iid := by
  funext s
  cases s with
  | bgs11 => rfl
  | ht l tr lf ci =>
    simp only [coefSv, coefSvC, hF]
    rfl

theorem sampleFullSecretsPisForSk_eq_coef
    (hF : ∀ a c, F.start a c = pisStart (a 0) (a 1) (a 2) (a 3) c.val) (D : Finset Query)
    (sk : SecretKey) : sampleFullSecretsPisForSk M_FTS M_WOTS D sk = sampleFullSecretsCoefForSk F D sk := by
  unfold sampleFullSecretsPisForSk sampleFullSecretsCoefForSk
  simp only [coefSv_eq_coefSvC F hF]

/-- **Sampler bridge, concrete form.** For a family whose start is the PIS-2 cubic, the coefficient
sampler `sampleFullSecretsPis` of `Pis2Sampler` (the one of `SecOverlay.fullOverlay_law_pis`) has the law
of the completed sampler `sampleFullSecretsPIS F` (D1's). -/
theorem sampleFullSecretsPis_eq_PIS (hF : ∀ a c, F.start a c = pisStart (a 0) (a 1) (a 2) (a 3) c.val)
    (D : Finset Query) (hSeed : ∀ s : Seed, s ∈ domSeed D) :
    𝒮[sampleFullSecretsPis M_FTS M_WOTS D] = 𝒮[sampleFullSecretsPIS F D] := by
  rw [← sampleFullSecretsCoef_eq_PIS F D hSeed]
  unfold sampleFullSecretsPis sampleFullSecretsCoef
  simp only [sampleFullSecretsPisForSk_eq_coef F hF]

/-- **T1 in concrete-sampler form gives `PisTransfer F`** (the statement of `Pis2Family.PisTransfer`,
unfolded): the transfer may be proved for `sampleFullSecretsPis M_FTS M_WOTS`. -/
theorem pisTransfer_of_concrete (hF : ∀ a c, F.start a c = pisStart (a 0) (a 1) (a 2) (a 3) c.val)
    (hT : ∀ (adv : Adversary M167Sizes) (Q : Nat),
      Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
        Pr[= true | sampleFullSecretsPis M_FTS M_WOTS (allDomain Q adv) >>= fun ω =>
          (simulateQ shared (detachedGame ω Q adv)).run' ∅] + ENNReal.ofReal ((1 / 2 : ℝ) ^ 145)) :
    ∀ (adv : Adversary M167Sizes) (Q : Nat),
      Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
        Pr[= true | sampleFullSecretsPIS F (allDomain Q adv) >>= fun ω =>
          (simulateQ shared (detachedGame ω Q adv)).run' ∅] + ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) := by
  intro adv Q
  have heq : Pr[= true | sampleFullSecretsPis M_FTS M_WOTS (allDomain Q adv) >>= fun ω =>
      (simulateQ shared (detachedGame ω Q adv)).run' ∅] =
      Pr[= true | sampleFullSecretsPIS F (allDomain Q adv) >>= fun ω =>
      (simulateQ shared (detachedGame ω Q adv)).run' ∅] := by
    have h := evalSPMF_bind_left (sampleFullSecretsPis_eq_PIS F hF (allDomain Q adv) (hSeed_allDomain Q adv))
      (fun ω => (simulateQ shared (detachedGame ω Q adv)).run' ∅)
    rw [← probEvent_eq_eq_probOutput, ← probEvent_eq_eq_probOutput]
    exact probEvent_of_evalSPMF_eq h _
  rw [← heq]
  exact hT adv Q

end ShrincsGolfCandidate.M167_2832.Pis2

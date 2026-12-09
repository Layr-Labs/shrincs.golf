import ShrincsGolfCandidate.M167_2832.SecOverlay
import ShrincsGolfCandidate.M167_2832.Pis2Interp
import ShrincsGolfCandidate.M167_2832.Pis2GF

/-!
# PIS-2 coefficient-table sampler (`Pis2Sampler.lean`, D7 inputs)

* `sampleFullSecretsPis(ForSk) mFts mWots D (sk)`: one uniform coefficient vector `Fin 4 → BitVec 128`
  per WOTS leaf; the start of chain `ci` of a non-pad leaf is
  `pisStart (coef 0) (coef 1) (coef 2) (coef 3) ci` (the order of `htSeedVal`); every other table as in
  `sampleFullSecretsForSk`.
* `pisCoefOf_coefSvC` / `pisShaped_of_mem_support(ForSk)`: on that sampler, `pisCoefOf` reads back the
  coefficients and the start table is `PisShaped` (4-wise bijectivity `Pis2GF.pisStart_fourWise`).
* `svStar_law`: putting the coefficient vectors into chain cells 0..3 of the non-pad leaves of an i.i.d.
  table gives an i.i.d. table (`sampleFn_update4_absorb`, leaf by leaf). The overlay law
  `SecOverlay.fullOverlay_law_pis` (patch to `SecOverlayLaw`) reduces the PIS-2 PRF layer to M167's PRF
  layer on that table.
-/

namespace ShrincsGolfCandidate.M167_2832.Pis2

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Budgets (tableDraw extend)
open ShrincsGolfCandidate.M167_2832.SecCircuit hiding M_WOTS htSearchCap htSearchCap_le htSearchCap_M_WOTS M_WOTS_le_pow24
open ShrincsGolfCandidate.M167_2832.SecFrame
open ShrincsGolfCandidate.M167_2832.SecPatch
open ShrincsGolfCandidate.M167_2832.SecOverlay
open scoped BigOperators ENNReal

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
set_option autoImplicit false
set_option linter.constructorNameAsVariable false

/-! ### 1. Four independent uniform cells = a uniform vector -/

theorem uniform_fin4_eq (β : Type) [SampleableType β] [Fintype β] [DecidableEq β] :
    𝒮[($ᵗ β) >>= fun u0 => ($ᵗ β) >>= fun u1 => ($ᵗ β) >>= fun u2 => ($ᵗ β) >>= fun u3 =>
        (pure ![u0, u1, u2, u3] : ProbComp (Fin 4 → β))] = 𝒮[$ᵗ (Fin 4 → β)] := by
  apply evalSPMF_ext; intro v
  have hv : v = ![v 0, v 1, v 2, v 3] := by
    funext i; fin_cases i <;> rfl
  have hc : (Fintype.card (Fin 4 → β) : ℝ≥0∞)⁻¹ = ((Fintype.card β : ℝ≥0∞)⁻¹) ^ 4 := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow]
  rw [probOutput_uniformSample, hc]
  have hne : ∀ (u0 u1 u2 u3 : β), ![u0, u1, u2, u3] = v → u0 = v 0 ∧ u1 = v 1 ∧ u2 = v 2 ∧ u3 = v 3 := by
    intro u0 u1 u2 u3 h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩
  rw [probOutput_bind_eq_tsum, tsum_eq_single (v 0)]
  · rw [probOutput_bind_eq_tsum, tsum_eq_single (v 1)]
    · rw [probOutput_bind_eq_tsum, tsum_eq_single (v 2)]
      · rw [probOutput_bind_eq_tsum, tsum_eq_single (v 3)]
        · rw [probOutput_pure, if_pos hv]
          simp only [probOutput_uniformSample, mul_one]
          ring
        · intro b hb
          rw [probOutput_pure, if_neg (fun h => hb (hne _ _ _ _ (h.symm)).2.2.2), mul_zero]
      · intro b hb
        rw [mul_eq_zero]; right
        rw [probOutput_eq_zero_iff]
        intro hmem
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
        obtain ⟨u3, _, h⟩ := hmem
        exact hb (hne _ _ _ _ h.symm).2.2.1
    · intro b hb
      rw [mul_eq_zero]; right
      rw [probOutput_eq_zero_iff]
      intro hmem
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
      obtain ⟨u2, _, u3, _, h⟩ := hmem
      exact hb (hne _ _ _ _ h.symm).2.1
  · intro b hb
    rw [mul_eq_zero]; right
    rw [probOutput_eq_zero_iff]
    intro hmem
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨u1, _, u2, _, u3, _, h⟩ := hmem
    exact hb (hne _ _ _ _ h.symm).1

/-! ### 2. Resampling 4 distinct cells of `sampleFn` with a uniform vector -/

/-- Update 4 cells of a table. -/
def update4 {α β : Type} [DecidableEq α] (f : α → β) (a : Fin 4 → α) (v : Fin 4 → β) : α → β :=
  Function.update (Function.update (Function.update (Function.update f (a 0) (v 0)) (a 1) (v 1))
    (a 2) (v 2)) (a 3) (v 3)

theorem sampleFn_update_absorb' {α β γ : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (dflt : β) (m : ProbComp β) (hm : Pr[⊥ | m] = 0) (a : α) (ha : a ∈ L)
    (k : (α → β) → ProbComp γ) :
    𝒮[sampleFn L dflt m >>= fun f => m >>= fun v => k (Function.update f a v)] =
      𝒮[sampleFn L dflt m >>= k] := by
  rw [evalSPMF_bind_bind_swap]
  exact sampleFn_update_absorb L hnd dflt m hm a ha k

theorem sampleFn_update4_absorb {α β γ : Type} [DecidableEq α] [SampleableType β] [Fintype β]
    [DecidableEq β] (L : List α) (hnd : L.Nodup) (dflt : β) (a : Fin 4 → α)
    (hmem : ∀ i, a i ∈ L) (k : (α → β) → ProbComp γ) :
    𝒮[sampleFn L dflt ($ᵗ β) >>= fun f => ($ᵗ (Fin 4 → β)) >>= fun c => k (update4 f a c)] =
      𝒮[sampleFn L dflt ($ᵗ β) >>= k] := by
  have hU : Pr[⊥ | ($ᵗ β : ProbComp β)] = 0 := probFailure_uniformSample β
  have h4 : ∀ f : α → β,
      𝒮[($ᵗ (Fin 4 → β)) >>= fun c => k (update4 f a c)] =
        𝒮[($ᵗ β) >>= fun u0 => ($ᵗ β) >>= fun u1 => ($ᵗ β) >>= fun u2 => ($ᵗ β) >>= fun u3 =>
          k (update4 f a ![u0, u1, u2, u3])] := by
    intro f
    rw [← evalSPMF_bind_left (uniform_fin4_eq β) (fun c => k (update4 f a c))]
    simp only [bind_assoc, pure_bind]
  have hupd : ∀ (f : α → β) (u0 u1 u2 u3 : β), update4 f a ![u0, u1, u2, u3] =
      Function.update (Function.update (Function.update (Function.update f (a 0) u0) (a 1) u1)
        (a 2) u2) (a 3) u3 := fun _ _ _ _ _ => rfl
  rw [evalSPMF_bind_congr' _ h4]
  simp only [hupd]
  -- absorb the 4 cells one by one (innermost update first)
  rw [sampleFn_update_absorb' L hnd dflt _ hU (a 0) (hmem 0)
    (fun f => ($ᵗ β) >>= fun u1 => ($ᵗ β) >>= fun u2 => ($ᵗ β) >>= fun u3 =>
      k (Function.update (Function.update (Function.update f (a 1) u1) (a 2) u2) (a 3) u3))]
  rw [sampleFn_update_absorb' L hnd dflt _ hU (a 1) (hmem 1)
    (fun f => ($ᵗ β) >>= fun u2 => ($ᵗ β) >>= fun u3 =>
      k (Function.update (Function.update f (a 2) u2) (a 3) u3))]
  rw [sampleFn_update_absorb' L hnd dflt _ hU (a 2) (hmem 2)
    (fun f => ($ᵗ β) >>= fun u3 => k (Function.update f (a 3) u3))]
  exact sampleFn_update_absorb' L hnd dflt _ hU (a 3) (hmem 3) k


/-! ### 2b. WOTS leaves of the domain -/

/-- WOTS leaf of an HT seed. -/
def seedLeaf? : Seed → Option WotsLeaf
  | .ht l tr lf _ => some ⟨l, tr, lf⟩
  | .bgs11 .. => none

/-- WOTS leaves whose starts occur in the domain. -/
noncomputable def pisLeafList (D : Finset Query) : List WotsLeaf :=
  ((listSeed D).filterMap seedLeaf?).dedup

theorem pisLeafList_nodup (D : Finset Query) : (pisLeafList D).Nodup := List.nodup_dedup _

theorem mem_pisLeafList {D : Finset Query} (hSeed : ∀ s : Seed, s ∈ domSeed D) (w : WotsLeaf) :
    w ∈ pisLeafList D := by
  unfold pisLeafList
  rw [List.mem_dedup, List.mem_filterMap]
  exact ⟨.ht w.l w.tree w.leaf ⟨0, htL_pos w.l.val⟩, (mem_listSeed D _).mpr (hSeed _), rfl⟩

theorem leaf_eq_of_ht_eq {l l' : Fin D_LAYERS} {tr : Fin (2 ^ htTreeBits l.val)}
    {tr' : Fin (2 ^ htTreeBits l'.val)} {lf : Fin (2 ^ htHeight l.val)} {lf' : Fin (2 ^ htHeight l'.val)}
    {c : Fin (htL l.val)} {c' : Fin (htL l'.val)} (h : Seed.ht l tr lf c = Seed.ht l' tr' lf' c') :
    (⟨l, tr, lf⟩ : WotsLeaf) = ⟨l', tr', lf'⟩ := by
  cases h; rfl

theorem update4_apply_cell {α β : Type} [DecidableEq α] (f : α → β) (a : Fin 4 → α)
    (ha : Function.Injective a) (vals : Fin 4 → β) (i : Fin 4) : update4 f a vals (a i) = vals i := by
  have hne : ∀ j k : Fin 4, j ≠ k → a j ≠ a k := fun j k hjk h => hjk (ha h)
  fin_cases i <;> simp [update4, Function.update_self, Function.update_of_ne, hne]


/-! ### 3. The coefficient-table sampler -/

/-- Coefficient-table starts (concrete PIS-2 cubic): a non-pad leaf's chain `ci` starts at
`pisStart (coef w 0) (coef w 1) (coef w 2) (coef w 3) ci`; every other seed from `iid`. -/
noncomputable def coefSvC (coef : WotsLeaf → Fin 4 → BitVec 128) (iid : Seed → BitVec 128) :
    Seed → BitVec 128
  | .bgs11 pos ow lf => iid (.bgs11 pos ow lf)
  | .ht l tr lf ci =>
      if lf.val < htN l.val then
        pisStart (coef ⟨l, tr, lf⟩ 0) (coef ⟨l, tr, lf⟩ 1) (coef ⟨l, tr, lf⟩ 2) (coef ⟨l, tr, lf⟩ 3) ci.val
      else iid (.ht l tr lf ci)

/-- **PIS-2 sampler for a fixed `sk`**: i.i.d. seeds, one uniform coefficient vector per WOTS leaf, then
the M167 site / `PRF_msg` / `H_wots` tables. -/
noncomputable def sampleFullSecretsPisForSk (mFts mWots : Nat) (D : Finset Query) (sk : SecretKey) :
    ProbComp (FullSecrets mFts mWots) := do
  let iid ← sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))
  let coef ← sampleFn (pisLeafList D) (fun _ => 0) ($ᵗ (Fin 4 → BitVec 128))
  let av ← sampleFn (listSite D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  let mv ← sampleFn (listMid D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  let prfMsg ← sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  let wotsRaw ← sampleFn (listWots D) (fun _ => 0) (sampleVec mWots)
  return { sk, v := ⟨coefSvC coef iid, av, mv⟩, prfMsg, wotsRaw }

/-- **PIS-2 sampler**: `sk ← $ᵗ SecretKey`, then `sampleFullSecretsPisForSk`. -/
noncomputable def sampleFullSecretsPis (mFts mWots : Nat) (D : Finset Query) :
    ProbComp (FullSecrets mFts mWots) := do
  let sk ← ($ᵗ SecretKey : ProbComp SecretKey)
  sampleFullSecretsPisForSk mFts mWots D sk

@[simp] theorem probFailure_sampleFullSecretsPisForSk (mFts mWots : Nat) (D : Finset Query)
    (sk : SecretKey) : Pr[⊥ | sampleFullSecretsPisForSk mFts mWots D sk] = 0 := by
  simp [sampleFullSecretsPisForSk]

@[simp] theorem probFailure_sampleFullSecretsPis (mFts mWots : Nat) (D : Finset Query) :
    Pr[⊥ | sampleFullSecretsPis mFts mWots D] = 0 := by
  simp [sampleFullSecretsPis]

/-! ### 4. Read-back of the coefficients and the cubic shape -/

theorem evalAt0123_injective : Function.Injective evalAt0123 := by
  have hx : Function.Injective (fun i : Fin 4 => (⟨i.val, by omega⟩ : Fin 22)) := by
    intro i j h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  exact (Pis2GF.pisStart_fourWise _ hx).1

theorem pisCoefOf_coefSvC (coef : WotsLeaf → Fin 4 → BitVec 128) (iid : Seed → BitVec 128)
    (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val)) (lf : Fin (2 ^ htHeight l.val))
    (hlf : lf.val < htN l.val) : pisCoefOf (coefSvC coef iid) l tr lf = coef ⟨l, tr, lf⟩ := by
  unfold pisCoefOf
  have h : (fun i : Fin 4 => coefSvC coef iid (.ht l tr lf (chainLt4 l.val i))) =
      evalAt0123 (coef ⟨l, tr, lf⟩) := by
    funext i
    simp only [coefSvC, hlf, ↓reduceIte, evalAt0123, chainLt4]
  rw [h]
  exact Function.leftInverse_invFun evalAt0123_injective _

theorem pisShaped_coefSvC (coef : WotsLeaf → Fin 4 → BitVec 128) (iid : Seed → BitVec 128)
    (av : Site → BitVec 256) (mv : Site × Nat → BitVec 256) : PisShaped ⟨coefSvC coef iid, av, mv⟩ := by
  intro l tr lf ci hlf
  show coefSvC coef iid (.ht l tr lf ci) = pisStart (pisCoefOf (coefSvC coef iid) l tr lf 0)
    (pisCoefOf (coefSvC coef iid) l tr lf 1) (pisCoefOf (coefSvC coef iid) l tr lf 2)
    (pisCoefOf (coefSvC coef iid) l tr lf 3) ci.val
  rw [pisCoefOf_coefSvC coef iid l tr lf hlf]
  simp only [coefSvC, hlf, ↓reduceIte]

theorem pisShaped_of_mem_supportForSk {mFts mWots : Nat} (D : Finset Query) (sk : SecretKey)
    {ω : FullSecrets mFts mWots} (hω : ω ∈ support (sampleFullSecretsPisForSk mFts mWots D sk)) :
    PisShaped ω.v := by
  simp only [sampleFullSecretsPisForSk, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hω
  obtain ⟨iid, _, coef, _, av, _, mv, _, prfMsg, _, wotsRaw, _, rfl⟩ := hω
  exact pisShaped_coefSvC coef iid av mv

theorem pisShaped_of_mem_support {mFts mWots : Nat} (D : Finset Query)
    {ω : FullSecrets mFts mWots} (hω : ω ∈ support (sampleFullSecretsPis mFts mWots D)) :
    PisShaped ω.v := by
  simp only [sampleFullSecretsPis, mem_support_bind_iff] at hω
  obtain ⟨sk, _, hω⟩ := hω
  exact pisShaped_of_mem_supportForSk D sk hω


theorem sampleFullSecretsPisForSk_sk_eq {mFts mWots : Nat} (D : Finset Query) (sk : SecretKey)
    {ω : FullSecrets mFts mWots} (hω : ω ∈ support (sampleFullSecretsPisForSk mFts mWots D sk)) :
    ω.sk = sk := by
  simp only [sampleFullSecretsPisForSk, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hω
  obtain ⟨iid, _, coef, _, av, _, mv, _, prfMsg, _, wotsRaw, _, rfl⟩ := hω
  rfl

/-! ### 5. Coefficients in chain cells 0..3 of an i.i.d. table -/

/-- Chain cells 0..3 of the leaf `w`. -/
def cells0123 (w : WotsLeaf) : Fin 4 → Seed := fun i => .ht w.l w.tree w.leaf (chainLt4 w.l.val i)

theorem cells0123_injective (w : WotsLeaf) : Function.Injective (cells0123 w) := by
  intro i j h
  simp only [cells0123, Seed.ht.injEq, heq_eq_eq, true_and] at h
  exact Fin.ext (by simpa [chainLt4] using congrArg Fin.val h)

/-- An i.i.d. table whose chain cells 0..3 of the non-pad leaves hold the coefficient vectors. -/
noncomputable def svStar (coef : WotsLeaf → Fin 4 → BitVec 128) (iid : Seed → BitVec 128) :
    Seed → BitVec 128
  | .bgs11 pos ow lf => iid (.bgs11 pos ow lf)
  | .ht l tr lf ci =>
      if h : lf.val < htN l.val ∧ ci.val < 4 then coef ⟨l, tr, lf⟩ ⟨ci.val, h.2⟩
      else iid (.ht l tr lf ci)


/-- `svStar` at chain cell `i < 4` of a non-pad leaf. -/
theorem svStar_ht_cell (coef : WotsLeaf → Fin 4 → BitVec 128) (iid : Seed → BitVec 128)
    {l : Fin D_LAYERS} {tr : Fin (2 ^ htTreeBits l.val)} {lf : Fin (2 ^ htHeight l.val)}
    (ci : Fin (htL l.val)) (hlf : lf.val < htN l.val) (i : Fin 4) (hci : ci.val = i.val) :
    svStar coef iid (.ht l tr lf ci) = coef ⟨l, tr, lf⟩ i := by
  have h : lf.val < htN l.val ∧ ci.val < 4 := ⟨hlf, by omega⟩
  simp only [svStar, dif_pos h]
  congr 1
  exact Fin.ext hci

theorem svStar_ht_pad (coef : WotsLeaf → Fin 4 → BitVec 128) (iid : Seed → BitVec 128)
    {l : Fin D_LAYERS} {tr : Fin (2 ^ htTreeBits l.val)} {lf : Fin (2 ^ htHeight l.val)}
    (ci : Fin (htL l.val)) (hlf : ¬ lf.val < htN l.val) :
    svStar coef iid (.ht l tr lf ci) = iid (.ht l tr lf ci) := by
  have h : ¬ (lf.val < htN l.val ∧ ci.val < 4) := fun h => hlf h.1
  simp only [svStar, dif_neg h]

theorem coefSvC_ht_pad (coef : WotsLeaf → Fin 4 → BitVec 128) (iid : Seed → BitVec 128)
    {l : Fin D_LAYERS} {tr : Fin (2 ^ htTreeBits l.val)} {lf : Fin (2 ^ htHeight l.val)}
    (ci : Fin (htL l.val)) (hlf : ¬ lf.val < htN l.val) :
    coefSvC coef iid (.ht l tr lf ci) = iid (.ht l tr lf ci) := by
  simp only [coefSvC, hlf, ↓reduceIte]

/-- `svStar` restricted to the leaves of `ws`. -/
noncomputable def partialStar (ws : List WotsLeaf) (coef : WotsLeaf → Fin 4 → BitVec 128)
    (iid : Seed → BitVec 128) : Seed → BitVec 128
  | .bgs11 pos ow lf => iid (.bgs11 pos ow lf)
  | .ht l tr lf ci =>
      if h : lf.val < htN l.val ∧ ci.val < 4 ∧ (⟨l, tr, lf⟩ : WotsLeaf) ∈ ws then
        coef ⟨l, tr, lf⟩ ⟨ci.val, h.2.1⟩
      else iid (.ht l tr lf ci)

theorem partialStar_nil (coef : WotsLeaf → Fin 4 → BitVec 128) (iid : Seed → BitVec 128) :
    partialStar [] coef iid = iid := by
  funext s
  cases s with
  | bgs11 => rfl
  | ht l tr lf ci => simp [partialStar]

theorem partialStar_all (ws : List WotsLeaf) (hall : ∀ w : WotsLeaf, w ∈ ws)
    (coef : WotsLeaf → Fin 4 → BitVec 128) (iid : Seed → BitVec 128) :
    partialStar ws coef iid = svStar coef iid := by
  funext s
  cases s with
  | bgs11 => rfl
  | ht l tr lf ci => simp only [partialStar, svStar, hall, and_true]

theorem update4_cells0123_of_leaf_ne (w : WotsLeaf) (f : Seed → BitVec 128) (vals : Fin 4 → BitVec 128)
    {l : Fin D_LAYERS} {tr : Fin (2 ^ htTreeBits l.val)} {lf : Fin (2 ^ htHeight l.val)}
    (ci : Fin (htL l.val)) (hne : (⟨l, tr, lf⟩ : WotsLeaf) ≠ w) :
    update4 f (cells0123 w) vals (.ht l tr lf ci) = f (.ht l tr lf ci) := by
  have h : ∀ i, (Seed.ht l tr lf ci) ≠ cells0123 w i := by
    intro i hc
    apply hne
    have := leaf_eq_of_ht_eq hc
    rw [this]
  simp only [update4]
  rw [Function.update_of_ne (h 3), Function.update_of_ne (h 2), Function.update_of_ne (h 1),
    Function.update_of_ne (h 0)]

theorem update4_cells0123_bgs (w : WotsLeaf) (f : Seed → BitVec 128) (vals : Fin 4 → BitVec 128)
    (pos : Fin (2 ^ H_TOTAL)) (ow : Fin 256) (lf : Fin 4) :
    update4 f (cells0123 w) vals (.bgs11 pos ow lf) = f (.bgs11 pos ow lf) := by
  have h : ∀ i, (Seed.bgs11 pos ow lf) ≠ cells0123 w i := fun i hc => by cases hc
  simp only [update4]
  rw [Function.update_of_ne (h 3), Function.update_of_ne (h 2), Function.update_of_ne (h 1),
    Function.update_of_ne (h 0)]

theorem update4_cells0123_high (w : WotsLeaf) (f : Seed → BitVec 128) (vals : Fin 4 → BitVec 128)
    (ci : Fin (htL w.l.val)) (hci : 4 ≤ ci.val) :
    update4 f (cells0123 w) vals (.ht w.l w.tree w.leaf ci) = f (.ht w.l w.tree w.leaf ci) := by
  have h : ∀ i, (Seed.ht w.l w.tree w.leaf ci) ≠ cells0123 w i := by
    intro i hc
    simp only [cells0123, Seed.ht.injEq, heq_eq_eq, true_and] at hc
    have := congrArg Fin.val hc
    simp only [chainLt4] at this
    omega
  simp only [update4]
  rw [Function.update_of_ne (h 3), Function.update_of_ne (h 2), Function.update_of_ne (h 1),
    Function.update_of_ne (h 0)]

/-- One leaf step: a non-pad leaf's coefficients in its cells 0..3 = an update of those 4 cells. -/
theorem partialStar_cons (w : WotsLeaf) (hw : w.leaf.val < htN w.l.val) (ws : List WotsLeaf)
    (hnot : w ∉ ws) (coef : WotsLeaf → Fin 4 → BitVec 128) (c : Fin 4 → BitVec 128)
    (iid : Seed → BitVec 128) :
    partialStar (w :: ws) (Function.update coef w c) iid =
      partialStar ws coef (update4 iid (cells0123 w) c) := by
  funext s
  cases s with
  | bgs11 pos ow lf =>
    simp only [partialStar]
    exact (update4_cells0123_bgs w iid c pos ow lf).symm
  | ht l tr lf ci =>
    by_cases hlw : (⟨l, tr, lf⟩ : WotsLeaf) = w
    · subst hlw
      have hnot' : (⟨l, tr, lf⟩ : WotsLeaf) ∉ ws := hnot
      by_cases hci : ci.val < 4
      · have hcell : (Seed.ht l tr lf ci) = cells0123 ⟨l, tr, lf⟩ ⟨ci.val, hci⟩ := by
          simp only [cells0123, chainLt4]
        simp only [partialStar, hw, hci, List.mem_cons_self, true_and, hnot', and_false, ↓reduceDIte,
          Function.update_self]
        rw [hcell, update4_apply_cell iid _ (cells0123_injective _) c ⟨ci.val, hci⟩]
      · simp only [partialStar, hci, false_and, and_false, ↓reduceDIte]
        exact (update4_cells0123_high ⟨l, tr, lf⟩ iid c ci (by omega)).symm
    · have hmem : ((⟨l, tr, lf⟩ : WotsLeaf) ∈ w :: ws) ↔ ((⟨l, tr, lf⟩ : WotsLeaf) ∈ ws) := by
        simp [hlw]
      simp only [partialStar, hmem, Function.update_of_ne hlw]
      split_ifs
      · rfl
      · exact (update4_cells0123_of_leaf_ne w iid c ci hlw).symm

/-- A pad leaf's coefficients are never read. -/
theorem partialStar_cons_pad (w : WotsLeaf) (hw : ¬ w.leaf.val < htN w.l.val) (ws : List WotsLeaf)
    (coef : WotsLeaf → Fin 4 → BitVec 128) (c : Fin 4 → BitVec 128) (iid : Seed → BitVec 128) :
    partialStar (w :: ws) (Function.update coef w c) iid = partialStar ws coef iid := by
  funext s
  cases s with
  | bgs11 => rfl
  | ht l tr lf ci =>
    by_cases hlw : (⟨l, tr, lf⟩ : WotsLeaf) = w
    · subst hlw
      simp only [partialStar, hw, false_and, ↓reduceDIte]
    · have hmem : ((⟨l, tr, lf⟩ : WotsLeaf) ∈ w :: ws) ↔ ((⟨l, tr, lf⟩ : WotsLeaf) ∈ ws) := by
        simp [hlw]
      simp only [partialStar, hmem, Function.update_of_ne hlw]

theorem partialStar_law (D : Finset Query) (hSeed : ∀ s : Seed, s ∈ domSeed D) :
    ∀ ws : List WotsLeaf, ws.Nodup →
      𝒮[sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun iid =>
          sampleFn ws (fun _ => 0) ($ᵗ (Fin 4 → BitVec 128)) >>= fun coef =>
            (pure (partialStar ws coef iid) : ProbComp (Seed → BitVec 128))] =
        𝒮[sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun iid =>
          (pure iid : ProbComp (Seed → BitVec 128))] := by
  intro ws
  induction ws with
  | nil =>
    intro _
    simp only [sampleFn, pure_bind, partialStar_nil]
  | cons w ws ih =>
    intro hnd
    rw [List.nodup_cons] at hnd
    obtain ⟨hnot, hndws⟩ := hnd
    have hmem : ∀ i, cells0123 w i ∈ listSeed D := fun i => (mem_listSeed D _).mpr (hSeed _)
    simp only [sampleFn, bind_assoc, pure_bind]
    have hU4 : Pr[⊥ | ($ᵗ (Fin 4 → BitVec 128) : ProbComp (Fin 4 → BitVec 128))] = 0 :=
      probFailure_uniformSample _
    by_cases hw : w.leaf.val < htN w.l.val
    · simp_rw [partialStar_cons w hw ws hnot]
      -- reorder (iid, c, coef) ↦ (coef, iid, c)
      have hre : 𝒮[sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun iid =>
          ($ᵗ (Fin 4 → BitVec 128)) >>= fun c =>
          sampleFn ws (fun _ => 0) ($ᵗ (Fin 4 → BitVec 128)) >>= fun coef =>
          (pure (partialStar ws coef (update4 iid (cells0123 w) c)) : ProbComp (Seed → BitVec 128))] =
          𝒮[sampleFn ws (fun _ => 0) ($ᵗ (Fin 4 → BitVec 128)) >>= fun coef =>
          sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun iid =>
          ($ᵗ (Fin 4 → BitVec 128)) >>= fun c =>
          (pure (partialStar ws coef (update4 iid (cells0123 w) c)) : ProbComp (Seed → BitVec 128))] := by
        trans 𝒮[sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun iid =>
            sampleFn ws (fun _ => 0) ($ᵗ (Fin 4 → BitVec 128)) >>= fun coef =>
            ($ᵗ (Fin 4 → BitVec 128)) >>= fun c =>
            (pure (partialStar ws coef (update4 iid (cells0123 w) c)) : ProbComp (Seed → BitVec 128))]
        · apply evalSPMF_bind_congr'; intro iid
          exact evalSPMF_bind_bind_swap _ _ _
        · exact evalSPMF_bind_bind_swap _ _ _
      rw [hre]
      have hin : ∀ coef : WotsLeaf → Fin 4 → BitVec 128,
          𝒮[sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun iid =>
            ($ᵗ (Fin 4 → BitVec 128)) >>= fun c =>
            (pure (partialStar ws coef (update4 iid (cells0123 w) c)) : ProbComp (Seed → BitVec 128))] =
          𝒮[sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun iid =>
            (pure (partialStar ws coef iid) : ProbComp (Seed → BitVec 128))] := fun coef =>
        sampleFn_update4_absorb (listSeed D) (listSeed_nodup D) 0 (cells0123 w) hmem
          (fun iid => (pure (partialStar ws coef iid) : ProbComp (Seed → BitVec 128)))
      rw [evalSPMF_bind_congr' _ hin, evalSPMF_bind_bind_swap]
      exact ih hndws
    · simp_rw [partialStar_cons_pad w hw ws]
      have hconst : ∀ iid : Seed → BitVec 128,
          𝒮[($ᵗ (Fin 4 → BitVec 128)) >>= fun _ =>
            sampleFn ws (fun _ => 0) ($ᵗ (Fin 4 → BitVec 128)) >>= fun coef =>
            (pure (partialStar ws coef iid) : ProbComp (Seed → BitVec 128))] =
          𝒮[sampleFn ws (fun _ => 0) ($ᵗ (Fin 4 → BitVec 128)) >>= fun coef =>
            (pure (partialStar ws coef iid) : ProbComp (Seed → BitVec 128))] :=
        fun iid => evalSPMF_bind_const_of_probFailure_zero _ hU4 _
      rw [evalSPMF_bind_congr' _ hconst]
      exact ih hndws

/-- **`svStar` law**: with every seed in the domain, the coefficient vectors in chain cells 0..3 of the
non-pad leaves of an i.i.d. table give an i.i.d. table. -/
theorem svStar_law (D : Finset Query) (hSeed : ∀ s : Seed, s ∈ domSeed D) :
    𝒮[sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun iid =>
        sampleFn (pisLeafList D) (fun _ => 0) ($ᵗ (Fin 4 → BitVec 128)) >>= fun coef =>
          (pure (svStar coef iid) : ProbComp (Seed → BitVec 128))] =
      𝒮[sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))] := by
  have h := partialStar_law D hSeed (pisLeafList D) (pisLeafList_nodup D)
  simp only [partialStar_all (pisLeafList D) (mem_pisLeafList hSeed), bind_pure] at h
  exact h

/-! ### 6. PRF frames: the second seed of a PRF cell -/

/-- The seeds of an HT PRF cell are chains `2 i` and `2 i + 1` of one leaf. -/
theorem prfFrame_ht_shape {skSeed : BitVec 128} {q : Query} {l : Fin D_LAYERS}
    {tr : Fin (2 ^ htTreeBits l.val)} {lf : Fin (2 ^ htHeight l.val)} {ci : Fin (htL l.val)}
    {os1 : Option Seed} (hf : prfFrame skSeed q = some (.ht l tr lf ci, os1)) :
    ci.val % 2 = 0 ∧
      os1 = (if h1 : ci.val + 1 < htL l.val then some (.ht l tr lf ⟨ci.val + 1, h1⟩) else none) := by
  have hq : q = wirePrfHt l.val tr.val lf.val (ci.val / 2) skSeed := (wirePrf_of_prfFrame hf).1
  have hp : ci.val / 2 < (htL l.val + 1) / 2 := by have := ci.isLt; omega
  have h2 := prfFrame_wirePrfHt skSeed l tr lf ⟨ci.val / 2, hp⟩
  rw [← hq, hf] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨h2a, h2b⟩ := h2
  have hci : ci.val = 2 * (ci.val / 2) := by
    have := congrArg (fun s => match s with | Seed.ht _ _ _ c => c.val | _ => 0) h2a
    simpa using this
  refine ⟨by omega, ?_⟩
  rw [h2b]
  have hci' : 2 * (ci.val / 2) = ci.val := hci.symm
  by_cases h1 : ci.val + 1 < htL l.val
  · rw [dif_pos (by omega), dif_pos h1]
    congr 2
    exact Fin.ext (by simp only; omega)
  · rw [dif_neg (by omega), dif_neg h1]

/-- The seeds of a BGS PRF cell are two leaves of one owner. -/
theorem prfFrame_bgs_shape {skSeed : BitVec 128} {q : Query} {pos : Fin (2 ^ H_TOTAL)}
    {ow : Fin 256} {lf : Fin 4} {os1 : Option Seed}
    (hf : prfFrame skSeed q = some (.bgs11 pos ow lf, os1)) :
    ∃ lf1 : Fin 4, os1 = some (.bgs11 pos ow lf1) := by
  have hq : q = wireBgsPrf pos.val 11 ow.val (lf.val / 2) skSeed := (wirePrf_of_prfFrame hf).1
  have hp : lf.val / 2 < 2 := by have := lf.isLt; omega
  have h2 := prfFrame_wireBgsPrf skSeed pos ow ⟨lf.val / 2, hp⟩
  rw [← hq, hf] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  exact ⟨_, h2.2⟩

/-- PRF cells of non-pad leaves at pairs `≥ 2`: not planted under PIS-2. -/
def pisHigh (skSeed : BitVec 128) (q : Query) : Bool :=
  match prfFrame skSeed q with
  | some (.ht l _ lf ci, _) => decide (lf.val < htN l.val ∧ 4 ≤ ci.val)
  | _ => false

end ShrincsGolfCandidate.M167_2832.Pis2
